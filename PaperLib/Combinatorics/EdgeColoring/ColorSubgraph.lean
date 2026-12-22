module

public import PaperLib.Combinatorics.EdgeColoring.LocalEdgeColoring
public import PaperLib.Combinatorics.EdgeColoring.RainbowBounds
public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet

/-!
# Color-Subset Spanning Subgraphs and Monochromatic Forests

This module develops spanning subgraphs induced by subsets of edge colors
(`SimpleGraph.EdgeLabeling.colorSubgraph`), their Boolean and lattice calculus, functoriality
under palette maps and graph pullbacks, isolated-vertex and spanning-tree color-budget bounds,
Erdős–Rado two-color complement connectivity dichotomies on complete graphs, double counting via
monochromatic maximal forests, component-transversal gluing, and `[Nontrivial]` separation witnesses
on $K_3$.

## Main declarations

1. **Color-subset spanning subgraphs (`SimpleGraph.EdgeLabeling.colorSubgraph`)**:
   - `SimpleGraph.EdgeLabeling.colorSubgraph`, `SimpleGraph.EdgeLabeling.colorSubgraph_def`,
     `SimpleGraph.EdgeLabeling.colorSubgraph_adj`,
     `SimpleGraph.TopEdgeLabeling.colorSubgraph_adj`,
     `SimpleGraph.EdgeLabeling.mem_edgeSet_colorSubgraph`,
     `SimpleGraph.EdgeLabeling.colorSubgraph_le`.
   - Lattice, Boolean, and relabeling/pullback calculus:
     `SimpleGraph.EdgeLabeling.colorSubgraph_empty`,
     `SimpleGraph.EdgeLabeling.colorSubgraph_univ`,
     `SimpleGraph.EdgeLabeling.colorSubgraph_singleton`,
     `SimpleGraph.EdgeLabeling.colorSubgraph_insert`,
     `SimpleGraph.EdgeLabeling.colorSubgraph_union`,
     `SimpleGraph.EdgeLabeling.colorSubgraph_inter`,
     `SimpleGraph.EdgeLabeling.colorSubgraph_mono`,
     `SimpleGraph.EdgeLabeling.colorSubgraph_sdiff`,
     `SimpleGraph.EdgeLabeling.colorSubgraph_compl`,
     `SimpleGraph.EdgeLabeling.colorSubgraph_eq_iSup_labelGraph`,
     `SimpleGraph.EdgeLabeling.disjoint_colorSubgraph`,
     `SimpleGraph.TopEdgeLabeling.colorSubgraph_compl`,
     `SimpleGraph.EdgeLabeling.colorSubgraph_compRight`,
     `SimpleGraph.EdgeLabeling.colorSubgraph_pullback_hom_adj`,
     `SimpleGraph.EdgeLabeling.colorSubgraph_pullback_hom`,
     `SimpleGraph.EdgeLabeling.colorSubgraph_pullback_embedding`,
     `SimpleGraph.EdgeLabeling.colorSubgraph_pullback_induce`,
     `SimpleGraph.TopEdgeLabeling.colorSubgraph_pullback`,
     `SimpleGraph.EdgeLabeling.ofSym2_colorSubgraph_adj`.

2. **Isolated-vertex and spanning-tree color-budget bridges**:
   - `SimpleGraph.EdgeLabeling.exists_adj_colorSubgraph_iff`,
     `SimpleGraph.EdgeLabeling.hasNoIsolatedVertices_colorSubgraph_iff`,
     `SimpleGraph.EdgeLabeling.exists_colorSubgraph_connected_card_le_sub_one`,
     `SimpleGraph.TopEdgeLabeling.exists_colorSubgraph_connected_card_le_sub_one`,
     `SimpleGraph.EdgeLabeling.exists_colorSubgraph_connected_card_le`.

3. **Erdős–Rado two-color connectivity**:
   - `SimpleGraph.TopEdgeLabeling.preconnected_colorSubgraph_or_compl`,
     `SimpleGraph.TopEdgeLabeling.connected_colorSubgraph_or_compl`,
     `SimpleGraph.TopEdgeLabeling.exists_colorSubgraph_connected_card_le_half_add_one`.

4. **Monochromatic maximal forests, double counting, and transversal gluing**:
   - `SimpleGraph.EdgeLabeling.exists_maximalForest_labelGraph`,
     `SimpleGraph.EdgeLabeling.sum_colorDegree_le_two_mul_sum_ncard_edgeSet`,
     `SimpleGraph.EdgeLabeling.exists_color_ncard_edgeSet_ge_and_card_connectedComponent`,
     `SimpleGraph.EdgeLabeling.preconnected_colorSubgraph_union_of_transversal`,
     `SimpleGraph.EdgeLabeling.connected_colorSubgraph_union_of_transversal`,
     `SimpleGraph.TopEdgeLabeling.exists_insert_connected_of_card_connectedComponent_le_two`.

5. **`[Nontrivial]` separation witnesses on $K_3$**:
   - `SimpleGraph.TopEdgeLabeling.finThreeRainbowColoring`,
     `SimpleGraph.TopEdgeLabeling.finThreeRainbowColoring_def`,
     `SimpleGraph.TopEdgeLabeling.finThreeRainbowColoring_get`,
     `SimpleGraph.TopEdgeLabeling.not_hasNoIsolatedVertices_colorSubgraph_singleton_fin_three`,
     `SimpleGraph.TopEdgeLabeling.not_connected_colorSubgraph_singleton_fin_three`,
     `SimpleGraph.TopEdgeLabeling.connected_colorSubgraph_pair_fin_three`,
     `SimpleGraph.TopEdgeLabeling.exists_nontrivial_colorSubgraph_fin_three`.

## References

* A. Manas, *How many colours to connect cliques?*, arXiv:2608.06418 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Color-Subset Spanning Subgraphs and Lattice Calculus -/

namespace EdgeLabeling

section ColorSubgraph

variable {V V' K K' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- The spanning subgraph of `G` consisting of all edges whose label under `C` belongs to
`S : Set K`. -/
def colorSubgraph (C : G.EdgeLabeling K) (S : Set K) : SimpleGraph V where
  Adj u v := ∃ h : G.Adj u v, C.get u v h ∈ S
  symm.symm _ _ := fun ⟨h, hc⟩ ↦ ⟨h.symm, by rwa [get_comm]⟩
  loopless.irrefl _ := fun ⟨h, _⟩ ↦ G.loopless.irrefl _ h

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.colorSubgraph` as an edge-set graph. -/
lemma colorSubgraph_def (C : G.EdgeLabeling K) (S : Set K) :
    C.colorSubgraph S = SimpleGraph.fromEdgeSet {e | ∃ h : e ∈ G.edgeSet, C ⟨e, h⟩ ∈ S} := by
  ext u v
  refine ⟨fun ⟨h, hc⟩ ↦ ⟨⟨h, hc⟩, G.ne_of_adj h⟩, fun ⟨⟨h, hc⟩, _⟩ ↦ ⟨h, hc⟩⟩

/-- Adjacency characterization for `SimpleGraph.EdgeLabeling.colorSubgraph`. -/
@[simp, grind =]
theorem colorSubgraph_adj {C : G.EdgeLabeling K} {S : Set K} {u v : V} :
    (C.colorSubgraph S).Adj u v ↔ ∃ h : G.Adj u v, C.get u v h ∈ S :=
  Iff.rfl

/-- Decidable adjacency instance for color-subset spanning subgraphs `C.colorSubgraph S`. -/
instance instDecidableRelColorSubgraphAdj [DecidableRel G.Adj] (S : Set K)
    [DecidablePred (· ∈ S)] (C : G.EdgeLabeling K) :
    DecidableRel (C.colorSubgraph S).Adj :=
  fun _ _ ↦ decidable_of_iff' _ colorSubgraph_adj

/-- Edge-set membership characterization for `SimpleGraph.EdgeLabeling.colorSubgraph`. -/
theorem mem_edgeSet_colorSubgraph {C : G.EdgeLabeling K} {S : Set K} {e : Sym2 V} :
    e ∈ (C.colorSubgraph S).edgeSet ↔ ∃ h : e ∈ G.edgeSet, C ⟨e, h⟩ ∈ S := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeSet, colorSubgraph_adj]
    rfl

/-- Every color-subset subgraph `C.colorSubgraph S` is a spanning subgraph of `G`. -/
theorem colorSubgraph_le (C : G.EdgeLabeling K) (S : Set K) : C.colorSubgraph S ≤ G :=
  fun _ _ ⟨h, _⟩ ↦ h

@[simp]
theorem colorSubgraph_empty (C : G.EdgeLabeling K) : C.colorSubgraph ∅ = ⊥ := by
  ext u v
  simp

@[simp]
theorem colorSubgraph_univ (C : G.EdgeLabeling K) : C.colorSubgraph Set.univ = G := by
  ext u v
  simp

@[simp]
theorem colorSubgraph_singleton (C : G.EdgeLabeling K) (c : K) :
    C.colorSubgraph {c} = C.labelGraph c := by
  ext u v
  simp [labelGraph_adj, get_eq]

/-- Inserting a color `c` into `S` joins `C.labelGraph c` to `C.colorSubgraph S`. -/
theorem colorSubgraph_insert (C : G.EdgeLabeling K) (c : K) (S : Set K) :
    C.colorSubgraph (insert c S) = C.labelGraph c ⊔ C.colorSubgraph S := by
  ext u v
  simp only [colorSubgraph_adj, Set.mem_insert_iff, sup_adj, labelGraph_adj, get_eq]
  refine ⟨fun ⟨h, hc⟩ ↦ hc.elim (fun h1 ↦ Or.inl ⟨h, h1⟩) (fun h2 ↦ Or.inr ⟨h, h2⟩), ?_⟩
  rintro (⟨h, h1⟩ | ⟨h, h2⟩)
  · exact ⟨h, Or.inl h1⟩
  · exact ⟨h, Or.inr h2⟩

/-- `EdgeLabeling.colorSubgraph` preserves binary unions. -/
theorem colorSubgraph_union (C : G.EdgeLabeling K) (S T : Set K) :
    C.colorSubgraph (S ∪ T) = C.colorSubgraph S ⊔ C.colorSubgraph T := by
  ext u v
  simp only [colorSubgraph_adj, Set.mem_union, sup_adj]
  refine ⟨fun ⟨h, hc⟩ ↦ hc.elim (fun h1 ↦ Or.inl ⟨h, h1⟩) (fun h2 ↦ Or.inr ⟨h, h2⟩), ?_⟩
  rintro (⟨h, h1⟩ | ⟨h, h2⟩)
  · exact ⟨h, Or.inl h1⟩
  · exact ⟨h, Or.inr h2⟩

/-- `EdgeLabeling.colorSubgraph` preserves binary intersections. -/
theorem colorSubgraph_inter (C : G.EdgeLabeling K) (S T : Set K) :
    C.colorSubgraph (S ∩ T) = C.colorSubgraph S ⊓ C.colorSubgraph T := by
  ext u v
  simp only [colorSubgraph_adj, Set.mem_inter_iff, inf_adj]
  exact ⟨fun ⟨h, h1, h2⟩ ↦ ⟨⟨h, h1⟩, ⟨h, h2⟩⟩, fun ⟨⟨h, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨h, h1, h2⟩⟩

/-- Monotonicity of `EdgeLabeling.colorSubgraph` in the color subset `S`. -/
@[gcongr, mono]
theorem colorSubgraph_mono (C : G.EdgeLabeling K) {S T : Set K} (hST : S ⊆ T) :
    C.colorSubgraph S ≤ C.colorSubgraph T :=
  fun _ _ ⟨h, hc⟩ ↦ ⟨h, hST hc⟩

/-- `EdgeLabeling.colorSubgraph` preserves set differences. -/
theorem colorSubgraph_sdiff (C : G.EdgeLabeling K) (S T : Set K) :
    C.colorSubgraph (S \ T) = C.colorSubgraph S \ C.colorSubgraph T := by
  ext u v
  simp only [colorSubgraph_adj, Set.mem_sdiff, sdiff_adj, not_exists]
  exact ⟨fun ⟨h, hS, hT⟩ ↦ ⟨⟨h, hS⟩, fun _ ↦ hT⟩, fun ⟨⟨h, hS⟩, hT⟩ ↦ ⟨h, hS, hT h⟩⟩

/-- Complementing the color subset subtracts `C.colorSubgraph S` from `G`. -/
theorem colorSubgraph_compl (C : G.EdgeLabeling K) (S : Set K) :
    C.colorSubgraph Sᶜ = G \ C.colorSubgraph S := by
  rw [Set.compl_eq_univ_sdiff, colorSubgraph_sdiff, colorSubgraph_univ]

/-- `C.colorSubgraph S` is the supremum of the monochromatic subgraphs `C.labelGraph c` over
`c ∈ S`. -/
theorem colorSubgraph_eq_iSup_labelGraph (C : G.EdgeLabeling K) (S : Set K) :
    C.colorSubgraph S = ⨆ c ∈ S, C.labelGraph c := by
  ext u v
  simp only [colorSubgraph_adj, iSup_adj, labelGraph_adj, get_eq]
  exact ⟨fun ⟨h, hc⟩ ↦ ⟨C ⟨s(u, v), h⟩, hc, h, rfl⟩, fun ⟨c, hc, h, hce⟩ ↦ ⟨h, hce ▸ hc⟩⟩

/-- Disjoint color subsets produce edge-disjoint spanning subgraphs. -/
theorem disjoint_colorSubgraph (C : G.EdgeLabeling K) {S T : Set K} (hST : Disjoint S T) :
    Disjoint (C.colorSubgraph S) (C.colorSubgraph T) := by
  rw [disjoint_iff, ← colorSubgraph_inter, hST.inter_eq, colorSubgraph_empty]

/-- Post-composing an edge labeling with `g : K → K'` pulls back color-subset subgraphs by
preimage. -/
theorem colorSubgraph_compRight (C : G.EdgeLabeling K) (g : K → K') (T : Set K') :
    (C.compRight g).colorSubgraph T = C.colorSubgraph (g ⁻¹' T) := by
  ext u v
  simp

/-- Adjacency characterization of color-subset subgraphs under a graph-homomorphism pullback. -/
theorem colorSubgraph_pullback_hom_adj (C : G.EdgeLabeling K) (f : G' →g G) (S : Set K)
    (x y : V') :
    ((C.pullback f).colorSubgraph S).Adj x y ↔
      G'.Adj x y ∧ (C.colorSubgraph S).Adj (f x) (f y) := by
  simp only [colorSubgraph_adj]
  refine ⟨fun ⟨h, hc⟩ ↦ ⟨h, f.map_adj h, ?_⟩, fun ⟨h, _, hc⟩ ↦ ⟨h, ?_⟩⟩
  · exact hc
  · exact hc

/-- Pulling back an edge labeling along a homomorphism `f : G' →g G` intersects `G'` with the
graph comap of `C.colorSubgraph S`. -/
theorem colorSubgraph_pullback_hom (C : G.EdgeLabeling K) (f : G' →g G) (S : Set K) :
    (C.pullback f).colorSubgraph S = G' ⊓ (C.colorSubgraph S).comap f := by
  ext x y
  rw [colorSubgraph_pullback_hom_adj, inf_adj, comap_adj]

/-- Pulling back an edge labeling along a graph embedding `f : G' ↪g G` commutes with
`colorSubgraph` and `SimpleGraph.comap`. -/
theorem colorSubgraph_pullback_embedding (C : G.EdgeLabeling K) (f : G' ↪g G) (S : Set K) :
    (C.pullback f.toHom).colorSubgraph S = (C.colorSubgraph S).comap f := by
  ext x y
  rw [colorSubgraph_pullback_hom_adj, comap_adj, RelEmbedding.coe_toRelHom]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨?_, h⟩⟩
  exact f.map_rel_iff.mp ((C.colorSubgraph_le S) h)

/-- Restricting an edge labeling to an induced subgraph `G.induce U` commutes with
`colorSubgraph` and `SimpleGraph.induce`. -/
theorem colorSubgraph_pullback_induce (C : G.EdgeLabeling K) (U : Set V) (S : Set K) :
    (C.pullback (Embedding.induce U).toHom).colorSubgraph S = (C.colorSubgraph S).induce U :=
  C.colorSubgraph_pullback_embedding (Embedding.induce U) S

/-- Adjacency characterization of `colorSubgraph` for a coloring induced by
`EdgeLabeling.ofSym2`. -/
theorem ofSym2_colorSubgraph_adj (G : SimpleGraph V) (c₀ : Sym2 V → K) (S : Set K) (u v : V) :
    ((EdgeLabeling.ofSym2 G c₀).colorSubgraph S).Adj u v ↔ G.Adj u v ∧ c₀ s(u, v) ∈ S := by
  simp only [colorSubgraph_adj, ofSym2_get]
  exact ⟨fun ⟨h, hc⟩ ↦ ⟨h, hc⟩, fun ⟨h, hc⟩ ↦ ⟨h, hc⟩⟩

end ColorSubgraph

end EdgeLabeling

namespace TopEdgeLabeling

variable {V V' K : Type*}

/-- Adjacency characterization for `EdgeLabeling.colorSubgraph` on a complete graph. -/
theorem colorSubgraph_adj {C : TopEdgeLabeling V K} {S : Set K} {u v : V} :
    (C.colorSubgraph S).Adj u v ↔ ∃ h : u ≠ v, C.get u v h ∈ S :=
  EdgeLabeling.colorSubgraph_adj

/-- On a complete graph, the subgraph of complementary colors `Sᶜ` is the graph complement of
`C.colorSubgraph S`. -/
theorem colorSubgraph_compl (C : TopEdgeLabeling V K) (S : Set K) :
    C.colorSubgraph Sᶜ = (C.colorSubgraph S)ᶜ := by
  ext u v
  simp only [EdgeLabeling.colorSubgraph_adj, top_adj, Set.mem_compl_iff, compl_adj, not_exists]
  exact ⟨fun ⟨hne, hS⟩ ↦ ⟨hne, fun _ ↦ hS⟩, fun ⟨hne, hS⟩ ↦ ⟨hne, hS hne⟩⟩

/-- Pulling back a complete-graph edge labeling along an embedding `f : V' ↪ V` commutes with
`colorSubgraph` and `SimpleGraph.comap`. -/
theorem colorSubgraph_pullback (C : TopEdgeLabeling V K) (f : V' ↪ V) (S : Set K) :
    (C.pullback f).colorSubgraph S = (C.colorSubgraph S).comap f := by
  ext x y
  simp only [EdgeLabeling.colorSubgraph_pullback_hom_adj, top_adj, comap_adj]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨f.injective.ne_iff.mp ((C.colorSubgraph_le S) h), h⟩⟩

end TopEdgeLabeling

/-! ### 2. Isolated-Vertex and Spanning-Tree Color-Budget Bridges -/

namespace EdgeLabeling

section IsolatedAndSpanningTree

variable {V K : Type*} {G : SimpleGraph V}

/-- A vertex `v` has a neighbor in `C.colorSubgraph S` if and only if some incident color at `v`
belongs to `S`. -/
theorem exists_adj_colorSubgraph_iff {C : G.EdgeLabeling K} {S : Set K} {v : V} :
    (∃ w : V, (C.colorSubgraph S).Adj v w) ↔ (C.incidentColorSet v ∩ S).Nonempty := by
  constructor
  · rintro ⟨w, h, hc⟩
    exact ⟨C.get v w h, C.mem_incidentColorSet_of_adj h, hc⟩
  · rintro ⟨c, ⟨w, h, rfl⟩, hc⟩
    exact ⟨w, h, hc⟩

/-- `C.colorSubgraph S` has no isolated vertices if and only if `S` hits every vertex's incident
color set. -/
theorem hasNoIsolatedVertices_colorSubgraph_iff {C : G.EdgeLabeling K} {S : Set K} :
    (C.colorSubgraph S).HasNoIsolatedVertices ↔ ∀ v : V, (C.incidentColorSet v ∩ S).Nonempty := by
  rw [hasNoIsolatedVertices_iff]
  exact forall_congr' fun _ ↦ exists_adj_colorSubgraph_iff

/-- Any connected finite simple graph admits a color subset of size at most `Fintype.card V - 1`
spanning a connected subgraph (realized by the edge colors of a spanning tree). -/
theorem exists_colorSubgraph_connected_card_le_sub_one [Fintype V] (C : G.EdgeLabeling K)
    (hG : G.Connected) :
    ∃ S : Finset K, S.card ≤ Fintype.card V - 1 ∧ (C.colorSubgraph (S : Set K)).Connected := by
  classical
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  have : DecidableRel T.Adj := Classical.decRel T.Adj
  have : Fintype T.edgeSet := Fintype.ofFinite T.edgeSet
  let S : Finset K := T.edgeFinset.attach.image fun e ↦
    C ⟨e.val, edgeSet_mono hTG (mem_edgeFinset.mp e.property)⟩
  refine ⟨S, ?_, ?_⟩
  · calc S.card ≤ T.edgeFinset.attach.card := Finset.card_image_le
      _ = #T.edgeFinset := Finset.card_attach
      _ = Fintype.card V - 1 := by
          have hcard := hT.card_edgeFinset
          omega
  · refine hT.connected.mono fun u v huv ↦ ?_
    have hmem : s(u, v) ∈ T.edgeFinset := mem_edgeFinset.mpr huv
    refine colorSubgraph_adj.mpr ⟨hTG huv, Finset.mem_coe.mpr ?_⟩
    exact Finset.mem_image.mpr ⟨⟨s(u, v), hmem⟩, Finset.mem_attach _ _, rfl⟩

/-- Any connected simple graph with a finite color palette `K` admits a color subset of size at
most `Fintype.card K` spanning a connected subgraph. -/
theorem exists_colorSubgraph_connected_card_le [Fintype K] (C : G.EdgeLabeling K)
    (hG : G.Connected) :
    ∃ S : Finset K, S.card ≤ Fintype.card K ∧ (C.colorSubgraph (S : Set K)).Connected := by
  refine ⟨Finset.univ, Finset.card_univ.le, ?_⟩
  simpa using hG

end IsolatedAndSpanningTree

end EdgeLabeling

namespace TopEdgeLabeling

/-- On a nonempty finite complete graph, at most `Fintype.card V - 1` colors suffice to span a
connected subgraph. -/
theorem exists_colorSubgraph_connected_card_le_sub_one {V K : Type*} [Fintype V] [Nonempty V]
    (C : TopEdgeLabeling V K) :
    ∃ S : Finset K, S.card ≤ Fintype.card V - 1 ∧ (C.colorSubgraph (S : Set K)).Connected :=
  EdgeLabeling.exists_colorSubgraph_connected_card_le_sub_one C connected_top

end TopEdgeLabeling

/-! ### 3. Erdős–Rado Two-Color Connectivity -/

namespace TopEdgeLabeling

section ErdosRado

variable {V K : Type*}

/-- **Erdős–Rado preconnectivity dichotomy**: for any edge labeling of `⊤ : SimpleGraph V` and any
color subset `S : Set K`, either `C.colorSubgraph S` or `C.colorSubgraph Sᶜ` is preconnected. -/
theorem preconnected_colorSubgraph_or_compl (C : TopEdgeLabeling V K) (S : Set K) :
    (C.colorSubgraph S).Preconnected ∨ (C.colorSubgraph Sᶜ).Preconnected :=
  (C.colorSubgraph S).connected_or_preconnected_compl.elim
    (fun h ↦ Or.inl h.preconnected)
    (fun h ↦ Or.inr (C.colorSubgraph_compl S ▸ h))

/-- **Erdős–Rado connectivity dichotomy**: for any edge labeling of `⊤ : SimpleGraph V` on a
nonempty vertex type and any color subset `S : Set K`, either `C.colorSubgraph S` or
`C.colorSubgraph Sᶜ` is connected. -/
theorem connected_colorSubgraph_or_compl [Nonempty V] (C : TopEdgeLabeling V K) (S : Set K) :
    (C.colorSubgraph S).Connected ∨ (C.colorSubgraph Sᶜ).Connected := by
  rw [colorSubgraph_compl]
  exact (C.colorSubgraph S).connected_or_connected_compl

/-- In any finite-palette edge labeling of the complete graph on a nonempty vertex type `V`, some
color subset of size at most `(Fintype.card K + 1) / 2` spans a connected subgraph. -/
theorem exists_colorSubgraph_connected_card_le_half_add_one [Nonempty V] [Fintype K]
    (C : TopEdgeLabeling V K) :
    ∃ S : Finset K,
      S.card ≤ (Fintype.card K + 1) / 2 ∧ (C.colorSubgraph (S : Set K)).Connected := by
  classical
  obtain ⟨A, -, hAcard⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset K)) (Nat.div_le_self (Fintype.card K) 2)
  rcases C.connected_colorSubgraph_or_compl (A : Set K) with hA | hAc
  · exact ⟨A, by omega, hA⟩
  · refine ⟨Aᶜ, ?_, ?_⟩
    · rw [Finset.card_compl, hAcard]
      omega
    · simpa [Finset.coe_compl] using hAc

end ErdosRado

end TopEdgeLabeling

/-! ### 4. Monochromatic Maximal Forests, Double Counting, and Transversal Gluing -/

namespace EdgeLabeling

section MaximalForestAndGluing

variable {V K : Type*} {G : SimpleGraph V}

/-- Every edge labeling admits a choice of monochromatic spanning forest `F c ≤ C.labelGraph c`
with the same reachability relation as `C.labelGraph c` for every color `c`. -/
theorem exists_maximalForest_labelGraph (C : G.EdgeLabeling K) :
    ∃ F : K → SimpleGraph V, ∀ c : K,
      F c ≤ C.labelGraph c ∧ (F c).IsAcyclic ∧ (F c).Reachable = (C.labelGraph c).Reachable := by
  choose F hF using fun c : K ↦ (C.labelGraph c).exists_isAcyclic_reachable_eq_le
  exact ⟨F, hF⟩

/-- Double-counting bound relating vertex color degrees to the edge counts of monochromatic
spanning forests (or any spanning subgraphs preserving reachability in each color class). -/
theorem sum_colorDegree_le_two_mul_sum_ncard_edgeSet [Fintype V] [Fintype K]
    (C : G.EdgeLabeling K) {F : K → SimpleGraph V}
    (hF : ∀ c : K, F c ≤ C.labelGraph c ∧ (F c).Reachable = (C.labelGraph c).Reachable) :
    ∑ u : V, C.colorDegree u ≤ 2 * ∑ c : K, (F c).edgeSet.ncard := by
  classical
  have hdeg_pos : ∀ u : V, ∀ c ∈ C.incidentColorSet u, 1 ≤ (F c).degree u := by
    intro u c hc
    obtain ⟨v, huv⟩ := mem_incidentColorSet_iff_labelGraph_adj.mp hc
    have hreach : (F c).Reachable u v := (hF c).2.symm ▸ huv.reachable
    have hsupp : u ∈ (F c).support :=
      mem_support_of_reachable ((C.labelGraph c).ne_of_adj huv) hreach
    exact ((F c).degree_pos_iff_mem_support u).mpr hsupp
  have hcol_le : ∀ u : V, C.colorDegree u ≤ ∑ c : K, (F c).degree u := by
    intro u
    let s : Finset K := Finset.univ.filter (· ∈ C.incidentColorSet u)
    have hs : (s : Set K) = C.incidentColorSet u := by
      ext c
      simp [s]
    calc C.colorDegree u = (C.incidentColorSet u).ncard := colorDegree_def C u
      _ = (s : Set K).ncard := by rw [hs]
      _ = s.card := Set.ncard_coe_finset s
      _ = ∑ _c ∈ s, 1 := by simp
      _ ≤ ∑ c ∈ s, (F c).degree u :=
          Finset.sum_le_sum fun c hc ↦ hdeg_pos u c (Finset.mem_filter.mp hc).2
      _ ≤ ∑ c : K, (F c).degree u :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ s)
  calc ∑ u : V, C.colorDegree u
      ≤ ∑ u : V, ∑ c : K, (F c).degree u := Finset.sum_le_sum fun u _ ↦ hcol_le u
    _ = ∑ c : K, ∑ u : V, (F c).degree u := Finset.sum_comm
    _ = ∑ c : K, 2 * #(F c).edgeFinset := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        exact (F c).sum_degrees_eq_twice_card_edges
    _ = 2 * ∑ c : K, (F c).edgeSet.ncard := by
        rw [← Finset.mul_sum]
        refine congrArg (2 * ·) (Finset.sum_congr rfl fun c _ ↦ ?_)
        rw [← coe_edgeFinset, Set.ncard_coe_finset]

/-- Pigeonhole selection of a dense monochromatic spanning forest: if every vertex has color degree
at least `t`, then some color `c` supports an acyclic subgraph `F ≤ C.labelGraph c` with
`Fintype.card V * t ≤ 2 * Fintype.card K * F.edgeSet.ncard` and
`F.edgeSet.ncard + Nat.card F.ConnectedComponent = Fintype.card V`. -/
theorem exists_color_ncard_edgeSet_ge_and_card_connectedComponent [Fintype V] [Fintype K]
    [Nonempty K] (C : G.EdgeLabeling K) {t : ℕ} (ht : ∀ u : V, t ≤ C.colorDegree u) :
    ∃ c : K, ∃ F ≤ C.labelGraph c, F.IsAcyclic ∧
      Fintype.card V * t ≤ 2 * Fintype.card K * F.edgeSet.ncard ∧
      F.edgeSet.ncard + Nat.card F.ConnectedComponent = Fintype.card V := by
  obtain ⟨F, hF⟩ := C.exists_maximalForest_labelGraph
  have hsum : ∑ u : V, C.colorDegree u ≤ 2 * ∑ c : K, (F c).edgeSet.ncard :=
    C.sum_colorDegree_le_two_mul_sum_ncard_edgeSet fun c ↦ ⟨(hF c).1, (hF c).2.2⟩
  have hvt : Fintype.card V * t ≤ 2 * ∑ c : K, (F c).edgeSet.ncard := by
    calc Fintype.card V * t = ∑ _u : V, t := by simp
      _ ≤ ∑ u : V, C.colorDegree u := Finset.sum_le_sum fun u _ ↦ ht u
      _ ≤ 2 * ∑ c : K, (F c).edgeSet.ncard := hsum
  obtain ⟨c, -, hcmax⟩ := Finset.exists_max_image (Finset.univ : Finset K)
    (fun d ↦ (F d).edgeSet.ncard) Finset.univ_nonempty
  have hFsum : ∑ d : K, (F d).edgeSet.ncard ≤ Fintype.card K * (F c).edgeSet.ncard := by
    calc ∑ d : K, (F d).edgeSet.ncard
        ≤ ∑ _d : K, (F c).edgeSet.ncard := Finset.sum_le_sum fun d hd ↦ hcmax d hd
      _ = Fintype.card K * (F c).edgeSet.ncard := by simp
  refine ⟨c, F c, (hF c).1, (hF c).2.1, ?_, ?_⟩
  · calc Fintype.card V * t ≤ 2 * ∑ d : K, (F d).edgeSet.ncard := hvt
      _ ≤ 2 * (Fintype.card K * (F c).edgeSet.ncard) := Nat.mul_le_mul_left 2 hFsum
      _ = 2 * Fintype.card K * (F c).edgeSet.ncard := (Nat.mul_assoc 2 _ _).symm
  · simpa [Nat.card_eq_fintype_card] using (hF c).2.1.ncard_edgeSet_add_card_connectedComponent

/-- **Transversal preconnectivity gluing**: if `F ≤ C.colorSubgraph S₀` reaches a transversal
`X : Set V` from every vertex and the pullback `S₁`-subgraph on `X` is preconnected, then
`C.colorSubgraph (S₀ ∪ S₁)` is preconnected. -/
theorem preconnected_colorSubgraph_union_of_transversal {C : G.EdgeLabeling K}
    {F : SimpleGraph V} {S₀ S₁ : Set K} {X : Set V}
    (hF : F ≤ C.colorSubgraph S₀) (hX : ∀ v : V, ∃ x ∈ X, F.Reachable v x)
    (hconn : ((C.pullback (Embedding.induce X).toHom).colorSubgraph S₁).Preconnected) :
    (C.colorSubgraph (S₀ ∪ S₁)).Preconnected := by
  intro u v
  obtain ⟨x, hx, hux⟩ := hX u
  obtain ⟨y, hy, hvy⟩ := hX v
  have hle₀ : F ≤ C.colorSubgraph (S₀ ∪ S₁) :=
    hF.trans (colorSubgraph_mono C Set.subset_union_left)
  have hux' : (C.colorSubgraph (S₀ ∪ S₁)).Reachable u x := hux.mono hle₀
  have hyv' : (C.colorSubgraph (S₀ ∪ S₁)).Reachable y v := (hvy.mono hle₀).symm
  let hhom : ((C.pullback (Embedding.induce X).toHom).colorSubgraph S₁) →g
      C.colorSubgraph (S₀ ∪ S₁) :=
    { toFun := Subtype.val
      map_rel' := by
        intro a b hab
        rw [colorSubgraph_pullback_hom_adj] at hab
        exact colorSubgraph_mono C Set.subset_union_right hab.2 }
  have hxy' : (C.colorSubgraph (S₀ ∪ S₁)).Reachable x y :=
    (hconn ⟨x, hx⟩ ⟨y, hy⟩).map hhom
  exact hux'.trans (hxy'.trans hyv')

/-- **Transversal connectivity gluing**: if `F ≤ C.colorSubgraph S₀` reaches a transversal
`X : Set V` from every vertex and the pullback `S₁`-subgraph on `X` is connected, then
`C.colorSubgraph (S₀ ∪ S₁)` is connected. -/
theorem connected_colorSubgraph_union_of_transversal {C : G.EdgeLabeling K}
    {F : SimpleGraph V} {S₀ S₁ : Set K} {X : Set V}
    (hF : F ≤ C.colorSubgraph S₀) (hX : ∀ v : V, ∃ x ∈ X, F.Reachable v x)
    (hconn : ((C.pullback (Embedding.induce X).toHom).colorSubgraph S₁).Connected) :
    (C.colorSubgraph (S₀ ∪ S₁)).Connected :=
  have : Nonempty V := ⟨hconn.nonempty.some.val⟩
  ⟨preconnected_colorSubgraph_union_of_transversal hF hX hconn.preconnected⟩

end MaximalForestAndGluing

end EdgeLabeling

namespace TopEdgeLabeling

/-- If a spanning subgraph `H ≤ C.colorSubgraph S` in a complete-graph edge labeling has at most
`2` connected components, inserting at most one additional color produces a connected subgraph. -/
theorem exists_insert_connected_of_card_connectedComponent_le_two {V K : Type*}
    [Nonempty V] [Nonempty K] (C : TopEdgeLabeling V K) {H : SimpleGraph V} {S : Set K}
    (hH : H ≤ C.colorSubgraph S) [Finite H.ConnectedComponent]
    (hcard : Nat.card H.ConnectedComponent ≤ 2) :
    ∃ c : K, (C.colorSubgraph (insert c S)).Connected := by
  classical
  have hpos : 0 < Nat.card H.ConnectedComponent := Nat.card_pos
  rcases Nat.lt_or_eq_of_le hcard with hlt | heq
  · have h1 : Nat.card H.ConnectedComponent = 1 := by omega
    have hHconn : H.Connected := card_connectedComponent_eq_one_iff.mp h1
    obtain ⟨c⟩ := ‹Nonempty K›
    exact ⟨c, hHconn.mono (hH.trans (EdgeLabeling.colorSubgraph_mono C (Set.subset_insert c S)))⟩
  · have := Fintype.ofFinite H.ConnectedComponent
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_two] at heq
    obtain ⟨A, B, hAB, hAB_eq⟩ := heq
    obtain ⟨a, ha⟩ := A.nonempty_supp
    obtain ⟨b, hb⟩ := B.nonempty_supp
    have ha_mk : H.connectedComponentMk a = A := (A.mem_supp_iff a).mp ha
    have hb_mk : H.connectedComponentMk b = B := (B.mem_supp_iff b).mp hb
    have hab : a ≠ b := by
      rintro rfl
      exact hAB (ha_mk.symm.trans hb_mk)
    let c : K := C.get a b hab
    refine ⟨c, ?_⟩
    have hle : H ≤ C.colorSubgraph (insert c S) :=
      hH.trans (EdgeLabeling.colorSubgraph_mono C (Set.subset_insert c S))
    have hadj : (C.colorSubgraph (insert c S)).Adj a b :=
      EdgeLabeling.colorSubgraph_adj.mpr ⟨hab, Set.mem_insert c S⟩
    have hreach_a : ∀ u : V, (C.colorSubgraph (insert c S)).Reachable u a := by
      intro u
      have hmem : H.connectedComponentMk u ∈ ({A, B} : Finset H.ConnectedComponent) := by
        rw [← hAB_eq]
        exact Finset.mem_univ _
      rcases Finset.mem_insert.mp hmem with huA | huB
      · exact (ConnectedComponent.exact (huA.trans ha_mk.symm)).mono hle
      · have huB' : H.connectedComponentMk u = B := Finset.mem_singleton.mp huB
        exact ((ConnectedComponent.exact (huB'.trans hb_mk.symm)).mono hle).trans
          hadj.symm.reachable
    exact ⟨fun u v ↦ (hreach_a u).trans (hreach_a v).symm⟩

end TopEdgeLabeling

/-! ### 5. Nontrivial Separation Witnesses on K₃ -/

namespace TopEdgeLabeling

section Witnesses

/-- Rainbow $3$-edge-coloring of $K_3$ on `Fin 3`, assigning color `-(x + y)` to edge `{x, y}`. -/
def finThreeRainbowColoring : TopEdgeLabeling (Fin 3) (Fin 3) :=
  EdgeLabeling.mk (fun x y _ ↦ -(x + y)) (fun x y _ ↦ by rw [add_comm])

/-- Definitional expansion of `TopEdgeLabeling.finThreeRainbowColoring`. -/
lemma finThreeRainbowColoring_def :
    finThreeRainbowColoring =
      EdgeLabeling.mk (fun x y _ ↦ -(x + y)) (fun x y _ ↦ by rw [add_comm]) := rfl

/-- Evaluation of `TopEdgeLabeling.finThreeRainbowColoring` on adjacent vertices of $K_3$. -/
@[simp, grind =]
theorem finThreeRainbowColoring_get (x y : Fin 3) (h : x ≠ y) :
    finThreeRainbowColoring.get x y h = -(x + y) :=
  rfl

/-- Under the rainbow $3$-edge-coloring of $K_3$, every singleton color subgraph has an isolated
vertex (fails `HasNoIsolatedVertices`). -/
theorem not_hasNoIsolatedVertices_colorSubgraph_singleton_fin_three (c : Fin 3) :
    ¬ (finThreeRainbowColoring.colorSubgraph ({c} : Set (Fin 3))).HasNoIsolatedVertices := by
  intro hiso
  rw [EdgeLabeling.hasNoIsolatedVertices_colorSubgraph_iff] at hiso
  obtain ⟨d, hd_inc, hd_eq⟩ := hiso c
  rw [Set.mem_singleton_iff] at hd_eq
  subst hd_eq
  obtain ⟨u, hu_ne, hu_col⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hd_inc
  rw [top_adj] at hu_ne
  rw [finThreeRainbowColoring_get d u hu_ne] at hu_col
  fin_cases d <;> fin_cases u <;>
    first
    | exact absurd rfl hu_ne
    | exact absurd hu_col (by decide)

/-- Under the rainbow $3$-edge-coloring of $K_3$, no single color connects $K_3$. -/
theorem not_connected_colorSubgraph_singleton_fin_three (c : Fin 3) :
    ¬ (finThreeRainbowColoring.colorSubgraph ({c} : Set (Fin 3))).Connected := by
  intro hconn
  have hiso :
      (finThreeRainbowColoring.colorSubgraph ({c} : Set (Fin 3))).HasNoIsolatedVertices := by
    rw [hasNoIsolatedVertices_iff]
    intro v
    exact (mem_support _).mp (hconn.preconnected.support_eq_univ ▸ Set.mem_univ v)
  exact not_hasNoIsolatedVertices_colorSubgraph_singleton_fin_three c hiso

/-- Under the rainbow $3$-edge-coloring of $K_3$, the two-color subgraph `colorSubgraph {0, 1}`
is connected (witnessing tightness of `(3 + 1) / 2 = 2` and `3 - 1 = 2`). -/
theorem connected_colorSubgraph_pair_fin_three :
    (finThreeRainbowColoring.colorSubgraph ({0, 1} : Set (Fin 3))).Connected := by
  have h02 : (finThreeRainbowColoring.colorSubgraph ({0, 1} : Set (Fin 3))).Adj 0 2 := by
    refine EdgeLabeling.colorSubgraph_adj.mpr ⟨by decide, ?_⟩
    rw [finThreeRainbowColoring_get 0 2 (by decide)]
    decide
  have h12 : (finThreeRainbowColoring.colorSubgraph ({0, 1} : Set (Fin 3))).Adj 1 2 := by
    refine EdgeLabeling.colorSubgraph_adj.mpr ⟨by decide, ?_⟩
    rw [finThreeRainbowColoring_get 1 2 (by decide)]
    decide
  have hreach2 : ∀ u : Fin 3,
      (finThreeRainbowColoring.colorSubgraph ({0, 1} : Set (Fin 3))).Reachable u 2 := by
    intro u
    fin_cases u
    · exact h02.reachable
    · exact h12.reachable
    · exact Reachable.rfl
  exact ⟨fun u v ↦ (hreach2 u).trans (hreach2 v).symm⟩

/-- `[Nontrivial]` separation witness on $K_3$: there exists a rainbow $3$-edge-coloring on
`Fin 3` in which every single color fails both connectivity and isolated-vertex freedom, whereas
the two-color set `{0, 1}` spans a connected subgraph. -/
theorem exists_nontrivial_colorSubgraph_fin_three :
    Nontrivial (Fin 3) ∧
    ∃ C : TopEdgeLabeling (Fin 3) (Fin 3),
      (∀ c : Fin 3, ¬ (C.colorSubgraph ({c} : Set (Fin 3))).HasNoIsolatedVertices) ∧
      (∀ c : Fin 3, ¬ (C.colorSubgraph ({c} : Set (Fin 3))).Connected) ∧
      (C.colorSubgraph ({0, 1} : Set (Fin 3))).Connected :=
  ⟨inferInstance, finThreeRainbowColoring,
    not_hasNoIsolatedVertices_colorSubgraph_singleton_fin_three,
    not_connected_colorSubgraph_singleton_fin_three,
    connected_colorSubgraph_pair_fin_three⟩

end Witnesses

end TopEdgeLabeling

end SimpleGraph
