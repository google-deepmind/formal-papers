module

public import PaperLib.Combinatorics.StructuralDecomposition.Twin
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Sum

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Core Graph Operations: Join, Closed Neighborhoods, Vertex Deletion, and Edge Boundaries

This module develops four fundamental operations on simple graphs over arbitrary vertex types:

1. **Graph join** (`SimpleGraph.CoreOps.graphJoin`): the disjoint union of two simple graphs `G`
   and `H` together with all edges between their vertex sets, including complement duality with
   the disjoint union `G ⊕g H`, structural isomorphisms, connectivity and diameter bounds, degree
   and edge counts, and exact formulas for clique, independence, and chromatic numbers.
2. **Closed neighborhoods and true twins** (`SimpleGraph.CoreOps.closedNeighborSetOf`,
   `SimpleGraph.CoreOps.closedNeighborFinsetOf`, `SimpleGraph.CoreOps.IsTrueTwin`): closed
   neighborhood sets and finsets, their relation to metric balls of radius `2`, the reflexive
   true-twin equivalence relation (factored onto `SimpleGraph.IsTrueTwin`), twin-swap
   automorphisms, and complement duality with open neighborhoods.
3. **Induced vertex deletion** (`SimpleGraph.CoreOps.deleteVert`): deleting a single vertex via
   the induced subgraph on its complement, degree and edge-count identities, and monotonicity /
   stability bounds for clique, independence, and chromatic numbers.
4. **Edge boundary** (`SimpleGraph.CoreOps.edgeBoundaryFinset`): the finite set of edges crossing
   a vertex cut, its identification with `SimpleGraph.between`, degree-sum decomposition, and
   submodularity of cut size.
-/

public section

open scoped Finset SimpleGraph

namespace SimpleGraph.CoreOps

universe u v w u' v'

/-! ### 1. Graph Join -/

section GraphJoin

variable {V : Type u} {W : Type v} {U : Type w} {V' : Type u'} {W' : Type v'}

/-- The join of two simple graphs `G` on `V` and `H` on `W` is the simple graph on `V ⊕ W`
containing `G` on `V`, `H` on `W`, and all cross edges between `V` and `W`. -/
def graphJoin (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inr u, .inr v => H.Adj u v
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
  symm := ⟨by
    rintro (u | u) (v | v) h
    · exact h.symm
    · trivial
    · trivial
    · exact h.symm⟩
  loopless := ⟨by
    rintro (u | u) h
    · exact G.loopless.irrefl u h
    · exact H.loopless.irrefl u h⟩

/-- Left-side adjacency in `graphJoin G H` coincides with adjacency in `G`. -/
@[simp, grind =]
theorem graphJoin_adj_inl_inl (G : SimpleGraph V) (H : SimpleGraph W) (u v : V) :
    (graphJoin G H).Adj (.inl u) (.inl v) ↔ G.Adj u v := by
  rfl

/-- Right-side adjacency in `graphJoin G H` coincides with adjacency in `H`. -/
@[simp, grind =]
theorem graphJoin_adj_inr_inr (G : SimpleGraph V) (H : SimpleGraph W) (u v : W) :
    (graphJoin G H).Adj (.inr u) (.inr v) ↔ H.Adj u v := by
  rfl

/-- Every left vertex is adjacent to every right vertex in `graphJoin G H`. -/
@[simp, grind .]
theorem graphJoin_adj_inl_inr (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (w : W) :
    (graphJoin G H).Adj (.inl u) (.inr w) := by
  trivial

/-- Every right vertex is adjacent to every left vertex in `graphJoin G H`. -/
@[simp, grind .]
theorem graphJoin_adj_inr_inl (G : SimpleGraph V) (H : SimpleGraph W) (w : W) (u : V) :
    (graphJoin G H).Adj (.inr w) (.inl u) := by
  trivial

/-- Decidability of adjacency in `graphJoin G H` from decidability in `G` and `H`. -/
instance instDecidableRelGraphJoinAdj {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (graphJoin G H).Adj :=
  fun x y ↦
    match x, y with
    | .inl u, .inl v =>
      decidable_of_iff (G.Adj u v) (graphJoin_adj_inl_inl G H u v).symm
    | .inr u, .inr v =>
      decidable_of_iff (H.Adj u v) (graphJoin_adj_inr_inr G H u v).symm
    | .inl u, .inr w => isTrue (graphJoin_adj_inl_inr G H u w)
    | .inr w, .inl u => isTrue (graphJoin_adj_inr_inl G H w u)

/-- The join `graphJoin G H` is the supremum of the disjoint union `G ⊕g H` and the complete
bipartite graph on `V` and `W`. -/
theorem graphJoin_eq_sum_sup_completeBipartite (G : SimpleGraph V) (H : SimpleGraph W) :
    graphJoin G H = (G ⊕g H) ⊔ completeBipartiteGraph V W := by
  ext (u | u) (v | v) <;> simp [completeBipartiteGraph]

/-- The join of two empty graphs is the complete bipartite graph. -/
theorem graphJoin_bot_bot :
    graphJoin (⊥ : SimpleGraph V) (⊥ : SimpleGraph W) = completeBipartiteGraph V W := by
  ext (u | u) (v | v) <;> simp [completeBipartiteGraph]

/-- The join of two complete graphs is the complete graph on the sum type. -/
theorem graphJoin_top_top :
    graphJoin (⊤ : SimpleGraph V) (⊤ : SimpleGraph W) = (⊤ : SimpleGraph (V ⊕ W)) := by
  ext (u | u) (v | v) <;> simp

/-- The complement of a graph join is the disjoint union of the complements. -/
theorem compl_graphJoin (G : SimpleGraph V) (H : SimpleGraph W) :
    (graphJoin G H)ᶜ = Gᶜ ⊕g Hᶜ := by
  ext (u | u) (v | v) <;> simp [SimpleGraph.compl_adj]

/-- The complement of a disjoint union is the join of the complements. -/
theorem compl_sum_eq_graphJoin_compl (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H)ᶜ = graphJoin Gᶜ Hᶜ := by
  ext (u | u) (v | v) <;> simp [SimpleGraph.compl_adj]

/-- Canonical graph isomorphism `(graphJoin G H)ᶜ ≃g Gᶜ ⊕g Hᶜ`. -/
def complGraphJoinIso (G : SimpleGraph V) (H : SimpleGraph W) :
    (graphJoin G H)ᶜ ≃g Gᶜ ⊕g Hᶜ where
  toEquiv := Equiv.refl (V ⊕ W)
  map_rel_iff' := by
    intro x y
    change (Gᶜ ⊕g Hᶜ).Adj x y ↔ (graphJoin G H)ᶜ.Adj x y
    rw [compl_graphJoin]

/-- The underlying map of `complGraphJoinIso` is the identity. -/
@[simp]
theorem complGraphJoinIso_apply (G : SimpleGraph V) (H : SimpleGraph W) (x : V ⊕ W) :
    complGraphJoinIso G H x = x := by
  rfl

/-- Commutativity isomorphism `graphJoin G H ≃g graphJoin H G`. -/
def graphJoinComm (G : SimpleGraph V) (H : SimpleGraph W) :
    graphJoin G H ≃g graphJoin H G where
  toEquiv := Equiv.sumComm V W
  map_rel_iff' := by
    rintro (u | u) (v | v) <;> simp

/-- Action of `graphJoinComm` on vertices. -/
@[simp]
theorem graphJoinComm_apply (G : SimpleGraph V) (H : SimpleGraph W) (x : V ⊕ W) :
    graphJoinComm G H x = Equiv.sumComm V W x := by
  rfl

/-- Associativity isomorphism `graphJoin (graphJoin G H) K ≃g graphJoin G (graphJoin H K)`. -/
def graphJoinAssoc (G : SimpleGraph V) (H : SimpleGraph W) (K : SimpleGraph U) :
    graphJoin (graphJoin G H) K ≃g graphJoin G (graphJoin H K) where
  toEquiv := Equiv.sumAssoc V W U
  map_rel_iff' := by
    rintro ((u | u) | u) ((v | v) | v) <;> simp

/-- Action of `graphJoinAssoc` on vertices. -/
@[simp]
theorem graphJoinAssoc_apply (G : SimpleGraph V) (H : SimpleGraph W) (K : SimpleGraph U)
    (x : (V ⊕ W) ⊕ U) :
    graphJoinAssoc G H K x = Equiv.sumAssoc V W U x := by
  rfl

/-- Functoriality of `graphJoin` under graph isomorphisms. -/
def graphJoinCongr {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'}
    (e₁ : G ≃g G') (e₂ : H ≃g H') :
    graphJoin G H ≃g graphJoin G' H' where
  toEquiv := Equiv.sumCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' := by
    rintro (u | u) (v | v) <;> simp [e₁.map_rel_iff, e₂.map_rel_iff]

/-- Action of `graphJoinCongr` on vertices. -/
@[simp]
theorem graphJoinCongr_apply {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'}
    (e₁ : G ≃g G') (e₂ : H ≃g H') (x : V ⊕ W) :
    graphJoinCongr e₁ e₂ x = Equiv.sumCongr e₁.toEquiv e₂.toEquiv x := by
  rfl

/-- Canonical induced embedding of the left factor into `graphJoin G H`. -/
def graphJoinInl (G : SimpleGraph V) (H : SimpleGraph W) : G ↪g graphJoin G H where
  toEmbedding := Function.Embedding.inl
  map_rel_iff' := by
    intro u v
    exact graphJoin_adj_inl_inl G H u v

/-- Action of `graphJoinInl` on vertices. -/
@[simp]
theorem graphJoinInl_apply (G : SimpleGraph V) (H : SimpleGraph W) (v : V) :
    graphJoinInl G H v = Sum.inl v := by
  rfl

/-- Canonical induced embedding of the right factor into `graphJoin G H`. -/
def graphJoinInr (G : SimpleGraph V) (H : SimpleGraph W) : H ↪g graphJoin G H where
  toEmbedding := Function.Embedding.inr
  map_rel_iff' := by
    intro u v
    exact graphJoin_adj_inr_inr G H u v

/-- Action of `graphJoinInr` on vertices. -/
@[simp]
theorem graphJoinInr_apply (G : SimpleGraph V) (H : SimpleGraph W) (w : W) :
    graphJoinInr G H w = Sum.inr w := by
  rfl

/-- In the join of two nonempty graphs, any two vertices lie at extended distance at most `2`. -/
theorem edist_graphJoin_le_two [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) (x y : V ⊕ W) :
    (graphJoin G H).edist x y ≤ 2 := by
  rcases x with u | u <;> rcases y with v | v
  · obtain ⟨w⟩ := ‹Nonempty W›
    let p : (graphJoin G H).Walk (.inl u) (.inl v) :=
      .cons (graphJoin_adj_inl_inr G H u w) (.cons (graphJoin_adj_inr_inl G H w v) .nil)
    exact (SimpleGraph.edist_le p).trans (by simp [p])
  · rw [SimpleGraph.edist_eq_one_iff_adj.mpr (graphJoin_adj_inl_inr G H u v)]
    exact one_le_two
  · rw [SimpleGraph.edist_eq_one_iff_adj.mpr (graphJoin_adj_inr_inl G H u v)]
    exact one_le_two
  · obtain ⟨a⟩ := ‹Nonempty V›
    let p : (graphJoin G H).Walk (.inr u) (.inr v) :=
      .cons (graphJoin_adj_inr_inl G H u a) (.cons (graphJoin_adj_inl_inr G H a v) .nil)
    exact (SimpleGraph.edist_le p).trans (by simp [p])

/-- The join of two nonempty graphs has extended diameter at most `2`. -/
theorem ediam_graphJoin_le_two [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (graphJoin G H).ediam ≤ 2 :=
  SimpleGraph.ediam_le_of_edist_le (edist_graphJoin_le_two G H)

/-- The join of two nonempty graphs is connected. -/
theorem connected_graphJoin [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (graphJoin G H).Connected :=
  SimpleGraph.connected_of_ediam_ne_top <|
    ne_top_of_le_ne_top (by simp) (ediam_graphJoin_le_two G H)

/-- The neighborhood of a left vertex in `graphJoin G H` consists of its `G`-neighbors together
with all right vertices. -/
theorem neighborSet_graphJoin_inl (G : SimpleGraph V) (H : SimpleGraph W) (v : V) :
    (graphJoin G H).neighborSet (.inl v) = Sum.inl '' G.neighborSet v ∪ Set.range Sum.inr := by
  ext (u | w) <;> simp

/-- The neighborhood of a right vertex in `graphJoin G H` consists of all left vertices together
with its `H`-neighbors. -/
theorem neighborSet_graphJoin_inr (G : SimpleGraph V) (H : SimpleGraph W) (w : W) :
    (graphJoin G H).neighborSet (.inr w) = Set.range Sum.inl ∪ Sum.inr '' H.neighborSet w := by
  ext (u | z) <;> simp

private def neighborSetGraphJoinInlEquiv (G : SimpleGraph V) (H : SimpleGraph W) (v : V) :
    (graphJoin G H).neighborSet (.inl v) ≃ G.neighborSet v ⊕ W where
  toFun
    | ⟨.inl u, hu⟩ => .inl ⟨u, (graphJoin_adj_inl_inl G H v u).mp hu⟩
    | ⟨.inr w, _⟩ => .inr w
  invFun
    | .inl ⟨u, hu⟩ => ⟨.inl u, (graphJoin_adj_inl_inl G H v u).mpr hu⟩
    | .inr w => ⟨.inr w, graphJoin_adj_inl_inr G H v w⟩
  left_inv := by rintro ⟨u | w, hu⟩ <;> rfl
  right_inv := by rintro (⟨u, hu⟩ | w) <;> rfl

private def neighborSetGraphJoinInrEquiv (G : SimpleGraph V) (H : SimpleGraph W) (w : W) :
    (graphJoin G H).neighborSet (.inr w) ≃ H.neighborSet w ⊕ V where
  toFun
    | ⟨.inl u, _⟩ => .inr u
    | ⟨.inr z, hz⟩ => .inl ⟨z, (graphJoin_adj_inr_inr G H w z).mp hz⟩
  invFun
    | .inl ⟨z, hz⟩ => ⟨.inr z, (graphJoin_adj_inr_inr G H w z).mpr hz⟩
    | .inr u => ⟨.inl u, graphJoin_adj_inr_inl G H w u⟩
  left_inv := by rintro ⟨u | z, hz⟩ <;> rfl
  right_inv := by rintro (⟨z, hz⟩ | u) <;> rfl

/-- The degree of a left vertex in `graphJoin G H` is its degree in `G` plus `|W|`. -/
theorem degree_graphJoin_inl [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (v : V) :
    (graphJoin G H).degree (.inl v) = G.degree v + Fintype.card W := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree,
    Fintype.card_congr (neighborSetGraphJoinInlEquiv G H v), Fintype.card_sum]

/-- The degree of a right vertex in `graphJoin G H` is its degree in `H` plus `|V|`. -/
theorem degree_graphJoin_inr [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (w : W) :
    (graphJoin G H).degree (.inr w) = H.degree w + Fintype.card V := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree,
    Fintype.card_congr (neighborSetGraphJoinInrEquiv G H w), Fintype.card_sum]

/-- The edge count of `graphJoin G H` equals `|E(G)| + |E(H)| + |V| · |W|`. -/
theorem card_edgeFinset_graphJoin [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    #(graphJoin G H).edgeFinset =
      #G.edgeFinset + #H.edgeFinset + Fintype.card V * Fintype.card W := by
  have hsum := (graphJoin G H).sum_degrees_eq_twice_card_edges
  have hG := G.sum_degrees_eq_twice_card_edges
  have hH := H.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hsum
  simp only [degree_graphJoin_inl, degree_graphJoin_inr, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, hG, hH] at hsum
  have hmul : Fintype.card W * Fintype.card V = Fintype.card V * Fintype.card W := mul_comm _ _
  omega

/-- A subset of `V ⊕ W` is a clique in `graphJoin G H` if and only if its left and right
preimages are cliques in `G` and `H`, respectively. -/
theorem isClique_graphJoin_iff (G : SimpleGraph V) (H : SimpleGraph W) (s : Set (V ⊕ W)) :
    (graphJoin G H).IsClique s ↔
      G.IsClique (Sum.inl ⁻¹' s) ∧ H.IsClique (Sum.inr ⁻¹' s) := by
  constructor
  · intro hs
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      have := hs hu hv (fun h ↦ huv (Sum.inl.inj h))
      simpa using this
    · intro u hu v hv huv
      have := hs hu hv (fun h ↦ huv (Sum.inr.inj h))
      simpa using this
  · rintro ⟨hV, hW⟩ (u | u) hu (v | v) hv huv
    · exact (graphJoin_adj_inl_inl G H u v).mpr (hV hu hv (fun h ↦ huv (congrArg Sum.inl h)))
    · exact graphJoin_adj_inl_inr G H u v
    · exact graphJoin_adj_inr_inl G H u v
    · exact (graphJoin_adj_inr_inr G H u v).mpr (hW hu hv (fun h ↦ huv (congrArg Sum.inr h)))

/-- The clique number of `graphJoin G H` is the sum of the clique numbers of `G` and `H`. -/
theorem cliqueNum_graphJoin [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (graphJoin G H).cliqueNum = G.cliqueNum + H.cliqueNum := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (graphJoin G H).exists_isNClique_cliqueNum
    let sV : Finset V := s.preimage Sum.inl (Set.injOn_of_injective Sum.inl_injective)
    let sW : Finset W := s.preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective)
    have hcard : #s = #sV + #sW := by
      have hdisj : Disjoint (sV.map Function.Embedding.inl) (sW.map Function.Embedding.inr) := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_map.mp hx₁ with ⟨a, _, rfl⟩
        rcases Finset.mem_map.mp hx₂ with ⟨b, _, hb⟩
        exact Sum.inl_ne_inr hb.symm
      have hunion : s = sV.map Function.Embedding.inl ∪ sW.map Function.Embedding.inr := by
        ext (u | w) <;> simp [sV, sW]
      rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    have hclq := (isClique_graphJoin_iff G H (s : Set (V ⊕ W))).mp hs.isClique
    have hV : G.IsClique (sV : Set V) := by
      convert hclq.1 using 1
      ext u
      simp [sV]
    have hW : H.IsClique (sW : Set W) := by
      convert hclq.2 using 1
      ext w
      simp [sW]
    rw [← hs.card_eq, hcard]
    exact Nat.add_le_add hV.card_le_cliqueNum hW.card_le_cliqueNum
  · obtain ⟨sV, hsV⟩ := G.exists_isNClique_cliqueNum
    obtain ⟨sW, hsW⟩ := H.exists_isNClique_cliqueNum
    let s : Finset (V ⊕ W) := sV.map Function.Embedding.inl ∪ sW.map Function.Embedding.inr
    have hdisj : Disjoint (sV.map Function.Embedding.inl) (sW.map Function.Embedding.inr) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_map.mp hx₁ with ⟨a, _, rfl⟩
      rcases Finset.mem_map.mp hx₂ with ⟨b, _, hb⟩
      exact Sum.inl_ne_inr hb.symm
    have hs : (graphJoin G H).IsClique (s : Set (V ⊕ W)) := by
      rw [isClique_graphJoin_iff]
      refine ⟨?_, ?_⟩
      · convert hsV.isClique using 1
        ext u
        simp [s]
      · convert hsW.isClique using 1
        ext w
        simp [s]
    have hcard : #s = G.cliqueNum + H.cliqueNum := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
        hsV.card_eq, hsW.card_eq]
    simpa [hcard] using hs.card_le_cliqueNum

/-- An independent set in `graphJoin G H` lies entirely in the left factor or entirely in the
right factor. -/
theorem isIndepSet_graphJoin_iff (G : SimpleGraph V) (H : SimpleGraph W) (s : Set (V ⊕ W)) :
    (graphJoin G H).IsIndepSet s ↔
      (∃ sV : Set V, G.IsIndepSet sV ∧ s = Sum.inl '' sV) ∨
      (∃ sW : Set W, H.IsIndepSet sW ∧ s = Sum.inr '' sW) := by
  constructor
  · intro hs
    by_cases hR : ∃ w : W, Sum.inr w ∈ s
    · right
      obtain ⟨w₀, hw₀⟩ := hR
      refine ⟨Sum.inr ⁻¹' s, ?_, ?_⟩
      · intro w₁ hw₁ w₂ hw₂ hne
        have := hs hw₁ hw₂ (fun h ↦ hne (Sum.inr.inj h))
        simpa using this
      · ext (u | w)
        · simp only [Set.mem_image, Set.mem_preimage, reduceCtorEq, and_false, exists_false,
            iff_false]
          intro hu
          exact hs hu hw₀ Sum.inl_ne_inr (graphJoin_adj_inl_inr G H u w₀)
        · simp
    · left
      push Not at hR
      refine ⟨Sum.inl ⁻¹' s, ?_, ?_⟩
      · intro u₁ hu₁ u₂ hu₂ hne
        have := hs hu₁ hu₂ (fun h ↦ hne (Sum.inl.inj h))
        simpa using this
      · ext (u | w)
        · simp
        · simp [hR w]
  · rintro (⟨sV, hsV, rfl⟩ | ⟨sW, hsW, rfl⟩)
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
      simpa using hsV hu hv (fun h ↦ hne (congrArg Sum.inl h))
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
      simpa using hsW hu hv (fun h ↦ hne (congrArg Sum.inr h))

/-- The independence number of `graphJoin G H` is the maximum of the independence numbers of `G`
and `H`. -/
theorem indepNum_graphJoin [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (graphJoin G H).indepNum = max G.indepNum H.indepNum := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (graphJoin G H).exists_isNIndepSet_indepNum
    rcases (isIndepSet_graphJoin_iff G H (s : Set (V ⊕ W))).mp hs.isIndepSet with
      ⟨sV, hsV, hEq⟩ | ⟨sW, hsW, hEq⟩
    · let t : Finset V := s.preimage Sum.inl (Set.injOn_of_injective Sum.inl_injective)
      have ht_coe : (t : Set V) = sV := by
        ext u
        have hmem := congrArg (fun S : Set (V ⊕ W) ↦ Sum.inl u ∈ S) hEq
        simpa [t] using hmem
      have ht_map : t.map Function.Embedding.inl = s := by
        ext x
        rcases x with u | w
        · simp [t]
        · simp only [Finset.mem_map, Function.Embedding.inl_apply, reduceCtorEq, and_false,
            exists_false, false_iff]
          intro hw
          have hmem : Sum.inr w ∈ (s : Set (V ⊕ W)) := hw
          rw [hEq] at hmem
          rcases hmem with ⟨_, _, hc⟩
          exact Sum.inl_ne_inr hc
      have hcard : #t = (graphJoin G H).indepNum := by
        rw [← hs.card_eq, ← ht_map, Finset.card_map]
      have ht_indep : G.IsIndepSet (t : Set V) := ht_coe.symm ▸ hsV
      exact le_max_of_le_left (hcard ▸ ht_indep.card_le_indepNum)
    · let t : Finset W := s.preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective)
      have ht_coe : (t : Set W) = sW := by
        ext w
        have hmem := congrArg (fun S : Set (V ⊕ W) ↦ Sum.inr w ∈ S) hEq
        simpa [t] using hmem
      have ht_map : t.map Function.Embedding.inr = s := by
        ext x
        rcases x with u | w
        · simp only [Finset.mem_map, Function.Embedding.inr_apply, reduceCtorEq, and_false,
            exists_false, false_iff]
          intro hu
          have hmem : Sum.inl u ∈ (s : Set (V ⊕ W)) := hu
          rw [hEq] at hmem
          rcases hmem with ⟨_, _, hc⟩
          exact Sum.inr_ne_inl hc
        · simp [t]
      have hcard : #t = (graphJoin G H).indepNum := by
        rw [← hs.card_eq, ← ht_map, Finset.card_map]
      have ht_indep : H.IsIndepSet (t : Set W) := ht_coe.symm ▸ hsW
      exact le_max_of_le_right (hcard ▸ ht_indep.card_le_indepNum)
  · apply max_le
    · obtain ⟨sV, hsV⟩ := G.exists_isNIndepSet_indepNum
      let t : Finset (V ⊕ W) := sV.map Function.Embedding.inl
      have hind : (graphJoin G H).IsIndepSet (t : Set (V ⊕ W)) := by
        rw [isIndepSet_graphJoin_iff]
        left
        refine ⟨(sV : Set V), hsV.isIndepSet, ?_⟩
        ext x
        simp [t]
      have hle := hind.card_le_indepNum
      simpa [t, hsV.card_eq] using hle
    · obtain ⟨sW, hsW⟩ := H.exists_isNIndepSet_indepNum
      let t : Finset (V ⊕ W) := sW.map Function.Embedding.inr
      have hind : (graphJoin G H).IsIndepSet (t : Set (V ⊕ W)) := by
        rw [isIndepSet_graphJoin_iff]
        right
        refine ⟨(sW : Set W), hsW.isIndepSet, ?_⟩
        ext x
        simp [t]
      have hle := hind.card_le_indepNum
      simpa [t, hsW.card_eq] using hle

private theorem colorable_graphJoin_iff (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) :
    (graphJoin G H).Colorable k ↔ ∃ m n : ℕ, m + n = k ∧ G.Colorable m ∧ H.Colorable n := by
  classical
  constructor
  · rintro ⟨c⟩
    let A : Finset (Fin k) := Finset.univ.filter fun i ↦ ∃ v : V, c (.inl v) = i
    let B : Finset (Fin k) := Finset.univ.filter fun i ↦ ∃ w : W, c (.inr w) = i
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro i hiA hiB
      rcases (Finset.mem_filter.mp hiA).2 with ⟨v, hv⟩
      rcases (Finset.mem_filter.mp hiB).2 with ⟨w, hw⟩
      exact c.valid (graphJoin_adj_inl_inr G H v w) (hv.trans hw.symm)
    have hle : #A + #B ≤ k := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_univ (A ∪ B)).trans_eq (Fintype.card_fin k)
    have hA : G.Colorable #A := by
      have cG : G.Coloring A := SimpleGraph.Coloring.mk
        (fun v ↦ ⟨c (.inl v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, rfl⟩⟩)
        (fun hadj hEq ↦ c.valid ((graphJoin_adj_inl_inl G H _ _).mpr hadj)
          (congrArg Subtype.val hEq))
      simpa using cG.colorable
    have hB : H.Colorable #B := by
      have cH : H.Coloring B := SimpleGraph.Coloring.mk
        (fun w ↦ ⟨c (.inr w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, rfl⟩⟩)
        (fun hadj hEq ↦ c.valid ((graphJoin_adj_inr_inr G H _ _).mpr hadj)
          (congrArg Subtype.val hEq))
      simpa using cH.colorable
    refine ⟨#A, k - #A, by omega, hA, hB.mono (by omega)⟩
  · rintro ⟨m, n, rfl, ⟨cG⟩, ⟨cH⟩⟩
    have c : (graphJoin G H).Coloring (Fin m ⊕ Fin n) := SimpleGraph.Coloring.mk
      (fun x ↦ match x with
        | .inl v => .inl (cG v)
        | .inr w => .inr (cH w))
      (by
        rintro (u | u) (v | v) hadj hEq
        · exact cG.valid ((graphJoin_adj_inl_inl G H u v).mp hadj) (Sum.inl.inj hEq)
        · exact Sum.inl_ne_inr hEq
        · exact Sum.inr_ne_inl hEq
        · exact cH.valid ((graphJoin_adj_inr_inr G H u v).mp hadj) (Sum.inr.inj hEq))
    simpa [Fintype.card_sum] using c.colorable

/-- The chromatic number of `graphJoin G H` equals `G.chromaticNumber + H.chromaticNumber`,
valid for arbitrary (possibly empty or infinite) vertex types. -/
theorem chromaticNumber_graphJoin (G : SimpleGraph V) (H : SimpleGraph W) :
    (graphJoin G H).chromaticNumber = G.chromaticNumber + H.chromaticNumber := by
  by_cases hG : G.chromaticNumber = ⊤
  · rw [hG, top_add]
    by_contra hne
    obtain ⟨k, hk⟩ := SimpleGraph.chromaticNumber_ne_top_iff_exists.mp hne
    obtain ⟨m, _, _, hm, _⟩ := (colorable_graphJoin_iff G H k).mp hk
    exact SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨m, hm⟩ hG
  · by_cases hH : H.chromaticNumber = ⊤
    · rw [hH, add_top]
      by_contra hne
      obtain ⟨k, hk⟩ := SimpleGraph.chromaticNumber_ne_top_iff_exists.mp hne
      obtain ⟨_, n, _, _, hn⟩ := (colorable_graphJoin_iff G H k).mp hk
      exact SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨n, hn⟩ hH
    · set m : ℕ := ENat.toNat G.chromaticNumber
      set n : ℕ := ENat.toNat H.chromaticNumber
      have hmEq : G.chromaticNumber = (m : ℕ∞) := (ENat.natCast_toNat hG).symm
      have hnEq : H.chromaticNumber = (n : ℕ∞) := (ENat.natCast_toNat hH).symm
      have hGm : G.Colorable m := SimpleGraph.colorable_of_chromaticNumber_ne_top hG
      have hHn : H.Colorable n := SimpleGraph.colorable_of_chromaticNumber_ne_top hH
      rw [hmEq, hnEq, ← Nat.cast_add]
      apply le_antisymm
      · exact SimpleGraph.chromaticNumber_le_iff_colorable.mpr <|
          (colorable_graphJoin_iff G H (m + n)).mpr ⟨m, n, rfl, hGm, hHn⟩
      · rw [SimpleGraph.le_chromaticNumber_iff_colorable]
        intro k hk
        obtain ⟨a, b, rfl, ha, hb⟩ := (colorable_graphJoin_iff G H k).mp hk
        have hma : m ≤ a := by
          have : (m : ℕ∞) ≤ (a : ℕ∞) := hmEq ▸ ha.chromaticNumber_le
          exact Nat.cast_le.mp this
        have hnb : n ≤ b := by
          have : (n : ℕ∞) ≤ (b : ℕ∞) := hnEq ▸ hb.chromaticNumber_le
          exact Nat.cast_le.mp this
        exact Nat.add_le_add hma hnb

end GraphJoin

/-! ### 2. Closed Neighborhoods and True Twins -/

section ClosedNeighborhood

variable {V : Type u} {W : Type v}

/-- The closed neighborhood of a vertex `v` in `G`, consisting of `v` together with its open
neighborhood `G.neighborSet v`. -/
def closedNeighborSetOf (G : SimpleGraph V) (v : V) : Set V :=
  insert v (G.neighborSet v)

/-- Definitional unfolding of `closedNeighborSetOf`. -/
theorem closedNeighborSetOf_def (G : SimpleGraph V) (v : V) :
    closedNeighborSetOf G v = insert v (G.neighborSet v) := by
  rfl

/-- Membership in `closedNeighborSetOf G v`. -/
@[simp, grind =]
theorem mem_closedNeighborSetOf (G : SimpleGraph V) (v w : V) :
    w ∈ closedNeighborSetOf G v ↔ w = v ∨ G.Adj v w := by
  rfl

/-- Every vertex belongs to its own closed neighborhood. -/
theorem self_mem_closedNeighborSetOf (G : SimpleGraph V) (v : V) :
    v ∈ closedNeighborSetOf G v :=
  (mem_closedNeighborSetOf G v v).mpr (Or.inl rfl)

/-- The open neighborhood is a subset of the closed neighborhood. -/
theorem neighborSet_subset_closedNeighborSetOf (G : SimpleGraph V) (v : V) :
    G.neighborSet v ⊆ closedNeighborSetOf G v := by
  rw [closedNeighborSetOf_def]
  exact Set.subset_insert v (G.neighborSet v)

/-- The closed neighborhood of `v` coincides with the open metric ball of radius `2` around `v`. -/
theorem closedNeighborSetOf_eq_ball_two (G : SimpleGraph V) (v : V) :
    closedNeighborSetOf G v = G.ball v 2 := by
  rw [closedNeighborSetOf_def]
  exact (G.ball_two).symm

/-- In the empty graph, the closed neighborhood of `v` is `{v}`. -/
theorem closedNeighborSetOf_bot (v : V) :
    closedNeighborSetOf (⊥ : SimpleGraph V) v = {v} := by
  ext w
  simp

/-- In the complete graph, the closed neighborhood of `v` is `Set.univ`. -/
theorem closedNeighborSetOf_top (v : V) :
    closedNeighborSetOf (⊤ : SimpleGraph V) v = Set.univ := by
  ext w
  by_cases h : w = v
  · simp [h]
  · simp [Ne.symm h]

/-- Closed neighborhoods are monotone with respect to the subgraph order. -/
theorem closedNeighborSetOf_mono {G H : SimpleGraph V} (h : G ≤ H) (v : V) :
    closedNeighborSetOf G v ⊆ closedNeighborSetOf H v := by
  intro w hw
  rw [mem_closedNeighborSetOf] at hw ⊢
  rcases hw with rfl | hadj
  · exact Or.inl rfl
  · exact Or.inr (h hadj)

/-- Graph isomorphisms preserve closed neighborhoods. -/
theorem image_closedNeighborSetOf_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) :
    e '' closedNeighborSetOf G v = closedNeighborSetOf H (e v) := by
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_closedNeighborSetOf] at hu ⊢
    rcases hu with rfl | hadj
    · exact Or.inl rfl
    · exact Or.inr (e.map_rel_iff.mpr hadj)
  · intro hw
    rw [mem_closedNeighborSetOf] at hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    rw [mem_closedNeighborSetOf]
    rcases hw with rfl | hadj
    · simp
    · right
      exact e.map_rel_iff.mp (by simpa using hadj)

/-- Decidability of membership in `closedNeighborSetOf G v`. -/
instance instDecidableMemClosedNeighborSetOf {G : SimpleGraph V}
    [DecidableEq V] [DecidableRel G.Adj] (v : V) :
    DecidablePred (· ∈ closedNeighborSetOf G v) :=
  fun w ↦ decidable_of_iff (w = v ∨ G.Adj v w) (mem_closedNeighborSetOf G v w).symm

/-- The closed neighborhood of a vertex `v` as a `Finset`. -/
def closedNeighborFinsetOf (G : SimpleGraph V) (v : V)
    [DecidableEq V] [Fintype (G.neighborSet v)] : Finset V :=
  insert v (G.neighborFinset v)

/-- Definitional unfolding of `closedNeighborFinsetOf`. -/
theorem closedNeighborFinsetOf_def (G : SimpleGraph V) (v : V)
    [DecidableEq V] [Fintype (G.neighborSet v)] :
    closedNeighborFinsetOf G v = insert v (G.neighborFinset v) := by
  rfl

/-- Membership in `closedNeighborFinsetOf G v`. -/
@[simp, grind =]
theorem mem_closedNeighborFinsetOf (G : SimpleGraph V) (v w : V)
    [DecidableEq V] [Fintype (G.neighborSet v)] :
    w ∈ closedNeighborFinsetOf G v ↔ w = v ∨ G.Adj v w := by
  rw [closedNeighborFinsetOf_def]
  simp

/-- Coercion of `closedNeighborFinsetOf` to a set equals `closedNeighborSetOf`. -/
@[simp]
theorem coe_closedNeighborFinsetOf (G : SimpleGraph V) (v : V)
    [DecidableEq V] [Fintype (G.neighborSet v)] :
    (closedNeighborFinsetOf G v : Set V) = closedNeighborSetOf G v := by
  ext w
  simp

/-- The cardinality of the closed neighborhood finset of `v` is `G.degree v + 1`. -/
@[simp]
theorem card_closedNeighborFinsetOf (G : SimpleGraph V) (v : V)
    [DecidableEq V] [Fintype (G.neighborSet v)] :
    #(closedNeighborFinsetOf G v) = G.degree v + 1 := by
  have hv : v ∉ G.neighborFinset v := by simp
  rw [closedNeighborFinsetOf_def, Finset.card_insert_of_notMem hv,
    SimpleGraph.card_neighborFinset_eq_degree]

/-- In the empty graph, the closed neighborhood finset of `v` is `{v}`. -/
theorem closedNeighborFinsetOf_bot [DecidableEq V] (v : V)
    [Fintype ((⊥ : SimpleGraph V).neighborSet v)] :
    closedNeighborFinsetOf (⊥ : SimpleGraph V) v = {v} := by
  ext w
  simp

/-- In the complete graph on a finite vertex type, the closed neighborhood finset of `v` is
`Finset.univ`. -/
theorem closedNeighborFinsetOf_top [Fintype V] [DecidableEq V] (v : V) :
    closedNeighborFinsetOf (⊤ : SimpleGraph V) v = Finset.univ := by
  ext w
  by_cases h : w = v
  · simp [h]
  · simp [Ne.symm h]

/-- Two vertices `u` and `v` are true twins in `G` (the reflexive closure `u = v ∨ G.IsTrueTwin u v`
of `SimpleGraph.IsTrueTwin`), equivalently having identical closed neighborhoods. -/
def IsTrueTwin (G : SimpleGraph V) (u v : V) : Prop :=
  u = v ∨ SimpleGraph.IsTrueTwin G u v

/-- Characterization of `SimpleGraph.CoreOps.IsTrueTwin` as the reflexive closure of
`SimpleGraph.IsTrueTwin`. -/
theorem isTrueTwin_iff_eq_or_isTrueTwin (G : SimpleGraph V) (u v : V) :
    IsTrueTwin G u v ↔ u = v ∨ SimpleGraph.IsTrueTwin G u v :=
  Iff.rfl

/-- Definitional unfolding of `IsTrueTwin` in terms of closed neighborhoods. -/
theorem isTrueTwin_def (G : SimpleGraph V) (u v : V) :
    IsTrueTwin G u v ↔ closedNeighborSetOf G u = closedNeighborSetOf G v := by
  rw [isTrueTwin_iff_eq_or_isTrueTwin]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv, closedNeighborSetOf_def, SimpleGraph.isTrueTwin_iff_insert_neighborSet_eq]

/-- Being true twins is an equivalence relation on the vertex set. -/
theorem isTrueTwin_equivalence (G : SimpleGraph V) : Equivalence (IsTrueTwin G) where
  refl _ := Or.inl rfl
  symm h := h.elim (fun heq ↦ Or.inl heq.symm) (fun ht ↦ Or.inr ht.symm)
  trans h₁ h₂ := by
    rw [isTrueTwin_def] at h₁ h₂ ⊢
    exact h₁.trans h₂

/-- Distinct true twins are adjacent. -/
theorem IsTrueTwin.adj_of_ne {G : SimpleGraph V} {u v : V}
    (h : IsTrueTwin G u v) (hne : u ≠ v) : G.Adj u v :=
  (h.resolve_left hne).adj

/-- Distinct vertices `u` and `v` are true twins iff they are adjacent and share the same
neighbors outside `{u, v}`. -/
theorem isTrueTwin_iff_adj_and_forall_adj {G : SimpleGraph V} {u v : V} (hne : u ≠ v) :
    IsTrueTwin G u v ↔ G.Adj u v ∧ ∀ w, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w) := by
  rw [isTrueTwin_iff_eq_or_isTrueTwin, or_iff_right hne, SimpleGraph.isTrueTwin_iff]

/-- True twins have the same degree. -/
theorem IsTrueTwin.degree_eq {G : SimpleGraph V} {u v : V}
    [Fintype (G.neighborSet u)] [Fintype (G.neighborSet v)]
    (h : IsTrueTwin G u v) : G.degree u = G.degree v := by
  classical
  rw [isTrueTwin_def] at h
  have hfin : closedNeighborFinsetOf G u = closedNeighborFinsetOf G v := by
    apply Finset.coe_injective
    simpa using h
  have hcard := congrArg Finset.card hfin
  simp only [card_closedNeighborFinsetOf] at hcard
  omega

/-- Swapping two true twins `u` and `v` defines an automorphism of `G`. -/
def IsTrueTwin.swapIso {G : SimpleGraph V} [DecidableEq V] {u v : V}
    (h : IsTrueTwin G u v) : G ≃g G where
  toEquiv := Equiv.swap u v
  map_rel_iff' := by
    intro x y
    rcases h with rfl | ht
    · simp
    · by_cases hxu : x = u
      · subst x
        by_cases hyu : y = u
        · subst y; simp
        · by_cases hyv : y = v
          · subst y; simp [ht.adj, ht.adj.symm]
          · simp [Equiv.swap_apply_of_ne_of_ne hyu hyv, ht.adj_iff hyu hyv]
      · by_cases hxv : x = v
        · subst x
          by_cases hyu : y = u
          · subst y; simp [ht.adj, ht.adj.symm]
          · by_cases hyv : y = v
            · subst y; simp
            · simp [Equiv.swap_apply_of_ne_of_ne hyu hyv, ht.adj_iff hyu hyv]
        · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]
          by_cases hyu : y = u
          · subst y
            simp only [Equiv.swap_apply_left]
            rw [SimpleGraph.adj_comm (u := x) (v := v), SimpleGraph.adj_comm (u := x) (v := u)]
            exact (ht.adj_iff hxu hxv).symm
          · by_cases hyv : y = v
            · subst y
              simp only [Equiv.swap_apply_right]
              rw [SimpleGraph.adj_comm (u := x) (v := u), SimpleGraph.adj_comm (u := x) (v := v)]
              exact ht.adj_iff hxu hxv
            · rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]

/-- The automorphism `IsTrueTwin.swapIso` acts on vertices by `Equiv.swap u v`. -/
@[simp]
theorem IsTrueTwin.swapIso_apply {G : SimpleGraph V} [DecidableEq V] {u v : V}
    (h : IsTrueTwin G u v) (x : V) :
    h.swapIso x = Equiv.swap u v x := by
  rfl

/-- Two vertices are true twins in `Gᶜ` if and only if they have the same open neighborhood in `G`
(i.e. they are false twins in `G`). -/
theorem isTrueTwin_compl_iff_neighborSet_eq (G : SimpleGraph V) (u v : V) :
    IsTrueTwin Gᶜ u v ↔ G.neighborSet u = G.neighborSet v := by
  rw [isTrueTwin_iff_eq_or_isTrueTwin, SimpleGraph.isTrueTwin_compl,
    SimpleGraph.isFalseTwin_iff_neighborSet_eq]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv]

end ClosedNeighborhood

/-! ### 3. Induced Vertex Deletion -/

section DeleteVert

variable {V : Type u} {W : Type v}

/-- The graph obtained from `G` by deleting the vertex `v`, defined as the induced subgraph on
`{u : V // u ≠ v}`. -/
def deleteVert (G : SimpleGraph V) (v : V) : SimpleGraph {u : V // u ≠ v} :=
  G.induce {u : V | u ≠ v}

/-- Definitional unfolding of `deleteVert`. -/
theorem deleteVert_def (G : SimpleGraph V) (v : V) :
    deleteVert G v = G.induce {u : V | u ≠ v} := by
  rfl

/-- Adjacency in `deleteVert G v` coincides with adjacency in `G` on the underlying vertices. -/
@[simp, grind =]
theorem deleteVert_adj (G : SimpleGraph V) (v : V) (x y : {u : V // u ≠ v}) :
    (deleteVert G v).Adj x y ↔ G.Adj x.val y.val := by
  rfl

/-- Decidability of adjacency in `deleteVert G v` from decidability in `G`. -/
instance instDecidableRelDeleteVertAdj {G : SimpleGraph V} [DecidableRel G.Adj] (v : V) :
    DecidableRel (deleteVert G v).Adj :=
  fun x y ↦ decidable_of_iff (G.Adj x.val y.val) (deleteVert_adj G v x y).symm

/-- Canonical induced embedding `deleteVert G v ↪g G`. -/
def deleteVertEmbedding (G : SimpleGraph V) (v : V) : deleteVert G v ↪g G where
  toEmbedding := Function.Embedding.subtype _
  map_rel_iff' := by
    intro x y
    exact (deleteVert_adj G v x y).symm

/-- Action of `deleteVertEmbedding` on vertices. -/
@[simp]
theorem deleteVertEmbedding_apply (G : SimpleGraph V) (v : V) (x : {u : V // u ≠ v}) :
    deleteVertEmbedding G v x = x.val := by
  rfl

/-- A graph isomorphism `e : G ≃g H` induces an isomorphism between the graphs obtained by
deleting `v` and `e v`. -/
def deleteVertCongr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    deleteVert G v ≃g deleteVert H (e v) where
  toEquiv :=
    { toFun := fun x ↦ ⟨e x.val, fun h ↦ x.property (e.injective h)⟩
      invFun := fun y ↦ ⟨e.symm y.val, fun h ↦ y.property (by simpa using congrArg e h)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val) }
  map_rel_iff' := by
    intro x y
    rw [deleteVert_adj, deleteVert_adj]
    exact e.map_rel_iff

/-- Action of `deleteVertCongr` on vertices. -/
@[simp]
theorem deleteVertCongr_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V)
    (x : {u : V // u ≠ v}) :
    (deleteVertCongr e v x).val = e x.val := by
  rfl

/-- Deleting a neighbor `v` of `x` decreases the degree of `x` by `1`. -/
theorem degree_deleteVert_of_adj [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} (x : {u : V // u ≠ v}) (h : G.Adj x.val v) :
    (deleteVert G v).degree x = G.degree x.val - 1 := by
  have hmap : ((deleteVert G v).neighborFinset x).map (Function.Embedding.subtype _) =
      (G.neighborFinset x.val).erase v := by
    ext w
    by_cases hw : w = v
    · subst hw; simp
    · simp [hw]
  have hv : v ∈ G.neighborFinset x.val := by simpa using h
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_map (Function.Embedding.subtype _), hmap, Finset.card_erase_of_mem hv]

/-- Deleting a non-neighbor `v` of `x` leaves the degree of `x` unchanged. -/
theorem degree_deleteVert_of_not_adj [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} (x : {u : V // u ≠ v}) (h : ¬ G.Adj x.val v) :
    (deleteVert G v).degree x = G.degree x.val := by
  have hmap : ((deleteVert G v).neighborFinset x).map (Function.Embedding.subtype _) =
      G.neighborFinset x.val := by
    ext w
    by_cases hw : w = v
    · subst hw; simp [h]
    · simp [hw]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_map (Function.Embedding.subtype _), hmap]

/-- The edge count after deleting `v`, plus the degree of `v`, equals the total edge count. -/
theorem card_edgeFinset_deleteVert_add_degree [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    #(deleteVert G v).edgeFinset + G.degree v = #G.edgeFinset := by
  let emb : Sym2 {u : V // u ≠ v} ↪ Sym2 V := (Function.Embedding.subtype _).sym2Map
  have hdisj : Disjoint ((deleteVert G v).edgeFinset.map emb) (G.incidenceFinset v) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_map.mp he₁ with ⟨e', _, rfl⟩
    have hv : v ∈ emb e' := (SimpleGraph.mem_incidenceFinset.mp he₂).2
    induction e' using Sym2.ind with
    | _ x y =>
      have hv' : v = x.val ∨ v = y.val := by simpa [emb] using hv
      rcases hv' with hxv | hyv
      · exact x.property hxv.symm
      · exact y.property hyv.symm
  have hunion : (deleteVert G v).edgeFinset.map emb ∪ G.incidenceFinset v = G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_union, Finset.mem_map, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_edgeSet]
      constructor
      · rintro (⟨e', he', hEq⟩ | ⟨hadj, _⟩)
        · induction e' using Sym2.ind with
          | _ x y =>
            have hxy : G.Adj x.val y.val := (deleteVert_adj G v x y).mp he'
            have hpair : s(x.val, y.val) = s(a, b) := by simpa [emb] using hEq
            have := congrArg (· ∈ G.edgeSet) hpair
            exact this.mp hxy
        · exact hadj
      · intro hadj
        by_cases ha : a = v
        · exact Or.inr ⟨hadj, Sym2.mem_iff.mpr (Or.inl ha.symm)⟩
        · by_cases hb : b = v
          · exact Or.inr ⟨hadj, Sym2.mem_iff.mpr (Or.inr hb.symm)⟩
          · left
            refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), (deleteVert_adj G v _ _).mpr hadj, rfl⟩
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map,
    SimpleGraph.card_incidenceFinset_eq_degree] at hcard
  exact hcard

/-- The edge count of `deleteVert G v` equals `#G.edgeFinset - G.degree v`. -/
theorem card_edgeFinset_deleteVert [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    #(deleteVert G v).edgeFinset = #G.edgeFinset - G.degree v := by
  have h := card_edgeFinset_deleteVert_add_degree G v
  omega

/-- Deleting a vertex cannot increase the clique number. -/
theorem cliqueNum_deleteVert_le [Finite V] (G : SimpleGraph V) (v : V) :
    (deleteVert G v).cliqueNum ≤ G.cliqueNum := by
  rw [deleteVert_def]
  exact SimpleGraph.cliqueNum_induce_le {u : V | u ≠ v}

/-- Deleting a vertex cannot increase the independence number. -/
theorem indepNum_deleteVert_le [Finite V] (G : SimpleGraph V) (v : V) :
    (deleteVert G v).indepNum ≤ G.indepNum := by
  rw [← SimpleGraph.cliqueNum_compl, ← SimpleGraph.cliqueNum_compl]
  have hcompl : (deleteVert G v)ᶜ = deleteVert Gᶜ v := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    simp [SimpleGraph.compl_adj]
  rw [hcompl]
  exact cliqueNum_deleteVert_le Gᶜ v

/-- Deleting a vertex cannot increase the chromatic number. -/
theorem chromaticNumber_deleteVert_le (G : SimpleGraph V) (v : V) :
    (deleteVert G v).chromaticNumber ≤ G.chromaticNumber :=
  SimpleGraph.chromaticNumber_mono_of_hom (deleteVertEmbedding G v).toHom

/-- Deleting a single vertex decreases the chromatic number by at most `1`. -/
theorem chromaticNumber_le_chromaticNumber_deleteVert_add_one (G : SimpleGraph V) (v : V) :
    G.chromaticNumber ≤ (deleteVert G v).chromaticNumber + 1 := by
  classical
  by_cases htop : (deleteVert G v).chromaticNumber = ⊤
  · rw [htop, top_add]
    exact le_top
  · set n : ℕ := ENat.toNat (deleteVert G v).chromaticNumber
    have hnEq : (deleteVert G v).chromaticNumber = (n : ℕ∞) := (ENat.natCast_toNat htop).symm
    obtain ⟨c⟩ : (deleteVert G v).Colorable n :=
      SimpleGraph.colorable_of_chromaticNumber_ne_top htop
    have cG : G.Coloring (Option (Fin n)) := SimpleGraph.Coloring.mk
      (fun u ↦ if hu : u = v then none else some (c ⟨u, hu⟩))
      (by
        intro a b hadj
        by_cases ha : a = v
        · subst ha
          have hb : b ≠ a := (G.ne_of_adj hadj).symm
          simp [hb]
        · by_cases hb : b = v
          · subst hb
            simp [ha]
          · simp only [ha, hb, dite_false, ne_eq, Option.some.injEq]
            exact c.valid ((deleteVert_adj G v _ _).mpr hadj))
    have hcol : G.Colorable (n + 1) := by
      simpa [Fintype.card_option] using cG.colorable
    rw [hnEq, ← Nat.cast_one, ← Nat.cast_add]
    exact hcol.chromaticNumber_le

end DeleteVert

/-! ### 4. Edge Boundary -/

section EdgeBoundary

variable {V : Type u}

/-- The finite set of edges of `G` with one endpoint in `S` and the other outside `S`. -/
def edgeBoundaryFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ (∃ u ∈ S, u ∈ e) ∧ (∃ w ∈ Sᶜ, w ∈ e)

/-- Membership of an unordered pair `s(u, w)` in `edgeBoundaryFinset G S`. -/
@[simp, grind =]
theorem mem_edgeBoundaryFinset_mk [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (u w : V) :
    s(u, w) ∈ edgeBoundaryFinset G S ↔
      G.Adj u w ∧ ((u ∈ S ∧ w ∉ S) ∨ (u ∉ S ∧ w ∈ S)) := by
  simp only [edgeBoundaryFinset, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
    SimpleGraph.mem_edgeSet, Finset.mem_compl, Sym2.mem_iff]
  constructor
  · rintro ⟨hadj, ⟨x, hxS, rfl | rfl⟩, ⟨y, hyS, rfl | rfl⟩⟩
    · exact absurd hxS hyS
    · exact ⟨hadj, Or.inl ⟨hxS, hyS⟩⟩
    · exact ⟨hadj, Or.inr ⟨hyS, hxS⟩⟩
    · exact absurd hxS hyS
  · rintro ⟨hadj, ⟨huS, hwS⟩ | ⟨huS, hwS⟩⟩
    · exact ⟨hadj, ⟨u, huS, Or.inl rfl⟩, ⟨w, hwS, Or.inr rfl⟩⟩
    · exact ⟨hadj, ⟨w, hwS, Or.inr rfl⟩, ⟨u, huS, Or.inl rfl⟩⟩

/-- Every boundary edge is an edge of `G`. -/
theorem edgeBoundaryFinset_subset_edgeFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    edgeBoundaryFinset G S ⊆ G.edgeFinset :=
  Finset.filter_subset _ _

/-- The edge boundary is invariant under taking complements of the cut. -/
theorem edgeBoundaryFinset_compl [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    edgeBoundaryFinset G Sᶜ = edgeBoundaryFinset G S := by
  ext e
  induction e using Sym2.ind with
  | _ u w =>
    simp [mem_edgeBoundaryFinset_mk, or_comm]

/-- The empty vertex set has empty edge boundary. -/
@[simp]
theorem edgeBoundaryFinset_empty [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeBoundaryFinset G ∅ = ∅ := by
  ext e
  induction e using Sym2.ind with
  | _ u w => simp

/-- The full vertex set has empty edge boundary. -/
@[simp]
theorem edgeBoundaryFinset_univ [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeBoundaryFinset G Finset.univ = ∅ := by
  ext e
  induction e using Sym2.ind with
  | _ u w => simp

/-- The edge boundary of a singleton `{v}` is the incidence finset of `v`. -/
theorem edgeBoundaryFinset_singleton [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    edgeBoundaryFinset G {v} = G.incidenceFinset v := by
  ext e
  induction e using Sym2.ind with
  | _ u w =>
    simp only [mem_edgeBoundaryFinset_mk, Finset.mem_singleton, SimpleGraph.mem_incidenceFinset,
      SimpleGraph.incidenceSet, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, Sym2.mem_iff]
    constructor
    · rintro ⟨hadj, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
      · exact ⟨hadj, Or.inl rfl⟩
      · exact ⟨hadj, Or.inr rfl⟩
    · rintro ⟨hadj, hvu | hvw⟩
      · subst hvu
        exact ⟨hadj, Or.inl ⟨rfl, (G.ne_of_adj hadj).symm⟩⟩
      · subst hvw
        exact ⟨hadj, Or.inr ⟨G.ne_of_adj hadj, rfl⟩⟩

/-- The cardinality of the edge boundary of `{v}` equals the degree of `v`. -/
theorem card_edgeBoundaryFinset_singleton [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    #(edgeBoundaryFinset G {v}) = G.degree v := by
  rw [edgeBoundaryFinset_singleton, SimpleGraph.card_incidenceFinset_eq_degree]

/-- The edge boundary of `S` coincides with the edge finset of `G.between S Sᶜ`. -/
theorem edgeBoundaryFinset_eq_between_edgeFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    edgeBoundaryFinset G S = (G.between (S : Set V) (S : Set V)ᶜ).edgeFinset := by
  ext e
  induction e using Sym2.ind with
  | _ u w =>
    simp [mem_edgeBoundaryFinset_mk, SimpleGraph.between_adj]

/-- The size of the edge boundary of `S` equals the sum over `u ∈ S` of the number of neighbors
of `u` outside `S`. -/
theorem card_edgeBoundaryFinset_eq_sum [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    #(edgeBoundaryFinset G S) = ∑ u ∈ S, #(G.neighborFinset u \ S) := by
  rw [edgeBoundaryFinset_eq_between_edgeFinset]
  have hbip : (G.between (S : Set V) (S : Set V)ᶜ).IsBipartiteWith
      (S : Set V) ((Sᶜ : Finset V) : Set V) := by
    simpa [Finset.coe_compl] using G.between_isBipartiteWith
      (s := (S : Set V)) (t := (S : Set V)ᶜ) disjoint_compl_right
  rw [← SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hbip]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [SimpleGraph.between_adj, hu]

/-- Degree-sum identity on a vertex subset `S`: the sum of degrees in `G` over `S` equals twice
the number of internal edges in `G[S]` plus the size of the edge boundary of `S`. -/
theorem sum_degree_eq_twice_induce_add_card_edgeBoundaryFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∑ u ∈ S, G.degree u =
      2 * #(G.induce (S : Set V)).edgeFinset + #(edgeBoundaryFinset G S) := by
  rw [card_edgeBoundaryFinset_eq_sum, ← (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges]
  have hsplit : ∀ u ∈ S,
      G.degree u = #(G.neighborFinset u ∩ S) + #(G.neighborFinset u \ S) := by
    intro u _
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_inter_add_card_sdiff]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  have hind : ∀ u : {x : V // x ∈ (S : Set V)},
      (G.induce (S : Set V)).degree u = #(G.neighborFinset u.val ∩ S) := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hmap : ((G.induce (S : Set V)).neighborFinset u).map (Function.Embedding.subtype _) =
        G.neighborFinset u.val ∩ S := by
      ext w
      simp [and_comm]
    rw [← Finset.card_map (Function.Embedding.subtype _), hmap]
  calc
    ∑ u ∈ S, #(G.neighborFinset u ∩ S)
        = ∑ u ∈ S.attach, #(G.neighborFinset u.val ∩ S) := (Finset.sum_attach S _).symm
    _ = ∑ u : {x : V // x ∈ (S : Set V)}, (G.induce (S : Set V)).degree u := by
        refine Finset.sum_congr rfl fun u _ ↦ (hind u).symm

/-- Submodularity of the edge-boundary cardinality function `S ↦ #(edgeBoundaryFinset G S)`. -/
theorem card_edgeBoundaryFinset_union_add_inter_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    #(edgeBoundaryFinset G (S ∪ T)) + #(edgeBoundaryFinset G (S ∩ T)) ≤
      #(edgeBoundaryFinset G S) + #(edgeBoundaryFinset G T) := by
  have hcard : ∀ A : Finset V,
      #(edgeBoundaryFinset G A) =
        ∑ e ∈ G.edgeFinset, if e ∈ edgeBoundaryFinset G A then 1 else 0 := by
    intro A
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext e
    simp only [Finset.mem_filter, iff_and_self]
    exact fun h ↦ edgeBoundaryFinset_subset_edgeFinset G A h
  rw [hcard (S ∪ T), hcard (S ∩ T), hcard S, hcard T,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u w =>
    have hadj : G.Adj u w := SimpleGraph.mem_edgeFinset.mp he
    simp only [mem_edgeBoundaryFinset_mk, hadj, true_and, Finset.mem_union, Finset.mem_inter]
    by_cases huS : u ∈ S <;> by_cases hwS : w ∈ S <;>
      by_cases huT : u ∈ T <;> by_cases hwT : w ∈ T <;>
      simp [huS, hwS, huT, hwT]

end EdgeBoundary

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness: the join `K₂ + E₂` on `Fin 2 ⊕ Fin 2` has `5` edges. -/
theorem witness_card_edgeFinset_join_top_bot :
    #(graphJoin (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2))).edgeFinset = 5 := by
  rw [card_edgeFinset_graphJoin]
  decide

/-- Non-vacuity witness: `K₂ + E₂` has clique number `3`. -/
theorem witness_cliqueNum_join_top_bot :
    (graphJoin (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2))).cliqueNum = 3 := by
  rw [cliqueNum_graphJoin, SimpleGraph.cliqueNum_top, SimpleGraph.cliqueNum_bot]
  simp

/-- Non-vacuity witness: `K₂ + E₂` has independence number `2`. -/
theorem witness_indepNum_join_top_bot :
    (graphJoin (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2))).indepNum = 2 := by
  rw [indepNum_graphJoin, ← SimpleGraph.cliqueNum_compl, ← SimpleGraph.cliqueNum_compl,
    compl_top, compl_bot, SimpleGraph.cliqueNum_bot, SimpleGraph.cliqueNum_top]
  simp

/-- Non-vacuity witness: `K₂ + E₂` has chromatic number `3`. -/
theorem witness_chromaticNumber_join_top_bot :
    (graphJoin (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2))).chromaticNumber = 3 := by
  rw [chromaticNumber_graphJoin, SimpleGraph.chromaticNumber_top, SimpleGraph.chromaticNumber_bot]
  decide

/-- Non-vacuity witness: the two left vertices of `K₂ + E₂` are distinct true twins. -/
theorem witness_isTrueTwin_join_top_bot :
    (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin 2) ≠ Sum.inl 1 ∧
      IsTrueTwin (graphJoin (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2)))
        (.inl 0) (.inl 1) := by
  refine ⟨by decide, ?_⟩
  rw [isTrueTwin_def]
  ext (u | w)
  · fin_cases u <;> simp
  · simp

/-- Non-vacuity witness: the two right vertices of `K₂ + E₂` are not true twins. -/
theorem witness_not_isTrueTwin_join_top_bot :
    ¬ IsTrueTwin (graphJoin (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2)))
        (.inr 0) (.inr 1) := by
  intro h
  have hadj := h.adj_of_ne (by decide : (Sum.inr (0 : Fin 2) : Fin 2 ⊕ Fin 2) ≠ Sum.inr 1)
  simp at hadj

/-- Non-vacuity witness: deleting vertex `0` from `K₄` leaves `3` edges. -/
theorem witness_card_edgeFinset_deleteVert_top_fin4 :
    #(deleteVert (⊤ : SimpleGraph (Fin 4)) (0 : Fin 4)).edgeFinset = 3 := by
  rw [card_edgeFinset_deleteVert]
  decide

/-- Non-vacuity witness: the cut `{0, 1}` in `K₄` has edge boundary of cardinality `4`. -/
theorem witness_card_edgeBoundaryFinset_top_fin4 :
    #(edgeBoundaryFinset (⊤ : SimpleGraph (Fin 4)) ({0, 1} : Finset (Fin 4))) = 4 := by
  rw [card_edgeBoundaryFinset_eq_sum]
  decide

end Witnesses

end SimpleGraph.CoreOps

end
