module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Basic

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Triangle Packing, Vertex Clique Counts, and Non-Augmentable Matchings

Foundational triangle counting, edge-disjoint triangle packing, modular pigeonhole packing bounds,
and triangle-free matching inequalities on canonical `Mathlib` carriers (`SimpleGraph`,
`SimpleGraph.cliqueFinset`, `SimpleGraph.EdgeDisjointTriangles`, `SimpleGraph.Subgraph.IsMatching`).

## Main declarations

* `SimpleGraph.triangleCount` (`_bot`, `_mono`, `_map`, `_congr`) and
  `SimpleGraph.vertexCliqueCount` (`SimpleGraph.vertexCliqueCount_three_eq_card_edgeFinset_induce`,
  `SimpleGraph.sum_vertexCliqueCount_eq_mul_card_cliqueFinset`).
* `SimpleGraph.IsEdgeDisjointTriangleFamily` (bridging to `SimpleGraph.EdgeDisjointTriangles` via
  `SimpleGraph.isEdgeDisjointTriangleFamily_cliqueFinset_iff`),
  `SimpleGraph.edgeDisjointTriangleFamilies`, and `SimpleGraph.maxEdgeDisjointTriangles` (`t_e(G)`).
* `SimpleGraph.exists_isEdgeDisjointTriangleFamily_filter_sum_mod_eq` and
  `SimpleGraph.triangleCount_le_mul_maxEdgeDisjointTriangles_of_color`.
* `SimpleGraph.degree_add_degree_le_card_of_cliqueFree_three`,
  `SimpleGraph.card_edgeFinset_le_card_sub_one_add_induce_sdiff_of_cliqueFree_three`,
  `SimpleGraph.unmatchedVertices`, `SimpleGraph.IsNonAugmentableMatching`, and
  `SimpleGraph.Subgraph.IsMatching.card_unmatchedVertices_add_two_mul_card_edgeFinset`.
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### Triangle counts and vertex clique counts -/

section Counts

private lemma map_toEmbedding_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.map e.toEquiv.toEmbedding = H := by
  ext a b
  simp only [map_adj, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
  exact ⟨fun ⟨a', b', hab, ha, hb⟩ ↦ ha ▸ hb ▸ e.map_adj_iff.mpr hab,
    fun hab ↦ ⟨e.symm a, e.symm b, e.symm.map_adj_iff.mpr hab, e.apply_symm_apply a,
      e.apply_symm_apply b⟩⟩

private lemma sym2_toFinset_mk_eq {α : Type*} [DecidableEq α] (a b : α) :
    (s(a, b) : Sym2 α).toFinset = {a, b} := by
  ext x; simp [Sym2.mem_iff]

private lemma card_edgeFinset_induce_eq_of_eq {V : Type*} {G : SimpleGraph V}
    {s t : Set V} [h1 : Fintype (G.induce s).edgeSet] [h2 : Fintype (G.induce t).edgeSet]
    (h : s = t) : #(G.induce s).edgeFinset = #(G.induce t).edgeFinset := by
  subst h; rw [Subsingleton.elim h1 h2]

/-- The number of triangles (`3`-cliques) in a finite simple graph `G`. -/
def triangleCount {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : ℕ :=
  #(G.cliqueFinset 3)

/-- Unfolding lemma for `SimpleGraph.triangleCount`. -/
theorem triangleCount_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : G.triangleCount = #(G.cliqueFinset 3) := rfl

/-- A finite simple graph has zero triangles iff it is triangle-free. -/
theorem triangleCount_eq_zero_iff {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : G.triangleCount = 0 ↔ G.CliqueFree 3 := by
  rw [triangleCount_def, Finset.card_eq_zero, G.cliqueFinset_eq_empty_iff]

/-- A finite simple graph has at least one triangle iff it is not triangle-free. -/
theorem triangleCount_pos_iff {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : 0 < G.triangleCount ↔ ¬ G.CliqueFree 3 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, G.triangleCount_eq_zero_iff]

/-- The edgeless graph on a finite vertex type has zero triangles. -/
@[simp, grind =]
theorem triangleCount_bot {V : Type*} [Fintype V] [DecidableEq V] :
    (⊥ : SimpleGraph V).triangleCount = 0 :=
  (triangleCount_eq_zero_iff _).mpr (cliqueFree_bot (by decide))

/-- The triangle count is monotone under the subgraph order on a fixed vertex type. -/
@[gcongr, mono]
theorem triangleCount_mono {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G ≤ H) :
    G.triangleCount ≤ H.triangleCount :=
  Finset.card_le_card (cliqueFinset_mono H h)

/-- Mapping a finite graph along a vertex embedding preserves its triangle count. -/
@[simp, grind =]
theorem triangleCount_map {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V ↪ W) [DecidableRel (G.map f).Adj] :
    (G.map f).triangleCount = G.triangleCount := by
  classical
  have hmap : (G.map f).cliqueFinset 3 =
      (G.cliqueFinset 3).map ⟨Finset.map f, Finset.map_injective f⟩ := by
    ext s
    simp only [mem_cliqueFinset_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
    exact isNClique_map_iff (by decide)
  rw [triangleCount_def, hmap, Finset.card_map, triangleCount_def]

/-- Graph isomorphisms preserve the triangle count. -/
theorem triangleCount_congr {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.triangleCount = H.triangleCount := by
  classical
  have hcl : (G.map e.toEquiv.toEmbedding).cliqueFinset 3 = H.cliqueFinset 3 := by
    ext s; rw [mem_cliqueFinset_iff, mem_cliqueFinset_iff, map_toEmbedding_eq e]
  rw [← triangleCount_map G e.toEquiv.toEmbedding, triangleCount_def, triangleCount_def, hcl]

/-- The number of `k`-cliques in `G` containing a vertex `v`. -/
def vertexCliqueCount {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k : ℕ) (v : V) : ℕ :=
  #((G.cliqueFinset k).filter (v ∈ ·))

/-- Unfolding lemma for `SimpleGraph.vertexCliqueCount`. -/
theorem vertexCliqueCount_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k : ℕ) (v : V) :
    G.vertexCliqueCount k v = #((G.cliqueFinset k).filter (v ∈ ·)) := rfl

/-- No `0`-clique contains a vertex `v`, so `G.vertexCliqueCount 0 v = 0`. -/
@[simp, grind =]
theorem vertexCliqueCount_zero {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v : V) : G.vertexCliqueCount 0 v = 0 := by
  rw [vertexCliqueCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s hs; rw [mem_cliqueFinset_iff, isNClique_zero] at hs; subst hs; simp

/-- Every vertex belongs to a unique `1`-clique, so `G.vertexCliqueCount 1 v = 1`. -/
@[simp, grind =]
theorem vertexCliqueCount_one {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v : V) : G.vertexCliqueCount 1 v = 1 := by
  have hfilt : (G.cliqueFinset 1).filter (v ∈ ·) = {{v}} := by
    ext s; simp only [Finset.mem_filter, mem_cliqueFinset_iff, isNClique_one, Finset.mem_singleton]
    exact ⟨fun ⟨⟨a, ha⟩, hv⟩ ↦ by subst ha; exact Finset.mem_singleton.mp hv ▸ rfl,
      fun h ↦ h ▸ ⟨⟨v, rfl⟩, Finset.mem_singleton_self v⟩⟩
  rw [vertexCliqueCount_def, hfilt, Finset.card_singleton]

/-- In the edgeless graph on a finite vertex type, every vertex lies in zero `k`-cliques
whenever `2 ≤ k`. -/
@[simp, grind =]
theorem vertexCliqueCount_bot {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (hk : 2 ≤ k)
    (v : V) : (⊥ : SimpleGraph V).vertexCliqueCount k v = 0 := by
  rw [vertexCliqueCount_def, (cliqueFree_bot hk).cliqueFinset, Finset.filter_empty,
    Finset.card_empty]

/-- If `G` is `k`-clique-free, every vertex belongs to zero `k`-cliques. -/
theorem vertexCliqueCount_eq_zero_of_cliqueFree {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {k : ℕ} (hG : G.CliqueFree k) (v : V) :
    G.vertexCliqueCount k v = 0 := by
  rw [vertexCliqueCount_def, hG.cliqueFinset, Finset.filter_empty, Finset.card_empty]

/-- The number of `k`-cliques containing `v` is at most the total number of `k`-cliques. -/
theorem vertexCliqueCount_le_card_cliqueFinset {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (k : ℕ) (v : V) :
    G.vertexCliqueCount k v ≤ #(G.cliqueFinset k) :=
  Finset.card_filter_le _ _

/-- The vertex `k`-clique count is monotone under the subgraph order on a fixed vertex type. -/
@[gcongr, mono]
theorem vertexCliqueCount_mono {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G ≤ H) (k : ℕ) (v : V) :
    G.vertexCliqueCount k v ≤ H.vertexCliqueCount k v :=
  Finset.card_le_card (Finset.monotone_filter_left _ fun _ hs ↦ cliqueFinset_mono H h hs)

/-- Graph isomorphisms preserve vertex `k`-clique counts. -/
theorem vertexCliqueCount_congr {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (k : ℕ) (v : V) :
    H.vertexCliqueCount k (e v) = G.vertexCliqueCount k v := by
  classical
  have hcl : H.cliqueFinset k = (G.map e.toEquiv).cliqueFinset k := by
    ext s; rw [mem_cliqueFinset_iff, mem_cliqueFinset_iff]
    change H.IsNClique k s ↔ (G.map e.toEquiv.toEmbedding).IsNClique k s
    rw [map_toEmbedding_eq e]
  rw [vertexCliqueCount_def, hcl, cliqueFinset_map_of_equiv G e.toEquiv k, Finset.filter_map,
    Finset.card_map, vertexCliqueCount_def]
  congr 1; exact Finset.filter_congr fun s _ ↦ by simp [← RelIso.coe_fn_toEquiv]

/-- The number of triangles containing a vertex `v` equals the number of edges in the subgraph
induced by the neighbor set of `v`. -/
theorem vertexCliqueCount_three_eq_card_edgeFinset_induce {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (v : V) :
    G.vertexCliqueCount 3 v = #(G.induce (G.neighborSet v)).edgeFinset := by
  rw [vertexCliqueCount_def]; symm
  refine Finset.card_bij (fun e _ ↦ insert v (e.toFinset.map (.subtype (· ∈ G.neighborSet v))))
    ?_ ?_ ?_
  · intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with | _ x y =>
    have hset : insert v (s(x, y).toFinset.map (.subtype (· ∈ G.neighborSet v))) =
        {v, x.val, y.val} := by
      rw [sym2_toFinset_mk_eq, Finset.map_insert, Finset.map_singleton]; simp
    rw [hset, Finset.mem_filter, mem_cliqueFinset_iff]
    exact ⟨is3Clique_triple_iff.mpr ⟨x.property, y.property, he⟩, Finset.mem_insert_self v _⟩
  · intro e₁ he₁ e₂ _ h
    have hnot : ∀ e : Sym2 (G.neighborSet v),
        v ∉ e.toFinset.map (.subtype (· ∈ G.neighborSet v)) := fun e hv ↦ by
      rcases Finset.mem_map.mp hv with ⟨w, _, hw⟩
      exact G.irrefl ((Function.Embedding.coe_subtype _ ▸ hw : w.val = v) ▸ w.property)
    have hmap := congrArg (fun s ↦ Finset.erase s v) h
    rw [Finset.erase_insert (hnot e₁), Finset.erase_insert (hnot e₂)] at hmap
    have hto := Finset.map_injective (.subtype (· ∈ G.neighborSet v)) hmap
    induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ =>
    rw [sym2_toFinset_mk_eq, sym2_toFinset_mk_eq] at hto
    have ha₁ : a₁ = a₂ ∨ a₁ = b₂ := by
      simpa using (hto ▸ Finset.mem_insert_self a₁ {b₁} : a₁ ∈ ({a₂, b₂} : Finset _))
    have hb₁ : b₁ = a₂ ∨ b₁ = b₂ := by
      simpa using (hto ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁) :
        b₁ ∈ ({a₂, b₂} : Finset _))
    have hne₁ : a₁ ≠ b₁ := ((G.induce (G.neighborSet v)).mem_edgeSet.mp (mem_edgeFinset.mp he₁)).ne
    rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl
    · exact absurd rfl hne₁
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hne₁
  · intro s hs
    simp only [Finset.mem_filter, mem_cliqueFinset_iff] at hs
    obtain ⟨a, b, hab, herase⟩ := Finset.card_eq_two.mp (hs.1.erase_of_mem hs.2).card_eq
    have ha := Finset.mem_erase.mp (herase ▸ Finset.mem_insert_self a {b})
    have hb := Finset.mem_erase.mp (herase ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    refine ⟨s(⟨a, hs.1.isClique hs.2 ha.2 ha.1.symm⟩, ⟨b, hs.1.isClique hs.2 hb.2 hb.1.symm⟩),
      mem_edgeFinset.mpr (hs.1.isClique ha.2 hb.2 hab), ?_⟩
    rw [sym2_toFinset_mk_eq, Finset.map_insert, Finset.map_singleton]
    simpa only [Function.Embedding.coe_subtype, ← herase] using Finset.insert_erase hs.2

/-- The number of triangles containing a vertex `v` equals the number of edges of `G` with both
endpoints in the neighbor finset of `v`. -/
theorem vertexCliqueCount_three_eq_card_filter_edgeFinset {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (v : V) :
    G.vertexCliqueCount 3 v = #{e ∈ G.edgeFinset | e.toFinset ⊆ G.neighborFinset v} := by
  rw [vertexCliqueCount_three_eq_card_edgeFinset_induce,
    card_filter_edgeFinset_toFinset_subset (G := G) (G.neighborFinset v)]
  exact card_edgeFinset_induce_eq_of_eq (G.coe_neighborFinset v).symm

/-- Double-counting identity: summing `G.vertexCliqueCount k v` over all vertices `v` equals `k`
times the total number of `k`-cliques in `G`. -/
theorem sum_vertexCliqueCount_eq_mul_card_cliqueFinset {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (k : ℕ) :
    ∑ v : V, G.vertexCliqueCount k v = k * #(G.cliqueFinset k) := by
  simp only [vertexCliqueCount_def, Finset.card_filter]
  rw [Finset.sum_comm]
  have hterm : ∀ s ∈ G.cliqueFinset k, (∑ v : V, if v ∈ s then 1 else 0) = k := fun s hs ↦ by
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact (mem_cliqueFinset_iff.mp hs).card_eq
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Double-counting identity for triangles: summing `G.vertexCliqueCount 3 v` over all vertices
equals `3 * G.triangleCount`. -/
theorem sum_vertexCliqueCount_three_eq {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    ∑ v : V, G.vertexCliqueCount 3 v = 3 * G.triangleCount :=
  sum_vertexCliqueCount_eq_mul_card_cliqueFinset G 3

end Counts

/-! ### Edge-disjoint triangle families and packing number -/

section TrianglePacking

/-- A finite family `𝒯` of vertex sets is an *edge-disjoint triangle family* in `G` if every
member of `𝒯` is a `3`-clique of `G` and any two distinct members share at most one vertex. -/
def IsEdgeDisjointTriangleFamily {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (𝒯 : Finset (Finset V)) : Prop :=
  (∀ s ∈ 𝒯, G.IsNClique 3 s) ∧ (𝒯 : Set (Finset V)).Pairwise fun s t ↦ #(s ∩ t) ≤ 1

/-- Decidability instance for `SimpleGraph.IsEdgeDisjointTriangleFamily`. -/
instance instDecidableIsEdgeDisjointTriangleFamily {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (𝒯 : Finset (Finset V)) :
    Decidable (G.IsEdgeDisjointTriangleFamily 𝒯) :=
  decidable_of_iff
    ((∀ s ∈ 𝒯, G.IsNClique 3 s) ∧ ∀ s ∈ 𝒯, ∀ t ∈ 𝒯, s ≠ t → #(s ∩ t) ≤ 1)
    Iff.rfl

/-- Unfolding lemma for `SimpleGraph.IsEdgeDisjointTriangleFamily`. -/
theorem isEdgeDisjointTriangleFamily_def {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {𝒯 : Finset (Finset V)} :
    G.IsEdgeDisjointTriangleFamily 𝒯 ↔
      (∀ s ∈ 𝒯, G.IsNClique 3 s) ∧ (𝒯 : Set (Finset V)).Pairwise fun s t ↦ #(s ∩ t) ≤ 1 :=
  Iff.rfl

/-- Characterization of `SimpleGraph.IsEdgeDisjointTriangleFamily` in terms of `G.cliqueFinset 3`
for finite graphs. -/
theorem isEdgeDisjointTriangleFamily_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {𝒯 : Finset (Finset V)} :
    G.IsEdgeDisjointTriangleFamily 𝒯 ↔
      𝒯 ⊆ G.cliqueFinset 3 ∧ (𝒯 : Set (Finset V)).Pairwise fun s t ↦ #(s ∩ t) ≤ 1 := by
  simp only [isEdgeDisjointTriangleFamily_def, Finset.subset_iff, mem_cliqueFinset_iff]

/-- The empty family is an edge-disjoint triangle family in any graph. -/
@[simp]
theorem isEdgeDisjointTriangleFamily_empty {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    G.IsEdgeDisjointTriangleFamily ∅ := by
  simp [IsEdgeDisjointTriangleFamily]

/-- A singleton family `{s}` is an edge-disjoint triangle family iff `s` is a `3`-clique. -/
@[simp, grind =]
theorem isEdgeDisjointTriangleFamily_singleton_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (s : Finset V) :
    G.IsEdgeDisjointTriangleFamily {s} ↔ G.IsNClique 3 s := by
  simp [IsEdgeDisjointTriangleFamily]

/-- Every member of an edge-disjoint triangle family in `G` is a `3`-clique of `G`. -/
theorem IsEdgeDisjointTriangleFamily.isNClique {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {𝒯 : Finset (Finset V)} (h𝒯 : G.IsEdgeDisjointTriangleFamily 𝒯) {s : Finset V}
    (hs : s ∈ 𝒯) :
    G.IsNClique 3 s :=
  h𝒯.1 s hs

/-- Any two distinct triangles in an edge-disjoint triangle family share at most one vertex. -/
theorem IsEdgeDisjointTriangleFamily.card_inter_le_one {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {𝒯 : Finset (Finset V)} (h𝒯 : G.IsEdgeDisjointTriangleFamily 𝒯)
    {s t : Finset V} (hs : s ∈ 𝒯) (ht : t ∈ 𝒯) (hne : s ≠ t) :
    #(s ∩ t) ≤ 1 :=
  h𝒯.2 hs ht hne

/-- Any subfamily of an edge-disjoint triangle family is again an edge-disjoint triangle family. -/
theorem IsEdgeDisjointTriangleFamily.subset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {𝒯 𝒯' : Finset (Finset V)} (h𝒯 : G.IsEdgeDisjointTriangleFamily 𝒯) (hsub : 𝒯' ⊆ 𝒯) :
    G.IsEdgeDisjointTriangleFamily 𝒯' :=
  ⟨fun s hs ↦ h𝒯.1 s (hsub hs), h𝒯.2.mono hsub⟩

/-- Edge-disjoint triangle families are preserved when adding edges to the ambient graph. -/
@[mono]
theorem IsEdgeDisjointTriangleFamily.mono {V : Type*} [DecidableEq V] {G H : SimpleGraph V}
    (h : G ≤ H) {𝒯 : Finset (Finset V)} (h𝒯 : G.IsEdgeDisjointTriangleFamily 𝒯) :
    H.IsEdgeDisjointTriangleFamily 𝒯 :=
  ⟨fun s hs ↦ (h𝒯.1 s hs).mono h, h𝒯.2⟩

/-- Mapping a family of vertex sets along an embedding preserves being an edge-disjoint triangle
family. -/
theorem isEdgeDisjointTriangleFamily_map_iff {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} (f : V ↪ W) {𝒯 : Finset (Finset V)} :
    (G.map f).IsEdgeDisjointTriangleFamily (𝒯.map ⟨Finset.map f, Finset.map_injective f⟩) ↔
      G.IsEdgeDisjointTriangleFamily 𝒯 := by
  simp only [isEdgeDisjointTriangleFamily_def]
  refine ⟨fun ⟨hcl, hpw⟩ ↦ ⟨fun s hs ↦ ?_, fun s hs t ht hne ↦ ?_⟩,
    fun ⟨hcl, hpw⟩ ↦ ⟨fun s hs ↦ ?_, fun s hs t ht hne ↦ ?_⟩⟩
  · obtain ⟨s', hs', hmap⟩ := (isNClique_map_iff (by decide)).mp
      (hcl (s.map f) (Finset.mem_map.mpr ⟨s, hs, rfl⟩))
    exact Finset.map_injective f hmap ▸ hs'
  · have hle := hpw (Finset.mem_map.mpr ⟨s, hs, rfl⟩) (Finset.mem_map.mpr ⟨t, ht, rfl⟩)
      ((Finset.map_injective f).ne hne)
    change #(s.map f ∩ t.map f) ≤ 1 at hle; rwa [← Finset.map_inter, Finset.card_map] at hle
  · rcases Finset.mem_map.mp hs with ⟨s', hs', rfl⟩; exact (hcl s' hs').map
  · rcases Finset.mem_map.mp hs with ⟨s', hs', rfl⟩; rcases Finset.mem_map.mp ht with ⟨t', ht', rfl⟩
    have hle := hpw hs' ht' (fun h ↦ hne (by simp [h]))
    change #(s'.map f ∩ t'.map f) ≤ 1; rwa [← Finset.map_inter, Finset.card_map]

/-- Graph isomorphisms preserve edge-disjoint triangle families. -/
theorem isEdgeDisjointTriangleFamily_congr {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {𝒯 : Finset (Finset V)} :
    H.IsEdgeDisjointTriangleFamily
        (𝒯.map ⟨Finset.map e.toEquiv.toEmbedding, Finset.map_injective _⟩) ↔
      G.IsEdgeDisjointTriangleFamily 𝒯 := by
  rw [← isEdgeDisjointTriangleFamily_map_iff e.toEquiv.toEmbedding, map_toEmbedding_eq e]

/-- The full family of `3`-cliques in `G` is edge-disjoint iff `G.EdgeDisjointTriangles` holds. -/
theorem isEdgeDisjointTriangleFamily_cliqueFinset_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsEdgeDisjointTriangleFamily (G.cliqueFinset 3) ↔ G.EdgeDisjointTriangles := by
  rw [isEdgeDisjointTriangleFamily_iff, and_iff_right Subset.rfl, EdgeDisjointTriangles,
    coe_cliqueFinset]
  refine ⟨fun h s hs t ht hne a ha b hb ↦
    Finset.card_le_one.mp (h hs ht hne) a (Finset.mem_inter.mpr ha) b (Finset.mem_inter.mpr hb),
    fun h s hs t ht hne ↦ Finset.card_le_one.mpr fun a ha b hb ↦
      h hs ht hne (Finset.mem_inter.mp ha) (Finset.mem_inter.mp hb)⟩

/-- Every edge-disjoint triangle family `𝒯` in `G` satisfies `3 * #𝒯 ≤ #G.edgeFinset`. -/
theorem IsEdgeDisjointTriangleFamily.three_mul_card_le_card_edgeFinset {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {𝒯 : Finset (Finset V)}
    (h𝒯 : G.IsEdgeDisjointTriangleFamily 𝒯) :
    3 * #𝒯 ≤ #G.edgeFinset := by
  rw [mul_comm, ← mul_one #G.edgeFinset]
  refine Finset.card_mul_le_card_mul (fun s e ↦ e ∈ s.sym2) ?_ ?_
  · intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp (h𝒯.isNClique hs)
    have hcard : #{s(a, b), s(a, c), s(b, c)} = 3 := by
      refine Finset.card_eq_three.mpr ⟨s(a, b), s(a, c), s(b, c), ?_, ?_, ?_, rfl⟩ <;>
        simp [hab.ne, hac.ne, hbc.ne]
    rw [← hcard]; exact Finset.card_mono (by simp [Finset.insert_subset_iff, hab, hac, hbc])
  · intro e he
    refine Finset.card_le_one.mpr fun s hs t ht ↦ ?_
    rw [Finset.mem_bipartiteBelow] at hs ht; by_contra hne
    have hdiag : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeFinset he
    induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hdiag
    have hsub : {a, b} ⊆ s ∩ t := fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_sym2_iff.mp hs.2) _ (Sym2.mem_mk_left _ _),
          (Finset.mem_sym2_iff.mp ht.2) _ (Sym2.mem_mk_left _ _)⟩
      · rw [Finset.mem_singleton.mp hw]
        exact Finset.mem_inter.mpr ⟨(Finset.mem_sym2_iff.mp hs.2) _ (Sym2.mem_mk_right _ _),
          (Finset.mem_sym2_iff.mp ht.2) _ (Sym2.mem_mk_right _ _)⟩
    have hle := h𝒯.card_inter_le_one hs.1 ht.1 hne
    have h2 : 2 ≤ #(s ∩ t) := (Finset.card_pair hab).symm ▸ Finset.card_le_card hsub
    omega

/-- The finset of all edge-disjoint triangle families in a finite simple graph `G`. -/
def edgeDisjointTriangleFamilies {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : Finset (Finset (Finset V)) :=
  (G.cliqueFinset 3).powerset.filter (G.IsEdgeDisjointTriangleFamily ·)

/-- Membership in `G.edgeDisjointTriangleFamilies` characterizes edge-disjoint triangle families. -/
@[simp, grind =]
theorem mem_edgeDisjointTriangleFamilies_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {𝒯 : Finset (Finset V)} :
    𝒯 ∈ G.edgeDisjointTriangleFamilies ↔ G.IsEdgeDisjointTriangleFamily 𝒯 := by
  simp only [edgeDisjointTriangleFamilies, Finset.mem_filter, Finset.mem_powerset,
    isEdgeDisjointTriangleFamily_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Every finite simple graph has at least one edge-disjoint triangle family (namely `∅`). -/
theorem edgeDisjointTriangleFamilies_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeDisjointTriangleFamilies.Nonempty :=
  ⟨∅, G.mem_edgeDisjointTriangleFamilies_iff.mpr (G.isEdgeDisjointTriangleFamily_empty)⟩

/-- The triangle packing number `t_e(G)`: the maximum size of an edge-disjoint triangle family
in a finite simple graph `G`. -/
def maxEdgeDisjointTriangles {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : ℕ :=
  G.edgeDisjointTriangleFamilies.sup Finset.card

/-- Unfolding lemma for `SimpleGraph.maxEdgeDisjointTriangles`. -/
theorem maxEdgeDisjointTriangles_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    G.maxEdgeDisjointTriangles = G.edgeDisjointTriangleFamilies.sup Finset.card := rfl

/-- The cardinality of any edge-disjoint triangle family in `G` is at most
`G.maxEdgeDisjointTriangles`. -/
theorem IsEdgeDisjointTriangleFamily.card_le_maxEdgeDisjointTriangles {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {𝒯 : Finset (Finset V)}
    (h𝒯 : G.IsEdgeDisjointTriangleFamily 𝒯) : #𝒯 ≤ G.maxEdgeDisjointTriangles :=
  Finset.le_sup (f := Finset.card) (G.mem_edgeDisjointTriangleFamilies_iff.mpr h𝒯)

/-- There exists an edge-disjoint triangle family in `G` whose cardinality equals
`G.maxEdgeDisjointTriangles`. -/
theorem exists_isEdgeDisjointTriangleFamily_card_eq_maxEdgeDisjointTriangles {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ 𝒯 : Finset (Finset V),
      G.IsEdgeDisjointTriangleFamily 𝒯 ∧ #𝒯 = G.maxEdgeDisjointTriangles := by
  obtain ⟨𝒯, hmem, hsup⟩ := Finset.exists_mem_eq_sup G.edgeDisjointTriangleFamilies
    G.edgeDisjointTriangleFamilies_nonempty Finset.card
  exact ⟨𝒯, G.mem_edgeDisjointTriangleFamilies_iff.mp hmem, hsup.symm⟩

/-- The triangle packing number `t_e(G)` is at most the total number of triangles in `G`. -/
theorem maxEdgeDisjointTriangles_le_triangleCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxEdgeDisjointTriangles ≤ G.triangleCount := by
  obtain ⟨𝒯, h𝒯, hcard⟩ := G.exists_isEdgeDisjointTriangleFamily_card_eq_maxEdgeDisjointTriangles
  rw [← hcard, triangleCount_def]
  exact Finset.card_le_card ((isEdgeDisjointTriangleFamily_iff.mp h𝒯).1)

/-- Three times the triangle packing number `t_e(G)` is at most the number of edges of `G`. -/
theorem three_mul_maxEdgeDisjointTriangles_le_card_edgeFinset {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    3 * G.maxEdgeDisjointTriangles ≤ #G.edgeFinset := by
  obtain ⟨𝒯, h𝒯, hcard⟩ := G.exists_isEdgeDisjointTriangleFamily_card_eq_maxEdgeDisjointTriangles
  exact hcard ▸ h𝒯.three_mul_card_le_card_edgeFinset

/-- The triangle packing number of the edgeless graph on a finite vertex type is zero. -/
@[simp, grind =]
theorem maxEdgeDisjointTriangles_bot {V : Type*} [Fintype V] [DecidableEq V] :
    (⊥ : SimpleGraph V).maxEdgeDisjointTriangles = 0 :=
  Nat.le_zero.mp ((maxEdgeDisjointTriangles_le_triangleCount _).trans_eq triangleCount_bot)

/-- The triangle packing number is zero iff the graph is triangle-free. -/
theorem maxEdgeDisjointTriangles_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxEdgeDisjointTriangles = 0 ↔ G.CliqueFree 3 := by
  refine ⟨fun h s hs ↦ ?_, fun h ↦ Nat.le_zero.mp
    (G.maxEdgeDisjointTriangles_le_triangleCount.trans_eq (G.triangleCount_eq_zero_iff.mpr h))⟩
  have h1 : 1 ≤ G.maxEdgeDisjointTriangles := by
    simpa using ((G.isEdgeDisjointTriangleFamily_singleton_iff s).mpr
      hs).card_le_maxEdgeDisjointTriangles
  omega

/-- The triangle packing number is monotone under the subgraph order on a fixed vertex type. -/
@[gcongr, mono]
theorem maxEdgeDisjointTriangles_mono {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G ≤ H) :
    G.maxEdgeDisjointTriangles ≤ H.maxEdgeDisjointTriangles := by
  obtain ⟨𝒯, h𝒯, hcard⟩ := G.exists_isEdgeDisjointTriangleFamily_card_eq_maxEdgeDisjointTriangles
  exact hcard ▸ (h𝒯.mono h).card_le_maxEdgeDisjointTriangles

/-- Mapping a finite graph along a vertex embedding preserves its triangle packing number. -/
@[simp, grind =]
theorem maxEdgeDisjointTriangles_map {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (G : SimpleGraph V) [DecidableRel G.Adj] (f : V ↪ W)
    [DecidableRel (G.map f).Adj] :
    (G.map f).maxEdgeDisjointTriangles = G.maxEdgeDisjointTriangles := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨𝒯', h𝒯', hcard'⟩ :=
      (G.map f).exists_isEdgeDisjointTriangleFamily_card_eq_maxEdgeDisjointTriangles
    choose φ hφ_cliq hφ_eq using fun s' (hs' : s' ∈ 𝒯') ↦
      (isNClique_map_iff (by decide)).mp (h𝒯'.isNClique hs')
    let 𝒯 : Finset (Finset V) := 𝒯'.attach.image fun x ↦ φ x.val x.property
    have h𝒯_fam : G.IsEdgeDisjointTriangleFamily 𝒯 := by
      refine ⟨fun s hs ↦ ?_, fun s hs t ht hne ↦ ?_⟩
      · rcases Finset.mem_image.mp hs with ⟨⟨s', hs'⟩, _, rfl⟩; exact hφ_cliq s' hs'
      · rcases Finset.mem_image.mp hs with ⟨⟨s', hs'⟩, _, rfl⟩
        rcases Finset.mem_image.mp ht with ⟨⟨t', ht'⟩, _, rfl⟩
        have hle := h𝒯'.card_inter_le_one hs' ht' (fun h ↦ by subst h; exact hne rfl)
        rwa [← hφ_eq s' hs', ← hφ_eq t' ht', ← Finset.map_inter, Finset.card_map] at hle
    have hinj : Function.Injective (fun x : {s' // s' ∈ 𝒯'} ↦ φ x.val x.property) := fun x y hxy ↦
      Subtype.ext (by
        have := congrArg (Finset.map f) hxy; rwa [hφ_eq x.val x.property,
          hφ_eq y.val y.property] at this)
    calc (G.map f).maxEdgeDisjointTriangles = #𝒯' := hcard'.symm
      _ = #𝒯'.attach := Finset.card_attach.symm
      _ = #𝒯 := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ G.maxEdgeDisjointTriangles := h𝒯_fam.card_le_maxEdgeDisjointTriangles
  · obtain ⟨𝒯, h𝒯, hcard⟩ := G.exists_isEdgeDisjointTriangleFamily_card_eq_maxEdgeDisjointTriangles
    rw [← hcard, ← Finset.card_map ⟨Finset.map f, Finset.map_injective f⟩]
    exact ((isEdgeDisjointTriangleFamily_map_iff f).mpr h𝒯).card_le_maxEdgeDisjointTriangles

/-- Graph isomorphisms preserve the triangle packing number `t_e(G)`. -/
theorem maxEdgeDisjointTriangles_eq_of_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) :
    G.maxEdgeDisjointTriangles = H.maxEdgeDisjointTriangles := by
  classical
  rw [← maxEdgeDisjointTriangles_map G e.toEquiv.toEmbedding,
    maxEdgeDisjointTriangles_def, maxEdgeDisjointTriangles_def]
  congr 1; ext 𝒯
  rw [mem_edgeDisjointTriangleFamilies_iff, mem_edgeDisjointTriangleFamilies_iff,
    isEdgeDisjointTriangleFamily_def, isEdgeDisjointTriangleFamily_def, map_toEmbedding_eq e]

/-- The triangle packing number `t_e(G)` equals the triangle count iff all triangles of `G` are
pairwise edge-disjoint. -/
theorem maxEdgeDisjointTriangles_eq_triangleCount_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxEdgeDisjointTriangles = G.triangleCount ↔ G.EdgeDisjointTriangles := by
  rw [← G.isEdgeDisjointTriangleFamily_cliqueFinset_iff]
  refine ⟨fun h ↦ ?_, fun h ↦
    le_antisymm G.maxEdgeDisjointTriangles_le_triangleCount h.card_le_maxEdgeDisjointTriangles⟩
  obtain ⟨𝒯, h𝒯, hcard⟩ := G.exists_isEdgeDisjointTriangleFamily_card_eq_maxEdgeDisjointTriangles
  have hsub : 𝒯 ⊆ G.cliqueFinset 3 := (isEdgeDisjointTriangleFamily_iff.mp h𝒯).1
  have hle : #(G.cliqueFinset 3) ≤ #𝒯 := by rw [hcard, ← triangleCount_def, h]
  rwa [Finset.eq_of_subset_of_card_le hsub hle] at h𝒯

end TrianglePacking

/-! ### Modular pigeonhole triangle packing lemma -/

section ModularPigeonhole

/-- **Modular pigeonhole packing lemma**: if `0 < r`, `h : V → ℕ`, and `𝒯` is a family of
triangles in `G` such that any two distinct triangles sharing at least two vertices have distinct
`h`-sums modulo `r`, then some residue class `k : Fin r` yields an edge-disjoint triangle
subfamily of size at least `#𝒯 / r` (stated multiplicatively as `#𝒯 ≤ r * #𝒯_k`). -/
theorem exists_isEdgeDisjointTriangleFamily_filter_sum_mod_eq {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 0 < r)
    (h : V → ℕ) {𝒯 : Finset (Finset V)} (h𝒯 : 𝒯 ⊆ G.cliqueFinset 3)
    (hmod : ∀ s ∈ 𝒯, ∀ t ∈ 𝒯, s ≠ t → 2 ≤ #(s ∩ t) →
      (∑ v ∈ s, h v) % r ≠ (∑ v ∈ t, h v) % r) :
    ∃ k : Fin r,
      G.IsEdgeDisjointTriangleFamily (𝒯.filter fun s ↦ (∑ v ∈ s, h v) % r = k) ∧
        #𝒯 ≤ r * #(𝒯.filter fun s ↦ (∑ v ∈ s, h v) % r = k) := by
  have hsum : ∑ k : Fin r, #(𝒯.filter fun s ↦ (∑ v ∈ s, h v) % r = k) = #𝒯 := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := 𝒯) (t := (Finset.univ : Finset (Fin r)))
      (f := fun s ↦ ⟨(∑ v ∈ s, h v) % r, Nat.mod_lt _ hr⟩) (fun _ _ ↦ Finset.mem_univ _)
    exact (hfib.trans (Finset.sum_congr rfl fun k _ ↦ by congr 1)).symm
  have h_exists : ∃ k : Fin r, #𝒯 ≤ r * #(𝒯.filter fun s ↦ (∑ v ∈ s, h v) % r = k) := by
    by_contra! hlt
    have hlt_sum := Finset.sum_lt_sum_of_nonempty (⟨⟨0, hr⟩, Finset.mem_univ _⟩ :
      (Finset.univ : Finset (Fin r)).Nonempty) (fun k _ ↦ hlt k)
    rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hlt_sum
    exact lt_irrefl _ hlt_sum
  obtain ⟨k, hk⟩ := h_exists
  refine ⟨k, isEdgeDisjointTriangleFamily_iff.mpr ⟨(Finset.filter_subset _ _).trans h𝒯, ?_⟩, hk⟩
  intro s hs t ht hne
  simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hs ht
  by_contra! hgt; exact hmod s hs.1 t ht.1 hne hgt (hs.2.trans ht.2.symm)

/-- Rational division form of
`SimpleGraph.exists_isEdgeDisjointTriangleFamily_filter_sum_mod_eq`. -/
theorem exists_isEdgeDisjointTriangleFamily_filter_sum_mod_eq_rat {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 0 < r)
    (h : V → ℕ) {𝒯 : Finset (Finset V)} (h𝒯 : 𝒯 ⊆ G.cliqueFinset 3)
    (hmod : ∀ s ∈ 𝒯, ∀ t ∈ 𝒯, s ≠ t → 2 ≤ #(s ∩ t) →
      (∑ v ∈ s, h v) % r ≠ (∑ v ∈ t, h v) % r) :
    ∃ k : Fin r,
      G.IsEdgeDisjointTriangleFamily (𝒯.filter fun s ↦ (∑ v ∈ s, h v) % r = k) ∧
        (#𝒯 : ℚ) / r ≤ #(𝒯.filter fun s ↦ (∑ v ∈ s, h v) % r = k) := by
  obtain ⟨k, hfam, hcard⟩ := exists_isEdgeDisjointTriangleFamily_filter_sum_mod_eq hr h h𝒯 hmod
  refine ⟨k, hfam, ?_⟩
  rw [div_le_iff₀ (Nat.cast_pos.mpr hr), mul_comm]
  exact_mod_cast hcard

private lemma mod_eq_imp_eq_of_add_mod_eq {r S u w : ℕ} (hu : u < r) (hw : w < r)
    (hmod : (S + u) % r = (S + w) % r) : u = w := by
  have hz : ((S + u : ℕ) : ZMod r) = ((S + w : ℕ) : ZMod r) :=
    (ZMod.natCast_eq_natCast_iff' _ _ r).mpr hmod
  push_cast at hz
  have hmod' : u % r = w % r := (ZMod.natCast_eq_natCast_iff' u w r).mp (add_left_cancel hz)
  rwa [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hw] at hmod'

private lemma sum_eq_sum_inter_add {V : Type*} [DecidableEq V] {a b : Finset V} {x : V}
    (hsub : b ⊆ a) (hx : a \ b = {x}) (f : V → ℕ) :
    ∑ v ∈ a, f v = (∑ v ∈ b, f v) + f x := by
  have ha : a = insert x b := by
    conv_lhs => rw [← Finset.union_sdiff_of_subset hsub, hx, Finset.union_singleton]
  have hx_not : x ∉ b := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).2
  conv_lhs => rw [ha]
  rw [Finset.sum_insert hx_not, add_comm]

/-- If `G` is `K₄`-free and its vertices are partitioned into `r` cliques via `c : V → Fin r`
(`0 < r`), then `G.triangleCount ≤ r * G.maxEdgeDisjointTriangles`. -/
theorem triangleCount_le_mul_maxEdgeDisjointTriangles_of_color {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : G.CliqueFree 4)
    {r : ℕ} (hr : 0 < r) (c : V → Fin r) (hc : ∀ i : Fin r, G.IsClique {v : V | c v = i}) :
    G.triangleCount ≤ r * G.maxEdgeDisjointTriangles := by
  have hmod : ∀ s ∈ G.cliqueFinset 3, ∀ t ∈ G.cliqueFinset 3, s ≠ t → 2 ≤ #(s ∩ t) →
      (∑ v ∈ s, (c v : ℕ)) % r ≠ (∑ v ∈ t, (c v : ℕ)) % r := by
    intro s hs t ht hne hinter hsum
    have hs3 := mem_cliqueFinset_iff.mp hs
    have ht3 := mem_cliqueFinset_iff.mp ht
    have hinter_lt : #(s ∩ t) < 3 := by
      by_contra! hge
      have hsub : s ∩ t = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (hs3.card_eq ▸ hge)
      exact hne (Finset.eq_of_subset_of_card_le (hsub ▸ Finset.inter_subset_right)
        (by rw [hs3.card_eq, ht3.card_eq]))
    have hinter_eq : #(s ∩ t) = 2 := by omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hs3.card_eq, hinter_eq] :
      #(s \ (s ∩ t)) = 1)
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, ht3.card_eq, hinter_eq] :
      #(t \ (s ∩ t)) = 1)
    have hx_mem := Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)
    have hy_mem := Finset.mem_sdiff.mp (hy ▸ Finset.mem_singleton_self y)
    have hxnt : x ∉ t := fun h ↦ hx_mem.2 (Finset.mem_inter.mpr ⟨hx_mem.1, h⟩)
    have hxy_ne : x ≠ y := fun h ↦ hxnt (h ▸ hy_mem.1)
    have hsum_s := sum_eq_sum_inter_add Finset.inter_subset_left hx fun v ↦ (c v : ℕ)
    have hsum_t := sum_eq_sum_inter_add Finset.inter_subset_right hy fun v ↦ (c v : ℕ)
    rw [hsum_s, hsum_t] at hsum
    have hcxy : c x = c y := Fin.ext (mod_eq_imp_eq_of_add_mod_eq (c x).isLt (c y).isLt hsum)
    have hcliq4 : G.IsClique (insert x (insert y (s ∩ t)) : Finset V) := by
      rw [Finset.coe_insert, Finset.coe_insert, isClique_insert, isClique_insert]
      refine ⟨⟨hs3.isClique.subset Finset.inter_subset_left,
        fun b hb hne_yb ↦ ht3.isClique hy_mem.1 (Finset.mem_inter.mp hb).2 hne_yb⟩,
        fun b hb hne_xb ↦ ?_⟩
      simp only [Set.mem_insert_iff, Finset.mem_coe] at hb
      rcases hb with rfl | hb
      · exact hc (c x) rfl hcxy.symm hxy_ne
      · exact hs3.isClique hx_mem.1 (Finset.mem_inter.mp hb).1 hne_xb
    have hcard4 : #(insert x (insert y (s ∩ t))) = 4 := by
      have hx_inter : x ∉ s ∩ t := fun h ↦ hxnt (Finset.mem_inter.mp h).2
      have hy_inter : y ∉ s ∩ t := fun h ↦ hy_mem.2 h
      rw [Finset.card_insert_of_notMem (by simp [hxy_ne, hx_inter]),
        Finset.card_insert_of_notMem hy_inter, hinter_eq]
    exact hfree (insert x (insert y (s ∩ t))) ⟨hcliq4, hcard4⟩
  obtain ⟨k, hfam, hcard⟩ := exists_isEdgeDisjointTriangleFamily_filter_sum_mod_eq hr
    (fun v ↦ (c v : ℕ)) Finset.Subset.rfl hmod
  exact hcard.trans (Nat.mul_le_mul_left r hfam.card_le_maxEdgeDisjointTriangles)

/-- Rational division form of `SimpleGraph.triangleCount_le_mul_maxEdgeDisjointTriangles_of_color`:
if `G` is `K₄`-free and its vertices are partitioned into `r` cliques (`0 < r`), then
`G.triangleCount / r ≤ G.maxEdgeDisjointTriangles`. -/
theorem div_le_maxEdgeDisjointTriangles_of_color {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : G.CliqueFree 4) {r : ℕ} (hr : 0 < r)
    (c : V → Fin r) (hc : ∀ i : Fin r, G.IsClique {v : V | c v = i}) :
    (G.triangleCount : ℚ) / r ≤ G.maxEdgeDisjointTriangles := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hr), mul_comm]
  exact_mod_cast triangleCount_le_mul_maxEdgeDisjointTriangles_of_color hfree hr c hc

end ModularPigeonhole

/-! ### Triangle-free edge bounds and non-augmentable matchings -/

section TriangleFreeMatching

/-- In a triangle-free finite graph `G`, the endpoints of any edge `G.Adj u v` have disjoint
neighborhoods, so `G.degree u + G.degree v ≤ Fintype.card V`. -/
theorem degree_add_degree_le_card_of_cliqueFree_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : G.CliqueFree 3) {u v : V}
    (huv : G.Adj u v) :
    G.degree u + G.degree v ≤ Fintype.card V := by
  classical
  have hdisj : Disjoint (G.neighborFinset u) (G.neighborFinset v) := Finset.disjoint_left.mpr
    fun w hwu hwv ↦ hfree {u, v, w} (is3Clique_triple_iff.mpr
      ⟨huv, (mem_neighborFinset ..).mp hwu, (mem_neighborFinset ..).mp hwv⟩)
  rw [← G.card_neighborFinset_eq_degree u, ← G.card_neighborFinset_eq_degree v,
    ← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_univ _

/-- In a triangle-free finite graph `G`, deleting the endpoints of an edge `G.Adj u v` leaves an
induced graph whose edge count satisfies
`#G.edgeFinset ≤ (Fintype.card V - 1) + #(G.induce ({u, v}ᶜ : Set V)).edgeFinset`. -/
theorem card_edgeFinset_le_card_sub_one_add_induce_sdiff_of_cliqueFree_three {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : G.CliqueFree 3) {u v : V} (huv : G.Adj u v) :
    #G.edgeFinset ≤ (Fintype.card V - 1) + #(G.induce ({u, v}ᶜ : Set V)).edgeFinset := by
  let S : Finset V := ({u, v} : Finset V)ᶜ
  have hcov : G.edgeFinset ⊆
      (G.incidenceFinset u ∪ G.incidenceFinset v) ∪ {e ∈ G.edgeFinset | e.toFinset ⊆ S} := by
    intro e he
    by_cases hmem : u ∈ e ∨ v ∈ e
    · rcases hmem with hu | hv
      · exact Finset.mem_union_left _
          (Finset.mem_union_left _ (mem_incidenceFinset.mpr ⟨mem_edgeFinset.mp he, hu⟩))
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (mem_incidenceFinset.mpr ⟨mem_edgeFinset.mp he, hv⟩))
    · push Not at hmem
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, fun w hw ↦ ?_⟩)
      rw [Sym2.mem_toFinset] at hw
      simp only [S, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hmem.1 (h ▸ hw), fun h ↦ hmem.2 (h ▸ hw)⟩
  have hinter_pos : 1 ≤ #(G.incidenceFinset u ∩ G.incidenceFinset v) :=
    Finset.card_pos.mpr ⟨s(u, v), Finset.mem_inter.mpr
      ⟨mem_incidenceFinset.mpr ⟨G.mem_edgeSet.mpr huv, Sym2.mem_mk_left u v⟩,
       mem_incidenceFinset.mpr ⟨G.mem_edgeSet.mpr huv, Sym2.mem_mk_right u v⟩⟩⟩
  have hunion_le : #(G.incidenceFinset u ∪ G.incidenceFinset v) ≤ Fintype.card V - 1 := by
    have hcard := Finset.card_union_add_card_inter (G.incidenceFinset u) (G.incidenceFinset v)
    rw [G.card_incidenceFinset_eq_degree u, G.card_incidenceFinset_eq_degree v] at hcard
    have hdeg := degree_add_degree_le_card_of_cliqueFree_three hfree huv; omega
  have hfilt_eq : #{e ∈ G.edgeFinset | e.toFinset ⊆ S} =
      #(G.induce ({u, v}ᶜ : Set V)).edgeFinset := by
    rw [card_filter_edgeFinset_toFinset_subset (G := G) S]
    exact card_edgeFinset_induce_eq_of_eq (by ext w; simp [S, and_comm])
  calc #G.edgeFinset
      ≤ #((G.incidenceFinset u ∪ G.incidenceFinset v) ∪ {e ∈ G.edgeFinset | e.toFinset ⊆ S}) :=
        Finset.card_le_card hcov
    _ ≤ #(G.incidenceFinset u ∪ G.incidenceFinset v) + #{e ∈ G.edgeFinset | e.toFinset ⊆ S} :=
        Finset.card_union_le _ _
    _ ≤ (Fintype.card V - 1) + #(G.induce ({u, v}ᶜ : Set V)).edgeFinset := by
        rw [hfilt_eq]; exact Nat.add_le_add_right hunion_le _

/-- The finset of vertices of `G` outside the support of a subgraph `M`. -/
noncomputable def unmatchedVertices {V : Type*} [Fintype V] (G : SimpleGraph V)
    (M : Subgraph G) : Finset V :=
  @Finset.filter V (fun v ↦ v ∉ M.support) (Classical.decPred _) Finset.univ

/-- Membership in `G.unmatchedVertices M` means the vertex lies outside `M.support`. -/
@[simp, grind =]
theorem mem_unmatchedVertices_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {M : Subgraph G}
    {v : V} : v ∈ G.unmatchedVertices M ↔ v ∉ M.support := by
  simp [unmatchedVertices]

/-- For a matching `M`, a vertex lies in `G.unmatchedVertices M` iff it is not in `M.verts`. -/
theorem Subgraph.IsMatching.mem_unmatchedVertices_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : Subgraph G} (hM : M.IsMatching) {v : V} : v ∈ G.unmatchedVertices M ↔ v ∉ M.verts := by
  rw [SimpleGraph.mem_unmatchedVertices_iff, hM.support_eq_verts]

/-- All vertices of a finite graph are unmatched with respect to the empty subgraph `⊥`. -/
@[simp, grind =]
theorem unmatchedVertices_bot {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.unmatchedVertices ⊥ = Finset.univ := by
  ext v; simp [Subgraph.mem_support]

/-- A matching `M` has empty unmatched vertex set iff it is a perfect matching. -/
theorem Subgraph.IsMatching.unmatchedVertices_eq_empty_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} {M : Subgraph G} (hM : M.IsMatching) :
    G.unmatchedVertices M = ∅ ↔ M.IsPerfectMatching := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp_rw [hM.mem_unmatchedVertices_iff, not_not]
  exact ⟨fun h ↦ ⟨hM, h⟩, fun h ↦ h.2⟩

/-- A subgraph `M` of `G` is a *non-augmentable matching* if `M` is a matching and no edge of `G`
joins two vertices outside `M.support`. -/
def IsNonAugmentableMatching {V : Type*} (G : SimpleGraph V) (M : Subgraph G) : Prop :=
  M.IsMatching ∧ ∀ ⦃u v : V⦄, u ∉ M.support → v ∉ M.support → ¬ G.Adj u v

/-- Unfolding lemma for `SimpleGraph.IsNonAugmentableMatching`. -/
theorem isNonAugmentableMatching_def {V : Type*} {G : SimpleGraph V} {M : Subgraph G} :
    G.IsNonAugmentableMatching M ↔
      M.IsMatching ∧ ∀ ⦃u v : V⦄, u ∉ M.support → v ∉ M.support → ¬ G.Adj u v :=
  Iff.rfl

/-- Characterization of `SimpleGraph.IsNonAugmentableMatching` in terms of
`G.unmatchedVertices M` on finite vertex types. -/
theorem isNonAugmentableMatching_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : Subgraph G} :
    G.IsNonAugmentableMatching M ↔
      M.IsMatching ∧ ∀ u ∈ G.unmatchedVertices M, ∀ v ∈ G.unmatchedVertices M, ¬ G.Adj u v := by
  simp only [isNonAugmentableMatching_def, mem_unmatchedVertices_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ hu _ hv ↦ h2 hu hv⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun {u v} hu hv ↦ h2 u hu v hv⟩⟩

/-- Every non-augmentable matching is a matching. -/
theorem IsNonAugmentableMatching.isMatching {V : Type*} {G : SimpleGraph V} {M : Subgraph G}
    (hM : G.IsNonAugmentableMatching M) : M.IsMatching := hM.1

/-- No edge of `G` joins two unmatched vertices of a non-augmentable matching. -/
theorem IsNonAugmentableMatching.not_adj {V : Type*} {G : SimpleGraph V} {M : Subgraph G}
    (hM : G.IsNonAugmentableMatching M) {u v : V} (hu : u ∉ M.support) (hv : v ∉ M.support) :
    ¬ G.Adj u v := hM.2 hu hv

/-- The unmatched vertices of a non-augmentable matching form an independent set in `G`. -/
theorem IsNonAugmentableMatching.isIndepSet_unmatchedVertices {V : Type*} [Fintype V]
    {G : SimpleGraph V} {M : Subgraph G} (hM : G.IsNonAugmentableMatching M) :
    G.IsIndepSet (G.unmatchedVertices M : Set V) :=
  fun _ hu _ hv _ ↦ hM.not_adj (mem_unmatchedVertices_iff.mp hu) (mem_unmatchedVertices_iff.mp hv)

/-- The subgraph of `G` induced on the unmatched vertices of a non-augmentable matching is
edgeless. -/
theorem IsNonAugmentableMatching.induce_unmatchedVertices_eq_bot {V : Type*} [Fintype V]
    {G : SimpleGraph V} {M : Subgraph G} (hM : G.IsNonAugmentableMatching M) :
    G.induce (G.unmatchedVertices M : Set V) = ⊥ := by
  ext ⟨u, hu⟩ ⟨v, hv⟩; simp only [induce_adj, bot_adj, iff_false]
  exact hM.not_adj (mem_unmatchedVertices_iff.mp (Finset.mem_coe.mp hu))
    (mem_unmatchedVertices_iff.mp (Finset.mem_coe.mp hv))

/-- Every perfect matching is non-augmentable. -/
theorem Subgraph.IsPerfectMatching.isNonAugmentableMatching {V : Type*} {G : SimpleGraph V}
    {M : Subgraph G} (hM : M.IsPerfectMatching) : G.IsNonAugmentableMatching M :=
  ⟨hM.1, fun {u _} hu _ _ ↦ hu (hM.1.support_eq_verts.symm ▸ hM.2 u)⟩

/-- The empty subgraph `⊥` is a non-augmentable matching in `G` iff `G` is edgeless. -/
@[simp, grind =]
theorem isNonAugmentableMatching_bot_iff {V : Type*} (G : SimpleGraph V) :
    G.IsNonAugmentableMatching ⊥ ↔ G = ⊥ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · ext u v; simp only [bot_adj, iff_false]
    exact h.not_adj (by simp [Subgraph.mem_support]) (by simp [Subgraph.mem_support])
  · rintro rfl; exact ⟨fun _ hv ↦ hv.elim, fun {_ _} _ _ ↦ by simp⟩

/-- Graph isomorphisms preserve non-augmentable matchings. -/
theorem isNonAugmentableMatching_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {M : Subgraph G} :
    H.IsNonAugmentableMatching (M.map e.toHom) ↔ G.IsNonAugmentableMatching M := by
  have hsup : (M.map e.toHom).support = e '' M.support := by
    ext w; simp only [Subgraph.mem_support, Subgraph.map_adj, Relation.Map, Set.mem_image]
    constructor
    · rintro ⟨_, u, v, huv, rfl, _⟩; exact ⟨u, ⟨v, huv⟩, rfl⟩
    · rintro ⟨u, ⟨v, huv⟩, rfl⟩; exact ⟨e v, u, v, huv, rfl, rfl⟩
  rw [isNonAugmentableMatching_def, isNonAugmentableMatching_def, Subgraph.Iso.isMatching_map e]
  refine and_congr_right fun _ ↦ ⟨fun h {u v} hu hv hadj ↦ ?_, fun h {u v} hu hv hadj ↦ ?_⟩
  · exact h (by rwa [hsup, e.image_eq_preimage_symm, Set.mem_preimage, e.symm_apply_apply])
      (by rwa [hsup, e.image_eq_preimage_symm, Set.mem_preimage, e.symm_apply_apply])
      (e.map_adj_iff.mpr hadj)
  · exact h (fun hm ↦ hu (hsup ▸ ⟨e.symm u, hm, e.apply_symm_apply u⟩))
      (fun hm ↦ hv (hsup ▸ ⟨e.symm v, hm, e.apply_symm_apply v⟩)) (e.symm.map_adj_iff.mpr hadj)

/-- Every finite simple graph admits a non-augmentable matching. -/
theorem exists_isNonAugmentableMatching {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ M : Subgraph G, G.IsNonAugmentableMatching M := by
  classical
  have hfv : Fintype V := Fintype.ofFinite V
  let matchings : Finset (Subgraph G) := Finset.univ.filter (fun M : Subgraph G ↦ M.IsMatching)
  have hne : matchings.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ h ↦ h.elim⟩⟩
  obtain ⟨M, hM_mem, hM_max⟩ :=
    matchings.exists_max_image (fun N : Subgraph G ↦ #N.edgeSet.toFinset) hne
  have hM : M.IsMatching := (Finset.mem_filter.mp hM_mem).2
  refine ⟨M, hM, fun {u v} hu hv huv ↦ ?_⟩
  have hdisj : Disjoint M.support (G.subgraphOfAdj huv).support := by
    rw [support_subgraphOfAdj huv, Set.disjoint_insert_right, Set.disjoint_singleton_right]
    exact ⟨hu, hv⟩
  let M' : Subgraph G := M ⊔ G.subgraphOfAdj huv
  have hM' : M'.IsMatching := hM.sup (Subgraph.IsMatching.subgraphOfAdj huv) hdisj
  have hnot : s(u, v) ∉ M.edgeSet := fun he ↦
    hu ((Subgraph.mem_support _).mpr ⟨v, Subgraph.mem_edgeSet.mp he⟩)
  have hset : M'.edgeSet.toFinset = insert s(u, v) M.edgeSet.toFinset := by
    ext e; simp [M', Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj]
  have hle := hM_max M' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'⟩)
  rw [hset, Finset.card_insert_of_notMem (by simpa using hnot)] at hle; omega

/-- For any matching `M` of `G` on a finite vertex type, the number of unmatched vertices plus
twice the number of edges in `M.coe` equals `Fintype.card V`. -/
theorem Subgraph.IsMatching.card_unmatchedVertices_add_two_mul_card_edgeFinset {V : Type*}
    [Fintype V] {G : SimpleGraph V} {M : Subgraph G} (hM : M.IsMatching)
    [Fintype M.coe.edgeSet] :
    #(G.unmatchedVertices M) + 2 * #M.coe.edgeFinset = Fintype.card V := by
  classical
  have hf : Fintype M.verts := Fintype.ofFinite _
  have hverts : M.verts.toFinset.card = 2 * #M.coe.edgeFinset := by
    have hdeg := M.coe.sum_degrees_eq_twice_card_edges
    have hsum : (∑ v : M.verts, M.coe.degree v) = M.verts.toFinset.card := by
      calc ∑ v : M.verts, M.coe.degree v = ∑ _v : M.verts, 1 := Finset.sum_congr rfl fun v _ ↦ by
            rw [M.coe_degree v, M.degree_eq_one_iff_existsUnique_adj]; exact hM v.property
        _ = M.verts.toFinset.card := by simp [Set.toFinset_card]
    have heq : (∑ v : M.verts, M.coe.degree v) = 2 * #M.coe.edgeFinset := by convert hdeg
    rw [← hsum, heq]
  have hpart : #(G.unmatchedVertices M) + M.verts.toFinset.card = Fintype.card V := by
    have hcompl : G.unmatchedVertices M = (M.verts.toFinset)ᶜ := by
      ext v; simp [hM.mem_unmatchedVertices_iff]
    rw [hcompl, Finset.card_compl, Nat.sub_add_cancel (Finset.card_le_univ _)]
  omega

/-- Equivalent edge-set cardinality relation for matchings on a finite vertex type:
`#(G.unmatchedVertices M) + 2 * #M.edgeSet.toFinset = Fintype.card V`. -/
theorem Subgraph.IsMatching.card_unmatchedVertices_add_two_mul_card_edgeSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} {M : Subgraph G} (hM : M.IsMatching) [Fintype M.edgeSet] :
    #(G.unmatchedVertices M) + 2 * #M.edgeSet.toFinset = Fintype.card V := by
  classical
  let instCoe : Fintype M.coe.edgeSet := Fintype.ofFinite _
  have hbij : @Fintype.card M.coe.edgeSet instCoe = Fintype.card M.edgeSet := by
    refine Fintype.card_of_bijective
      (f := fun e : M.coe.edgeSet ↦ ⟨Sym2.map Subtype.val e.val,
        M.image_coe_edgeSet_coe ▸ Set.mem_image_of_mem _ e.property⟩)
      ⟨fun _ _ h ↦ Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h)),
       fun e ↦ ?_⟩
    have he : e.val ∈ Sym2.map Subtype.val '' M.coe.edgeSet := by
      rw [M.image_coe_edgeSet_coe]; exact e.property
    rcases he with ⟨e', he', heq⟩
    exact ⟨⟨e', he'⟩, Subtype.ext heq⟩
  have h1 := @Subgraph.IsMatching.card_unmatchedVertices_add_two_mul_card_edgeFinset _ _ _ _ hM
    instCoe
  have hcoe_card : @Finset.card (Sym2 M.verts) (@SimpleGraph.edgeFinset M.verts M.coe instCoe) =
      @Fintype.card M.coe.edgeSet instCoe := by
    rw [← @SimpleGraph.card_edgeSet M.verts M.coe instCoe]
  rwa [hcoe_card, hbij, ← Set.toFinset_card] at h1

end TriangleFreeMatching

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

/-- Positive witness for `IsEdgeDisjointTriangleFamily`: in `K₃` on `Fin 3`, the singleton family
`{Finset.univ}` is an edge-disjoint triangle family. -/
theorem isEdgeDisjointTriangleFamily_top_fin_three_witness :
    (⊤ : SimpleGraph (Fin 3)).IsEdgeDisjointTriangleFamily {(Finset.univ : Finset (Fin 3))} := by
  rw [isEdgeDisjointTriangleFamily_singleton_iff, isNClique_iff]
  exact ⟨IsClique.top _, Finset.card_fin 3⟩

/-- Negative witness for `IsEdgeDisjointTriangleFamily`: in `K₄` on `Fin 4`, two triangles
sharing an edge are each `3`-cliques yet do not form an edge-disjoint triangle family. -/
theorem not_isEdgeDisjointTriangleFamily_top_fin_four_witness :
    (∀ s ∈ ({({0, 1, 2} : Finset (Fin 4)), {0, 1, 3}} : Finset (Finset (Fin 4))),
      (⊤ : SimpleGraph (Fin 4)).IsNClique 3 s) ∧
      ¬ (⊤ : SimpleGraph (Fin 4)).IsEdgeDisjointTriangleFamily
        ({({0, 1, 2} : Finset (Fin 4)), {0, 1, 3}} : Finset (Finset (Fin 4))) := by
  refine ⟨fun s hs ↦ ?_, fun h ↦ ?_⟩
  · rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨IsClique.top _, by decide⟩
    · rw [Finset.mem_singleton.mp hs]; exact ⟨IsClique.top _, by decide⟩
  · have hle := h.card_inter_le_one (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (by decide)
    have hcard : #(({0, 1, 2} : Finset (Fin 4)) ∩ {0, 1, 3}) = 2 := by decide
    omega

/-- Positive witness for `IsNonAugmentableMatching`: in `K₃` on `Fin 3`, a single-edge subgraph
is a non-augmentable matching that is not a perfect matching. -/
theorem isNonAugmentableMatching_top_fin_three_witness :
    ∃ M : Subgraph (⊤ : SimpleGraph (Fin 3)),
      (⊤ : SimpleGraph (Fin 3)).IsNonAugmentableMatching M ∧ ¬ M.IsPerfectMatching := by
  let h01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  let M : Subgraph (⊤ : SimpleGraph (Fin 3)) := (⊤ : SimpleGraph (Fin 3)).subgraphOfAdj h01
  refine ⟨M, ⟨Subgraph.IsMatching.subgraphOfAdj h01, fun {u v} hu hv hadj ↦ ?_⟩, fun hperf ↦ ?_⟩
  · rw [support_subgraphOfAdj h01] at hu hv; fin_cases u <;> fin_cases v <;> simp_all
  · have h2 : (2 : Fin 3) ∈ M.verts := hperf.2 2; simp [M] at h2

/-- Negative witness for `IsNonAugmentableMatching`: in `K₄` on `Fin 4`, a single-edge subgraph
is a matching yet fails to be non-augmentable. -/
theorem not_isNonAugmentableMatching_top_fin_four_witness :
    ∃ M : Subgraph (⊤ : SimpleGraph (Fin 4)),
      M.IsMatching ∧ ¬ (⊤ : SimpleGraph (Fin 4)).IsNonAugmentableMatching M := by
  let h01 : (⊤ : SimpleGraph (Fin 4)).Adj 0 1 := by decide
  let M : Subgraph (⊤ : SimpleGraph (Fin 4)) := (⊤ : SimpleGraph (Fin 4)).subgraphOfAdj h01
  refine ⟨M, Subgraph.IsMatching.subgraphOfAdj h01, fun h ↦ ?_⟩
  have hsup : M.support = {0, 1} := support_subgraphOfAdj h01
  exact h.not_adj (u := 2) (v := 3) (by simp [hsup]) (by simp [hsup]) (by decide)

end Witnesses

end SimpleGraph
