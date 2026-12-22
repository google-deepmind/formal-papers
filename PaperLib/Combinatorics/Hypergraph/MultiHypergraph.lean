module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Edge-Indexed Multi-Hypergraphs, Transpose Duality, Levi Graphs, and `k`-Cores

This module formalizes edge-indexed finite multi-hypergraphs `MultiHypergraph V E` over ambient
vertex and edge-index types `(V, E)`. Indexing hyperedges explicitly allows parallel hyperedges
and makes hypergraph transposition (`MultiHypergraph.dual`) a strict involution on
`MultiHypergraph V E`, exchanging vertex degrees with hyperedge cardinalities, `k`-regularity with
`k`-uniformity, and inducing a summand-swap graph isomorphism between bipartite Levi incidence
graphs (`MultiHypergraph.leviGraph`). We also develop vertex contraction, induced subhypergraphs,
parallel and sequential `k`-stripping, and the maximality and order-invariance of the `k`-core.

## Main declarations

- `MultiHypergraph`, `MultiHypergraph.empty`, `MultiHypergraph.incEdges`, `MultiHypergraph.degree`,
  `MultiHypergraph.flags`, `MultiHypergraph.IsUniform`, `MultiHypergraph.IsRegular`: edge-indexed
  finite multi-hypergraphs, incident-edge stars, vertex degrees, flags, uniformity, and regularity.
- `MultiHypergraph.dual`, `MultiHypergraph.dual_dual`, `MultiHypergraph.flagsDualEquiv`,
  `MultiHypergraph.degree_dual`, `MultiHypergraph.isRegular_dual_iff`,
  `MultiHypergraph.isUniform_dual_iff`, `MultiHypergraph.sum_degree_eq_card_flags`,
  `MultiHypergraph.sum_card_inc_eq_card_flags`, `MultiHypergraph.sum_degree_eq_sum_card_inc`:
  transpose duality, strict involutivity, flag swap equivalence, and flag handshaking identities.
- `MultiHypergraph.leviGraph`, `MultiHypergraph.isBipartite_leviGraph`,
  `MultiHypergraph.leviGraphDualIso`, `MultiHypergraph.leviGraphNeighborInlEquiv`,
  `MultiHypergraph.leviGraphNeighborInrEquiv`, `MultiHypergraph.contract`: bipartite Levi incidence
  graph, dual Levi isomorphism, neighborhood equivalences and degrees, and vertex contraction.
- `MultiHypergraph.IsSubhypergraph`, `MultiHypergraph.induce`, `MultiHypergraph.HasMinDegree`,
  `MultiHypergraph.stripStep`, `MultiHypergraph.kCore`, `MultiHypergraph.stripRemaining`,
  `MultiHypergraph.IsStripSeq`, `MultiHypergraph.IsCompleteStripSeq`,
  `MultiHypergraph.isSubhypergraph_kCore_of_hasMinDegree`,
  `MultiHypergraph.IsCompleteStripSeq.induce_eq_kCore`,
  `MultiHypergraph.exists_isCompleteStripSeq`: subhypergraphs, induced subhypergraphs, parallel and
  sequential `k`-stripping, and unique maximality and order-invariance of the `k`-core.
- `MultiHypergraph.parallelTriangleWitness`, `MultiHypergraph.regularCycleWitness`,
  `MultiHypergraph.nonuniformWitness`: concrete `[Nontrivial]` witnesses on `Fin 3` and `Fin 4`.

## References

* Béla Bollobás, David Pritchard, Thomas Rothvoß, Alex Scott, *Cover-Decomposition and
  Polychromatic Numbers*, arXiv:1009.6144 (2010) (source licensed under CC BY 3.0).
-/

@[expose] public section

open scoped Finset

/-- An *edge-indexed finite multi-hypergraph* over ambient vertex type `V` and edge-index type `E`
consists of finite sets `verts : Finset V` and `edges : Finset E` together with an incidence map
`inc : E → Finset V` such that `inc e ⊆ verts` for every `e ∈ edges` and `inc e = ∅` for every
`e ∉ edges`. -/
@[ext]
structure MultiHypergraph (V E : Type*) where
  /-- The finite vertex set `V(H)` of the multi-hypergraph. -/
  verts : Finset V
  /-- The finite edge-index set `E(H)` of the multi-hypergraph. -/
  edges : Finset E
  /-- The vertex-incidence map `ψ_H : E → Finset V` assigning to each edge index its incident
  vertices. -/
  inc : E → Finset V
  /-- Every active hyperedge `e ∈ edges` has all of its incident vertices inside `verts`. -/
  inc_subset_verts : ∀ ⦃e⦄, e ∈ edges → inc e ⊆ verts
  /-- Every inactive index `e ∉ edges` has empty incident vertex set. -/
  inc_eq_empty_of_notMem : ∀ ⦃e⦄, e ∉ edges → inc e = ∅

namespace MultiHypergraph

/-! ### Basic carrier API, flags, degrees, transpose duality, Levi graph, and contraction -/

section Basic

variable {V E W : Type*}

/-- The empty multi-hypergraph on `(V, E)` with no vertices and no hyperedges. -/
def empty : MultiHypergraph V E where
  verts := ∅
  edges := ∅
  inc := fun _ ↦ ∅
  inc_subset_verts _ h := False.elim (Finset.notMem_empty _ h)
  inc_eq_empty_of_notMem _ _ := rfl

/-- Definitional unfolding of `MultiHypergraph.empty`. -/
lemma empty_def :
    (empty : MultiHypergraph V E) =
      ⟨∅, ∅, fun _ ↦ ∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h), fun _ _ ↦ rfl⟩ := rfl

/-- The empty multi-hypergraph has no vertices. -/
@[simp, grind =] lemma empty_verts : (empty : MultiHypergraph V E).verts = ∅ := rfl

/-- The empty multi-hypergraph has no hyperedges. -/
@[simp, grind =] lemma empty_edges : (empty : MultiHypergraph V E).edges = ∅ := rfl

/-- Every edge index has empty incidence set in `MultiHypergraph.empty`. -/
@[simp, grind =] lemma empty_inc (e : E) : (empty : MultiHypergraph V E).inc e = ∅ := rfl

/-- If `v ∈ H.inc e`, then `e ∈ H.edges`. -/
lemma mem_edges_of_mem_inc {H : MultiHypergraph V E} {e : E} {v : V} (hv : v ∈ H.inc e) :
    e ∈ H.edges := by
  by_contra he
  rw [H.inc_eq_empty_of_notMem he] at hv
  exact Finset.notMem_empty _ hv

/-- If `v ∈ H.inc e`, then `v ∈ H.verts`. -/
lemma mem_verts_of_mem_inc {H : MultiHypergraph V E} {e : E} {v : V} (hv : v ∈ H.inc e) :
    v ∈ H.verts := H.inc_subset_verts (H.mem_edges_of_mem_inc hv) hv

/-- The finite set `E_H(v) = {e ∈ H.edges | v ∈ H.inc e}` of hyperedges incident to `v`. -/
noncomputable def incEdges (H : MultiHypergraph V E) (v : V) : Finset E :=
  @Finset.filter E (fun e ↦ v ∈ H.inc e) (Classical.decPred _) H.edges

/-- Definitional unfolding of `H.incEdges v`. -/
lemma incEdges_def (H : MultiHypergraph V E) (v : V) :
    H.incEdges v = @Finset.filter E (fun e ↦ v ∈ H.inc e) (Classical.decPred _) H.edges := rfl

/-- Membership characterization of `H.incEdges v`. -/
@[simp, grind =] lemma mem_incEdges_iff {H : MultiHypergraph V E} {v : V} {e : E} :
    e ∈ H.incEdges v ↔ e ∈ H.edges ∧ v ∈ H.inc e :=
  @Finset.mem_filter E (fun e ↦ v ∈ H.inc e) (Classical.decPred _) H.edges e

/-- Every incident hyperedge of `v` belongs to `H.edges`. -/
lemma incEdges_subset_edges (H : MultiHypergraph V E) (v : V) : H.incEdges v ⊆ H.edges :=
  @Finset.filter_subset E (fun e ↦ v ∈ H.inc e) (Classical.decPred _) H.edges

/-- A vertex outside `H.verts` is incident to no hyperedges of `H`. -/
lemma incEdges_eq_empty_of_notMem {H : MultiHypergraph V E} {v : V} (hv : v ∉ H.verts) :
    H.incEdges v = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  exact hv (H.inc_subset_verts (mem_incEdges_iff.mp he).1 (mem_incEdges_iff.mp he).2)

/-- Every vertex has empty incident-edge set in `MultiHypergraph.empty`. -/
@[simp, grind =] lemma empty_incEdges (v : V) : (empty : MultiHypergraph V E).incEdges v = ∅ := by
  ext e; simp

/-- The degree `d_H(v) = |E_H(v)|` of a vertex `v` in `H`, counting incident hyperedges with
multiplicity across distinct edge indices. -/
noncomputable def degree (H : MultiHypergraph V E) (v : V) : ℕ := #(H.incEdges v)

/-- Definitional unfolding of `H.degree v`. -/
lemma degree_def (H : MultiHypergraph V E) (v : V) : H.degree v = #(H.incEdges v) := rfl

/-- Any element outside `H.verts` has degree `0` in `H`. -/
lemma degree_eq_zero_of_notMem {H : MultiHypergraph V E} {v : V} (hv : v ∉ H.verts) :
    H.degree v = 0 := by
  rw [degree_def, incEdges_eq_empty_of_notMem hv, Finset.card_empty]

/-- Every vertex has degree `0` in `MultiHypergraph.empty`. -/
@[simp, grind =] lemma empty_degree (v : V) : (empty : MultiHypergraph V E).degree v = 0 := by
  rw [degree_def, empty_incEdges, Finset.card_empty]

/-- The finite set of flags `{(v, e) ∈ H.verts × H.edges | v ∈ H.inc e}` of `H`. -/
noncomputable def flags (H : MultiHypergraph V E) : Finset (V × E) :=
  @Finset.filter (V × E) (fun p ↦ p.1 ∈ H.inc p.2) (Classical.decPred _) (H.verts ×ˢ H.edges)

/-- Definitional unfolding of `H.flags`. -/
lemma flags_def (H : MultiHypergraph V E) :
    H.flags = @Finset.filter (V × E) (fun p ↦ p.1 ∈ H.inc p.2) (Classical.decPred _)
      (H.verts ×ˢ H.edges) := rfl

/-- Full three-conjunct membership characterization for `H.flags`. -/
lemma mem_flags_iff_mem_verts_and_edges {H : MultiHypergraph V E} {p : V × E} :
    p ∈ H.flags ↔ p.1 ∈ H.verts ∧ p.2 ∈ H.edges ∧ p.1 ∈ H.inc p.2 := by
  rw [flags_def, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_product]
  tauto

/-- Simplified membership characterization of `H.flags`. -/
@[simp, grind =] lemma mem_flags_iff {H : MultiHypergraph V E} {p : V × E} :
    p ∈ H.flags ↔ p.2 ∈ H.edges ∧ p.1 ∈ H.inc p.2 := by
  rw [mem_flags_iff_mem_verts_and_edges]
  exact ⟨fun ⟨_, he, hv⟩ ↦ ⟨he, hv⟩, fun ⟨he, hv⟩ ↦ ⟨H.inc_subset_verts he hv, he, hv⟩⟩

/-- `MultiHypergraph.empty` has no flags. -/
@[simp, grind =] lemma empty_flags : (empty : MultiHypergraph V E).flags = ∅ := by
  ext p; simp

/-- A multi-hypergraph `H` is *`k`-uniform* if every hyperedge `e ∈ H.edges` has cardinality `k`. -/
def IsUniform (H : MultiHypergraph V E) (k : ℕ) : Prop := ∀ e ∈ H.edges, #(H.inc e) = k

/-- Definitional characterization of `H.IsUniform k`. -/
@[grind =] lemma isUniform_iff {H : MultiHypergraph V E} {k : ℕ} :
    H.IsUniform k ↔ ∀ e ∈ H.edges, #(H.inc e) = k := Iff.rfl

/-- A multi-hypergraph `H` is *`k`-regular* if every vertex `v ∈ H.verts` has degree `k`. -/
def IsRegular (H : MultiHypergraph V E) (k : ℕ) : Prop := ∀ v ∈ H.verts, H.degree v = k

/-- Definitional characterization of `H.IsRegular k`. -/
@[grind =] lemma isRegular_iff {H : MultiHypergraph V E} {k : ℕ} :
    H.IsRegular k ↔ ∀ v ∈ H.verts, H.degree v = k := Iff.rfl

/-- The *transpose dual* `H.dual` of an edge-indexed multi-hypergraph `H`, swapping vertices and
edge indices (`verts := H.edges`, `edges := H.verts`, `inc := H.incEdges`). -/
noncomputable def dual (H : MultiHypergraph V E) : MultiHypergraph E V where
  verts := H.edges
  edges := H.verts
  inc := H.incEdges
  inc_subset_verts v _ := H.incEdges_subset_edges v
  inc_eq_empty_of_notMem _ hv := H.incEdges_eq_empty_of_notMem hv

/-- Definitional unfolding of `H.dual`. -/
lemma dual_def (H : MultiHypergraph V E) :
    H.dual =
      ⟨H.edges, H.verts, H.incEdges, fun v _ ↦ H.incEdges_subset_edges v,
        fun _ hv ↦ H.incEdges_eq_empty_of_notMem hv⟩ := rfl

/-- The vertex set of `H.dual` is `H.edges`. -/
@[simp, grind =] lemma dual_verts (H : MultiHypergraph V E) : H.dual.verts = H.edges := rfl

/-- The edge-index set of `H.dual` is `H.verts`. -/
@[simp, grind =] lemma dual_edges (H : MultiHypergraph V E) : H.dual.edges = H.verts := rfl

/-- The incidence map of `H.dual` at `v` is `H.incEdges v`. -/
@[simp, grind =] lemma dual_inc (H : MultiHypergraph V E) (v : V) :
    H.dual.inc v = H.incEdges v := rfl

/-- The *Levi incidence graph* of `H`: the computable bipartite simple graph on
`H.verts ⊕ H.edges` in which `Sum.inl v` and `Sum.inr e` are adjacent iff `(v : V) ∈ H.inc (e : E)`,
with no edges inside `H.verts` or inside `H.edges`. -/
def leviGraph (H : MultiHypergraph V E) : SimpleGraph (H.verts ⊕ H.edges) where
  Adj | Sum.inl v, Sum.inr e | Sum.inr e, Sum.inl v => (v : V) ∈ H.inc (e : E) | _, _ => False
  symm := ⟨fun u w ↦ by cases u <;> cases w <;> exact id⟩
  loopless := ⟨fun u ↦ by cases u <;> exact id⟩

/-- Definitional unfolding of the adjacency relation of `H.leviGraph`. -/
lemma leviGraph_def (H : MultiHypergraph V E) :
    H.leviGraph.Adj = fun u w ↦ match u, w with
      | Sum.inl v, Sum.inr e | Sum.inr e, Sum.inl v => (v : V) ∈ H.inc (e : E)
      | _, _ => False := rfl

/-- Adjacency in `H.leviGraph` from a vertex node to an edge node. -/
@[simp, grind =] lemma leviGraph_adj_inl_inr (H : MultiHypergraph V E) (v : H.verts) (e : H.edges) :
    H.leviGraph.Adj (Sum.inl v) (Sum.inr e) ↔ (v : V) ∈ H.inc (e : E) := Iff.rfl

/-- Adjacency in `H.leviGraph` from an edge node to a vertex node. -/
@[simp, grind =] lemma leviGraph_adj_inr_inl (H : MultiHypergraph V E) (e : H.edges) (v : H.verts) :
    H.leviGraph.Adj (Sum.inr e) (Sum.inl v) ↔ (v : V) ∈ H.inc (e : E) := Iff.rfl

/-- No two vertex nodes are adjacent in `H.leviGraph`. -/
@[simp] lemma not_leviGraph_adj_inl_inl (H : MultiHypergraph V E) (v₁ v₂ : H.verts) :
    ¬ H.leviGraph.Adj (Sum.inl v₁) (Sum.inl v₂) := id

/-- No two edge nodes are adjacent in `H.leviGraph`. -/
@[simp] lemma not_leviGraph_adj_inr_inr (H : MultiHypergraph V E) (e₁ e₂ : H.edges) :
    ¬ H.leviGraph.Adj (Sum.inr e₁) (Sum.inr e₂) := id

/-- Characterization of adjacency in `H.leviGraph` across the two bipartition summands. -/
lemma leviGraph_adj_iff (H : MultiHypergraph V E) (u w : H.verts ⊕ H.edges) :
    H.leviGraph.Adj u w ↔
      (∃ (v : H.verts) (e : H.edges), u = Sum.inl v ∧ w = Sum.inr e ∧ (v : V) ∈ H.inc (e : E)) ∨
      (∃ (e : H.edges) (v : H.verts), u = Sum.inr e ∧ w = Sum.inl v ∧ (v : V) ∈ H.inc (e : E)) := by
  cases u <;> cases w <;> simp

/-- The Levi incidence graph of any multi-hypergraph is bipartite with parts `Set.range Sum.inl`
and `Set.range Sum.inr`. -/
theorem isBipartiteWith_leviGraph (H : MultiHypergraph V E) :
    H.leviGraph.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
  refine ⟨Set.disjoint_left.mpr ?_, fun u w hadj ↦ ?_⟩
  · rintro _ ⟨v, rfl⟩ ⟨e, h⟩; cases h
  · cases u <;> cases w
    · exact False.elim hadj
    · exact Or.inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · exact Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · exact False.elim hadj

/-- The Levi incidence graph of any multi-hypergraph is bipartite (`2`-colorable). -/
theorem isBipartite_leviGraph (H : MultiHypergraph V E) : H.leviGraph.IsBipartite :=
  H.isBipartiteWith_leviGraph.isBipartite

/-- *Vertex contraction* `H.contract φ` of `H` along a map `φ : V → W`, mapping `H.verts` and each
incident vertex set `H.inc e` forward by `φ` while keeping the edge-index set `H.edges`. -/
noncomputable def contract (H : MultiHypergraph V E) (φ : V → W) : MultiHypergraph W E where
  verts := @Finset.image V W (Classical.decEq W) φ H.verts
  edges := H.edges
  inc e := @Finset.image V W (Classical.decEq W) φ (H.inc e)
  inc_subset_verts e he := by
    let _ := Classical.decEq W
    exact Finset.image_subset_image (H.inc_subset_verts he)
  inc_eq_empty_of_notMem e he := by
    let _ := Classical.decEq W
    rw [H.inc_eq_empty_of_notMem he, Finset.image_empty]

/-- Definitional unfolding of `H.contract φ`. -/
lemma contract_def (H : MultiHypergraph V E) (φ : V → W) :
    (H.contract φ).verts = @Finset.image V W (Classical.decEq W) φ H.verts ∧
      (H.contract φ).edges = H.edges ∧
      ∀ e : E, (H.contract φ).inc e = @Finset.image V W (Classical.decEq W) φ (H.inc e) :=
  ⟨rfl, rfl, fun _ ↦ rfl⟩

/-- The vertex set of `H.contract φ` is the image of `H.verts` under `φ`. -/
@[simp, grind =] lemma contract_verts (H : MultiHypergraph V E) (φ : V → W) :
    (H.contract φ).verts = @Finset.image V W (Classical.decEq W) φ H.verts := rfl

/-- Vertex contraction preserves the edge-index set `H.edges`. -/
@[simp, grind =] lemma contract_edges (H : MultiHypergraph V E) (φ : V → W) :
    (H.contract φ).edges = H.edges := rfl

/-- The incidence set of `e` in `H.contract φ` is the image of `H.inc e` under `φ`. -/
@[simp, grind =] lemma contract_inc (H : MultiHypergraph V E) (φ : V → W) (e : E) :
    (H.contract φ).inc e = @Finset.image V W (Classical.decEq W) φ (H.inc e) := rfl

/-- Membership characterization of `(H.contract φ).verts`. -/
@[grind =] lemma mem_contract_verts_iff {H : MultiHypergraph V E} {φ : V → W} {w : W} :
    w ∈ (H.contract φ).verts ↔ ∃ v ∈ H.verts, φ v = w :=
  @Finset.mem_image V W (Classical.decEq W) φ H.verts w

/-- Membership characterization of `(H.contract φ).inc e`. -/
@[grind =] lemma mem_contract_inc_iff {H : MultiHypergraph V E} {φ : V → W} {e : E} {w : W} :
    w ∈ (H.contract φ).inc e ↔ ∃ v ∈ H.inc e, φ v = w :=
  @Finset.mem_image V W (Classical.decEq W) φ (H.inc e) w

end Basic

/-! ### Flag handshaking, involutive duality, and dual Levi graph isomorphism -/

section DualityAndLevi

variable {V E : Type*}

/-- Summing vertex degrees over `H.verts` counts the flags of `H`. -/
theorem sum_degree_eq_card_flags (H : MultiHypergraph V E) :
    ∑ v ∈ H.verts, H.degree v = #H.flags := by
  classical
  have hflags :
      H.flags =
        H.verts.biUnion fun v ↦
          (H.incEdges v).map ⟨fun e ↦ (v, e), fun _ _ h ↦ (Prod.mk.injEq _ _ _ _).mp h |>.2⟩ := by
    ext ⟨v, e⟩
    rw [mem_flags_iff_mem_verts_and_edges, Finset.mem_biUnion]
    exact ⟨fun ⟨hv, he, hve⟩ ↦ ⟨v, hv, Finset.mem_map.mpr ⟨e, mem_incEdges_iff.mpr ⟨he, hve⟩, rfl⟩⟩,
      fun ⟨_, hv', hp⟩ ↦ by
        rcases Finset.mem_map.mp hp with ⟨_, he', hpe⟩
        cases hpe
        exact ⟨hv', (mem_incEdges_iff.mp he').1, (mem_incEdges_iff.mp he').2⟩⟩
  rw [hflags, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun v _ ↦ by rw [Finset.card_map, degree_def]
  · intro v₁ _ v₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_map.mp hp₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hp₂ with ⟨_, _, h⟩
    exact hne ((Prod.mk.injEq _ _ _ _).mp h).1.symm

/-- Incident hyperedges of `e` in `H.dual` coincide with the incident vertices `H.inc e` in `H`. -/
@[simp, grind =] theorem incEdges_dual (H : MultiHypergraph V E) (e : E) :
    H.dual.incEdges e = H.inc e := by
  ext v; simp only [mem_incEdges_iff, dual_edges, dual_inc]
  exact ⟨fun ⟨_, _, hv⟩ ↦ hv, fun hv ↦ ⟨H.mem_verts_of_mem_inc hv, H.mem_edges_of_mem_inc hv, hv⟩⟩

/-- **Strict involutivity of transpose duality.** Taking the transpose dual twice recovers `H`
on the nose. -/
@[simp, grind =] theorem dual_dual (H : MultiHypergraph V E) : H.dual.dual = H :=
  MultiHypergraph.ext rfl rfl (funext H.incEdges_dual)

/-- Explicit coordinate-swap equivalence `(v, e) ↦ (e, v)` between the flags of `H` and the flags
of `H.dual`. -/
def flagsDualEquiv (H : MultiHypergraph V E) : H.flags ≃ H.dual.flags where
  toFun p := ⟨p.val.swap, by
    rcases p with ⟨⟨_, _⟩, hp⟩; rw [mem_flags_iff_mem_verts_and_edges] at hp ⊢
    simpa [and_left_comm, and_comm] using hp⟩
  invFun p := ⟨p.val.swap, by
    rcases p with ⟨⟨_, _⟩, hp⟩; rw [mem_flags_iff_mem_verts_and_edges] at hp ⊢
    simpa [and_left_comm, and_comm] using hp⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl

/-- Forward action of `H.flagsDualEquiv`: coordinate swap on the underlying flag pair. -/
@[simp, grind =] lemma flagsDualEquiv_apply (H : MultiHypergraph V E) (p : H.flags) :
    (H.flagsDualEquiv p : E × V) = p.val.swap := rfl

/-- Inverse action of `H.flagsDualEquiv`: coordinate swap on the underlying dual flag pair. -/
@[simp, grind =] lemma flagsDualEquiv_symm_apply (H : MultiHypergraph V E) (p : H.dual.flags) :
    (H.flagsDualEquiv.symm p : V × E) = p.val.swap := rfl

/-- `H` and `H.dual` have the same number of flags. -/
@[simp, grind =] theorem card_flags_dual (H : MultiHypergraph V E) : #H.dual.flags = #H.flags := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr H.flagsDualEquiv.symm

/-- In the transpose dual `H.dual`, the degree of any edge index `e : E` equals `#(H.inc e)`. -/
@[simp, grind =] theorem degree_dual (H : MultiHypergraph V E) (e : E) :
    H.dual.degree e = #(H.inc e) := by
  rw [degree_def, incEdges_dual]

/-- Summing hyperedge cardinalities over `H.edges` counts the flags of `H`. -/
theorem sum_card_inc_eq_card_flags (H : MultiHypergraph V E) :
    ∑ e ∈ H.edges, #(H.inc e) = #H.flags := by
  simpa using H.dual.sum_degree_eq_card_flags

/-- **Flag handshaking identity.** The sum of vertex degrees over `H.verts` equals the sum of
hyperedge cardinalities over `H.edges`. -/
theorem sum_degree_eq_sum_card_inc (H : MultiHypergraph V E) :
    ∑ v ∈ H.verts, H.degree v = ∑ e ∈ H.edges, #(H.inc e) :=
  (sum_degree_eq_card_flags H).trans (sum_card_inc_eq_card_flags H).symm

/-- `H.dual` is `k`-regular if and only if `H` is `k`-uniform. -/
@[simp, grind =] theorem isRegular_dual_iff (H : MultiHypergraph V E) (k : ℕ) :
    H.dual.IsRegular k ↔ H.IsUniform k := by
  simp [IsRegular, IsUniform]

/-- `H.dual` is `k`-uniform if and only if `H` is `k`-regular. -/
@[simp, grind =] theorem isUniform_dual_iff (H : MultiHypergraph V E) (k : ℕ) :
    H.dual.IsUniform k ↔ H.IsRegular k := by
  simp [IsUniform, IsRegular, degree_def]

/-- Explicit summand-swap graph isomorphism `H.verts ⊕ H.edges ≃ H.edges ⊕ H.verts` between the
Levi incidence graphs of `H` and `H.dual`. -/
def leviGraphDualIso (H : MultiHypergraph V E) : H.leviGraph ≃g H.dual.leviGraph where
  toEquiv := Equiv.sumComm H.verts H.edges
  map_rel_iff' {u w} := by
    cases u with
    | inl v =>
      cases w with
      | inl _ => exact Iff.rfl
      | inr e => change (e : E) ∈ H.dual.inc (v : V) ↔ (v : V) ∈ H.inc (e : E); simp [e.property]
    | inr e =>
      cases w with
      | inl v => change (e : E) ∈ H.dual.inc (v : V) ↔ (v : V) ∈ H.inc (e : E); simp [e.property]
      | inr _ => exact Iff.rfl

/-- The underlying equivalence of `H.leviGraphDualIso` is `Equiv.sumComm H.verts H.edges`. -/
@[simp, grind =] lemma leviGraphDualIso_toEquiv (H : MultiHypergraph V E) :
    H.leviGraphDualIso.toEquiv = Equiv.sumComm H.verts H.edges := rfl

/-- Forward application of `H.leviGraphDualIso`. -/
@[grind =] lemma leviGraphDualIso_apply (H : MultiHypergraph V E) (u : H.verts ⊕ H.edges) :
    H.leviGraphDualIso u = Equiv.sumComm H.verts H.edges u := rfl

/-- Inverse application of `H.leviGraphDualIso`. -/
@[grind =] lemma leviGraphDualIso_symm_apply (H : MultiHypergraph V E)
    (u : H.dual.verts ⊕ H.dual.edges) :
    H.leviGraphDualIso.symm u = Equiv.sumComm H.edges H.verts u := rfl

/-- Explicit equivalence between the Levi-graph neighbor set of a vertex node `Sum.inl v` and its
incident-edge finset `H.incEdges v`. -/
def leviGraphNeighborInlEquiv (H : MultiHypergraph V E) (v : H.verts) :
    H.leviGraph.neighborSet (Sum.inl v) ≃ H.incEdges v where
  toFun | ⟨Sum.inr e, h⟩ => ⟨e.val, mem_incEdges_iff.mpr ⟨e.property, h⟩⟩ | ⟨Sum.inl _,
    h⟩ => False.elim h
  invFun e := ⟨Sum.inr ⟨e.val, (mem_incEdges_iff.mp e.property).1⟩,
    (mem_incEdges_iff.mp e.property).2⟩
  left_inv | ⟨Sum.inr _, _⟩ => rfl | ⟨Sum.inl _, h⟩ => False.elim h
  right_inv _ := rfl

/-- Forward evaluation of `H.leviGraphNeighborInlEquiv v` on an edge neighbor `Sum.inr e`. -/
@[simp, grind =]
lemma coe_leviGraphNeighborInlEquiv_inr (H : MultiHypergraph V E) (v : H.verts) (e : H.edges)
    (h : H.leviGraph.Adj (Sum.inl v) (Sum.inr e)) :
    (H.leviGraphNeighborInlEquiv v ⟨Sum.inr e, h⟩ : E) = e := rfl

/-- Inverse evaluation of `H.leviGraphNeighborInlEquiv v` on an incident edge `e ∈ H.incEdges v`. -/
@[simp, grind =] lemma coe_leviGraphNeighborInlEquiv_symm (H : MultiHypergraph V E) (v : H.verts)
    (e : H.incEdges v) :
    ((H.leviGraphNeighborInlEquiv v).symm e : H.verts ⊕ H.edges) =
      Sum.inr ⟨e.val, (mem_incEdges_iff.mp e.property).1⟩ := rfl

/-- Explicit equivalence between the Levi-graph neighbor set of an edge node `Sum.inr e` and its
incident-vertex finset `H.inc e`. -/
def leviGraphNeighborInrEquiv (H : MultiHypergraph V E) (e : H.edges) :
    H.leviGraph.neighborSet (Sum.inr e) ≃ H.inc e where
  toFun | ⟨Sum.inl v, h⟩ => ⟨v.val, h⟩ | ⟨Sum.inr _, h⟩ => False.elim h
  invFun v := ⟨Sum.inl ⟨v.val, H.inc_subset_verts e.property v.property⟩, v.property⟩
  left_inv | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr _, h⟩ => False.elim h
  right_inv _ := rfl

/-- Forward evaluation of `H.leviGraphNeighborInrEquiv e` on a vertex neighbor `Sum.inl v`. -/
@[simp, grind =]
lemma coe_leviGraphNeighborInrEquiv_inl (H : MultiHypergraph V E) (e : H.edges) (v : H.verts)
    (h : H.leviGraph.Adj (Sum.inr e) (Sum.inl v)) :
    (H.leviGraphNeighborInrEquiv e ⟨Sum.inl v, h⟩ : V) = v := rfl

/-- Inverse evaluation of `H.leviGraphNeighborInrEquiv e` on an incident vertex `v ∈ H.inc e`. -/
@[simp, grind =]
lemma coe_leviGraphNeighborInrEquiv_symm (H : MultiHypergraph V E) (e : H.edges) (v : H.inc e) :
    ((H.leviGraphNeighborInrEquiv e).symm v : H.verts ⊕ H.edges) =
      Sum.inl ⟨v.val, H.inc_subset_verts e.property v.property⟩ := rfl

/-- Every vertex node `Sum.inl v` in `H.leviGraph` has `Nat.card` neighbor count `H.degree v`. -/
@[grind =] theorem natCard_neighborSet_leviGraph_inl (H : MultiHypergraph V E) (v : H.verts) :
    Nat.card (H.leviGraph.neighborSet (Sum.inl v)) = H.degree v := by
  rw [Nat.card_congr (H.leviGraphNeighborInlEquiv v), Nat.card_eq_fintype_card, Fintype.card_coe,
    degree_def]

/-- Every vertex node `Sum.inl v` in `H.leviGraph` has `Set.ncard` neighbor count `H.degree v`. -/
@[simp, grind =] theorem ncard_neighborSet_leviGraph_inl (H : MultiHypergraph V E) (v : H.verts) :
    (H.leviGraph.neighborSet (Sum.inl v)).ncard = H.degree v := by
  rw [← Nat.card_coe_set_eq, natCard_neighborSet_leviGraph_inl]

/-- Every edge node `Sum.inr e` in `H.leviGraph` has `Nat.card` neighbor count `#(H.inc e)`. -/
@[grind =] theorem natCard_neighborSet_leviGraph_inr (H : MultiHypergraph V E) (e : H.edges) :
    Nat.card (H.leviGraph.neighborSet (Sum.inr e)) = #(H.inc e) := by
  rw [Nat.card_congr (H.leviGraphNeighborInrEquiv e), Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Every edge node `Sum.inr e` in `H.leviGraph` has `Set.ncard` neighbor count `#(H.inc e)`. -/
@[simp, grind =] theorem ncard_neighborSet_leviGraph_inr (H : MultiHypergraph V E) (e : H.edges) :
    (H.leviGraph.neighborSet (Sum.inr e)).ncard = #(H.inc e) := by
  rw [← Nat.card_coe_set_eq, natCard_neighborSet_leviGraph_inr]

/-- Under decidable adjacency on `H.leviGraph`, `Sum.inl v` has graph degree `H.degree v`. -/
@[simp, grind =] theorem degree_leviGraph_inl (H : MultiHypergraph V E)
    [DecidableRel H.leviGraph.Adj] (v : H.verts) :
    H.leviGraph.degree (Sum.inl v) = H.degree v := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
    natCard_neighborSet_leviGraph_inl]

/-- Under decidable adjacency on `H.leviGraph`, `Sum.inr e` has graph degree `#(H.inc e)`. -/
@[simp, grind =] theorem degree_leviGraph_inr (H : MultiHypergraph V E)
    [DecidableRel H.leviGraph.Adj] (e : H.edges) :
    H.leviGraph.degree (Sum.inr e) = #(H.inc e) := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
    natCard_neighborSet_leviGraph_inr]

end DualityAndLevi

/-! ### Subhypergraphs, induced subhypergraphs, parallel `k`-stripping, and the `k`-core -/

section KCore

variable {V E : Type*}

/-- `H'` is a *subhypergraph* of `H` if `H'.verts ⊆ H.verts`, `H'.edges ⊆ H.edges`, and `H'.inc`
agrees with `H.inc` on every hyperedge `e ∈ H'.edges`. -/
def IsSubhypergraph (H' H : MultiHypergraph V E) : Prop :=
  H'.verts ⊆ H.verts ∧ H'.edges ⊆ H.edges ∧ ∀ ⦃e⦄, e ∈ H'.edges → H'.inc e = H.inc e

/-- Characterization of `H'.IsSubhypergraph H`. -/
@[simp, grind =] lemma isSubhypergraph_iff {H' H : MultiHypergraph V E} :
    H'.IsSubhypergraph H ↔
      H'.verts ⊆ H.verts ∧ H'.edges ⊆ H.edges ∧ ∀ ⦃e⦄, e ∈ H'.edges → H'.inc e = H.inc e :=
  Iff.rfl

/-- Subhypergraph inclusion is reflexive. -/
@[refl] theorem IsSubhypergraph.refl (H : MultiHypergraph V E) : H.IsSubhypergraph H :=
  ⟨Finset.Subset.refl _, Finset.Subset.refl _, fun _ _ ↦ rfl⟩

/-- Subhypergraph inclusion is transitive. -/
theorem IsSubhypergraph.trans {H₁ H₂ H₃ : MultiHypergraph V E}
    (h₁₂ : H₁.IsSubhypergraph H₂) (h₂₃ : H₂.IsSubhypergraph H₃) :
    H₁.IsSubhypergraph H₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.1.trans h₂₃.2.1, fun _ he ↦
    (h₁₂.2.2 he).trans (h₂₃.2.2 (h₁₂.2.1 he))⟩

/-- Subhypergraph inclusion is antisymmetric. -/
theorem IsSubhypergraph.antisymm {H₁ H₂ : MultiHypergraph V E}
    (h₁₂ : H₁.IsSubhypergraph H₂) (h₂₁ : H₂.IsSubhypergraph H₁) : H₁ = H₂ := by
  refine MultiHypergraph.ext (Finset.Subset.antisymm h₁₂.1 h₂₁.1)
    (Finset.Subset.antisymm h₁₂.2.1 h₂₁.2.1) ?_
  ext e v
  by_cases he : e ∈ H₁.edges
  · rw [h₁₂.2.2 he]
  · rw [H₁.inc_eq_empty_of_notMem he, H₂.inc_eq_empty_of_notMem fun h ↦ he (h₂₁.2.1 h)]

/-- Incident-edge sets are monotone with respect to subhypergraph inclusion. -/
theorem IsSubhypergraph.incEdges_subset {H' H : MultiHypergraph V E}
    (h : H'.IsSubhypergraph H) (v : V) : H'.incEdges v ⊆ H.incEdges v := fun _ he ↦
  mem_incEdges_iff.mpr ⟨h.2.1 (mem_incEdges_iff.mp he).1,
    h.2.2 (mem_incEdges_iff.mp he).1 ▸ (mem_incEdges_iff.mp he).2⟩

/-- Vertex degrees are monotone with respect to subhypergraph inclusion. -/
theorem IsSubhypergraph.degree_le {H' H : MultiHypergraph V E}
    (h : H'.IsSubhypergraph H) (v : V) : H'.degree v ≤ H.degree v :=
  Finset.card_le_card (h.incEdges_subset v)

/-- The *induced subhypergraph* `H.induce S` (`H[S]`) on a finite set `S : Finset V`, retaining
the vertices `v ∈ H.verts` lying in `S` and the hyperedges `e ∈ H.edges` with `H.inc e ⊆ S`. -/
noncomputable def induce (H : MultiHypergraph V E) (S : Finset V) : MultiHypergraph V E where
  verts := @Finset.filter V (· ∈ S) (Classical.decPred _) H.verts
  edges := @Finset.filter E (fun e ↦ H.inc e ⊆ S) (Classical.decPred _) H.edges
  inc e := @ite _ (e ∈ H.edges ∧ H.inc e ⊆ S) (Classical.dec _) (H.inc e) ∅
  inc_subset_verts e he := by
    classical
    have he' : e ∈ H.edges ∧ H.inc e ⊆ S :=
      (@Finset.mem_filter E (fun e ↦ H.inc e ⊆ S) (Classical.decPred _) H.edges e).mp he
    rw [Subsingleton.elim (Classical.dec (e ∈ H.edges ∧ H.inc e ⊆ S)) inferInstance,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h he')]
    exact fun v hv ↦ (@Finset.mem_filter V (· ∈ S) (Classical.decPred _) H.verts v).mpr
      ⟨H.inc_subset_verts he'.1 hv, he'.2 hv⟩
  inc_eq_empty_of_notMem e he := by
    classical
    have he' : ¬(e ∈ H.edges ∧ H.inc e ⊆ S) := fun h ↦
      he ((@Finset.mem_filter E (fun e ↦ H.inc e ⊆ S) (Classical.decPred _) H.edges e).mpr h)
    rw [Subsingleton.elim (Classical.dec (e ∈ H.edges ∧ H.inc e ⊆ S)) inferInstance]
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (he' h)

/-- Definitional unfolding of `H.induce S`. -/
lemma induce_def (H : MultiHypergraph V E) (S : Finset V) :
    (H.induce S).verts = @Finset.filter V (· ∈ S) (Classical.decPred _) H.verts ∧
      (H.induce S).edges =
        @Finset.filter E (fun e ↦ H.inc e ⊆ S) (Classical.decPred _) H.edges ∧
      ∀ e : E, (H.induce S).inc e =
        @ite _ (e ∈ H.edges ∧ H.inc e ⊆ S) (Classical.dec _) (H.inc e) ∅ :=
  ⟨rfl, rfl, fun _ ↦ rfl⟩

/-- The vertex set of `H.induce S` is `H.verts` filtered by membership in `S`. -/
@[simp] lemma induce_verts (H : MultiHypergraph V E) (S : Finset V) :
    (H.induce S).verts = @Finset.filter V (· ∈ S) (Classical.decPred _) H.verts := rfl

/-- The edge-index set of `H.induce S` is `H.edges` filtered by `H.inc e ⊆ S`. -/
lemma induce_edges (H : MultiHypergraph V E) (S : Finset V) :
    (H.induce S).edges = @Finset.filter E (fun e ↦ H.inc e ⊆ S) (Classical.decPred _) H.edges :=
  rfl

/-- Membership characterization of `(H.induce S).verts`. -/
@[grind =] lemma mem_induce_verts_iff {H : MultiHypergraph V E} {S : Finset V} {v : V} :
    v ∈ (H.induce S).verts ↔ v ∈ H.verts ∧ v ∈ S :=
  @Finset.mem_filter V (· ∈ S) (Classical.decPred _) H.verts v

/-- Membership characterization of `(H.induce S).edges`. -/
@[simp, grind =] lemma mem_induce_edges_iff {H : MultiHypergraph V E} {S : Finset V} {e : E} :
    e ∈ (H.induce S).edges ↔ e ∈ H.edges ∧ H.inc e ⊆ S :=
  @Finset.mem_filter E (fun e ↦ H.inc e ⊆ S) (Classical.decPred _) H.edges e

/-- On retained hyperedges `e ∈ (H.induce S).edges`, the induced incidence map agrees with
`H.inc`. -/
lemma induce_inc_of_mem {H : MultiHypergraph V E} {S : Finset V} {e : E}
    (he : e ∈ (H.induce S).edges) : (H.induce S).inc e = H.inc e := by
  classical
  change @ite _ (e ∈ H.edges ∧ H.inc e ⊆ S) (Classical.dec _) (H.inc e) ∅ = H.inc e
  rw [Subsingleton.elim (Classical.dec (e ∈ H.edges ∧ H.inc e ⊆ S)) inferInstance]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (mem_induce_edges_iff.mp he))

/-- Every vertex-induced subhypergraph `H.induce S` is a subhypergraph of `H`. -/
theorem isSubhypergraph_induce (H : MultiHypergraph V E) (S : Finset V) :
    (H.induce S).IsSubhypergraph H :=
  ⟨fun _ hv ↦ (mem_induce_verts_iff.mp hv).1,
   fun _ he ↦ (mem_induce_edges_iff.mp he).1,
   fun _ he ↦ induce_inc_of_mem he⟩

/-- Any subhypergraph `H'` of `H` with `H'.verts ⊆ S` is a subhypergraph of `H.induce S`. -/
theorem isSubhypergraph_induce_of_isSubhypergraph {H' H : MultiHypergraph V E} {S : Finset V}
    (hsub : H'.IsSubhypergraph H) (hverts : H'.verts ⊆ S) :
    H'.IsSubhypergraph (H.induce S) :=
  ⟨fun _ hv ↦ mem_induce_verts_iff.mpr ⟨hsub.1 hv, hverts hv⟩,
   fun _ he ↦ mem_induce_edges_iff.mpr
     ⟨hsub.2.1 he, hsub.2.2 he ▸ (H'.inc_subset_verts he).trans hverts⟩,
   fun _ he ↦ (hsub.2.2 he).trans (induce_inc_of_mem
     (mem_induce_edges_iff.mpr
       ⟨hsub.2.1 he, hsub.2.2 he ▸ (H'.inc_subset_verts he).trans hverts⟩)).symm⟩

/-- Tower law for induced subhypergraphs: `(H.induce S).induce S' = H.induce S'` when `S' ⊆ S`. -/
theorem induce_induce {H : MultiHypergraph V E} {S S' : Finset V} (hS : S' ⊆ S) :
    (H.induce S).induce S' = H.induce S' :=
  IsSubhypergraph.antisymm
    (isSubhypergraph_induce_of_isSubhypergraph
      ((isSubhypergraph_induce _ _).trans (isSubhypergraph_induce _ _))
      (fun _ hv ↦ (mem_induce_verts_iff.mp hv).2))
    (isSubhypergraph_induce_of_isSubhypergraph
      (isSubhypergraph_induce_of_isSubhypergraph (isSubhypergraph_induce _ _)
        (fun _ hv ↦ hS (mem_induce_verts_iff.mp hv).2))
      (fun _ hv ↦ (mem_induce_verts_iff.mp hv).2))

/-- Inducing `H` on its full vertex set `H.verts` recovers `H`. -/
@[simp, grind =] theorem induce_verts_self (H : MultiHypergraph V E) : H.induce H.verts = H :=
  IsSubhypergraph.antisymm (H.isSubhypergraph_induce H.verts)
    (isSubhypergraph_induce_of_isSubhypergraph (IsSubhypergraph.refl H) (Finset.Subset.refl _))

/-- `H` has *minimum degree at least `k`* if `k ≤ H.degree v` for all `v ∈ H.verts`. -/
def HasMinDegree (H : MultiHypergraph V E) (k : ℕ) : Prop := ∀ v ∈ H.verts, k ≤ H.degree v

/-- Characterization of `H.HasMinDegree k`. -/
@[simp, grind =] lemma hasMinDegree_iff {H : MultiHypergraph V E} {k : ℕ} :
    H.HasMinDegree k ↔ ∀ v ∈ H.verts, k ≤ H.degree v := Iff.rfl

/-- The *parallel `k`-stripping operator* `Φ_k`, mapping `H` to the subhypergraph induced on
`{v ∈ H.verts | k ≤ H.degree v}`. -/
noncomputable def stripStep (k : ℕ) (H : MultiHypergraph V E) : MultiHypergraph V E :=
  H.induce (@Finset.filter V (fun v ↦ k ≤ H.degree v) (Classical.decPred _) H.verts)

/-- Definitional unfolding of `stripStep k H`. -/
lemma stripStep_def (k : ℕ) (H : MultiHypergraph V E) :
    stripStep k H =
      H.induce (@Finset.filter V (fun v ↦ k ≤ H.degree v) (Classical.decPred _) H.verts) := rfl

/-- Membership characterization of `(stripStep k H).verts`. -/
@[simp, grind =] lemma mem_stripStep_verts_iff {k : ℕ} {H : MultiHypergraph V E} {v : V} :
    v ∈ (stripStep k H).verts ↔ v ∈ H.verts ∧ k ≤ H.degree v := by
  rw [stripStep_def, mem_induce_verts_iff, @Finset.mem_filter V _ (Classical.decPred _)]
  tauto

/-- `stripStep k H` is always a subhypergraph of `H`. -/
theorem isSubhypergraph_stripStep (k : ℕ) (H : MultiHypergraph V E) :
    (stripStep k H).IsSubhypergraph H :=
  H.isSubhypergraph_induce _

/-- `H` is a fixed point of `stripStep k` if and only if `H` has minimum degree at least `k`. -/
theorem stripStep_eq_self_iff_hasMinDegree {k : ℕ} {H : MultiHypergraph V E} :
    stripStep k H = H ↔ H.HasMinDegree k :=
  ⟨fun h _ hv ↦ (mem_stripStep_verts_iff.mp (h.symm ▸ hv)).2, fun hmin ↦
    IsSubhypergraph.antisymm (isSubhypergraph_stripStep k H)
      (isSubhypergraph_induce_of_isSubhypergraph (IsSubhypergraph.refl H) fun v hv ↦
        (@Finset.mem_filter V (fun v ↦ k ≤ H.degree v) (Classical.decPred _) H.verts v).mpr
          ⟨hv, hmin v hv⟩)⟩

/-- The *`k`-core* `H.kCore k` of `H`, defined by iterating the parallel `k`-stripping operator
`#H.verts` times: `(stripStep k)^[#H.verts] H`. -/
noncomputable def kCore (H : MultiHypergraph V E) (k : ℕ) : MultiHypergraph V E :=
  (stripStep k)^[#H.verts] H

/-- Definitional unfolding of `H.kCore k`. -/
lemma kCore_def (H : MultiHypergraph V E) (k : ℕ) : H.kCore k = (stripStep k)^[#H.verts] H := rfl

private lemma isSubhypergraph_iterate_stripStep (k : ℕ) (H : MultiHypergraph V E) :
    ∀ t : ℕ, ((stripStep k)^[t] H).IsSubhypergraph H
  | 0 => IsSubhypergraph.refl H
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    exact (isSubhypergraph_stripStep k _).trans (isSubhypergraph_iterate_stripStep k H t)

/-- The `k`-core `H.kCore k` is a subhypergraph of `H`. -/
theorem isSubhypergraph_kCore (H : MultiHypergraph V E) (k : ℕ) :
    (H.kCore k).IsSubhypergraph H :=
  isSubhypergraph_iterate_stripStep k H #H.verts

private lemma iterate_stripStep_eq_of_eq {k : ℕ} {H : MultiHypergraph V E} {t₀ : ℕ}
    (hfix : stripStep k ((stripStep k)^[t₀] H) = (stripStep k)^[t₀] H) :
    ∀ d : ℕ, (stripStep k)^[t₀ + d] H = (stripStep k)^[t₀] H
  | 0 => rfl
  | d + 1 => by
    rw [← Nat.add_assoc, Function.iterate_succ_apply', iterate_stripStep_eq_of_eq hfix d, hfix]

private lemma card_verts_stripStep_lt_of_ne {k : ℕ} {G : MultiHypergraph V E}
    (hne : stripStep k G ≠ G) : #(stripStep k G).verts < #G.verts :=
  Finset.card_lt_card ⟨(isSubhypergraph_stripStep k G).1, fun hsub ↦
    hne (stripStep_eq_self_iff_hasMinDegree.mpr fun _ hv ↦
      (mem_stripStep_verts_iff.mp (hsub hv)).2)⟩

/-- The `k`-core `H.kCore k` is a fixed point of `stripStep k`. -/
theorem stripStep_kCore (H : MultiHypergraph V E) (k : ℕ) :
    stripStep k (H.kCore k) = H.kCore k := by
  by_contra hnot
  have hchain : ∀ t ≤ #H.verts, #((stripStep k)^[t] H).verts + t ≤ #H.verts := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have ih' := ih (Nat.le_of_succ_le ht)
      have hne_t : stripStep k ((stripStep k)^[t] H) ≠ (stripStep k)^[t] H := fun hfix ↦ by
        have heq := iterate_stripStep_eq_of_eq hfix (#H.verts - t)
        rw [Nat.add_sub_of_le (Nat.le_of_succ_le ht)] at heq
        exact hnot (by rw [kCore_def, heq, hfix])
      have hlt := card_verts_stripStep_lt_of_ne hne_t
      rw [Function.iterate_succ_apply']
      omega
  have hlast := hchain #H.verts le_rfl
  have hlt_core := card_verts_stripStep_lt_of_ne hnot
  rw [kCore_def] at hlt_core
  omega

/-- The `k`-core `H.kCore k` has minimum degree at least `k`. -/
theorem hasMinDegree_kCore (H : MultiHypergraph V E) (k : ℕ) :
    (H.kCore k).HasMinDegree k :=
  stripStep_eq_self_iff_hasMinDegree.mp (H.stripStep_kCore k)

private lemma isSubhypergraph_stripStep_of_hasMinDegree {k : ℕ} {H' G : MultiHypergraph V E}
    (hsub : H'.IsSubhypergraph G) (hmin : H'.HasMinDegree k) :
    H'.IsSubhypergraph (stripStep k G) :=
  isSubhypergraph_induce_of_isSubhypergraph hsub fun v hv ↦
    (@Finset.mem_filter V (fun v ↦ k ≤ G.degree v) (Classical.decPred _) G.verts v).mpr
      ⟨hsub.1 hv, (hmin v hv).trans (hsub.degree_le v)⟩

/-- **Maximality of the `k`-core.** Every subhypergraph `H'` of `H` of minimum degree at least `k`
is a subhypergraph of `H.kCore k`. -/
theorem isSubhypergraph_kCore_of_hasMinDegree {H' H : MultiHypergraph V E} {k : ℕ}
    (hsub : H'.IsSubhypergraph H) (hmin : H'.HasMinDegree k) :
    H'.IsSubhypergraph (H.kCore k) := by
  have hit : ∀ t : ℕ, H'.IsSubhypergraph ((stripStep k)^[t] H) := fun t ↦ by
    induction t with
    | zero => exact hsub
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact isSubhypergraph_stripStep_of_hasMinDegree ih hmin
  exact hit #H.verts

private lemma eq_induce_verts_iterate_stripStep (k : ℕ) (H : MultiHypergraph V E) :
    ∀ t : ℕ, H.induce ((stripStep k)^[t] H).verts = (stripStep k)^[t] H
  | 0 => induce_verts_self H
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    have hsub : ((stripStep k) ((stripStep k)^[t] H)).verts ⊆ ((stripStep k)^[t] H).verts :=
      (isSubhypergraph_stripStep k _).1
    calc
      H.induce ((stripStep k) ((stripStep k)^[t] H)).verts
        = (H.induce ((stripStep k)^[t] H).verts).induce
            ((stripStep k) ((stripStep k)^[t] H)).verts := (induce_induce hsub).symm
      _ = ((stripStep k)^[t] H).induce ((stripStep k) ((stripStep k)^[t] H)).verts := by
            rw [eq_induce_verts_iterate_stripStep k H t]
      _ = (stripStep k) ((stripStep k)^[t] H) :=
            IsSubhypergraph.antisymm
              (isSubhypergraph_induce_of_isSubhypergraph (isSubhypergraph_induce _ _) fun x hx ↦
                (@Finset.mem_filter V (fun v ↦ k ≤ ((stripStep k)^[t] H).degree v)
                  (Classical.decPred _) _ x).mpr
                  (mem_stripStep_verts_iff.mp (mem_induce_verts_iff.mp hx).2))
              (isSubhypergraph_induce_of_isSubhypergraph (isSubhypergraph_stripStep k _)
                (Finset.Subset.refl _))

/-- The `k`-core `H.kCore k` equals the subhypergraph of `H` induced on `(H.kCore k).verts`. -/
theorem induce_kCore_verts (H : MultiHypergraph V E) (k : ℕ) :
    H.induce (H.kCore k).verts = H.kCore k :=
  eq_induce_verts_iterate_stripStep k H #H.verts

/-- The remaining vertex set `V(H) \ {v₁, ..., v_m}` after removing a sequence `seq : List V` of
vertices from `H.verts`. -/
noncomputable def stripRemaining (H : MultiHypergraph V E) (seq : List V) : Finset V :=
  @Finset.filter V (· ∉ seq) (Classical.decPred _) H.verts

/-- Definitional unfolding of `H.stripRemaining seq`. -/
lemma stripRemaining_def (H : MultiHypergraph V E) (seq : List V) :
    H.stripRemaining seq = @Finset.filter V (· ∉ seq) (Classical.decPred _) H.verts := rfl

/-- Membership characterization of `H.stripRemaining seq`. -/
@[simp, grind =] lemma mem_stripRemaining_iff {H : MultiHypergraph V E} {seq : List V} {v : V} :
    v ∈ H.stripRemaining seq ↔ v ∈ H.verts ∧ v ∉ seq :=
  @Finset.mem_filter V (· ∉ seq) (Classical.decPred _) H.verts v

/-- Removing the empty vertex sequence leaves `H.verts` unchanged. -/
@[simp, grind =] lemma stripRemaining_nil (H : MultiHypergraph V E) :
    H.stripRemaining [] = H.verts := by
  ext v; simp [mem_stripRemaining_iff]

/-- Inducing on `H.verts.erase v` and then removing `vs` leaves `H.stripRemaining (v :: vs)`. -/
lemma stripRemaining_induce_erase (H : MultiHypergraph V E) (v : V) (vs : List V) :
    (H.induce (@Finset.erase V (Classical.decEq V) H.verts v)).stripRemaining vs =
      H.stripRemaining (v :: vs) := by
  ext x
  rw [mem_stripRemaining_iff, mem_induce_verts_iff, @Finset.mem_erase V (Classical.decEq V),
    mem_stripRemaining_iff, List.mem_cons]
  tauto

/-- A list `seq : List V` is a *valid sequential `k`-stripping sequence* of `H` if at each step the
next vertex belongs to the remaining vertex set and has induced degree strictly less than `k`. -/
def IsStripSeq (H : MultiHypergraph V E) (k : ℕ) : List V → Prop
  | [] => True
  | v :: vs =>
      v ∈ H.verts ∧ H.degree v < k ∧
        IsStripSeq (H.induce (@Finset.erase V (Classical.decEq V) H.verts v)) k vs

/-- The empty sequence `[]` is always a valid sequential `k`-stripping sequence. -/
@[simp, grind =] lemma isStripSeq_nil (H : MultiHypergraph V E) (k : ℕ) :
    H.IsStripSeq k [] ↔ True := Iff.rfl

/-- Cons characterization of `H.IsStripSeq k (v :: vs)`. -/
@[simp, grind =]
lemma isStripSeq_cons {H : MultiHypergraph V E} {k : ℕ} {v : V} {vs : List V} :
    H.IsStripSeq k (v :: vs) ↔
      v ∈ H.verts ∧ H.degree v < k ∧
        (H.induce (@Finset.erase V (Classical.decEq V) H.verts v)).IsStripSeq k vs :=
  Iff.rfl

/-- Indexed characterization of valid sequential `k`-stripping sequences: `seq` is valid iff for
every index `i : Fin seq.length`, letting `S_i = H.stripRemaining (seq.take i)`, the vertex
`seq[i]` belongs to `S_i` and satisfies `(H.induce S_i).degree seq[i] < k`. -/
theorem isStripSeq_iff_forall_take {H : MultiHypergraph V E} {k : ℕ} {seq : List V} :
    H.IsStripSeq k seq ↔
      ∀ i : Fin seq.length,
        seq[i] ∈ H.stripRemaining (seq.take i) ∧
          (H.induce (H.stripRemaining (seq.take i))).degree seq[i] < k := by
  induction seq generalizing H with
  | nil => simp
  | cons v vs ih =>
    rw [isStripSeq_cons, ih]
    have hrem : ∀ j : ℕ,
        (H.induce (@Finset.erase V (Classical.decEq V) H.verts v)).stripRemaining (vs.take j) =
          H.stripRemaining ((v :: vs).take (j + 1)) := fun j ↦ by
      simp only [List.take_succ_cons]
      exact stripRemaining_induce_erase H v (vs.take j)
    have hsub : ∀ j : ℕ,
        H.stripRemaining ((v :: vs).take (j + 1)) ⊆
          @Finset.erase V (Classical.decEq V) H.verts v := fun j x hx ↦ by
      rw [List.take_succ_cons, mem_stripRemaining_iff, List.mem_cons] at hx
      exact (@Finset.mem_erase V (Classical.decEq V) _ _ _).mpr
        ⟨fun hxv ↦ hx.2 (Or.inl hxv), hx.1⟩
    refine ⟨fun ⟨hv, hdeg, hrest⟩ ⟨i, hi⟩ ↦ ?_, fun hall ↦ ?_⟩
    · cases i with
      | zero => simp [stripRemaining_nil, hv, hdeg]
      | succ j =>
        have hrest_j := hrest ⟨j, Nat.add_lt_add_iff_right.mp hi⟩
        rw [hrem j, induce_induce (hsub j)] at hrest_j
        simpa using hrest_j
    · have h0 := hall ⟨0, Nat.zero_lt_succ _⟩
      simp only [Fin.getElem_fin, List.getElem_cons_zero, List.take_zero, stripRemaining_nil,
        induce_verts_self] at h0
      refine ⟨h0.1, h0.2, fun ⟨j, hj⟩ ↦ ?_⟩
      have hsucc := hall ⟨j + 1, Nat.succ_lt_succ hj⟩
      rw [hrem j, induce_induce (hsub j)]
      simpa using hsucc

/-- A sequential `k`-stripping sequence `seq` of `H` is *complete* (or *maximal*) if it is valid
and the remaining induced subhypergraph `H.induce (H.stripRemaining seq)` has minimum degree at
least `k`. -/
def IsCompleteStripSeq (H : MultiHypergraph V E) (k : ℕ) (seq : List V) : Prop :=
  H.IsStripSeq k seq ∧ (H.induce (H.stripRemaining seq)).HasMinDegree k

/-- Characterization of `H.IsCompleteStripSeq k seq`. -/
@[simp, grind =] lemma isCompleteStripSeq_iff {H : MultiHypergraph V E} {k : ℕ} {seq : List V} :
    H.IsCompleteStripSeq k seq ↔
      H.IsStripSeq k seq ∧ (H.induce (H.stripRemaining seq)).HasMinDegree k := Iff.rfl

/-- Along any valid sequential `k`-stripping sequence `seq` of `H`, no vertex of `H.kCore k` is
ever removed: `(H.kCore k).verts ⊆ H.stripRemaining seq`. -/
theorem IsStripSeq.kCore_verts_subset {H : MultiHypergraph V E} {k : ℕ} {seq : List V}
    (hvalid : H.IsStripSeq k seq) :
    (H.kCore k).verts ⊆ H.stripRemaining seq := by
  induction seq generalizing H with
  | nil =>
    rw [stripRemaining_nil]
    exact (H.isSubhypergraph_kCore k).1
  | cons v vs ih =>
    rcases isStripSeq_cons.mp hvalid with ⟨_, hdeg, hrest⟩
    have hv_not_core : v ∉ (H.kCore k).verts := fun hv_core ↦ by
      have hle := H.hasMinDegree_kCore k v hv_core
      have hle2 := (H.isSubhypergraph_kCore k).degree_le v
      omega
    have hcore_sub_erase : (H.kCore k).verts ⊆ @Finset.erase V (Classical.decEq V) H.verts v :=
      fun x hx ↦ (@Finset.mem_erase V (Classical.decEq V) _ _ _).mpr
        ⟨fun hxv ↦ hv_not_core (hxv ▸ hx), (H.isSubhypergraph_kCore k).1 hx⟩
    have hcore_sub_kcore' : (H.kCore k).IsSubhypergraph
        ((H.induce (@Finset.erase V (Classical.decEq V) H.verts v)).kCore k) :=
      isSubhypergraph_kCore_of_hasMinDegree
        (isSubhypergraph_induce_of_isSubhypergraph (H.isSubhypergraph_kCore k) hcore_sub_erase)
        (H.hasMinDegree_kCore k)
    have hih := ih hrest
    rw [stripRemaining_induce_erase] at hih
    exact hcore_sub_kcore'.1.trans hih

/-- **Sequential order-invariance of the `k`-core.** Every complete sequential `k`-stripping
sequence `seq` of `H` terminates at `H.induce (H.stripRemaining seq) = H.kCore k`. -/
theorem IsCompleteStripSeq.induce_eq_kCore {H : MultiHypergraph V E} {k : ℕ} {seq : List V}
    (hcomp : H.IsCompleteStripSeq k seq) :
    H.induce (H.stripRemaining seq) = H.kCore k := by
  have hsub_core : (H.induce (H.stripRemaining seq)).IsSubhypergraph (H.kCore k) :=
    isSubhypergraph_kCore_of_hasMinDegree (H.isSubhypergraph_induce _) hcomp.2
  have hrem_eq_ind_verts : (H.induce (H.stripRemaining seq)).verts = H.stripRemaining seq := by
    ext v
    rw [mem_induce_verts_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(mem_stripRemaining_iff.mp h).1, h⟩⟩
  have hverts_eq : H.stripRemaining seq = (H.kCore k).verts :=
    Finset.Subset.antisymm (hrem_eq_ind_verts ▸ hsub_core.1) hcomp.1.kCore_verts_subset
  rw [hverts_eq, induce_kCore_verts]

/-- Every finite multi-hypergraph `H` admits at least one complete sequential `k`-stripping
sequence. -/
theorem exists_isCompleteStripSeq (k : ℕ) (H : MultiHypergraph V E) :
    ∃ seq : List V, H.IsCompleteStripSeq k seq := by
  suffices ∀ n : ℕ, ∀ G : MultiHypergraph V E, #G.verts = n →
      ∃ seq : List V, G.IsCompleteStripSeq k seq from
    this #H.verts H rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G hcard
    by_cases hmin : G.HasMinDegree k
    · refine ⟨[], isStripSeq_nil G k |>.mpr trivial, ?_⟩
      rwa [stripRemaining_nil, induce_verts_self]
    · classical
      simp only [HasMinDegree, not_forall, not_le] at hmin
      rcases hmin with ⟨v, hv, hdeg⟩
      let G' := G.induce (@Finset.erase V (Classical.decEq V) G.verts v)
      have hG'_verts : G'.verts = @Finset.erase V (Classical.decEq V) G.verts v := by
        ext x
        rw [mem_induce_verts_iff, @Finset.mem_erase V (Classical.decEq V)]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2, h⟩⟩
      have hcard' : #G'.verts < n := by
        rw [← hcard, hG'_verts, Subsingleton.elim (Classical.decEq V) inferInstance]
        exact Finset.card_erase_lt_of_mem hv
      obtain ⟨vs, hvalid_vs, hmin_vs⟩ := ih #G'.verts hcard' G' rfl
      refine ⟨v :: vs, isStripSeq_cons.mpr ⟨hv, hdeg, hvalid_vs⟩, ?_⟩
      have hrem : G'.stripRemaining vs = G.stripRemaining (v :: vs) :=
        stripRemaining_induce_erase G v vs
      have hsub : G.stripRemaining (v :: vs) ⊆ @Finset.erase V (Classical.decEq V) G.verts v :=
        fun x hx ↦ by
          rw [mem_stripRemaining_iff, List.mem_cons] at hx
          exact (@Finset.mem_erase V (Classical.decEq V) _ _ _).mpr
            ⟨fun hxv ↦ hx.2 (Or.inl hxv), hx.1⟩
      rw [hrem, induce_induce hsub] at hmin_vs
      exact hmin_vs

end KCore

/-! ### Concrete finite `[Nontrivial]` witnesses -/

section Witnesses

/-- Concrete `2`-uniform multi-hypergraph on `Fin 3` vertices and `Fin 3` hyperedges with parallel
edges `0 ≠ 1` sharing incident vertex set `{0, 1}`, together with edge `2` on `{1, 2}`. -/
def parallelTriangleWitness : MultiHypergraph (Fin 3) (Fin 3) where
  verts := Finset.univ
  edges := Finset.univ
  inc | 0 => {0, 1} | 1 => {0, 1} | 2 => {1, 2}
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

/-- Definitional unfolding of the fields of `parallelTriangleWitness`. -/
lemma parallelTriangleWitness_def :
    parallelTriangleWitness.verts = Finset.univ ∧ parallelTriangleWitness.edges = Finset.univ ∧
      parallelTriangleWitness.inc 0 = {0, 1} ∧ parallelTriangleWitness.inc 1 = {0, 1} ∧
      parallelTriangleWitness.inc 2 = {1, 2} := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Concrete `2`-uniform, `2`-regular cycle multi-hypergraph on `Fin 3` vertices and `Fin 3`
hyperedges `{0, 1}`, `{1, 2}`, `{0, 2}`. -/
def regularCycleWitness : MultiHypergraph (Fin 3) (Fin 3) where
  verts := Finset.univ
  edges := Finset.univ
  inc | 0 => {0, 1} | 1 => {1, 2} | 2 => {0, 2}
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

/-- Definitional unfolding of the fields of `regularCycleWitness`. -/
lemma regularCycleWitness_def :
    regularCycleWitness.verts = Finset.univ ∧ regularCycleWitness.edges = Finset.univ ∧
      regularCycleWitness.inc 0 = {0, 1} ∧ regularCycleWitness.inc 1 = {1, 2} ∧
      regularCycleWitness.inc 2 = {0, 2} := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Concrete non-uniform multi-hypergraph on `Fin 4` vertices and `Fin 3` hyperedges of sizes `2`,
`3`, and `1`. -/
def nonuniformWitness : MultiHypergraph (Fin 4) (Fin 3) where
  verts := Finset.univ
  edges := Finset.univ
  inc | 0 => {0, 1} | 1 => {0, 1, 2} | 2 => {3}
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

/-- Definitional unfolding of the fields of `nonuniformWitness`. -/
lemma nonuniformWitness_def :
    nonuniformWitness.verts = Finset.univ ∧ nonuniformWitness.edges = Finset.univ ∧
      nonuniformWitness.inc 0 = {0, 1} ∧ nonuniformWitness.inc 1 = {0, 1, 2} ∧
      nonuniformWitness.inc 2 = {3} := ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma degree_eq_card_of_incEdges_eq {V : Type*} {H : MultiHypergraph V (Fin 3)} {v : V}
    {S : Finset (Fin 3)} (hS : ∀ e : Fin 3, (e ∈ H.edges ∧ v ∈ H.inc e) ↔ e ∈ S) :
    H.degree v = #S := by
  have hinc : H.incEdges v = S := Finset.ext fun e ↦ mem_incEdges_iff.trans (hS e)
  rw [degree_def, hinc]

/-- `parallelTriangleWitness` on `[Nontrivial (Fin 3)]` exhibits parallel hyperedges (`0 ≠ 1` with
`inc 0 = inc 1`), satisfies `IsUniform 2` and `HasMinDegree 1`, refutes `HasMinDegree 2` and
`IsRegular 2`, and satisfies strict duality `dual.dual = self`. -/
theorem parallelTriangleWitness_spec :
    (0 : Fin 3) ≠ 1 ∧ (0 : Fin 3) ∈ parallelTriangleWitness.edges ∧
      (1 : Fin 3) ∈ parallelTriangleWitness.edges ∧
      parallelTriangleWitness.inc 0 = parallelTriangleWitness.inc 1 ∧
      parallelTriangleWitness.IsUniform 2 ∧ parallelTriangleWitness.HasMinDegree 1 ∧
      ¬ parallelTriangleWitness.HasMinDegree 2 ∧ ¬ parallelTriangleWitness.IsRegular 2 ∧
      parallelTriangleWitness.dual.dual = parallelTriangleWitness := by
  have hdeg0 : parallelTriangleWitness.degree 0 = 2 :=
    degree_eq_card_of_incEdges_eq (S := {0, 1}) fun e ↦ by fin_cases e <;> decide
  have hdeg1 : parallelTriangleWitness.degree 1 = 3 :=
    degree_eq_card_of_incEdges_eq (S := Finset.univ) fun e ↦ by fin_cases e <;> decide
  have hdeg2 : parallelTriangleWitness.degree 2 = 1 :=
    degree_eq_card_of_incEdges_eq (S := {2}) fun e ↦ by fin_cases e <;> decide
  refine ⟨by decide, Finset.mem_univ _, Finset.mem_univ _, rfl,
    fun e _ ↦ by fin_cases e <;> decide, ?_,
    fun hmin ↦ by have := hmin 2 (Finset.mem_univ _); omega,
    fun hreg ↦ by have := hreg 2 (Finset.mem_univ _); omega,
    parallelTriangleWitness.dual_dual⟩
  intro v _
  fin_cases v
  · change 1 ≤ parallelTriangleWitness.degree 0; omega
  · change 1 ≤ parallelTriangleWitness.degree 1; omega
  · change 1 ≤ parallelTriangleWitness.degree 2; omega

/-- `regularCycleWitness` on `[Nontrivial (Fin 3)]` positively witnesses `IsUniform 2`,
`IsRegular 2`, and `HasMinDegree 2`. -/
theorem regularCycleWitness_spec :
    regularCycleWitness.IsUniform 2 ∧
      regularCycleWitness.IsRegular 2 ∧
      regularCycleWitness.HasMinDegree 2 := by
  have hdeg0 : regularCycleWitness.degree 0 = 2 :=
    degree_eq_card_of_incEdges_eq (S := {0, 2}) fun e ↦ by fin_cases e <;> decide
  have hdeg1 : regularCycleWitness.degree 1 = 2 :=
    degree_eq_card_of_incEdges_eq (S := {0, 1}) fun e ↦ by fin_cases e <;> decide
  have hdeg2 : regularCycleWitness.degree 2 = 2 :=
    degree_eq_card_of_incEdges_eq (S := {1, 2}) fun e ↦ by fin_cases e <;> decide
  have hreg : regularCycleWitness.IsRegular 2 := fun v _ ↦ by
    fin_cases v
    · exact hdeg0
    · exact hdeg1
    · exact hdeg2
  exact ⟨fun e _ ↦ by fin_cases e <;> decide, hreg, fun v hv ↦ by rw [hreg v hv]⟩

/-- `nonuniformWitness` on `[Nontrivial (Fin 4)]` and `[Nontrivial (Fin 3)]` negatively witnesses
`¬ IsUniform k` for every `k : ℕ`. -/
theorem nonuniformWitness_not_isUniform (k : ℕ) : ¬ nonuniformWitness.IsUniform k := fun hk ↦ by
  have h0 := hk 0 (Finset.mem_univ _)
  have h1 := hk 1 (Finset.mem_univ _)
  have hc0 : #(nonuniformWitness.inc 0) = 2 := by decide
  have hc1 : #(nonuniformWitness.inc 1) = 3 := by decide
  omega

/-- Positive and negative `[Nontrivial]` witnesses on `Fin 3` separating `IsSubhypergraph`,
`IsStripSeq`, and `IsCompleteStripSeq`. -/
theorem exists_nontrivial_subhypergraph_and_stripSeq_witnesses :
    parallelTriangleWitness.induce {0, 1} ≠ parallelTriangleWitness ∧
      (parallelTriangleWitness.induce {0, 1}).IsSubhypergraph parallelTriangleWitness ∧
      ¬ parallelTriangleWitness.IsSubhypergraph regularCycleWitness ∧
      parallelTriangleWitness.IsStripSeq 2 [] ∧
      ¬ parallelTriangleWitness.IsCompleteStripSeq 2 [] ∧
      ¬ parallelTriangleWitness.IsStripSeq 2 [0] ∧
      parallelTriangleWitness.IsStripSeq 2 [2] ∧
      parallelTriangleWitness.IsCompleteStripSeq 2 [2] := by
  have hdeg0 : parallelTriangleWitness.degree 0 = 2 :=
    degree_eq_card_of_incEdges_eq (S := {0, 1}) fun e ↦ by fin_cases e <;> decide
  have hdeg2 : parallelTriangleWitness.degree 2 = 1 :=
    degree_eq_card_of_incEdges_eq (S := {2}) fun e ↦ by fin_cases e <;> decide
  have hrem2 : parallelTriangleWitness.stripRemaining [2] = {0, 1} := by
    ext v; rw [mem_stripRemaining_iff]; fin_cases v <;> decide
  have hsub_ne : parallelTriangleWitness.induce {0, 1} ≠ parallelTriangleWitness := fun hEq ↦ by
    have h2 : (2 : Fin 3) ∈ (parallelTriangleWitness.induce {0, 1}).verts :=
      hEq.symm ▸ Finset.mem_univ 2
    exact (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3))) (mem_induce_verts_iff.mp h2).2
  have hnot_sub : ¬ parallelTriangleWitness.IsSubhypergraph regularCycleWitness := fun hsub ↦ by
    have h1 := hsub.2.2 (Finset.mem_univ (1 : Fin 3))
    exact (by decide : ({0, 1} : Finset (Fin 3)) ≠ {1, 2}) h1
  let G := parallelTriangleWitness.induce ({0, 1} : Finset (Fin 3))
  have hG0 : (0 : Fin 3) ∈ G.edges := mem_induce_edges_iff.mpr ⟨Finset.mem_univ _, by decide⟩
  have hG1 : (1 : Fin 3) ∈ G.edges := mem_induce_edges_iff.mpr ⟨Finset.mem_univ _, by decide⟩
  have hG2 : (2 : Fin 3) ∉ G.edges := fun h ↦ by
    have hmem := (mem_induce_edges_iff.mp h).2
      (by decide : (2 : Fin 3) ∈ parallelTriangleWitness.inc 2)
    revert hmem; decide
  have hmin_ind : G.HasMinDegree 2 := by
    intro v hv
    have hv01 : v = 0 ∨ v = 1 := by
      have hmem := (mem_induce_verts_iff.mp hv).2; revert hmem; fin_cases v <;> decide
    have hdeg_v : G.degree v = 2 := by
      refine degree_eq_card_of_incEdges_eq (S := {0, 1}) fun e ↦ ?_
      fin_cases e
      · change (0 : Fin 3) ∈ G.edges ∧ v ∈ G.inc 0 ↔ (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))
        rw [induce_inc_of_mem hG0]
        rcases hv01 with rfl | rfl <;> simp [hG0, parallelTriangleWitness]
      · change (1 : Fin 3) ∈ G.edges ∧ v ∈ G.inc 1 ↔ (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))
        rw [induce_inc_of_mem hG1]
        rcases hv01 with rfl | rfl <;> simp [hG1, parallelTriangleWitness]
      · change (2 : Fin 3) ∈ G.edges ∧ v ∈ G.inc 2 ↔ (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))
        simp [hG2]
    omega
  have hseq2 : parallelTriangleWitness.IsStripSeq 2 [2] :=
    isStripSeq_cons.mpr ⟨Finset.mem_univ _, by omega, (isStripSeq_nil _ _).mpr trivial⟩
  refine ⟨hsub_ne, parallelTriangleWitness.isSubhypergraph_induce _, hnot_sub,
    (isStripSeq_nil _ _).mpr trivial, fun hcomp ↦ ?_, fun hseq ↦ ?_, hseq2,
    ⟨hseq2, by rw [hrem2]; exact hmin_ind⟩⟩
  · have hmin := hcomp.2
    rw [stripRemaining_nil, induce_verts_self] at hmin
    have := hmin 2 (Finset.mem_univ 2); omega
  · have := (isStripSeq_cons.mp hseq).2.1; omega

end Witnesses

end MultiHypergraph
