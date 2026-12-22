module

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.SetTheory.Cardinal.NatCard

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Finite Uniform Hypergraphs: Subhypergraph Operations and Degeneracy

This module extends `TauCeti.UniformHypergraph` (`PaperLib.Combinatorics.Hypergraph.Uniform`)
with elementary subhypergraph operations and the theory of hypergraph `d`-degeneracy:

1. **Subhypergraph operations and monotonicity**: edge insertion (`insertEdge`), hyperedge union
   (`union`), hyperedge set difference (`sdiff`), disjoint union on sum vertex types (`disjSum`,
   built from `TauCeti.UniformHypergraph.map`), and monotonicity of vertex degrees and induced
   subhypergraphs (`degree_mono_edges`, `induce_mono_subset`).
2. **Hypergraph `d`-degeneracy and elimination orderings**: suffix vertex sets (`suffixVerts`),
   `d`-degeneracy orderings (`IsDegeneracyOrdering`), `d`-degeneracy (`IsDegenerate`), hereditary
   minimum-degree `d`-degeneracy (`IsSubhypergraphDegenerate`), exact edge-count decomposition along
   any ordering (`card_edges_eq_sum_suffix_degree`), edge-count upper bounds
   (`IsDegeneracyOrdering.card_edges_le`, `IsDegenerate.card_edges_le`,
   `card_edges_le_of_zero`, `IsDegenerate.card_edges_le_add_one`), isomorphism invariance
   (`Iso.isDegenerate_iff`, `Iso.isSubhypergraphDegenerate_iff`), and the full equivalence on finite
   vertex types (`isDegenerate_iff_isSubhypergraphDegenerate`, `isDegenerate_tfae`).
3. **Non-vacuity and sharpness witnesses**: concrete positive and negative witnesses on `Fin 3` and
   `Fin 4`, including exact sharpness `(complete 3 (Fin 4)).IsDegenerate 3` and
   `¬ (complete 3 (Fin 4)).IsDegenerate 2`.

## Main declarations

- `TauCeti.UniformHypergraph.insertEdge`, `union`, `sdiff`, `disjSum`,
  `degree_mono_edges`, `induce_mono_subset`
- `TauCeti.UniformHypergraph.card_edges_disjSum`, `card_edges_disjSum_le`
- `TauCeti.UniformHypergraph.suffixVerts`, `IsDegeneracyOrdering`, `IsDegenerate`,
  `IsSubhypergraphDegenerate`
- `TauCeti.UniformHypergraph.card_edges_eq_sum_suffix_degree`,
  `IsDegeneracyOrdering.card_edges_le`, `IsDegenerate.card_edges_le`,
  `card_edges_le_of_zero`, `IsDegenerate.card_edges_le_add_one`
- `TauCeti.UniformHypergraph.isDegenerate_iff_exists_equiv_fin`,
  `Iso.isDegenerate_iff`, `Iso.isSubhypergraphDegenerate_iff`,
  `isDegenerate_iff_isSubhypergraphDegenerate`, `isDegenerate_tfae`
- `TauCeti.UniformHypergraph.exists_complete_three_fin4_degeneracy_sharp`,
  `exists_nontrivial_degeneracy_witnesses`
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### Subhypergraph operations and monotonicity -/

section SubhypergraphOps

variable {k : ℕ} {U V : Type*}

/-- Insert a single `k`-element hyperedge `e` into a `k`-uniform hypergraph `H`. -/
def insertEdge [DecidableEq V] (H : UniformHypergraph k V) (e : Finset V) (he : #e = k) :
    UniformHypergraph k V where
  edges := insert e H.edges
  edge_card f hf := (mem_insert.mp hf).elim (· ▸ he) (H.edge_card f)

/-- Definitional unfolding of `H.insertEdge e he`. -/
lemma insertEdge_def [DecidableEq V] (H : UniformHypergraph k V) (e : Finset V) (he : #e = k) :
    H.insertEdge e he = ⟨insert e H.edges,
      fun f hf ↦ (mem_insert.mp hf).elim (· ▸ he) (H.edge_card f)⟩ := by rfl

/-- The hyperedge finset of `H.insertEdge e he` is `insert e H.edges`. -/
@[simp, grind =] lemma edges_insertEdge [DecidableEq V] (H : UniformHypergraph k V) (e : Finset V)
    (he : #e = k) : (H.insertEdge e he).edges = insert e H.edges := by rfl

/-- Membership characterization of `(H.insertEdge e he).edges`. -/
@[grind =] lemma mem_insertEdge_edges_iff [DecidableEq V] {H : UniformHypergraph k V}
    {e f : Finset V} {he : #e = k} : f ∈ (H.insertEdge e he).edges ↔ f = e ∨ f ∈ H.edges := by
  rw [edges_insertEdge, mem_insert]

/-- Inserting an edge preserves all existing hyperedges of `H`. -/
lemma edges_subset_insertEdge [DecidableEq V] (H : UniformHypergraph k V) (e : Finset V)
    (he : #e = k) : H.edges ⊆ (H.insertEdge e he).edges := subset_insert e H.edges

/-- Inserting a hyperedge not already in `H.edges` increases the edge count by `1`. -/
lemma card_edges_insertEdge_of_notMem [DecidableEq V] {H : UniformHypergraph k V} {e : Finset V}
    (he : #e = k) (hnot : e ∉ H.edges) : #(H.insertEdge e he).edges = #H.edges + 1 := by
  rw [edges_insertEdge, card_insert_of_notMem hnot]

/-- The union `H₁ ∪ H₂` of two `k`-uniform hypergraphs on the same vertex type `V`. -/
def union [DecidableEq V] (H₁ H₂ : UniformHypergraph k V) : UniformHypergraph k V where
  edges := H₁.edges ∪ H₂.edges
  edge_card e he := (mem_union.mp he).elim (H₁.edge_card e) (H₂.edge_card e)

/-- Definitional unfolding of `H₁.union H₂`. -/
lemma union_def [DecidableEq V] (H₁ H₂ : UniformHypergraph k V) :
    H₁.union H₂ = ⟨H₁.edges ∪ H₂.edges,
      fun e he ↦ (mem_union.mp he).elim (H₁.edge_card e) (H₂.edge_card e)⟩ := by rfl

/-- The hyperedge finset of `H₁.union H₂` is `H₁.edges ∪ H₂.edges`. -/
@[simp, grind =] lemma edges_union [DecidableEq V] (H₁ H₂ : UniformHypergraph k V) :
    (H₁.union H₂).edges = H₁.edges ∪ H₂.edges := by rfl

/-- Membership characterization of `(H₁.union H₂).edges`. -/
@[grind =] lemma mem_union_edges_iff [DecidableEq V] {H₁ H₂ : UniformHypergraph k V}
    {e : Finset V} : e ∈ (H₁.union H₂).edges ↔ e ∈ H₁.edges ∨ e ∈ H₂.edges := by
  rw [edges_union, mem_union]

/-- The hyperedges of `H₁` are contained in those of `H₁.union H₂`. -/
lemma edges_subset_union_left [DecidableEq V] (H₁ H₂ : UniformHypergraph k V) :
    H₁.edges ⊆ (H₁.union H₂).edges := subset_union_left

/-- The hyperedges of `H₂` are contained in those of `H₁.union H₂`. -/
lemma edges_subset_union_right [DecidableEq V] (H₁ H₂ : UniformHypergraph k V) :
    H₂.edges ⊆ (H₁.union H₂).edges := subset_union_right

/-- Subadditivity of hyperedge counts under union. -/
lemma card_edges_union_le [DecidableEq V] (H₁ H₂ : UniformHypergraph k V) :
    #(H₁.union H₂).edges ≤ #H₁.edges + #H₂.edges := card_union_le H₁.edges H₂.edges

/-- Commutativity of hypergraph union. -/
lemma union_comm [DecidableEq V] (H₁ H₂ : UniformHypergraph k V) : H₁.union H₂ = H₂.union H₁ := by
  ext e; simp [or_comm]

/-- The empty `k`-uniform hypergraph is a left identity for `union`. -/
@[simp, grind =] lemma union_empty_left [DecidableEq V] (H : UniformHypergraph k V) :
    (empty k V).union H = H := by ext e; simp

/-- The empty `k`-uniform hypergraph is a right identity for `union`. -/
@[simp, grind =] lemma union_empty_right [DecidableEq V] (H : UniformHypergraph k V) :
    H.union (empty k V) = H := by ext e; simp

/-- The edge difference `H₁ \ H₂` of two `k`-uniform hypergraphs on `V`. -/
def sdiff [DecidableEq V] (H₁ H₂ : UniformHypergraph k V) : UniformHypergraph k V where
  edges := H₁.edges \ H₂.edges
  edge_card e he := H₁.edge_card e (mem_sdiff.mp he).1

/-- Definitional unfolding of `H₁.sdiff H₂`. -/
lemma sdiff_def [DecidableEq V] (H₁ H₂ : UniformHypergraph k V) :
    H₁.sdiff H₂ = ⟨H₁.edges \ H₂.edges, fun e he ↦ H₁.edge_card e (mem_sdiff.mp he).1⟩ := by rfl

/-- The hyperedge finset of `H₁.sdiff H₂` is `H₁.edges \ H₂.edges`. -/
@[simp, grind =] lemma edges_sdiff [DecidableEq V] (H₁ H₂ : UniformHypergraph k V) :
    (H₁.sdiff H₂).edges = H₁.edges \ H₂.edges := by rfl

/-- Membership characterization of `(H₁.sdiff H₂).edges`. -/
@[grind =] lemma mem_sdiff_edges_iff [DecidableEq V] {H₁ H₂ : UniformHypergraph k V}
    {e : Finset V} : e ∈ (H₁.sdiff H₂).edges ↔ e ∈ H₁.edges ∧ e ∉ H₂.edges := by
  rw [edges_sdiff, mem_sdiff]

/-- The hyperedges of `H₁.sdiff H₂` form a subset of `H₁.edges`. -/
lemma edges_sdiff_subset [DecidableEq V] (H₁ H₂ : UniformHypergraph k V) :
    (H₁.sdiff H₂).edges ⊆ H₁.edges := sdiff_subset

/-- If `H₁.edges ⊆ H₂.edges`, then taking the union of `H₁` with `H₂.sdiff H₁` recovers `H₂`. -/
lemma union_sdiff_of_edges_subset [DecidableEq V] {H₁ H₂ : UniformHypergraph k V}
    (h : H₁.edges ⊆ H₂.edges) : H₁.union (H₂.sdiff H₁) = H₂ :=
  UniformHypergraph.ext (Finset.union_sdiff_of_subset h)

/-- Pushing forward along the embedding of a bijection `φ : U ≃ V` agrees with `mapEquiv φ`. -/
lemma map_toEmbedding_eq_mapEquiv (φ : U ≃ V) (H : UniformHypergraph k U) :
    H.map φ.toEmbedding = H.mapEquiv φ :=
  UniformHypergraph.ext (by rw [edges_map, edges_mapEquiv])

/-- The disjoint sum `H₁ ⊔ H₂` of two `k`-uniform hypergraphs on `U` and `V`, realized on the sum
vertex type `U ⊕ V`. -/
def disjSum [DecidableEq U] [DecidableEq V] (H₁ : UniformHypergraph k U)
    (H₂ : UniformHypergraph k V) : UniformHypergraph k (U ⊕ V) :=
  (H₁.map Function.Embedding.inl).union (H₂.map Function.Embedding.inr)

/-- Definitional unfolding of `H₁.disjSum H₂`. -/
lemma disjSum_def [DecidableEq U] [DecidableEq V] (H₁ : UniformHypergraph k U)
    (H₂ : UniformHypergraph k V) :
    H₁.disjSum H₂ =
      (H₁.map Function.Embedding.inl).union (H₂.map Function.Embedding.inr) := by
  rfl

/-- Membership characterization of `(H₁.disjSum H₂).edges`. -/
@[simp, grind =] lemma mem_disjSum_edges_iff [DecidableEq U] [DecidableEq V]
    {H₁ : UniformHypergraph k U} {H₂ : UniformHypergraph k V} {e : Finset (U ⊕ V)} :
    e ∈ (H₁.disjSum H₂).edges ↔
      (∃ e₁ ∈ H₁.edges, e₁.map Function.Embedding.inl = e) ∨
        (∃ e₂ ∈ H₂.edges, e₂.map Function.Embedding.inr = e) := by
  rw [disjSum_def, edges_union, mem_union, mem_map_edges, mem_map_edges]

/-- The left summand hyperedges embed into `H₁.disjSum H₂`. -/
lemma map_inl_edges_subset_disjSum [DecidableEq U] [DecidableEq V]
    (H₁ : UniformHypergraph k U) (H₂ : UniformHypergraph k V) :
    (H₁.map Function.Embedding.inl).edges ⊆ (H₁.disjSum H₂).edges :=
  edges_subset_union_left _ _

/-- The right summand hyperedges embed into `H₁.disjSum H₂`. -/
lemma map_inr_edges_subset_disjSum [DecidableEq U] [DecidableEq V]
    (H₁ : UniformHypergraph k U) (H₂ : UniformHypergraph k V) :
    (H₂.map Function.Embedding.inr).edges ⊆ (H₁.disjSum H₂).edges :=
  edges_subset_union_right _ _

/-- For `1 ≤ k`, the two summands of `H₁.disjSum H₂` have disjoint edge sets, so the total
hyperedge count is `#H₁.edges + #H₂.edges`. -/
theorem card_edges_disjSum [DecidableEq U] [DecidableEq V] (H₁ : UniformHypergraph k U)
    (H₂ : UniformHypergraph k V) (hk : 1 ≤ k) :
    #(H₁.disjSum H₂).edges = #H₁.edges + #H₂.edges := by
  rw [disjSum_def, edges_union, card_union_of_disjoint, card_edges_map, card_edges_map]
  refine disjoint_left.mpr fun e he1 he2 ↦ ?_
  rcases mem_map_edges.mp he1 with ⟨e₁, he₁, rfl⟩
  rcases mem_map_edges.mp he2 with ⟨e₂, _, hEq⟩
  have hne : e₁.Nonempty := card_pos.mp (by rw [H₁.edge_card e₁ he₁]; omega)
  rcases hne with ⟨u, hu⟩
  have hinl : (Sum.inl u : U ⊕ V) ∈ e₂.map Function.Embedding.inr := by
    rw [hEq]; exact mem_map.mpr ⟨u, hu, rfl⟩
  rcases mem_map.mp hinl with ⟨v, _, hv⟩
  exact Sum.inr_ne_inl hv

/-- Unconditional subadditivity of hyperedge counts under disjoint sum (covering `k = 0`). -/
theorem card_edges_disjSum_le [DecidableEq U] [DecidableEq V] (H₁ : UniformHypergraph k U)
    (H₂ : UniformHypergraph k V) : #(H₁.disjSum H₂).edges ≤ #H₁.edges + #H₂.edges := by
  rw [disjSum_def]
  exact (card_edges_union_le _ _).trans_eq (by rw [card_edges_map, card_edges_map])

/-- Monotonicity of vertex degrees with respect to hyperedge inclusion. -/
lemma degree_mono_edges [DecidableEq V] {H₁ H₂ : UniformHypergraph k V}
    (h : H₁.edges ⊆ H₂.edges) (v : V) : H₁.degree v ≤ H₂.degree v := by
  rw [degree_def, degree_def]
  exact card_le_card fun e he ↦
    mem_incEdges_iff.mpr ⟨h (mem_incEdges_iff.mp he).1, (mem_incEdges_iff.mp he).2⟩

/-- Monotonicity of induced hyperedge sets with respect to vertex-subset inclusion. -/
lemma induce_mono_subset [DecidableEq V] (H : UniformHypergraph k V) {S T : Finset V}
    (hST : S ⊆ T) : (H.induce S).edges ⊆ (H.induce T).edges :=
  fun _ he ↦ mem_induce_edges_iff.mpr
    ⟨(mem_induce_edges_iff.mp he).1, (mem_induce_edges_iff.mp he).2.trans hST⟩

end SubhypergraphOps

/-! ### Degeneracy orderings and hypergraph `d`-degeneracy -/

section Degeneracy

variable {k : ℕ} {U V : Type*}

/-- The suffix vertex set `{ord j | i ≤ j}` associated to index `i : Fin n` under a vertex
enumeration `ord : Fin n ≃ V`. -/
def suffixVerts {n : ℕ} (ord : Fin n ≃ V) (i : Fin n) : Finset V :=
  (univ.filter (fun j : Fin n ↦ i ≤ j)).map ord.toEmbedding

/-- Definitional unfolding of `suffixVerts ord i`. -/
lemma suffixVerts_def {n : ℕ} (ord : Fin n ≃ V) (i : Fin n) :
    suffixVerts ord i = (univ.filter (fun j : Fin n ↦ i ≤ j)).map ord.toEmbedding := by rfl

/-- Image formulation of `suffixVerts ord i` when `[DecidableEq V]` is available. -/
lemma suffixVerts_eq_image [DecidableEq V] {n : ℕ} (ord : Fin n ≃ V) (i : Fin n) :
    suffixVerts ord i = (univ.filter (fun j : Fin n ↦ i ≤ j)).image ord :=
  map_eq_image ord.toEmbedding _

/-- A vertex `v : V` belongs to `suffixVerts ord i` iff `i ≤ ord.symm v`. -/
@[simp, grind =] lemma mem_suffixVerts_iff {n : ℕ} {ord : Fin n ≃ V} {i : Fin n} {v : V} :
    v ∈ suffixVerts ord i ↔ i ≤ ord.symm v := by
  rw [suffixVerts_def, mem_map]
  refine ⟨?_, fun h ↦ ⟨ord.symm v, mem_filter.mpr ⟨mem_univ _, h⟩, ord.apply_symm_apply v⟩⟩
  rintro ⟨j, hj, rfl⟩
  simpa using (mem_filter.mp hj).2

/-- A vertex enumeration `ord : Fin n ≃ V` is a **`d`-degeneracy ordering** of `H` if every vertex
`ord i` has degree at most `d` in the subhypergraph induced on `suffixVerts ord i`. -/
def IsDegeneracyOrdering [DecidableEq V] {n : ℕ} (H : UniformHypergraph k V) (d : ℕ)
    (ord : Fin n ≃ V) : Prop :=
  ∀ i : Fin n, (H.induce (suffixVerts ord i)).degree (ord i) ≤ d

/-- Definitional unfolding of `H.IsDegeneracyOrdering d ord`. -/
lemma isDegeneracyOrdering_def [DecidableEq V] {n : ℕ} (H : UniformHypergraph k V) (d : ℕ)
    (ord : Fin n ≃ V) :
    H.IsDegeneracyOrdering d ord =
      ∀ i : Fin n, (H.induce (suffixVerts ord i)).degree (ord i) ≤ d := by
  rfl

/-- Logical characterization of `H.IsDegeneracyOrdering d ord`. -/
@[grind =] lemma isDegeneracyOrdering_iff [DecidableEq V] {n : ℕ}
    {H : UniformHypergraph k V} {d : ℕ} {ord : Fin n ≃ V} :
    H.IsDegeneracyOrdering d ord ↔
      ∀ i : Fin n, (H.induce (suffixVerts ord i)).degree (ord i) ≤ d :=
  Iff.rfl

/-- `IsDegeneracyOrdering` is monotone in the degeneracy bound `d`. -/
lemma IsDegeneracyOrdering.mono [DecidableEq V] {n : ℕ} {H : UniformHypergraph k V} {d₁ d₂ : ℕ}
    {ord : Fin n ≃ V} (h : H.IsDegeneracyOrdering d₁ ord) (hle : d₁ ≤ d₂) :
    H.IsDegeneracyOrdering d₂ ord :=
  fun i ↦ (h i).trans hle

/-- Passing to a spanning subhypergraph preserves `IsDegeneracyOrdering`. -/
lemma IsDegeneracyOrdering.of_edges_subset [DecidableEq V] {n : ℕ}
    {H₁ H₂ : UniformHypergraph k V} {d : ℕ} {ord : Fin n ≃ V}
    (h : H₂.IsDegeneracyOrdering d ord) (hsub : H₁.edges ⊆ H₂.edges) :
    H₁.IsDegeneracyOrdering d ord := by
  intro i
  refine (degree_mono_edges (fun e he ↦ ?_) (ord i)).trans (h i)
  rcases mem_induce_edges_iff.mp he with ⟨he1, hesuf⟩
  exact mem_induce_edges_iff.mpr ⟨hsub he1, hesuf⟩

/-- Every hypergraph isomorphism `φ : F.Iso H` restricts to an isomorphism between `F.induce S` and
`H.induce (S.map φ.toEquiv.toEmbedding)`. -/
private def Iso.induceIso [DecidableEq U] [DecidableEq V] {F : UniformHypergraph k U}
    {H : UniformHypergraph k V} (φ : F.Iso H) (S : Finset U) :
    (F.induce S).Iso (H.induce (S.map φ.toEquiv.toEmbedding)) where
  toEquiv := φ.toEquiv
  mem_edges_iff e _ := by
    simp only [mem_induce_edges_iff, Iso.map_mem_edges_iff, map_subset_map]

/-- An isomorphism `φ : F.Iso H` preserves vertex degrees in induced subhypergraphs. -/
private lemma Iso.induce_map_degree_eq [DecidableEq U] [DecidableEq V] {F : UniformHypergraph k U}
    {H : UniformHypergraph k V} (φ : F.Iso H) (S : Finset U) (u : U) :
    (H.induce (S.map φ.toEquiv.toEmbedding)).degree (φ u) = (F.induce S).degree u :=
  (φ.induceIso S).degree_eq u

/-- Pushing a suffix vertex set forward along a bijection `ψ : U ≃ V` yields the suffix vertex set
of the composed enumeration `ord.trans ψ`. -/
private lemma suffixVerts_map_equiv {n : ℕ} (ord : Fin n ≃ U) (ψ : U ≃ V) (i : Fin n) :
    (suffixVerts ord i).map ψ.toEmbedding = suffixVerts (ord.trans ψ) i := by
  ext v
  simp only [mem_map, mem_suffixVerts_iff, Equiv.coe_toEmbedding, Equiv.symm_trans_apply]
  refine ⟨?_, fun h ↦ ⟨ψ.symm v, h, ψ.apply_symm_apply v⟩⟩
  rintro ⟨u, hu, rfl⟩
  simpa using hu

/-- Hypergraph isomorphisms transport `d`-degeneracy orderings. -/
theorem Iso.isDegeneracyOrdering_iff [DecidableEq U] [DecidableEq V] {n : ℕ}
    {F : UniformHypergraph k U} {H : UniformHypergraph k V} (φ : F.Iso H) {d : ℕ}
    {ord : Fin n ≃ U} :
    H.IsDegeneracyOrdering d (ord.trans φ.toEquiv) ↔ F.IsDegeneracyOrdering d ord := by
  simp only [UniformHypergraph.isDegeneracyOrdering_iff, Equiv.trans_apply, Iso.coe_toEquiv]
  refine forall_congr' fun i ↦ ?_
  rw [← suffixVerts_map_equiv ord φ.toEquiv i, φ.induce_map_degree_eq]

/-- **Exact suffix-degree edge decomposition**: when `1 ≤ k`, every hyperedge `e ∈ H.edges` has a
unique first vertex under `ord : Fin n ≃ V`, so `#H.edges` equals the sum of the suffix degrees
`(H.induce (suffixVerts ord i)).degree (ord i)`. -/
theorem card_edges_eq_sum_suffix_degree [DecidableEq V] {n : ℕ} (H : UniformHypergraph k V)
    (ord : Fin n ≃ V) (hk : 1 ≤ k) :
    #H.edges = ∑ i : Fin n, (H.induce (suffixVerts ord i)).degree (ord i) := by
  have hdeg (i : Fin n) :
      (H.induce (suffixVerts ord i)).degree (ord i) =
        ∑ e ∈ H.edges, if e ⊆ suffixVerts ord i ∧ ord i ∈ e then 1 else 0 := by
    rw [degree_def, incEdges_def, card_eq_sum_ones, sum_filter]
    have hsub : (H.induce (suffixVerts ord i)).edges =
        H.edges.filter (· ⊆ suffixVerts ord i) := edges_induce H (suffixVerts ord i)
    rw [hsub, sum_filter]
    refine sum_congr rfl fun e _ ↦ ?_
    by_cases h1 : e ⊆ suffixVerts ord i <;> by_cases h2 : ord i ∈ e <;> simp [h1, h2]
  simp_rw [hdeg]
  rw [sum_comm]
  have hedge : ∀ e ∈ H.edges,
      (∑ i : Fin n, if e ⊆ suffixVerts ord i ∧ ord i ∈ e then 1 else 0) = 1 := by
    intro e he
    have hne : (e.map ord.symm.toEmbedding).Nonempty := by
      rw [← card_pos, card_map, H.edge_card e he]; omega
    let i₀ : Fin n := (e.map ord.symm.toEmbedding).min' hne
    have hi₀_eq : ∀ i : Fin n, (e ⊆ suffixVerts ord i ∧ ord i ∈ e) ↔ i = i₀ := by
      intro i
      refine ⟨fun ⟨hsub, hmem⟩ ↦ le_antisymm ?_ ?_, ?_⟩
      · refine le_min' _ hne i fun j hj ↦ ?_
        rcases mem_map.mp hj with ⟨v, hv, rfl⟩
        exact mem_suffixVerts_iff.mp (hsub hv)
      · exact min'_le _ i (mem_map.mpr ⟨ord i, hmem, ord.symm_apply_apply i⟩)
      · rintro rfl
        have hi₀_mem : i₀ ∈ e.map ord.symm.toEmbedding := min'_mem _ hne
        rcases mem_map.mp hi₀_mem with ⟨v₀, hv₀, hv₀_eq⟩
        refine ⟨fun v hv ↦ mem_suffixVerts_iff.mpr ?_, ?_⟩
        · exact min'_le _ (ord.symm v) (mem_map.mpr ⟨v, hv, rfl⟩)
        · have : ord i₀ = v₀ := by rw [← hv₀_eq]; simp
          rwa [this]
    have hsum : (∑ i : Fin n, if e ⊆ suffixVerts ord i ∧ ord i ∈ e then 1 else 0) =
        ∑ i : Fin n, if i = i₀ then 1 else 0 :=
      sum_congr rfl fun i _ ↦ by simp [hi₀_eq i]
    rw [hsum]; simp
  rw [sum_congr rfl hedge, sum_const, smul_eq_mul, mul_one]

/-- Edge-count upper bound from a `d`-degeneracy ordering when `1 ≤ k`: `#H.edges ≤ d * n`. -/
theorem IsDegeneracyOrdering.card_edges_le [DecidableEq V] {n : ℕ} {H : UniformHypergraph k V}
    {d : ℕ} {ord : Fin n ≃ V} (h : H.IsDegeneracyOrdering d ord) (hk : 1 ≤ k) :
    #H.edges ≤ d * n := by
  rw [H.card_edges_eq_sum_suffix_degree ord hk]
  calc ∑ i : Fin n, (H.induce (suffixVerts ord i)).degree (ord i)
      ≤ ∑ _i : Fin n, d := sum_le_sum fun i _ ↦ h i
    _ = d * n := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- A `k`-uniform hypergraph `H` on `V` is **`d`-degenerate** (`H.IsDegenerate d`) if there exists
a `d`-degeneracy ordering `ord : Fin (Nat.card V) ≃ V` of its vertices. -/
def IsDegenerate [DecidableEq V] (H : UniformHypergraph k V) (d : ℕ) : Prop :=
  ∃ ord : Fin (Nat.card V) ≃ V, H.IsDegeneracyOrdering d ord

/-- Definitional unfolding of `H.IsDegenerate d`. -/
lemma isDegenerate_def [DecidableEq V] (H : UniformHypergraph k V) (d : ℕ) :
    H.IsDegenerate d = ∃ ord : Fin (Nat.card V) ≃ V, H.IsDegeneracyOrdering d ord := by rfl

/-- Logical characterization of `H.IsDegenerate d`. -/
@[grind =] lemma isDegenerate_iff [DecidableEq V] {H : UniformHypergraph k V} {d : ℕ} :
    H.IsDegenerate d ↔ ∃ ord : Fin (Nat.card V) ≃ V, H.IsDegeneracyOrdering d ord :=
  Iff.rfl

/-- `H.IsDegenerate d` holds if and only if there exist `n : ℕ` and a `d`-degeneracy ordering
`ord : Fin n ≃ V`. -/
theorem isDegenerate_iff_exists_equiv_fin [DecidableEq V] {H : UniformHypergraph k V} {d : ℕ} :
    H.IsDegenerate d ↔ ∃ (n : ℕ) (ord : Fin n ≃ V), H.IsDegeneracyOrdering d ord := by
  refine ⟨fun ⟨ord, hord⟩ ↦ ⟨Nat.card V, ord, hord⟩, fun ⟨n, ord, hord⟩ ↦ ?_⟩
  have hcard : Nat.card V = n := by simpa [Nat.card_fin] using (Nat.card_congr ord).symm
  let e : Fin (Nat.card V) ≃ V := (Fin.castOrderIso hcard).toEquiv.trans ord
  refine ⟨e, fun i ↦ ?_⟩
  have hsuf : suffixVerts e i = suffixVerts ord (Fin.castOrderIso hcard i) := by
    ext v
    simp only [mem_suffixVerts_iff, e, Equiv.symm_trans_apply]
    exact (Fin.castOrderIso hcard).le_symm_apply
  rw [hsuf]
  exact hord (Fin.castOrderIso hcard i)

/-- `IsDegenerate` is monotone in the degeneracy bound `d`. -/
lemma IsDegenerate.mono [DecidableEq V] {H : UniformHypergraph k V} {d₁ d₂ : ℕ}
    (h : H.IsDegenerate d₁) (hle : d₁ ≤ d₂) : H.IsDegenerate d₂ :=
  let ⟨ord, hord⟩ := h; ⟨ord, hord.mono hle⟩

/-- Passing to a spanning subhypergraph preserves `IsDegenerate`. -/
lemma IsDegenerate.of_edges_subset [DecidableEq V] {H₁ H₂ : UniformHypergraph k V} {d : ℕ}
    (h : H₂.IsDegenerate d) (hsub : H₁.edges ⊆ H₂.edges) : H₁.IsDegenerate d :=
  let ⟨ord, hord⟩ := h; ⟨ord, hord.of_edges_subset hsub⟩

/-- Hypergraph isomorphisms preserve `IsDegenerate`. -/
theorem Iso.isDegenerate_iff [DecidableEq U] [DecidableEq V] {F : UniformHypergraph k U}
    {H : UniformHypergraph k V} (φ : F.Iso H) {d : ℕ} :
    F.IsDegenerate d ↔ H.IsDegenerate d := by
  rw [isDegenerate_iff_exists_equiv_fin, isDegenerate_iff_exists_equiv_fin]
  exact ⟨fun ⟨n, ord, hord⟩ ↦ ⟨n, ord.trans φ.toEquiv, φ.isDegeneracyOrdering_iff.mpr hord⟩,
    fun ⟨n, ord, hord⟩ ↦ ⟨n, ord.trans φ.symm.toEquiv, φ.symm.isDegeneracyOrdering_iff.mpr hord⟩⟩

/-- On any finite vertex type, the empty `k`-uniform hypergraph is `d`-degenerate for every
`d : ℕ`. -/
@[simp] theorem isDegenerate_empty [Finite V] [DecidableEq V] (d : ℕ) :
    (empty k V).IsDegenerate d := by
  refine ⟨(Finite.equivFin V).symm, fun i ↦ ?_⟩
  have hsub : ((empty k V).induce (suffixVerts (Finite.equivFin V).symm i)).edges = ∅ := by
    ext e; simp
  have hdeg : ((empty k V).induce (suffixVerts (Finite.equivFin V).symm i)).degree
      ((Finite.equivFin V).symm i) = 0 := by
    rw [degree_def, incEdges_def, hsub]; simp
  rw [hdeg]; exact Nat.zero_le d

/-- **Degeneracy edge-count bound**: if `H` is `d`-degenerate on a finite vertex type `V` and
`1 ≤ k`, then `#H.edges ≤ d * Fintype.card V`. -/
theorem IsDegenerate.card_edges_le [Fintype V] [DecidableEq V] {H : UniformHypergraph k V}
    {d : ℕ} (h : H.IsDegenerate d) (hk : 1 ≤ k) : #H.edges ≤ d * Fintype.card V := by
  rcases h with ⟨ord, hord⟩
  simpa [Nat.card_eq_fintype_card] using hord.card_edges_le hk

/-- Boundary edge-count bound for `k = 0`: every `0`-uniform hypergraph has at most `1` hyperedge
(namely `∅`). -/
theorem card_edges_le_of_zero {H : UniformHypergraph k V} (hk : k = 0) : #H.edges ≤ 1 := by
  subst hk
  have hsub : H.edges ⊆ {∅} := fun e he ↦
    mem_singleton.mpr (card_eq_zero.mp (H.edge_card e he))
  exact (card_le_card hsub).trans_eq (card_singleton ∅)

/-- Combined edge-count upper bound for `d`-degenerate `k`-uniform hypergraphs covering all
`k : ℕ`, including `k = 0`: `#H.edges ≤ d * Fintype.card V + 1`. -/
theorem IsDegenerate.card_edges_le_add_one [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} {d : ℕ} (h : H.IsDegenerate d) :
    #H.edges ≤ d * Fintype.card V + 1 := by
  by_cases hk : k = 0
  · exact (card_edges_le_of_zero hk).trans (Nat.le_add_left 1 _)
  · exact (h.card_edges_le (Nat.pos_of_ne_zero hk)).trans (Nat.le_succ _)

/-- A `k`-uniform hypergraph `H` is **hereditarily `d`-degenerate**
(`H.IsSubhypergraphDegenerate d`) if every nonempty finite vertex subset `S : Finset V` contains
a vertex `v ∈ S` with `(H.induce S).degree v ≤ d`. -/
def IsSubhypergraphDegenerate [DecidableEq V] (H : UniformHypergraph k V) (d : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (H.induce S).degree v ≤ d

/-- Definitional unfolding of `H.IsSubhypergraphDegenerate d`. -/
lemma isSubhypergraphDegenerate_def [DecidableEq V] (H : UniformHypergraph k V) (d : ℕ) :
    H.IsSubhypergraphDegenerate d =
      ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (H.induce S).degree v ≤ d := by
  rfl

/-- Logical characterization of `H.IsSubhypergraphDegenerate d`. -/
@[grind =] lemma isSubhypergraphDegenerate_iff [DecidableEq V] {H : UniformHypergraph k V}
    {d : ℕ} :
    H.IsSubhypergraphDegenerate d ↔
      ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (H.induce S).degree v ≤ d :=
  Iff.rfl

/-- `IsSubhypergraphDegenerate` is monotone in the degeneracy bound `d`. -/
lemma IsSubhypergraphDegenerate.mono [DecidableEq V] {H : UniformHypergraph k V} {d₁ d₂ : ℕ}
    (h : H.IsSubhypergraphDegenerate d₁) (hle : d₁ ≤ d₂) : H.IsSubhypergraphDegenerate d₂ :=
  fun S hS ↦ let ⟨v, hv, hdeg⟩ := h S hS; ⟨v, hv, hdeg.trans hle⟩

/-- Passing to a spanning subhypergraph preserves `IsSubhypergraphDegenerate`. -/
lemma IsSubhypergraphDegenerate.of_edges_subset [DecidableEq V] {H₁ H₂ : UniformHypergraph k V}
    {d : ℕ} (h : H₂.IsSubhypergraphDegenerate d) (hsub : H₁.edges ⊆ H₂.edges) :
    H₁.IsSubhypergraphDegenerate d := by
  intro S hS
  rcases h S hS with ⟨v, hv, hdeg⟩
  refine ⟨v, hv, (degree_mono_edges (fun e he ↦ ?_) v).trans hdeg⟩
  rcases mem_induce_edges_iff.mp he with ⟨he1, heS⟩
  exact mem_induce_edges_iff.mpr ⟨hsub he1, heS⟩

/-- Every vertex-induced subhypergraph of a hereditarily `d`-degenerate hypergraph is hereditarily
`d`-degenerate. -/
lemma IsSubhypergraphDegenerate.induce [DecidableEq V] {H : UniformHypergraph k V} {d : ℕ}
    (h : H.IsSubhypergraphDegenerate d) (T : Finset V) :
    (H.induce T).IsSubhypergraphDegenerate d :=
  h.of_edges_subset fun _ he ↦ (mem_induce_edges_iff.mp he).1

/-- Forward transport of `IsSubhypergraphDegenerate` along a hypergraph isomorphism. -/
private lemma Iso.isSubhypergraphDegenerate_mp [DecidableEq U] [DecidableEq V]
    {F : UniformHypergraph k U} {H : UniformHypergraph k V} (φ : F.Iso H) {d : ℕ}
    (hF : F.IsSubhypergraphDegenerate d) : H.IsSubhypergraphDegenerate d := by
  intro T hT
  let S : Finset U := T.map φ.toEquiv.symm.toEmbedding
  have hS : S.Nonempty := hT.map
  rcases hF S hS with ⟨u, huS, hdeg⟩
  have hmap : S.map φ.toEquiv.toEmbedding = T := by ext v; simp [S]
  refine ⟨φ u, ?_, ?_⟩
  · rw [← hmap]; exact mem_map.mpr ⟨u, huS, rfl⟩
  · rw [← hmap, φ.induce_map_degree_eq S u]; exact hdeg

/-- Hypergraph isomorphisms preserve `IsSubhypergraphDegenerate`. -/
theorem Iso.isSubhypergraphDegenerate_iff [DecidableEq U] [DecidableEq V]
    {F : UniformHypergraph k U} {H : UniformHypergraph k V} (φ : F.Iso H) {d : ℕ} :
    F.IsSubhypergraphDegenerate d ↔ H.IsSubhypergraphDegenerate d :=
  ⟨φ.isSubhypergraphDegenerate_mp, φ.symm.isSubhypergraphDegenerate_mp⟩

/-- Inductive peeling construction producing a `d`-degeneracy enumeration of any finite vertex
subset `S : Finset V` from `H.IsSubhypergraphDegenerate d`. -/
private lemma exists_peeling_equiv [DecidableEq V] {H : UniformHypergraph k V} {d : ℕ}
    (h : H.IsSubhypergraphDegenerate d) :
    ∀ (n : ℕ) (S : Finset V), #S = n →
      ∃ ord : Fin n ≃ {v : V // v ∈ S},
        ∀ i : Fin n,
          (H.induce ((univ.filter (fun j : Fin n ↦ i ≤ j)).map
            (ord.toEmbedding.trans (Function.Embedding.subtype _)))).degree (ord i).val ≤ d := by
  intro n
  induction n with
  | zero =>
    intro S hS
    have hSem : S = ∅ := card_eq_zero.mp hS
    have : IsEmpty {v : V // v ∈ S} := ⟨fun ⟨v, hv⟩ ↦ by rw [hSem] at hv; exact notMem_empty v hv⟩
    exact ⟨Equiv.equivOfIsEmpty (Fin 0) {v : V // v ∈ S}, fun i ↦ i.elim0⟩
  | succ m ih =>
    intro S hS
    have hSne : S.Nonempty := card_pos.mp (by omega)
    rcases h S hSne with ⟨v, hvS, hvdeg⟩
    have herase : #(S.erase v) = m := by rw [card_erase_of_mem hvS, hS, Nat.add_sub_cancel]
    rcases ih (S.erase v) herase with ⟨ord', hord'⟩
    let ord : Fin (m + 1) ≃ {x : V // x ∈ S} :=
      { toFun := Fin.cases ⟨v, hvS⟩ fun j ↦ ⟨(ord' j).val, mem_of_mem_erase (ord' j).property⟩
        invFun := fun x ↦
          if hx : x.val = v then 0 else (ord'.symm ⟨x.val, mem_erase.mpr ⟨hx, x.property⟩⟩).succ
        left_inv := fun i ↦ by
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simp
          · have hne : (ord' j).val ≠ v := (mem_erase.mp (ord' j).property).1
            simp [hne]
        right_inv := fun ⟨x, hx⟩ ↦ by
          by_cases hxv : x = v
          · subst hxv; simp
          · simp [hxv] }
    refine ⟨ord, fun i ↦ ?_⟩
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have hsub : (univ.filter (fun l : Fin (m + 1) ↦ (0 : Fin (m + 1)) ≤ l)).map
          (ord.toEmbedding.trans (Function.Embedding.subtype _)) ⊆ S := by
        intro x hx
        rcases mem_map.mp hx with ⟨l, _, rfl⟩
        exact (ord l).property
      have h0 : (ord 0).val = v := rfl
      rw [h0]
      exact (degree_mono_edges (H.induce_mono_subset hsub) v).trans hvdeg
    · have hsuf : (univ.filter (fun l : Fin (m + 1) ↦ j.succ ≤ l)).map
          (ord.toEmbedding.trans (Function.Embedding.subtype _)) =
          (univ.filter (fun l : Fin m ↦ j ≤ l)).map
            (ord'.toEmbedding.trans (Function.Embedding.subtype _)) := by
        ext x
        simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.trans_apply,
          Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
        refine ⟨?_, ?_⟩
        · rintro ⟨l, hjl, rfl⟩
          refine Fin.cases (fun h0 ↦ ?_) (fun l' hjl' ↦ ?_) l hjl
          · exact absurd h0 (not_le_of_gt (Fin.succ_pos j))
          · exact ⟨l', Fin.succ_le_succ_iff.mp hjl', rfl⟩
        · rintro ⟨l', hjl', rfl⟩
          exact ⟨l'.succ, Fin.succ_le_succ_iff.mpr hjl', rfl⟩
      rw [hsuf]
      exact hord' j

/-- **Equivalence of elimination and hereditary characterizations of hypergraph `d`-degeneracy**:
on any finite vertex type `V`, `H` admits a `d`-degeneracy ordering if and only if every nonempty
vertex subset `S ⊆ V` contains a vertex of induced degree at most `d`. -/
theorem isDegenerate_iff_isSubhypergraphDegenerate [Finite V] [DecidableEq V]
    {H : UniformHypergraph k V} {d : ℕ} :
    H.IsDegenerate d ↔ H.IsSubhypergraphDegenerate d := by
  have : Fintype V := Fintype.ofFinite V
  refine ⟨fun ⟨ord, hord⟩ S hS ↦ ?_, fun hsub ↦ ?_⟩
  · have hne : (S.map ord.symm.toEmbedding).Nonempty := hS.map
    let i := (S.map ord.symm.toEmbedding).min' hne
    have hi_mem : i ∈ S.map ord.symm.toEmbedding := min'_mem _ hne
    rcases mem_map.mp hi_mem with ⟨v, hvS, hv_eq⟩
    have hv : ord i = v := by rw [← hv_eq]; simp
    have hSsub : S ⊆ suffixVerts ord i := fun w hw ↦
      mem_suffixVerts_iff.mpr (min'_le _ (ord.symm w) (mem_map.mpr ⟨w, hw, rfl⟩))
    refine ⟨v, hvS, ?_⟩
    rw [← hv]
    exact (degree_mono_edges (H.induce_mono_subset hSsub) (ord i)).trans (hord i)
  · rw [isDegenerate_iff_exists_equiv_fin]
    rcases exists_peeling_equiv hsub (Fintype.card V) univ card_univ with ⟨ord, hord⟩
    let equivUniv : {v : V // v ∈ (univ : Finset V)} ≃ V :=
      ⟨Subtype.val, fun v ↦ ⟨v, mem_univ v⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let ordV : Fin (Fintype.card V) ≃ V := ord.trans equivUniv
    refine ⟨Fintype.card V, ordV, fun i ↦ ?_⟩
    have hsuf : suffixVerts ordV i =
        (univ.filter (fun j : Fin (Fintype.card V) ↦ i ≤ j)).map
          (ord.toEmbedding.trans (Function.Embedding.subtype _)) := by
      ext x
      simp only [suffixVerts_def, mem_map, mem_filter, mem_univ, true_and,
        Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Function.Embedding.coe_subtype,
        ordV, Equiv.trans_apply, equivUniv, Equiv.coe_fn_mk]
    rw [hsuf]
    exact hord i

/-- Three-way `TFAE` equivalence for hypergraph `d`-degeneracy on a finite vertex type `V`. -/
theorem isDegenerate_tfae [Finite V] [DecidableEq V] (H : UniformHypergraph k V) (d : ℕ) :
    List.TFAE
      [ H.IsDegenerate d
      , ∃ (n : ℕ) (ord : Fin n ≃ V), H.IsDegeneracyOrdering d ord
      , H.IsSubhypergraphDegenerate d ] := by
  tfae_have 1 ↔ 2 := isDegenerate_iff_exists_equiv_fin
  tfae_have 1 ↔ 3 := isDegenerate_iff_isSubhypergraphDegenerate
  tfae_finish

end Degeneracy

/-! ### Non-vacuity and sharpness witnesses on `Fin 3` and `Fin 4` -/

section Witnesses

/-- In the complete `k`-uniform hypergraph on a finite vertex type `V` with `1 ≤ k`, every vertex
has degree `(|V| - 1).choose (k - 1)`. -/
private lemma degree_complete_eq_choose {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hk : 1 ≤ k) (v : V) :
    (complete k V).degree v = (Fintype.card V - 1).choose (k - 1) := by
  rw [degree_def]
  have hbij : #((complete k V).incEdges v) = #((univ.erase v).powersetCard (k - 1)) := by
    refine card_bij (fun e _ ↦ e.erase v) ?_ ?_ ?_
    · intro e he
      rcases mem_incEdges_iff.mp he with ⟨heC, hve⟩
      have hcard : #e = k := mem_edges_complete.mp heC
      exact mem_powersetCard.mpr
        ⟨erase_subset_erase v (subset_univ e), by rw [card_erase_of_mem hve, hcard]⟩
    · intro e₁ he₁ e₂ he₂ hEq
      rw [← insert_erase (mem_incEdges_iff.mp he₁).2,
        ← insert_erase (mem_incEdges_iff.mp he₂).2, hEq]
    · intro s hs
      rcases mem_powersetCard.mp hs with ⟨hsub, hcard⟩
      have hvnot : v ∉ s := fun hv ↦ (mem_erase.mp (hsub hv)).1 rfl
      refine ⟨insert v s, mem_incEdges_iff.mpr ⟨mem_edges_complete.mpr ?_, mem_insert_self v s⟩,
        erase_insert hvnot⟩
      rw [card_insert_of_notMem hvnot, hcard, Nat.sub_add_cancel hk]
  rw [hbij, card_powersetCard, card_erase_of_mem (mem_univ v), card_univ]

/-- The `2`-uniform path `{{0, 1}, {1, 2}}` on `Fin 3`. -/
def pathTwoFin3 : UniformHypergraph 2 (Fin 3) :=
  ⟨{{0, 1}, {1, 2}}, fun e he ↦ by
    rcases mem_insert.mp he with rfl | he'
    · decide
    · rw [mem_singleton.mp he']; decide⟩

/-- The hyperedge finset of `pathTwoFin3` is `{{0, 1}, {1, 2}}`. -/
@[simp] lemma edges_pathTwoFin3 : pathTwoFin3.edges = {{0, 1}, {1, 2}} := by rfl

private lemma complete_three_fin4_isDegeneracyOrdering :
    (complete 3 (Fin 4)).IsDegeneracyOrdering 3 (Equiv.refl (Fin 4)) := by
  intro i
  have hle : ((complete 3 (Fin 4)).induce (suffixVerts (Equiv.refl (Fin 4)) i)).degree i ≤
      (complete 3 (Fin 4)).degree i :=
    degree_mono_edges (fun _ he ↦ (mem_induce_edges_iff.mp he).1) i
  have hdeg : (complete 3 (Fin 4)).degree i = 3 := by
    rw [degree_complete_eq_choose (by omega : 1 ≤ 3), Fintype.card_fin]; decide
  exact hle.trans hdeg.le

private lemma pathTwoFin3_isDegeneracyOrdering :
    pathTwoFin3.IsDegeneracyOrdering 1 (Equiv.refl (Fin 3)) := by
  intro i
  rw [degree_def, incEdges_def, edges_induce, edges_pathTwoFin3, suffixVerts_def]
  fin_cases i <;> decide

/-- Exact degeneracy sharpness on `Fin 4`: the complete `3`-uniform hypergraph on `4` vertices is
`3`-degenerate and not `2`-degenerate. -/
theorem exists_complete_three_fin4_degeneracy_sharp :
    (complete 3 (Fin 4)).IsDegenerate 3 ∧ ¬ (complete 3 (Fin 4)).IsDegenerate 2 := by
  refine ⟨isDegenerate_iff_exists_equiv_fin.mpr
      ⟨4, Equiv.refl (Fin 4), complete_three_fin4_isDegeneracyOrdering⟩, fun h ↦ ?_⟩
  rcases isDegenerate_iff_isSubhypergraphDegenerate.mp h univ univ_nonempty with ⟨v, _, hdeg⟩
  rw [induce_univ, degree_complete_eq_choose (by omega : 1 ≤ 3), Fintype.card_fin] at hdeg
  exact (by decide : ¬ (4 - 1).choose (3 - 1) ≤ 2) hdeg

/-- Positive and negative witnesses on `Fin 3` and `Fin 4` for `IsDegeneracyOrdering`,
`IsDegenerate`, and `IsSubhypergraphDegenerate`, including ordering dependence on `pathTwoFin3`. -/
theorem exists_nontrivial_degeneracy_witnesses :
    (complete 3 (Fin 4)).IsDegeneracyOrdering 3 (Equiv.refl (Fin 4)) ∧
      ¬ (complete 3 (Fin 4)).IsDegeneracyOrdering 2 (Equiv.refl (Fin 4)) ∧
      (complete 3 (Fin 4)).IsSubhypergraphDegenerate 3 ∧
      ¬ (complete 3 (Fin 4)).IsSubhypergraphDegenerate 2 ∧
      pathTwoFin3.IsDegeneracyOrdering 1 (Equiv.refl (Fin 3)) ∧
      ¬ pathTwoFin3.IsDegeneracyOrdering 1 (Equiv.swap (0 : Fin 3) 1) ∧
      pathTwoFin3.IsDegenerate 1 ∧
      ¬ pathTwoFin3.IsDegenerate 0 ∧
      (complete 2 (Fin 3)).IsDegenerate 2 ∧
      ¬ (complete 2 (Fin 3)).IsDegenerate 1 := by
  refine ⟨complete_three_fin4_isDegeneracyOrdering, fun h ↦ ?_,
    isDegenerate_iff_isSubhypergraphDegenerate.mp
      exists_complete_three_fin4_degeneracy_sharp.1,
    fun h ↦ exists_complete_three_fin4_degeneracy_sharp.2
      (isDegenerate_iff_isSubhypergraphDegenerate.mpr h),
    pathTwoFin3_isDegeneracyOrdering, fun h ↦ ?_,
    isDegenerate_iff_exists_equiv_fin.mpr
      ⟨3, Equiv.refl (Fin 3), pathTwoFin3_isDegeneracyOrdering⟩,
    fun h ↦ ?_,
    isDegenerate_iff_exists_equiv_fin.mpr ⟨3, Equiv.refl (Fin 3), fun i ↦ ?_⟩,
    fun h ↦ ?_⟩
  · have h0 := h 0
    have hsuf : suffixVerts (Equiv.refl (Fin 4)) 0 = univ := by ext x; simp
    rw [hsuf, induce_univ, Equiv.refl_apply,
      degree_complete_eq_choose (by omega : 1 ≤ 3), Fintype.card_fin] at h0
    exact (by decide : ¬ (4 - 1).choose (3 - 1) ≤ 2) h0
  · have h0 := h 0
    rw [degree_def, incEdges_def, edges_induce, edges_pathTwoFin3, suffixVerts_def] at h0
    exact (by decide : ¬ #((({{0, 1}, {1, 2}} : Finset (Finset (Fin 3))).filter
      (· ⊆ (univ.filter (fun j : Fin 3 ↦ (0 : Fin 3) ≤ j)).map
        (Equiv.swap (0 : Fin 3) 1).toEmbedding)).filter
      ((Equiv.swap (0 : Fin 3) 1 0) ∈ ·)) ≤ 1) h0
  · have hle := h.card_edges_le (by omega : 1 ≤ 2)
    rw [edges_pathTwoFin3] at hle
    exact (by decide : ¬ #({{0, 1}, {1, 2}} : Finset (Finset (Fin 3))) ≤ 0 * Fintype.card (Fin 3))
      hle
  · have hle : ((complete 2 (Fin 3)).induce (suffixVerts (Equiv.refl (Fin 3)) i)).degree i ≤
        (complete 2 (Fin 3)).degree i :=
      degree_mono_edges (fun _ he ↦ (mem_induce_edges_iff.mp he).1) i
    have hdeg : (complete 2 (Fin 3)).degree i = 2 := by
      rw [degree_complete_eq_choose (by omega : 1 ≤ 2), Fintype.card_fin]; decide
    exact hle.trans hdeg.le
  · rcases isDegenerate_iff_isSubhypergraphDegenerate.mp h univ univ_nonempty with ⟨v, _, hdeg⟩
    rw [induce_univ, degree_complete_eq_choose (by omega : 1 ≤ 2), Fintype.card_fin] at hdeg
    exact (by decide : ¬ (3 - 1).choose (2 - 1) ≤ 1) hdeg

end Witnesses

end TauCeti.UniformHypergraph
