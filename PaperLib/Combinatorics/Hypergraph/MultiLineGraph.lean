module

public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Tactic.FinCases

/-!
# Line Graphs, Pair Degrees, and Linearity of Edge-Indexed Multi-Hypergraphs

This module extends edge-indexed finite multi-hypergraphs `MultiHypergraph V E` with the
hyperedge intersection line graph `MultiHypergraph.lineGraph`, relabelling isomorphisms
`MultiHypergraph.mapEquiv` and `MultiHypergraph.lineGraphMapEquivIso`, vertex-pair incident-edge
sets `MultiHypergraph.pairIncEdges`, pair degrees `MultiHypergraph.pairDegree`, maximum pair
degree `MultiHypergraph.maxPairDegree`, and hypergraph linearity `MultiHypergraph.IsLinear`.

## Main declarations

- `MultiHypergraph.lineGraph`, `MultiHypergraph.lineGraph_def`,
  `MultiHypergraph.lineGraph_adj_iff`, `MultiHypergraph.lineGraph_adj_iff_exists`,
  `MultiHypergraph.isClique_incEdges_coe`, `MultiHypergraph.lineGraph_empty`,
  `MultiHypergraph.mapEquiv`, `MultiHypergraph.lineGraphIsoOfEquiv`,
  `MultiHypergraph.lineGraphMapEquivIso`, `MultiHypergraph.IsSubhypergraph.lineGraphEmbedding`:
  intersection line graph on `H.edges`, vertex-star cliques, empty line graph, relabelling
  isomorphisms, and subhypergraph embeddings.
- `MultiHypergraph.pairIncEdges`, `MultiHypergraph.pairIncEdges_def`,
  `MultiHypergraph.mem_pairIncEdges_iff`, `MultiHypergraph.pairIncEdges_comm`,
  `MultiHypergraph.pairIncEdges_self`, `MultiHypergraph.pairIncEdges_subset_edges`,
  `MultiHypergraph.pairIncEdges_eq_empty_of_notMem_left`,
  `MultiHypergraph.pairIncEdges_eq_empty_of_notMem_right`,
  `MultiHypergraph.pairIncEdges_subset_incEdges_left`,
  `MultiHypergraph.pairIncEdges_subset_incEdges_right`: vertex-pair incident hyperedge sets.
- `MultiHypergraph.pairDegree`, `MultiHypergraph.pairDegree_def`,
  `MultiHypergraph.pairDegree_comm`, `MultiHypergraph.pairDegree_self`,
  `MultiHypergraph.pairDegree_eq_zero_of_notMem_left`,
  `MultiHypergraph.pairDegree_eq_zero_of_notMem_right`,
  `MultiHypergraph.pairDegree_le_degree_left`, `MultiHypergraph.pairDegree_le_degree_right`,
  `MultiHypergraph.dual_pairDegree`, `MultiHypergraph.dual_lineGraph_adj_iff_pairDegree_pos`,
  `MultiHypergraph.sum_pairDegree_eq_sum_card_inc`,
  `MultiHypergraph.IsUniform.sum_pairDegree_eq_mul_degree`: vertex-pair degrees, dual
  intersection-cardinality correspondence, and pair-degree handshaking around a vertex.
- `MultiHypergraph.maxPairDegree`, `MultiHypergraph.maxPairDegree_def`,
  `MultiHypergraph.pairDegree_le_maxPairDegree`, `MultiHypergraph.maxPairDegree_le_iff`,
  `MultiHypergraph.maxPairDegree_eq_zero_of_card_verts_le_one`,
  `MultiHypergraph.exists_pairDegree_eq_maxPairDegree`, `MultiHypergraph.IsLinear`,
  `MultiHypergraph.isLinear_def`, `MultiHypergraph.isLinear_iff`,
  `MultiHypergraph.isLinear_iff_no_two_shared_verts`, `MultiHypergraph.isLinear_dual_iff`,
  `MultiHypergraph.IsLinear.sub_one_mul_degree_le_card_verts_sub_one`: maximum pair degree,
  hypergraph linearity, duality invariance, and linear `k`-uniform degree bound.
- `MultiHypergraph.parallelTriangleWitness_maxPairDegree`,
  `MultiHypergraph.regularCycleWitness_maxPairDegree`,
  `MultiHypergraph.regularCycleWitness_isLinear`,
  `MultiHypergraph.not_parallelTriangleWitness_isLinear`,
  `MultiHypergraph.parallelTriangleWitnessLineGraphIsoTop`,
  `MultiHypergraph.nonempty_parallelTriangleWitness_lineGraph_iso_top`,
  `MultiHypergraph.regularCycleWitnessLineGraphIsoTop`: concrete `[Nontrivial]` witnesses on
  `Fin 3` separating linearity from line-graph structure.

## References

* Amitava Bhattacharya, Aloysius Godinho, Pritam Majumder, Navin Singhi, *Reconstruction of
  hypergraphs from line graphs and degree sequences*, arXiv:2104.14863 (2021) (source licensed
  under CC BY 4.0).
-/

namespace MultiHypergraph

@[expose] public section

open scoped Finset

/-! ### Line graphs and relabelling isomorphisms -/

section LineGraph

variable {V E V' E' : Type*}

/-- The *line graph* `H.lineGraph` of an edge-indexed multi-hypergraph `H`: the simple graph on
`H.edges` in which distinct edge indices `e₁ ≠ e₂` are adjacent iff their incident vertex sets
`H.inc e₁` and `H.inc e₂` are not disjoint. -/
def lineGraph (H : MultiHypergraph V E) : SimpleGraph H.edges where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ ¬ Disjoint (H.inc (e₁ : E)) (H.inc (e₂ : E))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hdisj ↦ h.2 hdisj.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of the adjacency relation of `H.lineGraph`. -/
lemma lineGraph_def (H : MultiHypergraph V E) :
    H.lineGraph.Adj =
      fun e₁ e₂ : H.edges ↦ e₁ ≠ e₂ ∧ ¬ Disjoint (H.inc (e₁ : E)) (H.inc (e₂ : E)) := rfl

/-- Two edge indices in `H.edges` are adjacent in `H.lineGraph` iff they are distinct and their
incident vertex sets are not disjoint. -/
@[simp, grind =] lemma lineGraph_adj_iff {H : MultiHypergraph V E} {e₁ e₂ : H.edges} :
    H.lineGraph.Adj e₁ e₂ ↔ e₁ ≠ e₂ ∧ ¬ Disjoint (H.inc (e₁ : E)) (H.inc (e₂ : E)) := Iff.rfl

/-- Existential characterization of adjacency in `H.lineGraph`. -/
lemma lineGraph_adj_iff_exists {H : MultiHypergraph V E} {e₁ e₂ : H.edges} :
    H.lineGraph.Adj e₁ e₂ ↔ e₁ ≠ e₂ ∧ ∃ v : V, v ∈ H.inc (e₁ : E) ∧ v ∈ H.inc (e₂ : E) := by
  rw [lineGraph_adj_iff, Finset.not_disjoint_iff]

/-- Every vertex incident-edge star `H.incEdges v` lifts to a clique in `H.lineGraph`. -/
theorem isClique_incEdges_coe (H : MultiHypergraph V E) (v : V) :
    H.lineGraph.IsClique {e : H.edges | (e : E) ∈ H.incEdges v} := by
  intro e₁ he₁ e₂ he₂ hne
  exact lineGraph_adj_iff_exists.mpr
    ⟨hne, v, (mem_incEdges_iff.mp he₁).2, (mem_incEdges_iff.mp he₂).2⟩

/-- The line graph of `MultiHypergraph.empty` is the empty graph `⊥`. -/
@[simp] theorem lineGraph_empty : (empty : MultiHypergraph V E).lineGraph = ⊥ := by
  ext e₁ e₂
  exact False.elim (Finset.notMem_empty _ e₁.property)

/-- Relabelling a multi-hypergraph `H : MultiHypergraph V E` along ambient equivalences
`eV : V ≃ V'` and `eE : E ≃ E'`. -/
def mapEquiv (H : MultiHypergraph V E) (eV : V ≃ V') (eE : E ≃ E') :
    MultiHypergraph V' E' where
  verts := H.verts.map eV.toEmbedding
  edges := H.edges.map eE.toEmbedding
  inc e' := (H.inc (eE.symm e')).map eV.toEmbedding
  inc_subset_verts e' he' := by
    rw [Finset.mem_map] at he'
    rcases he' with ⟨e, he, rfl⟩
    simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    exact Finset.map_subset_map.mpr (H.inc_subset_verts he)
  inc_eq_empty_of_notMem e' he' := by
    have hnot : eE.symm e' ∉ H.edges := fun h ↦
      he' (Finset.mem_map.mpr ⟨eE.symm e', h, by simp⟩)
    rw [H.inc_eq_empty_of_notMem hnot, Finset.map_empty]

/-- Definitional unfolding of `H.mapEquiv eV eE`. -/
lemma mapEquiv_def (H : MultiHypergraph V E) (eV : V ≃ V') (eE : E ≃ E') :
    (H.mapEquiv eV eE).verts = H.verts.map eV.toEmbedding ∧
      (H.mapEquiv eV eE).edges = H.edges.map eE.toEmbedding ∧
      ∀ e' : E', (H.mapEquiv eV eE).inc e' = (H.inc (eE.symm e')).map eV.toEmbedding :=
  ⟨rfl, rfl, fun _ ↦ rfl⟩

/-- The vertex set of `H.mapEquiv eV eE` is the image of `H.verts` under `eV`. -/
@[grind =] lemma mapEquiv_verts (H : MultiHypergraph V E) (eV : V ≃ V') (eE : E ≃ E') :
    (H.mapEquiv eV eE).verts = H.verts.map eV.toEmbedding := rfl

/-- The edge-index set of `H.mapEquiv eV eE` is the image of `H.edges` under `eE`. -/
@[grind =] lemma mapEquiv_edges (H : MultiHypergraph V E) (eV : V ≃ V') (eE : E ≃ E') :
    (H.mapEquiv eV eE).edges = H.edges.map eE.toEmbedding := rfl

/-- The incidence set of `e'` in `H.mapEquiv eV eE` is the image of `H.inc (eE.symm e')` under
`eV`. -/
@[grind =] lemma mapEquiv_inc (H : MultiHypergraph V E) (eV : V ≃ V') (eE : E ≃ E')
    (e' : E') :
    (H.mapEquiv eV eE).inc e' = (H.inc (eE.symm e')).map eV.toEmbedding := rfl

/-- Membership characterization for `(H.mapEquiv eV eE).verts`. -/
@[simp] lemma mem_mapEquiv_verts_iff {H : MultiHypergraph V E} {eV : V ≃ V'} {eE : E ≃ E'}
    {v' : V'} : v' ∈ (H.mapEquiv eV eE).verts ↔ eV.symm v' ∈ H.verts := by
  rw [mapEquiv_verts, Finset.mem_map]
  exact ⟨fun ⟨v, hv, hvv'⟩ ↦ by simpa [← hvv'] using hv,
    fun h ↦ ⟨eV.symm v', h, eV.apply_symm_apply v'⟩⟩

/-- Membership characterization for `(H.mapEquiv eV eE).edges`. -/
@[simp] lemma mem_mapEquiv_edges_iff {H : MultiHypergraph V E} {eV : V ≃ V'} {eE : E ≃ E'}
    {e' : E'} : e' ∈ (H.mapEquiv eV eE).edges ↔ eE.symm e' ∈ H.edges := by
  rw [mapEquiv_edges, Finset.mem_map]
  exact ⟨fun ⟨e, he, hee'⟩ ↦ by simpa [← hee'] using he,
    fun h ↦ ⟨eE.symm e', h, eE.apply_symm_apply e'⟩⟩

/-- Membership characterization for `(H.mapEquiv eV eE).inc e'`. -/
@[simp] lemma mem_mapEquiv_inc_iff {H : MultiHypergraph V E} {eV : V ≃ V'} {eE : E ≃ E'}
    {e' : E'} {v' : V'} : v' ∈ (H.mapEquiv eV eE).inc e' ↔ eV.symm v' ∈ H.inc (eE.symm e') := by
  rw [mapEquiv_inc, Finset.mem_map]
  exact ⟨fun ⟨v, hv, hvv'⟩ ↦ by simpa [← hvv'] using hv,
    fun h ↦ ⟨eV.symm v', h, eV.apply_symm_apply v'⟩⟩

/-- Relabelling by identity equivalences returns `H` unchanged. -/
@[simp] theorem mapEquiv_refl (H : MultiHypergraph V E) :
    H.mapEquiv (Equiv.refl V) (Equiv.refl E) = H := by
  ext <;> simp

/-- Relabelling by `(eV.symm, eE.symm)` inverts `H.mapEquiv eV eE`. -/
@[simp] theorem mapEquiv_symm_mapEquiv (H : MultiHypergraph V E) (eV : V ≃ V') (eE : E ≃ E') :
    (H.mapEquiv eV eE).mapEquiv eV.symm eE.symm = H := by
  ext <;> simp

/-- An incidence-preserving vertex equivalence `eV : V ≃ V'` and edge-index equivalence
`eE : H₁.edges ≃ H₂.edges` induce a graph isomorphism `H₁.lineGraph ≃g H₂.lineGraph`. -/
def lineGraphIsoOfEquiv {H₁ : MultiHypergraph V E} {H₂ : MultiHypergraph V' E'}
    (eV : V ≃ V') (eE : H₁.edges ≃ H₂.edges)
    (hinc : ∀ (e : H₁.edges) (v : V), v ∈ H₁.inc (e : E) ↔ eV v ∈ H₂.inc (eE e : E')) :
    H₁.lineGraph ≃g H₂.lineGraph where
  toEquiv := eE
  map_rel_iff' {e₁ e₂} := by
    simp only [lineGraph_adj_iff_exists, ne_eq, Equiv.apply_eq_iff_eq]
    refine and_congr Iff.rfl ⟨fun ⟨v', hv'₁, hv'₂⟩ ↦ ?_, fun ⟨v, hv₁, hv₂⟩ ↦ ?_⟩
    · exact ⟨eV.symm v',
        (hinc e₁ (eV.symm v')).mpr (by simpa [eV.apply_symm_apply] using hv'₁),
        (hinc e₂ (eV.symm v')).mpr (by simpa [eV.apply_symm_apply] using hv'₂)⟩
    · exact ⟨eV v, (hinc e₁ v).mp hv₁, (hinc e₂ v).mp hv₂⟩

/-- Relabelling `H` by `(eV, eE)` induces a canonical graph isomorphism
`H.lineGraph ≃g (H.mapEquiv eV eE).lineGraph`. -/
def lineGraphMapEquivIso (H : MultiHypergraph V E) (eV : V ≃ V') (eE : E ≃ E') :
    H.lineGraph ≃g (H.mapEquiv eV eE).lineGraph :=
  lineGraphIsoOfEquiv eV
    { toFun := fun e ↦ ⟨eE e.val, by simp [e.property]⟩
      invFun := fun e' ↦ ⟨eE.symm e'.val, mem_mapEquiv_edges_iff.mp e'.property⟩
      left_inv := fun e ↦ Subtype.ext (eE.symm_apply_apply e.val)
      right_inv := fun e' ↦ Subtype.ext (eE.apply_symm_apply e'.val) }
    fun e v ↦ by
      change v ∈ H.inc (e : E) ↔ eV v ∈ (H.mapEquiv eV eE).inc (eE (e : E))
      simp

/-- Forward action of `H.lineGraphMapEquivIso eV eE` on underlying edge indices. -/
@[simp, grind =] lemma lineGraphMapEquivIso_apply_coe (H : MultiHypergraph V E) (eV : V ≃ V')
    (eE : E ≃ E') (e : H.edges) :
    ((H.lineGraphMapEquivIso eV eE e : (H.mapEquiv eV eE).edges) : E') = eE (e : E) := rfl

/-- Every subhypergraph inclusion `H' ⊆ H` induces a graph embedding
`H'.lineGraph ↪g H.lineGraph`. -/
def IsSubhypergraph.lineGraphEmbedding {H' H : MultiHypergraph V E} (h : H'.IsSubhypergraph H) :
    H'.lineGraph ↪g H.lineGraph where
  toFun e := ⟨e.val, h.2.1 e.property⟩
  inj' _ _ he := by rw [Subtype.ext_iff] at he ⊢; exact he
  map_rel_iff' {e₁ e₂} := by
    simp only [lineGraph_adj_iff_exists, h.2.2 e₁.property, h.2.2 e₂.property]
    exact and_congr (not_congr ⟨fun h1 ↦ by rw [Subtype.ext_iff] at h1 ⊢; exact h1,
      fun h1 ↦ by rw [Subtype.ext_iff] at h1 ⊢; exact h1⟩) Iff.rfl

end LineGraph

/-! ### Pair-incident hyperedges, pair degrees, maximum pair degree, and linearity -/

section PairDegreeAndLinearity

variable {V E V' E' : Type*}

/-- The finite set `E_H(u, v) = {e ∈ H.edges | u ∈ H.inc e ∧ v ∈ H.inc e}` of hyperedges in `H`
incident to both `u` and `v`. -/
noncomputable def pairIncEdges (H : MultiHypergraph V E) (u v : V) : Finset E :=
  @Finset.filter E (fun e ↦ u ∈ H.inc e ∧ v ∈ H.inc e) (Classical.decPred _) H.edges

/-- Definitional unfolding of `H.pairIncEdges u v`. -/
lemma pairIncEdges_def (H : MultiHypergraph V E) (u v : V) :
    H.pairIncEdges u v =
      @Finset.filter E (fun e ↦ u ∈ H.inc e ∧ v ∈ H.inc e) (Classical.decPred _) H.edges := rfl

/-- Membership characterization of `H.pairIncEdges u v`. -/
@[simp, grind =] lemma mem_pairIncEdges_iff {H : MultiHypergraph V E} {u v : V} {e : E} :
    e ∈ H.pairIncEdges u v ↔ e ∈ H.edges ∧ u ∈ H.inc e ∧ v ∈ H.inc e :=
  @Finset.mem_filter E (fun e ↦ u ∈ H.inc e ∧ v ∈ H.inc e) (Classical.decPred _) H.edges e

/-- `H.pairIncEdges u v` is symmetric in `u` and `v`. -/
lemma pairIncEdges_comm (H : MultiHypergraph V E) (u v : V) :
    H.pairIncEdges u v = H.pairIncEdges v u := by
  ext e
  simp [and_comm]

/-- On a repeated vertex `v`, `H.pairIncEdges v v` equals `H.incEdges v`. -/
@[simp, grind =] lemma pairIncEdges_self (H : MultiHypergraph V E) (v : V) :
    H.pairIncEdges v v = H.incEdges v := by
  ext e
  simp [and_self]

/-- Every hyperedge in `H.pairIncEdges u v` belongs to `H.edges`. -/
lemma pairIncEdges_subset_edges (H : MultiHypergraph V E) (u v : V) :
    H.pairIncEdges u v ⊆ H.edges :=
  @Finset.filter_subset E (fun e ↦ u ∈ H.inc e ∧ v ∈ H.inc e) (Classical.decPred _) H.edges

/-- If `u ∉ H.verts`, then `H.pairIncEdges u v = ∅`. -/
lemma pairIncEdges_eq_empty_of_notMem_left {H : MultiHypergraph V E} {u v : V}
    (hu : u ∉ H.verts) : H.pairIncEdges u v = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  have hmem := mem_pairIncEdges_iff.mp he
  exact hu (H.inc_subset_verts hmem.1 hmem.2.1)

/-- If `v ∉ H.verts`, then `H.pairIncEdges u v = ∅`. -/
lemma pairIncEdges_eq_empty_of_notMem_right {H : MultiHypergraph V E} {u v : V}
    (hv : v ∉ H.verts) : H.pairIncEdges u v = ∅ := by
  rw [pairIncEdges_comm]
  exact pairIncEdges_eq_empty_of_notMem_left hv

/-- `H.pairIncEdges u v` is a subset of `H.incEdges u`. -/
lemma pairIncEdges_subset_incEdges_left (H : MultiHypergraph V E) (u v : V) :
    H.pairIncEdges u v ⊆ H.incEdges u := fun _ he ↦
  mem_incEdges_iff.mpr ⟨(mem_pairIncEdges_iff.mp he).1, (mem_pairIncEdges_iff.mp he).2.1⟩

/-- `H.pairIncEdges u v` is a subset of `H.incEdges v`. -/
lemma pairIncEdges_subset_incEdges_right (H : MultiHypergraph V E) (u v : V) :
    H.pairIncEdges u v ⊆ H.incEdges v := fun _ he ↦
  mem_incEdges_iff.mpr ⟨(mem_pairIncEdges_iff.mp he).1, (mem_pairIncEdges_iff.mp he).2.2⟩

/-- In `MultiHypergraph.empty`, every pair-incident edge set is empty. -/
@[simp, grind =] lemma empty_pairIncEdges (u v : V) :
    (empty : MultiHypergraph V E).pairIncEdges u v = ∅ := by
  ext e
  simp

/-- Under `[DecidableEq E]`, `H.pairIncEdges u v = H.incEdges u ∩ H.incEdges v`. -/
lemma pairIncEdges_eq_inter_incEdges [DecidableEq E] (H : MultiHypergraph V E) (u v : V) :
    H.pairIncEdges u v = H.incEdges u ∩ H.incEdges v := by
  ext e
  simp [and_left_comm, and_assoc]

/-- The *pair degree* (codegree / multiplicity) `d_H(u, v) = |E_H(u, v)|` of a vertex pair
`(u, v)`, counting hyperedges in `H` incident to both `u` and `v`. -/
noncomputable def pairDegree (H : MultiHypergraph V E) (u v : V) : ℕ :=
  #(H.pairIncEdges u v)

/-- Definitional unfolding of `H.pairDegree u v`. -/
lemma pairDegree_def (H : MultiHypergraph V E) (u v : V) :
    H.pairDegree u v = #(H.pairIncEdges u v) := rfl

/-- `H.pairDegree u v` is symmetric in `u` and `v`. -/
lemma pairDegree_comm (H : MultiHypergraph V E) (u v : V) :
    H.pairDegree u v = H.pairDegree v u := by
  rw [pairDegree_def, pairIncEdges_comm, pairDegree_def]

/-- On a repeated vertex `v`, `H.pairDegree v v` equals `H.degree v`. -/
@[simp, grind =] lemma pairDegree_self (H : MultiHypergraph V E) (v : V) :
    H.pairDegree v v = H.degree v := by
  rw [pairDegree_def, pairIncEdges_self, degree_def]

/-- If `u ∉ H.verts`, then `H.pairDegree u v = 0`. -/
lemma pairDegree_eq_zero_of_notMem_left {H : MultiHypergraph V E} {u v : V} (hu : u ∉ H.verts) :
    H.pairDegree u v = 0 := by
  rw [pairDegree_def, pairIncEdges_eq_empty_of_notMem_left hu, Finset.card_empty]

/-- If `v ∉ H.verts`, then `H.pairDegree u v = 0`. -/
lemma pairDegree_eq_zero_of_notMem_right {H : MultiHypergraph V E} {u v : V} (hv : v ∉ H.verts) :
    H.pairDegree u v = 0 := by
  rw [pairDegree_def, pairIncEdges_eq_empty_of_notMem_right hv, Finset.card_empty]

/-- Every vertex pair `(u, v)` has pair degree at most `H.degree u`. -/
lemma pairDegree_le_degree_left (H : MultiHypergraph V E) (u v : V) :
    H.pairDegree u v ≤ H.degree u := by
  rw [pairDegree_def, degree_def]
  exact Finset.card_le_card (H.pairIncEdges_subset_incEdges_left u v)

/-- Every vertex pair `(u, v)` has pair degree at most `H.degree v`. -/
lemma pairDegree_le_degree_right (H : MultiHypergraph V E) (u v : V) :
    H.pairDegree u v ≤ H.degree v := by
  rw [pairDegree_def, degree_def]
  exact Finset.card_le_card (H.pairIncEdges_subset_incEdges_right u v)

/-- In `MultiHypergraph.empty`, every pair degree is `0`. -/
@[simp, grind =] lemma empty_pairDegree (u v : V) :
    (empty : MultiHypergraph V E).pairDegree u v = 0 := by
  rw [pairDegree_def, empty_pairIncEdges, Finset.card_empty]

/-- Every pair degree in `H` is bounded above by `#H.edges`. -/
lemma pairDegree_le_card_edges (H : MultiHypergraph V E) (u v : V) :
    H.pairDegree u v ≤ #H.edges := by
  rw [pairDegree_def]
  exact Finset.card_le_card (H.pairIncEdges_subset_edges u v)

/-- `H.pairDegree u v` is positive iff some hyperedge of `H` contains both `u` and `v`. -/
lemma pairDegree_pos_iff {H : MultiHypergraph V E} {u v : V} :
    0 < H.pairDegree u v ↔ ∃ e ∈ H.edges, u ∈ H.inc e ∧ v ∈ H.inc e := by
  rw [pairDegree_def, Finset.card_pos]
  exact ⟨fun ⟨e, he⟩ ↦ ⟨e, mem_pairIncEdges_iff.mp he⟩,
    fun ⟨e, he⟩ ↦ ⟨e, mem_pairIncEdges_iff.mpr he⟩⟩

/-- In the transpose dual `H.dual`, the pair-incident edge set of `(e₁, e₂)` is the common
incidence finset `H.inc e₁ ∩ H.inc e₂`. -/
@[simp, grind =] theorem dual_pairIncEdges [DecidableEq V] (H : MultiHypergraph V E) (e₁ e₂ : E) :
    H.dual.pairIncEdges e₁ e₂ = H.inc e₁ ∩ H.inc e₂ := by
  ext v
  simp only [mem_pairIncEdges_iff, dual_edges, dual_inc, mem_incEdges_iff, Finset.mem_inter]
  refine ⟨fun ⟨_, ⟨_, hv₁⟩, ⟨_, hv₂⟩⟩ ↦ ⟨hv₁, hv₂⟩, fun ⟨hv₁, hv₂⟩ ↦ ?_⟩
  exact ⟨H.mem_verts_of_mem_inc hv₁, ⟨H.mem_edges_of_mem_inc hv₁, hv₁⟩,
    ⟨H.mem_edges_of_mem_inc hv₂, hv₂⟩⟩

/-- In the transpose dual `H.dual`, `H.dual.pairDegree e₁ e₂ = #(H.inc e₁ ∩ H.inc e₂)`. -/
@[simp, grind =] theorem dual_pairDegree [DecidableEq V] (H : MultiHypergraph V E) (e₁ e₂ : E) :
    H.dual.pairDegree e₁ e₂ = #(H.inc e₁ ∩ H.inc e₂) := by
  rw [pairDegree_def, dual_pairIncEdges]

/-- Two vertices `u, v : H.verts` are adjacent in the dual line graph `H.dual.lineGraph` iff
`u ≠ v` and `0 < H.pairDegree (u : V) (v : V)`. -/
theorem dual_lineGraph_adj_iff_pairDegree_pos {H : MultiHypergraph V E} {u v : H.verts} :
    H.dual.lineGraph.Adj u v ↔ u ≠ v ∧ 0 < H.pairDegree (u : V) (v : V) := by
  have hadj : H.dual.lineGraph.Adj u v ↔
      u ≠ v ∧ ∃ e : E, e ∈ H.dual.inc (u : V) ∧ e ∈ H.dual.inc (v : V) :=
    @lineGraph_adj_iff_exists E V H.dual u v
  rw [hadj, H.pairDegree_pos_iff]
  simp only [dual_inc, mem_incEdges_iff]
  exact and_congr Iff.rfl ⟨fun ⟨e, ⟨he, hu⟩, ⟨_, hv⟩⟩ ↦ ⟨e, he, hu, hv⟩,
    fun ⟨e, he, hu, hv⟩ ↦ ⟨e, ⟨he, hu⟩, ⟨he, hv⟩⟩⟩

/-- The *maximum pair degree* (multiplicity) `H.maxPairDegree` of `H`, defined as the supremum of
`H.pairDegree u v` over distinct vertices `(u, v) ∈ H.verts.offDiag` (`0` when `#H.verts ≤ 1`). -/
noncomputable def maxPairDegree (H : MultiHypergraph V E) : ℕ :=
  H.verts.offDiag.sup fun p ↦ H.pairDegree p.1 p.2

/-- Definitional unfolding of `H.maxPairDegree`. -/
lemma maxPairDegree_def (H : MultiHypergraph V E) :
    H.maxPairDegree = H.verts.offDiag.sup fun p ↦ H.pairDegree p.1 p.2 := rfl

/-- `MultiHypergraph.empty` has maximum pair degree `0`. -/
@[simp, grind =] lemma empty_maxPairDegree : (empty : MultiHypergraph V E).maxPairDegree = 0 := by
  rw [maxPairDegree_def, empty_verts, Finset.offDiag_empty, Finset.sup_empty]
  rfl

/-- For any two distinct ambient vertices `u ≠ v`, `H.pairDegree u v ≤ H.maxPairDegree`. -/
theorem pairDegree_le_maxPairDegree {H : MultiHypergraph V E} {u v : V} (huv : u ≠ v) :
    H.pairDegree u v ≤ H.maxPairDegree := by
  by_cases hu : u ∈ H.verts
  · by_cases hv : v ∈ H.verts
    · have hp : (u, v) ∈ H.verts.offDiag := Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩
      exact Finset.le_sup (f := fun p : V × V ↦ H.pairDegree p.1 p.2) hp
    · rw [pairDegree_eq_zero_of_notMem_right hv]
      exact Nat.zero_le _
  · rw [pairDegree_eq_zero_of_notMem_left hu]
    exact Nat.zero_le _

/-- Universal upper-bound characterization of `H.maxPairDegree ≤ p`. -/
theorem maxPairDegree_le_iff {H : MultiHypergraph V E} {p : ℕ} :
    H.maxPairDegree ≤ p ↔ ∀ u v : V, u ≠ v → H.pairDegree u v ≤ p := by
  refine ⟨fun h u v huv ↦ (pairDegree_le_maxPairDegree huv).trans h, fun h ↦ ?_⟩
  rw [maxPairDegree_def, Finset.sup_le_iff]
  rintro ⟨u, v⟩ hp
  exact h u v (Finset.mem_offDiag.mp hp).2.2

/-- If `H` has at most one vertex, then `H.maxPairDegree = 0`. -/
theorem maxPairDegree_eq_zero_of_card_verts_le_one {H : MultiHypergraph V E}
    (h : #H.verts ≤ 1) : H.maxPairDegree = 0 := by
  have hoff : H.verts.offDiag = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    rintro ⟨u, v⟩ hp
    rcases Finset.mem_offDiag.mp hp with ⟨hu, hv, huv⟩
    exact huv (Finset.card_le_one.mp h u hu v hv)
  rw [maxPairDegree_def, hoff, Finset.sup_empty]
  rfl

/-- Whenever `2 ≤ #H.verts`, some pair of distinct vertices in `H.verts` achieves
`H.maxPairDegree`. -/
theorem exists_pairDegree_eq_maxPairDegree {H : MultiHypergraph V E} (h : 2 ≤ #H.verts) :
    ∃ u ∈ H.verts, ∃ v ∈ H.verts, u ≠ v ∧ H.pairDegree u v = H.maxPairDegree := by
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h
  have hne : H.verts.offDiag.Nonempty := ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩⟩
  obtain ⟨⟨a, b⟩, hab, hsup⟩ :=
    Finset.exists_mem_eq_sup H.verts.offDiag hne fun p ↦ H.pairDegree p.1 p.2
  rcases Finset.mem_offDiag.mp hab with ⟨ha, hb, hab_ne⟩
  exact ⟨a, ha, b, hb, hab_ne, hsup.symm⟩

/-- A multi-hypergraph `H` is *linear* if every pair of distinct vertices lies in at most one
hyperedge (`H.maxPairDegree ≤ 1`). -/
def IsLinear (H : MultiHypergraph V E) : Prop := H.maxPairDegree ≤ 1

/-- Definitional unfolding of `H.IsLinear`. -/
lemma isLinear_def (H : MultiHypergraph V E) : H.IsLinear ↔ H.maxPairDegree ≤ 1 := Iff.rfl

/-- Pair-degree characterization of `H.IsLinear`: `H` is linear iff `H.pairDegree u v ≤ 1` for
all distinct `u ≠ v`. -/
theorem isLinear_iff {H : MultiHypergraph V E} :
    H.IsLinear ↔ ∀ u v : V, u ≠ v → H.pairDegree u v ≤ 1 :=
  maxPairDegree_le_iff

/-- `MultiHypergraph.empty` is linear. -/
@[simp] theorem isLinear_empty : (empty : MultiHypergraph V E).IsLinear := by
  simp [isLinear_def]

/-- Every multi-hypergraph with at most one vertex is linear. -/
theorem isLinear_of_card_verts_le_one {H : MultiHypergraph V E} (h : #H.verts ≤ 1) :
    H.IsLinear := by
  rw [isLinear_def, maxPairDegree_eq_zero_of_card_verts_le_one h]
  omega

/-- Edge-intersection characterization of linearity without decidable equality: `H` is linear iff
any two distinct active hyperedges share at most one vertex. -/
theorem isLinear_iff_no_two_shared_verts {H : MultiHypergraph V E} :
    H.IsLinear ↔
      ∀ e₁ ∈ H.edges, ∀ e₂ ∈ H.edges, e₁ ≠ e₂ →
        ∀ u ∈ H.inc e₁, ∀ v ∈ H.inc e₁, u ∈ H.inc e₂ → v ∈ H.inc e₂ → u = v := by
  rw [isLinear_iff]
  constructor
  · intro hlin e₁ he₁ e₂ he₂ hne u hu₁ v hv₁ hu₂ hv₂
    by_contra huv
    have he₁_mem : e₁ ∈ H.pairIncEdges u v := mem_pairIncEdges_iff.mpr ⟨he₁, hu₁, hv₁⟩
    have he₂_mem : e₂ ∈ H.pairIncEdges u v := mem_pairIncEdges_iff.mpr ⟨he₂, hu₂, hv₂⟩
    have h2 : 1 < H.pairDegree u v := by
      rw [pairDegree_def, Finset.one_lt_card]
      exact ⟨e₁, he₁_mem, e₂, he₂_mem, hne⟩
    have h1 := hlin u v huv
    omega
  · intro hshared u v huv
    by_contra hlt
    have h2 : 1 < #(H.pairIncEdges u v) := by
      rw [← pairDegree_def]
      omega
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp h2
    rcases mem_pairIncEdges_iff.mp he₁ with ⟨he₁E, hu₁, hv₁⟩
    rcases mem_pairIncEdges_iff.mp he₂ with ⟨he₂E, hu₂, hv₂⟩
    exact huv (hshared e₁ he₁E e₂ he₂E hne u hu₁ v hv₁ hu₂ hv₂)

/-- Under `[DecidableEq V]`, `H` is linear iff any two distinct hyperedges intersect in at most one
vertex. -/
theorem isLinear_iff_card_inter_le_one [DecidableEq V] {H : MultiHypergraph V E} :
    H.IsLinear ↔ ∀ e₁ ∈ H.edges, ∀ e₂ ∈ H.edges, e₁ ≠ e₂ → #(H.inc e₁ ∩ H.inc e₂) ≤ 1 := by
  rw [isLinear_iff_no_two_shared_verts]
  refine ⟨fun h e₁ he₁ e₂ he₂ hne ↦ Finset.card_le_one.mpr ?_,
    fun h e₁ he₁ e₂ he₂ hne u hu₁ v hv₁ hu₂ hv₂ ↦ Finset.card_le_one.mp (h e₁ he₁ e₂ he₂ hne) u
      (Finset.mem_inter.mpr ⟨hu₁, hu₂⟩) v (Finset.mem_inter.mpr ⟨hv₁, hv₂⟩)⟩
  intro u hu v hv
  exact h e₁ he₁ e₂ he₂ hne u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1
    (Finset.mem_inter.mp hu).2 (Finset.mem_inter.mp hv).2

private lemma isLinear_dual_of_isLinear {H : MultiHypergraph V E} (h : H.IsLinear) :
    H.dual.IsLinear := by
  rw [isLinear_iff_no_two_shared_verts] at h ⊢
  intro u _ v _ huv e₁ he₁u e₂ he₂u he₁v he₂v
  simp only [dual_inc, mem_incEdges_iff] at he₁u he₂u he₁v he₂v
  by_contra hene
  exact huv (h e₁ he₁u.1 e₂ he₂u.1 hene u he₁u.2 v he₁v.2 he₂u.2 he₂v.2)

/-- Linearity is self-dual under transpose duality: `H.dual.IsLinear ↔ H.IsLinear`. -/
@[simp, grind =] theorem isLinear_dual_iff (H : MultiHypergraph V E) :
    H.dual.IsLinear ↔ H.IsLinear :=
  ⟨fun h ↦ H.dual_dual ▸ isLinear_dual_of_isLinear h, isLinear_dual_of_isLinear⟩

/-- Pair-incident edge sets are monotone under subhypergraph inclusion. -/
theorem IsSubhypergraph.pairIncEdges_subset {H' H : MultiHypergraph V E}
    (h : H'.IsSubhypergraph H) (u v : V) : H'.pairIncEdges u v ⊆ H.pairIncEdges u v :=
  fun _ he ↦ mem_pairIncEdges_iff.mpr ⟨h.2.1 (mem_pairIncEdges_iff.mp he).1,
    h.2.2 (mem_pairIncEdges_iff.mp he).1 ▸ (mem_pairIncEdges_iff.mp he).2⟩

/-- Pair degrees are monotone under subhypergraph inclusion. -/
theorem IsSubhypergraph.pairDegree_le {H' H : MultiHypergraph V E}
    (h : H'.IsSubhypergraph H) (u v : V) : H'.pairDegree u v ≤ H.pairDegree u v :=
  Finset.card_le_card (h.pairIncEdges_subset u v)

/-- Maximum pair degree is monotone under subhypergraph inclusion. -/
theorem IsSubhypergraph.maxPairDegree_le {H' H : MultiHypergraph V E}
    (h : H'.IsSubhypergraph H) : H'.maxPairDegree ≤ H.maxPairDegree :=
  maxPairDegree_le_iff.mpr fun _ _ huv ↦
    (h.pairDegree_le _ _).trans (pairDegree_le_maxPairDegree huv)

/-- Every subhypergraph of a linear multi-hypergraph is linear. -/
theorem IsSubhypergraph.isLinear {H' H : MultiHypergraph V E}
    (h : H'.IsSubhypergraph H) (hlin : H.IsLinear) : H'.IsLinear :=
  h.maxPairDegree_le.trans hlin

/-- Relabelling `H` by `(eV, eE)` maps `H.pairIncEdges u v` via `eE`. -/
theorem mapEquiv_pairIncEdges (H : MultiHypergraph V E) (eV : V ≃ V') (eE : E ≃ E')
    (u v : V) :
    (H.mapEquiv eV eE).pairIncEdges (eV u) (eV v) =
      (H.pairIncEdges u v).map eE.toEmbedding := by
  ext e'
  simp only [mem_pairIncEdges_iff, Finset.mem_map, Equiv.toEmbedding_apply,
    mem_mapEquiv_edges_iff, mem_mapEquiv_inc_iff, Equiv.symm_apply_apply]
  exact ⟨fun ⟨he', hu, hv⟩ ↦ ⟨eE.symm e', ⟨he', hu, hv⟩, eE.apply_symm_apply e'⟩,
    fun ⟨e, ⟨he, hu, hv⟩, hee'⟩ ↦ by simpa [← hee'] using ⟨he, hu, hv⟩⟩

/-- Relabelling `H` by `(eV, eE)` preserves all pair degrees. -/
@[simp] theorem mapEquiv_pairDegree (H : MultiHypergraph V E) (eV : V ≃ V') (eE : E ≃ E')
    (u v : V) :
    (H.mapEquiv eV eE).pairDegree (eV u) (eV v) = H.pairDegree u v := by
  rw [pairDegree_def, mapEquiv_pairIncEdges, Finset.card_map, pairDegree_def]

/-- Relabelling `H` by `(eV, eE)` preserves `maxPairDegree`. -/
@[simp] theorem mapEquiv_maxPairDegree (H : MultiHypergraph V E) (eV : V ≃ V') (eE : E ≃ E') :
    (H.mapEquiv eV eE).maxPairDegree = H.maxPairDegree := by
  refine le_antisymm ?_ ?_
  · rw [maxPairDegree_le_iff]
    intro u' v' huv'
    have hne : eV.symm u' ≠ eV.symm v' := fun h ↦ huv' (eV.symm.injective h)
    have hle := pairDegree_le_maxPairDegree (H := H) hne
    rwa [← H.mapEquiv_pairDegree eV eE, eV.apply_symm_apply, eV.apply_symm_apply] at hle
  · rw [maxPairDegree_le_iff]
    intro u v huv
    rw [← H.mapEquiv_pairDegree eV eE u v]
    exact pairDegree_le_maxPairDegree (eV.injective.ne huv)

/-- Relabelling `H` by `(eV, eE)` preserves linearity. -/
@[simp] theorem mapEquiv_isLinear_iff (H : MultiHypergraph V E) (eV : V ≃ V') (eE : E ≃ E') :
    (H.mapEquiv eV eE).IsLinear ↔ H.IsLinear := by
  simp [isLinear_def]

/-- **Pair-degree handshaking around a vertex.** Summing `H.pairDegree u v` over `v ∈ H.verts`
equals the sum of hyperedge cardinalities `#(H.inc e)` over `e ∈ H.incEdges u`. -/
theorem sum_pairDegree_eq_sum_card_inc (H : MultiHypergraph V E) (u : V) :
    ∑ v ∈ H.verts, H.pairDegree u v = ∑ e ∈ H.incEdges u, #(H.inc e) := by
  classical
  have hterm : ∀ v : V,
      H.pairDegree u v = ∑ e ∈ H.incEdges u, if v ∈ H.inc e then (1 : ℕ) else 0 := fun v ↦ by
    rw [pairDegree_def, ← Finset.card_filter]
    congr 1
    ext e
    simp only [mem_pairIncEdges_iff, Finset.mem_filter, mem_incEdges_iff]
    tauto
  calc
    ∑ v ∈ H.verts, H.pairDegree u v
      = ∑ v ∈ H.verts, ∑ e ∈ H.incEdges u, if v ∈ H.inc e then (1 : ℕ) else 0 :=
          Finset.sum_congr rfl fun v _ ↦ hterm v
    _ = ∑ e ∈ H.incEdges u, ∑ v ∈ H.verts, if v ∈ H.inc e then (1 : ℕ) else 0 :=
          Finset.sum_comm
    _ = ∑ e ∈ H.incEdges u, #(H.inc e) := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          rw [← Finset.card_filter]
          congr 1
          ext v
          simp only [Finset.mem_filter]
          exact ⟨fun hv ↦ hv.2, fun hv ↦ ⟨H.inc_subset_verts (mem_incEdges_iff.mp he).1 hv, hv⟩⟩

/-- In a `k`-uniform multi-hypergraph `H`, summing `H.pairDegree u v` over `v ∈ H.verts` equals
`k * H.degree u`. -/
theorem IsUniform.sum_pairDegree_eq_mul_degree {H : MultiHypergraph V E} {k : ℕ}
    (hu : H.IsUniform k) (u : V) :
    ∑ v ∈ H.verts, H.pairDegree u v = k * H.degree u := by
  rw [sum_pairDegree_eq_sum_card_inc]
  have hcongr : ∀ e ∈ H.incEdges u, #(H.inc e) = k :=
    fun e he ↦ hu e (mem_incEdges_iff.mp he).1
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, degree_def, mul_comm]

/-- In a `k`-uniform (`1 ≤ k`) linear multi-hypergraph `H` with nonempty vertex set
`H.verts.Nonempty`, every vertex `u` satisfies `(k - 1) * H.degree u ≤ #H.verts - 1`. -/
theorem IsLinear.sub_one_mul_degree_le_card_verts_sub_one {H : MultiHypergraph V E} {k : ℕ}
    (hlin : H.IsLinear) (hunif : H.IsUniform k) (hk : 1 ≤ k) (hverts : H.verts.Nonempty)
    (u : V) :
    (k - 1) * H.degree u ≤ #H.verts - 1 := by
  classical
  by_cases hu : u ∈ H.verts
  · have hsum := hunif.sum_pairDegree_eq_mul_degree u
    rw [← Finset.add_sum_erase _ _ hu, pairDegree_self] at hsum
    have hle : ∑ v ∈ H.verts.erase u, H.pairDegree u v ≤ #(H.verts.erase u) := by
      calc
        ∑ v ∈ H.verts.erase u, H.pairDegree u v
          ≤ ∑ _v ∈ H.verts.erase u, 1 := Finset.sum_le_sum fun v hv ↦
              isLinear_iff.mp hlin u v (Finset.ne_of_mem_erase hv).symm
        _ = #(H.verts.erase u) := by simp
    rw [Finset.card_erase_of_mem hu] at hle
    have hmul : k * H.degree u = (k - 1) * H.degree u + H.degree u := by
      have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
      calc
        k * H.degree u = ((k - 1) + 1) * H.degree u := by rw [← hk1]
        _ = (k - 1) * H.degree u + H.degree u := by rw [Nat.add_mul, one_mul]
    rw [hmul] at hsum
    omega
  · rw [degree_eq_zero_of_notMem hu, mul_zero]
    exact Nat.le_sub_one_of_lt (Finset.card_pos.mpr hverts)

end PairDegreeAndLinearity

/-! ### Concrete finite `[Nontrivial]` witnesses -/

section Witnesses

private lemma pairDegree_eq_card_of_pairIncEdges_eq {V : Type*} {H : MultiHypergraph V (Fin 3)}
    {u v : V} {S : Finset (Fin 3)}
    (hS : ∀ e : Fin 3, (e ∈ H.edges ∧ u ∈ H.inc e ∧ v ∈ H.inc e) ↔ e ∈ S) :
    H.pairDegree u v = #S := by
  have hpair : H.pairIncEdges u v = S := Finset.ext fun e ↦ mem_pairIncEdges_iff.trans (hS e)
  rw [pairDegree_def, hpair]

/-- `parallelTriangleWitness` has maximum pair degree `2`, attained by parallel edges `0, 1`
incident to the distinct vertices `0` and `1`. -/
theorem parallelTriangleWitness_maxPairDegree : parallelTriangleWitness.maxPairDegree = 2 := by
  have h01 : parallelTriangleWitness.pairDegree 0 1 = 2 :=
    pairDegree_eq_card_of_pairIncEdges_eq (S := {0, 1}) fun e ↦ by fin_cases e <;> decide
  have h02 : parallelTriangleWitness.pairDegree 0 2 = 0 :=
    pairDegree_eq_card_of_pairIncEdges_eq (S := ∅) fun e ↦ by fin_cases e <;> decide
  have h12 : parallelTriangleWitness.pairDegree 1 2 = 1 :=
    pairDegree_eq_card_of_pairIncEdges_eq (S := {2}) fun e ↦ by fin_cases e <;> decide
  have h02le : parallelTriangleWitness.pairDegree 0 2 ≤ 2 := by omega
  have h12le : parallelTriangleWitness.pairDegree 1 2 ≤ 2 := by omega
  refine le_antisymm (maxPairDegree_le_iff.mpr fun u v huv ↦ ?_)
    (h01 ▸ pairDegree_le_maxPairDegree (by decide))
  fin_cases u <;> fin_cases v <;> dsimp only <;>
    first
    | exact False.elim (huv rfl)
    | exact h01.le
    | exact h02le
    | exact h12le
    | (rw [pairDegree_comm]; first | exact h01.le | exact h02le | exact h12le)

/-- `regularCycleWitness` has maximum pair degree `1`. -/
theorem regularCycleWitness_maxPairDegree : regularCycleWitness.maxPairDegree = 1 := by
  have h01 : regularCycleWitness.pairDegree 0 1 = 1 :=
    pairDegree_eq_card_of_pairIncEdges_eq (S := {0}) fun e ↦ by fin_cases e <;> decide
  have h12 : regularCycleWitness.pairDegree 1 2 = 1 :=
    pairDegree_eq_card_of_pairIncEdges_eq (S := {1}) fun e ↦ by fin_cases e <;> decide
  have h02 : regularCycleWitness.pairDegree 0 2 = 1 :=
    pairDegree_eq_card_of_pairIncEdges_eq (S := {2}) fun e ↦ by fin_cases e <;> decide
  refine le_antisymm (maxPairDegree_le_iff.mpr fun u v huv ↦ ?_)
    (h01 ▸ pairDegree_le_maxPairDegree (by decide))
  fin_cases u <;> fin_cases v <;> dsimp only <;>
    first
    | exact False.elim (huv rfl)
    | exact h01.le
    | exact h02.le
    | exact h12.le
    | (rw [pairDegree_comm]; first | exact h01.le | exact h02.le | exact h12.le)

/-- `regularCycleWitness` is a linear multi-hypergraph. -/
theorem regularCycleWitness_isLinear : regularCycleWitness.IsLinear := by
  rw [isLinear_def, regularCycleWitness_maxPairDegree]

/-- `parallelTriangleWitness` is not linear because parallel edges `0 ≠ 1` both contain `0` and
`1`. -/
theorem not_parallelTriangleWitness_isLinear : ¬ parallelTriangleWitness.IsLinear := by
  rw [isLinear_def, parallelTriangleWitness_maxPairDegree]
  omega

/-- Explicit isomorphism between `parallelTriangleWitness.lineGraph` and the complete graph `K_3`
on `Fin 3`, coming from the vertex star `parallelTriangleWitness.incEdges 1`. -/
def parallelTriangleWitnessLineGraphIsoTop :
    parallelTriangleWitness.lineGraph ≃g (⊤ : SimpleGraph (Fin 3)) where
  toFun := Subtype.val
  invFun e := ⟨e, Finset.mem_univ e⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {e₁ e₂} := by
    have hclique := isClique_incEdges_coe parallelTriangleWitness 1
    have h1 : ∀ i : Fin 3, (1 : Fin 3) ∈ parallelTriangleWitness.inc i := fun i ↦ by
      fin_cases i <;> decide
    have hmem : ∀ e : parallelTriangleWitness.edges,
        (e : Fin 3) ∈ parallelTriangleWitness.incEdges 1 := fun e ↦
      mem_incEdges_iff.mpr ⟨e.property, h1 e.val⟩
    constructor
    · intro hadj
      have hne : e₁ ≠ e₂ := fun h ↦ hadj (congrArg Subtype.val h)
      exact hclique (hmem e₁) (hmem e₂) hne
    · intro hadj
      exact Subtype.coe_ne_coe.mpr hadj.ne

/-- `parallelTriangleWitness.lineGraph` is isomorphic to the complete graph on `Fin 3`. -/
theorem nonempty_parallelTriangleWitness_lineGraph_iso_top :
    Nonempty (parallelTriangleWitness.lineGraph ≃g (⊤ : SimpleGraph (Fin 3))) :=
  ⟨parallelTriangleWitnessLineGraphIsoTop⟩

/-- Explicit isomorphism between `regularCycleWitness.lineGraph` and the complete graph `K_3` on
`Fin 3`, showing together with `parallelTriangleWitnessLineGraphIsoTop` that the line graph alone
does not distinguish linear from non-linear multi-hypergraphs. -/
def regularCycleWitnessLineGraphIsoTop :
    regularCycleWitness.lineGraph ≃g (⊤ : SimpleGraph (Fin 3)) where
  toFun := Subtype.val
  invFun e := ⟨e, Finset.mem_univ e⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {e₁ e₂} := by
    have hex : ∀ i j : Fin 3, i ≠ j →
        ∃ v : Fin 3, v ∈ regularCycleWitness.inc i ∧ v ∈ regularCycleWitness.inc j := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only
      · exact False.elim (hij rfl)
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact False.elim (hij rfl)
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
      · exact False.elim (hij rfl)
    constructor
    · intro hadj
      have hne : e₁ ≠ e₂ := fun h ↦ hadj (congrArg Subtype.val h)
      exact lineGraph_adj_iff_exists.mpr ⟨hne, hex e₁.val e₂.val (Subtype.coe_ne_coe.mpr hne)⟩
    · intro hadj
      exact Subtype.coe_ne_coe.mpr hadj.ne

end Witnesses

end

end MultiHypergraph
