/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments

/-!
# Cycle Vertex Sets and Sachs Elementary Subgraphs

This module develops vertex sets of unoriented simple cycles (`SimpleGraph.SimpleCycle.verts`)
and `k`-vertex Sachs (elementary) subgraphs (`SimpleGraph.IsSachsSubgraphPair`,
`SimpleGraph.SachsSubgraph`) of a simple graph `G`, including component counts, empty/odd-vertex
classifications, bipartite vanishing, and the bijection
`SimpleGraph.sachsSubgraphsEquivCyclesOfLength` at the minimum odd cycle length.

## Main declarations

* `SimpleGraph.SimpleCycle.verts`, `SimpleGraph.SimpleCycle.verts_def`,
  `SimpleGraph.SimpleCycle.mem_verts_iff`, `SimpleGraph.SimpleCycle.mem_verts_ofWalk_iff`,
  `SimpleGraph.SimpleCycle.verts_ofWalk`, `SimpleGraph.SimpleCycle.card_verts_eq_length`,
  `SimpleGraph.SimpleCycle.verts_nonempty`, `SimpleGraph.SimpleCycle.three_le_card_verts`.
* `SimpleGraph.IsSachsSubgraphPair`, `SimpleGraph.isSachsSubgraphPair_def`,
  `SimpleGraph.isSachsSubgraphPair_iff`, `SimpleGraph.IsSachsSubgraphPair.card_verts_union_eq`,
  `SimpleGraph.isSachsSubgraphPair_iff_card_union`.
* `SimpleGraph.SachsSubgraph`, `SimpleGraph.SachsSubgraph.ext`,
  `SimpleGraph.SachsSubgraph.isSachsSubgraphPair`, `SimpleGraph.SachsSubgraph.ofPair`,
  `SimpleGraph.SachsSubgraph.verts`, `SimpleGraph.SachsSubgraph.componentCount`,
  `SimpleGraph.SachsSubgraph.cycleComponentCount`, `SimpleGraph.SachsSubgraph.empty`,
  `SimpleGraph.SachsSubgraph.ofEdge`, `SimpleGraph.SachsSubgraph.ofCycleOfLength`,
  `SimpleGraph.SachsSubgraph.ofCycle`.
* `SimpleGraph.sachsSubgraphs`, `SimpleGraph.sachsSubgraphs_zero`,
  `SimpleGraph.sachsSubgraphs_one`, `SimpleGraph.SachsSubgraph.exists_odd_cycle_of_odd`,
  `SimpleGraph.sachsSubgraphs_eq_empty_of_isBipartite_of_odd`,
  `SimpleGraph.sachsSubgraphsEquivCyclesOfLength`,
  `SimpleGraph.card_sachsSubgraphs_eq_cycleCount_of_min_odd`.

## References

* H. Sachs, *Beziehungen zwischen den in einem Graphen enthaltenen Kreisen und seinem
  charakteristischen Polynom*, Publ. Math. Debrecen **11** (1964), 119–134.
* D. M. Cvetković, M. Doob, and H. Sachs, *Spectra of Graphs: Theory and Applications*,
  Academic Press, 1980.
* R. B. Bapat, *Graphs and Matrices*, 2nd ed., Universitext, Springer, 2014.
* Michal Jablonowski, *Squarefree Matrix Formulas for the CWR Invariant of Alternating Knots and
  Links*, arXiv:2608.06372 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Vertex Sets of Unoriented Simple Cycles -/

section CycleVerts

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- The finite set of vertices visited by an unoriented simple cycle `γ`. -/
def SimpleCycle.verts (γ : SimpleCycle G) : Finset V :=
  γ.edges.biUnion Sym2.toFinset

/-- Definitional unfolding of `SimpleGraph.SimpleCycle.verts`. -/
theorem SimpleCycle.verts_def (γ : SimpleCycle G) :
    γ.verts = γ.edges.biUnion Sym2.toFinset := by
  rfl

/-- Membership characterization for `SimpleGraph.SimpleCycle.verts`. -/
@[simp, grind =]
theorem SimpleCycle.mem_verts_iff {γ : SimpleCycle G} {v : V} :
    v ∈ γ.verts ↔ ∃ e ∈ γ.edges, v ∈ e := by
  simp [SimpleCycle.verts_def]

/-- A vertex lies in `(SimpleCycle.ofWalk c hc).verts` iff it lies in `c.support`. -/
theorem SimpleCycle.mem_verts_ofWalk_iff {u : V} (c : G.Walk u u) (hc : c.IsCycle) {v : V} :
    v ∈ (SimpleCycle.ofWalk c hc).verts ↔ v ∈ c.support := by
  rw [SimpleCycle.mem_verts_iff]
  simp only [SimpleCycle.mem_edges_ofWalk_iff]
  exact (Walk.mem_support_iff_exists_mem_edges_of_not_nil hc.not_nil).symm

/-- For any closed cycle walk `c : G.Walk u u`, `(SimpleCycle.ofWalk c hc).verts` equals
`c.support.tail.toFinset`. -/
theorem SimpleCycle.verts_ofWalk {u : V} (c : G.Walk u u) (hc : c.IsCycle) :
    (SimpleCycle.ofWalk c hc).verts = c.support.tail.toFinset := by
  ext v
  rw [SimpleCycle.mem_verts_ofWalk_iff, List.mem_toFinset]
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | @cons _ w _ h q =>
    rw [Walk.support_cons, List.tail_cons, List.mem_cons]
    exact ⟨fun hv ↦ hv.elim (fun hvu ↦ hvu ▸ q.end_mem_support) id, Or.inr⟩

/-- Every unoriented simple cycle has as many vertices as its length. -/
@[simp, grind =]
theorem SimpleCycle.card_verts_eq_length (γ : SimpleCycle G) : #γ.verts = γ.length := by
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rw [SimpleCycle.verts_ofWalk, List.toFinset_card_of_nodup hc.support_nodup,
    List.length_tail, c.length_support, Nat.add_sub_cancel, SimpleCycle.length_ofWalk]

/-- The vertex set of any unoriented simple cycle is nonempty. -/
theorem SimpleCycle.verts_nonempty (γ : SimpleCycle G) : γ.verts.Nonempty :=
  Finset.card_pos.mp (by rw [γ.card_verts_eq_length]; have := γ.three_le_length; omega)

/-- Every unoriented simple cycle covers at least `3` vertices. -/
theorem SimpleCycle.three_le_card_verts (γ : SimpleCycle G) : 3 ≤ #γ.verts :=
  γ.card_verts_eq_length ▸ γ.three_le_length

end CycleVerts

/-! ### 2. Sachs (Elementary) Subgraphs -/

section SachsSubgraphs

variable {V : Type*}

/-- Predicate characterizing when `(M, C)` is a `k`-vertex Sachs (elementary) subgraph of `G`:
every `e ∈ M` lies in `G.edgeSet`, the edge endpoint sets `{e.toFinset | e ∈ M}` and cycle
vertex sets `{γ.verts | γ ∈ C}` are pairwise disjoint across both families, and the total number
of covered vertices `2 * #M + ∑ γ ∈ C, γ.length` equals `k`. -/
def IsSachsSubgraphPair [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (M : Finset (Sym2 V)) (C : Finset (SimpleCycle G)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
    (∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset) ∧
    (∀ ⦃γ₁⦄, γ₁ ∈ C → ∀ ⦃γ₂⦄, γ₂ ∈ C → γ₁ ≠ γ₂ → Disjoint γ₁.verts γ₂.verts) ∧
    (∀ ⦃e⦄, e ∈ M → ∀ ⦃γ⦄, γ ∈ C → Disjoint e.toFinset γ.verts) ∧
    2 * #M + ∑ γ ∈ C, γ.length = k

/-- Definitional unfolding of `SimpleGraph.IsSachsSubgraphPair`. -/
theorem isSachsSubgraphPair_def [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (M : Finset (Sym2 V)) (C : Finset (SimpleCycle G)) :
    G.IsSachsSubgraphPair k M C =
      ((∀ e ∈ M, e ∈ G.edgeSet) ∧
        (∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset) ∧
        (∀ ⦃γ₁⦄, γ₁ ∈ C → ∀ ⦃γ₂⦄, γ₂ ∈ C → γ₁ ≠ γ₂ → Disjoint γ₁.verts γ₂.verts) ∧
        (∀ ⦃e⦄, e ∈ M → ∀ ⦃γ⦄, γ ∈ C → Disjoint e.toFinset γ.verts) ∧
        2 * #M + ∑ γ ∈ C, γ.length = k) := by
  rfl

/-- Characterization of `SimpleGraph.IsSachsSubgraphPair`. -/
@[simp, grind =]
theorem isSachsSubgraphPair_iff [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {M : Finset (Sym2 V)} {C : Finset (SimpleCycle G)} :
    G.IsSachsSubgraphPair k M C ↔
      (∀ e ∈ M, e ∈ G.edgeSet) ∧
        (∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset) ∧
        (∀ ⦃γ₁⦄, γ₁ ∈ C → ∀ ⦃γ₂⦄, γ₂ ∈ C → γ₁ ≠ γ₂ → Disjoint γ₁.verts γ₂.verts) ∧
        (∀ ⦃e⦄, e ∈ M → ∀ ⦃γ⦄, γ ∈ C → Disjoint e.toFinset γ.verts) ∧
        2 * #M + ∑ γ ∈ C, γ.length = k := by
  exact Iff.rfl

private lemma card_union_biUnion_eq_of_disjoint [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} {C : Finset (SimpleCycle G)}
    (h1 : ∀ e ∈ M, e ∈ G.edgeSet)
    (h2 : ∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset)
    (h3 : ∀ ⦃γ₁⦄, γ₁ ∈ C → ∀ ⦃γ₂⦄, γ₂ ∈ C → γ₁ ≠ γ₂ → Disjoint γ₁.verts γ₂.verts)
    (h4 : ∀ ⦃e⦄, e ∈ M → ∀ ⦃γ⦄, γ ∈ C → Disjoint e.toFinset γ.verts) :
    #(M.biUnion Sym2.toFinset ∪ C.biUnion SimpleCycle.verts) =
      2 * #M + ∑ γ ∈ C, γ.length := by
  have hdisjMC : Disjoint (M.biUnion Sym2.toFinset) (C.biUnion SimpleCycle.verts) :=
    (Finset.disjoint_biUnion_left _ _ _).mpr fun e he ↦
      (Finset.disjoint_biUnion_right _ _ _).mpr fun γ hγ ↦ h4 he hγ
  have hpdM : (M : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset :=
    fun _ he₁ _ he₂ hne ↦ h2 he₁ he₂ hne
  have hpdC : (C : Set (SimpleCycle G)).PairwiseDisjoint SimpleCycle.verts :=
    fun _ hγ₁ _ hγ₂ hne ↦ h3 hγ₁ hγ₂ hne
  have hM2 : ∑ e ∈ M, #e.toFinset = 2 * #M := by
    rw [Finset.sum_congr rfl fun e he ↦
        Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (h1 e he)),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hCL : ∑ γ ∈ C, #γ.verts = ∑ γ ∈ C, γ.length :=
    Finset.sum_congr rfl fun γ _ ↦ γ.card_verts_eq_length
  rw [Finset.card_union_of_disjoint hdisjMC, Finset.card_biUnion hpdM, Finset.card_biUnion hpdC,
    hM2, hCL]

/-- Under `SimpleGraph.IsSachsSubgraphPair`, the covered vertex union has cardinality `k`. -/
theorem IsSachsSubgraphPair.card_verts_union_eq [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {M : Finset (Sym2 V)} {C : Finset (SimpleCycle G)} (h : G.IsSachsSubgraphPair k M C) :
    #(M.biUnion Sym2.toFinset ∪ C.biUnion SimpleCycle.verts) = k :=
  (card_union_biUnion_eq_of_disjoint h.1 h.2.1 h.2.2.1 h.2.2.2.1).trans h.2.2.2.2

/-- Equivalent characterization of `SimpleGraph.IsSachsSubgraphPair` using the cardinality of the
covered vertex union. -/
theorem isSachsSubgraphPair_iff_card_union [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {M : Finset (Sym2 V)} {C : Finset (SimpleCycle G)} :
    G.IsSachsSubgraphPair k M C ↔
      (∀ e ∈ M, e ∈ G.edgeSet) ∧
        (∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset) ∧
        (∀ ⦃γ₁⦄, γ₁ ∈ C → ∀ ⦃γ₂⦄, γ₂ ∈ C → γ₁ ≠ γ₂ → Disjoint γ₁.verts γ₂.verts) ∧
        (∀ ⦃e⦄, e ∈ M → ∀ ⦃γ⦄, γ ∈ C → Disjoint e.toFinset γ.verts) ∧
        #(M.biUnion Sym2.toFinset ∪ C.biUnion SimpleCycle.verts) = k := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.card_verts_union_eq⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦
      ⟨h1, h2, h3, h4, (card_union_biUnion_eq_of_disjoint h1 h2 h3 h4).symm.trans h5⟩⟩

/-- A `k`-vertex Sachs (elementary) subgraph of `G`, consisting of pairwise vertex-disjoint
isolated edges `edges` and unoriented simple cycles `cycles` covering `k` vertices in total. -/
structure SachsSubgraph [DecidableEq V] (G : SimpleGraph V) (k : ℕ) where
  /-- The isolated edge (`K₂`) components of the Sachs subgraph. -/
  edges : Finset (Sym2 V)
  /-- The simple cycle (`C_m`, `m ≥ 3`) components of the Sachs subgraph. -/
  cycles : Finset (SimpleCycle G)
  /-- Every isolated edge belongs to `G.edgeSet`. -/
  mem_edgeSet : ∀ ⦃e⦄, e ∈ edges → e ∈ G.edgeSet
  /-- Distinct isolated edges are vertex-disjoint. -/
  disjoint_edges :
    ∀ ⦃e₁⦄, e₁ ∈ edges → ∀ ⦃e₂⦄, e₂ ∈ edges → e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset
  /-- Distinct simple cycles are vertex-disjoint. -/
  disjoint_cycles :
    ∀ ⦃γ₁⦄, γ₁ ∈ cycles → ∀ ⦃γ₂⦄, γ₂ ∈ cycles → γ₁ ≠ γ₂ → Disjoint γ₁.verts γ₂.verts
  /-- Every isolated edge is vertex-disjoint from every simple cycle. -/
  disjoint_edges_cycles :
    ∀ ⦃e⦄, e ∈ edges → ∀ ⦃γ⦄, γ ∈ cycles → Disjoint e.toFinset γ.verts
  /-- The total number of covered vertices equals `k`. -/
  card_verts_eq : 2 * #edges + ∑ γ ∈ cycles, γ.length = k

namespace SachsSubgraph

variable [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

/-- Extensionality for `SimpleGraph.SachsSubgraph`: equality is determined by `edges` and
`cycles`. -/
@[ext]
theorem ext {H₁ H₂ : SachsSubgraph G k} (he : H₁.edges = H₂.edges)
    (hc : H₁.cycles = H₂.cycles) : H₁ = H₂ := by
  cases H₁; cases H₂; congr

/-- Every `SachsSubgraph G k` satisfies `IsSachsSubgraphPair G k`. -/
theorem isSachsSubgraphPair (H : SachsSubgraph G k) :
    G.IsSachsSubgraphPair k H.edges H.cycles :=
  ⟨H.mem_edgeSet, H.disjoint_edges, H.disjoint_cycles, H.disjoint_edges_cycles, H.card_verts_eq⟩

/-- Construct a `SachsSubgraph G k` from a pair `(M, C)` satisfying `IsSachsSubgraphPair`. -/
def ofPair {M : Finset (Sym2 V)} {C : Finset (SimpleCycle G)}
    (h : G.IsSachsSubgraphPair k M C) : SachsSubgraph G k where
  edges := M
  cycles := C
  mem_edgeSet _ he := h.1 _ he
  disjoint_edges _ h1 _ h2 hne := h.2.1 h1 h2 hne
  disjoint_cycles _ h1 _ h2 hne := h.2.2.1 h1 h2 hne
  disjoint_edges_cycles _ he _ hγ := h.2.2.2.1 he hγ
  card_verts_eq := h.2.2.2.2

/-- The vertex finset covered by a Sachs subgraph. -/
def verts (H : SachsSubgraph G k) : Finset V :=
  H.edges.biUnion Sym2.toFinset ∪ H.cycles.biUnion SimpleCycle.verts

/-- Definitional unfolding of `SimpleGraph.SachsSubgraph.verts`. -/
theorem verts_def (H : SachsSubgraph G k) :
    H.verts = H.edges.biUnion Sym2.toFinset ∪ H.cycles.biUnion SimpleCycle.verts := by
  rfl

/-- The vertex set of `H : SachsSubgraph G k` has cardinality `k`. -/
@[simp]
theorem card_verts (H : SachsSubgraph G k) : #H.verts = k :=
  H.isSachsSubgraphPair.card_verts_union_eq

/-- The number of covered vertices `k` does not exceed `Fintype.card V`. -/
theorem card_le [Fintype V] (H : SachsSubgraph G k) : k ≤ Fintype.card V :=
  H.card_verts ▸ Finset.card_le_univ _

/-- Total number of connected components `w(H) = #H.edges + #H.cycles` of a Sachs subgraph. -/
def componentCount (H : SachsSubgraph G k) : ℕ :=
  #H.edges + #H.cycles

/-- Definitional unfolding of `SimpleGraph.SachsSubgraph.componentCount`. -/
theorem componentCount_def (H : SachsSubgraph G k) :
    H.componentCount = #H.edges + #H.cycles := by
  rfl

/-- Number of cycle components `c(H) = #H.cycles` of a Sachs subgraph. -/
def cycleComponentCount (H : SachsSubgraph G k) : ℕ :=
  #H.cycles

/-- Definitional unfolding of `SimpleGraph.SachsSubgraph.cycleComponentCount`. -/
theorem cycleComponentCount_def (H : SachsSubgraph G k) :
    H.cycleComponentCount = #H.cycles := by
  rfl

/-- The empty `0`-vertex Sachs subgraph of `G`. -/
def empty (G : SimpleGraph V) : SachsSubgraph G 0 where
  edges := ∅
  cycles := ∅
  mem_edgeSet _ h := (Finset.notMem_empty _ h).elim
  disjoint_edges _ h := (Finset.notMem_empty _ h).elim
  disjoint_cycles _ h := (Finset.notMem_empty _ h).elim
  disjoint_edges_cycles _ h := (Finset.notMem_empty _ h).elim
  card_verts_eq := rfl

/-- The empty Sachs subgraph has no edge components. -/
@[simp]
theorem edges_empty : (SachsSubgraph.empty G).edges = ∅ := by rfl

/-- The empty Sachs subgraph has no cycle components. -/
@[simp]
theorem cycles_empty : (SachsSubgraph.empty G).cycles = ∅ := by rfl

/-- The empty Sachs subgraph has `0` connected components. -/
@[simp]
theorem componentCount_empty : (SachsSubgraph.empty G).componentCount = 0 := by rfl

/-- The empty Sachs subgraph has `0` cycle components. -/
@[simp]
theorem cycleComponentCount_empty : (SachsSubgraph.empty G).cycleComponentCount = 0 := by rfl

/-- The `2`-vertex Sachs subgraph formed by a single edge `e ∈ G.edgeSet`. -/
def ofEdge (G : SimpleGraph V) {e : Sym2 V} (he : e ∈ G.edgeSet) : SachsSubgraph G 2 where
  edges := {e}
  cycles := ∅
  mem_edgeSet _ h := (Finset.mem_singleton.mp h).symm ▸ he
  disjoint_edges _ h1 _ h2 hne :=
    (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)).elim
  disjoint_cycles _ h := (Finset.notMem_empty _ h).elim
  disjoint_edges_cycles _ _ _ h := (Finset.notMem_empty _ h).elim
  card_verts_eq := by simp

/-- The single-edge Sachs subgraph has edge set `{e}`. -/
@[simp]
theorem edges_ofEdge {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (SachsSubgraph.ofEdge G he).edges = {e} := by rfl

/-- The single-edge Sachs subgraph has no cycle components. -/
@[simp]
theorem cycles_ofEdge {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (SachsSubgraph.ofEdge G he).cycles = ∅ := by rfl

/-- A single-edge Sachs subgraph has `1` connected component. -/
@[simp]
theorem componentCount_ofEdge {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (SachsSubgraph.ofEdge G he).componentCount = 1 := by
  simp [componentCount_def]

/-- A single-edge Sachs subgraph has `0` cycle components. -/
@[simp]
theorem cycleComponentCount_ofEdge {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (SachsSubgraph.ofEdge G he).cycleComponentCount = 0 := by
  simp [cycleComponentCount_def]

/-- The Sachs subgraph formed by a single simple cycle `γ` of prescribed length `k`. -/
def ofCycleOfLength (γ : SimpleCycle G) (hγ : γ.length = k) : SachsSubgraph G k where
  edges := ∅
  cycles := {γ}
  mem_edgeSet _ h := (Finset.notMem_empty _ h).elim
  disjoint_edges _ h := (Finset.notMem_empty _ h).elim
  disjoint_cycles _ h1 _ h2 hne :=
    (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)).elim
  disjoint_edges_cycles _ h := (Finset.notMem_empty _ h).elim
  card_verts_eq := by simp [hγ]

/-- A single-cycle Sachs subgraph has no isolated edge components. -/
@[simp]
theorem edges_ofCycleOfLength (γ : SimpleCycle G) (hγ : γ.length = k) :
    (SachsSubgraph.ofCycleOfLength γ hγ).edges = ∅ := by
  rfl

/-- A single-cycle Sachs subgraph has cycle component finset `{γ}`. -/
@[simp]
theorem cycles_ofCycleOfLength (γ : SimpleCycle G) (hγ : γ.length = k) :
    (SachsSubgraph.ofCycleOfLength γ hγ).cycles = {γ} := by
  rfl

/-- A single-cycle Sachs subgraph has `1` connected component. -/
@[simp]
theorem componentCount_ofCycleOfLength (γ : SimpleCycle G) (hγ : γ.length = k) :
    (SachsSubgraph.ofCycleOfLength γ hγ).componentCount = 1 := by
  simp [componentCount_def]

/-- A single-cycle Sachs subgraph has `1` cycle component. -/
@[simp]
theorem cycleComponentCount_ofCycleOfLength (γ : SimpleCycle G) (hγ : γ.length = k) :
    (SachsSubgraph.ofCycleOfLength γ hγ).cycleComponentCount = 1 := by
  simp [cycleComponentCount_def]

/-- The Sachs subgraph on `γ.length` vertices formed by a single simple cycle `γ`. -/
def ofCycle (G : SimpleGraph V) (γ : SimpleCycle G) : SachsSubgraph G γ.length :=
  SachsSubgraph.ofCycleOfLength γ rfl

/-- Definitional unfolding of `SimpleGraph.SachsSubgraph.ofCycle`. -/
theorem ofCycle_def (G : SimpleGraph V) (γ : SimpleCycle G) :
    SachsSubgraph.ofCycle G γ = SachsSubgraph.ofCycleOfLength γ rfl := by
  rfl

end SachsSubgraph

section SachsFinset

variable [DecidableEq V]

/-- Decidable equality on `SimpleGraph.SachsSubgraph G k`. -/
instance instDecidableEqSachsSubgraph (G : SimpleGraph V) (k : ℕ) :
    DecidableEq (SachsSubgraph G k) :=
  fun H₁ H₂ ↦ decidable_of_iff (H₁.edges = H₂.edges ∧ H₁.cycles = H₂.cycles)
    ⟨fun ⟨he, hc⟩ ↦ SachsSubgraph.ext he hc, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- Finiteness of `SimpleGraph.SachsSubgraph G k` on any finite vertex type. -/
instance instFiniteSachsSubgraph [Finite V] (G : SimpleGraph V) (k : ℕ) :
    Finite (SachsSubgraph G k) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact Finite.of_injective (fun H : SachsSubgraph G k ↦ (H.edges, H.cycles))
    fun _ _ h ↦ SachsSubgraph.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- `Fintype` instance for `SimpleGraph.SachsSubgraph G k` when `[Fintype V] [DecidableEq V]`. -/
noncomputable instance instFintypeSachsSubgraph [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Fintype (SachsSubgraph G k) := by
  classical exact Fintype.ofFinite _

/-- The finite set of all `k`-vertex Sachs subgraphs of a finite simple graph `G`. -/
noncomputable def sachsSubgraphs [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Finset (SachsSubgraph G k) :=
  Finset.univ

/-- Definitional unfolding of `SimpleGraph.sachsSubgraphs`. -/
theorem sachsSubgraphs_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.sachsSubgraphs k = Finset.univ := by
  rfl

/-- Every `H : SachsSubgraph G k` belongs to `G.sachsSubgraphs k`. -/
@[simp]
theorem mem_sachsSubgraphs [Fintype V] {G : SimpleGraph V} {k : ℕ} (H : SachsSubgraph G k) :
    H ∈ G.sachsSubgraphs k :=
  Finset.mem_univ H

/-- Every `0`-vertex Sachs subgraph equals `SachsSubgraph.empty G`. -/
theorem SachsSubgraph.eq_empty_of_zero {G : SimpleGraph V} (H : SachsSubgraph G 0) :
    H = SachsSubgraph.empty G := by
  have hsum := H.card_verts_eq
  have hM : H.edges = ∅ := Finset.card_eq_zero.mp (by omega)
  have hC : H.cycles = ∅ := Finset.eq_empty_of_forall_notMem fun γ hγ ↦ by
    have hle : γ.length ≤ ∑ γ' ∈ H.cycles, γ'.length :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hγ
    have h3 := γ.three_le_length
    omega
  exact SachsSubgraph.ext hM hC

/-- `SachsSubgraph G 0` has a unique element, namely `SachsSubgraph.empty G`. -/
instance instUniqueSachsSubgraphZero (G : SimpleGraph V) : Unique (SachsSubgraph G 0) where
  default := SachsSubgraph.empty G
  uniq := SachsSubgraph.eq_empty_of_zero

/-- `G.sachsSubgraphs 0` is the singleton `{SachsSubgraph.empty G}`. -/
@[simp]
theorem sachsSubgraphs_zero [Fintype V] (G : SimpleGraph V) :
    G.sachsSubgraphs 0 = {SachsSubgraph.empty G} := by
  ext H
  simp [Subsingleton.elim H (SachsSubgraph.empty G)]

/-- `#(G.sachsSubgraphs 0) = 1`. -/
theorem card_sachsSubgraphs_zero [Fintype V] (G : SimpleGraph V) :
    #(G.sachsSubgraphs 0) = 1 := by
  rw [sachsSubgraphs_zero, Finset.card_singleton]

/-- There are no `1`-vertex Sachs subgraphs in any simple graph. -/
instance instIsEmptySachsSubgraphOne (G : SimpleGraph V) : IsEmpty (SachsSubgraph G 1) :=
  ⟨fun H ↦ by
    have hsum := H.card_verts_eq
    have hC : H.cycles = ∅ := Finset.eq_empty_of_forall_notMem fun γ hγ ↦ by
      have hle : γ.length ≤ ∑ γ' ∈ H.cycles, γ'.length :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hγ
      have h3 := γ.three_le_length
      omega
    rw [hC, Finset.sum_empty, add_zero] at hsum
    omega⟩

/-- Emptiness of `SachsSubgraph G 1` as a named theorem. -/
theorem isEmpty_sachsSubgraph_one (G : SimpleGraph V) : IsEmpty (SachsSubgraph G 1) :=
  instIsEmptySachsSubgraphOne G

/-- `G.sachsSubgraphs 1 = ∅`. -/
@[simp]
theorem sachsSubgraphs_one [Fintype V] (G : SimpleGraph V) : G.sachsSubgraphs 1 = ∅ := by
  ext H
  exact (isEmpty_sachsSubgraph_one G).elim H

/-- When `Fintype.card V < k`, `SachsSubgraph G k` is empty. -/
theorem isEmpty_sachsSubgraph_of_card_lt [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : Fintype.card V < k) : IsEmpty (SachsSubgraph G k) :=
  ⟨fun H ↦ by linarith [H.card_le]⟩

/-- When `Fintype.card V < k`, `G.sachsSubgraphs k = ∅`. -/
theorem sachsSubgraphs_eq_empty_of_card_lt [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : Fintype.card V < k) : G.sachsSubgraphs k = ∅ := by
  ext H
  exact (isEmpty_sachsSubgraph_of_card_lt hk).elim H

/-- Every `k`-vertex Sachs subgraph with `Odd k` contains at least one odd simple cycle. -/
theorem SachsSubgraph.exists_odd_cycle_of_odd {G : SimpleGraph V} {k : ℕ} (hk : Odd k)
    (H : SachsSubgraph G k) : ∃ γ ∈ H.cycles, Odd γ.length := by
  by_contra hnone
  push Not at hnone
  have heven_sum : Even (∑ γ ∈ H.cycles, γ.length) := by
    have hs : ∀ γ ∈ H.cycles, Even γ.length := hnone
    clear hnone
    revert hs
    refine Finset.cons_induction (by simp) (fun γ s hnot ih hs ↦ ?_) H.cycles
    rw [Finset.sum_cons]
    exact (hs γ (Finset.mem_cons_self _ _)).add
      (ih fun c hc ↦ hs c (Finset.mem_cons_of_mem hc))
  have heven_k : Even k := H.card_verts_eq ▸ (even_two_mul #H.edges).add heven_sum
  exact (Nat.not_even_iff_odd.mpr hk) heven_k

/-- In a bipartite graph, every Sachs subgraph covers an even number of vertices. -/
theorem SachsSubgraph.even_of_isBipartite {G : SimpleGraph V} (hG : G.IsBipartite) {k : ℕ}
    (H : SachsSubgraph G k) : Even k := by
  by_contra hnot
  obtain ⟨γ, _, hodd⟩ := H.exists_odd_cycle_of_odd (Nat.not_even_iff_odd.mp hnot)
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rw [SimpleCycle.length_ofWalk] at hodd
  exact (isBipartite_iff_not_exists_odd_isCycle.mp hG) ⟨u, c, hc, hodd⟩

/-- In a bipartite graph, `SachsSubgraph G k` is empty whenever `Odd k`. -/
theorem isEmpty_sachsSubgraph_of_isBipartite_of_odd {G : SimpleGraph V} (hG : G.IsBipartite)
    {k : ℕ} (hk : Odd k) : IsEmpty (SachsSubgraph G k) :=
  ⟨fun H ↦ (Nat.not_even_iff_odd.mpr hk) (H.even_of_isBipartite hG)⟩

/-- In a bipartite graph, `G.sachsSubgraphs k = ∅` whenever `Odd k`. -/
theorem sachsSubgraphs_eq_empty_of_isBipartite_of_odd [Fintype V] {G : SimpleGraph V}
    (hG : G.IsBipartite) {k : ℕ} (hk : Odd k) : G.sachsSubgraphs k = ∅ := by
  ext H
  exact (isEmpty_sachsSubgraph_of_isBipartite_of_odd hG hk).elim H

/-- When `Odd k` and `G` has no odd cycle shorter than `k`, every `H : SachsSubgraph G k`
consists solely of a single `k`-cycle (`H.edges = ∅`, `H.cycles = {γ}`). -/
theorem SachsSubgraph.exists_eq_ofCycleOfLength_of_forall_odd_le {G : SimpleGraph V} {k : ℕ}
    (hk : Odd k) (hle : ∀ γ : SimpleCycle G, Odd γ.length → k ≤ γ.length)
    (H : SachsSubgraph G k) :
    ∃ (γ : SimpleCycle G) (hlen : γ.length = k), H = SachsSubgraph.ofCycleOfLength γ hlen := by
  obtain ⟨γ, hγ, hodd⟩ := H.exists_odd_cycle_of_odd hk
  have hge : k ≤ γ.length := hle γ hodd
  have hsum_split : ∑ γ' ∈ H.cycles, γ'.length =
      γ.length + ∑ γ' ∈ H.cycles.erase γ, γ'.length :=
    (Finset.add_sum_erase H.cycles SimpleCycle.length hγ).symm
  have hcard := H.card_verts_eq
  rw [hsum_split] at hcard
  have hlen : γ.length = k := by omega
  have hM : H.edges = ∅ := Finset.card_eq_zero.mp (by omega)
  have hC_erase : H.cycles.erase γ = ∅ := Finset.eq_empty_of_forall_notMem fun γ' hγ' ↦ by
    have hle' : γ'.length ≤ ∑ c ∈ H.cycles.erase γ, c.length :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hγ'
    have h3 := γ'.three_le_length
    omega
  have hC : H.cycles = {γ} := by
    rw [← Finset.insert_erase hγ, hC_erase, Finset.insert_empty]
  exact ⟨γ, hlen, SachsSubgraph.ext hM hC⟩

omit [DecidableEq V] in
private lemma forall_odd_simpleCycle_ge_of_min_odd [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hmin : ∀ m, Odd m → m < k → G.cycleCount m = 0) :
    ∀ γ : SimpleCycle G, Odd γ.length → k ≤ γ.length := by
  intro γ hodd
  by_contra hlt
  have hlt' : γ.length < k := Nat.lt_of_not_le hlt
  have hmem : γ ∈ G.cyclesOfLength γ.length := (mem_cyclesOfLength G γ.length γ).mpr rfl
  have hpos : 0 < G.cycleCount γ.length := by
    rw [cycleCount_def]
    exact Finset.card_pos.mpr ⟨γ, hmem⟩
  have hzero := hmin γ.length hodd hlt'
  omega

/-- When `Odd k` and `G` has no odd cycle shorter than `k`, every `H : SachsSubgraph G k`
equals `SachsSubgraph.ofCycleOfLength γ _` for some `γ ∈ G.cyclesOfLength k`, with
`H.edges = ∅`, `H.componentCount = 1`, and `H.cycleComponentCount = 1`. -/
theorem SachsSubgraph.exists_mem_cyclesOfLength_of_min_odd [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hk : Odd k) (hmin : ∀ m, Odd m → m < k → G.cycleCount m = 0)
    (H : SachsSubgraph G k) :
    ∃ γ ∈ G.cyclesOfLength k,
      ∃ hlen : γ.length = k, H = SachsSubgraph.ofCycleOfLength γ hlen := by
  obtain ⟨γ, hlen, hEq⟩ :=
    H.exists_eq_ofCycleOfLength_of_forall_odd_le hk (forall_odd_simpleCycle_ge_of_min_odd hmin)
  exact ⟨γ, (mem_cyclesOfLength G k γ).mpr hlen, hlen, hEq⟩

/-- Every `k`-vertex Sachs subgraph under the shortest-odd-cycle hypothesis has
`componentCount = 1`. -/
theorem SachsSubgraph.componentCount_eq_one_of_min_odd [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : Odd k) (hmin : ∀ m, Odd m → m < k → G.cycleCount m = 0) (H : SachsSubgraph G k) :
    H.componentCount = 1 := by
  obtain ⟨γ, _, hlen, rfl⟩ := H.exists_mem_cyclesOfLength_of_min_odd hk hmin
  simp

/-- Every `k`-vertex Sachs subgraph under the shortest-odd-cycle hypothesis has
`cycleComponentCount = 1`. -/
theorem SachsSubgraph.cycleComponentCount_eq_one_of_min_odd [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : Odd k) (hmin : ∀ m, Odd m → m < k → G.cycleCount m = 0) (H : SachsSubgraph G k) :
    H.cycleComponentCount = 1 := by
  obtain ⟨γ, _, hlen, rfl⟩ := H.exists_mem_cyclesOfLength_of_min_odd hk hmin
  simp

/-- Canonical bijection `G.sachsSubgraphs k ≃ G.cyclesOfLength k` when `Odd k` and `G` has no
odd simple cycle shorter than `k`. -/
noncomputable def sachsSubgraphsEquivCyclesOfLength [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : Odd k) (hmin : ∀ m, Odd m → m < k → G.cycleCount m = 0) :
    (G.sachsSubgraphs k) ≃ (G.cyclesOfLength k) where
  toFun H :=
    let h := H.val.exists_mem_cyclesOfLength_of_min_odd hk hmin
    ⟨h.choose, h.choose_spec.1⟩
  invFun γ :=
    ⟨SachsSubgraph.ofCycleOfLength γ.val
        ((mem_cyclesOfLength G k γ.val).mp γ.property), mem_sachsSubgraphs _⟩
  left_inv H := by
    apply Subtype.ext
    exact (H.val.exists_mem_cyclesOfLength_of_min_odd hk hmin).choose_spec.2.2.symm
  right_inv γ := by
    apply Subtype.ext
    let H := SachsSubgraph.ofCycleOfLength γ.val ((mem_cyclesOfLength G k γ.val).mp γ.property)
    have hEq := (H.exists_mem_cyclesOfLength_of_min_odd hk hmin).choose_spec.2.2
    have hc := congrArg SachsSubgraph.cycles hEq
    simp only [H, SachsSubgraph.cycles_ofCycleOfLength] at hc
    exact (Finset.singleton_inj.mp hc).symm

/-- When `Odd k` and `G` has no odd cycle shorter than `k`,
`#(G.sachsSubgraphs k) = G.cycleCount k`. -/
theorem card_sachsSubgraphs_eq_cycleCount_of_min_odd [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : Odd k) (hmin : ∀ m, Odd m → m < k → G.cycleCount m = 0) :
    #(G.sachsSubgraphs k) = G.cycleCount k := by
  rw [cycleCount_def, ← Fintype.card_coe (G.sachsSubgraphs k), ← Fintype.card_coe]
  exact Fintype.card_congr (G.sachsSubgraphsEquivCyclesOfLength hk hmin)

end SachsFinset

end SachsSubgraphs


end SimpleGraph
