module

public import PaperLib.Combinatorics.Digraph.Basic

import PaperLib.Optimization.IntegerProgramming.Farkas

/-!
# Multi-Directed Hypergraphs, Incidence Matrices, Levi Decomposition, and Net-Flow Duality

This module formalizes arc-indexed finite multi-directed hypergraphs
`MultiDirectedHypergraph V A` over ambient node and hyperarc-index types `(V, A)`. Each active
hyperarc `a ∈ H.arcs` carries nonempty finite input and output multisets `H.src a, H.tgt a :
Multiset V` supported in `H.nodes` (with zero padding `H.src a = H.tgt a = 0` outside
`H.arcs`), accommodating parallel hyperarcs and higher endpoint multiplicities without requiring
`[DecidableEq]` or `[Fintype]` on the ambient types:

1. **Multiplicity matrices, reversal, and linear node flows**: input, output, and signed net
   multiplicities (`inMult`, `outMult`, `netMult`), matrices (`inMatrix`, `outMatrix`, `netMatrix`),
   finite-sum flows (`inFlow`, `outFlow`, `netFlow`) over `H.arcs`, linearity and active-arc
   congruence, and `[Fintype A]` matrix-vector bridges (`mulVec_inMatrix`, `mulVec_outMatrix`,
   `mulVec_netMatrix`).
2. **Subhypergraph order, node restrictions, and arc-spanned subhypergraphs**: `IsSubhypergraph`
   (`PartialOrder`, `OrderBot`), `subhypergraphOf`, `induceNodes`, `induceArcs`, and indicator
   intensity flow restriction identities.
3. **Bipartite Levi digraph, symmetric Levi graph, and component decomposition**:
   `bipartiteDigraph` and `leviGraph` on `V ⊕ A`, `componentSubhypergraph` over `activeComponents`,
   `IsComponentFamily`, and componentwise flow decoupling.
4. **Positive vs nonnegative net-flow equivalence and Stiemke conservation duality**: perturbation
   equivalence `exists_pos_netFlow_iff_exists_nonneg` on finite target sets `M : Finset V`, the
   Gordan–Stiemke–Farkas alternative `exists_pos_netFlow_iff_not_exists_semipos_conservation`, and
   concrete three-node stoichiometric cycle witnesses (`cycleWitness`, `cycleWitness_spec`).

## Main declarations

- `MultiDirectedHypergraph`, `MultiDirectedHypergraph.empty`, `MultiDirectedHypergraph.reverse`,
  `MultiDirectedHypergraph.IsSimple`, `MultiDirectedHypergraph.IsDigraphLike`,
  `MultiDirectedHypergraph.srcSupport`, `MultiDirectedHypergraph.tgtSupport`,
  `MultiDirectedHypergraph.arcNodes`
- `MultiDirectedHypergraph.inMult`, `MultiDirectedHypergraph.outMult`,
  `MultiDirectedHypergraph.netMult`, `MultiDirectedHypergraph.inMatrix`,
  `MultiDirectedHypergraph.outMatrix`, `MultiDirectedHypergraph.netMatrix`,
  `MultiDirectedHypergraph.inFlow`, `MultiDirectedHypergraph.outFlow`,
  `MultiDirectedHypergraph.netFlow`
- `MultiDirectedHypergraph.IsSubhypergraph`, `MultiDirectedHypergraph.subhypergraphOf`,
  `MultiDirectedHypergraph.induceNodes`, `MultiDirectedHypergraph.induceArcs`
- `MultiDirectedHypergraph.bipartiteDigraph`, `MultiDirectedHypergraph.leviGraph`,
  `MultiDirectedHypergraph.IsComponentFamily`, `MultiDirectedHypergraph.componentSubhypergraph`,
  `MultiDirectedHypergraph.activeComponents`,
  `MultiDirectedHypergraph.isComponentFamily_activeComponents`
- `MultiDirectedHypergraph.exists_pos_netFlow_iff_exists_nonneg`,
  `MultiDirectedHypergraph.exists_pos_netFlow_iff_not_exists_semipos_conservation`,
  `MultiDirectedHypergraph.not_exists_nonneg_pos_netFlow_of_pos_conservation`,
  `MultiDirectedHypergraph.cycleWitness`, `MultiDirectedHypergraph.cycleWitness_spec`

## References

* Víctor Blanco, Gabriel González, Praful Gagrani, *Identifying Self-Amplifying Hypergraph
  Structures through Mathematical Optimization*, arXiv:2412.15776 (2024) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open scoped Finset Matrix

/-- An *arc-indexed finite multi-directed hypergraph* over ambient node type `V` and hyperarc-index
type `A` consists of finite sets `nodes : Finset V` and `arcs : Finset A` together with source and
target multiset maps `src tgt : A → Multiset V` such that every active hyperarc `a ∈ arcs` has
nonempty source and target multisets supported inside `nodes`, while every inactive index
`a ∉ arcs` has `src a = 0` and `tgt a = 0`. -/
@[ext]
structure MultiDirectedHypergraph (V A : Type*) where
  /-- The finite node set `𝒩` of the multi-directed hypergraph. -/
  nodes : Finset V
  /-- The finite active hyperarc set `𝒜` of the multi-directed hypergraph. -/
  arcs : Finset A
  /-- The source (input) multiset assignment `S : A → Multiset V`. -/
  src : A → Multiset V
  /-- The target (output) multiset assignment `T : A → Multiset V`. -/
  tgt : A → Multiset V
  /-- Every active hyperarc `a ∈ arcs` has nonempty source multiset. -/
  src_ne_zero : ∀ ⦃a⦄, a ∈ arcs → src a ≠ 0
  /-- Every active hyperarc `a ∈ arcs` has nonempty target multiset. -/
  tgt_ne_zero : ∀ ⦃a⦄, a ∈ arcs → tgt a ≠ 0
  /-- Every active hyperarc `a ∈ arcs` has all source endpoints in `nodes`. -/
  src_subset_nodes : ∀ ⦃a⦄, a ∈ arcs → ∀ ⦃v⦄, v ∈ src a → v ∈ nodes
  /-- Every active hyperarc `a ∈ arcs` has all target endpoints in `nodes`. -/
  tgt_subset_nodes : ∀ ⦃a⦄, a ∈ arcs → ∀ ⦃v⦄, v ∈ tgt a → v ∈ nodes
  /-- Every inactive index `a ∉ arcs` has empty source multiset. -/
  src_eq_zero_of_notMem : ∀ ⦃a⦄, a ∉ arcs → src a = 0
  /-- Every inactive index `a ∉ arcs` has empty target multiset. -/
  tgt_eq_zero_of_notMem : ∀ ⦃a⦄, a ∉ arcs → tgt a = 0

namespace MultiDirectedHypergraph

/-! ### Basic carrier API, reversal, supports, multiplicities, matrices, and node flows -/

section Basic
variable {V A : Type*}

/-- The empty multi-directed hypergraph on `(V, A)` with no nodes and no active hyperarcs. -/
def empty : MultiDirectedHypergraph V A where
  nodes := ∅; arcs := ∅; src _ := 0; tgt _ := 0
  src_ne_zero _ h := False.elim (Finset.notMem_empty _ h)
  tgt_ne_zero _ h := False.elim (Finset.notMem_empty _ h)
  src_subset_nodes _ h := False.elim (Finset.notMem_empty _ h)
  tgt_subset_nodes _ h := False.elim (Finset.notMem_empty _ h)
  src_eq_zero_of_notMem _ _ := rfl; tgt_eq_zero_of_notMem _ _ := rfl

lemma empty_def :
    (empty : MultiDirectedHypergraph V A).nodes = ∅ ∧
      (empty : MultiDirectedHypergraph V A).arcs = ∅ ∧
      (∀ a : A, (empty : MultiDirectedHypergraph V A).src a = 0) ∧
      (∀ a : A, (empty : MultiDirectedHypergraph V A).tgt a = 0) :=
  ⟨rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] lemma empty_nodes : (empty : MultiDirectedHypergraph V A).nodes = ∅ := rfl

@[simp, grind =] lemma empty_arcs : (empty : MultiDirectedHypergraph V A).arcs = ∅ := rfl

@[simp, grind =] lemma empty_src (a : A) : (empty : MultiDirectedHypergraph V A).src a = 0 := rfl

@[simp, grind =] lemma empty_tgt (a : A) : (empty : MultiDirectedHypergraph V A).tgt a = 0 := rfl

lemma mem_arcs_of_mem_src {H : MultiDirectedHypergraph V A} {a : A} {v : V} (hv : v ∈ H.src a) :
    a ∈ H.arcs := by
  by_contra ha; rw [H.src_eq_zero_of_notMem ha] at hv; exact Multiset.notMem_zero v hv

lemma mem_arcs_of_mem_tgt {H : MultiDirectedHypergraph V A} {a : A} {v : V} (hv : v ∈ H.tgt a) :
    a ∈ H.arcs := by
  by_contra ha; rw [H.tgt_eq_zero_of_notMem ha] at hv; exact Multiset.notMem_zero v hv

lemma mem_nodes_of_mem_src {H : MultiDirectedHypergraph V A} {a : A} {v : V} (hv : v ∈ H.src a) :
    v ∈ H.nodes := H.src_subset_nodes (H.mem_arcs_of_mem_src hv) hv

lemma mem_nodes_of_mem_tgt {H : MultiDirectedHypergraph V A} {a : A} {v : V} (hv : v ∈ H.tgt a) :
    v ∈ H.nodes := H.tgt_subset_nodes (H.mem_arcs_of_mem_tgt hv) hv

/-- The *arc-reversed* (converse) multi-directed hypergraph `H.reverse`, swapping `src` and
`tgt` on every hyperarc while preserving `nodes` and `arcs`. -/
def reverse (H : MultiDirectedHypergraph V A) : MultiDirectedHypergraph V A where
  nodes := H.nodes; arcs := H.arcs; src := H.tgt; tgt := H.src
  src_ne_zero := H.tgt_ne_zero; tgt_ne_zero := H.src_ne_zero
  src_subset_nodes := H.tgt_subset_nodes; tgt_subset_nodes := H.src_subset_nodes
  src_eq_zero_of_notMem := H.tgt_eq_zero_of_notMem; tgt_eq_zero_of_notMem := H.src_eq_zero_of_notMem

lemma reverse_def (H : MultiDirectedHypergraph V A) :
    H.reverse.nodes = H.nodes ∧ H.reverse.arcs = H.arcs ∧
      H.reverse.src = H.tgt ∧ H.reverse.tgt = H.src := ⟨rfl, rfl, rfl, rfl⟩

@[simp, grind =] lemma reverse_nodes (H : MultiDirectedHypergraph V A) :
    H.reverse.nodes = H.nodes := rfl

@[simp, grind =] lemma reverse_arcs (H : MultiDirectedHypergraph V A) :
    H.reverse.arcs = H.arcs := rfl

@[simp, grind =] lemma reverse_src (H : MultiDirectedHypergraph V A) (a : A) :
    H.reverse.src a = H.tgt a := rfl

@[simp, grind =] lemma reverse_tgt (H : MultiDirectedHypergraph V A) (a : A) :
    H.reverse.tgt a = H.src a := rfl

/-- Arc reversal is a strict involution on `MultiDirectedHypergraph V A`. -/
@[simp, grind =] theorem reverse_reverse (H : MultiDirectedHypergraph V A) :
    H.reverse.reverse = H := rfl

@[simp, grind =] lemma reverse_empty : (empty : MultiDirectedHypergraph V A).reverse = empty := rfl

/-- The finite source-support finset `supp(S_a) = {v ∈ V | v ∈ H.src a}` of a hyperarc index `a`. -/
noncomputable def srcSupport (H : MultiDirectedHypergraph V A) (a : A) : Finset V :=
  @Multiset.toFinset V (Classical.decEq V) (H.src a)

lemma srcSupport_def (H : MultiDirectedHypergraph V A) (a : A) :
    H.srcSupport a = @Multiset.toFinset V (Classical.decEq V) (H.src a) := rfl

/-- Membership characterization of `H.srcSupport a`. -/
@[simp, grind =] theorem mem_srcSupport_iff {H : MultiDirectedHypergraph V A} {a : A} {v : V} :
    v ∈ H.srcSupport a ↔ v ∈ H.src a := by let _ := Classical.decEq V; simp [srcSupport_def]

/-- The finite target-support finset `supp(T_a) = {v ∈ V | v ∈ H.tgt a}` of a hyperarc index `a`. -/
noncomputable def tgtSupport (H : MultiDirectedHypergraph V A) (a : A) : Finset V :=
  @Multiset.toFinset V (Classical.decEq V) (H.tgt a)

lemma tgtSupport_def (H : MultiDirectedHypergraph V A) (a : A) :
    H.tgtSupport a = @Multiset.toFinset V (Classical.decEq V) (H.tgt a) := rfl

/-- Membership characterization of `H.tgtSupport a`. -/
@[simp, grind =] theorem mem_tgtSupport_iff {H : MultiDirectedHypergraph V A} {a : A} {v : V} :
    v ∈ H.tgtSupport a ↔ v ∈ H.tgt a := H.reverse.mem_srcSupport_iff

/-- The finite set `𝒩(a) = supp(S_a) ∪ supp(T_a)` of all nodes incident to hyperarc index `a`. -/
noncomputable def arcNodes (H : MultiDirectedHypergraph V A) (a : A) : Finset V :=
  @Finset.filter V (fun v ↦ v ∈ H.src a ∨ v ∈ H.tgt a) (Classical.decPred _) H.nodes

lemma arcNodes_def (H : MultiDirectedHypergraph V A) (a : A) :
    H.arcNodes a =
      @Finset.filter V (fun v ↦ v ∈ H.src a ∨ v ∈ H.tgt a) (Classical.decPred _) H.nodes := rfl

@[simp, grind =] lemma mem_arcNodes_iff {H : MultiDirectedHypergraph V A} {a : A} {v : V} :
    v ∈ H.arcNodes a ↔ v ∈ H.src a ∨ v ∈ H.tgt a := by
  rw [arcNodes_def, @Finset.mem_filter V _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.elim H.mem_nodes_of_mem_src H.mem_nodes_of_mem_tgt, h⟩⟩

lemma arcNodes_eq_union [DecidableEq V] (H : MultiDirectedHypergraph V A) (a : A) :
    H.arcNodes a = H.srcSupport a ∪ H.tgtSupport a := by ext v; simp

lemma srcSupport_subset_nodes (H : MultiDirectedHypergraph V A) (a : A) :
    H.srcSupport a ⊆ H.nodes := fun _ hv ↦ H.mem_nodes_of_mem_src (mem_srcSupport_iff.mp hv)

lemma tgtSupport_subset_nodes (H : MultiDirectedHypergraph V A) (a : A) :
    H.tgtSupport a ⊆ H.nodes := fun _ hv ↦ H.mem_nodes_of_mem_tgt (mem_tgtSupport_iff.mp hv)

lemma arcNodes_subset_nodes (H : MultiDirectedHypergraph V A) (a : A) :
    H.arcNodes a ⊆ H.nodes := @Finset.filter_subset V _ (Classical.decPred _) H.nodes

@[simp, grind =] lemma srcSupport_reverse (H : MultiDirectedHypergraph V A) (a : A) :
    H.reverse.srcSupport a = H.tgtSupport a := rfl

@[simp, grind =] lemma tgtSupport_reverse (H : MultiDirectedHypergraph V A) (a : A) :
    H.reverse.tgtSupport a = H.srcSupport a := rfl

@[simp, grind =] lemma arcNodes_reverse (H : MultiDirectedHypergraph V A) (a : A) :
    H.reverse.arcNodes a = H.arcNodes a := by ext v; simp [or_comm]

/-- The *input multiplicity* `𝕊_{v,a} = mult_{S_a}(v) ∈ ℕ` of node `v` in hyperarc `a`. -/
noncomputable def inMult (H : MultiDirectedHypergraph V A) (v : V) (a : A) : ℕ :=
  @Multiset.count V (Classical.decEq V) v (H.src a)

lemma inMult_def (H : MultiDirectedHypergraph V A) (v : V) (a : A) :
    H.inMult v a = @Multiset.count V (Classical.decEq V) v (H.src a) := rfl

/-- The *output multiplicity* `𝕋_{v,a} = mult_{T_a}(v) ∈ ℕ` of node `v` in hyperarc `a`. -/
noncomputable def outMult (H : MultiDirectedHypergraph V A) (v : V) (a : A) : ℕ :=
  @Multiset.count V (Classical.decEq V) v (H.tgt a)

lemma outMult_def (H : MultiDirectedHypergraph V A) (v : V) (a : A) :
    H.outMult v a = @Multiset.count V (Classical.decEq V) v (H.tgt a) := rfl

/-- The *net multiplicity* `ℚ_{v,a} = 𝕋_{v,a} - 𝕊_{v,a} ∈ ℤ` of node `v` in hyperarc `a`. -/
noncomputable def netMult (H : MultiDirectedHypergraph V A) (v : V) (a : A) : ℤ :=
  (H.outMult v a : ℤ) - (H.inMult v a : ℤ)

lemma netMult_def (H : MultiDirectedHypergraph V A) (v : V) (a : A) :
    H.netMult v a = (H.outMult v a : ℤ) - (H.inMult v a : ℤ) := rfl

/-- `H.inMult v a` is strictly positive if and only if `v ∈ H.src a`. -/
@[simp, grind =] theorem inMult_pos_iff {H : MultiDirectedHypergraph V A} {v : V} {a : A} :
    0 < H.inMult v a ↔ v ∈ H.src a := @Multiset.count_pos V (Classical.decEq V) v (H.src a)

/-- `H.outMult v a` is strictly positive if and only if `v ∈ H.tgt a`. -/
@[simp, grind =] theorem outMult_pos_iff {H : MultiDirectedHypergraph V A} {v : V} {a : A} :
    0 < H.outMult v a ↔ v ∈ H.tgt a := @Multiset.count_pos V (Classical.decEq V) v (H.tgt a)

@[simp, grind =] lemma inMult_eq_zero_iff {H : MultiDirectedHypergraph V A} {v : V} {a : A} :
    H.inMult v a = 0 ↔ v ∉ H.src a := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, inMult_pos_iff, not_not]

@[simp, grind =] lemma outMult_eq_zero_iff {H : MultiDirectedHypergraph V A} {v : V} {a : A} :
    H.outMult v a = 0 ↔ v ∉ H.tgt a := H.reverse.inMult_eq_zero_iff

/-- Input multiplicity vanishes outside `H.arcs`. -/
theorem inMult_eq_zero_of_notMem_arcs {H : MultiDirectedHypergraph V A} {a : A} (ha : a ∉ H.arcs)
    (v : V) : H.inMult v a = 0 := inMult_eq_zero_iff.mpr fun hv ↦ ha (H.mem_arcs_of_mem_src hv)

/-- Output multiplicity vanishes outside `H.arcs`. -/
theorem outMult_eq_zero_of_notMem_arcs {H : MultiDirectedHypergraph V A} {a : A} (ha : a ∉ H.arcs)
    (v : V) : H.outMult v a = 0 := outMult_eq_zero_iff.mpr fun hv ↦ ha (H.mem_arcs_of_mem_tgt hv)

/-- Net multiplicity vanishes outside `H.arcs`. -/
theorem netMult_eq_zero_of_notMem_arcs {H : MultiDirectedHypergraph V A} {a : A} (ha : a ∉ H.arcs)
    (v : V) : H.netMult v a = 0 := by
  rw [netMult_def, H.outMult_eq_zero_of_notMem_arcs ha, H.inMult_eq_zero_of_notMem_arcs ha,
    sub_self]

/-- Input multiplicity vanishes outside `H.nodes`. -/
theorem inMult_eq_zero_of_notMem_nodes {H : MultiDirectedHypergraph V A} {v : V} (hv : v ∉ H.nodes)
    (a : A) : H.inMult v a = 0 :=
  inMult_eq_zero_iff.mpr fun hmem ↦ hv (H.mem_nodes_of_mem_src hmem)

/-- Output multiplicity vanishes outside `H.nodes`. -/
theorem outMult_eq_zero_of_notMem_nodes {H : MultiDirectedHypergraph V A} {v : V} (hv : v ∉ H.nodes)
    (a : A) : H.outMult v a = 0 :=
  outMult_eq_zero_iff.mpr fun hmem ↦ hv (H.mem_nodes_of_mem_tgt hmem)

/-- Net multiplicity vanishes outside `H.nodes`. -/
theorem netMult_eq_zero_of_notMem_nodes {H : MultiDirectedHypergraph V A} {v : V} (hv : v ∉ H.nodes)
    (a : A) : H.netMult v a = 0 := by
  rw [netMult_def, H.outMult_eq_zero_of_notMem_nodes hv, H.inMult_eq_zero_of_notMem_nodes hv,
    sub_self]

@[simp, grind =] lemma empty_inMult (v : V) (a : A) :
    (empty : MultiDirectedHypergraph V A).inMult v a = 0 := by simp

@[simp, grind =] lemma empty_outMult (v : V) (a : A) :
    (empty : MultiDirectedHypergraph V A).outMult v a = 0 := by simp

@[simp, grind =] lemma empty_netMult (v : V) (a : A) :
    (empty : MultiDirectedHypergraph V A).netMult v a = 0 := by simp [netMult_def]

@[simp, grind =] lemma inMult_reverse (H : MultiDirectedHypergraph V A) (v : V) (a : A) :
    H.reverse.inMult v a = H.outMult v a := rfl

@[simp, grind =] lemma outMult_reverse (H : MultiDirectedHypergraph V A) (v : V) (a : A) :
    H.reverse.outMult v a = H.inMult v a := rfl

@[simp, grind =] lemma netMult_reverse (H : MultiDirectedHypergraph V A) (v : V) (a : A) :
    H.reverse.netMult v a = -H.netMult v a := by
  rw [netMult_def, netMult_def, inMult_reverse, outMult_reverse, neg_sub]

/-- Every active `a ∈ H.arcs` has at least one node `v ∈ H.nodes` with `0 < H.inMult v a`. -/
theorem exists_inMult_pos_of_mem_arcs {H : MultiDirectedHypergraph V A} {a : A} (ha : a ∈ H.arcs) :
    ∃ v ∈ H.nodes, 0 < H.inMult v a := by
  obtain ⟨v, hv⟩ := Multiset.exists_mem_of_ne_zero (H.src_ne_zero ha)
  exact ⟨v, H.src_subset_nodes ha hv, inMult_pos_iff.mpr hv⟩

/-- Every active `a ∈ H.arcs` has at least one node `v ∈ H.nodes` with `0 < H.outMult v a`. -/
theorem exists_outMult_pos_of_mem_arcs {H : MultiDirectedHypergraph V A} {a : A} (ha : a ∈ H.arcs) :
    ∃ v ∈ H.nodes, 0 < H.outMult v a := H.reverse.exists_inMult_pos_of_mem_arcs ha

/-- Summing input multiplicities over `H.nodes` recovers `Multiset.card (H.src a)`. -/
@[simp] theorem sum_inMult_eq_card_src (H : MultiDirectedHypergraph V A) (a : A) :
    ∑ v ∈ H.nodes, H.inMult v a = Multiset.card (H.src a) := by
  let _ := Classical.decEq V
  have hsub : (H.src a).toFinset ⊆ H.nodes :=
    fun v hv ↦ H.mem_nodes_of_mem_src (Multiset.mem_toFinset.mp hv)
  rw [← Finset.sum_subset hsub]
  · simp [inMult_def]
  · exact fun _ _ hv ↦ inMult_eq_zero_iff.mpr (Multiset.mem_toFinset.not.mp hv)

/-- Summing output multiplicities over `H.nodes` recovers `Multiset.card (H.tgt a)`. -/
@[simp] theorem sum_outMult_eq_card_tgt (H : MultiDirectedHypergraph V A) (a : A) :
    ∑ v ∈ H.nodes, H.outMult v a = Multiset.card (H.tgt a) := H.reverse.sum_inMult_eq_card_src a

/-- `H` is *incidence-simple* if every active hyperarc has source/target multiplicities `≤ 1`. -/
def IsSimple (H : MultiDirectedHypergraph V A) : Prop :=
  ∀ a ∈ H.arcs, ∀ v : V, H.inMult v a ≤ 1 ∧ H.outMult v a ≤ 1

@[simp, grind =] lemma isSimple_iff {H : MultiDirectedHypergraph V A} :
    H.IsSimple ↔ ∀ a ∈ H.arcs, ∀ v : V, H.inMult v a ≤ 1 ∧ H.outMult v a ≤ 1 := Iff.rfl

/-- `H` is *digraph-like* if every `a ∈ H.arcs` has `card (src a) = 1` and `card (tgt a) = 1`. -/
def IsDigraphLike (H : MultiDirectedHypergraph V A) : Prop :=
  ∀ a ∈ H.arcs, Multiset.card (H.src a) = 1 ∧ Multiset.card (H.tgt a) = 1

@[simp, grind =] lemma isDigraphLike_iff {H : MultiDirectedHypergraph V A} :
    H.IsDigraphLike ↔ ∀ a ∈ H.arcs, Multiset.card (H.src a) = 1 ∧ Multiset.card (H.tgt a) = 1 :=
  Iff.rfl

/-- Every digraph-like multi-directed hypergraph is incidence-simple. -/
theorem IsDigraphLike.isSimple {H : MultiDirectedHypergraph V A} (h : H.IsDigraphLike) :
    H.IsSimple := by
  intro a ha v; let _ := Classical.decEq V
  have hsrc : H.inMult v a ≤ Multiset.card (H.src a) := by
    simpa [inMult_def, Subsingleton.elim (Classical.decEq V) inferInstance] using
      Multiset.count_le_card v (H.src a)
  have htgt : H.outMult v a ≤ Multiset.card (H.tgt a) := by
    simpa [outMult_def, Subsingleton.elim (Classical.decEq V) inferInstance] using
      Multiset.count_le_card v (H.tgt a)
  exact ⟨hsrc.trans_eq (h a ha).1, htgt.trans_eq (h a ha).2⟩

/-- Arc reversal preserves incidence-simplicity. -/
@[grind =] lemma isSimple_reverse_iff (H : MultiDirectedHypergraph V A) :
    H.reverse.IsSimple ↔ H.IsSimple := by simp [IsSimple, and_comm]

/-- Arc reversal preserves the digraph-like property. -/
@[grind =] lemma isDigraphLike_reverse_iff (H : MultiDirectedHypergraph V A) :
    H.reverse.IsDigraphLike ↔ H.IsDigraphLike := by simp [IsDigraphLike, and_comm]

/-- The *input multiplicity matrix* `𝕊_R ∈ Matrix V A R` with entry `(H.inMult v a : R)`. -/
noncomputable def inMatrix (H : MultiDirectedHypergraph V A) (R : Type*) [NatCast R] :
    Matrix V A R :=
  Matrix.of fun v a ↦ (H.inMult v a : R)

lemma inMatrix_def (H : MultiDirectedHypergraph V A) (R : Type*) [NatCast R] :
    H.inMatrix R = Matrix.of fun v a ↦ (H.inMult v a : R) := rfl

@[simp, grind =] lemma inMatrix_apply (H : MultiDirectedHypergraph V A) (R : Type*) [NatCast R]
    (v : V) (a : A) : H.inMatrix R v a = (H.inMult v a : R) := rfl

/-- The *output multiplicity matrix* `𝕋_R ∈ Matrix V A R` with entry `(H.outMult v a : R)`. -/
noncomputable def outMatrix (H : MultiDirectedHypergraph V A) (R : Type*) [NatCast R] :
    Matrix V A R :=
  Matrix.of fun v a ↦ (H.outMult v a : R)

lemma outMatrix_def (H : MultiDirectedHypergraph V A) (R : Type*) [NatCast R] :
    H.outMatrix R = Matrix.of fun v a ↦ (H.outMult v a : R) := rfl

@[simp, grind =] lemma outMatrix_apply (H : MultiDirectedHypergraph V A) (R : Type*) [NatCast R]
    (v : V) (a : A) : H.outMatrix R v a = (H.outMult v a : R) := rfl

/-- The *net incidence matrix* `ℚ_R ∈ Matrix V A R` with entry `(H.netMult v a : R)`. -/
noncomputable def netMatrix (H : MultiDirectedHypergraph V A) (R : Type*) [IntCast R] :
    Matrix V A R :=
  Matrix.of fun v a ↦ (H.netMult v a : R)

lemma netMatrix_def (H : MultiDirectedHypergraph V A) (R : Type*) [IntCast R] :
    H.netMatrix R = Matrix.of fun v a ↦ (H.netMult v a : R) := rfl

@[simp, grind =] lemma netMatrix_apply (H : MultiDirectedHypergraph V A) (R : Type*) [IntCast R]
    (v : V) (a : A) : H.netMatrix R v a = (H.netMult v a : R) := rfl

/-- Over any ring `R`, `H.netMatrix R = H.outMatrix R - H.inMatrix R`. -/
theorem netMatrix_eq_outMatrix_sub_inMatrix (H : MultiDirectedHypergraph V A) (R : Type*) [Ring R] :
    H.netMatrix R = H.outMatrix R - H.inMatrix R := by ext v a; simp [netMult_def]

@[simp, grind =] lemma inMatrix_reverse (H : MultiDirectedHypergraph V A) (R : Type*) [NatCast R] :
    H.reverse.inMatrix R = H.outMatrix R := rfl

@[simp, grind =] lemma outMatrix_reverse (H : MultiDirectedHypergraph V A) (R : Type*) [NatCast R] :
    H.reverse.outMatrix R = H.inMatrix R := rfl

@[simp, grind =] lemma netMatrix_reverse (H : MultiDirectedHypergraph V A) (R : Type*) [Ring R] :
    H.reverse.netMatrix R = -H.netMatrix R := by ext v a; simp

/-- The *input node flow* `Φ^in_H(x)_v = ∑ a ∈ H.arcs, H.inMult v a * x a`. -/
noncomputable def inFlow (H : MultiDirectedHypergraph V A) (x : A → ℝ) (v : V) : ℝ :=
  ∑ a ∈ H.arcs, (H.inMult v a : ℝ) * x a

lemma inFlow_def (H : MultiDirectedHypergraph V A) (x : A → ℝ) (v : V) :
    H.inFlow x v = ∑ a ∈ H.arcs, (H.inMult v a : ℝ) * x a := rfl

/-- The *output node flow* `Φ^out_H(x)_v = ∑ a ∈ H.arcs, H.outMult v a * x a`. -/
noncomputable def outFlow (H : MultiDirectedHypergraph V A) (x : A → ℝ) (v : V) : ℝ :=
  ∑ a ∈ H.arcs, (H.outMult v a : ℝ) * x a

lemma outFlow_def (H : MultiDirectedHypergraph V A) (x : A → ℝ) (v : V) :
    H.outFlow x v = ∑ a ∈ H.arcs, (H.outMult v a : ℝ) * x a := rfl

/-- The *net node flow* `Φ^net_H(x)_v = ∑ a ∈ H.arcs, H.netMult v a * x a`. -/
noncomputable def netFlow (H : MultiDirectedHypergraph V A) (x : A → ℝ) (v : V) : ℝ :=
  ∑ a ∈ H.arcs, (H.netMult v a : ℝ) * x a

lemma netFlow_def (H : MultiDirectedHypergraph V A) (x : A → ℝ) (v : V) :
    H.netFlow x v = ∑ a ∈ H.arcs, (H.netMult v a : ℝ) * x a := rfl

/-- Net node flow equals output node flow minus input node flow. -/
theorem netFlow_eq_outFlow_sub_inFlow (H : MultiDirectedHypergraph V A) (x : A → ℝ) (v : V) :
    H.netFlow x v = H.outFlow x v - H.inFlow x v := by
  simp only [netFlow_def, outFlow_def, inFlow_def, netMult_def, Int.cast_sub, Int.cast_natCast,
    sub_mul, Finset.sum_sub_distrib]

theorem inFlow_congr (H : MultiDirectedHypergraph V A) {x y : A → ℝ}
    (hxy : ∀ a ∈ H.arcs, x a = y a) (v : V) : H.inFlow x v = H.inFlow y v :=
  Finset.sum_congr rfl fun a ha ↦ by rw [hxy a ha]

theorem outFlow_congr (H : MultiDirectedHypergraph V A) {x y : A → ℝ}
    (hxy : ∀ a ∈ H.arcs, x a = y a) (v : V) : H.outFlow x v = H.outFlow y v :=
  Finset.sum_congr rfl fun a ha ↦ by rw [hxy a ha]

theorem netFlow_congr (H : MultiDirectedHypergraph V A) {x y : A → ℝ}
    (hxy : ∀ a ∈ H.arcs, x a = y a) (v : V) : H.netFlow x v = H.netFlow y v :=
  Finset.sum_congr rfl fun a ha ↦ by rw [hxy a ha]

@[simp, grind =] lemma inFlow_zero (H : MultiDirectedHypergraph V A) (v : V) :
    H.inFlow 0 v = 0 := by
  simp [inFlow_def]

@[simp, grind =] lemma outFlow_zero (H : MultiDirectedHypergraph V A) (v : V) :
    H.outFlow 0 v = 0 := by
  simp [outFlow_def]

@[simp, grind =] lemma netFlow_zero (H : MultiDirectedHypergraph V A) (v : V) :
    H.netFlow 0 v = 0 := by
  simp [netFlow_def]

@[simp, grind =] lemma empty_inFlow (x : A → ℝ) (v : V) :
    (empty : MultiDirectedHypergraph V A).inFlow x v = 0 := by simp [inFlow_def]

@[simp, grind =] lemma empty_outFlow (x : A → ℝ) (v : V) :
    (empty : MultiDirectedHypergraph V A).outFlow x v = 0 := by simp [outFlow_def]

@[simp, grind =] lemma empty_netFlow (x : A → ℝ) (v : V) :
    (empty : MultiDirectedHypergraph V A).netFlow x v = 0 := by simp [netFlow_def]

lemma inFlow_eq_zero_of_notMem_nodes {H : MultiDirectedHypergraph V A} {v : V} (hv : v ∉ H.nodes)
    (x : A → ℝ) : H.inFlow x v = 0 := by simp [inFlow_def, H.inMult_eq_zero_of_notMem_nodes hv]

lemma outFlow_eq_zero_of_notMem_nodes {H : MultiDirectedHypergraph V A} {v : V} (hv : v ∉ H.nodes)
    (x : A → ℝ) : H.outFlow x v = 0 := by simp [outFlow_def, H.outMult_eq_zero_of_notMem_nodes hv]

lemma netFlow_eq_zero_of_notMem_nodes {H : MultiDirectedHypergraph V A} {v : V} (hv : v ∉ H.nodes)
    (x : A → ℝ) : H.netFlow x v = 0 := by simp [netFlow_def, H.netMult_eq_zero_of_notMem_nodes hv]

theorem inFlow_add (H : MultiDirectedHypergraph V A) (x y : A → ℝ) (v : V) :
    H.inFlow (x + y) v = H.inFlow x v + H.inFlow y v := by
  simp only [inFlow_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem outFlow_add (H : MultiDirectedHypergraph V A) (x y : A → ℝ) (v : V) :
    H.outFlow (x + y) v = H.outFlow x v + H.outFlow y v := by
  simp only [outFlow_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem netFlow_add (H : MultiDirectedHypergraph V A) (x y : A → ℝ) (v : V) :
    H.netFlow (x + y) v = H.netFlow x v + H.netFlow y v := by
  simp only [netFlow_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem inFlow_smul (H : MultiDirectedHypergraph V A) (c : ℝ) (x : A → ℝ) (v : V) :
    H.inFlow (c • x) v = c * H.inFlow x v := by
  simp only [inFlow_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem outFlow_smul (H : MultiDirectedHypergraph V A) (c : ℝ) (x : A → ℝ) (v : V) :
    H.outFlow (c • x) v = c * H.outFlow x v := by
  simp only [outFlow_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem netFlow_smul (H : MultiDirectedHypergraph V A) (c : ℝ) (x : A → ℝ) (v : V) :
    H.netFlow (c • x) v = c * H.netFlow x v := by
  simp only [netFlow_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem inFlow_nonneg (H : MultiDirectedHypergraph V A) {x : A → ℝ}
    (hx : ∀ a ∈ H.arcs, 0 ≤ x a) (v : V) : 0 ≤ H.inFlow x v :=
  Finset.sum_nonneg fun a ha ↦ mul_nonneg (Nat.cast_nonneg _) (hx a ha)

theorem outFlow_nonneg (H : MultiDirectedHypergraph V A) {x : A → ℝ}
    (hx : ∀ a ∈ H.arcs, 0 ≤ x a) (v : V) : 0 ≤ H.outFlow x v :=
  Finset.sum_nonneg fun a ha ↦ mul_nonneg (Nat.cast_nonneg _) (hx a ha)

@[simp, grind =] lemma inFlow_reverse (H : MultiDirectedHypergraph V A) (x : A → ℝ) (v : V) :
    H.reverse.inFlow x v = H.outFlow x v := rfl

@[simp, grind =] lemma outFlow_reverse (H : MultiDirectedHypergraph V A) (x : A → ℝ) (v : V) :
    H.reverse.outFlow x v = H.inFlow x v := rfl

@[simp, grind =] lemma netFlow_reverse (H : MultiDirectedHypergraph V A) (x : A → ℝ) (v : V) :
    H.reverse.netFlow x v = -H.netFlow x v := by simp [netFlow_def, Finset.sum_neg_distrib]

/-- On `[Fintype A]`, `(H.inMatrix ℝ *ᵥ x) v = H.inFlow x v` for all `x : A → ℝ`. -/
@[simp] theorem mulVec_inMatrix [Fintype A] (H : MultiDirectedHypergraph V A) (x : A → ℝ) (v : V) :
    (H.inMatrix ℝ *ᵥ x) v = H.inFlow x v := by
  simp only [Matrix.mulVec, dotProduct, inMatrix_apply, inFlow_def]; symm
  exact Finset.sum_subset (Finset.subset_univ H.arcs) fun a _ ha ↦ by
    simp [H.inMult_eq_zero_of_notMem_arcs ha]

/-- On `[Fintype A]`, `(H.outMatrix ℝ *ᵥ x) v = H.outFlow x v` for all `x : A → ℝ`. -/
@[simp] theorem mulVec_outMatrix [Fintype A] (H : MultiDirectedHypergraph V A) (x : A → ℝ) (v : V) :
    (H.outMatrix ℝ *ᵥ x) v = H.outFlow x v := H.reverse.mulVec_inMatrix x v

/-- On `[Fintype A]`, `(H.netMatrix ℝ *ᵥ x) v = H.netFlow x v` for all `x : A → ℝ`. -/
@[simp] theorem mulVec_netMatrix [Fintype A] (H : MultiDirectedHypergraph V A) (x : A → ℝ) (v : V) :
    (H.netMatrix ℝ *ᵥ x) v = H.netFlow x v := by
  simp only [Matrix.mulVec, dotProduct, netMatrix_apply, netFlow_def]; symm
  exact Finset.sum_subset (Finset.subset_univ H.arcs) fun a _ ha ↦ by
    simp [H.netMult_eq_zero_of_notMem_arcs ha]

end Basic

/-! ### Subhypergraphs, node-induced restrictions, and arc-spanned subhypergraphs -/

section Subhypergraph
variable {V A : Type*}

/-- `H'` is a *subhypergraph* of `H` if `H'.nodes ⊆ H.nodes`, `H'.arcs ⊆ H.arcs`, and `H'.src` and
`H'.tgt` agree with `H.src` and `H.tgt` on every active hyperarc `a ∈ H'.arcs`. -/
def IsSubhypergraph (H' H : MultiDirectedHypergraph V A) : Prop :=
  H'.nodes ⊆ H.nodes ∧ H'.arcs ⊆ H.arcs ∧
    ∀ ⦃a⦄, a ∈ H'.arcs → H'.src a = H.src a ∧ H'.tgt a = H.tgt a

@[simp, grind =] lemma isSubhypergraph_iff {H' H : MultiDirectedHypergraph V A} :
    H'.IsSubhypergraph H ↔
      H'.nodes ⊆ H.nodes ∧ H'.arcs ⊆ H.arcs ∧
        ∀ ⦃a⦄, a ∈ H'.arcs → H'.src a = H.src a ∧ H'.tgt a = H.tgt a := Iff.rfl

@[refl] theorem IsSubhypergraph.refl (H : MultiDirectedHypergraph V A) : H.IsSubhypergraph H :=
  ⟨Finset.Subset.refl _, Finset.Subset.refl _, fun _ _ ↦ ⟨rfl, rfl⟩⟩

theorem IsSubhypergraph.trans {H₁ H₂ H₃ : MultiDirectedHypergraph V A}
    (h₁₂ : H₁.IsSubhypergraph H₂) (h₂₃ : H₂.IsSubhypergraph H₃) : H₁.IsSubhypergraph H₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.1.trans h₂₃.2.1, fun _ ha ↦
    ⟨(h₁₂.2.2 ha).1.trans (h₂₃.2.2 (h₁₂.2.1 ha)).1,
      (h₁₂.2.2 ha).2.trans (h₂₃.2.2 (h₁₂.2.1 ha)).2⟩⟩

theorem IsSubhypergraph.antisymm {H₁ H₂ : MultiDirectedHypergraph V A}
    (h₁₂ : H₁.IsSubhypergraph H₂) (h₂₁ : H₂.IsSubhypergraph H₁) : H₁ = H₂ := by
  have harcs : H₁.arcs = H₂.arcs := Finset.Subset.antisymm h₁₂.2.1 h₂₁.2.1
  refine MultiDirectedHypergraph.ext (Finset.Subset.antisymm h₁₂.1 h₂₁.1) harcs
    (funext fun a ↦ ?_) (funext fun a ↦ ?_)
  · by_cases ha : a ∈ H₁.arcs
    · exact (h₁₂.2.2 ha).1
    · rw [H₁.src_eq_zero_of_notMem ha, H₂.src_eq_zero_of_notMem (harcs ▸ ha)]
  · by_cases ha : a ∈ H₁.arcs
    · exact (h₁₂.2.2 ha).2
    · rw [H₁.tgt_eq_zero_of_notMem ha, H₂.tgt_eq_zero_of_notMem (harcs ▸ ha)]

/-- Subhypergraph inclusion gives `MultiDirectedHypergraph V A` a partial order. -/
instance instPartialOrder : PartialOrder (MultiDirectedHypergraph V A) where
  le := IsSubhypergraph
  le_refl := IsSubhypergraph.refl
  le_trans _ _ _ := IsSubhypergraph.trans
  le_antisymm _ _ := IsSubhypergraph.antisymm

lemma le_def {H' H : MultiDirectedHypergraph V A} : H' ≤ H ↔ H'.IsSubhypergraph H := Iff.rfl

/-- `MultiDirectedHypergraph.empty` is the bottom element in the subhypergraph order. -/
instance instOrderBot : OrderBot (MultiDirectedHypergraph V A) where
  bot := empty
  bot_le _ := ⟨Finset.empty_subset _, Finset.empty_subset _,
    fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩

@[simp, grind =] lemma bot_eq_empty : (⊥ : MultiDirectedHypergraph V A) = empty := rfl

lemma IsSubhypergraph.inMult_eq {H' H : MultiDirectedHypergraph V A} (h : H' ≤ H) {a : A}
    (ha : a ∈ H'.arcs) (v : V) : H'.inMult v a = H.inMult v a := by
  rw [inMult_def, inMult_def, (h.2.2 ha).1]

lemma IsSubhypergraph.outMult_eq {H' H : MultiDirectedHypergraph V A} (h : H' ≤ H) {a : A}
    (ha : a ∈ H'.arcs) (v : V) : H'.outMult v a = H.outMult v a := by
  rw [outMult_def, outMult_def, (h.2.2 ha).2]

lemma IsSubhypergraph.netMult_eq {H' H : MultiDirectedHypergraph V A} (h : H' ≤ H) {a : A}
    (ha : a ∈ H'.arcs) (v : V) : H'.netMult v a = H.netMult v a := by
  rw [netMult_def, netMult_def, h.outMult_eq ha, h.inMult_eq ha]

/-- Given `N' ⊆ H.nodes` and `A' ⊆ H.arcs` with `H.arcNodes a ⊆ N'` for all `a ∈ A'`, constructs
the unique subhypergraph of `H` with node set `N'` and active arc set `A'`. -/
noncomputable def subhypergraphOf (H : MultiDirectedHypergraph V A) (N' : Finset V) (A' : Finset A)
    (_hN : N' ⊆ H.nodes) (hA : A' ⊆ H.arcs) (hsupp : ∀ a ∈ A', H.arcNodes a ⊆ N') :
    MultiDirectedHypergraph V A where
  nodes := N'; arcs := A'
  src a := @ite _ (a ∈ A') (Classical.dec _) (H.src a) 0
  tgt a := @ite _ (a ∈ A') (Classical.dec _) (H.tgt a) 0
  src_ne_zero a ha := by
    classical rw [Subsingleton.elim (Classical.dec (a ∈ A')) inferInstance,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h ha)]; exact H.src_ne_zero (hA ha)
  tgt_ne_zero a ha := by
    classical rw [Subsingleton.elim (Classical.dec (a ∈ A')) inferInstance,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h ha)]; exact H.tgt_ne_zero (hA ha)
  src_subset_nodes a ha v hv := by
    classical rw [Subsingleton.elim (Classical.dec (a ∈ A')) inferInstance,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h ha)] at hv
    exact hsupp a ha (mem_arcNodes_iff.mpr (Or.inl hv))
  tgt_subset_nodes a ha v hv := by
    classical rw [Subsingleton.elim (Classical.dec (a ∈ A')) inferInstance,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h ha)] at hv
    exact hsupp a ha (mem_arcNodes_iff.mpr (Or.inr hv))
  src_eq_zero_of_notMem a ha := by
    classical rw [Subsingleton.elim (Classical.dec (a ∈ A')) inferInstance,
      ite_eq_right_iff.mpr fun h ↦ False.elim (ha h)]
  tgt_eq_zero_of_notMem a ha := by
    classical rw [Subsingleton.elim (Classical.dec (a ∈ A')) inferInstance,
      ite_eq_right_iff.mpr fun h ↦ False.elim (ha h)]

lemma subhypergraphOf_def (H : MultiDirectedHypergraph V A) (N' : Finset V) (A' : Finset A)
    (hN : N' ⊆ H.nodes) (hA : A' ⊆ H.arcs) (hsupp : ∀ a ∈ A', H.arcNodes a ⊆ N') :
    (H.subhypergraphOf N' A' hN hA hsupp).nodes = N' ∧
      (H.subhypergraphOf N' A' hN hA hsupp).arcs = A' := ⟨rfl, rfl⟩

@[simp, grind =] lemma subhypergraphOf_nodes (H : MultiDirectedHypergraph V A) (N' : Finset V)
    (A' : Finset A) (hN : N' ⊆ H.nodes) (hA : A' ⊆ H.arcs) (hsupp : ∀ a ∈ A', H.arcNodes a ⊆ N') :
    (H.subhypergraphOf N' A' hN hA hsupp).nodes = N' := rfl

@[simp, grind =] lemma subhypergraphOf_arcs (H : MultiDirectedHypergraph V A) (N' : Finset V)
    (A' : Finset A) (hN : N' ⊆ H.nodes) (hA : A' ⊆ H.arcs) (hsupp : ∀ a ∈ A', H.arcNodes a ⊆ N') :
    (H.subhypergraphOf N' A' hN hA hsupp).arcs = A' := rfl

lemma subhypergraphOf_src_of_mem (H : MultiDirectedHypergraph V A) {N' : Finset V} {A' : Finset A}
    {hN : N' ⊆ H.nodes} {hA : A' ⊆ H.arcs} {hsupp : ∀ a ∈ A', H.arcNodes a ⊆ N'} {a : A}
    (ha : a ∈ A') : (H.subhypergraphOf N' A' hN hA hsupp).src a = H.src a := by
  classical
  change @ite _ (a ∈ A') (Classical.dec _) (H.src a) 0 = H.src a
  rw [Subsingleton.elim (Classical.dec (a ∈ A')) inferInstance]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ha)

lemma subhypergraphOf_tgt_of_mem (H : MultiDirectedHypergraph V A) {N' : Finset V} {A' : Finset A}
    {hN : N' ⊆ H.nodes} {hA : A' ⊆ H.arcs} {hsupp : ∀ a ∈ A', H.arcNodes a ⊆ N'} {a : A}
    (ha : a ∈ A') : (H.subhypergraphOf N' A' hN hA hsupp).tgt a = H.tgt a := by
  classical
  change @ite _ (a ∈ A') (Classical.dec _) (H.tgt a) 0 = H.tgt a
  rw [Subsingleton.elim (Classical.dec (a ∈ A')) inferInstance]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ha)

theorem subhypergraphOf_le (H : MultiDirectedHypergraph V A) (N' : Finset V) (A' : Finset A)
    (hN : N' ⊆ H.nodes) (hA : A' ⊆ H.arcs) (hsupp : ∀ a ∈ A', H.arcNodes a ⊆ N') :
    H.subhypergraphOf N' A' hN hA hsupp ≤ H :=
  ⟨hN, hA, fun _ ha ↦ ⟨subhypergraphOf_src_of_mem H ha, subhypergraphOf_tgt_of_mem H ha⟩⟩

/-- The *node-induced* (`M`-restricted) subhypergraph `H.induceNodes M` (`ℋ|_M`), keeping nodes
`H.nodes ∩ M` and active hyperarcs `a ∈ H.arcs` with `H.arcNodes a ⊆ M`. -/
noncomputable def induceNodes (H : MultiDirectedHypergraph V A) (M : Finset V) :
    MultiDirectedHypergraph V A :=
  H.subhypergraphOf
    (@Finset.filter V (· ∈ M) (Classical.decPred _) H.nodes)
    (@Finset.filter A (fun a ↦ H.arcNodes a ⊆ M) (Classical.decPred _) H.arcs)
    (@Finset.filter_subset V _ (Classical.decPred _) H.nodes)
    (@Finset.filter_subset A _ (Classical.decPred _) H.arcs)
    (fun a ha v hv ↦ by
      have ha' := (@Finset.mem_filter A (fun a ↦ H.arcNodes a ⊆ M) (Classical.decPred _)
        H.arcs a).mp ha
      exact (@Finset.mem_filter V (· ∈ M) (Classical.decPred _) H.nodes v).mpr
        ⟨H.arcNodes_subset_nodes a hv, ha'.2 hv⟩)

lemma induceNodes_def (H : MultiDirectedHypergraph V A) (M : Finset V) :
    (H.induceNodes M).nodes = @Finset.filter V (· ∈ M) (Classical.decPred _) H.nodes ∧
      (H.induceNodes M).arcs =
        @Finset.filter A (fun a ↦ H.arcNodes a ⊆ M) (Classical.decPred _) H.arcs := ⟨rfl, rfl⟩

@[simp, grind =] lemma mem_induceNodes_nodes_iff {H : MultiDirectedHypergraph V A} {M : Finset V}
    {v : V} : v ∈ (H.induceNodes M).nodes ↔ v ∈ H.nodes ∧ v ∈ M :=
  @Finset.mem_filter V (· ∈ M) (Classical.decPred _) H.nodes v

@[simp, grind =] lemma mem_induceNodes_arcs_iff {H : MultiDirectedHypergraph V A} {M : Finset V}
    {a : A} : a ∈ (H.induceNodes M).arcs ↔ a ∈ H.arcs ∧ H.arcNodes a ⊆ M :=
  @Finset.mem_filter A (fun a ↦ H.arcNodes a ⊆ M) (Classical.decPred _) H.arcs a

theorem induceNodes_le (H : MultiDirectedHypergraph V A) (M : Finset V) : H.induceNodes M ≤ H :=
  H.subhypergraphOf_le _ _ _ _ _

/-- Universal property of `H.induceNodes M`: `H' ≤ H.induceNodes M ↔ H' ≤ H ∧ H'.nodes ⊆ M`. -/
theorem le_induceNodes_iff {H' H : MultiDirectedHypergraph V A} {M : Finset V} :
    H' ≤ H.induceNodes M ↔ H' ≤ H ∧ H'.nodes ⊆ M := by
  refine ⟨fun h ↦ ⟨h.trans (H.induceNodes_le M),
    fun v hv ↦ (mem_induceNodes_nodes_iff.mp (h.1 hv)).2⟩, fun ⟨h, hM⟩ ↦ ?_⟩
  have harcs : H'.arcs ⊆ (H.induceNodes M).arcs := fun a ha ↦ by
    refine mem_induceNodes_arcs_iff.mpr ⟨h.2.1 ha, fun v hv ↦ hM ?_⟩
    rcases mem_arcNodes_iff.mp hv with hv_src | hv_tgt
    · exact H'.src_subset_nodes ha ((h.2.2 ha).1.symm ▸ hv_src)
    · exact H'.tgt_subset_nodes ha ((h.2.2 ha).2.symm ▸ hv_tgt)
  exact ⟨fun v hv ↦ mem_induceNodes_nodes_iff.mpr ⟨h.1 hv, hM hv⟩, harcs, fun a ha ↦
    ⟨(h.2.2 ha).1.trans (((H.induceNodes_le M).2.2 (harcs ha)).1).symm,
      (h.2.2 ha).2.trans (((H.induceNodes_le M).2.2 (harcs ha)).2).symm⟩⟩

@[gcongr, mono] theorem induceNodes_mono (H : MultiDirectedHypergraph V A) :
    Monotone H.induceNodes := fun _ _ hM ↦
  le_induceNodes_iff.mpr ⟨H.induceNodes_le _,
    fun _ hv ↦ hM (mem_induceNodes_nodes_iff.mp hv).2⟩

/-- Tower law: `(H.induceNodes M).induceNodes M' = H.induceNodes M'` when `M' ⊆ M`. -/
theorem induceNodes_induceNodes {H : MultiDirectedHypergraph V A} {M M' : Finset V} (hM : M' ⊆ M) :
    (H.induceNodes M).induceNodes M' = H.induceNodes M' :=
  le_antisymm
    (le_induceNodes_iff.mpr ⟨((H.induceNodes M).induceNodes_le M').trans (H.induceNodes_le M),
      fun _ hv ↦ (mem_induceNodes_nodes_iff.mp hv).2⟩)
    (le_induceNodes_iff.mpr ⟨le_induceNodes_iff.mpr ⟨H.induceNodes_le M',
      fun _ hv ↦ hM (mem_induceNodes_nodes_iff.mp hv).2⟩,
      fun _ hv ↦ (mem_induceNodes_nodes_iff.mp hv).2⟩)

/-- Inducing `H` on `H.nodes` recovers `H`. -/
@[simp, grind =] theorem induceNodes_nodes_self (H : MultiDirectedHypergraph V A) :
    H.induceNodes H.nodes = H :=
  le_antisymm (H.induceNodes_le H.nodes)
    (le_induceNodes_iff.mpr ⟨le_rfl, Finset.Subset.refl _⟩)

/-- The *arc-spanned subhypergraph* `H.induceArcs A'` (`ℋ⟨A'⟩`), retaining active hyperarcs
`A' ∩ H.arcs` and spanning node set `⋃_{a ∈ A' ∩ H.arcs} H.arcNodes a`. -/
noncomputable def induceArcs (H : MultiDirectedHypergraph V A) (A' : Finset A) :
    MultiDirectedHypergraph V A :=
  let A₀ := @Finset.filter A (· ∈ A') (Classical.decPred _) H.arcs
  H.subhypergraphOf (@Finset.biUnion A V (Classical.decEq V) A₀ H.arcNodes) A₀
    (fun v hv ↦ by
      let _ := Classical.decEq V
      have hv' : v ∈ A₀.biUnion H.arcNodes := by
        simpa [Subsingleton.elim (Classical.decEq V) inferInstance] using hv
      rcases Finset.mem_biUnion.mp hv' with ⟨a, _, hva⟩
      exact H.arcNodes_subset_nodes a hva)
    (@Finset.filter_subset A _ (Classical.decPred _) H.arcs)
    (fun a ha v hv ↦ by
      let _ := Classical.decEq V
      have hmem : v ∈ A₀.biUnion H.arcNodes := Finset.mem_biUnion.mpr ⟨a, ha, hv⟩
      simpa [Subsingleton.elim (Classical.decEq V) inferInstance] using hmem)

lemma induceArcs_def (H : MultiDirectedHypergraph V A) (A' : Finset A) :
    (H.induceArcs A').arcs = @Finset.filter A (· ∈ A') (Classical.decPred _) H.arcs ∧
      (H.induceArcs A').nodes =
        @Finset.biUnion A V (Classical.decEq V) (H.induceArcs A').arcs H.arcNodes := ⟨rfl, rfl⟩

@[simp, grind =] lemma mem_induceArcs_arcs_iff {H : MultiDirectedHypergraph V A} {A' : Finset A}
    {a : A} : a ∈ (H.induceArcs A').arcs ↔ a ∈ H.arcs ∧ a ∈ A' :=
  @Finset.mem_filter A (· ∈ A') (Classical.decPred _) H.arcs a

@[simp, grind =] lemma mem_induceArcs_nodes_iff {H : MultiDirectedHypergraph V A} {A' : Finset A}
    {v : V} : v ∈ (H.induceArcs A').nodes ↔ ∃ a ∈ H.arcs, a ∈ A' ∧ v ∈ H.arcNodes a := by
  let _ := Classical.decEq V
  have h : v ∈ (H.induceArcs A').nodes ↔ v ∈ (H.induceArcs A').arcs.biUnion H.arcNodes := by
    rw [(H.induceArcs_def A').2, Subsingleton.elim (Classical.decEq V) inferInstance]
  rw [h, Finset.mem_biUnion]; simp only [mem_induceArcs_arcs_iff, and_assoc]

theorem induceArcs_le (H : MultiDirectedHypergraph V A) (A' : Finset A) : H.induceArcs A' ≤ H := by
  unfold induceArcs; exact H.subhypergraphOf_le _ _ _ _ _

/-- `H.induceArcs A'` is the least subhypergraph `H' ≤ H` whose active hyperarcs contain
`H.arcs ∩ A'`. -/
theorem induceArcs_le_iff {H H' : MultiDirectedHypergraph V A} (hH' : H' ≤ H) {A' : Finset A} :
    H.induceArcs A' ≤ H' ↔ ∀ a ∈ H.arcs, a ∈ A' → a ∈ H'.arcs := by
  refine ⟨fun h a ha ha' ↦ h.2.1 (mem_induceArcs_arcs_iff.mpr ⟨ha, ha'⟩), fun h ↦ ?_⟩
  have harcs : (H.induceArcs A').arcs ⊆ H'.arcs := fun a ha ↦
    h a (mem_induceArcs_arcs_iff.mp ha).1 (mem_induceArcs_arcs_iff.mp ha).2
  have hnodes : (H.induceArcs A').nodes ⊆ H'.nodes := fun v hv ↦ by
    rcases mem_induceArcs_nodes_iff.mp hv with ⟨a, ha, ha', hv'⟩
    have haH' : a ∈ H'.arcs := h a ha ha'
    rcases mem_arcNodes_iff.mp hv' with hv_src | hv_tgt
    · exact H'.src_subset_nodes haH' ((hH'.2.2 haH').1.symm ▸ hv_src)
    · exact H'.tgt_subset_nodes haH' ((hH'.2.2 haH').2.symm ▸ hv_tgt)
  exact ⟨hnodes, harcs, fun a ha ↦
    ⟨(((H.induceArcs_le A').2.2 ha).1).trans (hH'.2.2 (harcs ha)).1.symm,
      (((H.induceArcs_le A').2.2 ha).2).trans (hH'.2.2 (harcs ha)).2.symm⟩⟩

@[gcongr, mono] theorem induceArcs_mono (H : MultiDirectedHypergraph V A) :
    Monotone H.induceArcs := fun _ _ hA ↦
  (H.induceArcs_le_iff (H.induceArcs_le _)).mpr fun _ ha ha' ↦
    mem_induceArcs_arcs_iff.mpr ⟨ha, hA ha'⟩

/-- Iterated arc-spanning equals arc-spanning on `{a ∈ A' | a ∈ A''}`. -/
theorem induceArcs_induceArcs (H : MultiDirectedHypergraph V A) (A' A'' : Finset A) :
    (H.induceArcs A').induceArcs A'' =
      H.induceArcs (@Finset.filter A (· ∈ A'') (Classical.decPred _) A') := by
  let A₁₂ := @Finset.filter A (· ∈ A'') (Classical.decPred _) A'
  have hmemA : ∀ a : A, a ∈ A₁₂ ↔ a ∈ A' ∧ a ∈ A'' :=
    @Finset.mem_filter A (· ∈ A'') (Classical.decPred _) A'
  have hle : (H.induceArcs A').induceArcs A'' ≤ H :=
    ((H.induceArcs A').induceArcs_le A'').trans (H.induceArcs_le A')
  apply le_antisymm
  · have harcs : ((H.induceArcs A').induceArcs A'').arcs ⊆ (H.induceArcs A₁₂).arcs := fun a ha ↦ by
      rcases mem_induceArcs_arcs_iff.mp ha with ⟨ha1, ha2⟩
      rcases mem_induceArcs_arcs_iff.mp ha1 with ⟨haH, ha1'⟩
      exact mem_induceArcs_arcs_iff.mpr ⟨haH, (hmemA a).mpr ⟨ha1', ha2⟩⟩
    have hnodes : ((H.induceArcs A').induceArcs A'').nodes ⊆ (H.induceArcs A₁₂).nodes :=
      fun v hv ↦ by
        rcases mem_induceArcs_nodes_iff.mp hv with ⟨a, ha1, ha2, hv'⟩
        rcases mem_induceArcs_arcs_iff.mp ha1 with ⟨haH, ha1'⟩
        have hsrc := ((H.induceArcs_le A').2.2 ha1).1
        have htgt := ((H.induceArcs_le A').2.2 ha1).2
        have hvH : v ∈ H.arcNodes a :=
          (mem_arcNodes_iff.mp hv').elim (fun hs ↦ mem_arcNodes_iff.mpr (Or.inl (hsrc ▸ hs)))
            fun ht ↦ mem_arcNodes_iff.mpr (Or.inr (htgt ▸ ht))
        exact mem_induceArcs_nodes_iff.mpr ⟨a, haH, (hmemA a).mpr ⟨ha1', ha2⟩, hvH⟩
    exact ⟨hnodes, harcs, fun a ha ↦
      ⟨((hle.2.2 ha).1).trans (((H.induceArcs_le A₁₂).2.2 (harcs ha)).1).symm,
        ((hle.2.2 ha).2).trans (((H.induceArcs_le A₁₂).2.2 (harcs ha)).2).symm⟩⟩
  · refine (H.induceArcs_le_iff hle).mpr fun a ha ha_inter ↦ ?_
    rcases (hmemA a).mp ha_inter with ⟨ha', ha''⟩
    exact mem_induceArcs_arcs_iff.mpr ⟨mem_induceArcs_arcs_iff.mpr ⟨ha, ha'⟩, ha''⟩

/-- Input flow on `H' ≤ H` equals `H.inFlow` applied to `(H'.arcs : Set A).indicator x`. -/
theorem IsSubhypergraph.inFlow_eq_indicator {H' H : MultiDirectedHypergraph V A} (h : H' ≤ H)
    (x : A → ℝ) (v : V) : H'.inFlow x v = H.inFlow ((H'.arcs : Set A).indicator x) v := by
  classical rw [inFlow_def, inFlow_def]
  have h1 : ∑ a ∈ H'.arcs, (H'.inMult v a : ℝ) * x a =
      ∑ a ∈ H'.arcs, (H.inMult v a : ℝ) * (H'.arcs : Set A).indicator x a :=
    Finset.sum_congr rfl fun a ha ↦ by rw [Set.indicator_of_mem ha, h.inMult_eq ha]
  rw [h1]; exact Finset.sum_subset h.2.1 fun a _ ha' ↦ by simp [Set.indicator_of_notMem ha']

/-- Output flow on `H' ≤ H` equals `H.outFlow` applied to `(H'.arcs : Set A).indicator x`. -/
theorem IsSubhypergraph.outFlow_eq_indicator {H' H : MultiDirectedHypergraph V A} (h : H' ≤ H)
    (x : A → ℝ) (v : V) : H'.outFlow x v = H.outFlow ((H'.arcs : Set A).indicator x) v := by
  classical rw [outFlow_def, outFlow_def]
  have h1 : ∑ a ∈ H'.arcs, (H'.outMult v a : ℝ) * x a =
      ∑ a ∈ H'.arcs, (H.outMult v a : ℝ) * (H'.arcs : Set A).indicator x a :=
    Finset.sum_congr rfl fun a ha ↦ by rw [Set.indicator_of_mem ha, h.outMult_eq ha]
  rw [h1]; exact Finset.sum_subset h.2.1 fun a _ ha' ↦ by simp [Set.indicator_of_notMem ha']

/-- Net flow on `H' ≤ H` equals `H.netFlow` applied to `(H'.arcs : Set A).indicator x`. -/
theorem IsSubhypergraph.netFlow_eq_indicator {H' H : MultiDirectedHypergraph V A} (h : H' ≤ H)
    (x : A → ℝ) (v : V) : H'.netFlow x v = H.netFlow ((H'.arcs : Set A).indicator x) v := by
  rw [netFlow_eq_outFlow_sub_inFlow, netFlow_eq_outFlow_sub_inFlow, h.outFlow_eq_indicator,
    h.inFlow_eq_indicator]

end Subhypergraph

/-! ### Bipartite Levi digraph, symmetric Levi graph, and connected component decomposition -/

section LeviAndComponents
variable {V A : Type*}

/-- The *bipartite Levi incidence digraph* `𝒢(H) : Digraph (V ⊕ A)` of `H`, with an arc
`Sum.inl v → Sum.inr a` when `0 < H.inMult v a` and `Sum.inr a → Sum.inl v` when
`0 < H.outMult v a`. -/
def bipartiteDigraph (H : MultiDirectedHypergraph V A) : Digraph (V ⊕ A) where
  Adj
    | Sum.inl v, Sum.inr a => 0 < H.inMult v a
    | Sum.inr a, Sum.inl v => 0 < H.outMult v a
    | _, _ => False

lemma bipartiteDigraph_def (H : MultiDirectedHypergraph V A) :
    H.bipartiteDigraph.Adj = fun u w ↦ match u, w with
      | Sum.inl v, Sum.inr a => 0 < H.inMult v a | Sum.inr a, Sum.inl v => 0 < H.outMult v a
      | _, _ => False := rfl

@[simp, grind =] lemma bipartiteDigraph_adj_inl_inr (H : MultiDirectedHypergraph V A)
    (v : V) (a : A) :
    H.bipartiteDigraph.Adj (Sum.inl v) (Sum.inr a) ↔ v ∈ H.src a := inMult_pos_iff

@[simp, grind =] lemma bipartiteDigraph_adj_inr_inl (H : MultiDirectedHypergraph V A)
    (a : A) (v : V) :
    H.bipartiteDigraph.Adj (Sum.inr a) (Sum.inl v) ↔ v ∈ H.tgt a := outMult_pos_iff

@[simp] lemma not_bipartiteDigraph_adj_inl_inl (H : MultiDirectedHypergraph V A) (v₁ v₂ : V) :
    ¬ H.bipartiteDigraph.Adj (Sum.inl v₁) (Sum.inl v₂) := id

@[simp] lemma not_bipartiteDigraph_adj_inr_inr (H : MultiDirectedHypergraph V A) (a₁ a₂ : A) :
    ¬ H.bipartiteDigraph.Adj (Sum.inr a₁) (Sum.inr a₂) := id

/-- `H.bipartiteDigraph` is always loopless. -/
theorem isLoopless_bipartiteDigraph (H : MultiDirectedHypergraph V A) :
    H.bipartiteDigraph.IsLoopless := fun u ↦ by cases u <;> exact id

/-- Arc reversal on `H` induces digraph converse on `H.bipartiteDigraph`. -/
@[simp, grind =] theorem bipartiteDigraph_reverse (H : MultiDirectedHypergraph V A) :
    H.reverse.bipartiteDigraph = H.bipartiteDigraph.reverse := by
  ext u w; cases u <;> cases w <;> simp

/-- The *symmetric Levi incidence graph* `L(H) : SimpleGraph (V ⊕ A)` of `H`, in which `Sum.inl v`
and `Sum.inr a` are adjacent iff `v ∈ H.src a ∨ v ∈ H.tgt a`. -/
def leviGraph (H : MultiDirectedHypergraph V A) : SimpleGraph (V ⊕ A) where
  Adj | Sum.inl v, Sum.inr a | Sum.inr a, Sum.inl v => v ∈ H.src a ∨ v ∈ H.tgt a | _, _ => False
  symm := ⟨fun u w ↦ by cases u <;> cases w <;> exact id⟩
  loopless := ⟨fun u ↦ by cases u <;> exact id⟩

lemma leviGraph_def (H : MultiDirectedHypergraph V A) :
    H.leviGraph.Adj = fun u w ↦ match u, w with
      | Sum.inl v, Sum.inr a | Sum.inr a, Sum.inl v => v ∈ H.src a ∨ v ∈ H.tgt a
      | _, _ => False := rfl

@[simp, grind =] lemma leviGraph_adj_inl_inr (H : MultiDirectedHypergraph V A) (v : V) (a : A) :
    H.leviGraph.Adj (Sum.inl v) (Sum.inr a) ↔ v ∈ H.src a ∨ v ∈ H.tgt a := Iff.rfl

@[simp, grind =] lemma leviGraph_adj_inr_inl (H : MultiDirectedHypergraph V A) (a : A) (v : V) :
    H.leviGraph.Adj (Sum.inr a) (Sum.inl v) ↔ v ∈ H.src a ∨ v ∈ H.tgt a := Iff.rfl

@[simp] lemma not_leviGraph_adj_inl_inl (H : MultiDirectedHypergraph V A) (v₁ v₂ : V) :
    ¬ H.leviGraph.Adj (Sum.inl v₁) (Sum.inl v₂) := id

@[simp] lemma not_leviGraph_adj_inr_inr (H : MultiDirectedHypergraph V A) (a₁ a₂ : A) :
    ¬ H.leviGraph.Adj (Sum.inr a₁) (Sum.inr a₂) := id

/-- Adjacency in `H.leviGraph` is the symmetric closure of adjacency in `H.bipartiteDigraph`. -/
theorem leviGraph_adj_iff_bipartiteDigraph (H : MultiDirectedHypergraph V A) (u w : V ⊕ A) :
    H.leviGraph.Adj u w ↔ H.bipartiteDigraph.Adj u w ∨ H.bipartiteDigraph.Adj w u := by
  cases u <;> cases w <;> simp [or_comm]

/-- `H.leviGraph` equals the inclusive underlying simple graph of `H.bipartiteDigraph`. -/
@[simp] theorem toSimpleGraphInclusive_bipartiteDigraph (H : MultiDirectedHypergraph V A) :
    H.bipartiteDigraph.toSimpleGraphInclusive = H.leviGraph := by
  ext u w; rw [H.leviGraph_adj_iff_bipartiteDigraph]
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  exact ⟨fun h ↦ h.2, fun h ↦
    ⟨h.elim H.isLoopless_bipartiteDigraph.ne_of_adj
      fun hwu ↦ (H.isLoopless_bipartiteDigraph.ne_of_adj hwu).symm, h⟩⟩

@[simp, grind =] theorem leviGraph_reverse (H : MultiDirectedHypergraph V A) :
    H.reverse.leviGraph = H.leviGraph := by ext u w; cases u <;> cases w <;> simp [or_comm]

/-- A finite-indexed family `(I, C)` of subhypergraphs of `H` is a *component family* of `H` if
each `C i ≤ H`, `(C i).nodes` pairwise-disjointly partitions `H.nodes`, `(C i).arcs`
pairwise-disjointly partitions `H.arcs`, and all cross-component multiplicities vanish. -/
structure IsComponentFamily {ι : Type*} (H : MultiDirectedHypergraph V A) (I : Finset ι)
    (C : ι → MultiDirectedHypergraph V A) : Prop where
  /-- Every member `C i` for `i ∈ I` is a subhypergraph of `H`. -/
  subhypergraph : ∀ i ∈ I, C i ≤ H
  /-- Distinct members of `I` have disjoint node sets. -/
  pairwiseDisjoint_nodes : (I : Set ι).PairwiseDisjoint fun i ↦ (C i).nodes
  /-- Distinct members of `I` have disjoint active arc sets. -/
  pairwiseDisjoint_arcs : (I : Set ι).PairwiseDisjoint fun i ↦ (C i).arcs
  /-- The union of `(C i).nodes` over `i ∈ I` equals `H.nodes`. -/
  biUnion_nodes : @Finset.biUnion ι V (Classical.decEq V) I (fun i ↦ (C i).nodes) = H.nodes
  /-- The union of `(C i).arcs` over `i ∈ I` equals `H.arcs`. -/
  biUnion_arcs : @Finset.biUnion ι A (Classical.decEq A) I (fun i ↦ (C i).arcs) = H.arcs
  /-- Cross-component input multiplicities vanish. -/
  inMult_eq_zero_of_ne : ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → i ≠ j →
    ∀ ⦃v⦄, v ∈ (C i).nodes → ∀ ⦃a⦄, a ∈ (C j).arcs → H.inMult v a = 0
  /-- Cross-component output multiplicities vanish. -/
  outMult_eq_zero_of_ne : ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → i ≠ j →
    ∀ ⦃v⦄, v ∈ (C i).nodes → ∀ ⦃a⦄, a ∈ (C j).arcs → H.outMult v a = 0

/-- The subhypergraph `H.componentSubhypergraph c` cut out by a connected component `c` of
`H.leviGraph`. -/
noncomputable def componentSubhypergraph (H : MultiDirectedHypergraph V A)
    (c : H.leviGraph.ConnectedComponent) : MultiDirectedHypergraph V A :=
  H.subhypergraphOf
    (@Finset.filter V (fun v ↦ H.leviGraph.connectedComponentMk (Sum.inl v) = c)
      (Classical.decPred _) H.nodes)
    (@Finset.filter A (fun a ↦ H.leviGraph.connectedComponentMk (Sum.inr a) = c)
      (Classical.decPred _) H.arcs)
    (@Finset.filter_subset V _ (Classical.decPred _) H.nodes)
    (@Finset.filter_subset A _ (Classical.decPred _) H.arcs)
    (fun a ha v hv ↦ by
      have ha' := (@Finset.mem_filter A (fun a ↦ H.leviGraph.connectedComponentMk (Sum.inr a) = c)
        (Classical.decPred _) H.arcs a).mp ha
      have hadj : H.leviGraph.Adj (Sum.inl v) (Sum.inr a) := mem_arcNodes_iff.mp hv
      exact (@Finset.mem_filter V (fun v ↦ H.leviGraph.connectedComponentMk (Sum.inl v) = c)
        (Classical.decPred _) H.nodes v).mpr
        ⟨H.arcNodes_subset_nodes a hv, (SimpleGraph.ConnectedComponent.eq.mpr
          hadj.reachable).trans ha'.2⟩)

lemma componentSubhypergraph_def (H : MultiDirectedHypergraph V A)
    (c : H.leviGraph.ConnectedComponent) :
    (H.componentSubhypergraph c).nodes =
        @Finset.filter V (fun v ↦ H.leviGraph.connectedComponentMk (Sum.inl v) = c)
          (Classical.decPred _) H.nodes ∧
      (H.componentSubhypergraph c).arcs =
        @Finset.filter A (fun a ↦ H.leviGraph.connectedComponentMk (Sum.inr a) = c)
          (Classical.decPred _) H.arcs := ⟨rfl, rfl⟩

@[simp, grind =] lemma mem_componentSubhypergraph_nodes_iff {H : MultiDirectedHypergraph V A}
    {c : H.leviGraph.ConnectedComponent} {v : V} :
    v ∈ (H.componentSubhypergraph c).nodes ↔
      v ∈ H.nodes ∧ H.leviGraph.connectedComponentMk (Sum.inl v) = c :=
  @Finset.mem_filter V (fun v ↦ H.leviGraph.connectedComponentMk (Sum.inl v) = c)
    (Classical.decPred _) H.nodes v

@[simp, grind =] lemma mem_componentSubhypergraph_arcs_iff {H : MultiDirectedHypergraph V A}
    {c : H.leviGraph.ConnectedComponent} {a : A} :
    a ∈ (H.componentSubhypergraph c).arcs ↔
      a ∈ H.arcs ∧ H.leviGraph.connectedComponentMk (Sum.inr a) = c :=
  @Finset.mem_filter A (fun a ↦ H.leviGraph.connectedComponentMk (Sum.inr a) = c)
    (Classical.decPred _) H.arcs a

theorem componentSubhypergraph_le (H : MultiDirectedHypergraph V A)
    (c : H.leviGraph.ConnectedComponent) : H.componentSubhypergraph c ≤ H :=
  H.subhypergraphOf_le _ _ _ _ _

/-- The finite set `H.activeComponents` of Levi connected components intersecting `H.nodes`. -/
noncomputable def activeComponents (H : MultiDirectedHypergraph V A) :
    Finset H.leviGraph.ConnectedComponent :=
  @Finset.image V H.leviGraph.ConnectedComponent (Classical.decEq _)
    (fun v ↦ H.leviGraph.connectedComponentMk (Sum.inl v)) H.nodes

lemma activeComponents_def (H : MultiDirectedHypergraph V A) :
    H.activeComponents =
      @Finset.image V H.leviGraph.ConnectedComponent (Classical.decEq _)
        (fun v ↦ H.leviGraph.connectedComponentMk (Sum.inl v)) H.nodes := rfl

@[simp, grind =] lemma mem_activeComponents_iff {H : MultiDirectedHypergraph V A}
    {c : H.leviGraph.ConnectedComponent} :
    c ∈ H.activeComponents ↔
      ∃ v ∈ H.nodes, H.leviGraph.connectedComponentMk (Sum.inl v) = c :=
  @Finset.mem_image V H.leviGraph.ConnectedComponent (Classical.decEq _)
    (fun v ↦ H.leviGraph.connectedComponentMk (Sum.inl v)) H.nodes c

/-- Every active hyperarc's Levi component belongs to `H.activeComponents`. -/
theorem connectedComponentMk_inr_mem_activeComponents {H : MultiDirectedHypergraph V A} {a : A}
    (ha : a ∈ H.arcs) :
    H.leviGraph.connectedComponentMk (Sum.inr a) ∈ H.activeComponents := by
  obtain ⟨v, hv, hpos⟩ := H.exists_inMult_pos_of_mem_arcs ha
  have hadj : H.leviGraph.Adj (Sum.inl v) (Sum.inr a) := Or.inl (inMult_pos_iff.mp hpos)
  exact mem_activeComponents_iff.mpr
    ⟨v, hv, SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable⟩

/-- Every active component `c ∈ H.activeComponents` has nonempty node set. -/
theorem componentSubhypergraph_nodes_nonempty {H : MultiDirectedHypergraph V A}
    {c : H.leviGraph.ConnectedComponent} (hc : c ∈ H.activeComponents) :
    ((H.componentSubhypergraph c).nodes).Nonempty := by
  rcases mem_activeComponents_iff.mp hc with ⟨v, hv, hvc⟩
  exact ⟨v, mem_componentSubhypergraph_nodes_iff.mpr ⟨hv, hvc⟩⟩

/-- **Weakly connected component decomposition.** `H.componentSubhypergraph` over
`H.activeComponents` forms a valid `IsComponentFamily` of `H`. -/
theorem isComponentFamily_activeComponents (H : MultiDirectedHypergraph V A) :
    H.IsComponentFamily H.activeComponents H.componentSubhypergraph where
  subhypergraph c _ := H.componentSubhypergraph_le c
  pairwiseDisjoint_nodes c₁ _ c₂ _ hne := Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
    hne ((mem_componentSubhypergraph_nodes_iff.mp hv₁).2.symm.trans
      (mem_componentSubhypergraph_nodes_iff.mp hv₂).2)
  pairwiseDisjoint_arcs c₁ _ c₂ _ hne := Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦
    hne ((mem_componentSubhypergraph_arcs_iff.mp ha₁).2.symm.trans
      (mem_componentSubhypergraph_arcs_iff.mp ha₂).2)
  biUnion_nodes := by
    let _ := Classical.decEq V; rw [Subsingleton.elim (Classical.decEq V) inferInstance]
    ext v; rw [Finset.mem_biUnion]
    simp only [mem_activeComponents_iff, mem_componentSubhypergraph_nodes_iff]
    exact ⟨fun ⟨_, _, hv, _⟩ ↦ hv, fun hv ↦ ⟨_, ⟨v, hv, rfl⟩, hv, rfl⟩⟩
  biUnion_arcs := by
    let _ := Classical.decEq A; rw [Subsingleton.elim (Classical.decEq A) inferInstance]
    ext a; rw [Finset.mem_biUnion]; simp only [mem_componentSubhypergraph_arcs_iff]
    exact ⟨fun ⟨_, _, ha, _⟩ ↦ ha,
      fun ha ↦ ⟨_, H.connectedComponentMk_inr_mem_activeComponents ha, ha, rfl⟩⟩
  inMult_eq_zero_of_ne c₁ _ c₂ _ hne v hv a ha := by
    rw [inMult_eq_zero_iff]; intro hvsrc
    have hadj : H.leviGraph.Adj (Sum.inl v) (Sum.inr a) := Or.inl hvsrc
    have heq := SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
    rw [(mem_componentSubhypergraph_nodes_iff.mp hv).2,
      (mem_componentSubhypergraph_arcs_iff.mp ha).2] at heq; exact hne heq
  outMult_eq_zero_of_ne c₁ _ c₂ _ hne v hv a ha := by
    rw [outMult_eq_zero_iff]; intro hvtgt
    have hadj : H.leviGraph.Adj (Sum.inl v) (Sum.inr a) := Or.inr hvtgt
    have heq := SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
    rw [(mem_componentSubhypergraph_nodes_iff.mp hv).2,
      (mem_componentSubhypergraph_arcs_iff.mp ha).2] at heq; exact hne heq

/-- Global additive decomposition of `H.inFlow` across any `IsComponentFamily`. -/
theorem IsComponentFamily.sum_inFlow_eq {ι : Type*} {H : MultiDirectedHypergraph V A}
    {I : Finset ι} {C : ι → MultiDirectedHypergraph V A} (hC : H.IsComponentFamily I C)
    (x : A → ℝ) (v : V) :
    ∑ i ∈ I, (C i).inFlow x v = H.inFlow x v := by
  let _ := Classical.decEq A
  have hbi : I.biUnion (fun i ↦ (C i).arcs) = H.arcs := by
    simpa [Subsingleton.elim (Classical.decEq A) inferInstance] using hC.biUnion_arcs
  rw [inFlow_def, ← hbi, Finset.sum_biUnion hC.pairwiseDisjoint_arcs]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inFlow_def]
  exact Finset.sum_congr rfl fun a ha ↦ by rw [(hC.subhypergraph i hi).inMult_eq ha]

/-- Global additive decomposition of `H.outFlow` across any `IsComponentFamily`. -/
theorem IsComponentFamily.sum_outFlow_eq {ι : Type*} {H : MultiDirectedHypergraph V A}
    {I : Finset ι} {C : ι → MultiDirectedHypergraph V A} (hC : H.IsComponentFamily I C)
    (x : A → ℝ) (v : V) :
    ∑ i ∈ I, (C i).outFlow x v = H.outFlow x v := by
  let _ := Classical.decEq A
  have hbi : I.biUnion (fun i ↦ (C i).arcs) = H.arcs := by
    simpa [Subsingleton.elim (Classical.decEq A) inferInstance] using hC.biUnion_arcs
  rw [outFlow_def, ← hbi, Finset.sum_biUnion hC.pairwiseDisjoint_arcs]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [outFlow_def]
  exact Finset.sum_congr rfl fun a ha ↦ by rw [(hC.subhypergraph i hi).outMult_eq ha]

/-- Global additive decomposition of `H.netFlow` across any `IsComponentFamily`. -/
theorem IsComponentFamily.sum_netFlow_eq {ι : Type*} {H : MultiDirectedHypergraph V A}
    {I : Finset ι} {C : ι → MultiDirectedHypergraph V A} (hC : H.IsComponentFamily I C)
    (x : A → ℝ) (v : V) :
    ∑ i ∈ I, (C i).netFlow x v = H.netFlow x v := by
  simp only [netFlow_eq_outFlow_sub_inFlow, Finset.sum_sub_distrib, hC.sum_outFlow_eq,
    hC.sum_inFlow_eq]

/-- **Componentwise input-flow decoupling.** On `(C i).nodes`, `(C i).inFlow x v = H.inFlow x v`. -/
theorem IsComponentFamily.inFlow_eq_of_mem {ι : Type*} {H : MultiDirectedHypergraph V A}
    {I : Finset ι} {C : ι → MultiDirectedHypergraph V A} (hC : H.IsComponentFamily I C)
    {i : ι} (hi : i ∈ I) {v : V} (hv : v ∈ (C i).nodes) (x : A → ℝ) :
    (C i).inFlow x v = H.inFlow x v := by
  rw [← hC.sum_inFlow_eq x v]; symm
  refine Finset.sum_eq_single i (fun j hj hji ↦ ?_) (fun hni ↦ False.elim (hni hi))
  rw [inFlow_def]; refine Finset.sum_eq_zero fun a ha ↦ ?_
  rw [(hC.subhypergraph j hj).inMult_eq ha, hC.inMult_eq_zero_of_ne hi hj hji.symm hv ha]; simp

/-- **Componentwise output-flow decoupling.** On `(C i).nodes`,
`(C i).outFlow x v = H.outFlow x v`. -/
theorem IsComponentFamily.outFlow_eq_of_mem {ι : Type*} {H : MultiDirectedHypergraph V A}
    {I : Finset ι} {C : ι → MultiDirectedHypergraph V A} (hC : H.IsComponentFamily I C)
    {i : ι} (hi : i ∈ I) {v : V} (hv : v ∈ (C i).nodes) (x : A → ℝ) :
    (C i).outFlow x v = H.outFlow x v := by
  rw [← hC.sum_outFlow_eq x v]; symm
  refine Finset.sum_eq_single i (fun j hj hji ↦ ?_) (fun hni ↦ False.elim (hni hi))
  rw [outFlow_def]; refine Finset.sum_eq_zero fun a ha ↦ ?_
  rw [(hC.subhypergraph j hj).outMult_eq ha, hC.outMult_eq_zero_of_ne hi hj hji.symm hv ha]; simp

/-- **Componentwise net-flow decoupling.** On `(C i).nodes`,
`(C i).netFlow x v = H.netFlow x v`. -/
theorem IsComponentFamily.netFlow_eq_of_mem {ι : Type*} {H : MultiDirectedHypergraph V A}
    {I : Finset ι} {C : ι → MultiDirectedHypergraph V A} (hC : H.IsComponentFamily I C)
    {i : ι} (hi : i ∈ I) {v : V} (hv : v ∈ (C i).nodes) (x : A → ℝ) :
    (C i).netFlow x v = H.netFlow x v := by
  rw [netFlow_eq_outFlow_sub_inFlow, netFlow_eq_outFlow_sub_inFlow,
    hC.outFlow_eq_of_mem hi hv, hC.inFlow_eq_of_mem hi hv]

end LeviAndComponents

/-! ### Positive vs nonnegative net-flow equivalence and Stiemke conservation duality -/

section NetFlowDuality
variable {V A : Type*}

/-- **Positive vs nonnegative net-flow equivalence (global positivity form).** -/
theorem exists_pos_all_netFlow_iff_exists_nonneg (H : MultiDirectedHypergraph V A) (M : Finset V) :
    (∃ x : A → ℝ, (∀ a : A, 0 < x a) ∧ ∀ v ∈ M, 0 < H.netFlow x v) ↔
      ∃ x : A → ℝ, (∀ a ∈ H.arcs, 0 ≤ x a) ∧ ∀ v ∈ M, 0 < H.netFlow x v := by
  refine ⟨fun ⟨x, hx, hM⟩ ↦ ⟨x, fun a _ ↦ (hx a).le, hM⟩, fun ⟨x, hx, hM⟩ ↦ ?_⟩
  classical
  rcases M.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, fun _ hv ↦ False.elim (Finset.notMem_empty _ hv)⟩
  · let δ : ℝ := M.inf' hne (H.netFlow x)
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr hM
    have hδ_le : ∀ v ∈ M, δ ≤ H.netFlow x v := fun v hv ↦ Finset.inf'_le (H.netFlow x) hv
    let u : A → ℝ := fun _ ↦ 1
    let B : ℝ := M.sup' hne fun v ↦ |H.netFlow u v|
    have hB_nonneg : 0 ≤ B := by
      rcases hne with ⟨v₀, hv₀⟩
      exact (abs_nonneg _).trans (Finset.le_sup' (fun v ↦ |H.netFlow u v|) hv₀)
    have hB_ge : ∀ v ∈ M, |H.netFlow u v| ≤ B := fun v hv ↦
      Finset.le_sup' (fun v ↦ |H.netFlow u v|) hv
    let ε : ℝ := δ / (2 * (B + 1))
    have hε_pos : 0 < ε := div_pos hδ_pos (by linarith)
    let x' : A → ℝ := fun a ↦ if a ∈ H.arcs then x a + ε else 1
    refine ⟨x', fun a ↦ ?_, fun v hv ↦ ?_⟩
    · simp only [x']; split_ifs with ha
      · linarith [hx a ha]
      · exact zero_lt_one
    · have hcongr : H.netFlow x' v = H.netFlow (x + ε • u) v :=
        H.netFlow_congr (fun a ha ↦ by simp [x', ha, u]) v
      rw [hcongr, H.netFlow_add, H.netFlow_smul]
      have habs : -B ≤ H.netFlow u v := (neg_le_neg (hB_ge v hv)).trans (neg_abs_le _)
      have hmul : -(ε * B) ≤ ε * H.netFlow u v := by
        have := mul_le_mul_of_nonneg_left habs hε_pos.le; linarith
      have hεB : ε * B < δ / 2 := by
        have hlt : ε * B < ε * (B + 1) := by nlinarith
        have heq : ε * (B + 1) = δ / 2 := by dsimp [ε]; field_simp
        linarith
      linarith [hδ_le v hv]

/-- **Positive vs nonnegative net-flow equivalence (active-arc positivity form).** -/
theorem exists_pos_netFlow_iff_exists_nonneg (H : MultiDirectedHypergraph V A) (M : Finset V) :
    (∃ x : A → ℝ, (∀ a ∈ H.arcs, 0 < x a) ∧ ∀ v ∈ M, 0 < H.netFlow x v) ↔
      ∃ x : A → ℝ, (∀ a ∈ H.arcs, 0 ≤ x a) ∧ ∀ v ∈ M, 0 < H.netFlow x v :=
  ⟨fun ⟨x, hx, hM⟩ ↦ ⟨x, fun a ha ↦ (hx a ha).le, hM⟩, fun h ↦ by
    obtain ⟨x, hx, hM⟩ := (H.exists_pos_all_netFlow_iff_exists_nonneg M).mpr h
    exact ⟨x, fun a _ ↦ hx a, hM⟩⟩

/-- **Gordan–Stiemke–Farkas theorem of the alternative (nonnegative intensity form).** -/
theorem exists_nonneg_pos_netFlow_iff_not_exists_semipos_conservation
    (H : MultiDirectedHypergraph V A) (M : Finset V) :
    (∃ x : A → ℝ, (∀ a ∈ H.arcs, 0 ≤ x a) ∧ ∀ v ∈ M, 0 < H.netFlow x v) ↔
      ¬ ∃ y : V → ℝ, (∀ v ∈ M, 0 ≤ y v) ∧ (∃ v ∈ M, 0 < y v) ∧
          ∀ a ∈ H.arcs, ∑ v ∈ M, y v * (H.netMult v a : ℝ) ≤ 0 := by
  classical
  constructor
  · rintro ⟨x, hx, hnet⟩ ⟨y, hy_nonneg, ⟨v₀, hv₀, hyv₀⟩, hcons⟩
    have hsum_pos : 0 < ∑ v ∈ M, y v * H.netFlow x v :=
      Finset.sum_pos' (fun v hv ↦ mul_nonneg (hy_nonneg v hv) (hnet v hv).le)
        ⟨v₀, hv₀, mul_pos hyv₀ (hnet v₀ hv₀)⟩
    have hswap : ∑ v ∈ M, y v * H.netFlow x v =
        ∑ a ∈ H.arcs, (∑ v ∈ M, y v * (H.netMult v a : ℝ)) * x a := by
      simp_rw [netFlow_def, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    have hsum_nonpos : ∑ a ∈ H.arcs, (∑ v ∈ M, y v * (H.netMult v a : ℝ)) * x a ≤ 0 :=
      Finset.sum_nonpos fun a ha ↦ mul_nonpos_of_nonpos_of_nonneg (hcons a ha) (hx a ha)
    linarith
  · intro hno_dual
    let Qsub : Matrix M H.arcs ℝ := Matrix.of fun v a ↦ -(H.netMult v.val a.val : ℝ)
    let b : M → ℝ := fun _ ↦ -1
    have hfeas : ∃ xhat : H.arcs → ℝ, 0 ≤ xhat ∧ Qsub *ᵥ xhat ≤ b := by
      rw [Qsub.exists_nonneg_mulVec_le_iff b]
      intro yhat hyhat hQhat; by_contra hlt; push Not at hlt
      have hsum_pos : 0 < ∑ v : M, yhat v := by
        have hdot : b ⬝ᵥ yhat = -∑ v : M, yhat v := by simp [b, dotProduct, Finset.sum_neg_distrib]
        linarith
      have hex_pos : ∃ v₀ : M, 0 < yhat v₀ := by
        by_contra hall; push Not at hall
        linarith [Finset.sum_nonpos fun v (_ : v ∈ Finset.univ) ↦ hall v]
      rcases hex_pos with ⟨v₀, hyv₀⟩
      let y : V → ℝ := fun v ↦ if hv : v ∈ M then yhat ⟨v, hv⟩ else 0
      apply hno_dual
      refine ⟨y, fun v hv ↦ by simp only [y, hv, ↓reduceDIte]; exact hyhat ⟨v, hv⟩,
        ⟨v₀.val, v₀.property, by simp only [y, v₀.property, ↓reduceDIte]; exact hyv₀⟩, fun a ha ↦
            ?_⟩
      have hQa : 0 ≤ (Qsubᵀ *ᵥ yhat) ⟨a, ha⟩ := hQhat ⟨a, ha⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Qsub, Matrix.of_apply,
        neg_mul, Finset.sum_neg_distrib, Left.nonneg_neg_iff] at hQa
      have hsum_eq : ∑ v ∈ M, y v * (H.netMult v a : ℝ) =
          ∑ v : M, (H.netMult v.val a : ℝ) * yhat v := by
        rw [← Finset.sum_attach M]
        exact Finset.sum_congr rfl fun v _ ↦ by simp [y, v.property, mul_comm]
      rwa [hsum_eq]
    obtain ⟨xhat, hxhat, hQx⟩ := hfeas
    let x : A → ℝ := fun a ↦ if ha : a ∈ H.arcs then xhat ⟨a, ha⟩ else 0
    refine ⟨x, fun a ha ↦ by simp only [x, ha, ↓reduceDIte]; exact hxhat ⟨a, ha⟩, fun v hv ↦ ?_⟩
    have hv' := hQx ⟨v, hv⟩
    simp only [Matrix.mulVec, dotProduct, Qsub, Matrix.of_apply, b, neg_mul,
      Finset.sum_neg_distrib] at hv'
    have hsum_eq : H.netFlow x v = ∑ a : H.arcs, (H.netMult v a.val : ℝ) * xhat a := by
      rw [netFlow_def, ← Finset.sum_attach H.arcs]
      exact Finset.sum_congr rfl fun a _ ↦ by simp [x, a.property]
    linarith

/-- **Gordan–Stiemke–Farkas theorem of the alternative (strictly positive intensity form).** -/
theorem exists_pos_netFlow_iff_not_exists_semipos_conservation
    (H : MultiDirectedHypergraph V A) (M : Finset V) :
    (∃ x : A → ℝ, (∀ a ∈ H.arcs, 0 < x a) ∧ ∀ v ∈ M, 0 < H.netFlow x v) ↔
      ¬ ∃ y : V → ℝ, (∀ v ∈ M, 0 ≤ y v) ∧ (∃ v ∈ M, 0 < y v) ∧
          ∀ a ∈ H.arcs, ∑ v ∈ M, y v * (H.netMult v a : ℝ) ≤ 0 :=
  (H.exists_pos_netFlow_iff_exists_nonneg M).trans
    (H.exists_nonneg_pos_netFlow_iff_not_exists_semipos_conservation M)

/-- **Global conservation-law obstruction.** -/
theorem not_exists_nonneg_pos_netFlow_of_pos_conservation {H : MultiDirectedHypergraph V A}
    (hne : H.nodes.Nonempty) {y : V → ℝ} (hy : ∀ v ∈ H.nodes, 0 < y v)
    (hcons : ∀ a ∈ H.arcs, ∑ v ∈ H.nodes, y v * (H.netMult v a : ℝ) ≤ 0) :
    ¬ ∃ x : A → ℝ, (∀ a ∈ H.arcs, 0 ≤ x a) ∧ ∀ v ∈ H.nodes, 0 < H.netFlow x v := by
  rw [H.exists_nonneg_pos_netFlow_iff_not_exists_semipos_conservation, not_not]
  rcases hne with ⟨v₀, hv₀⟩
  exact ⟨y, fun v hv ↦ (hy v hv).le, ⟨v₀, hv₀, hy v₀ hv₀⟩, hcons⟩

end NetFlowDuality

/-! ### Concrete three-node stoichiometric cycle witnesses -/

section Witnesses

/-- Concrete three-node, three-arc multi-directed hypergraph `cycleWitness` on `(Fin 3, Fin 3)`
encoding `3·[0] → [0] + [1]`, `[0] + [1] → [2]`, `[2] → 3·[0]`. -/
def cycleWitness : MultiDirectedHypergraph (Fin 3) (Fin 3) where
  nodes := Finset.univ; arcs := Finset.univ
  src | 0 => {0, 0, 0} | 1 => {0, 1} | 2 => {2}
  tgt | 0 => {0, 1} | 1 => {2} | 2 => {0, 0, 0}
  src_ne_zero a _ := by fin_cases a <;> simp
  tgt_ne_zero a _ := by fin_cases a <;> simp
  src_subset_nodes _ _ _ _ := Finset.mem_univ _
  tgt_subset_nodes _ _ _ _ := Finset.mem_univ _
  src_eq_zero_of_notMem _ h := False.elim (h (Finset.mem_univ _))
  tgt_eq_zero_of_notMem _ h := False.elim (h (Finset.mem_univ _))

lemma cycleWitness_def :
    cycleWitness.nodes = Finset.univ ∧ cycleWitness.arcs = Finset.univ ∧
      cycleWitness.src 0 = {0, 0, 0} ∧ cycleWitness.src 1 = {0, 1} ∧ cycleWitness.src 2 = {2} ∧
      cycleWitness.tgt 0 = {0, 1} ∧ cycleWitness.tgt 1 = {2} ∧ cycleWitness.tgt 2 = {0, 0, 0} :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma cycleWitness_inMult (v a : Fin 3) :
    cycleWitness.inMult v a = @Multiset.count (Fin 3) inferInstance v (cycleWitness.src a) := by
  rw [inMult_def, Subsingleton.elim (Classical.decEq (Fin 3)) inferInstance]

private lemma cycleWitness_outMult (v a : Fin 3) :
    cycleWitness.outMult v a = @Multiset.count (Fin 3) inferInstance v (cycleWitness.tgt a) := by
  rw [outMult_def, Subsingleton.elim (Classical.decEq (Fin 3)) inferInstance]

/-- Complete specification of `cycleWitness`: non-simple, non-digraph-like, connected Levi graph,
global conservation obstruction via `y = ![1, 2, 3]`, and positive amplification on `{0, 1}` via
`x = ![2, 1, 2]`. -/
theorem cycleWitness_spec :
    ¬ cycleWitness.IsSimple ∧ ¬ cycleWitness.IsDigraphLike ∧ #cycleWitness.activeComponents = 1 ∧
      (∀ a : Fin 3, ∑ v : Fin 3, (![1, 2, 3] v : ℝ) * (cycleWitness.netMult v a : ℝ) = 0) ∧
      (¬ ∃ x : Fin 3 → ℝ, (∀ a ∈ cycleWitness.arcs, 0 ≤ x a) ∧
        ∀ v ∈ cycleWitness.nodes, 0 < cycleWitness.netFlow x v) ∧
      (∃ x : Fin 3 → ℝ, (∀ a : Fin 3, 0 < x a) ∧
        ∀ v ∈ ({0, 1} : Finset (Fin 3)), 0 < cycleWitness.netFlow x v) := by
  have hin00 : cycleWitness.inMult 0 0 = 3 := by rw [cycleWitness_inMult]; decide
  have hnotsimple : ¬ cycleWitness.IsSimple := fun h ↦ by
    have hle := (h 0 (Finset.mem_univ _) 0).1; omega
  have hconn : #cycleWitness.activeComponents = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨cycleWitness.leviGraph.connectedComponentMk (Sum.inl 0), ?_⟩
    ext c; rw [mem_activeComponents_iff, Finset.mem_singleton]
    refine ⟨?_, fun hc ↦ ⟨0, Finset.mem_univ _, hc.symm⟩⟩
    rintro ⟨v, _, rfl⟩; apply SimpleGraph.ConnectedComponent.eq.mpr
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact (SimpleGraph.Adj.reachable (v := Sum.inr 0) (by simp [cycleWitness])).trans
        (SimpleGraph.Adj.reachable (by simp [cycleWitness]))
    · exact (SimpleGraph.Adj.reachable (v := Sum.inr 2) (by simp [cycleWitness])).trans
        (SimpleGraph.Adj.reachable (by simp [cycleWitness]))
  have hnet_val : ∀ v a : Fin 3,
      cycleWitness.netMult v a =
        ((@Multiset.count (Fin 3) inferInstance v (cycleWitness.tgt a) : ℕ) : ℤ) -
          ((@Multiset.count (Fin 3) inferInstance v (cycleWitness.src a) : ℕ) : ℤ) :=
    fun v a ↦ by rw [netMult_def, cycleWitness_outMult, cycleWitness_inMult]
  have hcons : ∀ a : Fin 3,
      ∑ v : Fin 3, (![1, 2, 3] v : ℝ) * (cycleWitness.netMult v a : ℝ) = 0 := by
    intro a; simp only [hnet_val, Fin.sum_univ_three]; fin_cases a <;> norm_num [cycleWitness]
  have hno_global : ¬ ∃ x : Fin 3 → ℝ, (∀ a ∈ cycleWitness.arcs, 0 ≤ x a) ∧
      ∀ v ∈ cycleWitness.nodes, 0 < cycleWitness.netFlow x v := by
    refine cycleWitness.not_exists_nonneg_pos_netFlow_of_pos_conservation
      ⟨0, Finset.mem_univ _⟩ (y := ![1, 2, 3])
      (fun v _ ↦ by fin_cases v <;> norm_num) (fun a _ ↦ ?_)
    change ∑ v ∈ Finset.univ, (![1, 2, 3] v : ℝ) * (cycleWitness.netMult v a : ℝ) ≤ 0
    rw [hcons a]
  have hsub_pos : ∃ x : Fin 3 → ℝ, (∀ a : Fin 3, 0 < x a) ∧
      ∀ v ∈ ({0, 1} : Finset (Fin 3)), 0 < cycleWitness.netFlow x v := by
    refine ⟨![2, 1, 2], fun a ↦ by fin_cases a <;> norm_num, fun v hv ↦ ?_⟩
    have hv01 : v = 0 ∨ v = 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv; exact hv
    rcases hv01 with rfl | rfl <;>
      · rw [netFlow_def]
        change (0 : ℝ) < ∑ a : Fin 3, (cycleWitness.netMult _ a : ℝ) * (![2, 1, 2] a : ℝ)
        simp only [hnet_val, Fin.sum_univ_three]
        norm_num [cycleWitness]
  exact ⟨hnotsimple, fun h ↦ hnotsimple h.isSimple, hconn, hcons, hno_global, hsub_pos⟩

end Witnesses

end MultiDirectedHypergraph
