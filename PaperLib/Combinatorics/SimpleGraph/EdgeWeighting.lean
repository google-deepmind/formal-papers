module

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Vertex-Coloring Edge-Weightings of Simple Graphs

Reusable theory of weighted degrees, single-edge weight updates, weighted handshaking,
vertex-coloring edge-weightings, $k$-weightings, graphs without isolated edges, connected-component
reductions, structural connectivity lemmas (non-cut vertices and connectivity of max-cut bipartite
subgraphs), and exact $2$- and $3$-edge-weighting characterizations for cycle graphs
`SimpleGraph.cycleGraph n`, built directly on canonical Mathlib `SimpleGraph`,
`SimpleGraph.EdgeLabeling`, `SimpleGraph.IsMaxCut`, and `SimpleGraph.cycleGraph` carriers.

## Main declarations

- **Weighted degrees & single-edge updates**: `SimpleGraph.EdgeLabeling.weightedDegree`,
  `SimpleGraph.EdgeLabeling.weightedDegree_def`,
  `SimpleGraph.EdgeLabeling.weightedDegree_eq_sum_univ`,
  `SimpleGraph.EdgeLabeling.weightedDegree_congr_decidable`,
  `SimpleGraph.EdgeLabeling.weightedDegree_congr_of_get`,
  `SimpleGraph.EdgeLabeling.weightedDegree_congr_on_incident`,
  `SimpleGraph.EdgeLabeling.weightedDegree_of_unique_adj`,
  `SimpleGraph.EdgeLabeling.weightedDegree_bot`, `SimpleGraph.EdgeLabeling.weightedDegree_zero`,
  `SimpleGraph.EdgeLabeling.weightedDegree_add`, `SimpleGraph.EdgeLabeling.weightedDegree_const`,
  `SimpleGraph.EdgeLabeling.weightedDegree_const_nat`,
  `SimpleGraph.EdgeLabeling.weightedDegree_compRight`,
  `SimpleGraph.Iso.weightedDegree_pullback`, `SimpleGraph.EdgeLabeling.update`,
  `SimpleGraph.EdgeLabeling.weightedDegree_update_left_add`,
  `SimpleGraph.EdgeLabeling.weightedDegree_update_right_add`,
  `SimpleGraph.EdgeLabeling.weightedDegree_update_left_eq_add_sub`,
  `SimpleGraph.EdgeLabeling.weightedDegree_update_right_eq_add_sub`,
  `SimpleGraph.EdgeLabeling.weightedDegree_update_of_ne`, `SimpleGraph.EdgeLabeling.addSingle`,
  `SimpleGraph.EdgeLabeling.weightedDegree_addSingle_left`,
  `SimpleGraph.EdgeLabeling.weightedDegree_addSingle_right`,
  `SimpleGraph.EdgeLabeling.weightedDegree_addSingle_of_ne`,
  `SimpleGraph.EdgeLabeling.weightedDegree_eq_add_of_agree_off_edge_left`,
  `SimpleGraph.EdgeLabeling.weightedDegree_eq_add_of_agree_off_edge_right`,
  `SimpleGraph.EdgeLabeling.weightedDegree_eq_of_agree_off_edge`,
  `SimpleGraph.EdgeLabeling.sum_weightedDegree_eq_two_nsmul_sum_edgeSet`,
  `SimpleGraph.EdgeLabeling.sum_weightedDegree_eq_two_mul_sum_edges`.
- **Vertex-coloring edge-weightings & $k$-weightings**:
  `SimpleGraph.EdgeLabeling.IsVertexColoring`, `SimpleGraph.EdgeLabeling.isVertexColoring_def`,
  `SimpleGraph.EdgeLabeling.isVertexColoring_iff`,
  `SimpleGraph.EdgeLabeling.isVertexColoring_congr_decidable`,
  `SimpleGraph.EdgeLabeling.IsVertexColoring.toColoring`,
  `SimpleGraph.EdgeLabeling.isVertexColoring_bot`,
  `SimpleGraph.Iso.isVertexColoring_pullback_iff`, `SimpleGraph.EdgeLabeling.IsKWeighting`,
  `SimpleGraph.EdgeLabeling.isKWeighting_def`, `SimpleGraph.EdgeLabeling.isKWeighting_iff`,
  `SimpleGraph.EdgeLabeling.IsKWeighting.mono`, `SimpleGraph.EdgeLabeling.IsKWeighting.update`,
  `SimpleGraph.Iso.isKWeighting_pullback_iff`, `SimpleGraph.HasVertexColoringWeighting`,
  `SimpleGraph.hasVertexColoringWeighting_def`, `SimpleGraph.hasVertexColoringWeighting_iff`,
  `SimpleGraph.HasVertexColoringWeighting.mono`, `SimpleGraph.Iso.hasVertexColoringWeighting_iff`,
  `SimpleGraph.hasVertexColoringWeighting_bot`.
- **Graphs without isolated edges & componentwise reduction**: `SimpleGraph.HasNoIsolatedEdge`,
  `SimpleGraph.hasNoIsolatedEdge_def`, `SimpleGraph.hasNoIsolatedEdge_iff`,
  `SimpleGraph.Iso.hasNoIsolatedEdge_iff`,
  `SimpleGraph.hasNoIsolatedEdge_iff_forall_component_natCard_ne_two`,
  `SimpleGraph.hasNoIsolatedEdge_iff_forall_adj_exists_other_adj`,
  `SimpleGraph.not_isVertexColoring_of_not_hasNoIsolatedEdge`,
  `SimpleGraph.HasVertexColoringWeighting.hasNoIsolatedEdge`,
  `SimpleGraph.hasVertexColoringWeighting_iff_forall_connectedComponent`,
  `SimpleGraph.hasVertexColoringWeighting_of_connected_ge_three`,
  `SimpleGraph.hasVertexColoringWeighting_of_forall_connected_ge_three`.
- **Structural connectivity lemmas**:
  `SimpleGraph.Connected.exists_connected_induce_compl_singleton`,
  `SimpleGraph.IsMaxCut.connected_between`.
- **Cycle-graph edge-weighting characterizations**: `SimpleGraph.hasNoIsolatedEdge_cycleGraph`,
  `SimpleGraph.hasNoIsolatedEdge_cycleGraph_iff`,
  `SimpleGraph.hasVertexColoringWeighting_cycleGraph_two_iff`,
  `SimpleGraph.hasVertexColoringWeighting_cycleGraph_two_of_dvd`,
  `SimpleGraph.not_hasVertexColoringWeighting_cycleGraph_two_of_not_dvd`,
  `SimpleGraph.hasVertexColoringWeighting_cycleGraph_two_iff_eq_one_or_dvd`,
  `SimpleGraph.hasVertexColoringWeighting_cycleGraph_three`,
  `SimpleGraph.hasVertexColoringWeighting_cycleGraph_three_iff`.
- **Concrete `[Nontrivial]` witnesses**: `SimpleGraph.not_hasNoIsolatedEdge_top_fin_two`,
  `SimpleGraph.not_hasVertexColoringWeighting_top_fin_two`,
  `SimpleGraph.hasNoIsolatedEdge_top_fin_three`,
  `SimpleGraph.not_hasVertexColoringWeighting_top_fin_three_two`,
  `SimpleGraph.hasVertexColoringWeighting_top_fin_three_three`.

## References

* Ralph Keusch, *Vertex-coloring graphs with 4-edge-weightings*, arXiv:2202.02788 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Weighted Degrees, Single-Edge Updates, and Weighted Handshaking -/

namespace EdgeLabeling

section WeightedDegree

variable {V M : Type*} {G : SimpleGraph V}

/-- The *weighted degree* of a vertex `v` under an edge labeling `ω : G.EdgeLabeling M` into an
additive commutative monoid `M`: the sum of the weights of all edges incident to `v`. -/
def weightedDegree [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M]
    (ω : G.EdgeLabeling M) (v : V) : M :=
  ∑ w ∈ (G.neighborFinset v).attach, ω.get v w.val ((G.mem_neighborFinset v w.val).mp w.property)

lemma weightedDegree_def [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M]
    (ω : G.EdgeLabeling M) (v : V) :
    ω.weightedDegree v =
      ∑ w ∈ (G.neighborFinset v).attach, ω.get v w.val
          ((G.mem_neighborFinset v w.val).mp w.property) :=
  rfl

/-- Expansion of `EdgeLabeling.weightedDegree` as a sum over all vertices of `V`. -/
theorem weightedDegree_eq_sum_univ [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M]
    (ω : G.EdgeLabeling M) (v : V) :
    ω.weightedDegree v = ∑ w : V, if h : G.Adj v w then ω.get v w h else 0 := by
  have h1 : ω.weightedDegree v =
      ∑ w ∈ G.neighborFinset v, if h : G.Adj v w then ω.get v w h else 0 := by
    rw [weightedDegree_def, ← Finset.sum_attach (G.neighborFinset v)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    exact (dite_eq_left ((G.mem_neighborFinset v w.val).mp w.property)).symm
  rw [h1]
  refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
  exact dite_eq_right (mt (G.mem_neighborFinset v w).mpr hw)

/-- `EdgeLabeling.weightedDegree` is independent of the `DecidableRel G.Adj` instance. -/
theorem weightedDegree_congr_decidable [Fintype V] [AddCommMonoid M]
    (ω : G.EdgeLabeling M) (v : V) (d₁ d₂ : DecidableRel G.Adj) :
    @weightedDegree V M G _ d₁ _ ω v = @weightedDegree V M G _ d₂ _ ω v := by
  cases Subsingleton.elim d₁ d₂; rfl

/-- Two edge labelings that assign the same weight to every edge incident to `v` (via
`EdgeLabeling.get`) have the same weighted degree at `v`. -/
theorem weightedDegree_congr_of_get [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M]
    {ω₁ ω₂ : G.EdgeLabeling M} {v : V}
    (h : ∀ w, ∀ hadj : G.Adj v w, ω₁.get v w hadj = ω₂.get v w hadj) :
    ω₁.weightedDegree v = ω₂.weightedDegree v := by
  rw [weightedDegree_def, weightedDegree_def]
  exact Finset.sum_congr rfl fun w _ ↦ h w.val ((G.mem_neighborFinset v w.val).mp w.property)

/-- Two edge labelings that agree on every edge `e : G.edgeSet` incident to `v` have the same
weighted degree at `v`. -/
theorem weightedDegree_congr_on_incident [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M]
    {ω₁ ω₂ : G.EdgeLabeling M} {v : V}
    (h : ∀ e : G.edgeSet, v ∈ e.val → ω₁ e = ω₂ e) :
    ω₁.weightedDegree v = ω₂.weightedDegree v :=
  weightedDegree_congr_of_get fun w hadj ↦ h ⟨s(v, w), hadj⟩ (Sym2.mem_mk_left v w)

/-- If `v` has a unique neighbor `w` in `G`, then the weighted degree of `v` equals the weight of
the edge `s(v, w)`. -/
theorem weightedDegree_of_unique_adj [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M]
    (ω : G.EdgeLabeling M) {v w : V} (hvw : G.Adj v w) (huniq : ∀ u, G.Adj v u → u = w) :
    ω.weightedDegree v = ω.get v w hvw := by
  rw [weightedDegree_eq_sum_univ, Finset.sum_eq_single w]
  · exact dite_eq_left hvw
  · intro u _ huw
    exact dite_eq_right fun hadj ↦ huw (huniq u hadj)
  · intro hw
    exact absurd (Finset.mem_univ w) hw

@[simp]
theorem weightedDegree_bot [Fintype V] [DecidableRel (⊥ : SimpleGraph V).Adj] [AddCommMonoid M]
    (ω : (⊥ : SimpleGraph V).EdgeLabeling M) (v : V) :
    ω.weightedDegree v = 0 := by
  rw [weightedDegree_def]
  refine Finset.sum_eq_zero fun w _ ↦ False.elim
      ((SimpleGraph.mem_neighborFinset _ _ _).mp w.property)

@[simp]
theorem weightedDegree_zero (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M]
    (v : V) :
    (EdgeLabeling.mk (G := G) (fun _ _ _ ↦ (0 : M)) fun _ _ _ ↦ rfl).weightedDegree v = 0 := by
  rw [weightedDegree_def]
  exact Finset.sum_eq_zero fun _ _ ↦ rfl

/-- `EdgeLabeling.weightedDegree` is additive under pointwise addition of edge labelings. -/
theorem weightedDegree_add [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M]
    (ω₁ ω₂ : G.EdgeLabeling M) (v : V) :
    (EdgeLabeling.mk (fun x y h ↦ ω₁.get x y h + ω₂.get x y h)
      fun x y h ↦ by rw [ω₁.get_comm, ω₂.get_comm]).weightedDegree v =
      ω₁.weightedDegree v + ω₂.weightedDegree v := by
  rw [weightedDegree_def, weightedDegree_def, weightedDegree_def, ← Finset.sum_add_distrib]
  rfl

/-- The weighted degree of a constant edge labeling `c` at `v` equals `G.degree v • c`. -/
theorem weightedDegree_const (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M]
    (c : M) (v : V) :
    (EdgeLabeling.mk (G := G) (fun _ _ _ ↦ c) fun _ _ _ ↦ rfl).weightedDegree v =
      G.degree v • c := by
  rw [weightedDegree_def]
  change ∑ _w ∈ (G.neighborFinset v).attach, c = G.degree v • c
  rw [Finset.sum_const, Finset.card_attach, G.card_neighborFinset_eq_degree]

/-- For natural-number weights, the weighted degree of a constant edge labeling `c` at `v` equals
`G.degree v * c`. -/
theorem weightedDegree_const_nat (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (c : ℕ) (v : V) :
    (EdgeLabeling.mk (G := G) (fun _ _ _ ↦ c) fun _ _ _ ↦ rfl).weightedDegree v =
      G.degree v * c := by
  rw [weightedDegree_const, smul_eq_mul]

/-- Post-composing an edge labeling with an `AddMonoidHom` commutes with taking weighted
degrees. -/
theorem weightedDegree_compRight {N : Type*} [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M]
    [AddCommMonoid N] (ω : G.EdgeLabeling M) (φ : M →+ N) (v : V) :
    (ω.compRight φ).weightedDegree v = φ (ω.weightedDegree v) := by
  simp [weightedDegree_def, map_sum]

end WeightedDegree

section SingleEdgeUpdate

variable {V M : Type*} {G : SimpleGraph V}

/-- Update an edge labeling `ω` at a single edge `e` to a new value `val`. -/
def update [DecidableEq V] (ω : G.EdgeLabeling M) (e : G.edgeSet) (val : M) :
    G.EdgeLabeling M :=
  Function.update (ω : G.edgeSet → M) e val

lemma update_def [DecidableEq V] (ω : G.EdgeLabeling M) (e : G.edgeSet) (val : M) :
    ω.update e val = Function.update (ω : G.edgeSet → M) e val :=
  rfl

@[simp, grind =]
lemma update_self [DecidableEq V] (ω : G.EdgeLabeling M) (e : G.edgeSet) (val : M) :
    ω.update e val e = val := by
  change Function.update (ω : G.edgeSet → M) e val e = val
  exact Function.update_self e val (ω : G.edgeSet → M)

@[simp, grind =]
lemma update_of_ne [DecidableEq V] (ω : G.EdgeLabeling M) {e e' : G.edgeSet} (hne : e' ≠ e)
    (val : M) :
    ω.update e val e' = ω e' := by
  change Function.update (ω : G.edgeSet → M) e val e' = (ω : G.edgeSet → M) e'
  exact Function.update_of_ne hne val (ω : G.edgeSet → M)

lemma get_update_left [DecidableEq V] (ω : G.EdgeLabeling M) {u v : V} (h : G.Adj u v) (val : M) :
    (ω.update ⟨s(u, v), h⟩ val).get u v h = val :=
  update_self ω ⟨s(u, v), h⟩ val

lemma get_update_right [DecidableEq V] (ω : G.EdgeLabeling M) {u v : V} (h : G.Adj u v)
    (val : M) :
    (ω.update ⟨s(u, v), h⟩ val).get v u h.symm = val := by
  rw [get_comm]
  exact get_update_left ω h val

lemma get_update_of_ne [DecidableEq V] (ω : G.EdgeLabeling M) {e : G.edgeSet} {x y : V}
    (h : G.Adj x y) (hne : s(x, y) ≠ e.val) (val : M) :
    (ω.update e val).get x y h = ω.get x y h :=
  update_of_ne ω (fun heq ↦ hne (congrArg Subtype.val heq)) val

private lemma weightedDegree_split_edge [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [AddCommMonoid M] (ω : G.EdgeLabeling M) {u v : V} (h : G.Adj u v) :
    ω.weightedDegree u =
      ω.get u v h +
        ∑ w ∈ (G.neighborFinset u).attach.erase ⟨v, (G.mem_neighborFinset u v).mpr h⟩,
          ω.get u w.val ((G.mem_neighborFinset u w.val).mp w.property) := by
  rw [weightedDegree_def]
  exact (Finset.add_sum_erase _ _ (Finset.mem_attach _ ⟨v, (G.mem_neighborFinset u v).mpr h⟩)).symm

private lemma sum_erase_update_eq [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [AddCommMonoid M] (ω : G.EdgeLabeling M) {u v : V} (h : G.Adj u v) (val : M) :
    ∑ w ∈ (G.neighborFinset u).attach.erase ⟨v, (G.mem_neighborFinset u v).mpr h⟩,
        (ω.update ⟨s(u, v), h⟩ val).get u w.val ((G.mem_neighborFinset u w.val).mp w.property) =
      ∑ w ∈ (G.neighborFinset u).attach.erase ⟨v, (G.mem_neighborFinset u v).mpr h⟩,
        ω.get u w.val ((G.mem_neighborFinset u w.val).mp w.property) := by
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hwv : w.val ≠ v := fun heq ↦ (Finset.ne_of_mem_erase hw) (Subtype.ext heq)
  refine get_update_of_ne ω ((G.mem_neighborFinset u w.val).mp w.property) ?_ val
  intro hsym
  rw [Sym2.eq_iff] at hsym
  rcases hsym with ⟨_, rfl⟩ | ⟨huw, _⟩
  · exact hwv rfl
  · exact G.ne_of_adj h huw

/-- Updating the weight of edge `s(u, v)` to `val` replaces `ω.get u v h` by `val` in the weighted
degree of `u` (stated additively for an arbitrary `AddCommMonoid`). -/
theorem weightedDegree_update_left_add [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [AddCommMonoid M] (ω : G.EdgeLabeling M) {u v : V} (h : G.Adj u v) (val : M) :
    (ω.update ⟨s(u, v), h⟩ val).weightedDegree u + ω.get u v h = ω.weightedDegree u + val := by
  rw [weightedDegree_split_edge _ h, weightedDegree_split_edge ω h, get_update_left ω h val,
    sum_erase_update_eq ω h val]
  ac_rfl

/-- Updating the weight of edge `s(u, v)` to `val` replaces `ω.get u v h` by `val` in the weighted
degree of `v` (stated additively for an arbitrary `AddCommMonoid`). -/
theorem weightedDegree_update_right_add [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [AddCommMonoid M] (ω : G.EdgeLabeling M) {u v : V} (h : G.Adj u v) (val : M) :
    (ω.update ⟨s(u, v), h⟩ val).weightedDegree v + ω.get u v h = ω.weightedDegree v + val := by
  have he : (⟨s(u, v), h⟩ : G.edgeSet) = ⟨s(v, u), h.symm⟩ := Subtype.ext Sym2.eq_swap
  rw [he, ← get_comm (C := ω) u v h.symm]
  exact weightedDegree_update_left_add ω h.symm val

/-- In an additive commutative group, updating edge `s(u, v)` to `val` shifts the weighted degree
of `u` by `val - ω.get u v h`. -/
theorem weightedDegree_update_left_eq_add_sub [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [AddCommGroup M] (ω : G.EdgeLabeling M) {u v : V} (h : G.Adj u v) (val : M) :
    (ω.update ⟨s(u, v), h⟩ val).weightedDegree u = ω.weightedDegree u + (val - ω.get u v h) := by
  have hEq := weightedDegree_update_left_add ω h val
  calc
    (ω.update ⟨s(u, v), h⟩ val).weightedDegree u
      = (ω.update ⟨s(u, v), h⟩ val).weightedDegree u + ω.get u v h - ω.get u v h :=
        (add_sub_cancel_right _ _).symm
    _ = ω.weightedDegree u + val - ω.get u v h := by rw [hEq]
    _ = ω.weightedDegree u + (val - ω.get u v h) := add_sub_assoc _ _ _

/-- In an additive commutative group, updating edge `s(u, v)` to `val` shifts the weighted degree
of `v` by `val - ω.get u v h`. -/
theorem weightedDegree_update_right_eq_add_sub [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [AddCommGroup M] (ω : G.EdgeLabeling M) {u v : V} (h : G.Adj u v) (val : M) :
    (ω.update ⟨s(u, v), h⟩ val).weightedDegree v = ω.weightedDegree v + (val - ω.get u v h) := by
  have he : (⟨s(u, v), h⟩ : G.edgeSet) = ⟨s(v, u), h.symm⟩ := Subtype.ext Sym2.eq_swap
  rw [he, ← get_comm (C := ω) u v h.symm]
  exact weightedDegree_update_left_eq_add_sub ω h.symm val

/-- Updating the weight of an edge `s(u, v)` does not change the weighted degree of any vertex
`x` distinct from both `u` and `v`. -/
theorem weightedDegree_update_of_ne [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [AddCommMonoid M] (ω : G.EdgeLabeling M) {u v x : V} (h : G.Adj u v)
    (hxu : x ≠ u) (hxv : x ≠ v) (val : M) :
    (ω.update ⟨s(u, v), h⟩ val).weightedDegree x = ω.weightedDegree x := by
  refine weightedDegree_congr_on_incident fun e hx ↦ update_of_ne ω (fun heq ↦ ?_) val
  rw [heq] at hx
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · exact hxu rfl
  · exact hxv rfl

/-- Add `δ` to the weight of a single edge `e` of `ω`, leaving all other edges unchanged. -/
def addSingle [DecidableEq V] [Add M] (ω : G.EdgeLabeling M) (e : G.edgeSet) (δ : M) :
    G.EdgeLabeling M :=
  ω.update e (ω e + δ)

lemma addSingle_def [DecidableEq V] [Add M] (ω : G.EdgeLabeling M) (e : G.edgeSet) (δ : M) :
    ω.addSingle e δ = ω.update e (ω e + δ) :=
  rfl

@[simp, grind =]
lemma addSingle_self [DecidableEq V] [Add M] (ω : G.EdgeLabeling M) (e : G.edgeSet) (δ : M) :
    ω.addSingle e δ e = ω e + δ :=
  update_self ω e (ω e + δ)

@[simp, grind =]
lemma addSingle_of_ne [DecidableEq V] [Add M] (ω : G.EdgeLabeling M) {e e' : G.edgeSet}
    (hne : e' ≠ e) (δ : M) :
    ω.addSingle e δ e' = ω e' :=
  update_of_ne ω hne (ω e + δ)

/-- Adding `δ` to the weight of edge `s(u, v)` increases the weighted degree of `u` by `δ`. -/
theorem weightedDegree_addSingle_left [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [AddCommMonoid M] (ω : G.EdgeLabeling M) {u v : V} (h : G.Adj u v) (δ : M) :
    (ω.addSingle ⟨s(u, v), h⟩ δ).weightedDegree u = ω.weightedDegree u + δ := by
  rw [addSingle_def, weightedDegree_split_edge _ h, weightedDegree_split_edge ω h,
    get_update_left ω h _, sum_erase_update_eq ω h _]
  change (ω.get u v h + δ) + _ = (ω.get u v h + _) + δ
  ac_rfl

/-- Adding `δ` to the weight of edge `s(u, v)` increases the weighted degree of `v` by `δ`. -/
theorem weightedDegree_addSingle_right [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [AddCommMonoid M] (ω : G.EdgeLabeling M) {u v : V} (h : G.Adj u v) (δ : M) :
    (ω.addSingle ⟨s(u, v), h⟩ δ).weightedDegree v = ω.weightedDegree v + δ := by
  have he : (⟨s(u, v), h⟩ : G.edgeSet) = ⟨s(v, u), h.symm⟩ := Subtype.ext Sym2.eq_swap
  rw [he]
  exact weightedDegree_addSingle_left ω h.symm δ

/-- Adding `δ` to the weight of edge `s(u, v)` leaves the weighted degree of every vertex
`x ∉ {u, v}` unchanged. -/
theorem weightedDegree_addSingle_of_ne [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [AddCommMonoid M] (ω : G.EdgeLabeling M) {u v x : V} (h : G.Adj u v)
    (hxu : x ≠ u) (hxv : x ≠ v) (δ : M) :
    (ω.addSingle ⟨s(u, v), h⟩ δ).weightedDegree x = ω.weightedDegree x :=
  weightedDegree_update_of_ne ω h hxu hxv _

/-- If `ω'` agrees with `ω` off edge `s(u, v)` and equals `ω ⟨s(u, v), h⟩ + δ` at `s(u, v)`, then
`ω'.weightedDegree u = ω.weightedDegree u + δ`. -/
theorem weightedDegree_eq_add_of_agree_off_edge_left [Fintype V] [DecidableRel G.Adj]
    [AddCommMonoid M] {ω ω' : G.EdgeLabeling M} {u v : V} (h : G.Adj u v) {δ : M}
    (hat : ω' ⟨s(u, v), h⟩ = ω ⟨s(u, v), h⟩ + δ)
    (hoff : ∀ e : G.edgeSet, e ≠ ⟨s(u, v), h⟩ → ω' e = ω e) :
    ω'.weightedDegree u = ω.weightedDegree u + δ := by
  classical
  have heq : ω' = ω.addSingle ⟨s(u, v), h⟩ δ := by
    funext e
    by_cases he : e = ⟨s(u, v), h⟩
    · subst he; simpa using hat
    · rw [addSingle_of_ne ω he δ]; exact hoff e he
  rw [heq]
  exact weightedDegree_addSingle_left ω h δ

/-- If `ω'` agrees with `ω` off edge `s(u, v)` and equals `ω ⟨s(u, v), h⟩ + δ` at `s(u, v)`, then
`ω'.weightedDegree v = ω.weightedDegree v + δ`. -/
theorem weightedDegree_eq_add_of_agree_off_edge_right [Fintype V] [DecidableRel G.Adj]
    [AddCommMonoid M] {ω ω' : G.EdgeLabeling M} {u v : V} (h : G.Adj u v) {δ : M}
    (hat : ω' ⟨s(u, v), h⟩ = ω ⟨s(u, v), h⟩ + δ)
    (hoff : ∀ e : G.edgeSet, e ≠ ⟨s(u, v), h⟩ → ω' e = ω e) :
    ω'.weightedDegree v = ω.weightedDegree v + δ := by
  have he : (⟨s(u, v), h⟩ : G.edgeSet) = ⟨s(v, u), h.symm⟩ := Subtype.ext Sym2.eq_swap
  exact weightedDegree_eq_add_of_agree_off_edge_left h.symm (he ▸ hat) fun e hne ↦
    hoff e (he ▸ hne)

/-- If `ω'` agrees with `ω` off edge `s(u, v)`, then `ω'` and `ω` have the same weighted degree at
every vertex `x` distinct from both `u` and `v`. -/
theorem weightedDegree_eq_of_agree_off_edge [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M]
    {ω ω' : G.EdgeLabeling M} {u v x : V} (h : G.Adj u v) (hxu : x ≠ u) (hxv : x ≠ v)
    (hoff : ∀ e : G.edgeSet, e ≠ ⟨s(u, v), h⟩ → ω' e = ω e) :
    ω'.weightedDegree x = ω.weightedDegree x := by
  refine weightedDegree_congr_on_incident fun e hx ↦ hoff e fun heq ↦ ?_
  rw [heq] at hx
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · exact hxu rfl
  · exact hxv rfl

end SingleEdgeUpdate

section Handshaking

variable {V M : Type*} {G : SimpleGraph V}

/-- **Weighted handshaking lemma (`G.edgeSet` form).** The sum of weighted degrees over all
vertices equals `2 • ∑ e : G.edgeSet, ω e`. -/
theorem sum_weightedDegree_eq_two_nsmul_sum_edgeSet [Fintype V] [DecidableRel G.Adj]
    [AddCommMonoid M] (ω : G.EdgeLabeling M) :
    ∑ v : V, ω.weightedDegree v = 2 • ∑ e : G.edgeSet, ω e := by
  classical
  let f : G.edgeSet → M := ω
  change ∑ v : V, ω.weightedDegree v = 2 • ∑ e : G.edgeSet, f e
  have hdart : ∑ v : V, ω.weightedDegree v = ∑ d : G.Dart, f ⟨d.edge, d.edge_mem⟩ := by
    simp_rw [weightedDegree_def]
    rw [Finset.sum_sigma' Finset.univ (fun v ↦ (G.neighborFinset v).attach)
      (fun v w ↦ ω.get v w.val ((G.mem_neighborFinset v w.val).mp w.property))]
    refine Finset.sum_bij (fun p _ ↦ (⟨(p.1, p.2.val),
        (G.mem_neighborFinset p.1 p.2.val).mp p.2.property⟩ :
        G.Dart)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨u₁, ⟨w₁, hw₁⟩⟩ _ ⟨u₂, ⟨w₂, hw₂⟩⟩ _ h
      have hfst : u₁ = u₂ := congrArg (fun d : G.Dart ↦ d.fst) h
      have hsnd : w₁ = w₂ := congrArg (fun d : G.Dart ↦ d.snd) h
      subst hfst; subst hsnd; rfl
    · intro d _
      exact ⟨⟨d.fst, ⟨d.snd, (G.mem_neighborFinset d.fst d.snd).mpr d.adj⟩⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_attach _ _⟩, by ext <;> rfl⟩
  rw [hdart, Finset.smul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart ↦ (⟨d.edge, d.edge_mem⟩ : G.edgeSet))
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hconst : ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ (⟨d.edge, d.edge_mem⟩ : G.edgeSet) = e),
      f ⟨d.edge, d.edge_mem⟩ =
      ∑ _d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e.val), f e := by
    refine Finset.sum_congr ?_ fun d hd ↦ ?_
    · ext d; simp [Subtype.ext_iff]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      exact congrArg f (Subtype.ext hd)
  rw [hconst, Finset.sum_const, G.dart_edge_fiber_card e.val e.property]

/-- **Weighted handshaking lemma (`G.edgeFinset` form).** The sum of weighted degrees over all
vertices equals twice the sum of weights over all edges in `G.edgeFinset`. -/
theorem sum_weightedDegree_eq_two_mul_sum_edges [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M]
    (ω : G.EdgeLabeling M) :
    ∑ v : V, ω.weightedDegree v =
      2 • ∑ e ∈ G.edgeFinset.attach, ω ⟨e.val, (G.mem_edgeFinset).mp e.property⟩ := by
  rw [sum_weightedDegree_eq_two_nsmul_sum_edgeSet]
  congr 1
  refine Finset.sum_bij (fun e _ ↦ ⟨e.val, G.mem_edgeFinset.mpr e.property⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : G.edgeFinset ↦ x.val) h))
    (fun e _ ↦ ⟨⟨e.val, G.mem_edgeFinset.mp e.property⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
    (fun _ _ ↦ rfl)

end Handshaking

end EdgeLabeling

/-- Graph isomorphisms intertwine `EdgeLabeling.weightedDegree` with edge-labeling pullback. -/
theorem Iso.weightedDegree_pullback {V W M : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj] [AddCommMonoid M]
    (e : G ≃g H) (ω : H.EdgeLabeling M) (v : V) :
    (ω.pullback e.toHom).weightedDegree v = ω.weightedDegree (e v) := by
  rw [EdgeLabeling.weightedDegree_def, EdgeLabeling.weightedDegree_def]
  refine Finset.sum_bij
    (fun w _ ↦ ⟨e w.val, (H.mem_neighborFinset (e v) (e w.val)).mpr
      (e.map_adj_iff.mpr ((G.mem_neighborFinset v w.val).mp w.property))⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)))
    (fun u _ ↦ ⟨⟨e.symm u.val, (G.mem_neighborFinset v (e.symm u.val)).mpr
      (e.map_adj_iff.mp (by simpa using (H.mem_neighborFinset (e v) u.val).mp u.property))⟩,
      Finset.mem_attach _ _, Subtype.ext (e.apply_symm_apply u.val)⟩)
    (fun _ _ ↦ rfl)

/-! ### 2. Vertex-Coloring Edge-Weightings and $k$-Weightings -/

namespace EdgeLabeling

section VertexColoring

variable {V M : Type*} {G : SimpleGraph V}

/-- An edge labeling `ω : G.EdgeLabeling M` is *vertex-coloring* (or *neighbor-sum
distinguishing*) if adjacent vertices of `G` receive distinct weighted degrees. -/
def IsVertexColoring [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M]
    (ω : G.EdgeLabeling M) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → ω.weightedDegree u ≠ ω.weightedDegree v

lemma isVertexColoring_def [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M]
    (ω : G.EdgeLabeling M) :
    ω.IsVertexColoring = (∀ ⦃u v : V⦄, G.Adj u v → ω.weightedDegree u ≠ ω.weightedDegree v) :=
  rfl

@[simp, grind =]
lemma isVertexColoring_iff [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M]
    {ω : G.EdgeLabeling M} :
    ω.IsVertexColoring ↔ ∀ ⦃u v : V⦄, G.Adj u v → ω.weightedDegree u ≠ ω.weightedDegree v :=
  Iff.rfl

/-- `EdgeLabeling.IsVertexColoring` is independent of the `DecidableRel G.Adj` instance. -/
theorem isVertexColoring_congr_decidable [Fintype V] [AddCommMonoid M]
    (ω : G.EdgeLabeling M) (d₁ d₂ : DecidableRel G.Adj) :
    @IsVertexColoring V M G _ d₁ _ ω ↔ @IsVertexColoring V M G _ d₂ _ ω := by
  cases Subsingleton.elim d₁ d₂; rfl

private lemma isVertexColoring_congr_inst [AddCommMonoid M] (ω : G.EdgeLabeling M)
    (f₁ f₂ : Fintype V) (d₁ d₂ : DecidableRel G.Adj) :
    @IsVertexColoring V M G f₁ d₁ _ ω ↔ @IsVertexColoring V M G f₂ d₂ _ ω := by
  cases Subsingleton.elim f₁ f₂; cases Subsingleton.elim d₁ d₂; rfl

/-- A vertex-coloring edge labeling induces a proper vertex coloring of `G` with color palette `M`
given by `v ↦ ω.weightedDegree v`. -/
def IsVertexColoring.toColoring [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M]
    {ω : G.EdgeLabeling M} (hω : ω.IsVertexColoring) : G.Coloring M :=
  Coloring.mk ω.weightedDegree fun hadj ↦ hω hadj

@[simp, grind =]
lemma IsVertexColoring.toColoring_apply [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M]
    {ω : G.EdgeLabeling M} (hω : ω.IsVertexColoring) (v : V) :
    hω.toColoring v = ω.weightedDegree v :=
  rfl

-- `@[simp]` omitted here since `isVertexColoring_iff` + `bot_adj` already simplifies to `True`.
/-- Every edge labeling of the edgeless graph `⊥` is vertex-coloring. -/
theorem isVertexColoring_bot [Fintype V] [DecidableRel (⊥ : SimpleGraph V).Adj] [AddCommMonoid M]
    (ω : (⊥ : SimpleGraph V).EdgeLabeling M) :
    ω.IsVertexColoring :=
  fun _ _ h ↦ False.elim h

/-- An edge labeling `ω : G.EdgeLabeling ℕ` is a *`k`-weighting* if every edge receives a weight
in `{1, ..., k}`. -/
def IsKWeighting (ω : G.EdgeLabeling ℕ) (k : ℕ) : Prop :=
  ∀ e : G.edgeSet, 1 ≤ ω e ∧ ω e ≤ k

lemma isKWeighting_def (ω : G.EdgeLabeling ℕ) (k : ℕ) :
    ω.IsKWeighting k = (∀ e : G.edgeSet, 1 ≤ ω e ∧ ω e ≤ k) :=
  rfl

@[simp, grind =]
lemma isKWeighting_iff {ω : G.EdgeLabeling ℕ} {k : ℕ} :
    ω.IsKWeighting k ↔ ∀ e : G.edgeSet, 1 ≤ ω e ∧ ω e ≤ k :=
  Iff.rfl

/-- Every edge in a `k`-weighting has weight at least `1`. -/
lemma IsKWeighting.one_le {ω : G.EdgeLabeling ℕ} {k : ℕ} (hω : ω.IsKWeighting k) (e : G.edgeSet) :
    1 ≤ ω e :=
  (hω e).1

/-- Every edge in a `k`-weighting has weight at most `k`. -/
lemma IsKWeighting.le {ω : G.EdgeLabeling ℕ} {k : ℕ} (hω : ω.IsKWeighting k) (e : G.edgeSet) :
    ω e ≤ k :=
  (hω e).2

/-- Monotonicity of `EdgeLabeling.IsKWeighting` in the upper bound `k`. -/
theorem IsKWeighting.mono {ω : G.EdgeLabeling ℕ} {k l : ℕ} (hω : ω.IsKWeighting k) (hkl : k ≤ l) :
    ω.IsKWeighting l :=
  fun e ↦ ⟨(hω e).1, (hω e).2.trans hkl⟩

/-- Updating a single edge of a `k`-weighting to a weight in `{1, ..., k}` preserves
`EdgeLabeling.IsKWeighting`. -/
theorem IsKWeighting.update [DecidableEq V] {ω : G.EdgeLabeling ℕ} {k : ℕ}
    (hω : ω.IsKWeighting k) (e : G.edgeSet) {val : ℕ} (h1 : 1 ≤ val) (hk : val ≤ k) :
    (ω.update e val).IsKWeighting k := by
  intro e'
  by_cases h : e' = e
  · subst h; simpa using ⟨h1, hk⟩
  · rw [update_of_ne ω h val]; exact hω e'

end VertexColoring

end EdgeLabeling

section IsoAndExistence

variable {V W : Type*}

/-- Graph isomorphisms preserve and reflect `EdgeLabeling.IsVertexColoring` under pullback. -/
theorem Iso.isVertexColoring_pullback_iff {M : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj] [AddCommMonoid M]
    (e : G ≃g H) (ω : H.EdgeLabeling M) :
    (ω.pullback e.toHom).IsVertexColoring ↔ ω.IsVertexColoring := by
  refine ⟨fun hG u v huv ↦ ?_, fun hH u v huv ↦ ?_⟩
  · have h := hG (e.symm.map_adj_iff.mpr huv)
    simpa only [e.weightedDegree_pullback, e.apply_symm_apply] using h
  · simpa only [e.weightedDegree_pullback] using hH (e.map_adj_iff.mpr huv)

/-- Graph isomorphisms preserve and reflect `EdgeLabeling.IsKWeighting` under pullback. -/
theorem Iso.isKWeighting_pullback_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (ω : H.EdgeLabeling ℕ) (k : ℕ) :
    (ω.pullback e.toHom).IsKWeighting k ↔ ω.IsKWeighting k := by
  refine ⟨fun hG ed ↦ ?_, fun hH ed ↦ hH (e.toHom.mapEdgeSet ed)⟩
  have h1 := hG (e.mapEdgeSet.symm ed)
  have heq : e.toHom.mapEdgeSet (e.mapEdgeSet.symm ed) = ed := e.mapEdgeSet.apply_symm_apply ed
  simpa only [EdgeLabeling.pullback_apply, heq] using h1

/-- A finite simple graph `G` *admits a vertex-coloring `k`-weighting* if there exists an edge
weighting `ω : G.EdgeLabeling ℕ` taking values in `{1, ..., k}` whose induced weighted degrees form
a proper vertex coloring of `G` (independent of `Fintype` and `DecidableRel` instances). -/
def HasVertexColoringWeighting (G : SimpleGraph V) [Finite V] (k : ℕ) : Prop :=
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  ∃ ω : G.EdgeLabeling ℕ, ω.IsKWeighting k ∧ ω.IsVertexColoring

lemma hasVertexColoringWeighting_def (G : SimpleGraph V) [Finite V] (k : ℕ) :
    G.HasVertexColoringWeighting k = (let _ : Fintype V := Fintype.ofFinite V
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      ∃ ω : G.EdgeLabeling ℕ, ω.IsKWeighting k ∧ ω.IsVertexColoring) :=
  rfl

/-- Characterization of `SimpleGraph.HasVertexColoringWeighting` with respect to any `Fintype V`
and `DecidableRel G.Adj`. -/
theorem hasVertexColoringWeighting_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {k : ℕ} :
    G.HasVertexColoringWeighting k ↔
      ∃ ω : G.EdgeLabeling ℕ, ω.IsKWeighting k ∧ ω.IsVertexColoring := by
  rw [hasVertexColoringWeighting_def]
  exact exists_congr fun ω ↦ and_congr_right' (EdgeLabeling.isVertexColoring_congr_inst ω _ _ _ _)

/-- Monotonicity of `SimpleGraph.HasVertexColoringWeighting` in the weight bound `k`. -/
theorem HasVertexColoringWeighting.mono {G : SimpleGraph V} [Finite V] {k l : ℕ}
    (hk : G.HasVertexColoringWeighting k) (hkl : k ≤ l) : G.HasVertexColoringWeighting l := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  obtain ⟨ω, hωk, hωc⟩ := hasVertexColoringWeighting_iff.mp hk
  exact hasVertexColoringWeighting_iff.mpr ⟨ω, hωk.mono hkl, hωc⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.HasVertexColoringWeighting`. -/
theorem Iso.hasVertexColoringWeighting_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [Finite V] [Finite W] (e : G ≃g H) (k : ℕ) :
    G.HasVertexColoringWeighting k ↔ H.HasVertexColoringWeighting k := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  rw [_root_.SimpleGraph.hasVertexColoringWeighting_iff (G := G),
    _root_.SimpleGraph.hasVertexColoringWeighting_iff (G := H)]
  refine ⟨fun ⟨ω, hωk, hωc⟩ ↦ ⟨ω.pullback e.symm.toHom,
      (e.symm.isKWeighting_pullback_iff ω k).mpr hωk,
      (e.symm.isVertexColoring_pullback_iff ω).mpr hωc⟩,
    fun ⟨ω, hωk, hωc⟩ ↦ ⟨ω.pullback e.toHom,
      (e.isKWeighting_pullback_iff ω k).mpr hωk,
      (e.isVertexColoring_pullback_iff ω).mpr hωc⟩⟩

/-- The edgeless graph `⊥` on any finite vertex type admits a vertex-coloring `k`-weighting for
every `k : ℕ`. -/
@[simp]
theorem hasVertexColoringWeighting_bot [Finite V] (k : ℕ) :
    (⊥ : SimpleGraph V).HasVertexColoringWeighting k := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel (⊥ : SimpleGraph V).Adj := Classical.decRel _
  refine hasVertexColoringWeighting_iff.mpr ⟨fun _ ↦ 1, fun e ↦ False.elim ?_, ?_⟩
  · simpa using e.property
  · exact EdgeLabeling.isVertexColoring_bot _

end IsoAndExistence

/-! ### 3. Graphs Without Isolated Edges and Componentwise Reduction -/

section NoIsolatedEdge

variable {V W : Type*}

/-- A simple graph `G` has *no isolated edge* (equivalently, no $K_2$ connected component) if no
connected component of `G` is isomorphic to the complete graph $K_2$ on `Fin 2`. -/
def HasNoIsolatedEdge (G : SimpleGraph V) : Prop :=
  ∀ c : G.ConnectedComponent, ¬ Nonempty (G.induce c.supp ≃g (⊤ : SimpleGraph (Fin 2)))

lemma hasNoIsolatedEdge_def (G : SimpleGraph V) :
    G.HasNoIsolatedEdge =
      (∀ c : G.ConnectedComponent, ¬ Nonempty (G.induce c.supp ≃g (⊤ : SimpleGraph (Fin 2)))) :=
  rfl

@[simp, grind =]
lemma hasNoIsolatedEdge_iff {G : SimpleGraph V} :
    G.HasNoIsolatedEdge ↔
      ∀ c : G.ConnectedComponent, ¬ Nonempty (G.induce c.supp ≃g (⊤ : SimpleGraph (Fin 2))) :=
  Iff.rfl

private def Iso.induceConnectedComponentIso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : G.ConnectedComponent) :
    G.induce c.supp ≃g H.induce (e.connectedComponentEquiv c).supp where
  toEquiv := ConnectedComponent.isoEquivSupp e c
  map_rel_iff' := fun {_ _} ↦ e.map_adj_iff

/-- Graph isomorphisms preserve and reflect `SimpleGraph.HasNoIsolatedEdge`. -/
theorem Iso.hasNoIsolatedEdge_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.HasNoIsolatedEdge ↔ H.HasNoIsolatedEdge := by
  refine ⟨fun hG d ⟨φ⟩ ↦ ?_, fun hH c ⟨φ⟩ ↦ ?_⟩
  · let c := e.connectedComponentEquiv.symm d
    have hcd : e.connectedComponentEquiv c = d := e.connectedComponentEquiv.apply_symm_apply d
    exact hG c ⟨(e.induceConnectedComponentIso c).trans (hcd ▸ φ)⟩
  · exact hH (e.connectedComponentEquiv c) ⟨(e.induceConnectedComponentIso c).symm.trans φ⟩

/-- On a finite vertex type, a simple graph has no isolated edge if and only if no connected
component has cardinality `2`. -/
theorem hasNoIsolatedEdge_iff_forall_component_natCard_ne_two (G : SimpleGraph V) [Finite V] :
    G.HasNoIsolatedEdge ↔ ∀ c : G.ConnectedComponent, Nat.card c.supp ≠ 2 := by
  refine forall_congr' fun c ↦ not_congr ⟨fun ⟨φ⟩ ↦ ?_, fun hcard ↦ ?_⟩
  · simpa using Nat.card_congr φ.toEquiv
  · have _ : Fintype c.supp := Fintype.ofFinite c.supp
    have hfc : Fintype.card c.supp = 2 := by simpa [Nat.card_eq_fintype_card] using hcard
    let f : c.supp ≃ Fin 2 := Fintype.equivFinOfCardEq hfc
    refine ⟨⟨f, fun {a b} ↦ ?_⟩⟩
    simp only [top_adj, f.injective.ne_iff, induce_adj]
    refine ⟨fun hne ↦ ?_, fun h ↦ Subtype.ext_iff.not.mpr (G.ne_of_adj h)⟩
    have hc : (G.induce c.supp).Connected := c.connected_toSimpleGraph
    have _ : Nontrivial c.supp := ⟨⟨a, b, hne⟩⟩
    obtain ⟨w, haw⟩ := hc.preconnected.exists_adj_of_nontrivial a
    have hwa : f w ≠ f a := fun heq ↦ haw.ne' (f.injective heq)
    have hba : f b ≠ f a := fun heq ↦ hne (f.injective heq.symm)
    have hwb : w = b := f.injective (by
      have hfa := (f a).isLt; have hfb := (f b).isLt; have hfw := (f w).isLt
      exact Fin.ext (by
        have h1 : (f w).val ≠ (f a).val := fun h ↦ hwa (Fin.ext h)
        have h2 : (f b).val ≠ (f a).val := fun h ↦ hba (Fin.ext h)
        omega))
    exact hwb ▸ haw

private lemma walk_mem_pair_of_unique_neighbors {G : SimpleGraph V} {u v : V}
    (hu : ∀ w, G.Adj u w → w = v) (hv : ∀ w, G.Adj v w → w = u)
    {a b : V} (p : G.Walk a b) (ha : a = u ∨ a = v) : b = u ∨ b = v := by
  induction p with
  | nil => exact ha
  | @cons x y z hxy _ ih =>
    rcases ha with rfl | rfl
    · exact ih (Or.inr (hu y hxy))
    · exact ih (Or.inl (hv y hxy))

/-- Local adjacency characterization of `SimpleGraph.HasNoIsolatedEdge`: a graph has no isolated
edge if and only if every edge is adjacent to at least one other edge. -/
theorem hasNoIsolatedEdge_iff_forall_adj_exists_other_adj (G : SimpleGraph V) :
    G.HasNoIsolatedEdge ↔
      ∀ u v : V, G.Adj u v → (∃ w, w ≠ v ∧ G.Adj u w) ∨ (∃ w, w ≠ u ∧ G.Adj v w) := by
  constructor
  · intro hno u v huv
    by_contra h
    push Not at h
    obtain ⟨hu, hv⟩ := h
    have hu' : ∀ w, G.Adj u w → w = v := fun w hw ↦ by
      by_contra hne; exact hu w hne hw
    have hv' : ∀ w, G.Adj v w → w = u := fun w hw ↦ by
      by_contra hne; exact hv w hne hw
    let c : G.ConnectedComponent := G.connectedComponentMk u
    have huc : u ∈ c.supp := rfl
    have hvc : v ∈ c.supp := ConnectedComponent.sound huv.symm.reachable
    have hpair : ∀ x : c.supp, x.val = u ∨ x.val = v := fun x ↦ by
      obtain ⟨p⟩ := ConnectedComponent.exact x.property.symm
      exact walk_mem_pair_of_unique_neighbors hu' hv' p (Or.inl rfl)
    classical
    let f : c.supp ≃ Fin 2 :=
      { toFun := fun x ↦ if x.val = u then 0 else 1
        invFun := fun i ↦ if i = 0 then ⟨u, huc⟩ else ⟨v, hvc⟩
        left_inv := fun x ↦ by
          rcases hpair x with hx | hx
          · ext; simp [hx]
          · ext; simp [hx, huv.ne']
        right_inv := fun i ↦ by
          fin_cases i
          · simp
          · simp [huv.ne'] }
    refine hno c ⟨⟨f, fun {a b} ↦ ?_⟩⟩
    simp only [top_adj, induce_adj]
    rcases hpair a with ha | ha <;> rcases hpair b with hb | hb
    · simp [f, ha, hb]
    · simp [f, ha, hb, huv.ne', huv]
    · simp [f, ha, hb, huv.ne', huv.symm]
    · simp [f, ha, hb, huv.ne']
  · intro hall c ⟨φ⟩
    let a : c.supp := φ.symm 0
    let b : c.supp := φ.symm 1
    have hab : G.Adj a.val b.val := by
      have h01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
      simpa [a, b] using φ.symm.map_adj_iff.mpr h01
    rcases hall a.val b.val hab with ⟨w, hwb, haw⟩ | ⟨w, hwa, hbw⟩
    · let z : c.supp := ⟨w, c.mem_supp_of_adj_mem_supp a.property haw⟩
      have hza : φ z ≠ 0 := fun h0 ↦
        G.ne_of_adj haw
          (congrArg Subtype.val (φ.injective (h0.trans (φ.apply_symm_apply 0).symm)).symm)
      have hzb : φ z ≠ 1 := fun h1 ↦
        hwb (congrArg Subtype.val (φ.injective (h1.trans (φ.apply_symm_apply 1).symm)))
      have hlt := (φ z).isLt
      have h0 : (φ z).val ≠ 0 := fun h ↦ hza (Fin.ext h)
      have h1 : (φ z).val ≠ 1 := fun h ↦ hzb (Fin.ext h)
      omega
    · let z : c.supp := ⟨w, c.mem_supp_of_adj_mem_supp b.property hbw⟩
      have hza : φ z ≠ 0 := fun h0 ↦
        hwa (congrArg Subtype.val (φ.injective (h0.trans (φ.apply_symm_apply 0).symm)))
      have hzb : φ z ≠ 1 := fun h1 ↦
        G.ne_of_adj hbw
          (congrArg Subtype.val (φ.injective (h1.trans (φ.apply_symm_apply 1).symm)).symm)
      have hlt := (φ z).isLt
      have h0 : (φ z).val ≠ 0 := fun h ↦ hza (Fin.ext h)
      have h1 : (φ z).val ≠ 1 := fun h ↦ hzb (Fin.ext h)
      omega

/-- If a finite graph `G` has an isolated edge, then no edge labeling `ω : G.EdgeLabeling M` into
any additive commutative monoid `M` is vertex-coloring. -/
theorem not_isVertexColoring_of_not_hasNoIsolatedEdge {M : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M]
    (h : ¬ G.HasNoIsolatedEdge) (ω : G.EdgeLabeling M) :
    ¬ ω.IsVertexColoring := by
  rw [hasNoIsolatedEdge_iff_forall_adj_exists_other_adj] at h
  push Not at h
  obtain ⟨u, v, huv, hu, hv⟩ := h
  have hu' : ∀ w, G.Adj u w → w = v := fun w hw ↦ by
    by_contra hne; exact hu w hne hw
  have hv' : ∀ w, G.Adj v w → w = u := fun w hw ↦ by
    by_contra hne; exact hv w hne hw
  intro hcol
  apply hcol huv
  rw [EdgeLabeling.weightedDegree_of_unique_adj ω huv hu',
    EdgeLabeling.weightedDegree_of_unique_adj ω huv.symm hv',
    EdgeLabeling.get_comm]

/-- Necessary condition: every finite graph admitting a vertex-coloring `k`-weighting has no
isolated edge. -/
theorem HasVertexColoringWeighting.hasNoIsolatedEdge {G : SimpleGraph V} [Finite V] {k : ℕ}
    (h : G.HasVertexColoringWeighting k) : G.HasNoIsolatedEdge := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  obtain ⟨ω, _, hcol⟩ := hasVertexColoringWeighting_iff.mp h
  by_contra hno
  exact not_isVertexColoring_of_not_hasNoIsolatedEdge hno ω hcol

private lemma connectedComponent_induce_weightedDegree {M : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M] (c : G.ConnectedComponent)
    [Fintype c.supp] (ω₁ : G.EdgeLabeling M) (ω₂ : (G.induce c.supp).EdgeLabeling M)
    (hagree : ∀ x y : c.supp, ∀ h : G.Adj x.val y.val, ω₂.get x y h = ω₁.get x.val y.val h)
    (x : c.supp) :
    ω₂.weightedDegree x = ω₁.weightedDegree x.val := by
  rw [EdgeLabeling.weightedDegree_def, EdgeLabeling.weightedDegree_def]
  refine Finset.sum_bij
    (fun y _ ↦ ⟨y.val.val, (G.mem_neighborFinset x.val y.val.val).mpr
      (((G.induce c.supp).mem_neighborFinset x y.val).mp y.property)⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun y₁ _ y₂ _ h ↦ Subtype.ext (Subtype.ext (congrArg
        (fun z : G.neighborFinset x.val ↦ z.val) h)))
    (fun w _ ↦ by
      have hadj : G.Adj x.val w.val := (G.mem_neighborFinset x.val w.val).mp w.property
      have hw : w.val ∈ c.supp := c.mem_supp_of_adj_mem_supp x.property hadj
      exact ⟨⟨⟨w.val, hw⟩, ((G.induce c.supp).mem_neighborFinset x ⟨w.val, hw⟩).mpr hadj⟩,
        Finset.mem_attach _ _, Subtype.ext rfl⟩)
    (fun y _ ↦ hagree x y.val (((G.induce c.supp).mem_neighborFinset x y.val).mp y.property))

/-- A finite simple graph admits a vertex-coloring `k`-weighting if and only if each of its
connected components does. -/
theorem hasVertexColoringWeighting_iff_forall_connectedComponent (G : SimpleGraph V) [Finite V]
    (k : ℕ) :
    G.HasVertexColoringWeighting k ↔
      ∀ c : G.ConnectedComponent, (G.induce c.supp).HasVertexColoringWeighting k := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨fun hG c ↦ ?_, fun hcomps ↦ ?_⟩
  · obtain ⟨ω, hωk, hωc⟩ := hasVertexColoringWeighting_iff.mp hG
    let _ : Fintype c.supp := Fintype.ofFinite c.supp
    let ωc : (G.induce c.supp).EdgeLabeling ℕ := ω.pullback (Embedding.induce c.supp).toHom
    refine hasVertexColoringWeighting_iff.mpr ⟨ωc, fun e ↦ hωk _, fun x y hxy ↦ ?_⟩
    rw [connectedComponent_induce_weightedDegree c ω ωc (fun _ _ _ ↦ rfl) x,
      connectedComponent_induce_weightedDegree c ω ωc (fun _ _ _ ↦ rfl) y]
    exact hωc hxy
  · have hcomp_ex : ∀ c : G.ConnectedComponent,
        let _ : Fintype c.supp := Fintype.ofFinite c.supp
        ∃ ωc : (G.induce c.supp).EdgeLabeling ℕ, ωc.IsKWeighting k ∧ ωc.IsVertexColoring :=
      fun c ↦ by
        let _ : Fintype c.supp := Fintype.ofFinite c.supp
        exact hasVertexColoringWeighting_iff.mp (hcomps c)
    choose ωc hck hcc using hcomp_ex
    have hcast : ∀ {c₁ c₂ : G.ConnectedComponent} (_hc : c₁ = c₂) {u v : V}
        (hu₁ : u ∈ c₁.supp) (hv₁ : v ∈ c₁.supp) (hu₂ : u ∈ c₂.supp) (hv₂ : v ∈ c₂.supp)
        (h : G.Adj u v),
        (ωc c₁).get ⟨u, hu₁⟩ ⟨v, hv₁⟩ h = (ωc c₂).get ⟨u, hu₂⟩ ⟨v, hv₂⟩ h := by
      rintro c _ rfl _ _ _ _ _ _ _; rfl
    have hmem_self : ∀ x : V, x ∈ (G.connectedComponentMk x).supp := fun _ ↦ rfl
    let ω : G.EdgeLabeling ℕ :=
      EdgeLabeling.mk
        (fun u v h ↦
          (ωc (G.connectedComponentMk u)).get ⟨u, hmem_self u⟩
            ⟨v, (G.connectedComponentMk u).mem_supp_of_adj_mem_supp (hmem_self u) h⟩ h)
        (fun u v h ↦ by
          have hc : G.connectedComponentMk v = G.connectedComponentMk u :=
            ConnectedComponent.sound h.symm.reachable
          let cu := G.connectedComponentMk u
          have hv_cu : v ∈ cu.supp := cu.mem_supp_of_adj_mem_supp (hmem_self u) h
          refine (hcast hc (hmem_self v)
            ((G.connectedComponentMk v).mem_supp_of_adj_mem_supp (hmem_self v) h.symm)
            hv_cu (hmem_self u) h.symm).trans ?_
          exact EdgeLabeling.get_comm (C := ωc cu) ⟨u, hmem_self u⟩ ⟨v, hv_cu⟩
            (show (G.induce cu.supp).Adj ⟨v, hv_cu⟩ ⟨u, hmem_self u⟩ from h.symm))
    refine hasVertexColoringWeighting_iff.mpr ⟨ω, ?_, ?_⟩
    · rintro ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | _ u v =>
        exact hck (G.connectedComponentMk u)
          ⟨s(⟨u, hmem_self u⟩,
            ⟨v, (G.connectedComponentMk u).mem_supp_of_adj_mem_supp (hmem_self u) he⟩), he⟩
    · intro u v huv
      set c := G.connectedComponentMk u
      have hv : v ∈ c.supp := c.mem_supp_of_adj_mem_supp (hmem_self u) huv
      let _ : Fintype c.supp := Fintype.ofFinite c.supp
      have hagree : ∀ x y : c.supp, ∀ h : G.Adj x.val y.val,
          (ωc c).get x y h = ω.get x.val y.val h := fun x y h ↦ by
        simp only [ω, EdgeLabeling.get_mk]
        exact (hcast x.property (hmem_self x.val)
          ((G.connectedComponentMk x.val).mem_supp_of_adj_mem_supp (hmem_self x.val) h)
          x.property y.property h).symm
      rw [← connectedComponent_induce_weightedDegree c ω (ωc c) hagree ⟨u, hmem_self u⟩,
        ← connectedComponent_induce_weightedDegree c ω (ωc c) hagree ⟨v, hv⟩]
      exact hcc c (u := ⟨u, hmem_self u⟩) (v := ⟨v, hv⟩) huv

/-- To prove that a finite graph `G` without isolated edges admits a vertex-coloring
`k`-weighting, it suffices to verify this on every connected component of `G` with at least `3`
vertices. -/
theorem hasVertexColoringWeighting_of_connected_ge_three (G : SimpleGraph V) [Finite V] {k : ℕ}
    (hno : G.HasNoIsolatedEdge)
    (hconn : ∀ c : G.ConnectedComponent, 3 ≤ Nat.card c.supp →
      (G.induce c.supp).HasVertexColoringWeighting k) :
    G.HasVertexColoringWeighting k := by
  rw [hasVertexColoringWeighting_iff_forall_connectedComponent]
  intro c
  have hpos : 0 < Nat.card c.supp := by
    have _ : Nonempty c.supp := c.nonempty_supp.to_subtype
    exact Nat.card_pos
  have hne2 : Nat.card c.supp ≠ 2 :=
    (hasNoIsolatedEdge_iff_forall_component_natCard_ne_two G).mp hno c
  by_cases h1 : Nat.card c.supp = 1
  · have _ : Subsingleton c.supp := (Nat.card_eq_one_iff_unique.mp h1).1
    have hbot : G.induce c.supp = ⊥ := by
      ext a b
      simp only [induce_adj, bot_adj, iff_false]
      exact fun hab ↦ G.ne_of_adj hab (congrArg Subtype.val (Subsingleton.elim a b))
    rw [hbot]
    exact hasVertexColoringWeighting_bot k
  · exact hconn c (by omega)

end NoIsolatedEdge

/-- Universe-uniform reduction of `SimpleGraph.HasVertexColoringWeighting` for graphs without
isolated edges to connected finite graphs on at least `3` vertices. -/
theorem hasVertexColoringWeighting_of_forall_connected_ge_three.{u} {V : Type u} (G : SimpleGraph V)
    [Finite V] {k : ℕ} (hno : G.HasNoIsolatedEdge)
    (hconn : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.Connected → 3 ≤ Fintype.card W → H.HasVertexColoringWeighting k) :
    G.HasVertexColoringWeighting k := by
  refine G.hasVertexColoringWeighting_of_connected_ge_three hno fun c h3 ↦ ?_
  let _ : Fintype c.supp := Fintype.ofFinite c.supp
  let _ : DecidableRel (G.induce c.supp).Adj := Classical.decRel _
  have hcard : 3 ≤ Fintype.card c.supp := by
    rwa [← Nat.card_eq_fintype_card]
  exact hconn (G.induce c.supp) c.connected_toSimpleGraph hcard

/-! ### 4. Structural Connectivity Lemmas -/

section ConnectivityLemmas

variable {V : Type*}

/-- Every connected finite graph on at least `2` vertices contains a vertex whose deletion leaves
a connected induced subgraph (for example, a leaf of any spanning tree). -/
theorem Connected.exists_connected_induce_compl_singleton [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    ∃ v₀ : V, (G.induce ({v₀}ᶜ : Set V)).Connected := by
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact hconn.exists_connected_induce_compl_singleton_of_finite_nontrivial

/-- **Connectivity of maximum cuts.** If `G` is a connected finite graph and `(S, T)` is a maximum
cut of `G`, then the spanning bipartite subgraph `G.between (S : Set V) (T : Set V)` of crossing
edges is connected. -/
theorem IsMaxCut.connected_between [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S T : Finset V} (hconn : G.Connected) (hmax : G.IsMaxCut S T) :
    (G.between (S : Set V) (T : Set V)).Connected := by
  classical
  let B : SimpleGraph V := G.between (S : Set V) (T : Set V)
  have _ : Nonempty V := hconn.nonempty
  refine Connected.mk fun x y ↦ ?_
  by_contra hxy
  let C : Finset V := Finset.univ.filter fun v ↦ B.Reachable x v
  have hxC : x ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ x, Reachable.refl x⟩
  have hyC : y ∉ C := fun h ↦ hxy (Finset.mem_filter.mp h).2
  have hclosed : ∀ u v : V, B.Adj u v → (u ∈ C ↔ v ∈ C) := fun u v huv ↦ by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hxu ↦ hxu.trans huv.reachable, fun hxv ↦ hxv.trans huv.symm.reachable⟩
  obtain ⟨p⟩ := hconn.preconnected x y
  obtain ⟨d, _, hd_fst, hd_snd⟩ :=
    p.exists_boundary_dart (C : Set V) (Finset.mem_coe.mpr hxC) (by simpa using hyC)
  let u₀ : V := d.fst
  let v₀ : V := d.snd
  have hu₀C : u₀ ∈ C := Finset.mem_coe.mp hd_fst
  have hv₀C : v₀ ∉ C := by simpa using hd_snd
  have huv₀ : G.Adj u₀ v₀ := d.adj
  have hnotB : ¬ B.Adj u₀ v₀ := fun hB ↦ hv₀C ((hclosed u₀ v₀ hB).mp hu₀C)
  let S' : Finset V := (S \ C) ∪ (T ∩ C)
  let T' : Finset V := (T \ C) ∪ (S ∩ C)
  have hmemS' : ∀ v, v ∈ S' ↔ (v ∈ C ∧ v ∈ T) ∨ (v ∉ C ∧ v ∈ S) := fun v ↦ by
    simp only [S', Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hmemT' : ∀ v, v ∈ T' ↔ (v ∈ C ∧ v ∈ S) ∨ (v ∉ C ∧ v ∈ T) := fun v ↦ by
    simp only [T', Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hbip' : IsBipartition S' T' := by
    refine ⟨Finset.disjoint_left.mpr fun v hvS' hvT' ↦ ?_, ?_⟩
    · rw [hmemS'] at hvS'; rw [hmemT'] at hvT'
      rcases hvS' with ⟨hC, hvT⟩ | ⟨hC, hvS⟩ <;> rcases hvT' with ⟨hC', hvS⟩ | ⟨hC', hvT⟩
      · exact Finset.disjoint_left.mp hmax.1.1 hvS hvT
      · exact hC' hC
      · exact hC hC'
      · exact Finset.disjoint_left.mp hmax.1.1 hvS hvT
    · ext v
      simp only [Finset.mem_union, hmemS', hmemT', Finset.mem_univ, iff_true]
      rcases hmax.1.mem_or_mem v with hvS | hvT <;> by_cases hvC : v ∈ C <;> tauto
  let B' : SimpleGraph V := G.between (S' : Set V) (T' : Set V)
  have hle : B ≤ B' := fun u v huv ↦ by
    have hiff := hclosed u v huv
    refine ⟨huv.1, ?_⟩
    rcases huv.2 with ⟨huS, hvT⟩ | ⟨huT, hvS⟩ <;> by_cases huC : u ∈ C
    · have hvC : v ∈ C := hiff.mp huC
      exact Or.inr ⟨(hmemT' u).mpr (Or.inl ⟨huC, huS⟩), (hmemS' v).mpr (Or.inl ⟨hvC, hvT⟩)⟩
    · have hvC : v ∉ C := mt hiff.mpr huC
      exact Or.inl ⟨(hmemS' u).mpr (Or.inr ⟨huC, huS⟩), (hmemT' v).mpr (Or.inr ⟨hvC, hvT⟩)⟩
    · have hvC : v ∈ C := hiff.mp huC
      exact Or.inl ⟨(hmemS' u).mpr (Or.inl ⟨huC, huT⟩), (hmemT' v).mpr (Or.inl ⟨hvC, hvS⟩)⟩
    · have hvC : v ∉ C := mt hiff.mpr huC
      exact Or.inr ⟨(hmemT' u).mpr (Or.inr ⟨huC, huT⟩), (hmemS' v).mpr (Or.inr ⟨hvC, hvS⟩)⟩
  have hB' : B'.Adj u₀ v₀ := by
    refine ⟨huv₀, ?_⟩
    rcases hmax.1.mem_or_mem u₀ with huS | huT <;> rcases hmax.1.mem_or_mem v₀ with hvS | hvT
    · exact Or.inr ⟨(hmemT' u₀).mpr (Or.inl ⟨hu₀C, huS⟩), (hmemS' v₀).mpr (Or.inr ⟨hv₀C, hvS⟩)⟩
    · exact absurd ⟨huv₀, Or.inl ⟨huS, hvT⟩⟩ hnotB
    · exact absurd ⟨huv₀, Or.inr ⟨huT, hvS⟩⟩ hnotB
    · exact Or.inl ⟨(hmemS' u₀).mpr (Or.inl ⟨hu₀C, huT⟩), (hmemT' v₀).mpr (Or.inr ⟨hv₀C, hvT⟩)⟩
  have hssub : B.edgeFinset ⊂ B'.edgeFinset := by
    refine Finset.ssubset_iff_of_subset (edgeFinset_mono hle) |>.mpr
      ⟨s(u₀, v₀), mem_edgeFinset.mpr hB', ?_⟩
    simpa [mem_edgeFinset] using hnotB
  have hlt : G.cutEdgeCount S T < G.cutEdgeCount S' T' := by
    rw [G.cutEdgeCount_eq_card_edgeFinset_between hmax.1.1,
      G.cutEdgeCount_eq_card_edgeFinset_between hbip'.1]
    exact Finset.card_lt_card hssub
  exact not_lt_of_ge (hmax.2 S' T' hbip') hlt

end ConnectivityLemmas

/-! ### 5. Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

/-- Negative witness on `Fin 2`: the complete graph $K_2$ has an isolated edge. -/
theorem not_hasNoIsolatedEdge_top_fin_two : ¬ (⊤ : SimpleGraph (Fin 2)).HasNoIsolatedEdge := by
  rw [hasNoIsolatedEdge_iff_forall_adj_exists_other_adj]
  push Not
  refine ⟨0, 1, by decide, fun w hw h0w ↦ ?_, fun w hw h1w ↦ ?_⟩
  · fin_cases w <;> simp_all
  · fin_cases w <;> simp_all

/-- Negative witness on `Fin 2`: $K_2$ admits no vertex-coloring `k`-weighting for any `k`. -/
theorem not_hasVertexColoringWeighting_top_fin_two (k : ℕ) :
    ¬ (⊤ : SimpleGraph (Fin 2)).HasVertexColoringWeighting k :=
  fun h ↦ not_hasNoIsolatedEdge_top_fin_two h.hasNoIsolatedEdge

/-- Negative witness on `Fin 3`: the triangle $K_3$ admits no vertex-coloring `2`-weighting. -/
theorem not_hasVertexColoringWeighting_top_fin_three_two :
    ¬ (⊤ : SimpleGraph (Fin 3)).HasVertexColoringWeighting 2 := by
  intro h
  obtain ⟨ω, hω2, hωc⟩ := hasVertexColoringWeighting_iff.mp h
  let a : ℕ := ω.get 0 1 (by decide)
  let b : ℕ := ω.get 0 2 (by decide)
  let c : ℕ := ω.get 1 2 (by decide)
  have hd0 : ω.weightedDegree 0 = a + b := by
    rw [EdgeLabeling.weightedDegree_eq_sum_univ, Fin.sum_univ_three]
    simp [a, b]
  have hd1 : ω.weightedDegree 1 = a + c := by
    rw [EdgeLabeling.weightedDegree_eq_sum_univ, Fin.sum_univ_three]
    have h10 : ω.get 1 0 (by decide) = a := ω.get_comm 0 1 _
    simp [a, c, h10]
  have hd2 : ω.weightedDegree 2 = b + c := by
    rw [EdgeLabeling.weightedDegree_eq_sum_univ, Fin.sum_univ_three]
    have h20 : ω.get 2 0 (by decide) = b := ω.get_comm 0 2 _
    have h21 : ω.get 2 1 (by decide) = c := ω.get_comm 1 2 _
    simp [b, c, h20, h21]
  have h01 : ω.weightedDegree 0 ≠ ω.weightedDegree 1 := hωc (by decide)
  have h02 : ω.weightedDegree 0 ≠ ω.weightedDegree 2 := hωc (by decide)
  have h12 : ω.weightedDegree 1 ≠ ω.weightedDegree 2 := hωc (by decide)
  have ha := hω2 ⟨s(0, 1), by decide⟩
  have hb := hω2 ⟨s(0, 2), by decide⟩
  have hc := hω2 ⟨s(1, 2), by decide⟩
  change 1 ≤ a ∧ a ≤ 2 at ha
  change 1 ≤ b ∧ b ≤ 2 at hb
  change 1 ≤ c ∧ c ≤ 2 at hc
  omega

/-- Positive witness on `Fin 3`: the triangle $K_3$ admits a vertex-coloring `3`-weighting
(assigning weights `1, 2, 3` to its three edges, yielding weighted degrees `3, 4, 5`). -/
theorem hasVertexColoringWeighting_top_fin_three_three :
    (⊤ : SimpleGraph (Fin 3)).HasVertexColoringWeighting 3 := by
  refine hasVertexColoringWeighting_iff.mpr ?_
  let ω : (⊤ : SimpleGraph (Fin 3)).EdgeLabeling ℕ :=
    EdgeLabeling.mk (fun u v _ ↦ u.val + v.val) (fun u v _ ↦ add_comm v.val u.val)
  refine ⟨ω, ?_, ?_⟩
  · rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      change 1 ≤ u.val + v.val ∧ u.val + v.val ≤ 3
      fin_cases u <;> fin_cases v <;> simp_all
  · have hd0 : ω.weightedDegree 0 = 3 := by
      rw [EdgeLabeling.weightedDegree_eq_sum_univ, Fin.sum_univ_three]
      simp [ω, EdgeLabeling.get_mk]
    have hd1 : ω.weightedDegree 1 = 4 := by
      rw [EdgeLabeling.weightedDegree_eq_sum_univ, Fin.sum_univ_three]
      simp [ω, EdgeLabeling.get_mk]
    have hd2 : ω.weightedDegree 2 = 5 := by
      rw [EdgeLabeling.weightedDegree_eq_sum_univ, Fin.sum_univ_three]
      simp [ω, EdgeLabeling.get_mk]
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all

/-- Positive witness on `Fin 3`: the triangle $K_3$ has no isolated edge. -/
theorem hasNoIsolatedEdge_top_fin_three : (⊤ : SimpleGraph (Fin 3)).HasNoIsolatedEdge :=
  hasVertexColoringWeighting_top_fin_three_three.hasNoIsolatedEdge

end Witnesses

/-! ### 6. Vertex-Coloring Edge-Weightings of Cycle Graphs -/

section CycleGraph

/-- Every cycle graph `cycleGraph n` on `n ≥ 3` vertices has no isolated edge. -/
theorem hasNoIsolatedEdge_cycleGraph {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).HasNoIsolatedEdge := by
  have _ : NeZero n := ⟨by omega⟩
  rw [hasNoIsolatedEdge_iff_forall_adj_exists_other_adj]
  intro u v huv
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with rfl | rfl
  · exact Or.inr ⟨u + 1 + 1, TauCeti.add_one_add_one_ne_self hn u,
      TauCeti.cycleGraph_adj_add_one hn (u + 1)⟩
  · exact Or.inl ⟨v + 1 + 1, TauCeti.add_one_add_one_ne_self hn v,
      TauCeti.cycleGraph_adj_add_one hn (v + 1)⟩

/-- A cycle graph `cycleGraph n` has no isolated edge if and only if `n ≠ 2`. -/
theorem hasNoIsolatedEdge_cycleGraph_iff (n : ℕ) :
    (cycleGraph n).HasNoIsolatedEdge ↔ n ≠ 2 := by
  match n with
  | 0 => rw [cycleGraph_zero_eq_bot]
         exact ⟨fun _ ↦ by decide, fun _ ↦ (hasVertexColoringWeighting_bot 0).hasNoIsolatedEdge⟩
  | 1 => rw [cycleGraph_one_eq_bot]
         exact ⟨fun _ ↦ by decide, fun _ ↦ (hasVertexColoringWeighting_bot 0).hasNoIsolatedEdge⟩
  | 2 => rw [cycleGraph_two_eq_top]
         exact ⟨fun h ↦ False.elim (not_hasNoIsolatedEdge_top_fin_two h), fun h ↦ absurd rfl h⟩
  | m + 3 => exact ⟨fun _ ↦ by omega, fun _ ↦ hasNoIsolatedEdge_cycleGraph (by omega)⟩

private lemma weightedDegree_cycleGraph_eq {M : Type*} [AddCommMonoid M] {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) (ω : (cycleGraph n).EdgeLabeling M) (i : Fin n) :
    ω.weightedDegree i =
      ω.get (i - 1) (i - 1 + 1) (TauCeti.cycleGraph_adj_add_one hn (i - 1)) +
        ω.get i (i + 1) (TauCeti.cycleGraph_adj_add_one hn i) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [EdgeLabeling.weightedDegree_eq_sum_univ,
    ← Finset.sum_subset (Finset.subset_univ ((cycleGraph (m + 2)).neighborFinset i))
      fun w _ hw ↦ dite_eq_right (mt ((cycleGraph (m + 2)).mem_neighborFinset i w).mpr hw),
    cycleGraph_neighborFinset, Finset.sum_pair (TauCeti.add_one_ne_sub_one hn i).symm]
  have hpred : (cycleGraph (m + 2)).Adj i (i - 1) := by
    simpa [sub_add_cancel] using (TauCeti.cycleGraph_adj_add_one hn (i - 1)).symm
  have hsucc : (cycleGraph (m + 2)).Adj i (i + 1) := TauCeti.cycleGraph_adj_add_one hn i
  rw [dite_eq_left hpred, dite_eq_left hsucc]
  have heq : (⟨s(i, i - 1), hpred⟩ : (cycleGraph (m + 2)).edgeSet) =
      ⟨s(i - 1, i - 1 + 1), TauCeti.cycleGraph_adj_add_one hn (i - 1)⟩ :=
    Subtype.ext (by dsimp only; rw [Sym2.eq_swap, sub_add_cancel])
  exact congrArg (· + _) (congrArg ω heq)

private def cycleEdgeLabeling {M : Type*} {n : ℕ} [NeZero n] (hn : 3 ≤ n) (w : Fin n → M) :
    (cycleGraph n).EdgeLabeling M :=
  EdgeLabeling.mk (fun u v _ ↦ if v = u + 1 then w u else w v) fun u v huv ↦ by
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with rfl | rfl
    · rw [ite_eq_left rfl, ite_eq_right (TauCeti.add_one_add_one_ne_self hn u).symm]
    · rw [ite_eq_right (TauCeti.add_one_add_one_ne_self hn v).symm, ite_eq_left rfl]

private lemma weightedDegree_cycleEdgeLabeling {M : Type*} [AddCommMonoid M] {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) (w : Fin n → M) (i : Fin n) :
    (cycleEdgeLabeling hn w).weightedDegree i = w (i - 1) + w i := by
  rw [weightedDegree_cycleGraph_eq hn]
  simp [cycleEdgeLabeling, EdgeLabeling.get_mk]

private lemma isKWeighting_cycleEdgeLabeling {n k : ℕ} [NeZero n] (hn : 3 ≤ n)
    {w : Fin n → ℕ} (hw : ∀ i : Fin n, 1 ≤ w i ∧ w i ≤ k) :
    (cycleEdgeLabeling hn w).IsKWeighting k := by
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    change 1 ≤ (if v = u + 1 then w u else w v) ∧ (if v = u + 1 then w u else w v) ≤ k
    split_ifs <;> exact hw _

private lemma isVertexColoring_cycleEdgeLabeling {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {w : Fin n → ℕ} (hstep : ∀ j : Fin n, w j ≠ w (j + 1 + 1)) :
    (cycleEdgeLabeling hn w).IsVertexColoring := by
  have hsucc : ∀ u : Fin n,
      (cycleEdgeLabeling hn w).weightedDegree u ≠
        (cycleEdgeLabeling hn w).weightedDegree (u + 1) := fun u ↦ by
    rw [weightedDegree_cycleEdgeLabeling hn w u,
      weightedDegree_cycleEdgeLabeling hn w (u + 1), add_sub_cancel_right]
    have hne := hstep (u - 1)
    rw [sub_add_cancel] at hne
    omega
  intro u v huv
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with rfl | rfl
  · exact hsucc u
  · exact (hsucc v).symm

private lemma val_add_one_add_one_cycle {n : ℕ} [NeZero n] (hn : 3 ≤ n) (j : Fin n) :
    (j + 1 + 1).val = if j.val + 2 < n then j.val + 2 else j.val + 2 - n := by
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hmod : (j + 1 + 1).val = (j.val + 2) % n := by
    rw [Fin.val_add, Fin.val_add, h1, Nat.mod_add_mod, add_assoc]
  rw [hmod]
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · rw [Nat.mod_eq_sub_mod (by omega)]
    exact Nat.mod_eq_of_lt (by have := j.isLt; omega)

/-- For `n ≥ 3`, the cycle graph `cycleGraph n` admits a vertex-coloring `2`-weighting if and only
if `4 ∣ n`. -/
theorem hasVertexColoringWeighting_cycleGraph_two_iff {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).HasVertexColoringWeighting 2 ↔ 4 ∣ n := by
  have _ : NeZero n := ⟨by omega⟩
  constructor
  · intro h
    obtain ⟨ω, hω2, hωc⟩ := hasVertexColoringWeighting_iff.mp h
    let a : Fin n → ℕ := fun j ↦ ω.get j (j + 1) (TauCeti.cycleGraph_adj_add_one hn j)
    have ha_bounds : ∀ j : Fin n, 1 ≤ a j ∧ a j ≤ 2 := fun j ↦
      hω2 ⟨s(j, j + 1), TauCeti.cycleGraph_adj_add_one hn j⟩
    have hdeg_succ : ∀ i : Fin n, ω.weightedDegree (i + 1) = a i + a (i + 1) := fun i ↦ by
      rw [weightedDegree_cycleGraph_eq hn ω (i + 1)]
      exact congrArg (· + a (i + 1)) (congrArg ω (Subtype.ext (by simp)))
    have ha_step : ∀ j : Fin n, a j ≠ a (j + 1 + 1) := fun j ↦ by
      have hne := hωc (TauCeti.cycleGraph_adj_add_one hn (j + 1))
      rw [hdeg_succ j, hdeg_succ (j + 1)] at hne; omega
    let f : ℕ → ℕ := fun k ↦ a (Fin.ofNat n k)
    have hf_bounds : ∀ k : ℕ, 1 ≤ f k ∧ f k ≤ 2 := fun k ↦ ha_bounds (Fin.ofNat n k)
    have hf_step2 : ∀ k : ℕ, f (k + 2) = 3 - f k := fun k ↦ by
      have hcast : Fin.ofNat n (k + 2) = Fin.ofNat n k + 1 + 1 := Fin.ext <| by
        rw [Fin.val_ofNat, val_add_one_add_one_cycle hn (Fin.ofNat n k), Fin.val_ofNat]
        split_ifs with hlt
        · exact (Nat.mod_add_mod k n 2).symm.trans (Nat.mod_eq_of_lt hlt)
        · have hk := Nat.mod_lt k (by omega : 0 < n)
          rw [← Nat.mod_eq_of_lt (by omega : k % n + 2 - n < n),
            ← Nat.mod_eq_sub_mod (by omega), Nat.mod_add_mod]
      have hne : f k ≠ f (k + 2) := by dsimp only [f]; rw [hcast]; exact ha_step _
      have hb0 := hf_bounds k; have hb2 := hf_bounds (k + 2); omega
    have hf_step4 : ∀ k : ℕ, f (k + 4) = f k := fun k ↦ by
      have hs0 := hf_step2 k; have hs2 := hf_step2 (k + 2)
      rw [show k + 2 + 2 = k + 4 by omega] at hs2
      have hb0 := hf_bounds k; omega
    have hf_mul4 : ∀ k q : ℕ, f (k + 4 * q) = f k := fun k q ↦ by
      induction q with
      | zero => simp
      | succ q ih => rw [show k + 4 * (q + 1) = (k + 4 * q) + 4 by omega, hf_step4, ih]
    have hf_per : ∀ k : ℕ, f (k + n) = f k := fun k ↦
      congrArg a (Fin.ext (by simp [Nat.add_mod_right]))
    have hf_mod : ∀ k : ℕ, f (k + n % 4) = f k := fun k ↦
      (hf_mul4 (k + n % 4) (n / 4)).symm.trans ((congrArg f (by omega)).trans (hf_per k))
    have hm0 : f (n % 4) = f 0 := by simpa using hf_mod 0
    have hm1 := hf_mod 1
    have hs0 : f 2 = 3 - f 0 := hf_step2 0
    have hs1 : f 3 = 3 - f 1 := hf_step2 1
    have hs2 : f 4 = 3 - f 2 := hf_step2 2
    have hb0 := hf_bounds 0; have hb1 := hf_bounds 1
    rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with hr | hr | hr | hr
    · exact Nat.dvd_of_mod_eq_zero hr
    · rw [hr] at hm0 hm1; change f 2 = f 1 at hm1; omega
    · rw [hr] at hm0; omega
    · rw [hr] at hm0 hm1; change f 4 = f 1 at hm1; omega
  · rintro ⟨q, hq⟩
    let w : Fin n → ℕ := fun i ↦ if i.val % 4 < 2 then 1 else 2
    refine hasVertexColoringWeighting_iff.mpr
      ⟨cycleEdgeLabeling hn w,
        isKWeighting_cycleEdgeLabeling hn fun i ↦ by dsimp only [w]; split_ifs <;> omega,
        isVertexColoring_cycleEdgeLabeling hn fun j ↦ ?_⟩
    have hj := j.isLt; dsimp only [w]; rw [val_add_one_add_one_cycle hn j]; split_ifs <;> omega

/-- Every cycle graph `cycleGraph n` (`n ≥ 3`) whose length is divisible by `4` admits a
vertex-coloring `2`-weighting. -/
theorem hasVertexColoringWeighting_cycleGraph_two_of_dvd {n : ℕ} (hn : 3 ≤ n) (h4 : 4 ∣ n) :
    (cycleGraph n).HasVertexColoringWeighting 2 :=
  (hasVertexColoringWeighting_cycleGraph_two_iff hn).mpr h4

/-- If `n ≥ 3` and `4` does not divide `n`, then `cycleGraph n` admits no vertex-coloring
`2`-weighting. -/
theorem not_hasVertexColoringWeighting_cycleGraph_two_of_not_dvd {n : ℕ} (hn : 3 ≤ n)
    (h4 : ¬ 4 ∣ n) : ¬ (cycleGraph n).HasVertexColoringWeighting 2 :=
  mt (hasVertexColoringWeighting_cycleGraph_two_iff hn).mp h4

/-- Across all natural numbers `n`, `cycleGraph n` admits a vertex-coloring `2`-weighting if and
only if `n = 1` or `4 ∣ n` (noting `cycleGraph 0` and `cycleGraph 1` are edgeless). -/
theorem hasVertexColoringWeighting_cycleGraph_two_iff_eq_one_or_dvd (n : ℕ) :
    (cycleGraph n).HasVertexColoringWeighting 2 ↔ n = 1 ∨ 4 ∣ n := by
  match n with
  | 0 => rw [cycleGraph_zero_eq_bot]
         exact ⟨fun _ ↦ Or.inr (dvd_zero 4), fun _ ↦ hasVertexColoringWeighting_bot 2⟩
  | 1 => rw [cycleGraph_one_eq_bot]
         exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hasVertexColoringWeighting_bot 2⟩
  | 2 => rw [cycleGraph_two_eq_top]
         exact ⟨fun h ↦ False.elim (not_hasNoIsolatedEdge_top_fin_two h.hasNoIsolatedEdge),
           fun h ↦ False.elim (by omega)⟩
  | m + 3 => rw [hasVertexColoringWeighting_cycleGraph_two_iff (by omega)]
             exact ⟨Or.inr, fun h ↦ h.resolve_left (by omega)⟩

/-- Every cycle graph `cycleGraph n` on `n ≥ 3` vertices admits a vertex-coloring `3`-weighting. -/
theorem hasVertexColoringWeighting_cycleGraph_three {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).HasVertexColoringWeighting 3 := by
  have _ : NeZero n := ⟨by omega⟩
  let w : Fin n → ℕ := fun i ↦
    if n % 4 = 0 then (if i.val % 4 < 2 then 1 else 2)
    else if n % 4 = 1 then (if i.val = n - 1 then 3 else if i.val % 4 < 2 then 1 else 2)
    else if n % 4 = 2 then (if n - 2 ≤ i.val then 3 else if i.val % 4 < 2 then 1 else 2)
    else (if i.val = n - 2 then 3 else if i.val = n - 1 then 2 else if i.val % 4 < 2 then 1 else 2)
  refine hasVertexColoringWeighting_iff.mpr
    ⟨cycleEdgeLabeling hn w,
      isKWeighting_cycleEdgeLabeling hn fun i ↦ by dsimp only [w]; split_ifs <;> omega,
      isVertexColoring_cycleEdgeLabeling hn fun j ↦ ?_⟩
  have hj := j.isLt
  have hdiv : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  dsimp only [w]; rw [val_add_one_add_one_cycle hn j]; split_ifs <;> omega

/-- Across all natural numbers `n`, the cycle graph `cycleGraph n` admits a vertex-coloring
`3`-weighting if and only if `n ≠ 2`. -/
theorem hasVertexColoringWeighting_cycleGraph_three_iff (n : ℕ) :
    (cycleGraph n).HasVertexColoringWeighting 3 ↔ n ≠ 2 := by
  rw [← hasNoIsolatedEdge_cycleGraph_iff]
  refine ⟨HasVertexColoringWeighting.hasNoIsolatedEdge, fun h ↦ ?_⟩
  match n with
  | 0 => rw [cycleGraph_zero_eq_bot]; exact hasVertexColoringWeighting_bot 3
  | 1 => rw [cycleGraph_one_eq_bot]; exact hasVertexColoringWeighting_bot 3
  | 2 => exact False.elim (((hasNoIsolatedEdge_cycleGraph_iff 2).mp h) rfl)
  | m + 3 => exact hasVertexColoringWeighting_cycleGraph_three (by omega)

end CycleGraph

end SimpleGraph
