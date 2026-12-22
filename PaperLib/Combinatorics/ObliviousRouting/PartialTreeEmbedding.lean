/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.WeightedGraph.HopDistance
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Partial Tree Embeddings and Hop-Constrained Tree Distributions

This module develops standard Lean axioms foundational infrastructure for partial tree embeddings
and
$h$-hop partial embedding distributions on simple graphs `SimpleGraph V`:

1. **Bounded-hop walk finiteness and edge-transfer helper**: `SimpleGraph.Walk.edgeCount_transfer`
   and `SimpleGraph.Walk.finite_length_le` proving finiteness of length-bounded walk spaces on
   finite vertex types.
2. **Partial tree embeddings (`SimpleGraph.PartialTreeEmbedding`)**: tree embeddings `(T, T^G)` on
   vertex subsets `vertices : Set V` mapping tree edges to `G`-walks, canonical tree-geodesic walks
   `PartialTreeEmbedding.walk`, edge-multiplicity triangle inequality
   (`PartialTreeEmbedding.edgeCount_walk_triangle`), walk-decomposition inequalities
   (`PartialTreeEmbedding.partialWalkEdgeCount_le_sum`,
   `PartialTreeEmbedding.edgeCount_walk_le_sum_partialWalkEdgeCount`), supergraph transport
   (`PartialTreeEmbedding.mapOfLE`), spanning-tree constructors
   (`PartialTreeEmbedding.ofSpanningTree`), and finiteness under uniform hop bounds
   (`PartialTreeEmbedding.finite_walk_length_le`).
3. **Weighted partial tree embeddings and domination (`SimpleGraph.WeightedPartialTreeEmbedding`)**:
   nonnegative tree edge weights `treeWeight`, weighted tree distances `treeDist` and totalized
   pair distances `pairDist`, agreement with `SimpleGraph.weightedDist`, domination `IsDominating`,
   and the walk-weight bound `IsDominating.weight_walk_le_treeDist`.
4. **$h$-hop partial embedding distributions (`SimpleGraph.IsHopPartialEmbeddingDistrib`)**:
   hop stretch, exclusion probability, and expected distance stretch guarantees, monotonicity in
   `(β, ε, α)`, and expected `G`-walk weight bounds.
5. **Nontrivial positive and negative witnesses**: a complete bounded-hop dominating embedding of
   `completeGraph (Fin 3)` via `pathGraph 3`, and nonexistence of complete partial tree embeddings
   on `⊥ : SimpleGraph (Fin 2)`.

## References

* Mohsen Ghaffari, Bernhard Haeupler, Goran Zuzic, *Hop-Constrained Oblivious Routing*,
  arXiv:2011.10446 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function
open scoped BigOperators ENNReal

namespace SimpleGraph

/-! ### 1. Walk Edge-Count Transfer and Length-Bounded Walk Finiteness -/

section WalkHelpers

variable {V : Type*}

/-- Transferring a walk along `SimpleGraph.Walk.transfer` preserves all edge multiplicities. -/
@[simp, grind =]
lemma Walk.edgeCount_transfer {G H : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (hp : ∀ e ∈ p.edges, e ∈ H.edgeSet) (e : Sym2 V) :
    (p.transfer H hp).edgeCount e = p.edgeCount e := by
  classical
  simp [Walk.edgeCount_def]

/-- On a finite vertex type, walks between fixed endpoints of length at most `B` form a finite
type. -/
theorem Walk.finite_length_le [Finite V] (G : SimpleGraph V) (u v : V) (B : ℕ) :
    Finite {p : G.Walk u v // p.length ≤ B} := by
  let enc : {p : G.Walk u v // p.length ≤ B} → Fin (B + 1) → Option V :=
    fun p i ↦ p.val.support[i.val]?
  refine Finite.of_injective enc ?_
  rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ h
  have hlen₁ : p₁.support.length ≤ B + 1 := by simpa [Walk.length_support] using hp₁
  have hlen₂ : p₂.support.length ≤ B + 1 := by simpa [Walk.length_support] using hp₂
  have hsupp : p₁.support = p₂.support := by
    refine List.ext_getElem? fun k ↦ ?_
    by_cases hk : k < B + 1
    · exact congr_fun h ⟨k, hk⟩
    · have hk₁ : p₁.support.length ≤ k := hlen₁.trans (not_lt.mp hk)
      have hk₂ : p₂.support.length ≤ k := hlen₂.trans (not_lt.mp hk)
      rw [List.getElem?_eq_none hk₁, List.getElem?_eq_none hk₂]
  exact Subtype.ext (Walk.ext_support hsupp)

end WalkHelpers

/-! ### 2. Partial Tree Embeddings and Dominating Weights -/

section PartialTreeEmbedding

variable {V : Type*}

/-- A partial tree embedding `(T, T^G)` of a graph `G` consists of a vertex subset `vertices`, a
tree `tree` on `vertices`, and a symmetric assignment `edgePath` mapping each edge `{a, b}` of
`tree` to a walk between `a` and `b` in `G`. -/
structure PartialTreeEmbedding (G : SimpleGraph V) where
  /-- Embedded vertex subset `V(T) ⊆ V(G)`. -/
  vertices : Set V
  /-- Tree structure on `vertices`. -/
  tree : SimpleGraph vertices
  /-- Proof that `tree` is a tree. -/
  isTree : tree.IsTree
  /-- Routing walk in `G` associated with each directed edge of `tree`. -/
  edgePath : ∀ {a b : vertices}, tree.Adj a b → G.Walk a.val b.val
  /-- Undirected consistency: reversing a tree edge reverses its embedded walk in `G`. -/
  edgePath_reverse : ∀ {a b : vertices} (h : tree.Adj a b),
    (edgePath h).reverse = edgePath h.symm

namespace PartialTreeEmbedding

variable {G : SimpleGraph V}

/-- Every partial tree embedding has a nonempty vertex subset because trees are connected. -/
instance instNonemptyVertices (T : G.PartialTreeEmbedding) : Nonempty T.vertices :=
  T.isTree.connected.nonempty

/-- A partial tree embedding is complete if its vertex set covers all vertices of `G`. -/
def IsComplete (T : G.PartialTreeEmbedding) : Prop :=
  T.vertices = Set.univ

lemma isComplete_def (T : G.PartialTreeEmbedding) :
    T.IsComplete = (T.vertices = Set.univ) := rfl

@[simp, grind =]
lemma isComplete_iff (T : G.PartialTreeEmbedding) :
    T.IsComplete ↔ T.vertices = Set.univ := Iff.rfl

/-- Concatenate `T.edgePath` along an arbitrary walk `q` in `T.tree`. -/
def glueWalk (T : G.PartialTreeEmbedding) :
    ∀ {u v : T.vertices}, T.tree.Walk u v → G.Walk u.val v.val
  | _, _, Walk.nil => Walk.nil
  | _, _, Walk.cons h q => (T.edgePath h).append (T.glueWalk q)

@[simp, grind =]
lemma glueWalk_nil (T : G.PartialTreeEmbedding) (u : T.vertices) :
    T.glueWalk (Walk.nil : T.tree.Walk u u) = Walk.nil := rfl

@[simp, grind =]
lemma glueWalk_cons (T : G.PartialTreeEmbedding) {u x v : T.vertices}
    (h : T.tree.Adj u x) (q : T.tree.Walk x v) :
    T.glueWalk (Walk.cons h q) = (T.edgePath h).append (T.glueWalk q) := rfl

/-- `glueWalk` distributes over walk concatenation. -/
lemma glueWalk_append (T : G.PartialTreeEmbedding) :
    ∀ {u v w : T.vertices} (q₁ : T.tree.Walk u v) (q₂ : T.tree.Walk v w),
      T.glueWalk (q₁.append q₂) = (T.glueWalk q₁).append (T.glueWalk q₂)
  | _, _, _, Walk.nil, q₂ => by simp
  | _, _, _, Walk.cons h q₁, q₂ => by
    simp only [Walk.cons_append, glueWalk_cons, glueWalk_append T q₁ q₂, Walk.append_assoc]

/-- Reversing a walk in `T.tree` reverses its embedded walk `T.glueWalk`. -/
lemma glueWalk_reverse (T : G.PartialTreeEmbedding) :
    ∀ {u v : T.vertices} (q : T.tree.Walk u v),
      (T.glueWalk q).reverse = T.glueWalk q.reverse
  | _, _, Walk.nil => rfl
  | _, _, Walk.cons h q => by
    rw [glueWalk_cons, Walk.reverse_append, Walk.reverse_cons, T.glueWalk_append,
      T.edgePath_reverse h, T.glueWalk_reverse q]
    simp [glueWalk_cons, glueWalk_nil]

/-- The canonical walk `T^G_{u, v}` in `G` between tree vertices `u, v : T.vertices`, obtained by
gluing `T.edgePath` along the unique simple path in `T.tree`. -/
noncomputable def walk (T : G.PartialTreeEmbedding) (u v : T.vertices) : G.Walk u.val v.val :=
  T.glueWalk (T.isTree.uniquePath u v)

lemma walk_def (T : G.PartialTreeEmbedding) (u v : T.vertices) :
    T.walk u v = T.glueWalk (T.isTree.uniquePath u v) := rfl

@[simp, grind =]
lemma walk_self (T : G.PartialTreeEmbedding) (u : T.vertices) :
    T.walk u u = Walk.nil := by
  rw [walk_def, T.isTree.uniquePath_self u, glueWalk_nil]

/-- Reversing the endpoints of `T.walk u v` reverses the walk in `G`. -/
theorem walk_reverse (T : G.PartialTreeEmbedding) (u v : T.vertices) :
    (T.walk u v).reverse = T.walk v u := by
  rw [walk_def, T.glueWalk_reverse, T.isTree.uniquePath_reverse, ← walk_def]

/-- Across a tree edge `h : T.tree.Adj u v`, `T.walk u v` equals `T.edgePath h`. -/
theorem walk_adj (T : G.PartialTreeEmbedding) {u v : T.vertices} (h : T.tree.Adj u v) :
    T.walk u v = T.edgePath h := by
  have hp : h.toWalk.IsPath := by simp [Adj.toWalk, h.ne]
  have huniq : T.isTree.uniquePath u v = h.toWalk := (T.isTree.uniquePath_eq_of_isPath hp).symm
  rw [walk_def, huniq]
  simp [Adj.toWalk]

/-- Reversing endpoints leaves edge multiplicities of `T.walk` unchanged. -/
lemma walk_edgeCount_reverse (T : G.PartialTreeEmbedding) (u v : T.vertices) (e : Sym2 V) :
    (T.walk v u).edgeCount e = (T.walk u v).edgeCount e := by
  rw [← T.walk_reverse u v, Walk.edgeCount_reverse]

private lemma edgePath_edgeCount_symm (T : G.PartialTreeEmbedding) (e : Sym2 V)
    (a b : T.vertices) :
    (by classical exact if h : T.tree.Adj a b then (T.edgePath h).edgeCount e else 0) =
      (by classical exact if h : T.tree.Adj b a then (T.edgePath h).edgeCount e else 0) := by
  classical
  by_cases h : T.tree.Adj a b
  · simp [h, h.symm, ← T.edgePath_reverse h]
  · have h' : ¬ T.tree.Adj b a := fun hba ↦ h hba.symm
    simp [h, h']

private noncomputable def edgePathCount (T : G.PartialTreeEmbedding) (e : Sym2 V) :
    Sym2 T.vertices → ℕ :=
  Sym2.lift ⟨fun a b ↦ by
      classical exact if h : T.tree.Adj a b then (T.edgePath h).edgeCount e else 0,
    T.edgePath_edgeCount_symm e⟩

private lemma edgePathCount_mk (T : G.PartialTreeEmbedding) (e : Sym2 V) {a b : T.vertices}
    (h : T.tree.Adj a b) : T.edgePathCount e s(a, b) = (T.edgePath h).edgeCount e := by
  classical
  simp [edgePathCount, h]

private lemma edgeCount_glueWalk_eq_sum_map (T : G.PartialTreeEmbedding) (e : Sym2 V) :
    ∀ {u v : T.vertices} (q : T.tree.Walk u v),
      (T.glueWalk q).edgeCount e = (q.edges.map (T.edgePathCount e)).sum
  | _, _, Walk.nil => by simp
  | _, _, Walk.cons h q => by
    rw [glueWalk_cons, Walk.edgeCount_append, edgeCount_glueWalk_eq_sum_map T e q,
      Walk.edges_cons, List.map_cons, List.sum_cons, T.edgePathCount_mk e h]

private lemma list_sublist_map_sum_le {α : Type*} {l₁ l₂ : List α} (h : l₁.Sublist l₂)
    (g : α → ℕ) : (l₁.map g).sum ≤ (l₂.map g).sum := by
  induction h with
  | slnil => exact le_rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega

/-- Bypassing cycles inside `T.tree` does not increase any `G`-edge multiplicity of `T.glueWalk`.
-/
theorem edgeCount_glueWalk_bypass_le (T : G.PartialTreeEmbedding) [DecidableEq T.vertices]
    {u v : T.vertices} (q : T.tree.Walk u v) (e : Sym2 V) :
    (T.glueWalk q.bypass).edgeCount e ≤ (T.glueWalk q).edgeCount e := by
  classical
  rw [T.edgeCount_glueWalk_eq_sum_map, T.edgeCount_glueWalk_eq_sum_map]
  exact list_sublist_map_sum_le q.edges_bypass_sublist_edges (T.edgePathCount e)

/-- **Walk edge-multiplicity triangle inequality in a partial tree embedding**:
`(T.walk u w).edgeCount e ≤ (T.walk u v).edgeCount e + (T.walk v w).edgeCount e`. -/
theorem edgeCount_walk_triangle (T : G.PartialTreeEmbedding) (u v w : T.vertices) (e : Sym2 V) :
    (T.walk u w).edgeCount e ≤ (T.walk u v).edgeCount e + (T.walk v w).edgeCount e := by
  classical
  let q := (T.isTree.uniquePath u v).append (T.isTree.uniquePath v w)
  have huniq : T.isTree.uniquePath u w = q.bypass :=
    (T.isTree.uniquePath_eq_of_isPath q.bypass_isPath).symm
  rw [walk_def, huniq]
  refine (T.edgeCount_glueWalk_bypass_le q e).trans_eq ?_
  rw [T.glueWalk_append, Walk.edgeCount_append, walk_def, walk_def]

/-- Symmetric edge multiplicity in `G` of the `T`-walk between `u` and `v`, returning `0` if
either endpoint is absent from `T.vertices`. -/
noncomputable def partialWalkEdgeCount (T : G.PartialTreeEmbedding) (e f : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun a b ↦ by
      classical
      exact if ha : a ∈ T.vertices then
        if hb : b ∈ T.vertices then (T.walk ⟨a, ha⟩ ⟨b, hb⟩).edgeCount e else 0
      else 0,
    fun a b ↦ by
      classical
      by_cases ha : a ∈ T.vertices <;> by_cases hb : b ∈ T.vertices
      · simp only [ha, hb, ↓reduceDIte]
        exact T.walk_edgeCount_reverse ⟨b, hb⟩ ⟨a, ha⟩ e
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]⟩ f

lemma partialWalkEdgeCount_def (T : G.PartialTreeEmbedding) (e : Sym2 V) (a b : V) :
    T.partialWalkEdgeCount e s(a, b) = by
      classical
      exact if ha : a ∈ T.vertices then
        if hb : b ∈ T.vertices then (T.walk ⟨a, ha⟩ ⟨b, hb⟩).edgeCount e else 0
      else 0 := rfl

@[simp, grind =]
lemma partialWalkEdgeCount_mk (T : G.PartialTreeEmbedding) (e : Sym2 V) {a b : V}
    (ha : a ∈ T.vertices) (hb : b ∈ T.vertices) :
    T.partialWalkEdgeCount e s(a, b) = (T.walk ⟨a, ha⟩ ⟨b, hb⟩).edgeCount e := by
  classical
  simp [partialWalkEdgeCount_def, ha, hb]

/-- `T.partialWalkEdgeCount e s(a, b)` vanishes whenever `a ∉ T.vertices`. -/
lemma partialWalkEdgeCount_eq_zero_of_notMem_left (T : G.PartialTreeEmbedding) (e : Sym2 V)
    {a : V} (b : V) (ha : a ∉ T.vertices) :
    T.partialWalkEdgeCount e s(a, b) = 0 := by
  classical
  simp [partialWalkEdgeCount_def, ha]

/-- `T.partialWalkEdgeCount e s(a, b)` vanishes whenever `b ∉ T.vertices`. -/
lemma partialWalkEdgeCount_eq_zero_of_notMem_right (T : G.PartialTreeEmbedding) (e : Sym2 V)
    (a : V) {b : V} (hb : b ∉ T.vertices) :
    T.partialWalkEdgeCount e s(a, b) = 0 := by
  classical
  simp [partialWalkEdgeCount_def, hb]

/-- **Walk-to-tree edge decomposition (totalized form)**: for any walk `p : G.Walk u v` whose
vertices all lie in `T.vertices`, `T.partialWalkEdgeCount e s(u, v)` is at most
`∑ f ∈ G.edgeFinset, p.edgeCount f * T.partialWalkEdgeCount e f`. -/
theorem partialWalkEdgeCount_le_sum [Fintype V] [DecidableRel G.Adj]
    (T : G.PartialTreeEmbedding) (e : Sym2 V) {u v : V} (p : G.Walk u v)
    (hp : ∀ x ∈ p.support, x ∈ T.vertices) :
    T.partialWalkEdgeCount e s(u, v) ≤
      ∑ f ∈ G.edgeFinset, p.edgeCount f * T.partialWalkEdgeCount e f := by
  classical
  induction p with
  | nil =>
    rename_i u
    have hu := hp u (Walk.start_mem_support _)
    simp [T.partialWalkEdgeCount_mk e hu hu]
  | @cons u x v hadj q ih =>
    have hu : u ∈ T.vertices := hp u (Walk.start_mem_support _)
    have hx : x ∈ T.vertices := hp x (by simp)
    have hv : v ∈ T.vertices := hp v (by simp)
    have hq : ∀ y ∈ q.support, y ∈ T.vertices := fun y hy ↦ hp y (by simp [hy])
    have ihq := ih hq
    have htri := T.edgeCount_walk_triangle ⟨u, hu⟩ ⟨x, hx⟩ ⟨v, hv⟩ e
    have hmem : s(u, x) ∈ G.edgeFinset := mem_edgeFinset.mpr hadj
    have hsum :
        ∑ f ∈ G.edgeFinset, (Walk.cons hadj q).edgeCount f * T.partialWalkEdgeCount e f =
          (∑ f ∈ G.edgeFinset, q.edgeCount f * T.partialWalkEdgeCount e f) +
            T.partialWalkEdgeCount e s(u, x) := by
      simp only [Walk.edgeCount_cons, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, hmem, ↓reduceIte]
    rw [hsum, T.partialWalkEdgeCount_mk e hu hv, T.partialWalkEdgeCount_mk e hu hx, add_comm]
    rw [T.partialWalkEdgeCount_mk e hx hv] at ihq
    exact htri.trans (Nat.add_le_add_left ihq _)

/-- **Walk-to-tree edge decomposition**: for any walk `p : G.Walk u v` whose vertices all lie in
`T.vertices`, `(T.walk ⟨u, hu⟩ ⟨v, hv⟩).edgeCount e` is at most
`∑ f ∈ G.edgeFinset, p.edgeCount f * T.partialWalkEdgeCount e f`. -/
theorem edgeCount_walk_le_sum_partialWalkEdgeCount [Fintype V] [DecidableRel G.Adj]
    (T : G.PartialTreeEmbedding) (e : Sym2 V) {u v : V} (p : G.Walk u v)
    (hp : ∀ x ∈ p.support, x ∈ T.vertices) (hu : u ∈ T.vertices) (hv : v ∈ T.vertices) :
    (T.walk ⟨u, hu⟩ ⟨v, hv⟩).edgeCount e ≤
      ∑ f ∈ G.edgeFinset, p.edgeCount f * T.partialWalkEdgeCount e f := by
  simpa [T.partialWalkEdgeCount_mk e hu hv] using T.partialWalkEdgeCount_le_sum e p hp

/-- Transport a partial tree embedding along a spanning subgraph inclusion `G ≤ H`. -/
def mapOfLE {G H : SimpleGraph V} (hGH : G ≤ H) (T : G.PartialTreeEmbedding) :
    H.PartialTreeEmbedding where
  vertices := T.vertices
  tree := T.tree
  isTree := T.isTree
  edgePath := fun h ↦ (T.edgePath h).mapLe hGH
  edgePath_reverse := fun h ↦ by
    rw [Walk.reverse_mapLe, T.edgePath_reverse h]

@[simp, grind =]
lemma mapOfLE_vertices {G H : SimpleGraph V} (hGH : G ≤ H) (T : G.PartialTreeEmbedding) :
    (T.mapOfLE hGH).vertices = T.vertices := rfl

@[simp, grind =]
lemma mapOfLE_tree {G H : SimpleGraph V} (hGH : G ≤ H) (T : G.PartialTreeEmbedding) :
    (T.mapOfLE hGH).tree = T.tree := rfl

private lemma glueWalk_mapOfLE {G H : SimpleGraph V} (hGH : G ≤ H) (T : G.PartialTreeEmbedding) :
    ∀ {u v : T.vertices} (q : T.tree.Walk u v),
      (T.mapOfLE hGH).glueWalk q = (T.glueWalk q).mapLe hGH
  | _, _, Walk.nil => rfl
  | _, _, Walk.cons h q => by
    change ((T.edgePath h).mapLe hGH).append ((T.mapOfLE hGH).glueWalk q) =
      ((T.edgePath h).append (T.glueWalk q)).mapLe hGH
    rw [glueWalk_mapOfLE hGH T q, ← Walk.mapLe_append]

@[simp]
lemma walk_mapOfLE {G H : SimpleGraph V} (hGH : G ≤ H) (T : G.PartialTreeEmbedding)
    (u v : T.vertices) :
    (T.mapOfLE hGH).walk u v = (T.walk u v).mapLe hGH :=
  T.glueWalk_mapOfLE hGH (T.isTree.uniquePath u v)

/-- Construct a complete partial tree embedding of `G` from a spanning tree `T ≤ G`. -/
def ofSpanningTree {G T : SimpleGraph V} (hT : T.IsTree) (hle : T ≤ G) :
    G.PartialTreeEmbedding where
  vertices := Set.univ
  tree := T.comap Subtype.val
  isTree := by
    let iso : T.comap Subtype.val ≃g T :=
      { toEquiv := Equiv.Set.univ V
        map_rel_iff' := Iff.rfl }
    exact iso.isTree_iff.mpr hT
  edgePath := fun h ↦ (hle h).toWalk
  edgePath_reverse := fun _ ↦ rfl

@[simp, grind =]
lemma ofSpanningTree_vertices {G T : SimpleGraph V} (hT : T.IsTree) (hle : T ≤ G) :
    (ofSpanningTree hT hle).vertices = Set.univ := rfl

/-- A spanning-tree embedding constructed by `ofSpanningTree` covers all vertices (`IsComplete`). -/
lemma ofSpanningTree_isComplete {G T : SimpleGraph V} (hT : T.IsTree) (hle : T ≤ G) :
    (ofSpanningTree hT hle).IsComplete := rfl

/-- On a finite vertex type, partial tree embeddings whose `T.walk u v` lengths are uniformly
bounded by `B` form a finite type. -/
theorem finite_walk_length_le [Finite V] (G : SimpleGraph V) (B : ℕ) :
    Finite {T : G.PartialTreeEmbedding // ∀ u v : T.vertices, (T.walk u v).length ≤ B} := by
  classical
  let enc :
      {T : G.PartialTreeEmbedding // ∀ u v : T.vertices, (T.walk u v).length ≤ B} →
        Set V × (V → V → Option {l : List V // l.length ≤ B + 1}) :=
    fun ⟨T, hT⟩ ↦
      (T.vertices,
        fun x y ↦
          if hx : x ∈ T.vertices then
            if hy : y ∈ T.vertices then
              if hadj : T.tree.Adj ⟨x, hx⟩ ⟨y, hy⟩ then
                some ⟨(T.edgePath hadj).support, by
                  rw [Walk.length_support, ← T.walk_adj hadj]
                  exact Nat.add_le_add_right (hT _ _) 1⟩
              else none
            else none
          else none)
  have hfin_list : ∀ _u _v : V, Finite (Option {l : List V // l.length ≤ B + 1}) := fun _ _ ↦ by
    have : Finite {l : List V // l.length ≤ B + 1} := by
      refine Finite.of_injective
          (fun l : {l : List V // l.length ≤ B + 1} ↦ fun i : Fin (B + 1) ↦ l.val[i.val]?) ?_
      rintro ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ heq
      refine Subtype.ext (List.ext_getElem? fun k ↦ ?_)
      by_cases hk : k < B + 1
      · exact congr_fun heq ⟨k, hk⟩
      · have hk₁ : l₁.length ≤ k := hl₁.trans (not_lt.mp hk)
        have hk₂ : l₂.length ≤ k := hl₂.trans (not_lt.mp hk)
        rw [List.getElem?_eq_none hk₁, List.getElem?_eq_none hk₂]
    infer_instance
  refine Finite.of_injective enc ?_
  rintro ⟨⟨V₁, T₁, ht₁, e₁, er₁⟩, h₁⟩ ⟨⟨V₂, T₂, ht₂, e₂, er₂⟩, h₂⟩ heq
  have hV : V₁ = V₂ := congrArg Prod.fst heq
  subst hV
  have hmap : ∀ x y, (enc ⟨⟨V₁, T₁, ht₁, e₁, er₁⟩, h₁⟩).2 x y =
      (enc ⟨⟨V₁, T₂, ht₂, e₂, er₂⟩, h₂⟩).2 x y := fun x y ↦
    congr_fun (congr_fun (congrArg Prod.snd heq) x) y
  have hT : T₁ = T₂ := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    have his := congrArg Option.isSome (hmap a b)
    dsimp only [enc] at his
    by_cases h₁ : T₁.Adj ⟨a, ha⟩ ⟨b, hb⟩ <;> by_cases h₂ : T₂.Adj ⟨a, ha⟩ ⟨b, hb⟩ <;>
      simp [ha, hb, h₁, h₂] at his ⊢
  subst hT
  have he : @e₁ = @e₂ := by
    funext ⟨a, ha⟩ ⟨b, hb⟩ hadj
    have hopt := hmap a b
    dsimp only [enc] at hopt
    simp only [ha, hb, hadj, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hopt
    exact Walk.ext_support hopt
  subst he
  rfl

end PartialTreeEmbedding

/-- A weighted partial tree embedding adds symmetric nonnegative edge weights on the tree
`T.tree`. -/
structure WeightedPartialTreeEmbedding (G : SimpleGraph V) extends G.PartialTreeEmbedding where
  /-- Edge weights `w_T` on `Sym2 T.vertices`. -/
  treeWeight : Sym2 vertices → ℝ
  /-- Tree edge weights are nonnegative. -/
  treeWeight_nonneg : ∀ ⦃a b : vertices⦄, tree.Adj a b → 0 ≤ treeWeight s(a, b)

namespace WeightedPartialTreeEmbedding

variable {G : SimpleGraph V}

/-- The weighted tree distance `d_T(u, v)` between two vertices of `T`, defined as the `w_T`-weight
of the unique simple path between `u` and `v` in `T.tree`. -/
noncomputable def treeDist (T : G.WeightedPartialTreeEmbedding) (u v : T.vertices) : ℝ :=
  (T.isTree.uniquePath u v).weight (fun a b ↦ T.treeWeight s(a, b))

lemma treeDist_def (T : G.WeightedPartialTreeEmbedding) (u v : T.vertices) :
    T.treeDist u v = (T.isTree.uniquePath u v).weight (fun a b ↦ T.treeWeight s(a, b)) := rfl

/-- Tree distance `T.treeDist u v` is nonnegative. -/
theorem treeDist_nonneg (T : G.WeightedPartialTreeEmbedding) (u v : T.vertices) :
    0 ≤ T.treeDist u v :=
  (T.isTree.uniquePath u v).weight_nonneg T.treeWeight_nonneg

@[simp, grind =]
lemma treeDist_self (T : G.WeightedPartialTreeEmbedding) (u : T.vertices) :
    T.treeDist u u = 0 := by
  rw [treeDist_def, T.isTree.uniquePath_self, Walk.weight_nil]

/-- Symmetry of weighted tree distance. -/
theorem treeDist_symm (T : G.WeightedPartialTreeEmbedding) (u v : T.vertices) :
    T.treeDist u v = T.treeDist v u := by
  rw [treeDist_def, ← T.isTree.uniquePath_reverse v u, Walk.weight_reverse]
  · simp [treeDist_def]
  · intro x y
    rw [Sym2.eq_swap]

/-- Across a tree edge `h : T.tree.Adj u v`, `T.treeDist u v = T.treeWeight s(u, v)`. -/
theorem treeDist_adj (T : G.WeightedPartialTreeEmbedding) {u v : T.vertices}
    (h : T.tree.Adj u v) : T.treeDist u v = T.treeWeight s(u, v) := by
  have huniq : T.isTree.uniquePath u v = h.toWalk :=
    (T.isTree.uniquePath_eq_of_isPath (by simp [Adj.toWalk, h.ne])).symm
  rw [treeDist_def, huniq]
  simp [Adj.toWalk]

/-- Triangle inequality for `T.treeDist`. -/
theorem treeDist_triangle (T : G.WeightedPartialTreeEmbedding) (u v w : T.vertices) :
    T.treeDist u w ≤ T.treeDist u v + T.treeDist v w := by
  classical
  let q := (T.isTree.uniquePath u v).append (T.isTree.uniquePath v w)
  have huniq : T.isTree.uniquePath u w = q.bypass :=
    (T.isTree.uniquePath_eq_of_isPath q.bypass_isPath).symm
  rw [treeDist_def, huniq]
  refine (q.weight_bypass_le T.treeWeight_nonneg).trans_eq ?_
  rw [Walk.weight_append, treeDist_def, treeDist_def]

/-- `T.treeDist u v` agrees with `SimpleGraph.weightedDist` on the tree graph `T.tree`. -/
theorem treeDist_eq_weightedDist (T : G.WeightedPartialTreeEmbedding) (u v : T.vertices) :
    T.treeDist u v = T.tree.weightedDist (fun a b ↦ T.treeWeight s(a, b)) u v := by
  classical
  refine le_antisymm ?_ (weightedDist_le_weight T.treeWeight_nonneg (T.isTree.uniquePath u v))
  refine le_csInf ⟨T.treeDist u v, T.isTree.uniquePath u v, rfl⟩ ?_
  rintro _ ⟨q, rfl⟩
  have huniq : T.isTree.uniquePath u v = q.bypass :=
    (T.isTree.uniquePath_eq_of_isPath q.bypass_isPath).symm
  rw [treeDist_def, huniq]
  exact q.weight_bypass_le T.treeWeight_nonneg

/-- Tree distance between arbitrary ambient vertices `u, v : V`, returning `0` if either vertex
lies outside `T.vertices`. -/
noncomputable def pairDist (T : G.WeightedPartialTreeEmbedding) (u v : V) : ℝ := by
  classical
  exact if huv : u ∈ T.vertices ∧ v ∈ T.vertices then
    T.treeDist ⟨u, huv.1⟩ ⟨v, huv.2⟩
  else 0

lemma pairDist_def (T : G.WeightedPartialTreeEmbedding) (u v : V) :
    T.pairDist u v = by
      classical
      exact if huv : u ∈ T.vertices ∧ v ∈ T.vertices then
        T.treeDist ⟨u, huv.1⟩ ⟨v, huv.2⟩
      else 0 := rfl

@[simp, grind =]
lemma pairDist_of_mem (T : G.WeightedPartialTreeEmbedding) {u v : V}
    (hu : u ∈ T.vertices) (hv : v ∈ T.vertices) :
    T.pairDist u v = T.treeDist ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical
  simp [pairDist_def, hu, hv]

/-- `T.pairDist u v` vanishes whenever `u ∉ T.vertices`. -/
lemma pairDist_of_notMem_left (T : G.WeightedPartialTreeEmbedding) {u : V} (v : V)
    (hu : u ∉ T.vertices) : T.pairDist u v = 0 := by
  classical
  simp [pairDist_def, hu]

/-- `T.pairDist u v` vanishes whenever `v ∉ T.vertices`. -/
lemma pairDist_of_notMem_right (T : G.WeightedPartialTreeEmbedding) (u : V) {v : V}
    (hv : v ∉ T.vertices) : T.pairDist u v = 0 := by
  classical
  simp [pairDist_def, hv]

/-- `T.pairDist u v` is always nonnegative. -/
theorem pairDist_nonneg (T : G.WeightedPartialTreeEmbedding) (u v : V) :
    0 ≤ T.pairDist u v := by
  classical
  by_cases huv : u ∈ T.vertices ∧ v ∈ T.vertices
  · rw [T.pairDist_of_mem huv.1 huv.2]
    exact T.treeDist_nonneg _ _
  · by_cases hu : u ∈ T.vertices
    · have hv : v ∉ T.vertices := fun hv ↦ huv ⟨hu, hv⟩
      rw [T.pairDist_of_notMem_right u hv]
    · rw [T.pairDist_of_notMem_left v hu]

@[simp, grind =]
lemma pairDist_self (T : G.WeightedPartialTreeEmbedding) (u : V) :
    T.pairDist u u = 0 := by
  by_cases hu : u ∈ T.vertices
  · simp [hu]
  · rw [T.pairDist_of_notMem_left u hu]

/-- Weighted tree distance `T.pairDist` is symmetric in its endpoints. -/
theorem pairDist_symm (T : G.WeightedPartialTreeEmbedding) (u v : V) :
    T.pairDist u v = T.pairDist v u := by
  by_cases hu : u ∈ T.vertices <;> by_cases hv : v ∈ T.vertices
  · simp [hu, hv, T.treeDist_symm]
  · rw [T.pairDist_of_notMem_right u hv, T.pairDist_of_notMem_left u hv]
  · rw [T.pairDist_of_notMem_left v hu, T.pairDist_of_notMem_right v hu]
  · rw [T.pairDist_of_notMem_left v hu, T.pairDist_of_notMem_left u hv]

/-- A weighted partial tree embedding `T` dominates edge weight `w` on `G` if `w_G(T^G_{a, b}) ≤
w_T(a, b) = d_T(a, b)` for every tree edge `{a, b}`. -/
def IsDominating (T : G.WeightedPartialTreeEmbedding) (w : V → V → ℝ) : Prop :=
  ∀ ⦃a b : T.vertices⦄ (h : T.tree.Adj a b), (T.edgePath h).weight w ≤ T.treeWeight s(a, b)

lemma isDominating_def (T : G.WeightedPartialTreeEmbedding) (w : V → V → ℝ) :
    T.IsDominating w =
      ∀ ⦃a b : T.vertices⦄ (h : T.tree.Adj a b), (T.edgePath h).weight w ≤ T.treeWeight s(a, b) :=
  rfl

lemma isDominating_iff (T : G.WeightedPartialTreeEmbedding) (w : V → V → ℝ) :
    T.IsDominating w ↔
      ∀ ⦃a b : T.vertices⦄ (h : T.tree.Adj a b), (T.edgePath h).weight w ≤ T.treeWeight s(a, b) :=
  Iff.rfl

private lemma IsDominating.weight_glueWalk_le {T : G.WeightedPartialTreeEmbedding}
    {w : V → V → ℝ} (hdom : T.IsDominating w) :
    ∀ {u v : T.vertices} (q : T.tree.Walk u v),
      (T.glueWalk q).weight w ≤ q.weight (fun a b ↦ T.treeWeight s(a, b))
  | _, _, Walk.nil => by simp
  | _, _, Walk.cons h q => by
    rw [PartialTreeEmbedding.glueWalk_cons, Walk.weight_append, Walk.weight_cons]
    exact add_le_add (hdom h) (hdom.weight_glueWalk_le q)

/-- Domination extends from tree edges to all pairs `u, v ∈ T.vertices`:
`w_G(T^G_{u, v}) ≤ d_T(u, v)`. -/
theorem IsDominating.weight_walk_le_treeDist {T : G.WeightedPartialTreeEmbedding} {w : V → V → ℝ}
    (hdom : T.IsDominating w) (u v : T.vertices) :
    (T.walk u v).weight w ≤ T.treeDist u v :=
  hdom.weight_glueWalk_le (T.isTree.uniquePath u v)

/-- Weighted partial tree embedding built on a spanning tree `T ≤ G` with edge weights
`w_T({a, b}) = w a.1 b.1`. -/
def ofWeightedSpanningTree {G T : SimpleGraph V} (hT : T.IsTree) (hle : T ≤ G)
    (w : Sym2 V → ℝ) (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) :
    G.WeightedPartialTreeEmbedding where
  toPartialTreeEmbedding := PartialTreeEmbedding.ofSpanningTree hT hle
  treeWeight := fun e ↦ w (Sym2.map Subtype.val e)
  treeWeight_nonneg := fun {_a _b} h ↦ hw (hle h)

/-- Spanning-tree embeddings built with `ofWeightedSpanningTree` dominate `w`. -/
theorem ofWeightedSpanningTree_isDominating {G T : SimpleGraph V} (hT : T.IsTree) (hle : T ≤ G)
    (w : Sym2 V → ℝ) (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) :
    (ofWeightedSpanningTree hT hle w hw).IsDominating (fun x y ↦ w s(x, y)) := by
  intro a b h
  simp only [ofWeightedSpanningTree, PartialTreeEmbedding.ofSpanningTree, Adj.toWalk,
    Walk.weight_cons, Walk.weight_nil, add_zero]
  exact le_rfl

end WeightedPartialTreeEmbedding

end PartialTreeEmbedding

/-! ### 3. $h$-Hop Partial Embedding Distributions -/

section HopEmbeddingDistrib

variable {V : Type*}

/-- An `$h$-hop partial embedding distribution` on `(G, w)` with hop stretch `β`, exclusion
probability `ε`, and expected distance stretch `α`. -/
def IsHopPartialEmbeddingDistrib (G : SimpleGraph V) (w : V → V → ℝ) (h : ℕ) (β ε α : ℝ)
    (𝒯 : PMF (G.WeightedPartialTreeEmbedding)) : Prop :=
  1 ≤ β ∧ 0 < ε ∧ 1 ≤ α ∧
    (∀ T ∈ 𝒯.support, T.IsDominating w ∧
      ∀ u v : T.vertices, ((T.walk u v).length : ℝ) ≤ β * (h : ℝ)) ∧
    (∀ v : V, 1 - ε ≤
      (∑' T : G.WeightedPartialTreeEmbedding,
        ({T : G.WeightedPartialTreeEmbedding | v ∈ T.vertices} : Set _).indicator 𝒯 T).toReal) ∧
    (∀ u v : V, ∀ d : ℝ, G.hopWeightedDist w h u v = (d : WithTop ℝ) →
      Summable (fun T : G.WeightedPartialTreeEmbedding ↦ (𝒯 T).toReal * T.pairDist u v) ∧
      (∑' T : G.WeightedPartialTreeEmbedding, (𝒯 T).toReal * T.pairDist u v) ≤ α * d)

lemma isHopPartialEmbeddingDistrib_def (G : SimpleGraph V) (w : V → V → ℝ) (h : ℕ) (β ε α : ℝ)
    (𝒯 : PMF (G.WeightedPartialTreeEmbedding)) :
    IsHopPartialEmbeddingDistrib G w h β ε α 𝒯 =
      (1 ≤ β ∧ 0 < ε ∧ 1 ≤ α ∧
        (∀ T ∈ 𝒯.support, T.IsDominating w ∧
          ∀ u v : T.vertices, ((T.walk u v).length : ℝ) ≤ β * (h : ℝ)) ∧
        (∀ v : V, 1 - ε ≤
          (∑' T : G.WeightedPartialTreeEmbedding,
            ({T : G.WeightedPartialTreeEmbedding | v ∈ T.vertices} : Set _).indicator 𝒯 T).toReal) ∧
        (∀ u v : V, ∀ d : ℝ, G.hopWeightedDist w h u v = (d : WithTop ℝ) →
          Summable (fun T : G.WeightedPartialTreeEmbedding ↦ (𝒯 T).toReal * T.pairDist u v) ∧
          (∑' T : G.WeightedPartialTreeEmbedding, (𝒯 T).toReal * T.pairDist u v) ≤ α * d)) := rfl

@[simp, grind =]
lemma isHopPartialEmbeddingDistrib_iff (G : SimpleGraph V) (w : V → V → ℝ) (h : ℕ) (β ε α : ℝ)
    (𝒯 : PMF (G.WeightedPartialTreeEmbedding)) :
    IsHopPartialEmbeddingDistrib G w h β ε α 𝒯 ↔
      1 ≤ β ∧ 0 < ε ∧ 1 ≤ α ∧
        (∀ T ∈ 𝒯.support, T.IsDominating w ∧
          ∀ u v : T.vertices, ((T.walk u v).length : ℝ) ≤ β * (h : ℝ)) ∧
        (∀ v : V, 1 - ε ≤
          (∑' T : G.WeightedPartialTreeEmbedding,
            ({T : G.WeightedPartialTreeEmbedding | v ∈ T.vertices} : Set _).indicator 𝒯 T).toReal) ∧
        (∀ u v : V, ∀ d : ℝ, G.hopWeightedDist w h u v = (d : WithTop ℝ) →
          Summable (fun T : G.WeightedPartialTreeEmbedding ↦ (𝒯 T).toReal * T.pairDist u v) ∧
          (∑' T : G.WeightedPartialTreeEmbedding, (𝒯 T).toReal * T.pairDist u v) ≤ α * d) :=
  Iff.rfl

/-- Relaxing `(β, ε, α)` upward preserves `IsHopPartialEmbeddingDistrib` whenever weights on
`G` are nonnegative (so `hopWeightedDist ≥ 0`). -/
theorem IsHopPartialEmbeddingDistrib.mono {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) {h : ℕ} {β₁ β₂ ε₁ ε₂ α₁ α₂ : ℝ}
    {𝒯 : PMF (G.WeightedPartialTreeEmbedding)}
    (h𝒯 : IsHopPartialEmbeddingDistrib G w h β₁ ε₁ α₁ 𝒯)
    (hβ : β₁ ≤ β₂) (hε : ε₁ ≤ ε₂) (hα : α₁ ≤ α₂) :
    IsHopPartialEmbeddingDistrib G w h β₂ ε₂ α₂ 𝒯 := by
  refine ⟨h𝒯.1.trans hβ, lt_of_lt_of_le h𝒯.2.1 hε, h𝒯.2.2.1.trans hα, ?_, ?_, ?_⟩
  · intro T hT
    refine ⟨(h𝒯.2.2.2.1 T hT).1, fun u v ↦ ?_⟩
    exact ((h𝒯.2.2.2.1 T hT).2 u v).trans (mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg h))
  · intro v
    exact (by linarith : 1 - ε₂ ≤ 1 - ε₁).trans (h𝒯.2.2.2.2.1 v)
  · intro u v d hd
    have hnonneg : 0 ≤ d := by
      have hn : 0 ≤ G.hopWeightedDist w h u v := hopWeightedDist_nonneg hw h u v
      rw [hd] at hn
      exact WithTop.coe_nonneg.mp hn
    obtain ⟨hs, hle⟩ := h𝒯.2.2.2.2.2 u v d hd
    exact ⟨hs, hle.trans (mul_le_mul_of_nonneg_right hα hnonneg)⟩

/-- Embedded walk weight `(T.walk ⟨u, hu⟩ ⟨v, hv⟩).weight w` for vertices `u, v ∈ T.vertices`,
returning `0` if either vertex is absent from `T.vertices`. -/
noncomputable def WeightedPartialTreeEmbedding.pairWalkWeight {G : SimpleGraph V}
    (T : G.WeightedPartialTreeEmbedding) (w : V → V → ℝ) (u v : V) : ℝ := by
  classical
  exact if huv : u ∈ T.vertices ∧ v ∈ T.vertices then
    (T.walk ⟨u, huv.1⟩ ⟨v, huv.2⟩).weight w
  else 0

lemma WeightedPartialTreeEmbedding.pairWalkWeight_def {G : SimpleGraph V}
    (T : G.WeightedPartialTreeEmbedding) (w : V → V → ℝ) (u v : V) :
    T.pairWalkWeight w u v = by
      classical
      exact if huv : u ∈ T.vertices ∧ v ∈ T.vertices then
        (T.walk ⟨u, huv.1⟩ ⟨v, huv.2⟩).weight w
      else 0 := rfl

@[simp, grind =]
lemma WeightedPartialTreeEmbedding.pairWalkWeight_of_mem {G : SimpleGraph V}
    (T : G.WeightedPartialTreeEmbedding) (w : V → V → ℝ) {u v : V}
    (hu : u ∈ T.vertices) (hv : v ∈ T.vertices) :
    T.pairWalkWeight w u v = (T.walk ⟨u, hu⟩ ⟨v, hv⟩).weight w := by
  classical
  simp [pairWalkWeight_def, hu, hv]

/-- From expected tree-distance stretch and dominance, the expected `w`-weight `T.pairWalkWeight`
is at most `α * d` whenever `G.hopWeightedDist w h u v = ↑d`. -/
theorem IsHopPartialEmbeddingDistrib.expected_walk_weight_le {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) {h : ℕ} {β ε α : ℝ}
    {𝒯 : PMF (G.WeightedPartialTreeEmbedding)}
    (h𝒯 : IsHopPartialEmbeddingDistrib G w h β ε α 𝒯)
    {u v : V} {d : ℝ} (hd : G.hopWeightedDist w h u v = (d : WithTop ℝ)) :
    Summable (fun T : G.WeightedPartialTreeEmbedding ↦ (𝒯 T).toReal * T.pairWalkWeight w u v) ∧
      (∑' T : G.WeightedPartialTreeEmbedding, (𝒯 T).toReal * T.pairWalkWeight w u v) ≤ α * d := by
  obtain ⟨hsum, hbound⟩ := h𝒯.2.2.2.2.2 u v d hd
  have hpt_nonneg : ∀ T : G.WeightedPartialTreeEmbedding,
      0 ≤ (𝒯 T).toReal * T.pairWalkWeight w u v := fun T ↦ by
    refine mul_nonneg ENNReal.toReal_nonneg ?_
    classical
    by_cases huv : u ∈ T.vertices ∧ v ∈ T.vertices
    · rw [T.pairWalkWeight_of_mem w huv.1 huv.2]
      exact Walk.weight_nonneg hw _
    · simp [WeightedPartialTreeEmbedding.pairWalkWeight_def, huv]
  have hpt_le : ∀ T : G.WeightedPartialTreeEmbedding,
      (𝒯 T).toReal * T.pairWalkWeight w u v ≤ (𝒯 T).toReal * T.pairDist u v := fun T ↦ by
    by_cases hT : T ∈ 𝒯.support
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      classical
      by_cases huv : u ∈ T.vertices ∧ v ∈ T.vertices
      · rw [T.pairWalkWeight_of_mem w huv.1 huv.2, T.pairDist_of_mem huv.1 huv.2]
        exact (h𝒯.2.2.2.1 T hT).1.weight_walk_le_treeDist ⟨u, huv.1⟩ ⟨v, huv.2⟩
      · simp [WeightedPartialTreeEmbedding.pairWalkWeight_def,
          WeightedPartialTreeEmbedding.pairDist_def, huv]
    · simp [(𝒯.apply_eq_zero_iff T).2 hT]
  have hsum' := Summable.of_nonneg_of_le hpt_nonneg hpt_le hsum
  exact ⟨hsum', (hsum'.tsum_le_tsum hpt_le hsum).trans hbound⟩

end HopEmbeddingDistrib

/-! ### 4. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` positive witness on `completeGraph (Fin 3)`: exhibits a complete
weighted spanning path `0 - 1 - 2` dominating uniform edge weights and having walk lengths `≤ 2`. -/
theorem exists_nontrivial_partialTreeEmbedding_top_fin_three :
    ∃ T : (completeGraph (Fin 3)).WeightedPartialTreeEmbedding,
      T.IsComplete ∧ T.IsDominating (fun _ _ ↦ 1) ∧
      (∀ u v : T.vertices, (T.walk u v).length ≤ 2) := by
  let hle : pathGraph 3 ≤ completeGraph (Fin 3) := fun _ _ h ↦ h.ne
  let T := WeightedPartialTreeEmbedding.ofWeightedSpanningTree
    (isTree_pathGraph_add_one 2) hle (fun _ ↦ 1) (fun _ _ _ ↦ zero_le_one)
  refine ⟨T, rfl, WeightedPartialTreeEmbedding.ofWeightedSpanningTree_isDominating _ _ _ _,
    fun u v ↦ ?_⟩
  have hu : (T.isTree.uniquePath u v).length ≤ 2 := by
    let _ : Fintype T.vertices := Set.fintypeUniv
    have hlt : (T.isTree.uniquePath u v).length < Fintype.card T.vertices :=
      (T.isTree.uniquePath_isPath u v).length_lt
    have hc : Fintype.card T.vertices = 3 := by
      change Fintype.card (Set.univ : Set (Fin 3)) = 3
      simp
    omega
  have hglue : ∀ {x y : T.vertices} (q : T.tree.Walk x y), (T.glueWalk q).length = q.length := by
    intro x y q
    induction q with
    | nil => simp
    | cons hadj q' ih =>
      rw [PartialTreeEmbedding.glueWalk_cons, Walk.length_append, Walk.length_cons, ih]
      have hel : (T.edgePath hadj).length = 1 := by
        simp [T, WeightedPartialTreeEmbedding.ofWeightedSpanningTree,
          PartialTreeEmbedding.ofSpanningTree, Adj.toWalk]
      omega
  rw [PartialTreeEmbedding.walk_def, hglue]
  exact hu

/-- Concrete `[Nontrivial]` negative witness on `⊥ : SimpleGraph (Fin 2)`: every partial tree
embedding has subsingleton vertex set and hence cannot be complete. -/
theorem not_exists_complete_partialTreeEmbedding_bot_fin_two :
    ¬ ∃ T : (⊥ : SimpleGraph (Fin 2)).PartialTreeEmbedding, T.IsComplete := by
  rintro ⟨T, hcomp⟩
  have hc : T.vertices = Set.univ := hcomp
  have h0 : (0 : Fin 2) ∈ T.vertices := hc.symm ▸ Set.mem_univ 0
  have h1 : (1 : Fin 2) ∈ T.vertices := hc.symm ▸ Set.mem_univ 1
  cases T.walk ⟨0, h0⟩ ⟨1, h1⟩ with
  | cons hadj _ => exact hadj

end Witnesses

end SimpleGraph
