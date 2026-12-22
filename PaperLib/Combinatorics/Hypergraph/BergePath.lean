module

public import PaperLib.Combinatorics.Hypergraph.Component

/-!
# Berge Walks, Paths, Cycles, Hypergraph Isomorphisms, and Berge Path-Freeness

This module develops Berge walks `Hypergraph.Walk`, Berge paths `Hypergraph.Walk.IsPath`, Berge
cycles `Hypergraph.Walk.IsCycle`, loop erasure, equivalence with `Hypergraph.VertReachable` and
`Hypergraph.IsConnected`, minimal path connectors, hypergraph isomorphisms `Hypergraph.Iso` with
invariance and carrier-transport laws, primal-graph walk projections, and Berge `P_k`-freeness
`Hypergraph.IsBergePathFree`.

## Main declarations

- `Hypergraph.Walk`, `Hypergraph.Walk.length`, `Hypergraph.Walk.vertices`, `Hypergraph.Walk.edges`,
  `Hypergraph.Walk.single`, `Hypergraph.Walk.append`, `Hypergraph.Walk.reverse`,
  `Hypergraph.Walk.getVert`, `Hypergraph.Walk.take`, `Hypergraph.Walk.ofSubhypergraph`,
  `Hypergraph.Walk.toPrimalWalk`: Berge walks, basic operations, prefix truncation, subhypergraph
  transport, and projection to the primal graph `H.primalGraph`.
- `Hypergraph.Walk.IsPath`, `Hypergraph.Walk.IsCycle`, `Hypergraph.exists_isPath_of_walk`,
  `Hypergraph.Walk.IsPath.exists_suffix_disjoint_tail`,
  `Hypergraph.Walk.IsPath.exists_minimal_connector`: Berge paths and cycles, loop erasure from
  arbitrary Berge walks, order bound `length_add_one_le_order`, and minimal connectors between
  vertex subsets.
- `Hypergraph.vertReachable_iff_exists_walk`, `Hypergraph.vertReachable_iff_exists_isPath`,
  `Hypergraph.isConnected_iff_exists_walk`, `Hypergraph.isConnected_iff_exists_isPath`: equivalence
  between reachability/connectedness and existence of Berge walks and Berge paths.
- `Hypergraph.primalGraph_mono`, `Hypergraph.mem_vertexSet_of_le_primalGraph_walk_length_pos`,
  `Hypergraph.mem_vertexSet_of_mem_support_of_le_primalGraph`: primal-graph monotonicity and
  support membership lemmas.
- `Hypergraph.mapSet`, `Hypergraph.Iso`, `Hypergraph.Iso.walkMap`, `Hypergraph.Iso.isPath_walkMap`,
  `Hypergraph.Iso.isConnected_iff`, `Hypergraph.Iso.isUniform_iff`, `Hypergraph.Iso.size_eq`,
  `Hypergraph.Iso.order_eq`, `Hypergraph.transportToUniv`, `Hypergraph.transportToUnivIso`:
  hypergraph isomorphisms, invariant transport, and canonical transport onto a full ground type.
- `Hypergraph.IsBergePathFree`, `Hypergraph.isBergePathFree_iff_not_exists_length_eq`,
  `Hypergraph.IsBergePathFree.mono`, `Hypergraph.IsBergePathFree.of_isSubhypergraph`,
  `Hypergraph.Iso.isBergePathFree_iff`: Berge `P_k`-freeness and its stability laws.
-/

@[expose] public section

namespace Hypergraph

section PrimalGraphHelpers

variable {V : Type*}

private lemma primalGraph_adj_mem_vertexSet_left {H : Hypergraph V} {u v : V}
    (h : H.primalGraph.Adj u v) : u ∈ V(H) := by
  obtain ⟨-, -, e, he, hu, -⟩ := primalGraph_adj.mp h
  exact H.mem_vertexSet_of_mem_edgeSet he hu

/-- Monotonicity of the primal graph `Hypergraph.primalGraph` under hyperedge inclusion. -/
theorem primalGraph_mono {G₁ G₂ : Hypergraph V} (hE : E(G₁) ⊆ E(G₂)) :
    G₁.primalGraph ≤ G₂.primalGraph := fun _ _ h ↦ by
  obtain ⟨hne, _, e, he, hu, hv⟩ := primalGraph_adj.mp h
  exact primalGraph_adj.mpr ⟨hne, hne, e, hE he, hu, hv⟩

/-- Every walk of positive length in a subgraph `F ≤ H.primalGraph` starts at a vertex in `V(H)`. -/
theorem mem_vertexSet_of_le_primalGraph_walk_length_pos {H : Hypergraph V} {F : SimpleGraph V}
    (hF : F ≤ H.primalGraph) {u v : V} (p : F.Walk u v) (hp : 1 ≤ p.length) : u ∈ V(H) := by
  cases p with
  | nil => simp at hp
  | cons hadj _ => exact primalGraph_adj_mem_vertexSet_left (hF hadj)

/-- Every vertex in the support of a walk `p` in a subgraph `F ≤ H.primalGraph` starting in `V(H)`
also belongs to `V(H)`. -/
theorem mem_vertexSet_of_mem_support_of_le_primalGraph {H : Hypergraph V} {F : SimpleGraph V}
    (hF : F ≤ H.primalGraph) {u v x : V} (p : F.Walk u v) (hu : u ∈ V(H)) (hx : x ∈ p.support) :
    x ∈ V(H) := by
  induction p with
  | nil => rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx; exact hx ▸ hu
  | cons hadj _ ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    exact hx.elim (fun h ↦ h ▸ hu) (ih (primalGraph_adj_mem_vertexSet_left (hF hadj).symm))

end PrimalGraphHelpers

section BergeWalks

variable {V : Type*}

/-- A *Berge walk* from `u` to `v` in a hypergraph `H` is an alternating sequence of vertices in
`V(H)` and hyperedges in `E(H)` such that each consecutive pair of vertices is distinct and lies in
the connecting hyperedge. -/
inductive Walk (H : Hypergraph V) : V → V → Type _
  /-- The trivial walk of length `0` at a vertex `u ∈ V(H)`. -/
  | nil {u : V} (hu : u ∈ V(H)) : H.Walk u u
  /-- Prepending a step from `u` to `v` (`u ≠ v`) through a hyperedge `e ∈ E(H)` containing both
  `u` and `v`. -/
  | cons {u v w : V} (e : Set V) (he : e ∈ E(H)) (hu : u ∈ e) (hv : v ∈ e) (hne : u ≠ v)
      (p : H.Walk v w) : H.Walk u w

namespace Walk

variable {H H₁ H₂ : Hypergraph V}

/-- The length (number of hyperedge steps) of a Berge walk `w : H.Walk u v`. -/
def length {u v : V} : H.Walk u v → ℕ
  | nil _ => 0
  | cons _ _ _ _ _ p => p.length + 1

@[simp] theorem length_nil {u : V} (hu : u ∈ V(H)) : (Walk.nil hu : H.Walk u u).length = 0 := rfl

@[simp] theorem length_cons {u v w : V} (e : Set V) (he : e ∈ E(H)) (hu : u ∈ e) (hv : v ∈ e)
    (hne : u ≠ v) (p : H.Walk v w) : (Walk.cons e he hu hv hne p).length = p.length + 1 := rfl

/-- The list of basic vertices visited by a Berge walk `w : H.Walk u v`, in order. -/
def vertices {u v : V} : H.Walk u v → List V
  | nil _ => [u]
  | cons _ _ _ _ _ p => u :: p.vertices

@[simp] theorem vertices_nil {u : V} (hu : u ∈ V(H)) :
    (Walk.nil hu : H.Walk u u).vertices = [u] := rfl

@[simp] theorem vertices_cons {u v w : V} (e : Set V) (he : e ∈ E(H)) (hu : u ∈ e) (hv : v ∈ e)
    (hne : u ≠ v) (p : H.Walk v w) :
    (Walk.cons e he hu hv hne p).vertices = u :: p.vertices := rfl

/-- The list of hyperedges traversed by a Berge walk `w : H.Walk u v`, in order. -/
def edges {u v : V} : H.Walk u v → List (Set V)
  | nil _ => []
  | cons e _ _ _ _ p => e :: p.edges

@[simp] theorem edges_nil {u : V} (hu : u ∈ V(H)) : (Walk.nil hu : H.Walk u u).edges = [] := rfl

@[simp] theorem edges_cons {u v w : V} (e : Set V) (he : e ∈ E(H)) (hu : u ∈ e) (hv : v ∈ e)
    (hne : u ≠ v) (p : H.Walk v w) : (Walk.cons e he hu hv hne p).edges = e :: p.edges := rfl

/-- A single-step Berge walk from `u` to `v` (`u ≠ v`) across a hyperedge `e ∈ E(H)`. -/
def single {u v : V} (e : Set V) (he : e ∈ E(H)) (hu : u ∈ e) (hv : v ∈ e) (hne : u ≠ v) :
    H.Walk u v :=
  cons e he hu hv hne (nil (H.mem_vertexSet_of_mem_edgeSet he hv))

lemma single_def {u v : V} (e : Set V) (he : e ∈ E(H)) (hu : u ∈ e) (hv : v ∈ e) (hne : u ≠ v) :
    (single e he hu hv hne : H.Walk u v) =
      cons e he hu hv hne (nil (H.mem_vertexSet_of_mem_edgeSet he hv)) := rfl

@[simp] theorem length_single {u v : V} (e : Set V) (he : e ∈ E(H)) (hu : u ∈ e) (hv : v ∈ e)
    (hne : u ≠ v) : (single e he hu hv hne : H.Walk u v).length = 1 := rfl

@[simp] theorem vertices_single {u v : V} (e : Set V) (he : e ∈ E(H)) (hu : u ∈ e) (hv : v ∈ e)
    (hne : u ≠ v) : (single e he hu hv hne : H.Walk u v).vertices = [u, v] := rfl

@[simp] theorem edges_single {u v : V} (e : Set V) (he : e ∈ E(H)) (hu : u ∈ e) (hv : v ∈ e)
    (hne : u ≠ v) : (single e he hu hv hne : H.Walk u v).edges = [e] := rfl

/-- Concatenation of Berge walks `w₁ : H.Walk u v` and `w₂ : H.Walk v w`. -/
def append {u v w : V} : H.Walk u v → H.Walk v w → H.Walk u w
  | nil _, q => q
  | cons e he hu hv hne p, q => cons e he hu hv hne (p.append q)

@[simp] theorem nil_append {u v : V} (hu : u ∈ V(H)) (q : H.Walk u v) :
    (Walk.nil hu).append q = q := rfl

@[simp] theorem cons_append {u v w z : V} (e : Set V) (he : e ∈ E(H)) (hu : u ∈ e) (hv : v ∈ e)
    (hne : u ≠ v) (p : H.Walk v w) (q : H.Walk w z) :
    (Walk.cons e he hu hv hne p).append q = Walk.cons e he hu hv hne (p.append q) := rfl

/-- Reversal of a Berge walk `w : H.Walk u v` to a walk from `v` to `u`. -/
def reverse {u v : V} : H.Walk u v → H.Walk v u
  | nil hu => nil hu
  | cons e he hu hv hne p => p.reverse.append (single e he hv hu hne.symm)

@[simp] theorem reverse_nil {u : V} (hu : u ∈ V(H)) :
    (Walk.nil hu : H.Walk u u).reverse = Walk.nil hu := rfl

/-- The starting vertex of any Berge walk `w : H.Walk u v` belongs to `V(H)`. -/
theorem start_mem {u v : V} (w : H.Walk u v) : u ∈ V(H) := by
  cases w with
  | nil hu => exact hu
  | cons _ he hu _ _ _ => exact H.mem_vertexSet_of_mem_edgeSet he hu

/-- The ending vertex of any Berge walk `w : H.Walk u v` belongs to `V(H)`. -/
theorem end_mem {u v : V} (w : H.Walk u v) : v ∈ V(H) := by
  induction w with | nil hu => exact hu | cons _ _ _ _ _ _ ih => exact ih

/-- The starting vertex `u` belongs to `w.vertices`. -/
theorem start_mem_vertices {u v : V} (w : H.Walk u v) : u ∈ w.vertices := by cases w <;> simp

/-- The ending vertex `v` belongs to `w.vertices`. -/
theorem end_mem_vertices {u v : V} (w : H.Walk u v) : v ∈ w.vertices := by
  induction w <;> simp [*]

/-- Every basic vertex of a Berge walk belongs to `V(H)`. -/
theorem mem_vertexSet_of_mem_vertices {u v x : V} (w : H.Walk u v) (hx : x ∈ w.vertices) :
    x ∈ V(H) := by
  induction w with
  | nil hu => rw [vertices_nil, List.mem_singleton] at hx; exact hx ▸ hu
  | cons _ he hu _ _ _ ih =>
    simp only [vertices_cons, List.mem_cons] at hx
    exact hx.elim (fun h ↦ h ▸ H.mem_vertexSet_of_mem_edgeSet he hu) ih

/-- Every hyperedge traversed by a Berge walk belongs to `E(H)`. -/
theorem mem_edgeSet_of_mem_edges {u v : V} {e : Set V} (w : H.Walk u v) (he : e ∈ w.edges) :
    e ∈ E(H) := by
  induction w with
  | nil _ => simp at he
  | cons _ he' _ _ _ _ ih =>
    simp only [edges_cons, List.mem_cons] at he
    exact he.elim (fun h ↦ h ▸ he') ih

/-- A Berge walk of length `ℓ` has `ℓ + 1` basic vertices. -/
theorem length_vertices {u v : V} (w : H.Walk u v) : w.vertices.length = w.length + 1 := by
  induction w <;> simp [*]

/-- A Berge walk of length `ℓ` traverses `ℓ` hyperedges. -/
theorem length_edges {u v : V} (w : H.Walk u v) : w.edges.length = w.length := by
  induction w <;> simp [*]

/-- Any Berge walk between distinct vertices has positive length. -/
theorem length_pos_of_ne {u v : V} (w : H.Walk u v) (hne : u ≠ v) : 0 < w.length := by
  cases w with | nil _ => exact (hne rfl).elim | cons _ _ _ _ _ _ => exact Nat.succ_pos _

/-- The basic vertex list of `w : H.Walk u v` equals `u :: w.vertices.tail`. -/
theorem vertices_eq_cons_tail {u v : V} (w : H.Walk u v) :
    w.vertices = u :: w.vertices.tail := by cases w <;> rfl

@[simp] theorem edges_append {u v w : V} (w₁ : H.Walk u v) (w₂ : H.Walk v w) :
    (w₁.append w₂).edges = w₁.edges ++ w₂.edges := by induction w₁ <;> simp [*]

@[simp] theorem vertices_tail_append {u v w : V} (w₁ : H.Walk u v) (w₂ : H.Walk v w) :
    (w₁.append w₂).vertices.tail = w₁.vertices.tail ++ w₂.vertices.tail := by
  induction w₁ with
  | nil _ => rfl
  | cons _ _ _ _ _ p ih =>
    simp only [cons_append, vertices_cons, List.tail_cons]
    rw [vertices_eq_cons_tail (p.append w₂), ih, ← List.cons_append, ← vertices_eq_cons_tail p]

/-- The basic vertex list of `w₁.append w₂` is `u :: (w₁.vertices.tail ++ w₂.vertices.tail)`. -/
theorem vertices_append {u v w : V} (w₁ : H.Walk u v) (w₂ : H.Walk v w) :
    (w₁.append w₂).vertices = u :: (w₁.vertices.tail ++ w₂.vertices.tail) := by
  rw [vertices_eq_cons_tail (w₁.append w₂), vertices_tail_append]

/-- A vertex belongs to `(w₁.append w₂).vertices` iff it belongs to `w₁.vertices` or
`w₂.vertices`. -/
theorem mem_vertices_append {u v w x : V} (w₁ : H.Walk u v) (w₂ : H.Walk v w) :
    x ∈ (w₁.append w₂).vertices ↔ x ∈ w₁.vertices ∨ x ∈ w₂.vertices := by
  induction w₁ with
  | nil _ =>
    simp only [nil_append, vertices_nil, List.mem_singleton]
    exact ⟨Or.inr, fun h ↦ h.elim (fun hxu ↦ hxu ▸ w₂.start_mem_vertices) id⟩
  | cons _ _ _ _ _ _ ih => simp only [cons_append, vertices_cons, List.mem_cons, ih, or_assoc]

@[simp] theorem length_append {u v w : V} (w₁ : H.Walk u v) (w₂ : H.Walk v w) :
    (w₁.append w₂).length = w₁.length + w₂.length := by
  induction w₁ <;> simp [*, Nat.add_right_comm]

@[simp] theorem edges_reverse {u v : V} (w : H.Walk u v) :
    w.reverse.edges = w.edges.reverse := by induction w <;> simp [reverse, *]

@[simp] theorem vertices_reverse {u v : V} (w : H.Walk u v) :
    w.reverse.vertices = w.vertices.reverse := by
  induction w with
  | nil _ => rfl
  | cons _ _ _ _ _ p ih =>
    rw [reverse, vertices_append, ← List.cons_append, ← vertices_eq_cons_tail p.reverse, ih]
    simp

@[simp] theorem length_reverse {u v : V} (w : H.Walk u v) : w.reverse.length = w.length := by
  rw [← length_edges, edges_reverse, List.length_reverse, length_edges]

/-- The `m`-th basic vertex along a Berge walk `w : H.Walk u v` (returning the endpoint `v` when
`m ≥ w.length`). -/
def getVert {u v : V} : H.Walk u v → ℕ → V
  | nil _, _ => u
  | cons _ _ _ _ _ _, 0 => u
  | cons _ _ _ _ _ p, m + 1 => p.getVert m

@[simp] theorem getVert_nil {u : V} (hu : u ∈ V(H)) (m : ℕ) :
    (Walk.nil hu : H.Walk u u).getVert m = u := rfl

@[simp] theorem getVert_zero {u v : V} (w : H.Walk u v) : w.getVert 0 = u := by cases w <;> rfl

@[simp] theorem getVert_cons_succ {u v w : V} (e : Set V) (he : e ∈ E(H)) (hu : u ∈ e) (hv : v ∈ e)
    (hne : u ≠ v) (p : H.Walk v w) (m : ℕ) :
    (Walk.cons e he hu hv hne p).getVert (m + 1) = p.getVert m := rfl

/-- Every vertex indexed by `Walk.getVert` belongs to `V(H)`. -/
theorem getVert_mem_vertexSet {u v : V} (w : H.Walk u v) (m : ℕ) : w.getVert m ∈ V(H) := by
  induction w generalizing m with
  | nil hu => exact hu
  | cons _ he hu _ _ _ ih =>
    cases m with | zero => exact H.mem_vertexSet_of_mem_edgeSet he hu | succ m => exact ih m

/-- Truncates a Berge walk `w : H.Walk u v` to its first `m ≤ w.length` steps, yielding a Berge
walk from `u` to `w.getVert m`. -/
def take {u v : V} : ∀ (w : H.Walk u v) (m : ℕ), m ≤ w.length → H.Walk u (w.getVert m)
  | nil hu, 0, _ => nil hu
  | nil _, _ + 1, hm => absurd hm (by simp)
  | cons _ he hu _ _ _, 0, _ => nil (H.mem_vertexSet_of_mem_edgeSet he hu)
  | cons e he hu hv hne p, m + 1, hm =>
    cons e he hu hv hne (p.take m (Nat.le_of_succ_le_succ hm))

@[simp] theorem length_take {u v : V} (w : H.Walk u v) (m : ℕ) (hm : m ≤ w.length) :
    (w.take m hm).length = m := by
  induction w generalizing m with
  | nil _ => cases m with | zero => rfl | succ _ => simp at hm
  | cons _ _ _ _ _ _ ih =>
    cases m with | zero => rfl | succ m => simp [take, ih m (Nat.le_of_succ_le_succ hm)]

@[simp] theorem vertices_take {u v : V} (w : H.Walk u v) (m : ℕ) (hm : m ≤ w.length) :
    (w.take m hm).vertices = w.vertices.take (m + 1) := by
  induction w generalizing m with
  | nil _ => cases m with | zero => rfl | succ _ => simp at hm
  | cons _ _ _ _ _ _ ih =>
    cases m with | zero => rfl | succ m => simp [take, ih m (Nat.le_of_succ_le_succ hm)]

@[simp] theorem edges_take {u v : V} (w : H.Walk u v) (m : ℕ) (hm : m ≤ w.length) :
    (w.take m hm).edges = w.edges.take m := by
  induction w generalizing m with
  | nil _ => cases m with | zero => rfl | succ _ => simp at hm
  | cons _ _ _ _ _ _ ih =>
    cases m with | zero => rfl | succ m => simp [take, ih m (Nat.le_of_succ_le_succ hm)]

/-- Transport a Berge walk along a subhypergraph inclusion `H₁.IsSubhypergraph H₂`. -/
def ofSubhypergraph (hsub : H₁.IsSubhypergraph H₂) {u v : V} : H₁.Walk u v → H₂.Walk u v
  | nil hu => nil ((isSubhypergraph_iff.mp hsub).1 hu)
  | cons e he hu hv hne p =>
    cons e ((isSubhypergraph_iff.mp hsub).2 he) hu hv hne (p.ofSubhypergraph hsub)

@[simp] theorem length_ofSubhypergraph (hsub : H₁.IsSubhypergraph H₂) {u v : V} (w : H₁.Walk u v) :
    (w.ofSubhypergraph hsub).length = w.length := by induction w <;> simp [ofSubhypergraph, *]

@[simp] theorem vertices_ofSubhypergraph (hsub : H₁.IsSubhypergraph H₂) {u v : V}
    (w : H₁.Walk u v) :
    (w.ofSubhypergraph hsub).vertices = w.vertices := by induction w <;> simp [ofSubhypergraph, *]

@[simp] theorem edges_ofSubhypergraph (hsub : H₁.IsSubhypergraph H₂) {u v : V} (w : H₁.Walk u v) :
    (w.ofSubhypergraph hsub).edges = w.edges := by induction w <;> simp [ofSubhypergraph, *]

/-- Projects a Berge walk `w : H.Walk u v` to the underlying walk on basic vertices in the primal
graph `H.primalGraph`. -/
def toPrimalWalk {u v : V} : H.Walk u v → H.primalGraph.Walk u v
  | nil _ => SimpleGraph.Walk.nil
  | cons e he hu hv hne p =>
    SimpleGraph.Walk.cons (primalGraph_adj.mpr ⟨hne, hne, e, he, hu, hv⟩) p.toPrimalWalk

@[simp] theorem toPrimalWalk_nil {u : V} (hu : u ∈ V(H)) :
    (Walk.nil hu : H.Walk u u).toPrimalWalk = SimpleGraph.Walk.nil := rfl

@[simp] theorem toPrimalWalk_cons {u v w : V} (e : Set V) (he : e ∈ E(H)) (hu : u ∈ e) (hv : v ∈ e)
    (hne : u ≠ v) (p : H.Walk v w) :
    (Walk.cons e he hu hv hne p).toPrimalWalk =
      SimpleGraph.Walk.cons (primalGraph_adj.mpr ⟨hne, hne, e, he, hu, hv⟩) p.toPrimalWalk := rfl

@[simp] theorem length_toPrimalWalk {u v : V} (w : H.Walk u v) :
    w.toPrimalWalk.length = w.length := by induction w <;> simp [*]

@[simp] theorem support_toPrimalWalk {u v : V} (w : H.Walk u v) :
    w.toPrimalWalk.support = w.vertices := by induction w <;> simp [*]

/-- Every hyperedge `e` traversed by a Berge walk `w` contains two distinct basic vertices of
`w`. -/
theorem exists_mem_vertices_of_mem_edges {u v : V} {e : Set V} (w : H.Walk u v)
    (he : e ∈ w.edges) : ∃ x ∈ w.vertices, ∃ y ∈ w.vertices, x ≠ y ∧ x ∈ e ∧ y ∈ e := by
  induction w with
  | nil _ => simp at he
  | @cons a b _ e' _ ha hb hne p ih =>
    simp only [edges_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨a, by simp, b, by simp [p.start_mem_vertices], hne, ha, hb⟩
    · obtain ⟨x, hx, y, hy, hxy, hxe, hye⟩ := ih he
      exact ⟨x, by simp [hx], y, by simp [hy], hxy, hxe, hye⟩

/-! ### Berge Paths and Berge Cycles -/

/-- A Berge walk `w : H.Walk u v` is a *Berge path* if its basic vertices are pairwise distinct and
its traversed hyperedges are pairwise distinct. -/
def IsPath {u v : V} (w : H.Walk u v) : Prop :=
  w.vertices.Nodup ∧ w.edges.Nodup

lemma isPath_def {u v : V} (w : H.Walk u v) :
    w.IsPath ↔ w.vertices.Nodup ∧ w.edges.Nodup := Iff.rfl

@[grind =] theorem isPath_iff {u v : V} {w : H.Walk u v} :
    w.IsPath ↔ w.vertices.Nodup ∧ w.edges.Nodup := Iff.rfl

@[simp] theorem isPath_nil {u : V} (hu : u ∈ V(H)) : (Walk.nil hu : H.Walk u u).IsPath := by
  simp [isPath_def]

@[simp] theorem isPath_single {u v : V} (e : Set V) (he : e ∈ E(H)) (hu : u ∈ e) (hv : v ∈ e)
    (hne : u ≠ v) : (Walk.single e he hu hv hne : H.Walk u v).IsPath := by simp [isPath_def, hne]

/-- Every prefix truncation of a Berge path is a Berge path. -/
theorem IsPath.take {u v : V} {w : H.Walk u v} (hw : w.IsPath) (m : ℕ) (hm : m ≤ w.length) :
    (w.take m hm).IsPath := by
  rw [isPath_iff, vertices_take, edges_take]; exact ⟨hw.1.take, hw.2.take⟩

/-- Reversing a Berge path yields a Berge path. -/
theorem IsPath.reverse {u v : V} {w : H.Walk u v} (hw : w.IsPath) : w.reverse.IsPath := by
  rw [isPath_iff, vertices_reverse, edges_reverse]
  exact ⟨List.nodup_reverse.mpr hw.1, List.nodup_reverse.mpr hw.2⟩

/-- Concatenating two Berge paths whose basic vertices meet only at the shared endpoint and whose
hyperedge lists are disjoint yields a Berge path. -/
theorem IsPath.append {u v w : V} {w₁ : H.Walk u v} {w₂ : H.Walk v w} (hw₁ : w₁.IsPath)
    (hw₂ : w₂.IsPath) (hvert : List.Disjoint w₁.vertices w₂.vertices.tail)
    (hedge : List.Disjoint w₁.edges w₂.edges) : (w₁.append w₂).IsPath := by
  rw [isPath_iff, vertices_append, ← List.cons_append, ← vertices_eq_cons_tail w₁, edges_append]
  have hnodup₂ : w₂.vertices.tail.Nodup := by
    have h := hw₂.1; rw [vertices_eq_cons_tail w₂, List.nodup_cons] at h; exact h.2
  exact ⟨List.Nodup.append hw₁.1 hnodup₂ hvert, List.Nodup.append hw₁.2 hw₂.2 hedge⟩

/-- Transporting a Berge path along a subhypergraph inclusion preserves `Walk.IsPath`. -/
theorem IsPath.ofSubhypergraph (hsub : H₁.IsSubhypergraph H₂) {u v : V} {w : H₁.Walk u v}
    (hw : w.IsPath) : (w.ofSubhypergraph hsub).IsPath := by
  rw [isPath_iff, vertices_ofSubhypergraph, edges_ofSubhypergraph]; exact hw

/-- If the basic vertices of `w : H.Walk u v` are pairwise distinct, then `w.toPrimalWalk` is a
simple path in `H.primalGraph`. -/
theorem isPath_toPrimalWalk_of_vertices_nodup {u v : V} {w : H.Walk u v}
    (hv : w.vertices.Nodup) : w.toPrimalWalk.IsPath := by
  rw [SimpleGraph.Walk.isPath_def, support_toPrimalWalk]; exact hv

/-- The primal-graph projection `w.toPrimalWalk` of any Berge path `w` is a path in
`H.primalGraph`. -/
theorem IsPath.toPrimalWalk {u v : V} {w : H.Walk u v} (hw : w.IsPath) :
    w.toPrimalWalk.IsPath :=
  isPath_toPrimalWalk_of_vertices_nodup hw.1

/-- In any hypergraph `H` with finite vertex set, every Berge path `w` satisfies
`w.length + 1 ≤ H.order`. -/
theorem IsPath.length_add_one_le_order {u v : V} {w : H.Walk u v} (hw : w.IsPath)
    (hV : V(H).Finite) : w.length + 1 ≤ H.order := by
  classical
  have hsub : w.vertices.toFinset ⊆ hV.toFinset := fun x hx ↦
    hV.mem_toFinset.mpr (w.mem_vertexSet_of_mem_vertices (List.mem_toFinset.mp hx))
  calc w.length + 1 = w.vertices.length := w.length_vertices.symm
    _ = w.vertices.toFinset.card := (List.toFinset_card_of_nodup hw.1).symm
    _ ≤ hV.toFinset.card := Finset.card_le_card hsub
    _ = H.order := by rw [order_def, Set.ncard_eq_toFinset_card V(H) hV]

/-- A closed Berge walk `w : H.Walk u u` is a *Berge cycle* if it has length at least `2`, its
basic vertices other than the repeated endpoint are pairwise distinct (`w.vertices.tail.Nodup`),
and its traversed hyperedges are pairwise distinct. -/
def IsCycle {u : V} (w : H.Walk u u) : Prop :=
  2 ≤ w.length ∧ w.vertices.tail.Nodup ∧ w.edges.Nodup

lemma isCycle_def {u : V} (w : H.Walk u u) :
    w.IsCycle ↔ 2 ≤ w.length ∧ w.vertices.tail.Nodup ∧ w.edges.Nodup := Iff.rfl

@[simp, grind =] theorem isCycle_iff {u : V} {w : H.Walk u u} :
    w.IsCycle ↔ 2 ≤ w.length ∧ w.vertices.tail.Nodup ∧ w.edges.Nodup := Iff.rfl

/-! ### Minimal Path Connectors -/

/-- Given a Berge path `w : H.Walk u v` that meets a vertex set `S₁`, there exists a suffix Berge
path `q : H.Walk v₁ v` with `v₁ ∈ S₁`, `q.vertices ⊆ w.vertices`, and `v₁` the unique basic vertex
of `q` in `S₁`. -/
theorem IsPath.exists_suffix_disjoint_tail {u v : V} {w : H.Walk u v} (hw : w.IsPath)
    {S₁ : Set V} (hex : ∃ x ∈ w.vertices, x ∈ S₁) :
    ∃ v₁ ∈ S₁, ∃ q : H.Walk v₁ v,
      q.IsPath ∧ q.vertices ⊆ w.vertices ∧ ∀ x ∈ q.vertices, x ∈ S₁ → x = v₁ := by
  induction w with
  | nil huV =>
    rcases hex with ⟨x, hx, hxS₁⟩
    simp only [vertices_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨x, hxS₁, Walk.nil huV, hw, List.Subset.refl _, fun y hy _ ↦ by simpa using hy⟩
  | @cons u u' v e he hu_e hu'_e hne p ih =>
    have hp : p.IsPath := ⟨(List.nodup_cons.mp hw.1).2, (List.nodup_cons.mp hw.2).2⟩
    by_cases hexp : ∃ x ∈ p.vertices, x ∈ S₁
    · obtain ⟨v₁, hv₁, q, hq_path, hq_vert, hq_only⟩ := ih hp hexp
      exact ⟨v₁, hv₁, q, hq_path, List.subset_cons_of_subset u hq_vert, hq_only⟩
    · rcases hex with ⟨x₀, hx₀_vert, hx₀_S₁⟩
      simp only [vertices_cons, List.mem_cons] at hx₀_vert
      have hu : u ∈ S₁ := hx₀_vert.elim (fun h ↦ h ▸ hx₀_S₁) fun hxp ↦
        (hexp ⟨x₀, hxp, hx₀_S₁⟩).elim
      push Not at hexp
      refine ⟨u, hu, Walk.cons e he hu_e hu'_e hne p, hw, List.Subset.refl _, fun x hx hxS₁ ↦ ?_⟩
      simp only [vertices_cons, List.mem_cons] at hx
      exact hx.elim id fun hxp ↦ (hexp x hxp hxS₁).elim

/-- Given a Berge path `w : H.Walk u v` with `u ∈ S₁` and `v ∈ S₂`, there exists a Berge path
`q : H.Walk v₁ v₂` with `v₁ ∈ S₁` and `v₂ ∈ S₂` whose only basic vertex in `S₁` is `v₁` and whose
only basic vertex in `S₂` is `v₂`. -/
theorem IsPath.exists_minimal_connector {u v : V} {w : H.Walk u v} (hw : w.IsPath)
    {S₁ S₂ : Set V} (hu : u ∈ S₁) (hv : v ∈ S₂) :
    ∃ v₁ ∈ S₁, ∃ v₂ ∈ S₂, ∃ q : H.Walk v₁ v₂,
      q.IsPath ∧ (∀ x ∈ q.vertices, x ∈ S₁ → x = v₁) ∧ (∀ x ∈ q.vertices, x ∈ S₂ → x = v₂) := by
  obtain ⟨v₁, hv₁, q₁, hq₁_path, -, hq₁_S₁⟩ :=
    hw.exists_suffix_disjoint_tail ⟨u, w.start_mem_vertices, hu⟩
  obtain ⟨v₂, hv₂, q₂, hq₂_path, hq₂_vert, hq₂_S₂⟩ :=
    hq₁_path.reverse.exists_suffix_disjoint_tail ⟨v, q₁.reverse.start_mem_vertices, hv⟩
  refine ⟨v₁, hv₁, v₂, hv₂, q₂.reverse, hq₂_path.reverse, ?_, ?_⟩
  · intro x hx hxS₁
    rw [vertices_reverse, List.mem_reverse] at hx
    have h1 := hq₂_vert hx
    rw [vertices_reverse, List.mem_reverse] at h1
    exact hq₁_S₁ x h1 hxS₁
  · intro x hx hxS₂
    rw [vertices_reverse, List.mem_reverse] at hx
    exact hq₂_S₂ x hx hxS₂

end Walk

/-! ### Loop Erasure and Connectedness Bridges -/

private lemma exists_suffix_of_mem_vertices {H : Hypergraph V} {u v x : V} (w : H.Walk u v)
    (hx : x ∈ w.vertices) : ∃ q : H.Walk x v, q.length ≤ w.length := by
  induction w with
  | nil hu =>
    simp only [Walk.vertices_nil, List.mem_singleton] at hx; subst hx; exact ⟨Walk.nil hu, le_rfl⟩
  | cons _ _ _ _ _ p ih =>
    simp only [Walk.vertices_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨Walk.cons _ _ _ _ _ p, le_rfl⟩
    · obtain ⟨q, hq⟩ := ih hx; exact ⟨q, hq.trans (Nat.le_succ _)⟩

private lemma exists_shorter_of_not_nodup_vertices {H : Hypergraph V} {u v : V} (w : H.Walk u v)
    (hnd : ¬ w.vertices.Nodup) : ∃ w' : H.Walk u v, w'.length < w.length := by
  induction w with
  | nil _ => exact (hnd (List.nodup_singleton _)).elim
  | @cons a _ _ e he hu hv hne p ih =>
    rw [Walk.vertices_cons, List.nodup_cons] at hnd
    by_cases hmem : a ∈ p.vertices
    · obtain ⟨q, hq⟩ := exists_suffix_of_mem_vertices p hmem; exact ⟨q, Nat.lt_succ_of_le hq⟩
    · obtain ⟨p', hp'⟩ := ih fun hp ↦ hnd ⟨hmem, hp⟩
      exact ⟨Walk.cons e he hu hv hne p', Nat.succ_lt_succ hp'⟩

private lemma exists_suffix_of_mem_edges {H : Hypergraph V} {u v : V} {e : Set V}
    (w : H.Walk u v) (he : e ∈ w.edges) :
    ∃ (z : V) (q : H.Walk z v), z ∈ e ∧ q.length < w.length := by
  induction w with
  | nil _ => simp at he
  | cons _ _ _ hv _ p ih =>
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨_, p, hv, Nat.lt_succ_self _⟩
    · obtain ⟨z, q, hz, hq⟩ := ih he; exact ⟨z, q, hz, Nat.lt_succ_of_lt hq⟩

private lemma exists_shorter_of_not_nodup_edges {H : Hypergraph V} {u v : V} (w : H.Walk u v)
    (hnd : ¬ w.edges.Nodup) : ∃ w' : H.Walk u v, w'.length < w.length := by
  induction w with
  | nil _ => exact (hnd List.nodup_nil).elim
  | @cons a _ _ e he hu hv hne p ih =>
    rw [Walk.edges_cons, List.nodup_cons] at hnd
    by_cases hmem : e ∈ p.edges
    · obtain ⟨z, q, hz, hq⟩ := exists_suffix_of_mem_edges p hmem
      by_cases haz : a = z
      · subst haz; exact ⟨q, Nat.lt_succ_of_lt hq⟩
      · exact ⟨Walk.cons e he hu hz haz q, Nat.succ_lt_succ hq⟩
    · obtain ⟨p', hp'⟩ := ih fun hp ↦ hnd ⟨hmem, hp⟩
      exact ⟨Walk.cons e he hu hv hne p', Nat.succ_lt_succ hp'⟩

/-- **Berge walk loop erasure.** Every Berge walk `w : H.Walk u v` can be shortened to a Berge path
from `u` to `v`. -/
theorem exists_isPath_of_walk {H : Hypergraph V} {u v : V} (hw : Nonempty (H.Walk u v)) :
    ∃ w : H.Walk u v, w.IsPath := by
  obtain ⟨w⟩ := hw
  suffices h : ∀ n (w : H.Walk u v), w.length = n → ∃ p : H.Walk u v, p.IsPath from h w.length w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen
    by_cases hv : w.vertices.Nodup
    · by_cases he : w.edges.Nodup
      · exact ⟨w, hv, he⟩
      · obtain ⟨w', hlt⟩ := exists_shorter_of_not_nodup_edges w he
        exact ih w'.length (hlen ▸ hlt) w' rfl
    · obtain ⟨w', hlt⟩ := exists_shorter_of_not_nodup_vertices w hv
      exact ih w'.length (hlen ▸ hlt) w' rfl

/-- Two vertices `u` and `v` are reachable in `H` if and only if there exists a Berge walk from
`u` to `v`. -/
theorem vertReachable_iff_exists_walk {H : Hypergraph V} {u v : V} :
    H.VertReachable u v ↔ Nonempty (H.Walk u v) := by
  constructor
  · rw [vertReachable_def]
    rintro ⟨hu, -, hrel⟩
    induction hrel with
    | refl => exact ⟨Walk.nil hu⟩
    | @tail x y _ hadj ih =>
      obtain ⟨w⟩ := ih; obtain ⟨hxy, e, he, hx, hy⟩ := hadj
      exact ⟨w.append (Walk.single e he hx hy hxy)⟩
  · rintro ⟨w⟩
    induction w with
    | nil hu => exact VertReachable.refl hu
    | cons _ he hu hv _ _ ih => exact (VertReachable.of_mem_edgeSet he hu hv).trans ih

/-- Two vertices `u` and `v` are reachable in `H` if and only if there exists a Berge path from
`u` to `v`. -/
theorem vertReachable_iff_exists_isPath {H : Hypergraph V} {u v : V} :
    H.VertReachable u v ↔ ∃ w : H.Walk u v, w.IsPath := by
  rw [vertReachable_iff_exists_walk]
  exact ⟨exists_isPath_of_walk, fun ⟨w, _⟩ ↦ ⟨w⟩⟩

/-- A hypergraph `H` is connected if and only if `V(H)` is nonempty and every pair of vertices in
`V(H)` is joined by a Berge walk. -/
theorem isConnected_iff_exists_walk {H : Hypergraph V} :
    H.IsConnected ↔ V(H).Nonempty ∧ ∀ ⦃u⦄, u ∈ V(H) → ∀ ⦃v⦄, v ∈ V(H) → Nonempty (H.Walk u v) := by
  rw [isConnected_def]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦
    vertReachable_iff_exists_walk

/-- A hypergraph `H` is connected if and only if `V(H)` is nonempty and every pair of vertices in
`V(H)` is joined by a Berge path. -/
theorem isConnected_iff_exists_isPath {H : Hypergraph V} :
    H.IsConnected ↔
      V(H).Nonempty ∧ ∀ ⦃u⦄, u ∈ V(H) → ∀ ⦃v⦄, v ∈ V(H) → ∃ w : H.Walk u v, w.IsPath := by
  rw [isConnected_def]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦
    vertReachable_iff_exists_isPath

end BergeWalks

section Isomorphisms

variable {α β γ : Type*} {G : Hypergraph α} {H : Hypergraph β} {K : Hypergraph γ}

/-- The image of a subset `s : Set α` under a vertex-set bijection `e : V(G) ≃ V(H)`, computed by
intersecting with `V(G)`, applying `e`, and embedding into `β`. -/
def mapSet (e : V(G) ≃ V(H)) (s : Set α) : Set β :=
  Subtype.val '' (e '' (Subtype.val ⁻¹' s : Set V(G)))

lemma mapSet_def (e : V(G) ≃ V(H)) (s : Set α) :
    mapSet e s = Subtype.val '' (e '' (Subtype.val ⁻¹' s : Set V(G))) := rfl

/-- The image `mapSet e s` is always contained in `V(H)`. -/
theorem mapSet_subset_vertexSet (e : V(G) ≃ V(H)) (s : Set α) : mapSet e s ⊆ V(H) := by
  rintro _ ⟨y, -, rfl⟩; exact y.property

/-- Membership characterization for `Hypergraph.mapSet`. -/
theorem mem_mapSet_iff (e : V(G) ≃ V(H)) {s : Set α} {y : β} :
    y ∈ mapSet e s ↔ ∃ x : V(G), (x : α) ∈ s ∧ (e x : β) = y := by
  rw [mapSet_def]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨e x, ⟨x, hx, rfl⟩, rfl⟩

@[simp, grind =] theorem val_mem_mapSet_iff (e : V(G) ≃ V(H)) {s : Set α} (x : V(G)) :
    (e x : β) ∈ mapSet e s ↔ (x : α) ∈ s := by
  rw [mem_mapSet_iff]
  exact ⟨fun ⟨x', hx', hxx'⟩ ↦ e.injective (Subtype.ext hxx') ▸ hx', fun hx ↦ ⟨x, hx, rfl⟩⟩

@[simp] theorem mapSet_refl {s : Set α} (hs : s ⊆ V(G)) : mapSet (Equiv.refl V(G)) s = s := by
  ext x; simp only [mem_mapSet_iff, Equiv.refl_apply]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hs hx⟩, hx, rfl⟩⟩

/-- `mapSet` is functorial under composition of vertex-set bijections. -/
theorem mapSet_trans (e₁ : V(G) ≃ V(H)) (e₂ : V(H) ≃ V(K)) (s : Set α) :
    mapSet (e₁.trans e₂) s = mapSet e₂ (mapSet e₁ s) := by
  ext z; simp only [mem_mapSet_iff, Equiv.trans_apply]
  refine ⟨fun ⟨x, hx, hz⟩ ↦ ⟨e₁ x, ⟨x, hx, rfl⟩, hz⟩, ?_⟩
  rintro ⟨y, ⟨x, hx, hxy⟩, rfl⟩
  exact ⟨x, hx, congrArg (fun t : V(H) ↦ (e₂ t : γ)) (Subtype.ext hxy)⟩

/-- Applying `mapSet e.symm` after `mapSet e` recovers any subset of `V(G)`. -/
theorem mapSet_symm_mapSet (e : V(G) ≃ V(H)) {s : Set α} (hs : s ⊆ V(G)) :
    mapSet e.symm (mapSet e s) = s := by
  rw [← mapSet_trans, Equiv.self_trans_symm, mapSet_refl hs]

/-- Applying `mapSet e` after `mapSet e.symm` recovers any subset of `V(H)`. -/
theorem mapSet_mapSet_symm (e : V(G) ≃ V(H)) {t : Set β} (ht : t ⊆ V(H)) :
    mapSet e (mapSet e.symm t) = t :=
  mapSet_symm_mapSet e.symm ht

private lemma mapSet_eq_comp_image (e : V(G) ≃ V(H)) (s : Set α) :
    mapSet e s = (Subtype.val ∘ e) '' (Subtype.val ⁻¹' s : Set V(G)) := by
  rw [mapSet_def, Set.image_image]; rfl

/-- `mapSet e` preserves finiteness of subsets of `V(G)`. -/
theorem finite_mapSet_iff (e : V(G) ≃ V(H)) {s : Set α} (hs : s ⊆ V(G)) :
    (mapSet e s).Finite ↔ s.Finite := by
  rw [mapSet_eq_comp_image, Set.finite_image_iff (Subtype.val_injective.comp e.injective).injOn,
    ← Set.finite_image_iff Subtype.val_injective.injOn, Subtype.image_preimage_coe,
    Set.inter_eq_right.mpr hs]

/-- `mapSet e` preserves `Set.ncard` for subsets of `V(G)`. -/
theorem ncard_mapSet (e : V(G) ≃ V(H)) {s : Set α} (hs : s ⊆ V(G)) :
    (mapSet e s).ncard = s.ncard := by
  rw [mapSet_eq_comp_image, Set.ncard_image_of_injective _ (Subtype.val_injective.comp e.injective),
    ← Set.ncard_image_of_injective _ Subtype.val_injective, Subtype.image_preimage_coe,
    Set.inter_eq_right.mpr hs]

private lemma eq_of_mapSet_eq (e : V(G) ≃ V(H)) {s₁ s₂ : Set α} (h₁ : s₁ ⊆ V(G))
    (h₂ : s₂ ⊆ V(G)) (heq : mapSet e s₁ = mapSet e s₂) : s₁ = s₂ := by
  rw [← mapSet_symm_mapSet e h₁, ← mapSet_symm_mapSet e h₂, heq]

/-- A *hypergraph isomorphism* between `G : Hypergraph α` and `H : Hypergraph β` consists of a
bijection `toEquiv : V(G) ≃ V(H)` whose induced subset map sends `E(G)` onto `E(H)`. -/
@[ext]
structure Iso (G : Hypergraph α) (H : Hypergraph β) where
  /-- The underlying bijection between vertex sets. -/
  toEquiv : V(G) ≃ V(H)
  /-- The induced map on subsets sends `E(G)` onto `E(H)`. -/
  map_edgeSet' : mapSet toEquiv '' E(G) = E(H)

namespace Iso

@[simp] theorem map_edgeSet (φ : G.Iso H) : mapSet φ.toEquiv '' E(G) = E(H) := φ.map_edgeSet'

/-- For `e ⊆ V(G)`, `mapSet φ.toEquiv e ∈ E(H)` if and only if `e ∈ E(G)`. -/
theorem mapSet_mem_edgeSet_iff (φ : G.Iso H) {e : Set α} (he : e ⊆ V(G)) :
    mapSet φ.toEquiv e ∈ E(H) ↔ e ∈ E(G) := by
  rw [← φ.map_edgeSet]
  refine ⟨fun ⟨e', he', heq⟩ ↦ ?_, fun h ↦ Set.mem_image_of_mem _ h⟩
  rwa [← eq_of_mapSet_eq φ.toEquiv (G.subset_vertexSet_of_mem_edgeSet he') he heq]

/-- The identity hypergraph isomorphism on `G`. -/
def refl (G : Hypergraph α) : G.Iso G where
  toEquiv := Equiv.refl V(G)
  map_edgeSet' := by
    ext e; simp only [Set.mem_image]
    refine ⟨?_, fun he ↦ ⟨e, he, mapSet_refl (G.subset_vertexSet_of_mem_edgeSet he)⟩⟩
    rintro ⟨e', he', rfl⟩; rwa [mapSet_refl (G.subset_vertexSet_of_mem_edgeSet he')]

@[simp] theorem refl_toEquiv (G : Hypergraph α) : (Iso.refl G).toEquiv = Equiv.refl V(G) := rfl

/-- The inverse of a hypergraph isomorphism `φ : G.Iso H`. -/
def symm (φ : G.Iso H) : H.Iso G where
  toEquiv := φ.toEquiv.symm
  map_edgeSet' := by
    ext e; simp only [Set.mem_image]
    constructor
    · rintro ⟨f, hf, rfl⟩; rw [← φ.map_edgeSet] at hf; rcases hf with ⟨e', he', rfl⟩
      rwa [mapSet_symm_mapSet φ.toEquiv (G.subset_vertexSet_of_mem_edgeSet he')]
    · intro he
      exact ⟨mapSet φ.toEquiv e, φ.map_edgeSet ▸ Set.mem_image_of_mem _ he,
        mapSet_symm_mapSet φ.toEquiv (G.subset_vertexSet_of_mem_edgeSet he)⟩

@[simp] theorem symm_toEquiv (φ : G.Iso H) : φ.symm.toEquiv = φ.toEquiv.symm := rfl

@[simp] theorem symm_symm (φ : G.Iso H) : φ.symm.symm = φ := by ext x; rfl

/-- Composition of hypergraph isomorphisms `φ : G.Iso H` and `ψ : H.Iso K`. -/
def trans (φ : G.Iso H) (ψ : H.Iso K) : G.Iso K where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  map_edgeSet' := by
    calc mapSet (φ.toEquiv.trans ψ.toEquiv) '' E(G)
        = (mapSet ψ.toEquiv ∘ mapSet φ.toEquiv) '' E(G) := by
          congr 1; funext s; exact mapSet_trans φ.toEquiv ψ.toEquiv s
      _ = mapSet ψ.toEquiv '' (mapSet φ.toEquiv '' E(G)) := Set.image_comp _ _ _
      _ = E(K) := by rw [φ.map_edgeSet, ψ.map_edgeSet]

@[simp] theorem trans_toEquiv (φ : G.Iso H) (ψ : H.Iso K) :
    (φ.trans ψ).toEquiv = φ.toEquiv.trans ψ.toEquiv := rfl

/-- Pushes a Berge walk `w : G.Walk u v` forward along a hypergraph isomorphism `φ : G.Iso H`. -/
def walkMap (φ : G.Iso H) : ∀ {u v : α} (w : G.Walk u v),
    H.Walk (φ.toEquiv ⟨u, w.start_mem⟩).val (φ.toEquiv ⟨v, w.end_mem⟩).val
  | _, _, .nil hu => Walk.nil (φ.toEquiv ⟨_, hu⟩).property
  | u, _, .cons e he hu hv hne p =>
    Walk.cons (mapSet φ.toEquiv e) (φ.map_edgeSet ▸ Set.mem_image_of_mem _ he)
      ((val_mem_mapSet_iff φ.toEquiv ⟨u, G.mem_vertexSet_of_mem_edgeSet he hu⟩).mpr hu)
      ((val_mem_mapSet_iff φ.toEquiv ⟨_, p.start_mem⟩).mpr hv)
      (fun h ↦ hne (congrArg Subtype.val (φ.toEquiv.injective (Subtype.ext h))))
      (φ.walkMap p)

@[simp] theorem length_walkMap (φ : G.Iso H) {u v : α} (w : G.Walk u v) :
    (φ.walkMap w).length = w.length := by induction w <;> simp [walkMap, *]

private lemma val_mem_vertices_walkMap_iff (φ : G.Iso H) {u v : α} (w : G.Walk u v) (x : V(G)) :
    (φ.toEquiv x).val ∈ (φ.walkMap w).vertices ↔ x.val ∈ w.vertices := by
  have heq : ∀ y : V(G), (φ.toEquiv x).val = (φ.toEquiv y).val ↔ x.val = y.val := fun y ↦
    ⟨fun h ↦ congrArg Subtype.val (φ.toEquiv.injective (Subtype.ext h)),
      fun h ↦ congrArg (fun z : V(G) ↦ (φ.toEquiv z).val) (Subtype.ext h)⟩
  induction w with
  | nil hu => simpa [walkMap] using heq ⟨_, hu⟩
  | cons _ he hu _ _ _ ih =>
    simpa [walkMap] using or_congr (heq ⟨_, G.mem_vertexSet_of_mem_edgeSet he hu⟩) ih

private lemma mapSet_mem_edges_walkMap_iff (φ : G.Iso H) {u v : α} (w : G.Walk u v) {e : Set α}
    (he : e ⊆ V(G)) : mapSet φ.toEquiv e ∈ (φ.walkMap w).edges ↔ e ∈ w.edges := by
  induction w with
  | nil _ => simp [walkMap]
  | cons _ he' _ _ _ _ ih =>
    simp only [walkMap, Walk.edges_cons, List.mem_cons]
    exact or_congr ⟨eq_of_mapSet_eq φ.toEquiv he (G.subset_vertexSet_of_mem_edgeSet he'),
      fun h ↦ h ▸ rfl⟩ ih

/-- Pushing a Berge path forward along a hypergraph isomorphism yields a Berge path. -/
theorem isPath_walkMap (φ : G.Iso H) {u v : α} {w : G.Walk u v} (hw : w.IsPath) :
    (φ.walkMap w).IsPath := by
  rw [Walk.isPath_iff] at hw ⊢
  induction w with
  | nil _ => simp [walkMap]
  | @cons a _ _ e he ha _ _ p ih =>
    rw [Walk.vertices_cons, List.nodup_cons, Walk.edges_cons, List.nodup_cons] at hw
    obtain ⟨ihv, ihe⟩ := ih ⟨hw.1.2, hw.2.2⟩
    rw [walkMap, Walk.vertices_cons, List.nodup_cons, Walk.edges_cons, List.nodup_cons]
    refine ⟨⟨?_, ihv⟩, ⟨?_, ihe⟩⟩
    · rw [φ.val_mem_vertices_walkMap_iff p ⟨a, G.mem_vertexSet_of_mem_edgeSet he ha⟩]
      exact hw.1.1
    · rw [φ.mapSet_mem_edges_walkMap_iff p (G.subset_vertexSet_of_mem_edgeSet he)]
      exact hw.2.1

/-- A hypergraph isomorphism preserves connectedness. -/
theorem isConnected (φ : G.Iso H) (hG : G.IsConnected) : H.IsConnected := by
  rw [isConnected_iff_exists_isPath] at hG ⊢
  obtain ⟨⟨u₀, hu₀⟩, hconn⟩ := hG
  refine ⟨⟨(φ.toEquiv ⟨u₀, hu₀⟩).val, (φ.toEquiv ⟨u₀, hu₀⟩).property⟩, fun u hu v hv ↦ ?_⟩
  let u' := φ.toEquiv.symm ⟨u, hu⟩
  let v' := φ.toEquiv.symm ⟨v, hv⟩
  obtain ⟨w, hw⟩ := hconn u'.property v'.property
  have hu_eq : (φ.toEquiv ⟨u'.val, w.start_mem⟩).val = u :=
    congrArg Subtype.val (φ.toEquiv.apply_symm_apply ⟨u, hu⟩)
  have hv_eq : (φ.toEquiv ⟨v'.val, w.end_mem⟩).val = v :=
    congrArg Subtype.val (φ.toEquiv.apply_symm_apply ⟨v, hv⟩)
  exact hu_eq ▸ hv_eq ▸ ⟨φ.walkMap w, φ.isPath_walkMap hw⟩

/-- A hypergraph isomorphism preserves connectedness in both directions. -/
theorem isConnected_iff (φ : G.Iso H) : G.IsConnected ↔ H.IsConnected :=
  ⟨φ.isConnected, φ.symm.isConnected⟩

/-- A hypergraph isomorphism preserves `r`-uniformity (both hyperedge finiteness and
cardinality). -/
theorem isUniform (φ : G.Iso H) {r : ℕ} (hG : G.IsUniform r) : H.IsUniform r := by
  rw [isUniform_def] at hG ⊢
  intro e' he'
  rw [← φ.map_edgeSet] at he'
  obtain ⟨e, he, rfl⟩ := he'
  have hsub := G.subset_vertexSet_of_mem_edgeSet he
  rw [finite_mapSet_iff φ.toEquiv hsub, ncard_mapSet φ.toEquiv hsub]
  exact hG e he

/-- A hypergraph isomorphism preserves `r`-uniformity in both directions. -/
theorem isUniform_iff (φ : G.Iso H) {r : ℕ} : G.IsUniform r ↔ H.IsUniform r :=
  ⟨φ.isUniform, φ.symm.isUniform⟩

/-- Isomorphic hypergraphs have equal size (`E(G).ncard = E(H).ncard`). -/
theorem size_eq (φ : G.Iso H) : G.size = H.size := by
  have hinj : Set.InjOn (mapSet φ.toEquiv) E(G) := fun _ he₁ _ he₂ ↦
    eq_of_mapSet_eq φ.toEquiv (G.subset_vertexSet_of_mem_edgeSet he₁)
      (G.subset_vertexSet_of_mem_edgeSet he₂)
  rw [size_def, size_def, ← φ.map_edgeSet, hinj.ncard_image]

/-- Isomorphic hypergraphs have equal order (`V(G).ncard = V(H).ncard`). -/
theorem order_eq (φ : G.Iso H) : G.order = H.order := by
  rw [order_def, order_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr φ.toEquiv

end Iso

/-- Transports a hypergraph `G` along a bijection `e : V(G) ≃ β` to a hypergraph on `β` with
vertex set `Set.univ`. -/
@[simps]
def transportToUniv (G : Hypergraph α) (e : V(G) ≃ β) : Hypergraph β where
  vertexSet := Set.univ
  edgeSet := (fun s : Set α ↦ e '' (Subtype.val ⁻¹' s : Set V(G))) '' E(G)
  subset_vertexSet_of_mem_edgeSet' := fun _ _ _ _ ↦ Set.mem_univ _

/-- The canonical hypergraph isomorphism from `G` to `G.transportToUniv e`. -/
def transportToUnivIso (G : Hypergraph α) (e : V(G) ≃ β) : G.Iso (G.transportToUniv e) where
  toEquiv := e.trans ⟨fun b ↦ ⟨b, Set.mem_univ b⟩, fun b ↦ b.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  map_edgeSet' := by ext t; simp [mapSet_def, transportToUniv, Set.image_image]

@[simp] theorem size_transportToUniv (G : Hypergraph α) (e : V(G) ≃ β) :
    (G.transportToUniv e).size = G.size := (G.transportToUnivIso e).size_eq.symm

@[simp] theorem order_transportToUniv (G : Hypergraph α) (e : V(G) ≃ β) :
    (G.transportToUniv e).order = G.order := (G.transportToUnivIso e).order_eq.symm

end Isomorphisms

section BergePathFree

variable {V α β : Type*}

/-- A hypergraph `H` is *Berge `P_k`-free* (contains no Berge path of length `k`) if every Berge
path in `H` has length strictly less than `k`. -/
def IsBergePathFree (H : Hypergraph V) (k : ℕ) : Prop :=
  ∀ ⦃u⦄, u ∈ V(H) → ∀ ⦃v⦄, v ∈ V(H) → ∀ w : H.Walk u v, w.IsPath → w.length < k

lemma isBergePathFree_def (H : Hypergraph V) (k : ℕ) :
    H.IsBergePathFree k ↔
      ∀ ⦃u⦄, u ∈ V(H) → ∀ ⦃v⦄, v ∈ V(H) → ∀ w : H.Walk u v, w.IsPath → w.length < k := Iff.rfl

/-- Characterization of `Hypergraph.IsBergePathFree` quantifying over all Berge paths without
explicit vertex-membership hypotheses. -/
theorem isBergePathFree_iff_forall_walk {H : Hypergraph V} {k : ℕ} :
    H.IsBergePathFree k ↔ ∀ (u v : V) (w : H.Walk u v), w.IsPath → w.length < k :=
  ⟨fun h _ _ w hw ↦ h w.start_mem w.end_mem w hw, fun h _ _ _ _ w hw ↦ h _ _ w hw⟩

/-- A hypergraph `H` is Berge `P_k`-free if and only if it contains no Berge path of length
exactly `k`. -/
theorem isBergePathFree_iff_not_exists_length_eq {H : Hypergraph V} {k : ℕ} :
    H.IsBergePathFree k ↔ ¬ ∃ (u v : V) (w : H.Walk u v), w.IsPath ∧ w.length = k := by
  rw [isBergePathFree_iff_forall_walk]
  refine ⟨fun h ⟨u, v, w, hw, hlen⟩ ↦ ?_, fun h u v w hw ↦ ?_⟩
  · have hlt := h u v w hw; omega
  · by_contra! hle
    exact h ⟨u, w.getVert k, w.take k hle, hw.take k hle, w.length_take k hle⟩

/-- Monotonicity of `Hypergraph.IsBergePathFree` in the length threshold `k`. -/
theorem IsBergePathFree.mono {H : Hypergraph V} {k₁ k₂ : ℕ} (h : H.IsBergePathFree k₁)
    (hk : k₁ ≤ k₂) : H.IsBergePathFree k₂ :=
  fun _ hu _ hv w hw ↦ lt_of_lt_of_le (h hu hv w hw) hk

/-- Subhypergraph stability of `Hypergraph.IsBergePathFree`: every subhypergraph of a Berge
`P_k`-free hypergraph is Berge `P_k`-free. -/
theorem IsBergePathFree.of_isSubhypergraph {H₁ H₂ : Hypergraph V} {k : ℕ}
    (h₂ : H₂.IsBergePathFree k) (hsub : H₁.IsSubhypergraph H₂) : H₁.IsBergePathFree k := by
  intro u hu v hv w hw
  rw [← w.length_ofSubhypergraph hsub]
  exact h₂ ((isSubhypergraph_iff.mp hsub).1 hu) ((isSubhypergraph_iff.mp hsub).1 hv)
    (w.ofSubhypergraph hsub) (hw.ofSubhypergraph hsub)

/-- Pulling back Berge `P_k`-freeness along a hypergraph isomorphism. -/
theorem Iso.isBergePathFree {G : Hypergraph α} {H : Hypergraph β} (φ : G.Iso H) {k : ℕ}
    (hH : H.IsBergePathFree k) : G.IsBergePathFree k := by
  intro _ _ _ _ w hw
  rw [← φ.length_walkMap w]
  exact hH (φ.walkMap w).start_mem (φ.walkMap w).end_mem (φ.walkMap w) (φ.isPath_walkMap hw)

/-- A hypergraph isomorphism preserves Berge `P_k`-freeness in both directions. -/
theorem Iso.isBergePathFree_iff {G : Hypergraph α} {H : Hypergraph β} (φ : G.Iso H) {k : ℕ} :
    G.IsBergePathFree k ↔ H.IsBergePathFree k :=
  ⟨φ.symm.isBergePathFree, φ.isBergePathFree⟩

end BergePathFree

section NonVacuityWitnesses

private def pathTwoFinThree : Hypergraph (Fin 3) where
  vertexSet := Set.univ
  edgeSet := {{0, 1}, {1, 2}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma exists_path_len_two_pathTwoFinThree :
    ∃ w : pathTwoFinThree.Walk 0 2, w.IsPath ∧ w.length = 2 := by
  have he₁ : ({0, 1} : Set (Fin 3)) ∈ E(pathTwoFinThree) := Or.inl rfl
  have he₂ : ({1, 2} : Set (Fin 3)) ∈ E(pathTwoFinThree) := Or.inr rfl
  have hneE : ({0, 1} : Set (Fin 3)) ≠ {1, 2} := fun h ↦ by
    have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := h ▸ (by simp : (0 : Fin 3) ∈ ({0, 1} : Set _))
    simp at h0
  let p : pathTwoFinThree.Walk 0 2 :=
    Walk.cons {0, 1} he₁ (by simp) (by simp) (by decide)
      (Walk.single (u := 1) {1, 2} he₂ (by simp) (by simp) (by decide))
  exact ⟨p, by simp [p, Walk.isPath_def, hneE], rfl⟩

/-- `[Nontrivial]` positive and negative witnesses on `Fin 3` for `Hypergraph.Walk.IsPath`:
in the `2`-edge path hypergraph `{{0, 1}, {1, 2}}`, there is a length-`2` Berge path from `0` to
`2` and a length-`2` closed walk repeating `{0, 1}` that is not a Berge path. -/
theorem exists_isPath_and_not_isPath_fin_three :
    ∃ H : Hypergraph (Fin 3),
      (∃ w : H.Walk 0 2, w.IsPath ∧ w.length = 2) ∧ ∃ w : H.Walk 0 0, ¬ w.IsPath := by
  have he₁ : ({0, 1} : Set (Fin 3)) ∈ E(pathTwoFinThree) := Or.inl rfl
  let q : pathTwoFinThree.Walk 0 0 :=
    Walk.cons {0, 1} he₁ (by simp) (by simp) (by decide)
      (Walk.single (u := 1) {0, 1} he₁ (by simp) (by simp) (by decide))
  exact ⟨pathTwoFinThree, exists_path_len_two_pathTwoFinThree, ⟨q, by simp [q, Walk.isPath_def]⟩⟩

/-- `[Nontrivial]` positive and negative witnesses on `Fin 3` for `Hypergraph.Walk.IsCycle`:
in the hypergraph `{{0, 1}, {0, 1, 2}}`, alternating across the two distinct hyperedges between `0`
and `1` forms a Berge `2`-cycle, while the trivial walk at `0` is not a Berge cycle. -/
theorem exists_isCycle_and_not_isCycle_fin_three :
    ∃ H : Hypergraph (Fin 3),
      (∃ w : H.Walk 0 0, w.IsCycle) ∧ ∃ w : H.Walk 0 0, ¬ w.IsCycle := by
  let H : Hypergraph (Fin 3) :=
    { vertexSet := Set.univ, edgeSet := {{0, 1}, {0, 1, 2}},
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  have he₁ : ({0, 1} : Set (Fin 3)) ∈ E(H) := Or.inl rfl
  have he₂ : ({0, 1, 2} : Set (Fin 3)) ∈ E(H) := Or.inr rfl
  have hneE : ({0, 1} : Set (Fin 3)) ≠ {0, 1, 2} := fun h ↦ by
    have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) :=
      h.symm ▸ (by simp : (2 : Fin 3) ∈ ({0, 1, 2} : Set _))
    simp at h2
  let c : H.Walk 0 0 :=
    Walk.cons {0, 1} he₁ (by simp) (by simp) (by decide)
      (Walk.single (u := 1) {0, 1, 2} he₂ (by simp) (by simp) (by decide))
  have hv0 : (0 : Fin 3) ∈ V(H) := Set.mem_univ 0
  exact ⟨H, ⟨c, by simp [c, hneE]⟩, ⟨Walk.nil hv0, by simp⟩⟩

/-- `[Nontrivial]` positive and negative witnesses on `Fin 3` for `Hypergraph.IsBergePathFree`:
the `2`-edge connected hypergraph `{{0, 1}, {1, 2}}` on `Fin 3` is Berge `P_3`-free (since its
order is `3`) but not Berge `P_2`-free. -/
theorem exists_isBergePathFree_and_not_isBergePathFree_fin_three :
    ∃ H : Hypergraph (Fin 3),
      E(H).Nonempty ∧ H.IsBergePathFree 3 ∧ ¬ H.IsBergePathFree 2 := by
  refine ⟨pathTwoFinThree, ⟨{0, 1}, Or.inl rfl⟩, ?_, ?_⟩
  · intro _ _ _ _ w hw
    have hle := hw.length_add_one_le_order (Set.toFinite _)
    have hord : pathTwoFinThree.order = 3 := by simp [order_def, pathTwoFinThree]
    omega
  · rw [isBergePathFree_iff_not_exists_length_eq, not_not]
    obtain ⟨p, hp, hlen⟩ := exists_path_len_two_pathTwoFinThree
    exact ⟨0, 2, p, hp, hlen⟩

end NonVacuityWitnesses

end Hypergraph
