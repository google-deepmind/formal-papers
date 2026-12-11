module

public import PaperLib.Combinatorics.Hypergraph.Cut
public import PaperLib.Combinatorics.Graph.Eulerian

/-!
# Eulerian and Quasi-Eulerian Multi-Hypergraphs, Levi Subgraphs, and Cut Bridges

This module develops walks, trails, closed trails, Euler tours, Euler families, and the properties
`MultiHypergraph.IsEulerian` and `MultiHypergraph.IsQuasiEulerian` on edge-indexed finite
multi-hypergraphs `MultiHypergraph V E`, together with cut edges (`MultiHypergraph.IsCutEdge`),
vertex deletion (`MultiHypergraph.deleteVert`), cut vertices (`MultiHypergraph.IsCutVertex`),
`ℓ`-covering `k`-hypergraphs (`MultiHypergraph.IsLCovering`), and the conditional covering-tour
hypothesis `MultiHypergraph.CoveringHypergraphsEulerianHypothesis`. We prove the Levi incidence
reachability and cut-edge bridges and the Bahmanian--Šajna incidence-graph characterizations of
quasi-Eulerian and Eulerian multi-hypergraphs.

## Main declarations

- `MultiHypergraph.Walk`, `MultiHypergraph.Walk.length`, `MultiHypergraph.Walk.edges`,
  `MultiHypergraph.Walk.anchors`, `MultiHypergraph.Walk.append`, `MultiHypergraph.Walk.reverse`,
  `MultiHypergraph.Walk.ofIncSubset`, `MultiHypergraph.Walk.mapSubhypergraph`,
  `MultiHypergraph.Walk.map`, `MultiHypergraph.vertReachable_iff_nonempty_walk`.
- `MultiHypergraph.Walk.IsTrail`, `MultiHypergraph.Walk.IsClosed`,
  `MultiHypergraph.Walk.IsClosedTrail`, `MultiHypergraph.Walk.IsEulerTour`,
  `MultiHypergraph.AdmitsEulerTour`, `MultiHypergraph.IsEulerian`,
  `MultiHypergraph.IsEulerFamily`, `MultiHypergraph.AdmitsEulerFamily`,
  `MultiHypergraph.IsQuasiEulerian`.
- `MultiHypergraph.IsCutEdge`, `MultiHypergraph.isCutEdge_iff_exists_not_vertReachable`,
  `MultiHypergraph.deleteVert`, `MultiHypergraph.IsCutVertex`, `MultiHypergraph.IsLCovering`,
  `MultiHypergraph.CoveringHypergraphsEulerianHypothesis`.
- `MultiHypergraph.vertReachable_iff_leviGraph_reachable`, `MultiHypergraph.leviKeepSet`,
  `MultiHypergraph.leviGraphInduceKeepSetIso`,
  `MultiHypergraph.vertReachable_deleteEdges_iff_leviGraph_induce_reachable`,
  `MultiHypergraph.leviGraph_induce_reachable_of_not_isCutEdge`.
- `MultiHypergraph.IsQuasiEulerianLeviSubgraph`, `MultiHypergraph.IsEulerianLeviSubgraph`,
  `MultiHypergraph.leviSubgraph_atMostOneNontrivialComponent_iff_reachable`,
  `MultiHypergraph.isQuasiEulerian_iff_exists_leviGraph_le`,
  `MultiHypergraph.isEulerian_iff_exists_leviGraph_le`,
  `MultiHypergraph.isEulerian_iff_exists_leviGraph_le_reachable`.
- `MultiHypergraph.eulerianTwoEdgeWitness`, `MultiHypergraph.coveringThreeEdgeWitness`,
  `MultiHypergraph.singleEdgeWitness`.
-/

public section

open scoped Finset Graph

universe u v

namespace MultiHypergraph

/-! ### Walks, trails, Euler tours, Euler families, and quasi-Eulerian hypergraphs -/

section WalksAndEuler

variable {V : Type u} {E : Type v}

/-- A *walk* from `u` to `v` in `H : MultiHypergraph V E` is a finite alternating sequence
`v₀ e₁ v₁ … eₖ vₖ` (`k ≥ 0`) with `v₀ = u`, `vₖ = v`, `vᵢ ∈ H.verts`, `eᵢ ∈ H.edges`,
`vᵢ₋₁ ∈ H.inc eᵢ`, `vᵢ ∈ H.inc eᵢ`, and `vᵢ₋₁ ≠ vᵢ` at each step. -/
inductive Walk (H : MultiHypergraph V E) : V → V → Type (max u v)
  | /-- The trivial zero-step walk at a vertex `v ∈ H.verts`. -/
    nil {v : V} (hv : v ∈ H.verts) : H.Walk v v
  | /-- Prepend a step along `e ∈ H.edges` between distinct incident vertices `u ≠ w`. -/
    cons {u w v : V} (e : E) (he : e ∈ H.edges) (hu : u ∈ H.inc e) (hw : w ∈ H.inc e)
      (hne : u ≠ w) (rest : H.Walk w v) : H.Walk u v

namespace Walk

section BasicWalk

variable {H : MultiHypergraph V E}

/-- The number of hyperedge steps in a walk `W`. -/
def length {u v : V} : H.Walk u v → ℕ
  | .nil _ => 0
  | .cons _ _ _ _ _ rest => rest.length + 1

@[simp, grind =] theorem length_nil {v : V} (hv : v ∈ H.verts) :
    (Walk.nil hv : H.Walk v v).length = 0 := (rfl)
@[simp, grind =] theorem length_cons {u w v : V} (e : E) (he : e ∈ H.edges) (hu : u ∈ H.inc e)
    (hw : w ∈ H.inc e) (hne : u ≠ w) (rest : H.Walk w v) :
    (Walk.cons e he hu hw hne rest).length = rest.length + 1 := (rfl)

/-- The ordered list of hyperedge indices traversed by `W`. -/
def edges {u v : V} : H.Walk u v → List E
  | .nil _ => []
  | .cons e _ _ _ _ rest => e :: rest.edges

@[simp, grind =] theorem edges_nil {v : V} (hv : v ∈ H.verts) :
    (Walk.nil hv : H.Walk v v).edges = [] := (rfl)
@[simp, grind =] theorem edges_cons {u w v : V} (e : E) (he : e ∈ H.edges) (hu : u ∈ H.inc e)
    (hw : w ∈ H.inc e) (hne : u ≠ w) (rest : H.Walk w v) :
    (Walk.cons e he hu hw hne rest).edges = e :: rest.edges := (rfl)
/-- The edge list of `W` has length `W.length`. -/
@[simp, grind =] theorem length_edges {u v : V} (W : H.Walk u v) : W.edges.length = W.length := by
  induction W <;> simp [*]

/-- The ordered list `[v₀, v₁, …, vₖ]` of *anchors* visited by `W`. -/
def anchors {u v : V} : H.Walk u v → List V
  | .nil (v := v) _ => [v]
  | .cons (u := u) _ _ _ _ _ rest => u :: rest.anchors

@[simp, grind =] theorem anchors_nil {v : V} (hv : v ∈ H.verts) :
    (Walk.nil hv : H.Walk v v).anchors = [v] := (rfl)
@[simp, grind =] theorem anchors_cons {u w v : V} (e : E) (he : e ∈ H.edges) (hu : u ∈ H.inc e)
    (hw : w ∈ H.inc e) (hne : u ≠ w) (rest : H.Walk w v) :
    (Walk.cons e he hu hw hne rest).anchors = u :: rest.anchors := (rfl)
/-- The anchor list of `W` has length `W.length + 1`. -/
@[simp, grind =] theorem length_anchors {u v : V} (W : H.Walk u v) :
    W.anchors.length = W.length + 1 := by induction W <;> simp [*]

/-- The starting vertex of `W` belongs to `H.verts`. -/
theorem start_mem_verts {u v : V} (W : H.Walk u v) : u ∈ H.verts := by
  cases W with | nil hv => exact hv | cons _ he hu _ _ _ => exact H.inc_subset_verts he hu
/-- The ending vertex of `W` belongs to `H.verts`. -/
theorem end_mem_verts {u v : V} (W : H.Walk u v) : v ∈ H.verts := by
  induction W with | nil hv => exact hv | cons _ _ _ _ _ _ ih => exact ih
/-- The starting vertex of `W` belongs to `W.anchors`. -/
theorem start_mem_anchors {u v : V} (W : H.Walk u v) : u ∈ W.anchors := by cases W <;> simp
/-- The ending vertex of `W` belongs to `W.anchors`. -/
theorem end_mem_anchors {u v : V} (W : H.Walk u v) : v ∈ W.anchors := by
  induction W with | nil => simp | cons _ _ _ _ _ _ ih => exact List.mem_cons_of_mem _ ih

/-- Every anchor of `W` belongs to `H.verts`. -/
theorem mem_verts_of_mem_anchors {u v x : V} (W : H.Walk u v) (hx : x ∈ W.anchors) :
    x ∈ H.verts := by
  induction W with
  | nil hv => simp only [anchors_nil, List.mem_singleton] at hx; exact hx ▸ hv
  | cons _ he hu _ _ _ ih =>
    exact (List.mem_cons.mp hx).elim (fun h ↦ h ▸ H.inc_subset_verts he hu) ih

/-- Every hyperedge traversed by `W` belongs to `H.edges`. -/
theorem mem_edges_of_mem_edges {u v : V} {e : E} (W : H.Walk u v) (he : e ∈ W.edges) :
    e ∈ H.edges := by
  induction W with
  | nil => simp at he
  | cons _ he₀ _ _ _ _ ih => exact (List.mem_cons.mp he).elim (fun h ↦ h ▸ he₀) ih

/-- A walk of length `0` has equal start and end vertices. -/
theorem eq_of_length_eq_zero {u v : V} {W : H.Walk u v} (h0 : W.length = 0) : u = v := by
  cases W with | nil => rfl | cons => simp at h0

/-- Because consecutive anchors in a hypergraph walk are distinct, no walk `W : H.Walk u u` has
length `1`. -/
theorem length_ne_one_of_eq {u : V} (W : H.Walk u u) : W.length ≠ 1 := fun h1 ↦ by
  cases W with
  | nil => simp at h1
  | cons _ _ _ _ hne _ =>
    rw [length_cons, Nat.add_eq_right] at h1; exact hne (eq_of_length_eq_zero h1).symm

/-- For a walk `W : H.Walk u u` with equal endpoints, `2 ≤ W.length` iff `0 < W.length`. -/
theorem two_le_length_iff_length_pos {u : V} (W : H.Walk u u) :
    2 ≤ W.length ↔ 0 < W.length := by have := W.length_ne_one_of_eq; omega

/-- Concatenate two compatible walks `W₁ : H.Walk u w` and `W₂ : H.Walk w v`. -/
def append {u w v : V} : H.Walk u w → H.Walk w v → H.Walk u v
  | .nil _, W₂ => W₂
  | .cons e he hu hx hne rest, W₂ => .cons e he hu hx hne (rest.append W₂)

@[simp, grind =] theorem nil_append {u v : V} (hu : u ∈ H.verts) (W : H.Walk u v) :
    (Walk.nil hu).append W = W := (rfl)
@[simp, grind =] theorem cons_append {u x w v : V} (e : E) (he : e ∈ H.edges) (hu : u ∈ H.inc e)
    (hx : x ∈ H.inc e) (hne : u ≠ x) (W₁ : H.Walk x w) (W₂ : H.Walk w v) :
    (Walk.cons e he hu hx hne W₁).append W₂ = .cons e he hu hx hne (W₁.append W₂) := (rfl)
@[simp] theorem append_nil {u v : V} (W : H.Walk u v) (hv : v ∈ H.verts) :
    W.append (.nil hv) = W := by induction W <;> simp [*]
@[simp, grind =] theorem length_append {u w v : V} (W₁ : H.Walk u w) (W₂ : H.Walk w v) :
    (W₁.append W₂).length = W₁.length + W₂.length := by
  induction W₁ with | nil => simp | cons _ _ _ _ _ _ ih => simp [ih, Nat.add_right_comm]
@[simp, grind =] theorem edges_append {u w v : V} (W₁ : H.Walk u w) (W₂ : H.Walk w v) :
    (W₁.append W₂).edges = W₁.edges ++ W₂.edges := by induction W₁ <;> simp [*]

/-- Reverse a walk `W : H.Walk u v` to obtain `H.Walk v u`. -/
def reverse {u v : V} : H.Walk u v → H.Walk v u
  | .nil hv => .nil hv
  | .cons e he hu hw hne rest =>
    rest.reverse.append (.cons e he hw hu hne.symm (.nil (H.inc_subset_verts he hu)))

@[simp, grind =] theorem reverse_nil {v : V} (hv : v ∈ H.verts) :
    (Walk.nil hv : H.Walk v v).reverse = .nil hv := (rfl)
theorem reverse_cons {u w v : V} (e : E) (he : e ∈ H.edges) (hu : u ∈ H.inc e) (hw : w ∈ H.inc e)
    (hne : u ≠ w) (rest : H.Walk w v) : (Walk.cons e he hu hw hne rest).reverse =
      rest.reverse.append (.cons e he hw hu hne.symm (.nil (H.inc_subset_verts he hu))) := (rfl)
@[simp, grind =] theorem length_reverse {u v : V} (W : H.Walk u v) :
    W.reverse.length = W.length := by
  induction W with | nil => rfl | cons _ _ _ _ _ _ ih => simp [reverse, ih]
@[simp, grind =] theorem edges_reverse {u v : V} (W : H.Walk u v) :
    W.reverse.edges = W.edges.reverse := by
  induction W with | nil => rfl | cons _ _ _ _ _ _ ih => simp [reverse, ih]

/-- Every hypergraph walk `W : H.Walk u v` witnesses `H.VertReachable u v`. -/
theorem vertReachable {u v : V} (W : H.Walk u v) : H.VertReachable u v := by
  induction W with
  | nil hv => exact VertReachable.refl hv
  | cons _ he hu hw _ _ ih => exact (VertReachable.of_mem_inc he hu hw).trans ih

/-- A walk `W` is a *trail* if all hyperedge indices in `W.edges` are pairwise distinct. -/
def IsTrail {u v : V} (W : H.Walk u v) : Prop := W.edges.Nodup
theorem isTrail_def {u v : V} (W : H.Walk u v) : W.IsTrail ↔ W.edges.Nodup := Iff.rfl
@[simp, grind =] theorem isTrail_iff {u v : V} {W : H.Walk u v} :
    W.IsTrail ↔ W.edges.Nodup := Iff.rfl

/-- The length of any trail in `H` is bounded above by `#H.edges`. -/
theorem IsTrail.length_le_card_edges {u v : V} {W : H.Walk u v} (hW : W.IsTrail) :
    W.length ≤ #H.edges := by
  classical
  have hsub : W.edges.toFinset ⊆ H.edges :=
    fun _ he ↦ W.mem_edges_of_mem_edges (List.mem_toFinset.mp he)
  have hcard : #W.edges.toFinset = W.length := by
    rw [List.card_toFinset, List.dedup_eq_self.mpr (W.isTrail_def.mp hW), W.length_edges]
  exact hcard ▸ Finset.card_le_card hsub

/-- A walk `W : H.Walk u v` is *closed* if `u = v` and `2 ≤ W.length`. -/
def IsClosed {u v : V} (W : H.Walk u v) : Prop := u = v ∧ 2 ≤ W.length
theorem isClosed_def {u v : V} (W : H.Walk u v) : W.IsClosed ↔ u = v ∧ 2 ≤ W.length := Iff.rfl
@[simp, grind =] theorem isClosed_iff {u v : V} {W : H.Walk u v} :
    W.IsClosed ↔ u = v ∧ 2 ≤ W.length := Iff.rfl

/-- A walk `W : H.Walk u u` is a *closed trail* if it is a trail of length at least `2`. -/
def IsClosedTrail {u : V} (W : H.Walk u u) : Prop := W.IsTrail ∧ 2 ≤ W.length
theorem isClosedTrail_def {u : V} (W : H.Walk u u) :
    W.IsClosedTrail ↔ W.IsTrail ∧ 2 ≤ W.length := Iff.rfl
@[simp, grind =] theorem isClosedTrail_iff {u : V} {W : H.Walk u u} :
    W.IsClosedTrail ↔ W.IsTrail ∧ 2 ≤ W.length := Iff.rfl

/-- A walk `W : H.Walk u u` is an *Euler tour* of `H` if it is a closed trail traversing every
hyperedge of `H`. -/
def IsEulerTour {u : V} (W : H.Walk u u) : Prop := W.IsClosedTrail ∧ ∀ e ∈ H.edges, e ∈ W.edges
theorem isEulerTour_def {u : V} (W : H.Walk u u) :
    W.IsEulerTour ↔ W.IsClosedTrail ∧ ∀ e ∈ H.edges, e ∈ W.edges := Iff.rfl
@[simp, grind =] theorem isEulerTour_iff {u : V} {W : H.Walk u u} :
    W.IsEulerTour ↔ W.IsClosedTrail ∧ ∀ e ∈ H.edges, e ∈ W.edges := Iff.rfl

/-- An Euler tour of `H` has length equal to `#H.edges`. -/
theorem IsEulerTour.length_eq_card_edges {u : V} {W : H.Walk u u} (hW : W.IsEulerTour) :
    W.length = #H.edges := by
  classical
  have heq : W.edges.toFinset = H.edges := Finset.Subset.antisymm
    (fun _ he ↦ W.mem_edges_of_mem_edges (List.mem_toFinset.mp he))
    (fun e he ↦ List.mem_toFinset.mpr (hW.2 e he))
  rw [← heq, List.card_toFinset, List.dedup_eq_self.mpr hW.1.1, W.length_edges]

/-- Any hypergraph admitting an Euler tour has at least `2` hyperedges. -/
theorem IsEulerTour.two_le_card_edges {u : V} {W : H.Walk u u} (hW : W.IsEulerTour) :
    2 ≤ #H.edges := hW.length_eq_card_edges ▸ hW.1.2

end BasicWalk

section WalkOfIncSubset

variable {H' H : MultiHypergraph V E} (hv : H'.verts ⊆ H.verts) (he : H'.edges ⊆ H.edges)
  (hinc : ∀ ⦃e⦄, e ∈ H'.edges → H'.inc e ⊆ H.inc e)

/-- Lift a walk from `H'` to `H` along vertex, edge, and incidence inclusions. -/
def ofIncSubset {u v : V} : H'.Walk u v → H.Walk u v
  | .nil h => .nil (hv h)
  | .cons e he₀ hu hw hne rest =>
    .cons e (he he₀) (hinc he₀ hu) (hinc he₀ hw) hne (rest.ofIncSubset)

@[simp] theorem ofIncSubset_nil {v : V} (h : v ∈ H'.verts) :
    (Walk.nil h).ofIncSubset hv he hinc = .nil (hv h) := (rfl)
@[simp] theorem ofIncSubset_cons {u w v : V} (e : E) (he₀ : e ∈ H'.edges) (hu : u ∈ H'.inc e)
    (hw : w ∈ H'.inc e) (hne : u ≠ w) (rest : H'.Walk w v) :
    (Walk.cons e he₀ hu hw hne rest).ofIncSubset hv he hinc =
      .cons e (he he₀) (hinc he₀ hu) (hinc he₀ hw) hne (rest.ofIncSubset hv he hinc) := (rfl)
@[simp, grind =] theorem length_ofIncSubset {u v : V} (W : H'.Walk u v) :
    (W.ofIncSubset hv he hinc).length = W.length := by induction W <;> simp [*]
@[simp, grind =] theorem edges_ofIncSubset {u v : V} (W : H'.Walk u v) :
    (W.ofIncSubset hv he hinc).edges = W.edges := by induction W <;> simp [*]
@[simp, grind =] theorem anchors_ofIncSubset {u v : V} (W : H'.Walk u v) :
    (W.ofIncSubset hv he hinc).anchors = W.anchors := by induction W <;> simp [*]

end WalkOfIncSubset

section WalkMapSubhypergraph

variable {H' H : MultiHypergraph V E} (hsub : H'.IsSubhypergraph H)

/-- Map a walk along a subhypergraph inclusion `H'.IsSubhypergraph H`. -/
def mapSubhypergraph {u v : V} (W : H'.Walk u v) : H.Walk u v :=
  W.ofIncSubset hsub.1 hsub.2.1 fun _ he ↦ (hsub.2.2 he).subset

theorem mapSubhypergraph_def {u v : V} (W : H'.Walk u v) :
    W.mapSubhypergraph hsub = W.ofIncSubset hsub.1 hsub.2.1 fun _ he ↦ (hsub.2.2 he).subset := (rfl)
@[simp, grind =] theorem length_mapSubhypergraph {u v : V} (W : H'.Walk u v) :
    (W.mapSubhypergraph hsub).length = W.length := W.length_ofIncSubset _ _ _
@[simp, grind =] theorem edges_mapSubhypergraph {u v : V} (W : H'.Walk u v) :
    (W.mapSubhypergraph hsub).edges = W.edges := W.edges_ofIncSubset _ _ _
@[simp, grind =] theorem anchors_mapSubhypergraph {u v : V} (W : H'.Walk u v) :
    (W.mapSubhypergraph hsub).anchors = W.anchors := W.anchors_ofIncSubset _ _ _

end WalkMapSubhypergraph

section WalkMap

variable {V' E' : Type*} {H : MultiHypergraph V E} {H' : MultiHypergraph V' E'}
  (fv : V → V') (fe : E → E') (hv : ∀ ⦃x⦄, x ∈ H.verts → fv x ∈ H'.verts)
  (he : ∀ ⦃e⦄, e ∈ H.edges → fe e ∈ H'.edges)
  (hinc : ∀ ⦃e⦄, e ∈ H.edges → ∀ ⦃x⦄, x ∈ H.inc e → fv x ∈ H'.inc (fe e))
  (hinj : ∀ ⦃e⦄, e ∈ H.edges → Set.InjOn fv (H.inc e))

/-- Transport a walk across incidence-preserving maps injective on each hyperedge. -/
def map {u v : V} : H.Walk u v → H'.Walk (fv u) (fv v)
  | .nil h => .nil (hv h)
  | .cons e he₀ hu hw hne rest =>
    .cons (fe e) (he he₀) (hinc he₀ hu) (hinc he₀ hw) (fun hfv ↦ hne (hinj he₀ hu hw hfv)) rest.map

@[simp] theorem map_nil {v : V} (h : v ∈ H.verts) :
    (Walk.nil h).map fv fe hv he hinc hinj = .nil (hv h) := (rfl)
@[simp] theorem map_cons {u w v : V} (e : E) (he₀ : e ∈ H.edges) (hu : u ∈ H.inc e)
    (hw : w ∈ H.inc e) (hne : u ≠ w) (rest : H.Walk w v) :
    (Walk.cons e he₀ hu hw hne rest).map fv fe hv he hinc hinj =
      .cons (fe e) (he he₀) (hinc he₀ hu) (hinc he₀ hw) (fun hfv ↦ hne (hinj he₀ hu hw hfv))
        (rest.map fv fe hv he hinc hinj) := (rfl)
@[simp, grind =] theorem length_map {u v : V} (W : H.Walk u v) :
    (W.map fv fe hv he hinc hinj).length = W.length := by induction W <;> simp [*]
@[simp, grind =] theorem edges_map {u v : V} (W : H.Walk u v) :
    (W.map fv fe hv he hinc hinj).edges = W.edges.map fe := by induction W <;> simp [*]
@[simp, grind =] theorem anchors_map {u v : V} (W : H.Walk u v) :
    (W.map fv fe hv he hinc hinj).anchors = W.anchors.map fv := by induction W <;> simp [*]

end WalkMap

end Walk

/-- Two vertices `u, v` satisfy `H.VertReachable u v` if and only if `H.Walk u v` is nonempty. -/
theorem vertReachable_iff_nonempty_walk {H : MultiHypergraph V E} {u v : V} :
    H.VertReachable u v ↔ Nonempty (H.Walk u v) := by
  refine ⟨?_, fun ⟨W⟩ ↦ W.vertReachable⟩
  intro h; obtain ⟨hu, hv, hrel⟩ := (H.vertReachable_def u v).mp h; clear hv h
  induction hrel with
  | refl => exact ⟨.nil hu⟩
  | @tail x y _ hadj ih =>
    obtain ⟨W₁⟩ := ih
    by_cases hxy : x = y
    · exact hxy ▸ ⟨W₁⟩
    · obtain ⟨e, he, hx, hy⟩ := (H.adj_def x y).mp hadj
      exact ⟨W₁.append (.cons e he hx hy hxy (.nil (H.inc_subset_verts he hy)))⟩

/-- `H` *admits an Euler tour* if some vertex `u` is the basepoint of an Euler tour in `H`. -/
def AdmitsEulerTour (H : MultiHypergraph V E) : Prop := ∃ (u : V) (W : H.Walk u u), W.IsEulerTour
theorem admitsEulerTour_def (H : MultiHypergraph V E) :
    H.AdmitsEulerTour ↔ ∃ (u : V) (W : H.Walk u u), W.IsEulerTour := Iff.rfl
@[simp, grind =] theorem admitsEulerTour_iff {H : MultiHypergraph V E} :
    H.AdmitsEulerTour ↔ ∃ (u : V) (W : H.Walk u u), W.IsEulerTour := Iff.rfl

/-- Any multi-hypergraph admitting an Euler tour has `2 ≤ #H.edges`. -/
theorem AdmitsEulerTour.two_le_card_edges {H : MultiHypergraph V E} (h : H.AdmitsEulerTour) :
    2 ≤ #H.edges := let ⟨_, _, hW⟩ := h; hW.two_le_card_edges

/-- A multi-hypergraph `H` is *Eulerian* if `H.edges = ∅` or `H` admits an Euler tour. -/
def IsEulerian (H : MultiHypergraph V E) : Prop := H.edges = ∅ ∨ H.AdmitsEulerTour
theorem isEulerian_def (H : MultiHypergraph V E) :
    H.IsEulerian ↔ H.edges = ∅ ∨ H.AdmitsEulerTour := Iff.rfl
@[simp, grind =] theorem isEulerian_iff {H : MultiHypergraph V E} :
    H.IsEulerian ↔ H.edges = ∅ ∨ H.AdmitsEulerTour := Iff.rfl

/-- On a hypergraph with nonempty edge set, `IsEulerian` coincides with `AdmitsEulerTour`. -/
theorem isEulerian_iff_admitsEulerTour_of_edges_nonempty {H : MultiHypergraph V E}
    (hne : H.edges.Nonempty) : H.IsEulerian ↔ H.AdmitsEulerTour :=
  ⟨fun h ↦ h.resolve_left hne.ne_empty, Or.inr⟩

/-- A finite family `F` of closed walks in `H` is an *Euler family* if every `F i` is a closed
trail, the trails are pairwise anchor-disjoint and pairwise edge-disjoint, and together they
traverse every hyperedge of `H`. -/
def IsEulerFamily (H : MultiHypergraph V E) {m : ℕ} {u : Fin m → V}
    (F : ∀ i : Fin m, H.Walk (u i) (u i)) : Prop :=
  (∀ i, (F i).IsClosedTrail) ∧ Pairwise (fun i j ↦ List.Disjoint (F i).anchors (F j).anchors) ∧
    Pairwise (fun i j ↦ List.Disjoint (F i).edges (F j).edges) ∧ ∀ e ∈ H.edges, ∃ i, e ∈ (F i).edges
theorem isEulerFamily_def (H : MultiHypergraph V E) {m : ℕ} {u : Fin m → V}
    (F : ∀ i : Fin m, H.Walk (u i) (u i)) : H.IsEulerFamily F ↔
      (∀ i, (F i).IsClosedTrail) ∧ Pairwise (fun i j ↦ List.Disjoint (F i).anchors (F j).anchors) ∧
        Pairwise (fun i j ↦ List.Disjoint (F i).edges (F j).edges) ∧
        ∀ e ∈ H.edges, ∃ i, e ∈ (F i).edges := Iff.rfl
@[simp, grind =] theorem isEulerFamily_iff {H : MultiHypergraph V E} {m : ℕ} {u : Fin m → V}
    {F : ∀ i : Fin m, H.Walk (u i) (u i)} : H.IsEulerFamily F ↔
      (∀ i, (F i).IsClosedTrail) ∧ Pairwise (fun i j ↦ List.Disjoint (F i).anchors (F j).anchors) ∧
        Pairwise (fun i j ↦ List.Disjoint (F i).edges (F j).edges) ∧
        ∀ e ∈ H.edges, ∃ i, e ∈ (F i).edges := Iff.rfl

/-- `H` *admits an Euler family* if there exists a finite indexed Euler family in `H`. -/
def AdmitsEulerFamily (H : MultiHypergraph V E) : Prop :=
  ∃ (m : ℕ) (u : Fin m → V) (F : ∀ i : Fin m, H.Walk (u i) (u i)), H.IsEulerFamily F
theorem admitsEulerFamily_def (H : MultiHypergraph V E) : H.AdmitsEulerFamily ↔
    ∃ (m : ℕ) (u : Fin m → V) (F : ∀ i : Fin m, H.Walk (u i) (u i)), H.IsEulerFamily F := Iff.rfl
@[simp, grind =] theorem admitsEulerFamily_iff {H : MultiHypergraph V E} : H.AdmitsEulerFamily ↔
    ∃ (m : ℕ) (u : Fin m → V) (F : ∀ i : Fin m, H.Walk (u i) (u i)), H.IsEulerFamily F := Iff.rfl

/-- A multi-hypergraph `H` is *quasi-Eulerian* if `H.edges = ∅` or `H` admits an Euler family. -/
def IsQuasiEulerian (H : MultiHypergraph V E) : Prop := H.edges = ∅ ∨ H.AdmitsEulerFamily
theorem isQuasiEulerian_def (H : MultiHypergraph V E) :
    H.IsQuasiEulerian ↔ H.edges = ∅ ∨ H.AdmitsEulerFamily := Iff.rfl
@[simp, grind =] theorem isQuasiEulerian_iff {H : MultiHypergraph V E} :
    H.IsQuasiEulerian ↔ H.edges = ∅ ∨ H.AdmitsEulerFamily := Iff.rfl

/-- `H.IsQuasiEulerian` holds iff `H.AdmitsEulerFamily` (`m = 0` covers `H.edges = ∅`). -/
theorem isQuasiEulerian_iff_admitsEulerFamily {H : MultiHypergraph V E} :
    H.IsQuasiEulerian ↔ H.AdmitsEulerFamily :=
  ⟨fun h ↦ h.elim (fun he ↦ ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
    fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
    fun e hmem ↦ False.elim (Finset.notMem_empty e (he ▸ hmem))⟩) id, Or.inr⟩

/-- Every Euler tour defines a `1`-component Euler family. -/
theorem Walk.IsEulerTour.isEulerFamily_singleton {H : MultiHypergraph V E} {u : V}
    {W : H.Walk u u} (hW : W.IsEulerTour) :
    H.IsEulerFamily (m := 1) (u := fun _ ↦ u) (fun _ ↦ W) :=
  ⟨fun _ ↦ hW.1, fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij, fun e he ↦ ⟨0, hW.2 e he⟩⟩
/-- Every hypergraph admitting an Euler tour admits an Euler family. -/
theorem AdmitsEulerTour.admitsEulerFamily {H : MultiHypergraph V E} (h : H.AdmitsEulerTour) :
    H.AdmitsEulerFamily :=
  let ⟨u, W, hW⟩ := h; ⟨1, fun _ ↦ u, fun _ ↦ W, hW.isEulerFamily_singleton⟩
/-- Every Eulerian multi-hypergraph is quasi-Eulerian. -/
theorem IsEulerian.isQuasiEulerian {H : MultiHypergraph V E} (h : H.IsEulerian) :
    H.IsQuasiEulerian := h.elim Or.inl fun hT ↦ Or.inr hT.admitsEulerFamily

/-- Lift an Euler tour along vertex/incidence inclusion when the edge-index set is preserved. -/
theorem AdmitsEulerTour.of_inc_subset {H' H : MultiHypergraph V E} (hv : H'.verts ⊆ H.verts)
    (he : H'.edges = H.edges) (hinc : ∀ ⦃e⦄, e ∈ H'.edges → H'.inc e ⊆ H.inc e)
    (h : H'.AdmitsEulerTour) : H.AdmitsEulerTour := by
  obtain ⟨u, W, hW⟩ := h
  refine ⟨u, W.ofIncSubset hv he.subset hinc, ⟨by simpa using hW.1.1, by simpa using hW.1.2⟩, ?_⟩
  intro e heH; simpa using hW.2 e (he.symm ▸ heH)
/-- Lift an Euler family along vertex/incidence inclusion when the edge-index set is preserved. -/
theorem AdmitsEulerFamily.of_inc_subset {H' H : MultiHypergraph V E} (hv : H'.verts ⊆ H.verts)
    (he : H'.edges = H.edges) (hinc : ∀ ⦃e⦄, e ∈ H'.edges → H'.inc e ⊆ H.inc e)
    (h : H'.AdmitsEulerFamily) : H.AdmitsEulerFamily := by
  obtain ⟨m, u, F, htr, hanc, hedg, hcov⟩ := h
  refine ⟨m, u, fun i ↦ (F i).ofIncSubset hv he.subset hinc,
    fun i ↦ ⟨by simpa using (htr i).1, by simpa using (htr i).2⟩,
    fun i j hij ↦ by simpa using hanc hij, fun i j hij ↦ by simpa using hedg hij, fun e heH ↦ ?_⟩
  obtain ⟨i, hi⟩ := hcov e (he.symm ▸ heH); exact ⟨i, by simpa using hi⟩
/-- Lift `IsEulerian` along vertex/incidence inclusion when the edge-index set is preserved. -/
theorem IsEulerian.of_inc_subset {H' H : MultiHypergraph V E} (hv : H'.verts ⊆ H.verts)
    (he : H'.edges = H.edges) (hinc : ∀ ⦃e⦄, e ∈ H'.edges → H'.inc e ⊆ H.inc e)
    (h : H'.IsEulerian) : H.IsEulerian :=
  h.elim (fun h0 ↦ Or.inl (he ▸ h0)) fun hT ↦ Or.inr (hT.of_inc_subset hv he hinc)
/-- Lift `IsQuasiEulerian` along vertex/incidence inclusion when the edge-index set is preserved. -/
theorem IsQuasiEulerian.of_inc_subset {H' H : MultiHypergraph V E} (hv : H'.verts ⊆ H.verts)
    (he : H'.edges = H.edges) (hinc : ∀ ⦃e⦄, e ∈ H'.edges → H'.inc e ⊆ H.inc e)
    (h : H'.IsQuasiEulerian) : H.IsQuasiEulerian :=
  h.elim (fun h0 ↦ Or.inl (he ▸ h0)) fun hF ↦ Or.inr (hF.of_inc_subset hv he hinc)

/-- No multi-hypergraph with `#H.edges = 1` admits an Euler family. -/
theorem not_admitsEulerFamily_of_card_edges_eq_one {H : MultiHypergraph V E}
    (h1 : #H.edges = 1) : ¬ H.AdmitsEulerFamily := by
  rintro ⟨_, _, F, htr, _, _, hcov⟩; obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
  obtain ⟨i, _⟩ := hcov e (he ▸ Finset.mem_singleton_self e)
  have := (htr i).1.length_le_card_edges; have := (htr i).2; omega
/-- No multi-hypergraph with `#H.edges = 1` is quasi-Eulerian. -/
theorem not_isQuasiEulerian_of_card_edges_eq_one {H : MultiHypergraph V E}
    (h1 : #H.edges = 1) : ¬ H.IsQuasiEulerian :=
  fun h ↦ not_admitsEulerFamily_of_card_edges_eq_one h1 (isQuasiEulerian_iff_admitsEulerFamily.mp h)
/-- No multi-hypergraph with `#H.edges = 1` admits an Euler tour. -/
theorem not_admitsEulerTour_of_card_edges_eq_one {H : MultiHypergraph V E}
    (h1 : #H.edges = 1) : ¬ H.AdmitsEulerTour :=
  fun h ↦ not_admitsEulerFamily_of_card_edges_eq_one h1 h.admitsEulerFamily
/-- No multi-hypergraph with `#H.edges = 1` is Eulerian. -/
theorem not_isEulerian_of_card_edges_eq_one {H : MultiHypergraph V E}
    (h1 : #H.edges = 1) : ¬ H.IsEulerian :=
  fun h ↦ not_isQuasiEulerian_of_card_edges_eq_one h1 h.isQuasiEulerian

end WalksAndEuler

/-! ### Cut edges, vertex deletion, cut vertices, and `ℓ`-covering `k`-hypergraphs -/

section CutsAndCovering

variable {V : Type u} {E : Type v}

private noncomputable def liftComponent (H : MultiHypergraph V E) (C : Finset V) : Finset V :=
  if h : C.Nonempty then H.componentOf h.choose else ∅

private lemma liftComponent_deleteEdges_componentOf (H : MultiHypergraph V E) (F : Finset E)
    {w : V} (hw : w ∈ H.verts) :
    liftComponent H ((H.deleteEdges F).componentOf w) = H.componentOf w := by
  have hne : ((H.deleteEdges F).componentOf w).Nonempty :=
    ⟨w, (H.deleteEdges F).mem_componentOf_self hw⟩
  simp only [liftComponent, hne, ↓reduceDIte]
  have hr := ((H.deleteEdges F).mem_componentOf_iff.mp hne.choose_spec).of_isSubhypergraph
    (H.isSubhypergraph_deleteEdges F)
  exact (H.componentOf_eq_componentOf_iff hr.2.1).mpr hr.symm

private lemma image_liftComponent_deleteEdges [DecidableEq V] (H : MultiHypergraph V E)
    (F : Finset E) : (H.deleteEdges F).components.image (liftComponent H) = H.components := by
  ext D; simp only [Finset.mem_image, mem_components_iff, deleteEdges_verts]
  refine ⟨?_, fun ⟨w, hw, hwD⟩ ↦ ⟨(H.deleteEdges F).componentOf w, ⟨w, hw, rfl⟩,
    (liftComponent_deleteEdges_componentOf H F hw).trans hwD⟩⟩
  rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, (liftComponent_deleteEdges_componentOf H F hw).symm⟩

/-- Deleting a set of hyperedges never decreases the number of connected components. -/
theorem componentCount_le_deleteEdges (H : MultiHypergraph V E) (F : Finset E) :
    H.componentCount ≤ (H.deleteEdges F).componentCount := by
  classical
  change #H.components ≤ #(H.deleteEdges F).components
  rw [← image_liftComponent_deleteEdges H F]; exact Finset.card_image_le

/-- A hyperedge `e` is a *cut edge* of `H` if `e ∈ H.edges` and deleting `e` strictly increases
the number of connected components of `H`. -/
def IsCutEdge (H : MultiHypergraph V E) (e : E) : Prop :=
  e ∈ H.edges ∧ H.componentCount < (H.deleteEdges {e}).componentCount
theorem isCutEdge_def (H : MultiHypergraph V E) (e : E) :
    H.IsCutEdge e ↔ e ∈ H.edges ∧ H.componentCount < (H.deleteEdges {e}).componentCount := Iff.rfl
@[simp, grind =] theorem isCutEdge_iff {H : MultiHypergraph V E} {e : E} :
    H.IsCutEdge e ↔ e ∈ H.edges ∧ H.componentCount < (H.deleteEdges {e}).componentCount := Iff.rfl

/-- Characterization of cut edges via reachability: `e` is a cut edge of `H` if and only if
`e ∈ H.edges` and some two vertices in `H.inc e` become unreachable in `H.deleteEdges {e}`. -/
theorem isCutEdge_iff_exists_not_vertReachable {H : MultiHypergraph V E} {e : E} :
    H.IsCutEdge e ↔
      e ∈ H.edges ∧ ∃ u ∈ H.inc e, ∃ v ∈ H.inc e, ¬ (H.deleteEdges {e}).VertReachable u v := by
  classical
  let H' := H.deleteEdges {e}; rw [isCutEdge_def]
  refine and_congr_right fun he ↦ ⟨fun hlt ↦ ?_, fun ⟨u, hu, v, hv, hnot⟩ ↦ ?_⟩
  · by_contra hall; push Not at hall
    have hreach_eq : ∀ x y, H.VertReachable x y ↔ H'.VertReachable x y := fun x y ↦ by
      refine ⟨?_, fun h ↦ h.of_isSubhypergraph (H.isSubhypergraph_deleteEdges {e})⟩
      intro hxy; obtain ⟨hx, hy, hrel⟩ := (H.vertReachable_def x y).mp hxy; clear hy hxy
      induction hrel with
      | refl => exact VertReachable.refl (by simpa [H'] using hx)
      | @tail z w _ hadj ih =>
        obtain ⟨e', he', hz, hw⟩ := (H.adj_def z w).mp hadj
        by_cases hee' : e' = e
        · subst hee'; exact VertReachable.trans ih (hall z hz w hw)
        · have he'H' : e' ∈ H'.edges :=
            mem_deleteEdges_edges_iff.mpr ⟨he', Finset.notMem_singleton.mpr hee'⟩
          have hinc_eq : H'.inc e' = H.inc e' :=
            deleteEdges_inc_of_notMem (Finset.notMem_singleton.mpr hee')
          exact VertReachable.trans ih
            (VertReachable.of_mem_inc he'H' (hinc_eq.symm ▸ hz) (hinc_eq.symm ▸ hw))
    have hcomp_eq : H'.components = H.components := by
      ext C; simp only [mem_components_iff]
      refine exists_congr fun w ↦ and_congr_right fun _ ↦ ?_
      have : H'.componentOf w = H.componentOf w := by ext z; simp [mem_componentOf_iff, hreach_eq]
      rw [this]
    change #H.components < #H'.components at hlt; exact Nat.lt_irrefl _ (hcomp_eq ▸ hlt)
  · have huV : u ∈ H.verts := H.inc_subset_verts he hu
    have hvV : v ∈ H.verts := H.inc_subset_verts he hv
    have hnot_inj : ¬ Set.InjOn (liftComponent H) H'.components := fun hinj ↦
      have heq := hinj (H'.mem_components_iff.mpr ⟨u, huV, rfl⟩)
        (H'.mem_components_iff.mpr ⟨v, hvV, rfl⟩)
        ((liftComponent_deleteEdges_componentOf H {e} huV).trans
          (((H.componentOf_eq_componentOf_iff huV).mpr
            (VertReachable.of_mem_inc he hu hv)).trans
            (liftComponent_deleteEdges_componentOf H {e} hvV).symm))
      hnot ((H'.componentOf_eq_componentOf_iff huV).mp heq)
    change #H.components < #H'.components; rw [← image_liftComponent_deleteEdges H {e}]
    exact lt_of_le_of_ne Finset.card_image_le (mt Finset.card_image_iff.mp hnot_inj)

/-- If `e ∈ H.edges` is not a cut edge of `H`, any two vertices incident to `e` remain mutually
reachable in `H.deleteEdges {e}`. -/
theorem vertReachable_deleteEdges_singleton_of_not_isCutEdge {H : MultiHypergraph V E} {e : E}
    (he : e ∈ H.edges) (hncut : ¬ H.IsCutEdge e) {u v : V} (hu : u ∈ H.inc e) (hv : v ∈ H.inc e) :
    (H.deleteEdges {e}).VertReachable u v :=
  by_contra fun hnot ↦ hncut (isCutEdge_iff_exists_not_vertReachable.mpr ⟨he, u, hu, v, hv, hnot⟩)

/-- Delete a vertex `v` from `H` (`H - v`), removing `v` from `H.verts` and from every `H.inc e`,
and discarding hyperedges whose remaining incident vertex set becomes empty. -/
noncomputable def deleteVert (H : MultiHypergraph V E) (v : V) : MultiHypergraph V E where
  verts := @Finset.filter V (· ≠ v) (Classical.decPred _) H.verts
  edges := @Finset.filter E
    (fun e ↦ (@Finset.filter V (· ≠ v) (Classical.decPred _) (H.inc e)).Nonempty)
    (Classical.decPred _) H.edges
  inc e := @Finset.filter V (· ≠ v) (Classical.decPred _) (H.inc e)
  inc_subset_verts e he x hx := by
    have heH : e ∈ H.edges := ((@Finset.mem_filter E _ (Classical.decPred _) H.edges e).mp he).1
    have hx' := (@Finset.mem_filter V (· ≠ v) (Classical.decPred _) (H.inc e) x).mp hx
    exact (@Finset.mem_filter V (· ≠ v) (Classical.decPred _) H.verts x).mpr
      ⟨H.inc_subset_verts heH hx'.1, hx'.2⟩
  inc_eq_empty_of_notMem e he := by
    by_cases heH : e ∈ H.edges
    · exact Finset.not_nonempty_iff_eq_empty.mp fun hne ↦
        he ((@Finset.mem_filter E _ (Classical.decPred _) H.edges e).mpr ⟨heH, hne⟩)
    · rw [H.inc_eq_empty_of_notMem heH]; exact @Finset.filter_empty V (· ≠ v) (Classical.decPred _)

theorem deleteVert_def (H : MultiHypergraph V E) (v : V) :
    (H.deleteVert v).verts = @Finset.filter V (· ≠ v) (Classical.decPred _) H.verts ∧
      (H.deleteVert v).edges = @Finset.filter E
        (fun e ↦ (@Finset.filter V (· ≠ v) (Classical.decPred _) (H.inc e)).Nonempty)
        (Classical.decPred _) H.edges ∧
      ∀ e : E, (H.deleteVert v).inc e =
        @Finset.filter V (· ≠ v) (Classical.decPred _) (H.inc e) := ⟨rfl, rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem mem_deleteVert_verts_iff {H : MultiHypergraph V E} {v x : V} :
    x ∈ (H.deleteVert v).verts ↔ x ∈ H.verts ∧ x ≠ v :=
  @Finset.mem_filter V (· ≠ v) (Classical.decPred _) H.verts x
@[simp, grind =] theorem mem_deleteVert_inc_iff {H : MultiHypergraph V E} {v x : V} {e : E} :
    x ∈ (H.deleteVert v).inc e ↔ x ∈ H.inc e ∧ x ≠ v :=
  @Finset.mem_filter V (· ≠ v) (Classical.decPred _) (H.inc e) x
@[simp, grind =] theorem mem_deleteVert_edges_iff {H : MultiHypergraph V E} {v : V} {e : E} :
    e ∈ (H.deleteVert v).edges ↔ e ∈ H.edges ∧ ∃ x ∈ H.inc e, x ≠ v := by
  refine (@Finset.mem_filter E _ (Classical.decPred _) H.edges e).trans (and_congr_right fun _ ↦ ?_)
  simp only [Finset.Nonempty, @Finset.mem_filter V (· ≠ v) (Classical.decPred _) (H.inc e)]
/-- Deleting a vertex yields a subset of `H.verts`. -/
theorem deleteVert_verts_subset (H : MultiHypergraph V E) (v : V) :
    (H.deleteVert v).verts ⊆ H.verts := fun _ hx ↦ (mem_deleteVert_verts_iff.mp hx).1
/-- Deleting a vertex yields a subset of `H.inc e` for every `e`. -/
theorem deleteVert_inc_subset (H : MultiHypergraph V E) (v : V) (e : E) :
    (H.deleteVert v).inc e ⊆ H.inc e := fun _ hx ↦ (mem_deleteVert_inc_iff.mp hx).1

/-- Whenever every hyperedge of `H` has cardinality at least `2`, deleting any vertex `v` preserves
the hyperedge-index set `H.edges`. -/
theorem deleteVert_edges_eq_of_forall_two_le_card_inc {H : MultiHypergraph V E} (v : V)
    (h2 : ∀ e ∈ H.edges, 2 ≤ #(H.inc e)) : (H.deleteVert v).edges = H.edges := by
  refine Finset.Subset.antisymm (fun _ he ↦ (mem_deleteVert_edges_iff.mp he).1) fun e he ↦ ?_
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by omega) (h2 e he))
  by_cases hxv : x = v
  · exact mem_deleteVert_edges_iff.mpr ⟨he, y, hy, fun hyv ↦ hxy (hxv.trans hyv.symm)⟩
  · exact mem_deleteVert_edges_iff.mpr ⟨he, x, hx, hxv⟩

/-- A vertex `v` is a *cut vertex* of `H` if `v ∈ H.verts` and deleting `v` strictly increases
the number of connected components of `H`. -/
def IsCutVertex (H : MultiHypergraph V E) (v : V) : Prop :=
  v ∈ H.verts ∧ H.componentCount < (H.deleteVert v).componentCount
theorem isCutVertex_def (H : MultiHypergraph V E) (v : V) :
    H.IsCutVertex v ↔ v ∈ H.verts ∧ H.componentCount < (H.deleteVert v).componentCount := Iff.rfl
@[simp, grind =] theorem isCutVertex_iff {H : MultiHypergraph V E} {v : V} :
    H.IsCutVertex v ↔ v ∈ H.verts ∧ H.componentCount < (H.deleteVert v).componentCount := Iff.rfl

/-- `H` is an *`ℓ`-covering `k`-hypergraph* if `2 ≤ ℓ < k`, `H.edges` is nonempty, `H` is
`k`-uniform, and every `ℓ`-subset `S ⊆ H.verts` is contained in `H.inc e` for some `e ∈ H.edges`. -/
def IsLCovering (H : MultiHypergraph V E) (ℓ k : ℕ) : Prop :=
  2 ≤ ℓ ∧ ℓ < k ∧ H.edges.Nonempty ∧ H.IsUniform k ∧
    ∀ S : Finset V, S ⊆ H.verts → #S = ℓ → ∃ e ∈ H.edges, S ⊆ H.inc e
theorem isLCovering_def (H : MultiHypergraph V E) (ℓ k : ℕ) : H.IsLCovering ℓ k ↔
    2 ≤ ℓ ∧ ℓ < k ∧ H.edges.Nonempty ∧ H.IsUniform k ∧
      ∀ S : Finset V, S ⊆ H.verts → #S = ℓ → ∃ e ∈ H.edges, S ⊆ H.inc e := Iff.rfl
@[simp, grind =] theorem isLCovering_iff {H : MultiHypergraph V E} {ℓ k : ℕ} : H.IsLCovering ℓ k ↔
    2 ≤ ℓ ∧ ℓ < k ∧ H.edges.Nonempty ∧ H.IsUniform k ∧
      ∀ S : Finset V, S ⊆ H.verts → #S = ℓ → ∃ e ∈ H.edges, S ⊆ H.inc e := Iff.rfl

/-- Lower bound `2 ≤ ℓ` for an `ℓ`-covering `k`-hypergraph. -/
theorem IsLCovering.two_le {H : MultiHypergraph V E} {ℓ k : ℕ} (h : H.IsLCovering ℓ k) :
    2 ≤ ℓ := h.1
/-- Strict inequality `ℓ < k` for an `ℓ`-covering `k`-hypergraph. -/
theorem IsLCovering.lt {H : MultiHypergraph V E} {ℓ k : ℕ} (h : H.IsLCovering ℓ k) :
    ℓ < k := h.2.1
/-- Nonemptiness of `H.edges` for an `ℓ`-covering `k`-hypergraph. -/
theorem IsLCovering.edges_nonempty {H : MultiHypergraph V E} {ℓ k : ℕ} (h : H.IsLCovering ℓ k) :
    H.edges.Nonempty := h.2.2.1
/-- `k`-uniformity of an `ℓ`-covering `k`-hypergraph. -/
theorem IsLCovering.isUniform {H : MultiHypergraph V E} {ℓ k : ℕ} (h : H.IsLCovering ℓ k) :
    H.IsUniform k := h.2.2.2.1
/-- Covering property for `ℓ`-subsets of `H.verts`. -/
theorem IsLCovering.exists_edge_superset {H : MultiHypergraph V E} {ℓ k : ℕ}
    (h : H.IsLCovering ℓ k) {S : Finset V} (hS : S ⊆ H.verts) (hcard : #S = ℓ) :
    ∃ e ∈ H.edges, S ⊆ H.inc e := h.2.2.2.2 S hS hcard
/-- Every `ℓ`-covering `k`-hypergraph has at least `k` vertices. -/
theorem IsLCovering.card_inc_le_card_verts {H : MultiHypergraph V E} {ℓ k : ℕ}
    (h : H.IsLCovering ℓ k) : k ≤ #H.verts :=
  let ⟨e, he⟩ := h.edges_nonempty; h.isUniform e he ▸ Finset.card_le_card (H.inc_subset_verts he)
/-- Every `ℓ`-covering `k`-hypergraph has a nonempty vertex set. -/
theorem IsLCovering.verts_nonempty {H : MultiHypergraph V E} {ℓ k : ℕ} (h : H.IsLCovering ℓ k) :
    H.verts.Nonempty := by
  have := h.two_le; have := h.lt; have := h.card_inc_le_card_verts
  exact Finset.card_pos.mp (by omega)

/-- Every `ℓ`-covering `k`-hypergraph is connected. -/
theorem IsLCovering.isConnected {H : MultiHypergraph V E} {ℓ k : ℕ} (h : H.IsLCovering ℓ k) :
    H.IsConnected := by
  classical
  refine ⟨h.verts_nonempty, fun u hu v hv ↦ ?_⟩
  by_cases huv : u = v; · exact huv ▸ VertReachable.refl hu
  let P : Finset H.verts := {⟨u, hu⟩, ⟨v, hv⟩}
  have hPcard : #P = 2 := Finset.card_pair fun h' ↦ huv (congrArg Subtype.val h')
  have hℓV : ℓ ≤ Fintype.card H.verts := by
    rw [Fintype.card_coe]; have := h.lt; have := h.card_inc_le_card_verts; omega
  obtain ⟨T, hPT, hTcard⟩ := Finset.exists_superset_card_eq (hPcard ▸ h.two_le) hℓV
  have hScard : #(H.toVertFinset T) = ℓ := by rw [toVertFinset_def, Finset.card_map, hTcard]
  obtain ⟨e, he, hSe⟩ := h.exists_edge_superset (H.toVertFinset_subset_verts T) hScard
  have huS : u ∈ H.toVertFinset T := mem_toVertFinset_iff.mpr ⟨hu, hPT (Finset.mem_insert_self _ _)⟩
  have hvS : v ∈ H.toVertFinset T :=
    mem_toVertFinset_iff.mpr ⟨hv, hPT (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  exact VertReachable.of_mem_inc he (hSe huS) (hSe hvS)

/-- Hypothesis from M. Šajna and A. Wagner, *"Covering hypergraphs are eulerian"*, preprint
`arXiv:2101.04561` (2021): for every integer `k ≥ 3` and every finite `(k - 1)`-covering
`k`-hypergraph `H` over `(V, E)`, `H` admits an Euler tour if and only if `2 ≤ #H.edges`. -/
def CoveringHypergraphsEulerianHypothesis : Prop :=
  ∀ (V : Type u) (E : Type v) (k : ℕ) (H : MultiHypergraph V E),
    3 ≤ k → H.IsLCovering (k - 1) k → (H.AdmitsEulerTour ↔ 2 ≤ #H.edges)
theorem coveringHypergraphsEulerianHypothesis_def : CoveringHypergraphsEulerianHypothesis.{u, v} ↔
    ∀ (V : Type u) (E : Type v) (k : ℕ) (H : MultiHypergraph V E),
      3 ≤ k → H.IsLCovering (k - 1) k → (H.AdmitsEulerTour ↔ 2 ≤ #H.edges) := Iff.rfl
@[simp, grind =] theorem coveringHypergraphsEulerianHypothesis_iff :
    CoveringHypergraphsEulerianHypothesis.{u, v} ↔
      ∀ (V : Type u) (E : Type v) (k : ℕ) (H : MultiHypergraph V E),
        3 ≤ k → H.IsLCovering (k - 1) k → (H.AdmitsEulerTour ↔ 2 ≤ #H.edges) := Iff.rfl

/-- Under `CoveringHypergraphsEulerianHypothesis`, a `(k - 1)`-covering `k`-hypergraph (`k ≥ 3`) is
Eulerian if and only if `2 ≤ #H.edges`. -/
theorem CoveringHypergraphsEulerianHypothesis.isEulerian_iff {V : Type u} {E : Type v}
    (hSW : CoveringHypergraphsEulerianHypothesis.{u, v}) {k : ℕ} {H : MultiHypergraph V E}
    (hk : 3 ≤ k) (hcov : H.IsLCovering (k - 1) k) : H.IsEulerian ↔ 2 ≤ #H.edges :=
  (isEulerian_iff_admitsEulerTour_of_edges_nonempty hcov.edges_nonempty).trans (hSW V E k H hk hcov)

end CutsAndCovering

/-! ### Levi incidence graph reachability and cut-edge bridges -/

section LeviReachabilityBridge

variable {V : Type u} {E : Type v}

private lemma leviGraph_walk_to_vertReachable {H : MultiHypergraph V E} :
    ∀ (n : ℕ) {w₁ w₂ : H.verts ⊕ H.edges} (p : H.leviGraph.Walk w₁ w₂),
      p.length ≤ n → ∀ (u v : H.verts), w₁ = Sum.inl u → w₂ = Sum.inl v →
        H.VertReachable u.1 v.1 := by
  intro n; induction n with
  | zero =>
    intro _ _ p hp u _ hw₁ hw₂; subst hw₁; subst hw₂
    cases p with | nil => exact VertReachable.refl u.2 | cons => simp at hp
  | succ n ih =>
    intro _ _ p hp u v hw₁ hw₂; subst hw₁; subst hw₂
    cases p with
    | nil => exact VertReachable.refl u.2
    | @cons _ y _ h₁ rest =>
      rcases y with _ | e; · exact False.elim h₁
      cases rest with
      | @cons _ z _ h₂ rest₂ =>
        rcases z with z | _; swap; · exact False.elim h₂
        simp only [SimpleGraph.Walk.length_cons] at hp
        exact (VertReachable.of_mem_inc e.2 h₁ h₂).trans (ih rest₂ (by omega) z v rfl rfl)

/-- Two vertices `u, v : H.verts` are reachable in `H` if and only if `Sum.inl u` and `Sum.inl v`
are reachable in the Levi incidence graph `H.leviGraph`. -/
theorem vertReachable_iff_leviGraph_reachable (H : MultiHypergraph V E) (u v : H.verts) :
    H.VertReachable u.1 v.1 ↔ H.leviGraph.Reachable (Sum.inl u) (Sum.inl v) := by
  refine ⟨fun h ↦ ?_, fun ⟨p⟩ ↦ leviGraph_walk_to_vertReachable p.length p le_rfl u v rfl rfl⟩
  obtain ⟨_, _, hrel⟩ := (H.vertReachable_def u.1 v.1).mp h
  have haux {x y : V} (hx : x ∈ H.verts) (hy : y ∈ H.verts) (hr : Relation.ReflTransGen H.Adj x y) :
      H.leviGraph.Reachable (Sum.inl ⟨x, hx⟩) (Sum.inl ⟨y, hy⟩) := by
    induction hr with
    | refl => exact SimpleGraph.Reachable.rfl
    | @tail z w _ hadj ih =>
      obtain ⟨e, he, hz, hw⟩ := (H.adj_def z w).mp hadj
      have hzV : z ∈ H.verts := H.inc_subset_verts he hz
      exact (ih hzV).trans (((H.leviGraph_adj_inl_inr ⟨z, hzV⟩ ⟨e, he⟩).mpr hz).reachable.trans
        ((H.leviGraph_adj_inr_inl ⟨e, he⟩ ⟨w, hy⟩).mpr hw).reachable)
  exact haux u.2 v.2 hrel

/-- The set of Levi-graph vertices retained when deleting hyperedges in `X` from `H`. -/
def leviKeepSet (H : MultiHypergraph V E) (X : Finset E) : Set (H.verts ⊕ H.edges) :=
  {w | ∀ e : H.edges, w = Sum.inr e → (e : E) ∉ X}
theorem leviKeepSet_def (H : MultiHypergraph V E) (X : Finset E) :
    H.leviKeepSet X = {w | ∀ e : H.edges, w = Sum.inr e → (e : E) ∉ X} := (rfl)
@[simp] theorem mem_leviKeepSet_inl (H : MultiHypergraph V E) (X : Finset E) (u : H.verts) :
    Sum.inl u ∈ H.leviKeepSet X := by rintro e h; cases h
@[simp, grind =] theorem mem_leviKeepSet_inr_iff (H : MultiHypergraph V E) (X : Finset E)
    (e : H.edges) : Sum.inr e ∈ H.leviKeepSet X ↔ (e : E) ∉ X :=
  ⟨fun h ↦ h e rfl, fun h _ heq ↦ Sum.inr.inj heq ▸ h⟩
/-- Explicit graph isomorphism between the subgraph of `H.leviGraph` induced on `H.leviKeepSet X`
and `(H.deleteEdges X).leviGraph`. -/
def leviGraphInduceKeepSetIso (H : MultiHypergraph V E) (X : Finset E) :
    H.leviGraph.induce (H.leviKeepSet X) ≃g (H.deleteEdges X).leviGraph where
  toFun
    | ⟨Sum.inl u, _⟩ => Sum.inl u
    | ⟨Sum.inr e, h⟩ =>
      Sum.inr ⟨e.1, mem_deleteEdges_edges_iff.mpr ⟨e.2, (H.mem_leviKeepSet_inr_iff X e).mp h⟩⟩
  invFun
    | Sum.inl u => ⟨Sum.inl u, H.mem_leviKeepSet_inl X u⟩
    | Sum.inr e =>
      ⟨Sum.inr ⟨e.1, (mem_deleteEdges_edges_iff.mp e.2).1⟩,
        (H.mem_leviKeepSet_inr_iff X _).mpr (mem_deleteEdges_edges_iff.mp e.2).2⟩
  left_inv := fun ⟨w, _⟩ ↦ by cases w <;> rfl
  right_inv := fun w ↦ by cases w <;> rfl
  map_rel_iff' {a b} := by
    rcases a with ⟨u | e, ha⟩ <;> rcases b with ⟨v | f, hb⟩
    · exact Iff.rfl
    · change (u : V) ∈ (H.deleteEdges X).inc f.1 ↔ (u : V) ∈ H.inc f.1
      rw [deleteEdges_inc_of_notMem ((H.mem_leviKeepSet_inr_iff X f).mp hb)]
    · change (v : V) ∈ (H.deleteEdges X).inc e.1 ↔ (v : V) ∈ H.inc e.1
      rw [deleteEdges_inc_of_notMem ((H.mem_leviKeepSet_inr_iff X e).mp ha)]
    · exact Iff.rfl
/-- Evaluation of `leviGraphInduceKeepSetIso` on a vertex node `Sum.inl u`. -/
@[grind =] theorem leviGraphInduceKeepSetIso_apply_inl (H : MultiHypergraph V E)
    (X : Finset E) (u : H.verts) :
    H.leviGraphInduceKeepSetIso X ⟨Sum.inl u, H.mem_leviKeepSet_inl X u⟩ = Sum.inl u := (rfl)
/-- Evaluation of `leviGraphInduceKeepSetIso` on a retained edge node `Sum.inr e`. -/
@[grind =] theorem leviGraphInduceKeepSetIso_apply_inr (H : MultiHypergraph V E)
    (X : Finset E) (e : H.edges) (h : Sum.inr e ∈ H.leviKeepSet X) :
    H.leviGraphInduceKeepSetIso X ⟨Sum.inr e, h⟩ =
      Sum.inr ⟨e.1, mem_deleteEdges_edges_iff.mpr ⟨e.2, (H.mem_leviKeepSet_inr_iff X e).mp h⟩⟩ :=
  (rfl)
/-- Deleting edge-vertices in `X` from `H.leviGraph` preserves and reflects reachability between
hypergraph vertices in `H.deleteEdges X`. -/
theorem vertReachable_deleteEdges_iff_leviGraph_induce_reachable (H : MultiHypergraph V E)
    (X : Finset E) (u v : H.verts) :
    (H.deleteEdges X).VertReachable u.1 v.1 ↔
      (H.leviGraph.induce (H.leviKeepSet X)).Reachable
        ⟨Sum.inl u, H.mem_leviKeepSet_inl X u⟩ ⟨Sum.inl v, H.mem_leviKeepSet_inl X v⟩ := by
  rw [(H.deleteEdges X).vertReachable_iff_leviGraph_reachable u v]
  exact (H.leviGraphInduceKeepSetIso X).reachable_iff
    (u := ⟨Sum.inl u, H.mem_leviKeepSet_inl X u⟩) (v := ⟨Sum.inl v, H.mem_leviKeepSet_inl X v⟩)

/-- **Cut-Edge / Levi Incidence Bridge.** If `e ∈ H.edges` is not a cut edge of `H`, then for any
two vertices `u, v : H.verts` incident to `e`, `Sum.inl u` and `Sum.inl v` remain reachable in
`H.leviGraph` after deleting `Sum.inr ⟨e, he⟩`. -/
theorem leviGraph_induce_reachable_of_not_isCutEdge {H : MultiHypergraph V E} {e : E}
    (he : e ∈ H.edges) (hncut : ¬ H.IsCutEdge e) {u v : H.verts} (hu : u.1 ∈ H.inc e)
    (hv : v.1 ∈ H.inc e) :
    (H.leviGraph.induce (H.leviKeepSet {e})).Reachable
      ⟨Sum.inl u, H.mem_leviKeepSet_inl {e} u⟩ ⟨Sum.inl v, H.mem_leviKeepSet_inl {e} v⟩ :=
  (H.vertReachable_deleteEdges_iff_leviGraph_induce_reachable {e} u v).mp
    (vertReachable_deleteEdges_singleton_of_not_isCutEdge he hncut hu hv)

end LeviReachabilityBridge

/-! ### Bahmanian--Šajna incidence graph characterizations -/

section IncidenceGraphTheorem

variable {V : Type u} {E : Type v}

private lemma one_lt_ncard_supp_iff_exists_neighbor_nonempty {α : Type*} [Finite α]
    (G' : SimpleGraph α) (C : G'.ConnectedComponent) :
    1 < C.supp.ncard ↔ ∃ x ∈ C.supp, (G'.neighborSet x).Nonempty := by
  refine ⟨fun h1 ↦ ?_, fun ⟨x, hxC, y, hxy⟩ ↦ ?_⟩
  · obtain ⟨x, y, hx, hy, hxy⟩ := (Set.one_lt_ncard_iff (Set.toFinite C.supp)).mp h1
    obtain ⟨p⟩ := C.reachable_of_mem_supp hx hy
    cases p with | nil => exact absurd rfl hxy | cons hadj _ => exact ⟨x, hx, _, hadj⟩
  · exact (Set.one_lt_ncard_iff (Set.toFinite C.supp)).mpr
      ⟨x, y, hxC, (C.mem_supp_congr_adj hxy).mp hxC, G'.ne_of_adj hxy⟩

/-- On a spanning subgraph `G'` of `H.leviGraph`, having at most one non-trivial connected
component (`1 < C.supp.ncard`) is equivalent to mutual reachability of all non-isolated vertices. -/
theorem leviSubgraph_atMostOneNontrivialComponent_iff_reachable {H : MultiHypergraph V E}
    (G' : SimpleGraph (H.verts ⊕ H.edges)) :
    (∀ C D : G'.ConnectedComponent, 1 < C.supp.ncard → 1 < D.supp.ncard → C = D) ↔
      ∀ x y : H.verts ⊕ H.edges,
        (G'.neighborSet x).Nonempty → (G'.neighborSet y).Nonempty → G'.Reachable x y := by
  refine ⟨fun h x y hx hy ↦ ?_, fun h C D hC hD ↦ ?_⟩
  · have hCx := (one_lt_ncard_supp_iff_exists_neighbor_nonempty G' _).mpr
      ⟨x, SimpleGraph.ConnectedComponent.connectedComponentMk_mem, hx⟩
    have hCy := (one_lt_ncard_supp_iff_exists_neighbor_nonempty G' _).mpr
      ⟨y, SimpleGraph.ConnectedComponent.connectedComponentMk_mem, hy⟩
    exact SimpleGraph.ConnectedComponent.exact (h _ _ hCx hCy)
  · obtain ⟨x, hxC, hx⟩ := (one_lt_ncard_supp_iff_exists_neighbor_nonempty G' C).mp hC
    obtain ⟨y, hyD, hy⟩ := (one_lt_ncard_supp_iff_exists_neighbor_nonempty G' D).mp hD
    rw [← (C.mem_supp_iff x).mp hxC, ← (D.mem_supp_iff y).mp hyD, SimpleGraph.ConnectedComponent.eq]
    exact h x y hx hy

/-- `G'` is a *quasi-Eulerian Levi subgraph* of `H` if `G' ≤ H.leviGraph`, every edge node has
`2` neighbors in `G'`, and every vertex node has even degree in `G'`. -/
def IsQuasiEulerianLeviSubgraph (H : MultiHypergraph V E)
    (G' : SimpleGraph (H.verts ⊕ H.edges)) : Prop :=
  G' ≤ H.leviGraph ∧ (∀ e : H.edges, (G'.neighborSet (Sum.inr e)).ncard = 2) ∧
    ∀ v : H.verts, Even (G'.neighborSet (Sum.inl v)).ncard
theorem isQuasiEulerianLeviSubgraph_def (H : MultiHypergraph V E)
    (G' : SimpleGraph (H.verts ⊕ H.edges)) : H.IsQuasiEulerianLeviSubgraph G' ↔
      G' ≤ H.leviGraph ∧ (∀ e : H.edges, (G'.neighborSet (Sum.inr e)).ncard = 2) ∧
        ∀ v : H.verts, Even (G'.neighborSet (Sum.inl v)).ncard := Iff.rfl
@[simp, grind =] theorem isQuasiEulerianLeviSubgraph_iff {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} : H.IsQuasiEulerianLeviSubgraph G' ↔
      G' ≤ H.leviGraph ∧ (∀ e : H.edges, (G'.neighborSet (Sum.inr e)).ncard = 2) ∧
        ∀ v : H.verts, Even (G'.neighborSet (Sum.inl v)).ncard := Iff.rfl

/-- `G'` is an *Eulerian Levi subgraph* of `H` if it is a quasi-Eulerian Levi subgraph of `H` with
at most one non-trivial connected component. -/
def IsEulerianLeviSubgraph (H : MultiHypergraph V E)
    (G' : SimpleGraph (H.verts ⊕ H.edges)) : Prop :=
  H.IsQuasiEulerianLeviSubgraph G' ∧
    ∀ C D : G'.ConnectedComponent, 1 < C.supp.ncard → 1 < D.supp.ncard → C = D
theorem isEulerianLeviSubgraph_def (H : MultiHypergraph V E)
    (G' : SimpleGraph (H.verts ⊕ H.edges)) : H.IsEulerianLeviSubgraph G' ↔
      H.IsQuasiEulerianLeviSubgraph G' ∧
        ∀ C D : G'.ConnectedComponent, 1 < C.supp.ncard → 1 < D.supp.ncard → C = D := Iff.rfl
@[simp, grind =] theorem isEulerianLeviSubgraph_iff {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} : H.IsEulerianLeviSubgraph G' ↔
      H.IsQuasiEulerianLeviSubgraph G' ∧
        ∀ C D : G'.ConnectedComponent, 1 < C.supp.ncard → 1 < D.supp.ncard → C = D := Iff.rfl

private lemma exists_two_inl_neighbors_of_ncard_eq_two {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : G' ≤ H.leviGraph)
    (he2 : ∀ e : H.edges, (G'.neighborSet (Sum.inr e)).ncard = 2) (e : H.edges) :
    ∃ u w : H.verts, u ≠ w ∧ G'.neighborSet (Sum.inr e) = {Sum.inl u, Sum.inl w} := by
  obtain ⟨x, y, hxy, hset⟩ := Set.ncard_eq_two.mp (he2 e)
  have hx : x ∈ G'.neighborSet (Sum.inr e) := hset ▸ Set.mem_insert x {y}
  have hy : y ∈ G'.neighborSet (Sum.inr e) := hset ▸ Set.mem_insert_of_mem x rfl
  rcases x with u | _; · rcases y with w | _
                         · exact ⟨u, w, fun h ↦ hxy (congrArg Sum.inl h), hset⟩
                         · exact False.elim (hG' hy)
  exact False.elim (hG' hx)

private def leviShadowGraph (H : MultiHypergraph V E)
    (G' : SimpleGraph (H.verts ⊕ H.edges)) (hG' : G' ≤ H.leviGraph)
    (he2 : ∀ e : H.edges, (G'.neighborSet (Sum.inr e)).ncard = 2) : Graph V E where
  vertexSet := (H.verts : Set V)
  edgeSet := (H.edges : Set E)
  IsLink e u w := ∃ (he : e ∈ H.edges) (hu : u ∈ H.verts) (hw : w ∈ H.verts),
    u ≠ w ∧ G'.Adj (Sum.inr ⟨e, he⟩) (Sum.inl ⟨u, hu⟩) ∧
      G'.Adj (Sum.inr ⟨e, he⟩) (Sum.inl ⟨w, hw⟩)
  isLink_symm _ _ := { symm _ _ := fun ⟨he, hu, hw, hne, h₁, h₂⟩ ↦ ⟨he, hw, hu, hne.symm, h₂, h₁⟩ }
  eq_or_eq_of_isLink_of_isLink e u₁ w₁ u₂ w₂ h₁ h₂ := by
    obtain ⟨he, hu₁, hw₁, hne₁, ha₁, hb₁⟩ := h₁; obtain ⟨_, hu₂, hw₂, hne₂, ha₂, hb₂⟩ := h₂
    obtain ⟨a, b, _, hset⟩ := exists_two_inl_neighbors_of_ncard_eq_two hG' he2 ⟨e, he⟩
    have hmem (z : H.verts) (hz : G'.Adj (Sum.inr ⟨e, he⟩) (Sum.inl z)) : z.1 = a.1 ∨ z.1 = b.1 :=
      have hz' : (Sum.inl z : H.verts ⊕ H.edges) ∈ ({Sum.inl a, Sum.inl b} : Set _) := by
        rw [← hset]; exact hz
      hz'.elim (fun h ↦ .inl (congrArg Subtype.val (Sum.inl.inj h)))
        (fun h ↦ .inr (congrArg Subtype.val (Sum.inl.inj h)))
    have h1a := hmem ⟨u₁, hu₁⟩ ha₁; have h1b := hmem ⟨w₁, hw₁⟩ hb₁
    have h2a := hmem ⟨u₂, hu₂⟩ ha₂; have h2b := hmem ⟨w₂, hw₂⟩ hb₂
    dsimp only at h1a h1b h2a h2b
    rcases h1a with rfl | rfl <;> rcases h1b with rfl | rfl <;>
      rcases h2a with rfl | rfl <;> rcases h2b with rfl | rfl <;> simp_all
  edge_mem_iff_exists_isLink e := ⟨fun he ↦ by
      obtain ⟨u, w, hne, hset⟩ := exists_two_inl_neighbors_of_ncard_eq_two hG' he2 ⟨e, he⟩
      have hu : G'.Adj (Sum.inr ⟨e, he⟩) (Sum.inl u) := by
        change Sum.inl u ∈ G'.neighborSet (Sum.inr ⟨e, he⟩); rw [hset]; exact Set.mem_insert _ _
      have hw : G'.Adj (Sum.inr ⟨e, he⟩) (Sum.inl w) := by
        change Sum.inl w ∈ G'.neighborSet (Sum.inr ⟨e, he⟩)
        rw [hset]; exact Set.mem_insert_of_mem _ rfl
      exact ⟨u.1, w.1, he, u.2, w.2, fun h ↦ hne (Subtype.ext h), hu, hw⟩, fun ⟨_, _, he, _⟩ ↦ he⟩
  left_mem_of_isLink _ _ _ h := h.2.1

section ShadowGraphHelpers

variable {H : MultiHypergraph V E} {G' : SimpleGraph (H.verts ⊕ H.edges)}
  (hG' : G' ≤ H.leviGraph) (he2 : ∀ e : H.edges, (G'.neighborSet (Sum.inr e)).ncard = 2)

private lemma mem_leviShadowGraph_vertexSet {x : V} :
    x ∈ V(leviShadowGraph H G' hG' he2) ↔ x ∈ H.verts := Finset.mem_coe
private lemma mem_leviShadowGraph_edgeSet {e : E} :
    e ∈ E(leviShadowGraph H G' hG' he2) ↔ e ∈ H.edges := Finset.mem_coe
private lemma leviShadowGraph_isLink {e : E} {u w : V} :
    (leviShadowGraph H G' hG' he2).IsLink e u w ↔
      ∃ (he : e ∈ H.edges) (hu : u ∈ H.verts) (hw : w ∈ H.verts), u ≠ w ∧
        G'.Adj (Sum.inr ⟨e, he⟩) (Sum.inl ⟨u, hu⟩) ∧ G'.Adj (Sum.inr ⟨e, he⟩) (Sum.inl ⟨w, hw⟩) :=
  Iff.rfl
private lemma loopless_leviShadowGraph : (leviShadowGraph H G' hG' he2).Loopless where
  not_isLoopAt _ _ h := ((leviShadowGraph_isLink hG' he2).mp h).2.2.2.1 rfl
private lemma finite_vertexSet_leviShadowGraph : Finite V(leviShadowGraph H G' hG' he2) := by
  change Finite (H.verts : Set V); infer_instance
private lemma finite_edgeSet_leviShadowGraph : Finite E(leviShadowGraph H G' hG' he2) := by
  change Finite (H.edges : Set E); infer_instance

private lemma leviShadowGraph_inc_iff (v : H.verts) (e : E) :
    (leviShadowGraph H G' hG' he2).Inc e v.1 ↔
      ∃ he : e ∈ H.edges, G'.Adj (Sum.inl v) (Sum.inr ⟨e, he⟩) := by
  refine ⟨fun ⟨_, hl⟩ ↦ let ⟨he, _, _, _, h₁, _⟩ := (leviShadowGraph_isLink hG' he2).mp hl
    ⟨he, h₁.symm⟩, fun ⟨he, hadj⟩ ↦ ?_⟩
  obtain ⟨a, b, hab, hset⟩ := exists_two_inl_neighbors_of_ncard_eq_two hG' he2 ⟨e, he⟩
  have hv_mem : (Sum.inl v : H.verts ⊕ H.edges) ∈ ({Sum.inl a, Sum.inl b} : Set _) := by
    rw [← hset]; exact hadj.symm
  rcases hv_mem with hva | hvb
  · have hb : G'.Adj (Sum.inr ⟨e, he⟩) (Sum.inl b) := by
      change Sum.inl b ∈ G'.neighborSet (Sum.inr ⟨e, he⟩)
      rw [hset]; exact Set.mem_insert_of_mem _ rfl
    exact ⟨b.1, (leviShadowGraph_isLink hG' he2).mpr
      ⟨he, v.2, b.2, fun h ↦ hab (Sum.inl.inj hva ▸ Subtype.ext h), hadj.symm, hb⟩⟩
  · have ha : G'.Adj (Sum.inr ⟨e, he⟩) (Sum.inl a) := by
      change Sum.inl a ∈ G'.neighborSet (Sum.inr ⟨e, he⟩); rw [hset]; exact Set.mem_insert _ _
    exact ⟨a.1, (leviShadowGraph_isLink hG' he2).mpr
      ⟨he, v.2, a.2, fun h ↦ hab (Sum.inl.inj hvb ▸ (Subtype.ext h).symm), hadj.symm, ha⟩⟩

private def leviShadowIncEquiv (v : H.verts) :
    G'.neighborSet (Sum.inl v) ≃ (leviShadowGraph H G' hG' he2).incidenceSet v.1 where
  toFun
    | ⟨Sum.inr e, h⟩ => ⟨e.1, (leviShadowGraph_inc_iff hG' he2 v e.1).mpr ⟨e.2, h⟩⟩
    | ⟨Sum.inl _, h⟩ => False.elim (hG' h)
  invFun e := let h := (leviShadowGraph_inc_iff hG' he2 v e.1).mp e.2; ⟨Sum.inr ⟨e.1, h.1⟩, h.2⟩
  left_inv := fun ⟨w, h⟩ ↦ by cases w with | inl _ => exact False.elim (hG' h) | inr _ => rfl
  right_inv _ := rfl

private lemma leviShadowGraph_degree_eq (v : H.verts) :
    (leviShadowGraph H G' hG' he2).degree v.1 = (G'.neighborSet (Sum.inl v)).ncard := by
  let M := leviShadowGraph H G' hG' he2; have _ : M.Loopless := loopless_leviShadowGraph hG' he2
  rw [M.degree_eq_incidenceCount, Graph.incidenceCount_def, ← Nat.card_coe_set_eq,
    ← Nat.card_coe_set_eq]
  exact Nat.card_congr (leviShadowIncEquiv hG' he2 v).symm

private lemma isEven_leviShadowGraph
    (hveven : ∀ v : H.verts, Even (G'.neighborSet (Sum.inl v)).ncard) :
    (leviShadowGraph H G' hG' he2).IsEven := by
  have _ := finite_edgeSet_leviShadowGraph hG' he2
  exact (leviShadowGraph H G' hG' he2).isEven_iff_forall_even_degree.mpr fun x hx ↦ by
    have hxH := (mem_leviShadowGraph_vertexSet hG' he2).mp hx
    rw [leviShadowGraph_degree_eq hG' he2 ⟨x, hxH⟩]; exact hveven ⟨x, hxH⟩

private def walkOfShadowWalk :
    {u w : V} → (leviShadowGraph H G' hG' he2).Walk u w → u ∈ H.verts → H.Walk u w
  | _, _, .nil, hu => .nil hu
  | _, _, @Graph.Walk.cons _ _ _ _ _ _ e hlink rest, _ =>
    have hl := (leviShadowGraph_isLink hG' he2).mp hlink
    .cons e hl.1 ((H.leviGraph_adj_inr_inl ⟨e, hl.1⟩ ⟨_, hl.2.1⟩).mp (hG' hl.2.2.2.2.1))
      ((H.leviGraph_adj_inr_inl ⟨e, hl.1⟩ ⟨_, hl.2.2.1⟩).mp (hG' hl.2.2.2.2.2))
      hl.2.2.2.1 (walkOfShadowWalk rest hl.2.2.1)

private lemma edges_walkOfShadowWalk {u w : V}
    (p : (leviShadowGraph H G' hG' he2).Walk u w) (hu : u ∈ H.verts) :
    (walkOfShadowWalk hG' he2 p hu).edges = p.edges := by
  induction p with
  | nil => simp [walkOfShadowWalk]
  | cons _ _ _ ih => rw [walkOfShadowWalk, Walk.edges_cons, Graph.Walk.edges_cons, ih]
private lemma anchors_walkOfShadowWalk {u w : V}
    (p : (leviShadowGraph H G' hG' he2).Walk u w) (hu : u ∈ H.verts) :
    (walkOfShadowWalk hG' he2 p hu).anchors = p.support := by
  induction p with
  | nil => simp [walkOfShadowWalk]
  | cons _ _ _ ih => rw [walkOfShadowWalk, Walk.anchors_cons, Graph.Walk.support_cons, ih]
private lemma length_walkOfShadowWalk {u w : V}
    (p : (leviShadowGraph H G' hG' he2).Walk u w) (hu : u ∈ H.verts) :
    (walkOfShadowWalk hG' he2 p hu).length = p.length := by
  rw [← Walk.length_edges, edges_walkOfShadowWalk, Graph.Walk.length_edges]

private lemma shadowGraph_reachable_of_leviSubgraph_isPath :
    ∀ (n : ℕ) {w₁ w₂ : H.verts ⊕ H.edges} (p : G'.Walk w₁ w₂),
      p.IsPath → p.length ≤ n → ∀ (u v : H.verts), w₁ = Sum.inl u → w₂ = Sum.inl v →
        (leviShadowGraph H G' hG' he2).Reachable u.1 v.1 := by
  intro n
  have hrefl (u : H.verts) : (leviShadowGraph H G' hG' he2).Reachable u.1 u.1 :=
    Graph.Reachable.refl ((mem_leviShadowGraph_vertexSet hG' he2).mpr u.2)
  induction n with
  | zero =>
    intro _ _ p _ hp u _ hw₁ hw₂; subst hw₁; subst hw₂
    cases p with | nil => exact hrefl u | cons => simp at hp
  | succ n ih =>
    intro _ _ p hpath hp u v hw₁ hw₂; subst hw₁; subst hw₂
    cases p with
    | nil => exact hrefl u
    | @cons _ y _ h₁ rest =>
      rcases y with _ | e; · exact False.elim (hG' h₁)
      cases rest with
      | @cons _ z _ h₂ rest₂ =>
        rcases z with z | _; swap; · exact False.elim (hG' h₂)
        have hnot : Sum.inl u ∉ (SimpleGraph.Walk.cons h₂ rest₂).support :=
          (List.nodup_cons.mp hpath.support_nodup).1
        have hz : Sum.inl z ∈ (SimpleGraph.Walk.cons h₂ rest₂).support :=
          List.mem_cons_of_mem _ rest₂.start_mem_support
        have huz : u.1 ≠ z.1 := fun h ↦ hnot (Subtype.ext h ▸ hz)
        have hlink : (leviShadowGraph H G' hG' he2).IsLink e.1 u.1 z.1 :=
          (leviShadowGraph_isLink hG' he2).mpr ⟨e.2, u.2, z.2, huz, h₁.symm, h₂⟩
        simp only [SimpleGraph.Walk.length_cons] at hp
        exact hlink.reachable.trans (ih rest₂
          (SimpleGraph.Walk.IsPath.of_cons (SimpleGraph.Walk.IsPath.of_cons hpath))
          (by omega) z v rfl rfl)

end ShadowGraphHelpers

private def Walk.stepEnds {H : MultiHypergraph V E} {u v : V} : H.Walk u v → List (E × V × V)
  | .nil _ => []
  | .cons (u := x) (w := y) e _ _ _ _ rest => (e, x, y) :: rest.stepEnds
private lemma Walk.map_fst_stepEnds {H : MultiHypergraph V E} {u v : V} (W : H.Walk u v) :
    W.stepEnds.map Prod.fst = W.edges := by induction W <;> simp [stepEnds, *]
private lemma Walk.mem_stepEnds_props {H : MultiHypergraph V E} {u v : V} (W : H.Walk u v)
    {e : E} {x y : V} (h : (e, x, y) ∈ W.stepEnds) :
    e ∈ H.edges ∧ x ∈ H.inc e ∧ y ∈ H.inc e ∧ x ≠ y := by
  induction W with
  | nil => simp [stepEnds] at h
  | cons _ he hx hy hne _ ih =>
    rcases List.mem_cons.mp h with heq | h'; · cases heq; exact ⟨he, hx, hy, hne⟩
    exact ih h'

private lemma eq_of_mem_of_nodup_map_fst {α β : Type*} {L : List (α × β)}
    (hnodup : (L.map Prod.fst).Nodup) {a : α} {b₁ b₂ : β}
    (h₁ : (a, b₁) ∈ L) (h₂ : (a, b₂) ∈ L) : b₁ = b₂ := by
  induction L with
  | nil => simp at h₁
  | cons _ _ ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with heq | h₂'
    · exact (Prod.mk.inj heq).2.symm
    · exact False.elim (hnodup.1 ⟨(a, b₂), h₂', rfl⟩)
    · cases heq; exact False.elim (hnodup.1 ⟨(a, b₁), h₁', rfl⟩)
    · exact ih hnodup.2 h₁' h₂'

private lemma isEven_of_trail_cover {M : Graph V E} [Finite V(M)] [Finite E(M)] {m : ℕ}
    {u : Fin m → V} (p : ∀ i : Fin m, M.Walk (u i) (u i)) (hp_tr : ∀ i, (p i).IsTrail)
    (hdisj : Pairwise fun i j ↦ List.Disjoint (p i).edges (p j).edges)
    (hcov : ∀ e ∈ E(M), ∃ i, e ∈ (p i).edges) : M.IsEven := by
  classical
  rw [M.isEven_iff_forall_even_ncard_edgeCut]; cases nonempty_fintype E(M); intro S
  let A (i : Fin m) : Finset E(M) :=
    Finset.univ.filter fun e : E(M) ↦ e.1 ∈ (p i).edges ∧ e.1 ∈ M.edgeCut S
  have hA_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) A := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun e hei hej ↦
      hdisj hij (Finset.mem_filter.mp hei).2.1 (Finset.mem_filter.mp hej).2.1
  have hnc (T : Set E) (hT : T ⊆ E(M)) : {e : E(M) | e.1 ∈ T}.ncard = T.ncard :=
    (Set.ncard_subtype (· ∈ E(M)) T).trans (congrArg Set.ncard (Set.inter_eq_left.mpr hT))
  have hcut_eq : (M.edgeCut S).ncard = #(Finset.univ.biUnion A) := by
    rw [← hnc _ M.edgeCut_subset_edgeSet, ← Set.ncard_coe_finset]
    refine congrArg Set.ncard (Set.ext fun e ↦ ?_)
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_iUnion, Set.mem_univ, exists_true_left,
      Finset.mem_coe, A, Finset.mem_filter, Set.mem_ofPred_eq]
    exact ⟨fun heS ↦ let ⟨i, hi⟩ := hcov e.1 e.2; ⟨i, Finset.mem_univ e, hi, heS⟩,
      fun h ↦ h.choose_spec.2.2⟩
  rw [hcut_eq, Finset.card_biUnion hA_disj]; clear hA_disj hcut_eq
  have heven_term (i : Fin m) : Even #(A i) := by
    have hAi : #(A i) = ({e | e ∈ (p i).edges} ∩ M.edgeCut S).ncard := by
      rw [← hnc _ (Set.inter_subset_right.trans M.edgeCut_subset_edgeSet), ← Set.ncard_coe_finset]
      exact congrArg Set.ncard (Set.ext fun _ ↦ by simp [A])
    rw [hAi]; exact (hp_tr i).even_ncard_setOf_mem_edges_inter_edgeCut S
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => exact Even.zero
  | insert i _ hi ihs => rw [Finset.sum_insert hi]; exact (heven_term i).add ihs

section EulerFamilySubgraph

variable {H : MultiHypergraph V E} {m : ℕ} {u : Fin m → V} (F : ∀ i : Fin m, H.Walk (u i) (u i))

private def eulerFamilyLeviSubgraph : SimpleGraph (H.verts ⊕ H.edges) where
  Adj
    | Sum.inl v, Sum.inr e | Sum.inr e, Sum.inl v =>
      ∃ (i : Fin m) (x y : V), (e.1, x, y) ∈ (F i).stepEnds ∧ (v.1 = x ∨ v.1 = y)
    | _, _ => False
  symm := ⟨fun a b ↦ by cases a <;> cases b <;> exact id⟩
  loopless := ⟨fun a ↦ by cases a <;> exact id⟩

private lemma eulerFamilyLeviSubgraph_le : eulerFamilyLeviSubgraph F ≤ H.leviGraph := by
  have hmem (v : H.verts) (e : H.edges)
      (h : ∃ (i : Fin m) (x y : V), (e.1, x, y) ∈ (F i).stepEnds ∧ (v.1 = x ∨ v.1 = y)) :
      (v : V) ∈ H.inc e.1 := by
    obtain ⟨i, x, y, hm, hvxy⟩ := h; obtain ⟨_, hx, hy, _⟩ := (F i).mem_stepEnds_props hm
    exact hvxy.elim (·.symm ▸ hx) (·.symm ▸ hy)
  intro a b hadj; cases a <;> cases b
  · exact False.elim hadj
  · exact (H.leviGraph_adj_inl_inr _ _).mpr (hmem _ _ hadj)
  · exact (H.leviGraph_adj_inr_inl _ _).mpr (hmem _ _ hadj)
  · exact False.elim hadj

private lemma eulerFamilyLeviSubgraph_ncard_inr {F : ∀ i : Fin m, H.Walk (u i) (u i)}
    (hF : H.IsEulerFamily F) (e : H.edges) :
    ((eulerFamilyLeviSubgraph F).neighborSet (Sum.inr e)).ncard = 2 := by
  obtain ⟨htr, _, hedg, hcov⟩ := hF; obtain ⟨i₀, hi₀⟩ := hcov e.1 e.2
  rw [← Walk.map_fst_stepEnds] at hi₀
  obtain ⟨⟨e', x₀, y₀⟩, hmem₀, he'⟩ := List.mem_map.mp hi₀; dsimp only at he'; subst he'
  obtain ⟨_, hx₀, hy₀, hne₀⟩ := (F i₀).mem_stepEnds_props hmem₀
  let u₀ : H.verts := ⟨x₀, H.inc_subset_verts e.2 hx₀⟩
  let w₀ : H.verts := ⟨y₀, H.inc_subset_verts e.2 hy₀⟩
  have hset : (eulerFamilyLeviSubgraph F).neighborSet (Sum.inr e) = {Sum.inl u₀, Sum.inl w₀} := by
    ext z; rcases z with v | _; swap; · simp [eulerFamilyLeviSubgraph]
    simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff,
      Sum.inl.injEq, Subtype.ext_iff]
    refine ⟨fun ⟨i, x, y, hmem, hvxy⟩ ↦ ?_, fun hv ↦ ⟨i₀, x₀, y₀, hmem₀, hv⟩⟩
    have hei : e.1 ∈ (F i).edges := Walk.map_fst_stepEnds (F i) ▸ List.mem_map_of_mem hmem
    have hei₀ : e.1 ∈ (F i₀).edges := Walk.map_fst_stepEnds (F i₀) ▸ List.mem_map_of_mem hmem₀
    have hii₀ : i = i₀ := by_contra fun hne ↦ hedg hne hei hei₀; subst hii₀
    cases eq_of_mem_of_nodup_map_fst (by rw [Walk.map_fst_stepEnds]; exact (htr i).1) hmem hmem₀
    exact hvxy
  rw [hset]; exact Set.ncard_pair fun h ↦ hne₀ (congrArg Subtype.val (Sum.inl.inj h))

private def liftWalkToShadowAux
    (he2 : ∀ e : H.edges, ((eulerFamilyLeviSubgraph F).neighborSet (Sum.inr e)).ncard = 2)
    (i : Fin m) : {x y : V} → (W : H.Walk x y) →
      (∀ (e : E) (a b : V), (e, a, b) ∈ W.stepEnds → (e, a, b) ∈ (F i).stepEnds) →
      (leviShadowGraph H (eulerFamilyLeviSubgraph F) (eulerFamilyLeviSubgraph_le F) he2).Walk x y
  | _, _, .nil _, _ => .nil
  | _, _, .cons (u := a) (w := b) e he ha hb hne rest, hsub =>
    have hmem : (e, a, b) ∈ (F i).stepEnds := hsub e a b List.mem_cons_self
    .cons e ((leviShadowGraph_isLink (eulerFamilyLeviSubgraph_le F) he2).mpr
      ⟨he, H.inc_subset_verts he ha, H.inc_subset_verts he hb, hne,
        ⟨i, a, b, hmem, .inl rfl⟩, ⟨i, a, b, hmem, .inr rfl⟩⟩)
      (liftWalkToShadowAux he2 i rest fun e' a' b' hm ↦ hsub e' a' b' (List.mem_cons_of_mem _ hm))

private lemma edges_liftWalkToShadowAux
    (he2 : ∀ e : H.edges, ((eulerFamilyLeviSubgraph F).neighborSet (Sum.inr e)).ncard = 2)
    (i : Fin m) {x y : V} (W : H.Walk x y)
    (hsub : ∀ (e : E) (a b : V), (e, a, b) ∈ W.stepEnds → (e, a, b) ∈ (F i).stepEnds) :
    (liftWalkToShadowAux F he2 i W hsub).edges = W.edges := by
  induction W with
  | nil => simp [liftWalkToShadowAux]
  | cons _ _ _ _ _ _ ih => rw [liftWalkToShadowAux, Graph.Walk.edges_cons, Walk.edges_cons, ih]

private lemma eulerFamilyLeviSubgraph_isQuasiEulerian {F : ∀ i : Fin m, H.Walk (u i) (u i)}
    (hF : H.IsEulerFamily F) : H.IsQuasiEulerianLeviSubgraph (eulerFamilyLeviSubgraph F) := by
  have hle := eulerFamilyLeviSubgraph_le F; have he2 := eulerFamilyLeviSubgraph_ncard_inr hF
  refine ⟨hle, he2, fun v ↦ ?_⟩; rw [← leviShadowGraph_degree_eq hle he2 v]
  let M := leviShadowGraph H (eulerFamilyLeviSubgraph F) hle he2
  have _ := finite_vertexSet_leviShadowGraph hle he2
  have _ := finite_edgeSet_leviShadowGraph hle he2
  have hp_edges (i : Fin m) :
      (liftWalkToShadowAux F he2 i (F i) (fun _ _ _ h ↦ h)).edges = (F i).edges :=
    edges_liftWalkToShadowAux F he2 i (F i) _
  have hMeven : M.IsEven := isEven_of_trail_cover
    (fun i ↦ liftWalkToShadowAux F he2 i (F i) (fun _ _ _ h ↦ h))
    (fun i ↦ by rw [Graph.Walk.isTrail_def, hp_edges]; exact (hF.1 i).1)
    (fun i j hij e hi hj ↦ by rw [hp_edges] at hi hj; exact hF.2.2.1 hij hi hj)
    (fun e he ↦ let ⟨i, hi⟩ := hF.2.2.2 e ((mem_leviShadowGraph_edgeSet hle he2).mp he)
      ⟨i, (hp_edges i).symm ▸ hi⟩)
  exact (M.isEven_def.mp hMeven v.1 ((mem_leviShadowGraph_vertexSet hle he2).mpr v.2)).2

end EulerFamilySubgraph

/-- **Bahmanian--Šajna Incidence Graph Theorem (Part 1: Quasi-Eulerian Case).** A finite
multi-hypergraph `H` is quasi-Eulerian if and only if `H.leviGraph` admits a spanning subgraph
`G' ≤ H.leviGraph` in which every edge node has degree `2` and every vertex node has even degree. -/
theorem isQuasiEulerian_iff_exists_leviGraph_le (H : MultiHypergraph V E) :
    H.IsQuasiEulerian ↔
      ∃ G' ≤ H.leviGraph, (∀ e : H.edges, (G'.neighborSet (Sum.inr e)).ncard = 2) ∧
        ∀ v : H.verts, Even (G'.neighborSet (Sum.inl v)).ncard := by
  classical
  refine ⟨fun hQE ↦ ?_, fun ⟨G', hG', he2, hveven⟩ ↦ ?_⟩
  · rcases hQE with hemp | ⟨m, u, F, hF⟩
    · exact ⟨⊥, bot_le, fun e ↦ False.elim (Finset.notMem_empty e.1 (by simpa [hemp] using e.2)),
        fun _ ↦ by simp⟩
    · obtain ⟨hle, he2, hveven⟩ := eulerFamilyLeviSubgraph_isQuasiEulerian hF
      exact ⟨eulerFamilyLeviSubgraph F, hle, he2, hveven⟩
  · rw [isQuasiEulerian_iff_admitsEulerFamily]
    let M := leviShadowGraph H G' hG' he2
    have _ := finite_vertexSet_leviShadowGraph hG' he2
    have _ := finite_edgeSet_leviShadowGraph hG' he2
    have _ : M.Loopless := loopless_leviShadowGraph hG' he2
    have hMeven : M.IsEven := isEven_leviShadowGraph hG' he2 hveven
    let Idx := {C : M.ConnectedComponent // E(C.1).Nonempty}
    have _ : Finite Idx := Finite.of_injective Subtype.val Subtype.val_injective
    let _ : Fintype Idx := Fintype.ofFinite Idx; let equiv := Fintype.equivFin Idx
    have hcomp_tour (c : Idx) : ∃ u ∈ V(c.1.1), ∃ p : c.1.1.Walk u u, p.IsEulerianTrail := by
      have hclosed : c.1.1 ≤c M := c.1.property.isClosedSubgraph
      have _ : Finite V(c.1.1) := (Set.toFinite V(M)).subset hclosed.le.vertexSet_mono
      have _ : Finite E(c.1.1) := (Set.toFinite E(M)).subset hclosed.le.edgeSet_mono
      have hcloop : c.1.1.Loopless := ⟨fun e x h ↦ M.not_isLoopAt e x (h.mono hclosed.le)⟩
      have hceven : c.1.1.IsEven := c.1.1.isEven_iff_forall_even_degree.mpr fun x hx ↦ by
        have hinc_eq : c.1.1.incidenceSet x = M.incidenceSet x :=
          Set.ext fun e ↦ hclosed.inc_congr hx
        rw [@Graph.degree_eq_incidenceCount _ _ c.1.1 hcloop, Graph.incidenceCount_def, hinc_eq,
          ← Graph.incidenceCount_def, ← M.degree_eq_incidenceCount]
        exact (M.isEven_def.mp hMeven x (hclosed.le.vertexSet_mono hx)).2
      exact c.1.1.hasEulerianCircuit_def.mp <| c.1.1.hasEulerianCircuit_iff.mpr
        ⟨c.1.property.nonempty, c.1.property.connected.isActiveConnected, hceven⟩
    let uFn (i : Fin (Fintype.card Idx)) : V := (hcomp_tour (equiv.symm i)).choose
    let pFn (i : Fin (Fintype.card Idx)) : (equiv.symm i).1.1.Walk (uFn i) (uFn i) :=
      (hcomp_tour (equiv.symm i)).choose_spec.2.choose
    have hpFn_eul (i) : (pFn i).IsEulerianTrail :=
      (hcomp_tour (equiv.symm i)).choose_spec.2.choose_spec
    have huFn_mem (i) : uFn i ∈ V((equiv.symm i).1.1) := (hcomp_tour (equiv.symm i)).choose_spec.1
    let F (i : Fin (Fintype.card Idx)) : H.Walk (uFn i) (uFn i) :=
      walkOfShadowWalk hG' he2 ((pFn i).mapLe (equiv.symm i).1.property.le)
        ((mem_leviShadowGraph_vertexSet hG' he2).mp
          ((equiv.symm i).1.property.le.vertexSet_mono (huFn_mem i)))
    have hF_edges (i) : (F i).edges = (pFn i).edges := by
      dsimp only [F]; rw [edges_walkOfShadowWalk, Graph.Walk.edges_mapLe_eq_edges]
    have hF_anchors (i) : (F i).anchors = (pFn i).support := by
      dsimp only [F]; rw [anchors_walkOfShadowWalk, Graph.Walk.support_mapLe_eq_support]
    refine ⟨Fintype.card Idx, uFn, F, fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun e he ↦ ?_⟩
    · obtain ⟨e₀, he₀⟩ := (equiv.symm i).2
      have hpos : 0 < (F i).length := by
        rw [← Walk.length_edges, hF_edges]
        exact List.length_pos_of_mem (((Graph.Walk.isEulerianTrail_def _).mp (hpFn_eul i)).2 he₀)
      refine ⟨?_, (F i).two_le_length_iff_length_pos.mpr hpos⟩
      rw [Walk.isTrail_iff, hF_edges]
      exact (Graph.Walk.isTrail_def _).mp ((Graph.Walk.isEulerianTrail_def _).mp (hpFn_eul i)).1
    · intro x hxi hxj; rw [hF_anchors] at hxi hxj
      exact hij (equiv.symm.injective (Subtype.ext (Graph.ConnectedComponent.eq_of_mem_of_mem
        ((pFn i).support_subset_vertexSet (huFn_mem i) x hxi)
        ((pFn j).support_subset_vertexSet (huFn_mem j) x hxj))))
    · intro e' hei hej; rw [hF_edges] at hei hej
      obtain ⟨_, _, hl₁⟩ :=
        (equiv.symm i).1.1.exists_isLink_of_mem_edgeSet ((pFn i).edges_subset_edgeSet hei)
      obtain ⟨_, _, hl₂⟩ :=
        (equiv.symm j).1.1.exists_isLink_of_mem_edgeSet ((pFn j).edges_subset_edgeSet hej)
      rcases M.eq_or_eq_of_isLink_of_isLink (hl₁.mono (equiv.symm i).1.property.le)
          (hl₂.mono (equiv.symm j).1.property.le) with rfl | rfl
      · exact hij (equiv.symm.injective (Subtype.ext
          (Graph.ConnectedComponent.eq_of_mem_of_mem hl₁.left_mem hl₂.left_mem)))
      · exact hij (equiv.symm.injective (Subtype.ext
          (Graph.ConnectedComponent.eq_of_mem_of_mem hl₁.left_mem hl₂.right_mem)))
    · obtain ⟨x, _, hlink⟩ :=
        M.exists_isLink_of_mem_edgeSet ((mem_leviShadowGraph_edgeSet hG' he2).mpr he)
      let C := M.connectedComponentOf x hlink.left_mem
      have heC : e ∈ E(C.1) := C.property.isClosedSubgraph.closed hlink.inc_left
        (M.mem_vertexSet_connectedComponentOf_self hlink.left_mem)
      let c : Idx := ⟨C, ⟨e, heC⟩⟩
      exact ⟨equiv c, hF_edges (equiv c) ▸ ((Graph.Walk.isEulerianTrail_def _).mp
        (hpFn_eul (equiv c))).2 ((Equiv.symm_apply_apply equiv c).symm ▸ heC)⟩

/-- Bundled reformulation of Part 1 of the Bahmanian--Šajna incidence graph theorem. -/
theorem isQuasiEulerian_iff_exists_isQuasiEulerianLeviSubgraph (H : MultiHypergraph V E) :
    H.IsQuasiEulerian ↔ ∃ G', H.IsQuasiEulerianLeviSubgraph G' := by
  rw [isQuasiEulerian_iff_exists_leviGraph_le]
  exact exists_congr fun _ ↦ (isQuasiEulerianLeviSubgraph_iff).symm

/-- **Bahmanian--Šajna Incidence Graph Theorem (Part 2: Eulerian Case, Reachability Form).** A
finite multi-hypergraph `H` is Eulerian if and only if `H.leviGraph` admits a spanning subgraph
`G' ≤ H.leviGraph` whose non-isolated vertices are mutually reachable, with degree `2` at every
edge node and even degree at every vertex node. -/
theorem isEulerian_iff_exists_leviGraph_le_reachable (H : MultiHypergraph V E) :
    H.IsEulerian ↔
      ∃ G' ≤ H.leviGraph,
        (∀ x y : H.verts ⊕ H.edges,
          (G'.neighborSet x).Nonempty → (G'.neighborSet y).Nonempty → G'.Reachable x y) ∧
          (∀ e : H.edges, (G'.neighborSet (Sum.inr e)).ncard = 2) ∧
          ∀ v : H.verts, Even (G'.neighborSet (Sum.inl v)).ncard := by
  classical
  refine ⟨fun hE ↦ ?_, fun ⟨G', hG', hreach, he2, hveven⟩ ↦ ?_⟩
  · rcases hE with hemp | ⟨u₀, W, hW⟩
    · exact ⟨⊥, bot_le, fun _ _ hx _ ↦ False.elim (by simp at hx),
        fun e ↦ False.elim (Finset.notMem_empty e.1 (by simpa [hemp] using e.2)), fun _ ↦ by simp⟩
    · let F : ∀ _ : Fin 1, H.Walk u₀ u₀ := fun _ ↦ W
      obtain ⟨hle, he2, hveven⟩ :=
        eulerFamilyLeviSubgraph_isQuasiEulerian hW.isEulerFamily_singleton
      let G' := eulerFamilyLeviSubgraph F; let M := leviShadowGraph H G' hle he2
      have _ := finite_vertexSet_leviShadowGraph hle he2
      have _ := finite_edgeSet_leviShadowGraph hle he2
      let p₀ : M.Walk u₀ u₀ := liftWalkToShadowAux F he2 0 W (fun _ _ _ h ↦ h)
      have hp₀_edges : p₀.edges = W.edges := edges_liftWalkToShadowAux F he2 0 W _
      have hp₀_eul : p₀.IsEulerianTrail := (Graph.Walk.isEulerianTrail_def p₀).mpr
        ⟨(Graph.Walk.isTrail_def p₀).mpr (hp₀_edges ▸ hW.1.1),
          fun e he ↦ hp₀_edges ▸ hW.2 e ((mem_leviShadowGraph_edgeSet hle he2).mp he)⟩
      have hM_act : M.IsActiveConnected := (M.hasEulerianCircuit_iff.mp <|
        M.hasEulerianCircuit_def.mpr
          ⟨u₀, (mem_leviShadowGraph_vertexSet hle he2).mpr W.start_mem_verts, p₀, hp₀_eul⟩).2.1
      have hM_to_G' {a b : H.verts} (hab : M.Reachable a.1 b.1) :
          G'.Reachable (Sum.inl a) (Sum.inl b) := by
        obtain ⟨_, ⟨q⟩⟩ := Graph.reachable_def.mp hab
        have hwalk {x y : V} (q : M.Walk x y) (hx : x ∈ H.verts) (hy : y ∈ H.verts) :
            G'.Reachable (Sum.inl ⟨x, hx⟩) (Sum.inl ⟨y, hy⟩) := by
          induction q with
          | nil => exact SimpleGraph.Reachable.rfl
          | cons _ hlink _ ih =>
            obtain ⟨_, _, hw, _, h₁, h₂⟩ := (leviShadowGraph_isLink hle he2).mp hlink
            exact h₁.symm.reachable.trans (h₂.reachable.trans (ih hw hy))
        exact hwalk q a.2 b.2
      have hto_inl (z : H.verts ⊕ H.edges) (hz : (G'.neighborSet z).Nonempty) :
          ∃ a : H.verts, (G'.neighborSet (Sum.inl a)).Nonempty ∧ G'.Reachable z (Sum.inl a) := by
        rcases z with a | e; · exact ⟨a, hz, SimpleGraph.Reachable.rfl⟩
        obtain ⟨w, hw⟩ := hz; have hadj : G'.Adj (Sum.inr e) w := hw
        rcases w with a | _; · exact ⟨a, ⟨Sum.inr e, hadj.symm⟩, hadj.reachable⟩
        exact False.elim (hle hadj)
      refine ⟨G', hle, fun x y hx hy ↦ ?_, he2, hveven⟩
      obtain ⟨a, ⟨w_a, hwa⟩, hxa⟩ := hto_inl x hx; obtain ⟨b, ⟨w_b, hwb⟩, hyb⟩ := hto_inl y hy
      have ha_act := M.mem_activeVertexSet_iff.mpr ⟨(leviShadowIncEquiv hle he2 a ⟨w_a, hwa⟩).1,
        (leviShadowIncEquiv hle he2 a ⟨w_a, hwa⟩).2⟩
      have hb_act := M.mem_activeVertexSet_iff.mpr ⟨(leviShadowIncEquiv hle he2 b ⟨w_b, hwb⟩).1,
        (leviShadowIncEquiv hle he2 b ⟨w_b, hwb⟩).2⟩
      exact hxa.trans ((hM_to_G' (M.isActiveConnected_def.mp hM_act ha_act hb_act)).trans hyb.symm)
  · by_cases hemp : H.edges = ∅; · exact Or.inl hemp
    right; obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    let M := leviShadowGraph H G' hG' he2
    have _ := finite_vertexSet_leviShadowGraph hG' he2
    have _ := finite_edgeSet_leviShadowGraph hG' he2
    have _ : M.Loopless := loopless_leviShadowGraph hG' he2
    have hMeven : M.IsEven := isEven_leviShadowGraph hG' he2 hveven
    obtain ⟨u₀, _, hlink₀⟩ :=
      M.exists_isLink_of_mem_edgeSet ((mem_leviShadowGraph_edgeSet hG' he2).mpr he₀)
    have hM_act : M.IsActiveConnected := M.isActiveConnected_def.mpr fun x hx y hy ↦ by
      obtain ⟨e₁, he₁⟩ := M.mem_activeVertexSet_iff.mp hx
      obtain ⟨e₂, he₂⟩ := M.mem_activeVertexSet_iff.mp hy
      have hxV := (mem_leviShadowGraph_vertexSet hG' he2).mp he₁.vertex_mem
      have hyV := (mem_leviShadowGraph_vertexSet hG' he2).mp he₂.vertex_mem
      obtain ⟨q⟩ := hreach _ _ ⟨_, ((leviShadowIncEquiv hG' he2 ⟨x, hxV⟩).symm ⟨e₁, he₁⟩).2⟩
        ⟨_, ((leviShadowIncEquiv hG' he2 ⟨y, hyV⟩).symm ⟨e₂, he₂⟩).2⟩
      exact shadowGraph_reachable_of_leviSubgraph_isPath hG' he2 q.bypass.length q.bypass
        q.bypass_isPath le_rfl ⟨x, hxV⟩ ⟨y, hyV⟩ rfl rfl
    obtain ⟨u, hu, p, hp⟩ := M.hasEulerianCircuit_def.mp
      (M.hasEulerianCircuit_iff.mpr ⟨⟨u₀, hlink₀.left_mem⟩, hM_act, hMeven⟩)
    obtain ⟨hp_tr, hp_cov⟩ := (Graph.Walk.isEulerianTrail_def p).mp hp
    let W : H.Walk u u := walkOfShadowWalk hG' he2 p ((mem_leviShadowGraph_vertexSet hG' he2).mp hu)
    have hpos : 0 < W.length := by
      dsimp only [W]; rw [length_walkOfShadowWalk, ← Graph.Walk.length_edges]
      exact List.length_pos_of_mem (hp_cov ((mem_leviShadowGraph_edgeSet hG' he2).mpr he₀))
    refine ⟨u, W, ⟨?_, W.two_le_length_iff_length_pos.mpr hpos⟩, fun e he ↦ ?_⟩
    · dsimp only [W]; rw [Walk.isTrail_iff, edges_walkOfShadowWalk]
      exact (Graph.Walk.isTrail_def p).mp hp_tr
    · dsimp only [W]; rw [edges_walkOfShadowWalk]
      exact hp_cov ((mem_leviShadowGraph_edgeSet hG' he2).mpr he)

/-- **Bahmanian--Šajna Incidence Graph Theorem (Part 2: Eulerian Case, Component Form).** A finite
multi-hypergraph `H` is Eulerian if and only if `H.leviGraph` admits a spanning subgraph
`G' ≤ H.leviGraph` with at most one non-trivial connected component, degree `2` at every edge node,
and even degree at every vertex node. -/
theorem isEulerian_iff_exists_leviGraph_le (H : MultiHypergraph V E) :
    H.IsEulerian ↔ ∃ G' ≤ H.leviGraph,
      (∀ C D : G'.ConnectedComponent, 1 < C.supp.ncard → 1 < D.supp.ncard → C = D) ∧
        (∀ e : H.edges, (G'.neighborSet (Sum.inr e)).ncard = 2) ∧
        ∀ v : H.verts, Even (G'.neighborSet (Sum.inl v)).ncard := by
  rw [H.isEulerian_iff_exists_leviGraph_le_reachable]
  exact exists_congr fun G' ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
    (leviSubgraph_atMostOneNontrivialComponent_iff_reachable G').symm
/-- Bundled reformulation of Part 2 of the Bahmanian--Šajna incidence graph theorem. -/
theorem isEulerian_iff_exists_isEulerianLeviSubgraph (H : MultiHypergraph V E) :
    H.IsEulerian ↔ ∃ G', H.IsEulerianLeviSubgraph G' := by
  rw [H.isEulerian_iff_exists_leviGraph_le]; refine exists_congr fun _ ↦ ?_
  rw [isEulerianLeviSubgraph_iff, isQuasiEulerianLeviSubgraph_iff]; tauto

end IncidenceGraphTheorem

/-! ### Concrete finite `[Nontrivial]` witnesses -/

section Witnesses

/-- A `3`-uniform multi-hypergraph on `Fin 4` with `2` hyperedges `{0, 1, 2}` and `{1, 2, 3}`. -/
def eulerianTwoEdgeWitness : MultiHypergraph (Fin 4) (Fin 2) where
  verts := Finset.univ; edges := Finset.univ
  inc | 0 => {0, 1, 2} | 1 => {1, 2, 3}
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))
theorem eulerianTwoEdgeWitness_def :
    eulerianTwoEdgeWitness.verts = Finset.univ ∧ eulerianTwoEdgeWitness.edges = Finset.univ ∧
      eulerianTwoEdgeWitness.inc 0 = {0, 1, 2} ∧ eulerianTwoEdgeWitness.inc 1 = {1, 2, 3} :=
  ⟨rfl, rfl, rfl, rfl⟩
/-- `eulerianTwoEdgeWitness` is `3`-uniform, admits an Euler tour, and is Eulerian and
quasi-Eulerian. -/
theorem eulerianTwoEdgeWitness_props :
    eulerianTwoEdgeWitness.IsUniform 3 ∧ eulerianTwoEdgeWitness.AdmitsEulerTour ∧
      eulerianTwoEdgeWitness.IsEulerian ∧ eulerianTwoEdgeWitness.IsQuasiEulerian := by
  let W : eulerianTwoEdgeWitness.Walk 1 1 :=
    Walk.cons (w := 2) 0 (by decide) (by decide) (by decide) (by decide)
      (Walk.cons (w := 1) 1 (by decide) (by decide) (by decide) (by decide) (.nil (by decide)))
  have hadm : eulerianTwoEdgeWitness.AdmitsEulerTour := ⟨1, W, Walk.isEulerTour_iff.mpr
    ⟨Walk.isClosedTrail_iff.mpr ⟨Walk.isTrail_iff.mpr (by decide), by decide⟩,
      fun e _ ↦ by fin_cases e <;> decide⟩⟩
  exact ⟨fun e _ ↦ by fin_cases e <;> decide, hadm, Or.inr hadm, Or.inr hadm.admitsEulerFamily⟩

/-- A `2`-covering `3`-uniform multi-hypergraph on `Fin 4` with `3` hyperedges `{0, 1, 2}`,
`{0, 1, 3}`, `{0, 2, 3}`. -/
def coveringThreeEdgeWitness : MultiHypergraph (Fin 4) (Fin 3) where
  verts := Finset.univ; edges := Finset.univ
  inc | 0 => {0, 1, 2} | 1 => {0, 1, 3} | 2 => {0, 2, 3}
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))
theorem coveringThreeEdgeWitness_def :
    coveringThreeEdgeWitness.verts = Finset.univ ∧ coveringThreeEdgeWitness.edges = Finset.univ ∧
      coveringThreeEdgeWitness.inc 0 = {0, 1, 2} ∧ coveringThreeEdgeWitness.inc 1 = {0, 1, 3} ∧
      coveringThreeEdgeWitness.inc 2 = {0, 2, 3} := ⟨rfl, rfl, rfl, rfl, rfl⟩
/-- `coveringThreeEdgeWitness` is a `2`-covering `3`-hypergraph admitting an Euler tour. -/
theorem coveringThreeEdgeWitness_props :
    coveringThreeEdgeWitness.IsLCovering 2 3 ∧
      coveringThreeEdgeWitness.AdmitsEulerTour ∧ coveringThreeEdgeWitness.IsEulerian := by
  have hall : ∀ S : Finset (Fin 4), #S = 2 →
      ∃ e ∈ coveringThreeEdgeWitness.edges, S ⊆ coveringThreeEdgeWitness.inc e := by decide
  let W : coveringThreeEdgeWitness.Walk 0 0 :=
    Walk.cons (w := 1) 0 (by decide) (by decide) (by decide) (by decide)
      (Walk.cons (w := 3) 1 (by decide) (by decide) (by decide) (by decide)
        (Walk.cons (w := 0) 2 (by decide) (by decide) (by decide) (by decide) (.nil (by decide))))
  have htour : W.IsEulerTour := Walk.isEulerTour_iff.mpr
    ⟨Walk.isClosedTrail_iff.mpr ⟨Walk.isTrail_iff.mpr (by decide), by decide⟩,
      fun e _ ↦ by fin_cases e <;> decide⟩
  exact ⟨⟨by omega, by omega, ⟨0, Finset.mem_univ 0⟩, fun e _ ↦ by fin_cases e <;> decide,
    fun S _ hS ↦ hall S hS⟩, ⟨0, W, htour⟩, Or.inr ⟨0, W, htour⟩⟩

/-- A single-edge `3`-uniform (`2`-covering) multi-hypergraph on `Fin 3` that is not quasi-Eulerian
and whose unique edge is a cut edge. -/
def singleEdgeWitness : MultiHypergraph (Fin 3) (Fin 1) where
  verts := Finset.univ; edges := Finset.univ
  inc | 0 => {0, 1, 2}
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))
theorem singleEdgeWitness_def :
    singleEdgeWitness.verts = Finset.univ ∧ singleEdgeWitness.edges = Finset.univ ∧
      singleEdgeWitness.inc 0 = {0, 1, 2} := ⟨rfl, rfl, rfl⟩
/-- `singleEdgeWitness` is a `2`-covering `3`-hypergraph with `#edges = 1` whose unique edge is a
cut edge and which is neither quasi-Eulerian nor Eulerian. -/
theorem singleEdgeWitness_props :
    singleEdgeWitness.IsLCovering 2 3 ∧ #singleEdgeWitness.edges = 1 ∧
      singleEdgeWitness.IsCutEdge 0 ∧ ¬ singleEdgeWitness.IsQuasiEulerian ∧
      ¬ singleEdgeWitness.IsEulerian := by
  have hall : ∀ S : Finset (Fin 3), #S = 2 →
      ∃ e ∈ singleEdgeWitness.edges, S ⊆ singleEdgeWitness.inc e := by decide
  have h1 : #singleEdgeWitness.edges = 1 := by decide
  have hcut : singleEdgeWitness.IsCutEdge 0 := isCutEdge_iff_exists_not_vertReachable.mpr
    ⟨Finset.mem_univ 0, 0, by decide, 1, by decide, fun h ↦ by
      obtain ⟨_, _, hrel⟩ := (singleEdgeWitness.deleteEdges {0}).vertReachable_def 0 1 |>.mp h
      cases hrel with | tail _ hadj =>
        obtain ⟨e, he, _⟩ := ((singleEdgeWitness.deleteEdges {0}).adj_def _ _).mp hadj
        rw [mem_deleteEdges_edges_iff] at he; fin_cases e; exact he.2 (Finset.mem_singleton_self 0)⟩
  exact ⟨⟨by omega, by omega, ⟨0, Finset.mem_univ 0⟩, fun e _ ↦ by fin_cases e; decide,
    fun S _ hS ↦ hall S hS⟩, h1, hcut, not_isQuasiEulerian_of_card_edges_eq_one h1,
    not_isEulerian_of_card_edges_eq_one h1⟩

end Witnesses

end MultiHypergraph
