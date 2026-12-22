module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Data.Set.Finite.Lattice

/-!
# Bordered Port Digraphs, Induced Subgraphs, and Partial Joins

This module develops the theory of directed port graphs with stateful internal vertices and
stateless border vertices (`Digraph.PortGraph` and `Digraph.PortGraph.BorderedPortGraph`) over
arbitrary universe-polymorphic vertex types `V`, port alphabets `Pi`, and state types `Sigma`,
building on `PaperLib.Combinatorics.Digraph.Acyclic`:

1. **Port references, raw port digraphs, and bordered port digraphs**:
   port references `Digraph.PortRef V Pi` with bijection transport `PortRef.mapEquiv`, raw port
   digraphs `Digraph.PortGraph V Pi Sigma` with `verts`, `Adj`, `toDigraph`, `past`, and
   `danglingEdges`, the six well-formedness axioms `PortGraph.IsBorderedPortGraph`, and the
   canonical subtype `PortGraph.BorderedPortGraph V Pi Sigma`.
2. **Border determination, bijection functoriality, and local finiteness**:
   uniqueness of `border` from `(internal, edges)`, unique edge determination by source or target
   port, functorial transport `BorderedPortGraph.mapEquiv` along `V ≃ W`, and `[Finite Pi]`
   finiteness of out- and in-neighborhoods and of `edges`, `border`, and `verts` when `internal`
   is finite.
3. **Induced subgraphs and the induced-subgraph partial order**:
   canonical restriction `BorderedPortGraph.induce G U` promoting external cut-edge endpoints to
   border vertices, composition `induce_induce`, fixed-point characterization
   `induce_eq_self_iff`, equivariance `mapEquiv_induce`, and `BorderedPortGraph.instPartialOrder`.
4. **Compatibility, partial joins, and disjoint-internal gluing**:
   compatibility `Compatible`, least upper bounds `IsJoin` and `join`, union formulas,
   `induce_join`, complementary splitting `compatible_induce_compl`, equivariance `mapEquiv_join`,
   the boundary gluing criterion `compatible_iff_of_disjoint_internal`, and concrete `Fin 3`
   witnesses under standard Lean axioms.

## Main declarations

- `Digraph.PortRef`, `Digraph.PortRef.mapEquiv`, `Digraph.PortGraph`,
  `Digraph.PortGraph.toDigraph`, `Digraph.PortGraph.past`, `Digraph.PortGraph.danglingEdges`
- `Digraph.PortGraph.IsBorderedPortGraph`, `Digraph.PortGraph.BorderedPortGraph`,
  `Digraph.PortGraph.BorderedPortGraph.ext`, `Digraph.PortGraph.BorderedPortGraph.mem_border_iff`,
  `Digraph.PortGraph.BorderedPortGraph.border_exists_edge_internal`,
  `Digraph.PortGraph.BorderedPortGraph.empty`, `Digraph.PortGraph.BorderedPortGraph.mapEquiv`
- `Digraph.PortGraph.BorderedPortGraph.outNeighbors_finite`,
  `Digraph.PortGraph.BorderedPortGraph.inNeighbors_finite`,
  `Digraph.PortGraph.BorderedPortGraph.edges_finite_of_internal_finite`,
  `Digraph.PortGraph.BorderedPortGraph.border_finite_of_internal_finite`,
  `Digraph.PortGraph.BorderedPortGraph.verts_finite_of_internal_finite`
- `Digraph.PortGraph.BorderedPortGraph.induce`,
  `Digraph.PortGraph.BorderedPortGraph.induce_induce`,
  `Digraph.PortGraph.BorderedPortGraph.induce_eq_self_iff`,
  `Digraph.PortGraph.BorderedPortGraph.instPartialOrder`,
  `Digraph.PortGraph.BorderedPortGraph.le_iff_eq_induce_internal`
- `Digraph.PortGraph.BorderedPortGraph.Compatible`, `Digraph.PortGraph.BorderedPortGraph.IsJoin`,
  `Digraph.PortGraph.BorderedPortGraph.join`, `Digraph.PortGraph.BorderedPortGraph.isJoin_join`,
  `Digraph.PortGraph.BorderedPortGraph.induce_join`,
  `Digraph.PortGraph.BorderedPortGraph.compatible_induce_compl`,
  `Digraph.PortGraph.BorderedPortGraph.compatible_iff_of_disjoint_internal`
- `Digraph.exists_fin_three_borderedPortGraph_split`

## References

* Pablo Arrighi, Marin Costes, Luidnel Maignan, *Causal graph rewriting*, arXiv:2609.25188
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Digraph

/-- A port reference `⟨vertex, port⟩` designating port `port : Pi` on host vertex `vertex : V`. -/
@[ext] structure PortRef (V Pi : Type*) where
  /-- Host vertex of the port reference. -/
  vertex : V
  /-- Port label on the host vertex. -/
  port : Pi
  deriving DecidableEq

namespace PortRef

/-- Equivalence between port references induced by a vertex bijection `e : V ≃ W`. -/
def mapEquiv {V W Pi : Type*} (e : V ≃ W) : PortRef V Pi ≃ PortRef W Pi where
  toFun p := ⟨e p.vertex, p.port⟩
  invFun p := ⟨e.symm p.vertex, p.port⟩
  left_inv p := by cases p; simp
  right_inv p := by cases p; simp

/-- Evaluation formula for `PortRef.mapEquiv`. -/
@[simp] theorem mapEquiv_apply {V W Pi : Type*} (e : V ≃ W) (p : PortRef V Pi) :
    PortRef.mapEquiv e p = ⟨e p.vertex, p.port⟩ := by rfl

/-- Inverse of `PortRef.mapEquiv e` is `PortRef.mapEquiv e.symm`. -/
@[simp] theorem mapEquiv_symm {V W Pi : Type*} (e : V ≃ W) :
    (PortRef.mapEquiv (Pi := Pi) e).symm = PortRef.mapEquiv e.symm := by rfl

/-- `PortRef.mapEquiv` sends `Equiv.refl` to `Equiv.refl`. -/
@[simp] theorem mapEquiv_refl (V Pi : Type*) :
    PortRef.mapEquiv (Pi := Pi) (Equiv.refl V) = Equiv.refl (PortRef V Pi) := by
  ext p <;> rfl

/-- `PortRef.mapEquiv` respects composition of equivalences. -/
@[simp] theorem mapEquiv_trans {V W U Pi : Type*} (e₁ : V ≃ W) (e₂ : W ≃ U) :
    (PortRef.mapEquiv (Pi := Pi) e₁).trans (PortRef.mapEquiv e₂) =
      PortRef.mapEquiv (e₁.trans e₂) := by
  ext p <;> rfl

end PortRef

/-- Raw data of a labelled directed port graph on vertex type `V`, port alphabet `Pi`, and state
type `Sigma`, with internal vertices, border vertices, port-to-port edges, and optional states. -/
@[ext] structure PortGraph (V Pi Sigma : Type*) where
  /-- Set of internal stateful vertices. -/
  internal : Set V
  /-- Set of stateless border vertices representing dangling endpoints. -/
  border : Set V
  /-- Set of directed edges connecting source port references to target port references. -/
  edges : Set (PortRef V Pi × PortRef V Pi)
  /-- Partial state assignment on vertices. -/
  state : V → Option Sigma

namespace PortGraph

section RawPortGraph
variable {V Pi Sigma : Type*}

/-- The total set of vertices `internal ∪ border` of a port graph. -/
def verts (G : PortGraph V Pi Sigma) : Set V := G.internal ∪ G.border

/-- Definitional unfolding of `PortGraph.verts`. -/
theorem verts_def (G : PortGraph V Pi Sigma) : G.verts = G.internal ∪ G.border := by rfl

/-- Membership characterization for `PortGraph.verts`. -/
@[simp, grind =] theorem mem_verts_iff {G : PortGraph V Pi Sigma} {u : V} :
    u ∈ G.verts ↔ u ∈ G.internal ∨ u ∈ G.border := by rfl

/-- Directed vertex adjacency in `G` induced by the existence of a port-to-port edge. -/
def Adj (G : PortGraph V Pi Sigma) (u v : V) : Prop := ∃ p q : Pi, (⟨u, p⟩, ⟨v, q⟩) ∈ G.edges

/-- Definitional unfolding of `PortGraph.Adj`. -/
theorem adj_def (G : PortGraph V Pi Sigma) (u v : V) :
    G.Adj u v = ∃ p q : Pi, (⟨u, p⟩, ⟨v, q⟩) ∈ G.edges := by rfl

/-- Characterization of directed adjacency in `PortGraph`. -/
@[simp] theorem adj_iff {G : PortGraph V Pi Sigma} {u v : V} :
    G.Adj u v ↔ ∃ p q : Pi, (⟨u, p⟩, ⟨v, q⟩) ∈ G.edges := by rfl

/-- The underlying `Digraph V` of a port graph `G`. -/
def toDigraph (G : PortGraph V Pi Sigma) : Digraph V := ⟨G.Adj⟩

/-- Definitional unfolding of `PortGraph.toDigraph`. -/
theorem toDigraph_def (G : PortGraph V Pi Sigma) : G.toDigraph = ⟨G.Adj⟩ := by rfl

/-- Adjacency in `G.toDigraph` coincides with `G.Adj`. -/
@[simp, grind =] theorem toDigraph_adj (G : PortGraph V Pi Sigma) (u v : V) :
    G.toDigraph.Adj u v ↔ G.Adj u v := by rfl

/-- The past (source-internal) vertex set of `G`: internal vertices that are sources in
`G.toDigraph`. -/
def past (G : PortGraph V Pi Sigma) : Set V := {u ∈ G.internal | G.toDigraph.IsSource u}

/-- Definitional unfolding of `PortGraph.past`. -/
theorem past_def (G : PortGraph V Pi Sigma) :
    G.past = {u ∈ G.internal | G.toDigraph.IsSource u} := by rfl

/-- Membership characterization for `PortGraph.past`. -/
@[simp, grind =] theorem mem_past_iff {G : PortGraph V Pi Sigma} {u : V} :
    u ∈ G.past ↔ u ∈ G.internal ∧ ∀ v : V, ¬ G.Adj v u := by simp [past, isSource_iff]

/-- The set of dangling (border-incident) directed edges of `G`. -/
def danglingEdges (G : PortGraph V Pi Sigma) : Set (PortRef V Pi × PortRef V Pi) :=
  {e ∈ G.edges | e.1.vertex ∈ G.border ∨ e.2.vertex ∈ G.border}

/-- Definitional unfolding of `PortGraph.danglingEdges`. -/
theorem danglingEdges_def (G : PortGraph V Pi Sigma) :
    G.danglingEdges = {e ∈ G.edges | e.1.vertex ∈ G.border ∨ e.2.vertex ∈ G.border} := by rfl

/-- Membership characterization for `PortGraph.danglingEdges`. -/
@[simp, grind =] theorem mem_danglingEdges_iff {G : PortGraph V Pi Sigma}
    {e : PortRef V Pi × PortRef V Pi} :
    e ∈ G.danglingEdges ↔ e ∈ G.edges ∧ (e.1.vertex ∈ G.border ∨ e.2.vertex ∈ G.border) := by rfl

end RawPortGraph

/-- Well-formedness axioms for a bordered port digraph: states supported on internal vertices,
disjoint internal and border sets, edge endpoints in `verts` with at least one internal endpoint,
every border vertex incident to an edge, and port saturation. -/
class IsBorderedPortGraph {V Pi Sigma : Type*} (G : PortGraph V Pi Sigma) : Prop where
  /-- State values vanish (`none`) outside `G.internal`. -/
  state_none : ∀ u ∉ G.internal, G.state u = none
  /-- Internal and border vertex sets are disjoint. -/
  disjoint_internal_border : Disjoint G.internal G.border
  /-- Both endpoints of every edge belong to `G.verts`. -/
  edges_mem_verts : ∀ e ∈ G.edges, e.1.vertex ∈ G.verts ∧ e.2.vertex ∈ G.verts
  /-- No edge connects two border vertices. -/
  edges_not_both_border : ∀ e ∈ G.edges, e.1.vertex ∈ G.internal ∨ e.2.vertex ∈ G.internal
  /-- Every border vertex is incident to at least one edge of `G`. -/
  border_attached : ∀ u ∈ G.border, ∃ e ∈ G.edges, e.1.vertex = u ∨ e.2.vertex = u
  /-- Each port reference is used at most once and never as both source and target. -/
  port_saturated : ∀ e₁ ∈ G.edges, ∀ e₂ ∈ G.edges,
    e₁.1 ≠ e₂.2 ∧ (e₁.1 = e₂.1 ↔ e₁.2 = e₂.2)

/-- The canonical type of well-formed bordered port digraphs over `(V, Pi, Sigma)`. -/
@[expose] def BorderedPortGraph (V Pi Sigma : Type*) : Type _ :=
  {G : PortGraph V Pi Sigma // IsBorderedPortGraph G}

namespace BorderedPortGraph

section Basic
variable {V Pi Sigma : Type*}

/-- Underlying raw `PortGraph` of a `BorderedPortGraph`. -/
@[coe] def toPortGraph (G : BorderedPortGraph V Pi Sigma) : PortGraph V Pi Sigma := G.val

/-- Canonical coercion from `BorderedPortGraph` to `PortGraph`. -/
instance instCoeOutPortGraph : CoeOut (BorderedPortGraph V Pi Sigma) (PortGraph V Pi Sigma) :=
  ⟨toPortGraph⟩

/-- Every `BorderedPortGraph` satisfies `IsBorderedPortGraph` on its underlying `PortGraph`. -/
instance instIsBorderedPortGraph (G : BorderedPortGraph V Pi Sigma) : IsBorderedPortGraph G.val :=
  G.property

/-- Internal vertex set of a bordered port digraph. -/
def internal (G : BorderedPortGraph V Pi Sigma) : Set V := G.val.internal

/-- Border vertex set of a bordered port digraph. -/
def border (G : BorderedPortGraph V Pi Sigma) : Set V := G.val.border

/-- Directed port-to-port edge set of a bordered port digraph. -/
def edges (G : BorderedPortGraph V Pi Sigma) : Set (PortRef V Pi × PortRef V Pi) := G.val.edges

/-- Partial state assignment of a bordered port digraph. -/
def state (G : BorderedPortGraph V Pi Sigma) : V → Option Sigma := G.val.state

/-- Total vertex set `internal ∪ border` of a bordered port digraph. -/
def verts (G : BorderedPortGraph V Pi Sigma) : Set V := G.val.verts

/-- Directed vertex adjacency in a bordered port digraph. -/
def Adj (G : BorderedPortGraph V Pi Sigma) (u v : V) : Prop := G.val.Adj u v

/-- Underlying `Digraph V` of a bordered port digraph. -/
def toDigraph (G : BorderedPortGraph V Pi Sigma) : Digraph V := G.val.toDigraph

/-- Past (source-internal) vertex set of a bordered port digraph. -/
def past (G : BorderedPortGraph V Pi Sigma) : Set V := G.val.past

/-- Set of dangling (border-incident) edges of a bordered port digraph. -/
def danglingEdges (G : BorderedPortGraph V Pi Sigma) : Set (PortRef V Pi × PortRef V Pi) :=
  G.val.danglingEdges

/-- Definitional unfolding of `BorderedPortGraph.internal`. -/
theorem internal_def (G : BorderedPortGraph V Pi Sigma) : G.internal = G.val.internal := by rfl

/-- Definitional unfolding of `BorderedPortGraph.border`. -/
theorem border_def (G : BorderedPortGraph V Pi Sigma) : G.border = G.val.border := by rfl

/-- Definitional unfolding of `BorderedPortGraph.edges`. -/
theorem edges_def (G : BorderedPortGraph V Pi Sigma) : G.edges = G.val.edges := by rfl

/-- Definitional unfolding of `BorderedPortGraph.state`. -/
theorem state_def (G : BorderedPortGraph V Pi Sigma) : G.state = G.val.state := by rfl

/-- Expansion of `BorderedPortGraph.verts` as `G.internal ∪ G.border`. -/
theorem verts_def (G : BorderedPortGraph V Pi Sigma) : G.verts = G.internal ∪ G.border := by rfl

/-- Definitional unfolding of `BorderedPortGraph.Adj`. -/
theorem adj_def (G : BorderedPortGraph V Pi Sigma) (u v : V) :
    G.Adj u v = ∃ p q : Pi, (⟨u, p⟩, ⟨v, q⟩) ∈ G.edges := by rfl

/-- Expansion of `BorderedPortGraph.toDigraph` as `⟨G.Adj⟩`. -/
theorem toDigraph_def (G : BorderedPortGraph V Pi Sigma) : G.toDigraph = ⟨G.Adj⟩ := by rfl

/-- Expansion of `BorderedPortGraph.past` via `Digraph.IsSource`. -/
theorem past_def (G : BorderedPortGraph V Pi Sigma) :
    G.past = {u ∈ G.internal | G.toDigraph.IsSource u} := by rfl

/-- Expansion of `BorderedPortGraph.danglingEdges`. -/
theorem danglingEdges_def (G : BorderedPortGraph V Pi Sigma) :
    G.danglingEdges = {e ∈ G.edges | e.1.vertex ∈ G.border ∨ e.2.vertex ∈ G.border} := by rfl

/-- Membership characterization for `BorderedPortGraph.verts`. -/
@[simp, grind =] theorem mem_verts_iff {G : BorderedPortGraph V Pi Sigma} {u : V} :
    u ∈ G.verts ↔ u ∈ G.internal ∨ u ∈ G.border := by rfl

-- `@[simp]` omitted on `adj_iff` so `G.Adj` stays atomic for `mapEquiv_adj` (`simpNF`).
/-- Port-level characterization of directed adjacency in `BorderedPortGraph`. -/
@[grind =] theorem adj_iff {G : BorderedPortGraph V Pi Sigma} {u v : V} :
    G.Adj u v ↔ ∃ p q : Pi, (⟨u, p⟩, ⟨v, q⟩) ∈ G.edges := by rfl

/-- Adjacency in `G.toDigraph` coincides with `G.Adj`. -/
@[simp, grind =] theorem toDigraph_adj (G : BorderedPortGraph V Pi Sigma) (u v : V) :
    G.toDigraph.Adj u v ↔ G.Adj u v := by rfl

/-- Membership characterization for `BorderedPortGraph.past`. -/
@[simp, grind =] theorem mem_past_iff {G : BorderedPortGraph V Pi Sigma} {u : V} :
    u ∈ G.past ↔ u ∈ G.internal ∧ ∀ v : V, ¬ G.Adj v u := G.val.mem_past_iff

/-- Membership characterization for `BorderedPortGraph.danglingEdges`. -/
@[simp, grind =] theorem mem_danglingEdges_iff {G : BorderedPortGraph V Pi Sigma}
    {e : PortRef V Pi × PortRef V Pi} :
    e ∈ G.danglingEdges ↔ e ∈ G.edges ∧ (e.1.vertex ∈ G.border ∨ e.2.vertex ∈ G.border) := by rfl

/-- Outside `G.internal`, the state assignment of `G` takes value `none`. -/
theorem state_eq_none (G : BorderedPortGraph V Pi Sigma) {u : V} (hu : u ∉ G.internal) :
    G.state u = none := G.property.state_none u hu

/-- The internal and border vertex sets of a bordered port digraph are disjoint. -/
theorem disjoint_internal_border (G : BorderedPortGraph V Pi Sigma) :
    Disjoint G.internal G.border := G.property.disjoint_internal_border

/-- No internal vertex belongs to `G.border`. -/
theorem not_mem_border_of_mem_internal (G : BorderedPortGraph V Pi Sigma) {u : V}
    (hu : u ∈ G.internal) : u ∉ G.border :=
  Set.disjoint_left.mp G.disjoint_internal_border hu

/-- No border vertex belongs to `G.internal`. -/
theorem not_mem_internal_of_mem_border (G : BorderedPortGraph V Pi Sigma) {u : V}
    (hu : u ∈ G.border) : u ∉ G.internal :=
  Set.disjoint_right.mp G.disjoint_internal_border hu

/-- Both endpoints of every edge of `G` belong to `G.verts`. -/
theorem edges_mem_verts (G : BorderedPortGraph V Pi Sigma) {e : PortRef V Pi × PortRef V Pi}
    (he : e ∈ G.edges) : e.1.vertex ∈ G.verts ∧ e.2.vertex ∈ G.verts :=
  G.property.edges_mem_verts e he

/-- Every edge of `G` has at least one endpoint in `G.internal`. -/
theorem edges_not_both_border (G : BorderedPortGraph V Pi Sigma) {e : PortRef V Pi × PortRef V Pi}
    (he : e ∈ G.edges) : e.1.vertex ∈ G.internal ∨ e.2.vertex ∈ G.internal :=
  G.property.edges_not_both_border e he

/-- Every border vertex of `G` is incident to at least one edge in `G.edges`. -/
theorem border_attached (G : BorderedPortGraph V Pi Sigma) {u : V} (hu : u ∈ G.border) :
    ∃ e ∈ G.edges, e.1.vertex = u ∨ e.2.vertex = u :=
  G.property.border_attached u hu

/-- Port saturation law for edges of `G`. -/
theorem port_saturated (G : BorderedPortGraph V Pi Sigma) {e₁ e₂ : PortRef V Pi × PortRef V Pi}
    (he₁ : e₁ ∈ G.edges) (he₂ : e₂ ∈ G.edges) :
    e₁.1 ≠ e₂.2 ∧ (e₁.1 = e₂.1 ↔ e₁.2 = e₂.2) :=
  G.property.port_saturated e₁ he₁ e₂ he₂

/-- Extensionality for bordered port digraphs: equality of `internal`, `border`, `edges`, and
`state` on `internal` implies equality. -/
@[ext] theorem ext {G H : BorderedPortGraph V Pi Sigma}
    (hI : G.internal = H.internal) (hB : G.border = H.border) (hE : G.edges = H.edges)
    (hS : ∀ u ∈ G.internal, G.state u = H.state u) : G = H := by
  apply Subtype.ext; ext1
  · exact hI
  · exact hB
  · exact hE
  · funext u
    by_cases hu : u ∈ G.internal
    · exact hS u hu
    · exact (G.state_eq_none hu).trans (H.state_eq_none (hI ▸ hu)).symm

/-- A vertex belongs to `G.border` if and only if it is outside `G.internal` and incident to at
least one edge of `G`. -/
theorem mem_border_iff {G : BorderedPortGraph V Pi Sigma} {v : V} :
    v ∈ G.border ↔ v ∉ G.internal ∧ ∃ e ∈ G.edges, e.1.vertex = v ∨ e.2.vertex = v := by
  refine ⟨fun hv ↦ ⟨G.not_mem_internal_of_mem_border hv, G.border_attached hv⟩, ?_⟩
  rintro ⟨hvI, e, he, rfl | rfl⟩
  · exact (G.edges_mem_verts he).1.resolve_left hvI
  · exact (G.edges_mem_verts he).2.resolve_left hvI

private theorem ext_of_internal_edges {G H : BorderedPortGraph V Pi Sigma}
    (hI : G.internal = H.internal) (hE : G.edges = H.edges)
    (hS : ∀ u ∈ G.internal, G.state u = H.state u) : G = H := by
  refine ext hI ?_ hE hS
  ext v; rw [mem_border_iff, mem_border_iff, hI, hE]

/-- Every border vertex of `G` is connected by an edge in `G.edges` to an internal vertex. -/
theorem border_exists_edge_internal (G : BorderedPortGraph V Pi Sigma) {v : V}
    (hv : v ∈ G.border) :
    ∃ u ∈ G.internal, ∃ e ∈ G.edges,
      (e.1.vertex = v ∧ e.2.vertex = u) ∨ (e.1.vertex = u ∧ e.2.vertex = v) := by
  obtain ⟨e, he, h1 | h2⟩ := G.border_attached hv
  · have hnot : e.1.vertex ∉ G.internal := h1 ▸ G.not_mem_internal_of_mem_border hv
    exact ⟨e.2.vertex, (G.edges_not_both_border he).resolve_left hnot, e, he, Or.inl ⟨h1, rfl⟩⟩
  · have hnot : e.2.vertex ∉ G.internal := h2 ▸ G.not_mem_internal_of_mem_border hv
    exact ⟨e.1.vertex, (G.edges_not_both_border he).resolve_right hnot, e, he, Or.inr ⟨rfl, h2⟩⟩

/-- Edges in `G` are uniquely determined by their source port reference. -/
theorem eq_of_fst_eq {G : BorderedPortGraph V Pi Sigma} {e₁ e₂ : PortRef V Pi × PortRef V Pi}
    (he₁ : e₁ ∈ G.edges) (he₂ : e₂ ∈ G.edges) (h : e₁.1 = e₂.1) : e₁ = e₂ :=
  Prod.ext h ((G.port_saturated he₁ he₂).2.mp h)

/-- Edges in `G` are uniquely determined by their target port reference. -/
theorem eq_of_snd_eq {G : BorderedPortGraph V Pi Sigma} {e₁ e₂ : PortRef V Pi × PortRef V Pi}
    (he₁ : e₁ ∈ G.edges) (he₂ : e₂ ∈ G.edges) (h : e₁.2 = e₂.2) : e₁ = e₂ :=
  Prod.ext ((G.port_saturated he₁ he₂).2.mpr h) h

/-- No port reference occurs both as source of an edge in `G` and as target of an edge in `G`. -/
theorem fst_ne_snd {G : BorderedPortGraph V Pi Sigma} {e₁ e₂ : PortRef V Pi × PortRef V Pi}
    (he₁ : e₁ ∈ G.edges) (he₂ : e₂ ∈ G.edges) : e₁.1 ≠ e₂.2 :=
  (G.port_saturated he₁ he₂).1

/-- The empty bordered port digraph on `(V, Pi, Sigma)`. -/
def empty : BorderedPortGraph V Pi Sigma :=
  ⟨⟨∅, ∅, ∅, fun _ ↦ none⟩,
    ⟨fun _ _ ↦ rfl, disjoint_bot_left, fun _ h ↦ h.elim, fun _ h ↦ h.elim,
      fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩⟩

/-- `empty` has no internal vertices. -/
@[simp] theorem empty_internal : (empty : BorderedPortGraph V Pi Sigma).internal = ∅ := by rfl

/-- `empty` has no border vertices. -/
@[simp] theorem empty_border : (empty : BorderedPortGraph V Pi Sigma).border = ∅ := by rfl

/-- `empty` has no edges. -/
@[simp] theorem empty_edges : (empty : BorderedPortGraph V Pi Sigma).edges = ∅ := by rfl

/-- `empty` has empty total vertex set. -/
@[simp] theorem empty_verts : (empty : BorderedPortGraph V Pi Sigma).verts = ∅ := by
  simp [verts_def]

/-- `empty` assigns state `none` to every vertex. -/
@[simp] theorem empty_state (u : V) : (empty : BorderedPortGraph V Pi Sigma).state u = none := by
  rfl

/-- `empty` has no adjacent vertices. -/
@[simp] theorem empty_adj (u v : V) : ¬ (empty : BorderedPortGraph V Pi Sigma).Adj u v := by
  simp [adj_iff]

/-- `empty` has empty past vertex set. -/
@[simp] theorem empty_past : (empty : BorderedPortGraph V Pi Sigma).past = ∅ := by ext u; simp

end Basic

section Finiteness
variable {V Pi Sigma : Type*}

private theorem edges_fst_vertex_finite [Finite Pi] (G : BorderedPortGraph V Pi Sigma) (u : V) :
    {e ∈ G.edges | e.1.vertex = u}.Finite := by
  have hinj : Function.Injective
      (fun e : {e : PortRef V Pi × PortRef V Pi // e ∈ G.edges ∧ e.1.vertex = u} ↦ e.val.1.port) :=
    fun e₁ e₂ hp ↦ Subtype.ext (G.eq_of_fst_eq e₁.property.1 e₂.property.1
      (PortRef.ext (e₁.property.2.trans e₂.property.2.symm) hp))
  have : Finite {e : PortRef V Pi × PortRef V Pi // e ∈ G.edges ∧ e.1.vertex = u} :=
    Finite.of_injective _ hinj
  exact Set.toFinite _

private theorem edges_snd_vertex_finite [Finite Pi] (G : BorderedPortGraph V Pi Sigma) (u : V) :
    {e ∈ G.edges | e.2.vertex = u}.Finite := by
  have hinj : Function.Injective
      (fun e : {e : PortRef V Pi × PortRef V Pi // e ∈ G.edges ∧ e.2.vertex = u} ↦ e.val.2.port) :=
    fun e₁ e₂ hp ↦ Subtype.ext (G.eq_of_snd_eq e₁.property.1 e₂.property.1
      (PortRef.ext (e₁.property.2.trans e₂.property.2.symm) hp))
  have : Finite {e : PortRef V Pi × PortRef V Pi // e ∈ G.edges ∧ e.2.vertex = u} :=
    Finite.of_injective _ hinj
  exact Set.toFinite _

/-- Over a finite port alphabet `Pi`, every vertex in a bordered port digraph has finitely many
out-neighbors. -/
theorem outNeighbors_finite [Finite Pi] (G : BorderedPortGraph V Pi Sigma) (u : V) :
    (G.toDigraph.outNeighborSet u).Finite := by
  refine ((edges_fst_vertex_finite G u).image (fun e ↦ e.2.vertex)).subset fun v hv ↦ ?_
  obtain ⟨p, q, hpq⟩ := adj_iff.mp (G.toDigraph.mem_outNeighborSet_iff.mp hv)
  exact ⟨(⟨u, p⟩, ⟨v, q⟩), ⟨hpq, rfl⟩, rfl⟩

/-- Over a finite port alphabet `Pi`, every vertex in a bordered port digraph has finitely many
in-neighbors. -/
theorem inNeighbors_finite [Finite Pi] (G : BorderedPortGraph V Pi Sigma) (u : V) :
    (G.toDigraph.inNeighborSet u).Finite := by
  refine ((edges_snd_vertex_finite G u).image (fun e ↦ e.1.vertex)).subset fun v hv ↦ ?_
  obtain ⟨p, q, hpq⟩ := adj_iff.mp (G.toDigraph.mem_inNeighborSet_iff.mp hv)
  exact ⟨(⟨v, p⟩, ⟨u, q⟩), ⟨hpq, rfl⟩, rfl⟩

/-- Over a finite port alphabet `Pi`, if `G.internal` is finite then `G.edges` is finite. -/
theorem edges_finite_of_internal_finite [Finite Pi] {G : BorderedPortGraph V Pi Sigma}
    (hI : G.internal.Finite) : G.edges.Finite := by
  refine ((hI.biUnion fun u _ ↦ edges_fst_vertex_finite G u).union
    (hI.biUnion fun u _ ↦ edges_snd_vertex_finite G u)).subset fun e he ↦ ?_
  exact (G.edges_not_both_border he).imp (fun h1 ↦ Set.mem_biUnion h1 ⟨he, rfl⟩)
    (fun h2 ↦ Set.mem_biUnion h2 ⟨he, rfl⟩)

/-- Over a finite port alphabet `Pi`, if `G.internal` is finite then `G.border` is finite. -/
theorem border_finite_of_internal_finite [Finite Pi] {G : BorderedPortGraph V Pi Sigma}
    (hI : G.internal.Finite) : G.border.Finite := by
  have hE := G.edges_finite_of_internal_finite hI
  refine ((hE.image fun e ↦ e.1.vertex).union (hE.image fun e ↦ e.2.vertex)).subset fun u hu ↦ ?_
  obtain ⟨e, he, rfl | rfl⟩ := G.border_attached hu
  · exact Or.inl ⟨e, he, rfl⟩
  · exact Or.inr ⟨e, he, rfl⟩

/-- Over a finite port alphabet `Pi`, if `G.internal` is finite then `G.verts` is finite. -/
theorem verts_finite_of_internal_finite [Finite Pi] {G : BorderedPortGraph V Pi Sigma}
    (hI : G.internal.Finite) : G.verts.Finite :=
  hI.union (G.border_finite_of_internal_finite hI)

end Finiteness

section MapEquiv
variable {V W U Pi Sigma : Type*}

/-- Functorial transport of a `BorderedPortGraph` along a vertex equivalence `φ : V ≃ W`. -/
def mapEquiv (φ : V ≃ W) (G : BorderedPortGraph V Pi Sigma) : BorderedPortGraph W Pi Sigma :=
  ⟨{ internal := φ '' G.internal
     border := φ '' G.border
     edges := Prod.map (PortRef.mapEquiv φ) (PortRef.mapEquiv φ) '' G.edges
     state := fun w ↦ G.state (φ.symm w) }, by
    refine ⟨fun w hw ↦ G.state_eq_none fun h ↦ hw ⟨φ.symm w, h, φ.apply_symm_apply w⟩,
      Set.disjoint_image_of_injective φ.injective G.disjoint_internal_border, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨e, he, rfl⟩
      rcases G.edges_mem_verts he with ⟨h1, h2⟩
      simp only [PortGraph.mem_verts_iff, Set.mem_image]
      exact ⟨h1.imp (fun h ↦ ⟨e.1.vertex, h, rfl⟩) (fun h ↦ ⟨e.1.vertex, h, rfl⟩),
        h2.imp (fun h ↦ ⟨e.2.vertex, h, rfl⟩) (fun h ↦ ⟨e.2.vertex, h, rfl⟩)⟩
    · rintro _ ⟨e, he, rfl⟩
      exact (G.edges_not_both_border he).imp (fun h ↦ ⟨e.1.vertex, h, rfl⟩)
        (fun h ↦ ⟨e.2.vertex, h, rfl⟩)
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨e, he, h1 | h2⟩ := G.border_attached hu
      · exact ⟨_, ⟨e, he, rfl⟩, Or.inl (congrArg φ h1)⟩
      · exact ⟨_, ⟨e, he, rfl⟩, Or.inr (congrArg φ h2)⟩
    · rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩
      have hsat := G.port_saturated he₁ he₂
      exact ⟨fun h ↦ hsat.1 ((PortRef.mapEquiv φ).injective h),
        ((PortRef.mapEquiv φ).injective.eq_iff.trans hsat.2).trans
          (PortRef.mapEquiv φ).injective.eq_iff.symm⟩⟩

/-- Internal vertices of `G.mapEquiv φ`. -/
@[simp] theorem mapEquiv_internal (φ : V ≃ W) (G : BorderedPortGraph V Pi Sigma) :
    (G.mapEquiv φ).internal = φ '' G.internal := by rfl

/-- Border vertices of `G.mapEquiv φ`. -/
@[simp] theorem mapEquiv_border (φ : V ≃ W) (G : BorderedPortGraph V Pi Sigma) :
    (G.mapEquiv φ).border = φ '' G.border := by rfl

/-- Total vertices of `G.mapEquiv φ`. -/
@[simp] theorem mapEquiv_verts (φ : V ≃ W) (G : BorderedPortGraph V Pi Sigma) :
    (G.mapEquiv φ).verts = φ '' G.verts := by
  rw [verts_def, mapEquiv_internal, mapEquiv_border, ← Set.image_union]; rfl

/-- Edges of `G.mapEquiv φ`. -/
@[simp] theorem mapEquiv_edges (φ : V ≃ W) (G : BorderedPortGraph V Pi Sigma) :
    (G.mapEquiv φ).edges = Prod.map (PortRef.mapEquiv φ) (PortRef.mapEquiv φ) '' G.edges := by rfl

/-- State assignment of `G.mapEquiv φ`. -/
@[simp] theorem mapEquiv_state (φ : V ≃ W) (G : BorderedPortGraph V Pi Sigma) (w : W) :
    (G.mapEquiv φ).state w = G.state (φ.symm w) := by rfl

/-- Directed adjacency in `G.mapEquiv φ`. -/
@[simp] theorem mapEquiv_adj (φ : V ≃ W) (G : BorderedPortGraph V Pi Sigma) (w₁ w₂ : W) :
    (G.mapEquiv φ).Adj w₁ w₂ ↔ G.Adj (φ.symm w₁) (φ.symm w₂) := by
  simp only [adj_iff, mapEquiv_edges, Set.mem_image, Prod.ext_iff, PortRef.ext_iff]
  refine ⟨?_, fun ⟨p, q, he⟩ ↦ ⟨p, q, (⟨φ.symm w₁, p⟩, ⟨φ.symm w₂, q⟩), he,
    ⟨⟨φ.apply_symm_apply w₁, rfl⟩, ⟨φ.apply_symm_apply w₂, rfl⟩⟩⟩⟩
  rintro ⟨p, q, ⟨⟨u, p'⟩, ⟨v, q'⟩⟩, he, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  simpa using ⟨p', q', he⟩

/-- Past (source-internal) vertices of `G.mapEquiv φ`. -/
@[simp] theorem mapEquiv_past (φ : V ≃ W) (G : BorderedPortGraph V Pi Sigma) :
    (G.mapEquiv φ).past = φ '' G.past := by
  ext w
  simp only [mem_past_iff, mapEquiv_internal, mapEquiv_adj, Set.mem_image]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hsrc⟩
    exact ⟨u, ⟨hu, fun v hv ↦ hsrc (φ v) (by simpa using hv)⟩, rfl⟩
  · rintro ⟨u, ⟨hu, hsrc⟩, rfl⟩
    exact ⟨⟨u, hu, rfl⟩, fun z hz ↦ hsrc (φ.symm z) (by simpa using hz)⟩

/-- Transporting along `Equiv.refl` is the identity on `BorderedPortGraph`. -/
@[simp] theorem mapEquiv_refl (G : BorderedPortGraph V Pi Sigma) :
    G.mapEquiv (Equiv.refl V) = G := by
  refine ext_of_internal_edges (by simp) (by ext e; simp) fun _ _ ↦ rfl

/-- Functoriality of `mapEquiv` under composition of equivalences. -/
@[simp] theorem mapEquiv_trans (φ : V ≃ W) (ψ : W ≃ U) (G : BorderedPortGraph V Pi Sigma) :
    (G.mapEquiv φ).mapEquiv ψ = G.mapEquiv (φ.trans ψ) := by
  apply ext_of_internal_edges
  · simp [Set.image_image]
  · rw [mapEquiv_edges, mapEquiv_edges, mapEquiv_edges, Set.image_image]
    congr 1
  · exact fun _ _ ↦ rfl

@[simp] private theorem empty_mapEquiv (φ : V ≃ W) :
    (empty : BorderedPortGraph V Pi Sigma).mapEquiv φ = empty := by
  apply ext_of_internal_edges <;> simp

end MapEquiv

section InducedSubgraphs
variable {V Pi Sigma : Type*}

/-- The bordered port subdigraph `G.induce U` induced by `G` on a vertex subset `U : Set V`. -/
noncomputable def induce (G : BorderedPortGraph V Pi Sigma) (U : Set V) :
    BorderedPortGraph V Pi Sigma :=
  ⟨{ internal := G.internal ∩ U
     border := {w ∈ G.verts \ (G.internal ∩ U) |
       ∃ e ∈ G.edges, (e.1.vertex ∈ G.internal ∩ U ∨ e.2.vertex ∈ G.internal ∩ U) ∧
         (e.1.vertex = w ∨ e.2.vertex = w)}
     edges := {e ∈ G.edges | e.1.vertex ∈ G.internal ∩ U ∨ e.2.vertex ∈ G.internal ∩ U}
     state := fun u ↦
       @ite _ (u ∈ G.internal ∩ U) (Classical.propDecidable _) (G.state u) none },
   by
    refine ⟨fun u hu ↦
        (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (hu h).elim,
      Set.disjoint_left.mpr fun _ hu hbu ↦ hbu.1.2 hu, ?_, fun _ h ↦ h.2,
      fun _ ⟨_, e, he, heI, hue⟩ ↦ ⟨e, ⟨he, heI⟩, hue⟩,
      fun _ h₁ _ h₂ ↦ G.port_saturated h₁.1 h₂.1⟩
    classical
    rintro e ⟨he, heI⟩
    rcases G.edges_mem_verts he with ⟨h1, h2⟩
    exact ⟨if h1I : e.1.vertex ∈ G.internal ∩ U then Or.inl h1I
        else Or.inr ⟨⟨h1, h1I⟩, e, he, heI, Or.inl rfl⟩,
      if h2I : e.2.vertex ∈ G.internal ∩ U then Or.inl h2I
        else Or.inr ⟨⟨h2, h2I⟩, e, he, heI, Or.inr rfl⟩⟩⟩

/-- Internal vertices of `G.induce U`. -/
@[simp, grind =] theorem induce_internal (G : BorderedPortGraph V Pi Sigma) (U : Set V) :
    (G.induce U).internal = G.internal ∩ U := by rfl

/-- Edges of `G.induce U`. -/
@[simp, grind =] theorem induce_edges (G : BorderedPortGraph V Pi Sigma) (U : Set V) :
    (G.induce U).edges =
      {e ∈ G.edges | e.1.vertex ∈ G.internal ∩ U ∨ e.2.vertex ∈ G.internal ∩ U} := by rfl

/-- Border vertices of `G.induce U`. -/
theorem induce_border (G : BorderedPortGraph V Pi Sigma) (U : Set V) :
    (G.induce U).border = {w ∈ G.verts \ (G.internal ∩ U) |
      ∃ e ∈ G.edges, (e.1.vertex ∈ G.internal ∩ U ∨ e.2.vertex ∈ G.internal ∩ U) ∧
        (e.1.vertex = w ∨ e.2.vertex = w)} := by rfl

/-- State preservation of `G.induce U` on `G.internal ∩ U`. -/
theorem induce_state_of_mem (G : BorderedPortGraph V Pi Sigma) (U : Set V) {u : V}
    (hu : u ∈ G.internal ∩ U) : (G.induce U).state u = G.state u :=
  (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (h hu).elim

/-- Every vertex of `G.induce U` is a vertex of `G`. -/
theorem induce_verts_subset (G : BorderedPortGraph V Pi Sigma) (U : Set V) :
    (G.induce U).verts ⊆ G.verts :=
  fun _ h ↦ h.elim (fun huI ↦ Or.inl huI.1) fun huB ↦ huB.1.1

/-- Characterization of directed adjacency in `G.induce U`. -/
theorem induce_adj_iff (G : BorderedPortGraph V Pi Sigma) (U : Set V) {u v : V} :
    (G.induce U).Adj u v ↔ G.Adj u v ∧ (u ∈ G.internal ∩ U ∨ v ∈ G.internal ∩ U) := by
  simp only [adj_iff, induce_edges, Set.mem_sep_iff]
  exact ⟨fun ⟨p, q, hpq, huv⟩ ↦ ⟨⟨p, q, hpq⟩, huv⟩,
    fun ⟨⟨p, q, hpq⟩, huv⟩ ↦ ⟨p, q, hpq, huv⟩⟩

/-- Iterated restriction `(G.induce U).induce W` equals `G.induce (U ∩ W)`. -/
@[simp] theorem induce_induce (G : BorderedPortGraph V Pi Sigma) (U W : Set V) :
    (G.induce U).induce W = G.induce (U ∩ W) := by
  apply ext_of_internal_edges
  · simp [Set.inter_assoc]
  · ext e
    simp only [induce_edges, induce_internal, Set.mem_ofPred_eq, Set.mem_inter_iff]
    tauto
  · intro u hu
    rw [induce_state_of_mem _ W hu, induce_state_of_mem G U hu.1,
      induce_state_of_mem G (U ∩ W) ⟨hu.1.1, hu.1.2, hu.2⟩]

/-- `G.induce U` equals `G` if and only if `G.internal ⊆ U`. -/
theorem induce_eq_self_iff (G : BorderedPortGraph V Pi Sigma) (U : Set V) :
    G.induce U = G ↔ G.internal ⊆ U := by
  refine ⟨fun h u hu ↦ ((by rwa [h] : u ∈ (G.induce U).internal)).2, fun hIU ↦ ?_⟩
  have hI : G.internal ∩ U = G.internal := Set.inter_eq_left.mpr hIU
  apply ext_of_internal_edges
  · exact hI
  · ext e
    simp only [induce_edges, hI, Set.mem_sep_iff, and_iff_left_iff_imp]
    exact G.edges_not_both_border
  · exact fun _ hu ↦ G.induce_state_of_mem U hu

/-- Inducing `G` on its own internal vertex set recovers `G`. -/
@[simp] theorem induce_internal_eq_self (G : BorderedPortGraph V Pi Sigma) :
    G.induce G.internal = G :=
  (G.induce_eq_self_iff G.internal).mpr Set.Subset.rfl

/-- Inducing `G` on `Set.univ` recovers `G`. -/
@[simp] theorem induce_univ (G : BorderedPortGraph V Pi Sigma) :
    G.induce Set.univ = G :=
  (G.induce_eq_self_iff Set.univ).mpr (Set.subset_univ _)

/-- Inducing `G` on the empty set yields `empty`. -/
@[simp] theorem induce_empty (G : BorderedPortGraph V Pi Sigma) : G.induce ∅ = empty := by
  apply ext_of_internal_edges <;> simp

/-- Equivariance of `induce` under vertex equivalences `φ : V ≃ W`. -/
theorem mapEquiv_induce {W : Type*} (φ : V ≃ W) (G : BorderedPortGraph V Pi Sigma) (U : Set V) :
    (G.induce U).mapEquiv φ = (G.mapEquiv φ).induce (φ '' U) := by
  have hI : φ '' (G.internal ∩ U) = φ '' G.internal ∩ φ '' U := Set.image_inter φ.injective
  apply ext_of_internal_edges
  · simp [hI]
  · ext e'
    simp only [mapEquiv_edges, induce_edges, mapEquiv_internal, ← hI, Set.mem_image,
      Set.mem_sep_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨e, ⟨he, h1 | h2⟩, rfl⟩
      · exact ⟨⟨e, he, rfl⟩, Or.inl ⟨e.1.vertex, h1, rfl⟩⟩
      · exact ⟨⟨e, he, rfl⟩, Or.inr ⟨e.2.vertex, h2, rfl⟩⟩
    · rintro ⟨⟨e, he, rfl⟩, ⟨u, hu, h1⟩ | ⟨u, hu, h2⟩⟩
      · exact ⟨e, ⟨he, Or.inl (φ.injective h1 ▸ hu)⟩, rfl⟩
      · exact ⟨e, ⟨he, Or.inr (φ.injective h2 ▸ hu)⟩, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    have hu' : φ u ∈ (G.mapEquiv φ).internal ∩ φ '' U := ⟨⟨u, hu.1, rfl⟩, ⟨u, hu.2, rfl⟩⟩
    rw [mapEquiv_state, Equiv.symm_apply_apply, G.induce_state_of_mem U hu,
      (G.mapEquiv φ).induce_state_of_mem (φ '' U) hu', mapEquiv_state, Equiv.symm_apply_apply]

/-- Induced-subgraph partial order `H ≤ G` on `BorderedPortGraph V Pi Sigma`, holding when
`H = G.induce U` for some vertex subset `U : Set V`. -/
instance instPartialOrder : PartialOrder (BorderedPortGraph V Pi Sigma) where
  le H G := ∃ U : Set V, H = G.induce U
  le_refl G := ⟨G.internal, G.induce_internal_eq_self.symm⟩
  le_trans _ _ G := by
    rintro ⟨W, rfl⟩ ⟨U, rfl⟩
    exact ⟨U ∩ W, G.induce_induce U W⟩
  le_antisymm _ G := by
    rintro ⟨U, rfl⟩ ⟨W, hG⟩
    refine (G.induce_eq_self_iff U).mpr fun u hu ↦ ?_
    have hu' : u ∈ ((G.induce U).induce W).internal := by rwa [← hG]
    exact hu'.1.2

/-- Definitional unfolding of `H ≤ G` on `BorderedPortGraph`. -/
theorem le_def (H G : BorderedPortGraph V Pi Sigma) :
    (H ≤ G) = ∃ U : Set V, H = G.induce U := by rfl

/-- `H ≤ G` holds if and only if `H = G.induce H.internal`. -/
theorem le_iff_eq_induce_internal {H G : BorderedPortGraph V Pi Sigma} :
    H ≤ G ↔ H = G.induce H.internal := by
  refine ⟨?_, fun h ↦ ⟨H.internal, h⟩⟩
  rintro ⟨U, rfl⟩
  rw [induce_internal, ← induce_induce, induce_internal_eq_self]

/-- Every induced subgraph `G.induce U` is at most `G`. -/
theorem induce_le (G : BorderedPortGraph V Pi Sigma) (U : Set V) : G.induce U ≤ G := ⟨U, rfl⟩

/-- `empty` is the least element in the induced-subgraph order. -/
@[simp] theorem empty_le (G : BorderedPortGraph V Pi Sigma) :
    (empty : BorderedPortGraph V Pi Sigma) ≤ G := ⟨∅, G.induce_empty.symm⟩

/-- Monotonicity of `internal` with respect to `≤`. -/
theorem internal_subset_of_le {H G : BorderedPortGraph V Pi Sigma} (h : H ≤ G) :
    H.internal ⊆ G.internal := by obtain ⟨U, rfl⟩ := h; exact Set.inter_subset_left

/-- Monotonicity of `edges` with respect to `≤`. -/
theorem edges_subset_of_le {H G : BorderedPortGraph V Pi Sigma} (h : H ≤ G) :
    H.edges ⊆ G.edges := by obtain ⟨U, rfl⟩ := h; exact fun _ he ↦ he.1

/-- Monotonicity of `verts` with respect to `≤`. -/
theorem verts_subset_of_le {H G : BorderedPortGraph V Pi Sigma} (h : H ≤ G) :
    H.verts ⊆ G.verts := by obtain ⟨U, rfl⟩ := h; exact G.induce_verts_subset U

/-- Agreement of states on `H.internal` whenever `H ≤ G`. -/
theorem state_eq_of_le {H G : BorderedPortGraph V Pi Sigma} (h : H ≤ G) {u : V}
    (hu : u ∈ H.internal) : H.state u = G.state u := by
  obtain ⟨U, rfl⟩ := h; exact G.induce_state_of_mem U hu

/-- Simultaneous monotonicity of `induce` in both the graph and the vertex set. -/
theorem induce_mono {H G : BorderedPortGraph V Pi Sigma} (hHG : H ≤ G)
    {U W : Set V} (hUW : U ⊆ W) : H.induce U ≤ G.induce W := by
  obtain ⟨S, rfl⟩ := hHG
  refine ⟨S ∩ U, ?_⟩
  rw [induce_induce, induce_induce]
  congr 1; ext u; exact ⟨fun h ↦ ⟨hUW h.2, h⟩, fun h ↦ h.2⟩

/-- If `H ≤ G` and `G.internal ∩ U ⊆ H.internal`, then `H.induce U = G.induce U`. -/
theorem induce_eq_induce_of_le {H G : BorderedPortGraph V Pi Sigma} (hHG : H ≤ G)
    {U : Set V} (hsub : G.internal ∩ U ⊆ H.internal) : H.induce U = G.induce U := by
  rw [le_iff_eq_induce_internal.mp hHG, induce_induce]
  conv_rhs => rw [← G.induce_internal_eq_self, induce_induce]
  congr 1; ext u
  exact ⟨fun ⟨hH, hU⟩ ↦ ⟨internal_subset_of_le hHG hH, hU⟩, fun hu ↦ ⟨hsub hu, hu.2⟩⟩

private theorem mapEquiv_mono {W : Type*} (φ : V ≃ W) {H G : BorderedPortGraph V Pi Sigma}
    (h : H ≤ G) : H.mapEquiv φ ≤ G.mapEquiv φ := by
  obtain ⟨U, rfl⟩ := h; exact ⟨φ '' U, mapEquiv_induce φ G U⟩

end InducedSubgraphs

section Join
variable {V Pi Sigma : Type*}

/-- Two bordered port digraphs are compatible when they embed as induced subgraphs of a common
bordered port digraph. -/
def Compatible (G H : BorderedPortGraph V Pi Sigma) : Prop :=
  ∃ K : BorderedPortGraph V Pi Sigma, G ≤ K ∧ H ≤ K

/-- Symmetry of compatibility. -/
theorem Compatible.symm {G H : BorderedPortGraph V Pi Sigma} (h : Compatible G H) :
    Compatible H G := let ⟨K, hG, hH⟩ := h; ⟨K, hH, hG⟩

/-- Any comparable pair `G ≤ H` is compatible. -/
theorem Compatible.of_le {G H : BorderedPortGraph V Pi Sigma} (h : G ≤ H) : Compatible G H :=
  ⟨H, h, le_rfl⟩

/-- Least-upper-bound predicate `IsJoin G H J` in the induced-subgraph order. -/
def IsJoin (G H J : BorderedPortGraph V Pi Sigma) : Prop :=
  G ≤ J ∧ H ≤ J ∧ ∀ M : BorderedPortGraph V Pi Sigma, G ≤ M → H ≤ M → J ≤ M

/-- Uniqueness of the join of `G` and `H` when it exists. -/
theorem IsJoin.unique {G H J₁ J₂ : BorderedPortGraph V Pi Sigma}
    (h₁ : IsJoin G H J₁) (h₂ : IsJoin G H J₂) : J₁ = J₂ :=
  le_antisymm (h₁.2.2 J₂ h₂.1 h₂.2.1) (h₂.2.2 J₁ h₁.1 h₁.2.1)

/-- Partial join `G.join H` of two bordered port digraphs, equal to
`K.induce (G.internal ∪ H.internal)` for a common upper bound `K` when `Compatible G H`, and
`empty` otherwise. -/
noncomputable def join (G H : BorderedPortGraph V Pi Sigma) : BorderedPortGraph V Pi Sigma :=
  @dite _ (Compatible G H) (Classical.propDecidable _)
    (fun h ↦ (Classical.choose h).induce (G.internal ∪ H.internal)) fun _ ↦ empty

private theorem induce_union_edges_of_upperBound {G H K : BorderedPortGraph V Pi Sigma}
    (hGK : G ≤ K) (hHK : H ≤ K) :
    (K.induce (G.internal ∪ H.internal)).edges = G.edges ∪ H.edges := by
  have hI : K.internal ∩ (G.internal ∪ H.internal) = G.internal ∪ H.internal :=
    Set.inter_eq_right.mpr (Set.union_subset (internal_subset_of_le hGK)
      (internal_subset_of_le hHK))
  have hGE : G.edges = {e ∈ K.edges | e.1.vertex ∈ G.internal ∨ e.2.vertex ∈ G.internal} := by
    conv_lhs => rw [le_iff_eq_induce_internal.mp hGK, induce_edges,
      Set.inter_eq_right.mpr (internal_subset_of_le hGK)]
  have hHE : H.edges = {e ∈ K.edges | e.1.vertex ∈ H.internal ∨ e.2.vertex ∈ H.internal} := by
    conv_lhs => rw [le_iff_eq_induce_internal.mp hHK, induce_edges,
      Set.inter_eq_right.mpr (internal_subset_of_le hHK)]
  ext e; simp only [induce_edges, hI, hGE, hHE, Set.mem_sep_iff, Set.mem_union]; tauto

/-- For any common upper bound `K` of `G` and `H`, `G.join H` equals
`K.induce (G.internal ∪ H.internal)`. -/
theorem join_eq_induce_of_upperBound {G H K : BorderedPortGraph V Pi Sigma}
    (hGK : G ≤ K) (hHK : H ≤ K) : G.join H = K.induce (G.internal ∪ H.internal) := by
  classical
  rw [join]
  split_ifs with h
  · set K₀ := Classical.choose h
    obtain ⟨hGK₀, hHK₀⟩ := Classical.choose_spec h
    have hIK₀ : K₀.internal ∩ (G.internal ∪ H.internal) = G.internal ∪ H.internal :=
      Set.inter_eq_right.mpr (Set.union_subset (internal_subset_of_le hGK₀)
        (internal_subset_of_le hHK₀))
    have hIK : K.internal ∩ (G.internal ∪ H.internal) = G.internal ∪ H.internal :=
      Set.inter_eq_right.mpr (Set.union_subset (internal_subset_of_le hGK)
        (internal_subset_of_le hHK))
    apply ext_of_internal_edges
    · rw [induce_internal, induce_internal, hIK₀, hIK]
    · rw [induce_union_edges_of_upperBound hGK₀ hHK₀, induce_union_edges_of_upperBound hGK hHK]
    · intro u hu
      have huK : u ∈ K.internal ∩ (G.internal ∪ H.internal) := hIK.symm ▸ (hIK₀ ▸ hu)
      rw [K₀.induce_state_of_mem _ hu, K.induce_state_of_mem _ huK]
      rcases hu.2 with huG | huH
      · rw [← state_eq_of_le hGK₀ huG, ← state_eq_of_le hGK huG]
      · rw [← state_eq_of_le hHK₀ huH, ← state_eq_of_le hHK huH]
  · exact (h ⟨K, hGK, hHK⟩).elim

/-- Whenever `G` and `H` are compatible, `G.join H` is the least upper bound of `G` and `H`. -/
theorem isJoin_join {G H : BorderedPortGraph V Pi Sigma} (h : Compatible G H) :
    IsJoin G H (G.join H) := by
  obtain ⟨K, hGK, hHK⟩ := h
  refine ⟨?_, ?_, fun M hGM hHM ↦ (join_eq_induce_of_upperBound hGM hHM).trans_le (M.induce_le _)⟩
  · rw [join_eq_induce_of_upperBound hGK hHK]
    conv_lhs => rw [le_iff_eq_induce_internal.mp hGK]
    exact induce_mono le_rfl Set.subset_union_left
  · rw [join_eq_induce_of_upperBound hGK hHK]
    conv_lhs => rw [le_iff_eq_induce_internal.mp hHK]
    exact induce_mono le_rfl Set.subset_union_right

/-- Left upper-bound projection `G ≤ G.join H` for compatible `G` and `H`. -/
theorem le_join_left {G H : BorderedPortGraph V Pi Sigma} (h : Compatible G H) : G ≤ G.join H :=
  (isJoin_join h).1

/-- Right upper-bound projection `H ≤ G.join H` for compatible `G` and `H`. -/
theorem le_join_right {G H : BorderedPortGraph V Pi Sigma} (h : Compatible G H) : H ≤ G.join H :=
  (isJoin_join h).2.1

/-- Least-upper-bound property `G.join H ≤ M` for any common upper bound `M` of `G` and `H`. -/
theorem join_le {G H M : BorderedPortGraph V Pi Sigma} (hGM : G ≤ M) (hHM : H ≤ M) :
    G.join H ≤ M :=
  (isJoin_join ⟨M, hGM, hHM⟩).2.2 M hGM hHM

/-- Commutativity of `join`. -/
theorem join_comm (G H : BorderedPortGraph V Pi Sigma) : G.join H = H.join G := by
  classical
  by_cases h : Compatible G H
  · have hj := isJoin_join h.symm
    exact (isJoin_join h).unique ⟨hj.2.1, hj.1, fun M hG hH ↦ hj.2.2 M hH hG⟩
  · have h' : ¬ Compatible H G := fun hHG ↦ h hHG.symm
    simp [join, h, h']

/-- Idempotence of `join`. -/
@[simp] theorem join_idem (G : BorderedPortGraph V Pi Sigma) : G.join G = G :=
  (isJoin_join (Compatible.of_le le_rfl)).unique ⟨le_rfl, le_rfl, fun _ h _ ↦ h⟩

/-- Right identity of `empty` for `join`. -/
@[simp] theorem join_empty_right (G : BorderedPortGraph V Pi Sigma) : G.join empty = G :=
  (isJoin_join ⟨G, le_rfl, empty_le G⟩).unique ⟨le_rfl, empty_le G, fun _ h _ ↦ h⟩

/-- Left identity of `empty` for `join`. -/
@[simp] theorem join_empty_left (G : BorderedPortGraph V Pi Sigma) : empty.join G = G := by
  rw [join_comm, join_empty_right]

/-- Internal vertices of `G.join H` for compatible `G` and `H`. -/
@[simp, grind =] theorem join_internal {G H : BorderedPortGraph V Pi Sigma} (h : Compatible G H) :
    (G.join H).internal = G.internal ∪ H.internal := by
  obtain ⟨K, hGK, hHK⟩ := h
  rw [join_eq_induce_of_upperBound hGK hHK, induce_internal]
  exact Set.inter_eq_right.mpr
    (Set.union_subset (internal_subset_of_le hGK) (internal_subset_of_le hHK))

/-- Edges of `G.join H` for compatible `G` and `H`. -/
@[simp, grind =] theorem join_edges {G H : BorderedPortGraph V Pi Sigma} (h : Compatible G H) :
    (G.join H).edges = G.edges ∪ H.edges := by
  obtain ⟨K, hGK, hHK⟩ := h
  rw [join_eq_induce_of_upperBound hGK hHK, induce_union_edges_of_upperBound hGK hHK]

/-- Border vertices of `G.join H` for compatible `G` and `H`. -/
@[simp, grind =] theorem join_border {G H : BorderedPortGraph V Pi Sigma} (h : Compatible G H) :
    (G.join H).border = (G.border ∪ H.border) \ (G.internal ∪ H.internal) := by
  ext w
  rw [mem_border_iff, join_internal h, join_edges h]
  simp only [Set.mem_sdiff, Set.mem_union, not_or]
  constructor
  · rintro ⟨⟨hwG, hwH⟩, e, heG | heH, rfl | rfl⟩
    · exact ⟨Or.inl ((G.edges_mem_verts heG).1.resolve_left hwG), hwG, hwH⟩
    · exact ⟨Or.inl ((G.edges_mem_verts heG).2.resolve_left hwG), hwG, hwH⟩
    · exact ⟨Or.inr ((H.edges_mem_verts heH).1.resolve_left hwH), hwG, hwH⟩
    · exact ⟨Or.inr ((H.edges_mem_verts heH).2.resolve_left hwH), hwG, hwH⟩
  · rintro ⟨hwGB | hwHB, hwG, hwH⟩
    · obtain ⟨e, heG, hew⟩ := G.border_attached hwGB
      exact ⟨⟨hwG, hwH⟩, e, Or.inl heG, hew⟩
    · obtain ⟨e, heH, hew⟩ := H.border_attached hwHB
      exact ⟨⟨hwG, hwH⟩, e, Or.inr heH, hew⟩

/-- Total vertex set of `G.join H` for compatible `G` and `H`. -/
@[simp, grind =] theorem join_verts {G H : BorderedPortGraph V Pi Sigma} (h : Compatible G H) :
    (G.join H).verts = G.verts ∪ H.verts := by
  rw [verts_def, join_internal h, join_border h]
  ext u; simp only [Set.mem_union, Set.mem_sdiff, mem_verts_iff, not_or]; tauto

/-- State preservation on `G.internal` in `G.join H`. -/
theorem join_state_left {G H : BorderedPortGraph V Pi Sigma} (h : Compatible G H) {u : V}
    (hu : u ∈ G.internal) : (G.join H).state u = G.state u :=
  (state_eq_of_le (isJoin_join h).1 hu).symm

/-- State preservation on `H.internal` in `G.join H`. -/
theorem join_state_right {G H : BorderedPortGraph V Pi Sigma} (h : Compatible G H) {u : V}
    (hu : u ∈ H.internal) : (G.join H).state u = H.state u :=
  (state_eq_of_le (isJoin_join h).2.1 hu).symm

/-- Inducing on a vertex subset `U` distributes over compatible joins. -/
theorem induce_join {G H : BorderedPortGraph V Pi Sigma} (h : Compatible G H) (U : Set V) :
    (G.join H).induce U = (G.induce U).join (H.induce U) := by
  obtain ⟨K, hGK, hHK⟩ := h
  rw [join_eq_induce_of_upperBound hGK hHK, induce_induce,
    join_eq_induce_of_upperBound (induce_mono hGK Set.Subset.rfl)
      (induce_mono hHK Set.Subset.rfl),
    induce_induce, induce_internal, induce_internal]
  congr 1; ext x; simp only [Set.mem_inter_iff, Set.mem_union]; tauto

/-- Monotonicity of `join` under `≤` when the upper pair is compatible. -/
theorem join_mono {G₁ G₂ H₁ H₂ : BorderedPortGraph V Pi Sigma}
    (h₁ : G₁ ≤ G₂) (h₂ : H₁ ≤ H₂) (h : Compatible G₂ H₂) : G₁.join H₁ ≤ G₂.join H₂ := by
  have hj := isJoin_join h
  exact (isJoin_join ⟨G₂.join H₂, h₁.trans hj.1, h₂.trans hj.2.1⟩).2.2
    (G₂.join H₂) (h₁.trans hj.1) (h₂.trans hj.2.1)

/-- Canonical complementary splitting: `G.induce U` and `G.induce Uᶜ` are compatible and their
join recovers `G`. -/
theorem compatible_induce_compl (G : BorderedPortGraph V Pi Sigma) (U : Set V) :
    Compatible (G.induce U) (G.induce Uᶜ) ∧ (G.induce U).join (G.induce Uᶜ) = G := by
  refine ⟨⟨G, G.induce_le U, G.induce_le Uᶜ⟩, ?_⟩
  rw [join_eq_induce_of_upperBound (G.induce_le U) (G.induce_le Uᶜ), induce_internal,
    induce_internal, ← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ,
    G.induce_internal_eq_self]

/-- Equivariance of `join` under vertex equivalences `φ : V ≃ W`. -/
theorem mapEquiv_join {W : Type*} (φ : V ≃ W) (G H : BorderedPortGraph V Pi Sigma) :
    (G.join H).mapEquiv φ = (G.mapEquiv φ).join (H.mapEquiv φ) := by
  classical
  by_cases h : Compatible G H
  · obtain ⟨K, hGK, hHK⟩ := h
    rw [join_eq_induce_of_upperBound hGK hHK, mapEquiv_induce, Set.image_union,
      ← mapEquiv_internal, ← mapEquiv_internal,
      join_eq_induce_of_upperBound (mapEquiv_mono φ hGK) (mapEquiv_mono φ hHK)]
  · have h' : ¬ Compatible (G.mapEquiv φ) (H.mapEquiv φ) := fun ⟨K', hGK', hHK'⟩ ↦
      h ⟨K'.mapEquiv φ.symm, by simpa using mapEquiv_mono φ.symm hGK',
        by simpa using mapEquiv_mono φ.symm hHK'⟩
    simp [join, h, h']

private theorem cross_port_saturated {G H : BorderedPortGraph V Pi Sigma}
    (hdisj : Disjoint G.internal H.internal)
    (hcohG : ∀ e ∈ G.edges, (e.1.vertex ∈ H.internal ∨ e.2.vertex ∈ H.internal) → e ∈ H.edges)
    (hcohH : ∀ e ∈ H.edges, (e.1.vertex ∈ G.internal ∨ e.2.vertex ∈ G.internal) → e ∈ G.edges)
    (hport : ∀ v ∈ G.border ∩ H.border, ∀ p : Pi,
      ¬ ((∃ q, (⟨v, p⟩, q) ∈ G.edges ∨ (q, ⟨v, p⟩) ∈ G.edges) ∧
         (∃ q, (⟨v, p⟩, q) ∈ H.edges ∨ (q, ⟨v, p⟩) ∈ H.edges)))
    {e₁ e₂ : PortRef V Pi × PortRef V Pi} (he₁ : e₁ ∈ G.edges) (he₂ : e₂ ∈ H.edges) :
    e₁.1 ≠ e₂.2 ∧ (e₁.1 = e₂.1 → e₁.2 = e₂.2) ∧ (e₁.2 = e₂.2 → e₁.1 = e₂.1) := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · rcases G.edges_mem_verts he₁ |>.1 with hvGI | hvGB <;>
      rcases (heq ▸ (H.edges_mem_verts he₂).2 : e₁.1.vertex ∈ H.verts) with hvHI | hvHB
    · exact Set.disjoint_left.mp hdisj hvGI hvHI
    · exact G.fst_ne_snd he₁ (hcohH e₂ he₂ (Or.inr (heq ▸ hvGI))) heq
    · exact H.fst_ne_snd (hcohG e₁ he₁ (Or.inl hvHI)) he₂ heq
    · exact hport e₁.1.vertex ⟨hvGB, hvHB⟩ e₁.1.port
        ⟨⟨e₁.2, Or.inl he₁⟩, ⟨e₂.1, Or.inr (heq ▸ he₂)⟩⟩
  · rcases G.edges_mem_verts he₁ |>.1 with hvGI | hvGB <;>
      rcases (heq ▸ (H.edges_mem_verts he₂).1 : e₁.1.vertex ∈ H.verts) with hvHI | hvHB
    · exact (Set.disjoint_left.mp hdisj hvGI hvHI).elim
    · exact (G.port_saturated he₁ (hcohH e₂ he₂ (Or.inl (heq ▸ hvGI)))).2.mp heq
    · exact (H.port_saturated (hcohG e₁ he₁ (Or.inl hvHI)) he₂).2.mp heq
    · exact (hport e₁.1.vertex ⟨hvGB, hvHB⟩ e₁.1.port
        ⟨⟨e₁.2, Or.inl he₁⟩, ⟨e₂.2, Or.inl (heq ▸ he₂)⟩⟩).elim
  · rcases G.edges_mem_verts he₁ |>.2 with hvGI | hvGB <;>
      rcases (heq ▸ (H.edges_mem_verts he₂).2 : e₁.2.vertex ∈ H.verts) with hvHI | hvHB
    · exact (Set.disjoint_left.mp hdisj hvGI hvHI).elim
    · exact (G.port_saturated he₁ (hcohH e₂ he₂ (Or.inr (heq ▸ hvGI)))).2.mpr heq
    · exact (H.port_saturated (hcohG e₁ he₁ (Or.inr hvHI)) he₂).2.mpr heq
    · exact (hport e₁.2.vertex ⟨hvGB, hvHB⟩ e₁.2.port
        ⟨⟨e₁.1, Or.inr he₁⟩, ⟨e₂.1, Or.inr (heq ▸ he₂)⟩⟩).elim

/-- Local compatibility criterion for bordered port digraphs with disjoint internal vertex sets:
`Compatible G H` holds if and only if border-crossing edges between `G` and `H` are coherent and
no port at a shared border vertex `v ∈ G.border ∩ H.border` is incident to edges of both `G` and
`H`. -/
theorem compatible_iff_of_disjoint_internal {G H : BorderedPortGraph V Pi Sigma}
    (hdisj : Disjoint G.internal H.internal) :
    Compatible G H ↔
      (∀ e ∈ G.edges, (e.1.vertex ∈ H.internal ∨ e.2.vertex ∈ H.internal) → e ∈ H.edges) ∧
      (∀ e ∈ H.edges, (e.1.vertex ∈ G.internal ∨ e.2.vertex ∈ G.internal) → e ∈ G.edges) ∧
      (∀ v ∈ G.border ∩ H.border, ∀ p : Pi,
        ¬ ((∃ q, (⟨v, p⟩, q) ∈ G.edges ∨ (q, ⟨v, p⟩) ∈ G.edges) ∧
           (∃ q, (⟨v, p⟩, q) ∈ H.edges ∨ (q, ⟨v, p⟩) ∈ H.edges))) := by
  classical
  constructor
  · rintro ⟨K, hGK, hHK⟩
    refine ⟨fun e heG heH ↦ ?_, fun e heH heG ↦ ?_, ?_⟩
    · rw [le_iff_eq_induce_internal.mp hHK, induce_edges,
        Set.inter_eq_right.mpr (internal_subset_of_le hHK)]
      exact ⟨edges_subset_of_le hGK heG, heH⟩
    · rw [le_iff_eq_induce_internal.mp hGK, induce_edges,
        Set.inter_eq_right.mpr (internal_subset_of_le hGK)]
      exact ⟨edges_subset_of_le hHK heH, heG⟩
    · rintro v ⟨hvGB, hvHB⟩ p ⟨⟨q₁, hq₁ | hq₁⟩, ⟨q₂, hq₂ | hq₂⟩⟩
      · have heq := K.eq_of_fst_eq (edges_subset_of_le hGK hq₁) (edges_subset_of_le hHK hq₂) rfl
        have hG2 := (G.edges_not_both_border hq₁).resolve_left
          (G.not_mem_internal_of_mem_border hvGB)
        have hH2 := (H.edges_not_both_border hq₂).resolve_left
          (H.not_mem_internal_of_mem_border hvHB)
        exact Set.disjoint_left.mp hdisj hG2 (congrArg (·.2.vertex) heq ▸ hH2)
      · exact K.fst_ne_snd (edges_subset_of_le hGK hq₁) (edges_subset_of_le hHK hq₂) rfl
      · exact K.fst_ne_snd (edges_subset_of_le hHK hq₂) (edges_subset_of_le hGK hq₁) rfl
      · have heq := K.eq_of_snd_eq (edges_subset_of_le hGK hq₁) (edges_subset_of_le hHK hq₂) rfl
        have hG1 := (G.edges_not_both_border hq₁).resolve_right
          (G.not_mem_internal_of_mem_border hvGB)
        have hH1 := (H.edges_not_both_border hq₂).resolve_right
          (H.not_mem_internal_of_mem_border hvHB)
        exact Set.disjoint_left.mp hdisj hG1 (congrArg (·.1.vertex) heq ▸ hH1)
  · rintro ⟨hcohG, hcohH, hport⟩
    let Kraw : PortGraph V Pi Sigma :=
      { internal := G.internal ∪ H.internal
        border := (G.border ∪ H.border) \ (G.internal ∪ H.internal)
        edges := G.edges ∪ H.edges
        state := fun u ↦ if u ∈ G.internal then G.state u else H.state u }
    have hKverts : Kraw.verts = G.verts ∪ H.verts := by
      ext u; simp only [Kraw, PortGraph.verts_def, Set.mem_union, Set.mem_sdiff, mem_verts_iff,
        not_or]; tauto
    have hport' : ∀ v ∈ H.border ∩ G.border, ∀ p : Pi,
        ¬ ((∃ q, (⟨v, p⟩, q) ∈ H.edges ∨ (q, ⟨v, p⟩) ∈ H.edges) ∧
           (∃ q, (⟨v, p⟩, q) ∈ G.edges ∨ (q, ⟨v, p⟩) ∈ G.edges)) :=
      fun v ⟨hvH, hvG⟩ p ⟨hH, hG⟩ ↦ hport v ⟨hvG, hvH⟩ p ⟨hG, hH⟩
    have hKis : IsBorderedPortGraph Kraw := by
      refine ⟨?_, disjoint_sdiff_self_right, ?_, ?_, ?_, ?_⟩
      · intro u hu
        simp only [Kraw, Set.mem_union, not_or] at hu
        exact (ite_eq_right_iff.mpr fun h ↦ (hu.1 h).elim).trans (H.state_eq_none hu.2)
      · rintro e (heG | heH)
        · exact ⟨hKverts ▸ Or.inl (G.edges_mem_verts heG).1,
            hKverts ▸ Or.inl (G.edges_mem_verts heG).2⟩
        · exact ⟨hKverts ▸ Or.inr (H.edges_mem_verts heH).1,
            hKverts ▸ Or.inr (H.edges_mem_verts heH).2⟩
      · rintro e (heG | heH)
        · exact (G.edges_not_both_border heG).imp Or.inl Or.inl
        · exact (H.edges_not_both_border heH).imp Or.inr Or.inr
      · rintro u ⟨huGB | huHB, _⟩
        · obtain ⟨e, heG, hue⟩ := G.border_attached huGB; exact ⟨e, Or.inl heG, hue⟩
        · obtain ⟨e, heH, hue⟩ := H.border_attached huHB; exact ⟨e, Or.inr heH, hue⟩
      · rintro e₁ (he₁ | he₁) e₂ (he₂ | he₂)
        · exact G.port_saturated he₁ he₂
        · have hc := cross_port_saturated hdisj hcohG hcohH hport he₁ he₂
          exact ⟨hc.1, hc.2.1, hc.2.2⟩
        · have hc := cross_port_saturated hdisj.symm hcohH hcohG hport' he₁ he₂
          exact ⟨hc.1, hc.2.1, hc.2.2⟩
        · exact H.port_saturated he₁ he₂
    let K : BorderedPortGraph V Pi Sigma := ⟨Kraw, hKis⟩
    refine ⟨K, ⟨G.internal, ?_⟩, ⟨H.internal, ?_⟩⟩
    · apply ext_of_internal_edges
      · exact (Set.inter_eq_right.mpr Set.subset_union_left).symm
      · ext e
        simp only [induce_edges, show K.internal = G.internal ∪ H.internal from rfl,
          show K.edges = G.edges ∪ H.edges from rfl,
          Set.inter_eq_right.mpr Set.subset_union_left, Set.mem_ofPred_eq, Set.mem_union]
        exact ⟨fun heG ↦ ⟨Or.inl heG, G.edges_not_both_border heG⟩,
          fun ⟨heGH, heGI⟩ ↦ heGH.elim id fun heH ↦ hcohH e heH heGI⟩
      · intro u hu
        rw [K.induce_state_of_mem _ ⟨Or.inl hu, hu⟩]
        exact (ite_eq_left_iff.mpr fun h ↦ (h hu).elim).symm
    · apply ext_of_internal_edges
      · exact (Set.inter_eq_right.mpr Set.subset_union_right).symm
      · ext e
        simp only [induce_edges, show K.internal = G.internal ∪ H.internal from rfl,
          show K.edges = G.edges ∪ H.edges from rfl,
          Set.inter_eq_right.mpr Set.subset_union_right, Set.mem_ofPred_eq, Set.mem_union]
        exact ⟨fun heH ↦ ⟨Or.inr heH, H.edges_not_both_border heH⟩,
          fun ⟨heGH, heHI⟩ ↦ heGH.elim (fun heG ↦ hcohG e heG heHI) id⟩
      · intro u hu
        rw [K.induce_state_of_mem _ ⟨Or.inr hu, hu⟩]
        have huNotG : u ∉ G.internal := Set.disjoint_right.mp hdisj hu
        exact (ite_eq_right_iff.mpr fun h ↦ (huNotG h).elim).symm

end Join

end BorderedPortGraph

end PortGraph

section Witnesses

/-- Concrete benchmark on `Fin 3` with 2-element port alphabet `Bool`:
1. A 3-vertex bordered port digraph `G` (internal `{0, 1}`, border `{2}`) decomposes along `{0}`
   into two proper non-empty induced subgraphs `G.induce {0}` and `G.induce {0}ᶜ` whose join
   recovers `G`;
2. Two 1-edge bordered port digraphs `G₁, G₂` with disjoint internal sets `{0}` and `{1}` sharing
   target port `⟨2, true⟩` on border vertex `2` are incompatible (`¬ Compatible G₁ G₂`). -/
theorem exists_fin_three_borderedPortGraph_split :
    (∃ G : PortGraph.BorderedPortGraph (Fin 3) Bool Bool,
      G.verts = Set.univ ∧
      G.induce {0} ≠ PortGraph.BorderedPortGraph.empty ∧
      G.induce {0} ≠ G ∧
      G.induce ({0} : Set (Fin 3))ᶜ ≠ PortGraph.BorderedPortGraph.empty ∧
      G.induce ({0} : Set (Fin 3))ᶜ ≠ G ∧
      PortGraph.BorderedPortGraph.Compatible (G.induce {0}) (G.induce ({0} : Set (Fin 3))ᶜ) ∧
      (G.induce {0}).join (G.induce ({0} : Set (Fin 3))ᶜ) = G) ∧
    (∃ G₁ G₂ : PortGraph.BorderedPortGraph (Fin 3) Bool Bool,
      Disjoint G₁.internal G₂.internal ∧
      ¬ PortGraph.BorderedPortGraph.Compatible G₁ G₂) := by
  let e₀₁ : PortRef (Fin 3) Bool × PortRef (Fin 3) Bool := (⟨0, false⟩, ⟨1, true⟩)
  let e₁₂ : PortRef (Fin 3) Bool × PortRef (Fin 3) Bool := (⟨1, false⟩, ⟨2, true⟩)
  let e₀₂ : PortRef (Fin 3) Bool × PortRef (Fin 3) Bool := (⟨0, false⟩, ⟨2, true⟩)
  let G : PortGraph.BorderedPortGraph (Fin 3) Bool Bool :=
    ⟨{ internal := {0, 1}, border := {2}, edges := {e₀₁, e₁₂}
       state := fun u ↦ if u = 0 then some true else if u = 1 then some false else none }, by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
        simp [hu.1, hu.2]
      · rw [Set.disjoint_left]; rintro u (rfl | rfl) hu <;> simp at hu
      · rintro e (rfl | rfl) <;> simp [PortGraph.verts_def, e₀₁, e₁₂]
      · rintro e (rfl | rfl) <;> simp [e₀₁, e₁₂]
      · rintro u rfl; exact ⟨e₁₂, Or.inr rfl, Or.inr rfl⟩
      · rintro e₁ (rfl | rfl) e₂ (rfl | rfl) <;> decide⟩
  let G₁ : PortGraph.BorderedPortGraph (Fin 3) Bool Bool :=
    ⟨{ internal := {0}, border := {2}, edges := {e₀₂}
       state := fun u ↦ if u = 0 then some true else none }, by
      refine ⟨fun u hu ↦ ?_, by simp, ?_, ?_, ?_, ?_⟩
      · rw [Set.mem_singleton_iff] at hu; simp [hu]
      · rintro e rfl; simp [PortGraph.verts_def, e₀₂]
      · rintro e rfl; simp [e₀₂]
      · rintro u rfl; exact ⟨e₀₂, rfl, Or.inr rfl⟩
      · rintro e₁ rfl e₂ rfl; decide⟩
  let G₂ : PortGraph.BorderedPortGraph (Fin 3) Bool Bool :=
    ⟨{ internal := {1}, border := {2}, edges := {e₁₂}
       state := fun u ↦ if u = 1 then some false else none }, by
      refine ⟨fun u hu ↦ ?_, by simp, ?_, ?_, ?_, ?_⟩
      · rw [Set.mem_singleton_iff] at hu; simp [hu]
      · rintro e rfl; simp [PortGraph.verts_def, e₁₂]
      · rintro e rfl; simp [e₁₂]
      · rintro u rfl; exact ⟨e₁₂, rfl, Or.inr rfl⟩
      · rintro e₁ rfl e₂ rfl; decide⟩
  have hdisj : Disjoint G₁.internal G₂.internal := by
    change Disjoint ({0} : Set (Fin 3)) {1}; simp
  refine ⟨⟨G, ?_, ?_, ?_, ?_, ?_, (G.compatible_induce_compl {0}).1,
    (G.compatible_induce_compl {0}).2⟩, ⟨G₁, G₂, hdisj, ?_⟩⟩
  · ext u
    change u ∈ ({0, 1} : Set (Fin 3)) ∪ {2} ↔ u ∈ Set.univ
    fin_cases u <;> decide
  · intro h
    have hmem : (0 : Fin 3) ∈ (G.induce {0}).internal := ⟨Or.inl rfl, rfl⟩
    rw [h] at hmem; exact hmem
  · intro h
    have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := (G.induce_eq_self_iff {0}).mp h (Or.inr rfl)
    simp at h1
  · intro h
    have hmem : (1 : Fin 3) ∈ (G.induce ({0} : Set (Fin 3))ᶜ).internal :=
      ⟨Or.inr rfl, by decide⟩
    rw [h] at hmem; exact hmem
  · exact fun h ↦ (G.induce_eq_self_iff ({0} : Set (Fin 3))ᶜ).mp h (Or.inl rfl) rfl
  · rw [PortGraph.BorderedPortGraph.compatible_iff_of_disjoint_internal hdisj]
    rintro ⟨-, -, hport⟩
    exact hport 2 ⟨rfl, rfl⟩ true ⟨⟨⟨0, false⟩, Or.inr rfl⟩, ⟨⟨1, false⟩, Or.inr rfl⟩⟩

end Witnesses

end Digraph
