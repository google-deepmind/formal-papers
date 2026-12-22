/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphMinor.PlacementCopRobber.Partitions
public import TauCeti.Combinatorics.Graph.Connectivity.Component

import Mathlib.Combinatorics.Graph.Delete
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic

/-!
# Edge Component Graphs and Edge Components

This module develops the edge component graph $H^X$ of a multigraph $H$ relative to a vertex
subset $X \subseteq V(H)$, its edge and connected-component bijections, and the induced edge
components $\gamma^X_e \subseteq E(H)$ following Adler and Fluck (2024), formalized over
universe-polymorphic carrier types under standard Lean axioms:

1. **The edge component graph $H^X$**: `SimpleGraph.PlacementCopRobber.EdgeCompVert` and
   `SimpleGraph.PlacementCopRobber.edgeComponentGraph` form the disjoint union of two-endpoint
   blocks for each edge in $H[X]$ and closed-neighborhood blocks $V(C) \cup N_H(V(C))$ for each
   connected component $C$ of $H \setminus X$, together with the natural edge bijection
   `SimpleGraph.PlacementCopRobber.edgeComponentGraphEdgeEquiv` onto $E(H)$ and the component
   decomposition `SimpleGraph.PlacementCopRobber.edgeComponentGraphComponentEquiv`.
2. **Edge components $\gamma^X_e$**: `SimpleGraph.PlacementCopRobber.edgeComponent` collects the
   edges in the connected component of $H^X$ containing $e$, together with its block evaluations,
   partitioning property, walk characterization, subset reverse-monotonicity, and vertex boundary
   inclusion $\delta_H(\gamma^X_e) \subseteq X$.

## Main declarations

* Edge component graph $H^X$: `SimpleGraph.PlacementCopRobber.EdgeCompVert`,
  `SimpleGraph.PlacementCopRobber.EdgeCompVert.val`,
  `SimpleGraph.PlacementCopRobber.EdgeCompVert.val_inSet`,
  `SimpleGraph.PlacementCopRobber.EdgeCompVert.val_comp`,
  `SimpleGraph.PlacementCopRobber.edgeComponentGraph`,
  `SimpleGraph.PlacementCopRobber.vertexSet_edgeComponentGraph`,
  `SimpleGraph.PlacementCopRobber.edgeSet_edgeComponentGraph`,
  `SimpleGraph.PlacementCopRobber.edgeComponentGraphEdgeEquiv`,
  `SimpleGraph.PlacementCopRobber.edgeComponentGraphEdgeEquiv_apply`,
  `SimpleGraph.PlacementCopRobber.edgeComponentGraphEdgeEquiv_symm_apply`,
  `SimpleGraph.PlacementCopRobber.edgeComponentGraph_isLink_inSet_iff`,
  `SimpleGraph.PlacementCopRobber.edgeComponentGraph_isLink_comp_iff`,
  `SimpleGraph.PlacementCopRobber.not_edgeComponentGraph_isLink_inSet_comp`,
  `SimpleGraph.PlacementCopRobber.not_edgeComponentGraph_isLink_comp_inSet`,
  `SimpleGraph.PlacementCopRobber.edgeComponentGraph_def`.
* Blocks and component decomposition: `SimpleGraph.PlacementCopRobber.inSetBlockVerts`,
  `SimpleGraph.PlacementCopRobber.inSetBlockVerts_def`,
  `SimpleGraph.PlacementCopRobber.mem_inSetBlockVerts_iff`,
  `SimpleGraph.PlacementCopRobber.compBlockVerts`,
  `SimpleGraph.PlacementCopRobber.compBlockVerts_def`,
  `SimpleGraph.PlacementCopRobber.mem_compBlockVerts_iff`,
  `SimpleGraph.PlacementCopRobber.edgeComponentGraph_reachable_iff`,
  `SimpleGraph.PlacementCopRobber.isConnectedComponentOf_inSetBlock`,
  `SimpleGraph.PlacementCopRobber.isConnectedComponentOf_compBlock`,
  `SimpleGraph.PlacementCopRobber.edgeComponentGraphComponentEquiv`,
  `SimpleGraph.PlacementCopRobber.edgeComponentGraphComponentEquiv_inl`,
  `SimpleGraph.PlacementCopRobber.edgeComponentGraphComponentEquiv_inr`,
  `SimpleGraph.PlacementCopRobber.edgeSet_inSetBlock`,
  `SimpleGraph.PlacementCopRobber.edgeSet_compBlock`.
* Edge components $\gamma^X_e$: `SimpleGraph.PlacementCopRobber.edgeComponent`,
  `SimpleGraph.PlacementCopRobber.edgeComponent_def`,
  `SimpleGraph.PlacementCopRobber.mem_edgeComponent_iff_exists_component`,
  `SimpleGraph.PlacementCopRobber.edgeComponent_subset_edgeSet`,
  `SimpleGraph.PlacementCopRobber.edgeComponent_eq_empty_of_notMem`,
  `SimpleGraph.PlacementCopRobber.mem_edgeComponent_self`,
  `SimpleGraph.PlacementCopRobber.edgeComponent_eq_singleton_of_captured`,
  `SimpleGraph.PlacementCopRobber.edgeComponent_eq_comp_of_not_captured`,
  `SimpleGraph.PlacementCopRobber.edgeComponent_eq_of_mem`,
  `SimpleGraph.PlacementCopRobber.disjoint_or_eq_edgeComponent`,
  `SimpleGraph.PlacementCopRobber.mem_edgeSet_of_mem_edgeComponent`,
  `SimpleGraph.PlacementCopRobber.mem_edgeComponent_iff_exists_walk`,
  `SimpleGraph.PlacementCopRobber.edgeComponent_mono_of_subset`,
  `SimpleGraph.PlacementCopRobber.edgeBoundary_edgeComponent_subset`.
-/

public section

namespace SimpleGraph.PlacementCopRobber

open Set
open scoped Graph Sym2

/-! ### 1. Edge component graph $H^X$ -/

/-- Vertices of the edge component graph $H^X$: disjoint union of endpoint copies for each edge
in $H[X]$, and copies of $V(C) \cup N_H(V(C))$ for each connected component $C$ of
$H \setminus X$. -/
inductive EdgeCompVert {V β : Type*} (H : Graph V β) (X : Set V) : Type _ where
  /-- Copy of an endpoint `v` of an edge `e` in `H.induce X`. -/
  | inSet (e : {e : β // e ∈ E(H.induce X)}) (v : {v : V // H.Inc e.val v})
  /-- Copy of a vertex `v` in `V(C) ∪ N_H(V(C))` for a component `C` of `H.deleteVerts X`. -/
  | comp (C : (H.deleteVerts X).ConnectedComponent)
      (v : {v : V // v ∈ V(C.val) ∨ (v ∈ V(H) ∧ ∃ w ∈ V(C.val), H.Adj v w)})

/-- Underlying vertex of `H` represented by a vertex of `EdgeCompVert H X`. -/
def EdgeCompVert.val {V β : Type*} {H : Graph V β} {X : Set V} : EdgeCompVert H X → V
  | .inSet _ v => v.val
  | .comp _ v => v.val

/-- The underlying vertex of `EdgeCompVert.inSet e v` is `v.1`. -/
@[simp, grind =]
theorem EdgeCompVert.val_inSet {V β : Type*} {H : Graph V β} {X : Set V}
    (e : {e : β // e ∈ E(H.induce X)}) (v : {v : V // H.Inc e.val v}) :
    (EdgeCompVert.inSet (H := H) (X := X) e v).val = v.val := by rfl

/-- The underlying vertex of `EdgeCompVert.comp C v` is `v.1`. -/
@[simp, grind =]
theorem EdgeCompVert.val_comp {V β : Type*} {H : Graph V β} {X : Set V}
    (C : (H.deleteVerts X).ConnectedComponent)
    (v : {v : V // v ∈ V(C.val) ∨ (v ∈ V(H) ∧ ∃ w ∈ V(C.val), H.Adj v w)}) :
    (EdgeCompVert.comp (H := H) (X := X) C v).val = v.val := by rfl

/-- Link relation in the edge component graph $H^X$. -/
private def edgeCompIsLink {V β : Type*} (H : Graph V β) (X : Set V) (e : β) :
    EdgeCompVert H X → EdgeCompVert H X → Prop
  | .inSet e₁ u₁, .inSet e₂ u₂ => e₁.val = e ∧ e₂.val = e ∧ H.IsLink e u₁.val u₂.val
  | .comp C₁ u₁, .comp C₂ u₂ =>
    C₁ = C₂ ∧ H.IsLink e u₁.val u₂.val ∧ (u₁.val ∈ V(C₁.val) ∨ u₂.val ∈ V(C₁.val))
  | _, _ => False

private theorem notMem_of_mem_comp {V β : Type*} {H : Graph V β} {X : Set V}
    {C : (H.deleteVerts X).ConnectedComponent} {z : V} (hz : z ∈ V(C.val)) : z ∉ X := by
  have hz' : z ∈ V(H.deleteVerts X) := C.property.le.vertexSet_mono hz
  rw [Graph.vertexSet_deleteVerts] at hz'
  exact hz'.2

private theorem not_mem_edgeSet_induce_of_isLink_notMem {V β : Type*} {H : Graph V β}
    {X : Set V} {e : β} {x y : V} (h : H.IsLink e x y) (hxy : x ∉ X ∨ y ∉ X) :
    e ∉ E(H.induce X) := by
  intro he
  rw [Graph.edgeSet_induce] at he
  obtain ⟨a, b, hab, ha, hb⟩ := he
  rcases h.eq_and_eq_or_eq_and_eq hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hxy.elim (fun hx ↦ hx ha) (fun hy ↦ hy hb)
  · exact hxy.elim (fun hx ↦ hx hb) (fun hy ↦ hy ha)

private theorem connectedComponent_eq_of_isLink_mem {V β : Type*} {H : Graph V β} {X : Set V}
    {C₁ C₂ : (H.deleteVerts X).ConnectedComponent} {e : β} {x y x' y' : V}
    (h : H.IsLink e x y) (h' : H.IsLink e x' y')
    (hmem₁ : x ∈ V(C₁.val) ∨ y ∈ V(C₁.val)) (hmem₂ : x' ∈ V(C₂.val) ∨ y' ∈ V(C₂.val)) :
    C₁ = C₂ := by
  have lift_both : ∀ {C : (H.deleteVerts X).ConnectedComponent} {a b : V},
      H.IsLink e a b → a ∈ V(C.val) → b ∈ V(C.val) ∨ b ∈ X := by
    intro C a b hab ha
    by_cases hb : b ∈ X
    · exact Or.inr hb
    · have hdel : (H.deleteVerts X).IsLink e a b :=
        (Graph.deleteVerts_isLink H X).mpr ⟨hab, notMem_of_mem_comp ha, hb⟩
      exact Or.inl ((C.property.isClosedSubgraph.mem_iff_of_isLink hdel).mp ha)
  have hC₁ : x ∈ V(C₁.val) ∨ x ∈ X := hmem₁.elim Or.inl fun hy ↦ lift_both h.symm hy
  have hC₁' : y ∈ V(C₁.val) ∨ y ∈ X := hmem₁.elim (fun hx ↦ lift_both h hx) Or.inl
  rcases h.eq_and_eq_or_eq_and_eq h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hmem₂ with hx | hy
    · exact C₁.eq_of_mem_of_mem (hC₁.resolve_right (notMem_of_mem_comp hx)) hx
    · exact C₁.eq_of_mem_of_mem (hC₁'.resolve_right (notMem_of_mem_comp hy)) hy
  · rcases hmem₂ with hy | hx
    · exact C₁.eq_of_mem_of_mem (hC₁'.resolve_right (notMem_of_mem_comp hy)) hy
    · exact C₁.eq_of_mem_of_mem (hC₁.resolve_right (notMem_of_mem_comp hx)) hx

private theorem edgeCompIsLink_symm {V β : Type*} {H : Graph V β} {X : Set V} {e : β}
    {u v : EdgeCompVert H X} (h : edgeCompIsLink H X e u v) : edgeCompIsLink H X e v u := by
  cases u <;> cases v <;> simp only [edgeCompIsLink] at h ⊢
  · exact ⟨h.2.1, h.1, h.2.2.symm⟩
  · rcases h with ⟨rfl, hxy, hmem⟩
    exact ⟨rfl, hxy.symm, hmem.symm⟩

private theorem edgeCompIsLink_eq_or_eq {V β : Type*} {H : Graph V β} {X : Set V} {e : β}
    {u₁ u₂ v₁ v₂ : EdgeCompVert H X} (h₁ : edgeCompIsLink H X e u₁ u₂)
    (h₂ : edgeCompIsLink H X e v₁ v₂) : u₁ = v₁ ∨ u₁ = v₂ := by
  rcases u₁ with ⟨e₁, x₁⟩ | ⟨C₁, x₁⟩ <;> rcases u₂ with ⟨e₂, x₂⟩ | ⟨C₂, x₂⟩ <;>
    rcases v₁ with ⟨f₁, y₁⟩ | ⟨D₁, y₁⟩ <;> rcases v₂ with ⟨f₂, y₂⟩ | ⟨D₂, y₂⟩ <;>
    simp only [edgeCompIsLink] at h₁ h₂
  · rcases h₁ with ⟨he₁, -, h1⟩
    rcases h₂ with ⟨hf₁, hf₂, h2⟩
    rcases h1.eq_and_eq_or_eq_and_eq h2 with ⟨huv, _⟩ | ⟨huv, _⟩
    · have hef : e₁ = f₁ := Subtype.ext (he₁.trans hf₁.symm)
      subst hef
      exact Or.inl (congrArg (EdgeCompVert.inSet e₁) (Subtype.ext huv))
    · have hef : e₁ = f₂ := Subtype.ext (he₁.trans hf₂.symm)
      subst hef
      exact Or.inr (congrArg (EdgeCompVert.inSet e₁) (Subtype.ext huv))
  · rcases h₁ with ⟨rfl, -, _⟩
    rcases h₂ with ⟨-, h2, hmem⟩
    have hnot := not_mem_edgeSet_induce_of_isLink_notMem h2
      (hmem.imp notMem_of_mem_comp notMem_of_mem_comp)
    exact (hnot e₁.property).elim
  · rcases h₁ with ⟨-, h1, hmem⟩
    rcases h₂ with ⟨rfl, -, _⟩
    have hnot := not_mem_edgeSet_induce_of_isLink_notMem h1
      (hmem.imp notMem_of_mem_comp notMem_of_mem_comp)
    exact (hnot f₁.property).elim
  · rcases h₁ with ⟨rfl, h1, hmem₁⟩
    rcases h₂ with ⟨rfl, h2, hmem₂⟩
    have hC := connectedComponent_eq_of_isLink_mem h1 h2 hmem₁ hmem₂
    subst hC
    rcases h1.eq_and_eq_or_eq_and_eq h2 with ⟨huv, _⟩ | ⟨huv, _⟩
    · left; exact congrArg (EdgeCompVert.comp _) (Subtype.ext huv)
    · right; exact congrArg (EdgeCompVert.comp _) (Subtype.ext huv)

/-- The edge component graph $H^X$ of a graph $H$ with respect to $X \subseteq V(H)$. -/
def edgeComponentGraph {V β : Type*} (H : Graph V β) (X : Set V) :
    Graph (EdgeCompVert H X) β where
  vertexSet := Set.univ
  edgeSet := E(H)
  IsLink := edgeCompIsLink H X
  isLink_symm _ _ := ⟨fun _ _ h ↦ edgeCompIsLink_symm h⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := edgeCompIsLink_eq_or_eq h₁ h₂
  edge_mem_iff_exists_isLink e := by
    constructor
    · intro he
      obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet he
      by_cases hx : x ∈ X
      · by_cases hy : y ∈ X
        · have he_ind : e ∈ E(H.induce X) := by
            rw [Graph.edgeSet_induce]
            exact ⟨x, y, hxy, hx, hy⟩
          exact ⟨.inSet ⟨e, he_ind⟩ ⟨x, hxy.inc_left⟩, .inSet ⟨e, he_ind⟩ ⟨y, hxy.inc_right⟩,
            rfl, rfl, hxy⟩
        · have hy_del : y ∈ V(H.deleteVerts X) := by
            rw [Graph.vertexSet_deleteVerts]
            exact ⟨hxy.right_mem, hy⟩
          let C := (H.deleteVerts X).connectedComponentOf y hy_del
          have hyC : y ∈ V(C.val) := Graph.mem_vertexSet_connectedComponentOf_self hy_del
          refine ⟨.comp C ⟨x, Or.inr ⟨hxy.left_mem, y, hyC, hxy.adj⟩⟩,
            .comp C ⟨y, Or.inl hyC⟩, rfl, hxy, Or.inr hyC⟩
      · have hx_del : x ∈ V(H.deleteVerts X) := by
          rw [Graph.vertexSet_deleteVerts]
          exact ⟨hxy.left_mem, hx⟩
        let C := (H.deleteVerts X).connectedComponentOf x hx_del
        have hxC : x ∈ V(C.val) := Graph.mem_vertexSet_connectedComponentOf_self hx_del
        by_cases hy : y ∈ X
        · refine ⟨.comp C ⟨x, Or.inl hxC⟩,
            .comp C ⟨y, Or.inr ⟨hxy.right_mem, x, hxC, hxy.symm.adj⟩⟩, rfl, hxy, Or.inl hxC⟩
        · have hdel : (H.deleteVerts X).IsLink e x y :=
            (Graph.deleteVerts_isLink H X).mpr ⟨hxy, hx, hy⟩
          have hyC : y ∈ V(C.val) := (C.property.isClosedSubgraph.mem_iff_of_isLink hdel).mp hxC
          exact ⟨.comp C ⟨x, Or.inl hxC⟩, .comp C ⟨y, Or.inl hyC⟩, rfl, hxy, Or.inl hxC⟩
    · rintro ⟨u, v, huv⟩
      cases u <;> cases v <;> simp only [edgeCompIsLink] at huv
      · exact huv.2.2.edge_mem
      · exact huv.2.1.edge_mem
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- Explicit vertex set of `edgeComponentGraph H X`. -/
@[simp, grind =]
theorem vertexSet_edgeComponentGraph {V β : Type*} (H : Graph V β) (X : Set V) :
    V(edgeComponentGraph H X) = Set.univ := by rfl

/-- Natural edge-set equality $E(H^X) = E(H)$. -/
@[simp, grind =]
theorem edgeSet_edgeComponentGraph {V β : Type*} (H : Graph V β) (X : Set V) :
    E(edgeComponentGraph H X) = E(H) := by rfl

/-- Natural bijection $\Psi : E(H^X) \simeq E(H)$ between edges of $H^X$ and edges of $H$. -/
def edgeComponentGraphEdgeEquiv {V β : Type*} (H : Graph V β) (X : Set V) :
    E(edgeComponentGraph H X) ≃ E(H) where
  toFun e := ⟨e.val, e.property⟩
  invFun e := ⟨e.val, e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Underlying edge label of `edgeComponentGraphEdgeEquiv H X e`. -/
@[simp, grind =]
theorem edgeComponentGraphEdgeEquiv_apply {V β : Type*} (H : Graph V β) (X : Set V)
    (e : E(edgeComponentGraph H X)) :
    (edgeComponentGraphEdgeEquiv H X e : β) = e.val := by rfl

/-- Underlying edge label of `(edgeComponentGraphEdgeEquiv H X).symm e`. -/
@[simp, grind =]
theorem edgeComponentGraphEdgeEquiv_symm_apply {V β : Type*} (H : Graph V β) (X : Set V)
    (e : E(H)) :
    ((edgeComponentGraphEdgeEquiv H X).symm e : β) = e.val := by rfl

/-- Link characterization in `edgeComponentGraph H X` between two `inSet` vertices. -/
@[simp, grind =]
theorem edgeComponentGraph_isLink_inSet_iff {V β : Type*} {H : Graph V β} {X : Set V} {e : β}
    {e₁ e₂ : {e : β // e ∈ E(H.induce X)}} {u₁ : {v : V // H.Inc e₁.val v}}
    {u₂ : {v : V // H.Inc e₂.val v}} :
    (edgeComponentGraph H X).IsLink e (.inSet e₁ u₁) (.inSet e₂ u₂) ↔
      e₁.val = e ∧ e₂.val = e ∧ H.IsLink e u₁.val u₂.val := by rfl

/-- Link characterization in `edgeComponentGraph H X` between two `comp` vertices. -/
@[simp, grind =]
theorem edgeComponentGraph_isLink_comp_iff {V β : Type*} {H : Graph V β} {X : Set V} {e : β}
    {C₁ C₂ : (H.deleteVerts X).ConnectedComponent}
    {u₁ : {v : V // v ∈ V(C₁.val) ∨ (v ∈ V(H) ∧ ∃ w ∈ V(C₁.val), H.Adj v w)}}
    {u₂ : {v : V // v ∈ V(C₂.val) ∨ (v ∈ V(H) ∧ ∃ w ∈ V(C₂.val), H.Adj v w)}} :
    (edgeComponentGraph H X).IsLink e (.comp C₁ u₁) (.comp C₂ u₂) ↔
      C₁ = C₂ ∧ H.IsLink e u₁.val u₂.val ∧ (u₁.val ∈ V(C₁.val) ∨ u₂.val ∈ V(C₁.val)) := by rfl

/-- No link in `edgeComponentGraph H X` connects an `inSet` vertex to a `comp` vertex. -/
@[simp]
theorem not_edgeComponentGraph_isLink_inSet_comp {V β : Type*} {H : Graph V β} {X : Set V}
    {e : β} {e₁ : {e : β // e ∈ E(H.induce X)}} {u₁ : {v : V // H.Inc e₁.val v}}
    {C₂ : (H.deleteVerts X).ConnectedComponent}
    {u₂ : {v : V // v ∈ V(C₂.val) ∨ (v ∈ V(H) ∧ ∃ w ∈ V(C₂.val), H.Adj v w)}} :
    ¬ (edgeComponentGraph H X).IsLink e (.inSet e₁ u₁) (.comp C₂ u₂) := id

/-- No link in `edgeComponentGraph H X` connects a `comp` vertex to an `inSet` vertex. -/
@[simp]
theorem not_edgeComponentGraph_isLink_comp_inSet {V β : Type*} {H : Graph V β} {X : Set V}
    {e : β} {C₁ : (H.deleteVerts X).ConnectedComponent}
    {u₁ : {v : V // v ∈ V(C₁.val) ∨ (v ∈ V(H) ∧ ∃ w ∈ V(C₁.val), H.Adj v w)}}
    {e₂ : {e : β // e ∈ E(H.induce X)}} {u₂ : {v : V // H.Inc e₂.val v}} :
    ¬ (edgeComponentGraph H X).IsLink e (.comp C₁ u₁) (.inSet e₂ u₂) := id

/-- Characterization of `edgeComponentGraph H X` links. -/
theorem edgeComponentGraph_def {V β : Type*} (H : Graph V β) (X : Set V) :
    V(edgeComponentGraph H X) = Set.univ ∧ E(edgeComponentGraph H X) = E(H) ∧
      ∀ e u v, (edgeComponentGraph H X).IsLink e u v ↔
        (∃ (e₁ e₂ : {e : β // e ∈ E(H.induce X)}) (u₁ : {v : V // H.Inc e₁.val v})
            (u₂ : {v : V // H.Inc e₂.val v}),
          u = .inSet e₁ u₁ ∧ v = .inSet e₂ u₂ ∧
            e₁.val = e ∧ e₂.val = e ∧ H.IsLink e u₁.val u₂.val) ∨
        (∃ (C : (H.deleteVerts X).ConnectedComponent)
            (u₁ u₂ : {v : V // v ∈ V(C.val) ∨ (v ∈ V(H) ∧ ∃ w ∈ V(C.val), H.Adj v w)}),
          u = .comp C u₁ ∧ v = .comp C u₂ ∧ H.IsLink e u₁.val u₂.val ∧
            (u₁.val ∈ V(C.val) ∨ u₂.val ∈ V(C.val))) := by
  refine ⟨rfl, rfl, fun e u v ↦ ?_⟩
  rcases u with ⟨e₁, u₁⟩ | ⟨C₁, u₁⟩ <;> rcases v with ⟨e₂, u₂⟩ | ⟨C₂, u₂⟩
  · simp only [edgeComponentGraph_isLink_inSet_iff]
    constructor
    · exact fun h ↦ Or.inl ⟨e₁, e₂, u₁, u₂, rfl, rfl, h⟩
    · rintro (⟨e₁', e₂', u₁', u₂', h1, h2, h⟩ | ⟨_, _, _, _, h1, _⟩)
      · cases h1; cases h2; exact h
      · cases h1
  · simp
  · simp
  · simp only [edgeComponentGraph_isLink_comp_iff]
    constructor
    · rintro ⟨rfl, h⟩
      exact Or.inr ⟨C₁, u₁, u₂, rfl, rfl, h⟩
    · rintro (⟨_, _, _, _, h1, _⟩ | ⟨C, u₁', u₂', h1, h2, h⟩)
      · cases h1
      · cases h1; cases h2; exact ⟨rfl, h⟩

/-- Vertex block in $H^X$ corresponding to an edge $e \in E(H[X])$. -/
def inSetBlockVerts {V β : Type*} (H : Graph V β) (X : Set V)
    (e : {e : β // e ∈ E(H.induce X)}) : Set (EdgeCompVert H X) :=
  {u | ∃ v, u = .inSet e v}

/-- Explicit definition of `inSetBlockVerts`. -/
theorem inSetBlockVerts_def {V β : Type*} (H : Graph V β) (X : Set V)
    (e : {e : β // e ∈ E(H.induce X)}) :
    inSetBlockVerts H X e = {u | ∃ v, u = .inSet e v} := by rfl

/-- Membership characterization for `inSetBlockVerts`. -/
@[simp, grind =]
theorem mem_inSetBlockVerts_iff {V β : Type*} {H : Graph V β} {X : Set V}
    {e : {e : β // e ∈ E(H.induce X)}} {u : EdgeCompVert H X} :
    u ∈ inSetBlockVerts H X e ↔ ∃ v, u = .inSet e v := by rfl

/-- Vertex block in $H^X$ corresponding to a connected component $C$ of $H \setminus X$. -/
def compBlockVerts {V β : Type*} (H : Graph V β) (X : Set V)
    (C : (H.deleteVerts X).ConnectedComponent) : Set (EdgeCompVert H X) :=
  {u | ∃ v, u = .comp C v}

/-- Explicit definition of `compBlockVerts`. -/
theorem compBlockVerts_def {V β : Type*} (H : Graph V β) (X : Set V)
    (C : (H.deleteVerts X).ConnectedComponent) :
    compBlockVerts H X C = {u | ∃ v, u = .comp C v} := by rfl

/-- Membership characterization for `compBlockVerts`. -/
@[simp, grind =]
theorem mem_compBlockVerts_iff {V β : Type*} {H : Graph V β} {X : Set V}
    {C : (H.deleteVerts X).ConnectedComponent} {u : EdgeCompVert H X} :
    u ∈ compBlockVerts H X C ↔ ∃ v, u = .comp C v := by rfl

private theorem inSetBlock_isClosedSubgraph {V β : Type*} (H : Graph V β) (X : Set V)
    (e : {e : β // e ∈ E(H.induce X)}) :
    (edgeComponentGraph H X).induce (inSetBlockVerts H X e) ≤c edgeComponentGraph H X := by
  refine Graph.IsClosedSubgraph.mk' ((edgeComponentGraph H X).induce_le (subset_univ _)) ?_
  rintro f u ⟨w, huw⟩ ⟨v, rfl⟩
  cases w with
  | inSet e₂ w₂ =>
    rcases edgeComponentGraph_isLink_inSet_iff.mp huw with ⟨rfl, he₂, _⟩
    have heq : e₂ = e := Subtype.ext he₂
    cases heq
    rw [Graph.edgeSet_induce]
    exact ⟨.inSet e v, .inSet e w₂, huw, ⟨v, rfl⟩, ⟨w₂, rfl⟩⟩
  | comp C₂ w₂ => exact (not_edgeComponentGraph_isLink_inSet_comp huw).elim

private theorem compBlock_isClosedSubgraph {V β : Type*} (H : Graph V β) (X : Set V)
    (C : (H.deleteVerts X).ConnectedComponent) :
    (edgeComponentGraph H X).induce (compBlockVerts H X C) ≤c edgeComponentGraph H X := by
  refine Graph.IsClosedSubgraph.mk' ((edgeComponentGraph H X).induce_le (subset_univ _)) ?_
  rintro f u ⟨w, huw⟩ ⟨v, rfl⟩
  cases w with
  | inSet e₂ w₂ => exact (not_edgeComponentGraph_isLink_comp_inSet huw).elim
  | comp C₂ w₂ =>
    rcases edgeComponentGraph_isLink_comp_iff.mp huw with ⟨rfl, _⟩
    rw [Graph.edgeSet_induce]
    exact ⟨.comp C v, .comp C w₂, huw, ⟨v, rfl⟩, ⟨w₂, rfl⟩⟩

private theorem reachable_inSetBlock {V β : Type*} {H : Graph V β} {X : Set V}
    (e : {e : β // e ∈ E(H.induce X)}) (u₁ u₂ : {v : V // H.Inc e.val v}) :
    (edgeComponentGraph H X).Reachable (.inSet e u₁) (.inSet e u₂) := by
  by_cases h : u₁ = u₂
  · subst h; exact Graph.Reachable.refl (mem_univ _)
  · have hval : u₁.val ≠ u₂.val := fun hv ↦ h (Subtype.ext hv)
    obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet u₁.property.edge_mem
    have hlink : H.IsLink e.val u₁.val u₂.val := by
      rcases u₁.property.eq_or_eq_of_isLink hxy with hx1 | hy1 <;>
        rcases u₂.property.eq_or_eq_of_isLink hxy with hx2 | hy2
      · exact (hval (hx1.trans hx2.symm)).elim
      · rw [hx1, hy2]; exact hxy
      · rw [hy1, hx2]; exact hxy.symm
      · exact (hval (hy1.trans hy2.symm)).elim
    exact Graph.IsLink.reachable (e := e.val)
      (edgeComponentGraph_isLink_inSet_iff.mpr ⟨rfl, rfl, hlink⟩)

private theorem reachable_compBlock_of_walk {V β : Type*} {H : Graph V β} {X : Set V}
    (C : (H.deleteVerts X).ConnectedComponent) {x y : V} (p : C.val.Walk x y)
    (hx : x ∈ V(C.val)) (hy : y ∈ V(C.val)) :
    (edgeComponentGraph H X).Reachable (.comp C ⟨x, Or.inl hx⟩) (.comp C ⟨y, Or.inl hy⟩) := by
  induction p with
  | nil => exact Graph.Reachable.refl (mem_univ _)
  | @cons a b z f hab _ ih =>
    have hb : b ∈ V(C.val) := hab.right_mem
    have habH : H.IsLink f a b := (hab.mono C.property.le).mono Graph.deleteVerts_le
    have hstep : (edgeComponentGraph H X).Reachable
        (.comp C ⟨a, Or.inl hx⟩) (.comp C ⟨b, Or.inl hb⟩) :=
      Graph.IsLink.reachable (e := f)
        (edgeComponentGraph_isLink_comp_iff.mpr ⟨rfl, habH, Or.inl hx⟩)
    exact hstep.trans (ih hb hy)

private theorem reachable_compBlock_of_mem {V β : Type*} {H : Graph V β} {X : Set V}
    (C : (H.deleteVerts X).ConnectedComponent) {x y : V} (hx : x ∈ V(C.val)) (hy : y ∈ V(C.val)) :
    (edgeComponentGraph H X).Reachable (.comp C ⟨x, Or.inl hx⟩) (.comp C ⟨y, Or.inl hy⟩) := by
  obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp (C.property.connected.reachable hx hy)
  exact reachable_compBlock_of_walk C p hx hy

private theorem reachable_compBlock {V β : Type*} {H : Graph V β} {X : Set V}
    (C : (H.deleteVerts X).ConnectedComponent)
    (u₁ u₂ : {v : V // v ∈ V(C.val) ∨ (v ∈ V(H) ∧ ∃ w ∈ V(C.val), H.Adj v w)}) :
    (edgeComponentGraph H X).Reachable (.comp C u₁) (.comp C u₂) := by
  have to_core : ∀ (u : {v : V // v ∈ V(C.val) ∨ (v ∈ V(H) ∧ ∃ w ∈ V(C.val), H.Adj v w)}),
      ∃ w : V, ∃ hw : w ∈ V(C.val),
        (edgeComponentGraph H X).Reachable (.comp C u) (.comp C ⟨w, Or.inl hw⟩) := by
    rintro ⟨v, hv | ⟨_, w, hw, f, hvw⟩⟩
    · exact ⟨v, hv, Graph.Reachable.refl (mem_univ _)⟩
    · exact ⟨w, hw, Graph.IsLink.reachable (e := f)
        (edgeComponentGraph_isLink_comp_iff.mpr ⟨rfl, hvw, Or.inr hw⟩)⟩
  obtain ⟨w₁, hw₁, hr₁⟩ := to_core u₁
  obtain ⟨w₂, hw₂, hr₂⟩ := to_core u₂
  exact hr₁.trans ((reachable_compBlock_of_mem C hw₁ hw₂).trans hr₂.symm)

/-- Reachability in `edgeComponentGraph H X` holds if and only if the two vertices lie in the
same `inSet e` block or the same `comp C` block. -/
theorem edgeComponentGraph_reachable_iff {V β : Type*} {H : Graph V β} {X : Set V}
    {u v : EdgeCompVert H X} :
    (edgeComponentGraph H X).Reachable u v ↔
      (∃ (e : {e : β // e ∈ E(H.induce X)}) (u₁ u₂ : {w : V // H.Inc e.val w}),
        u = .inSet e u₁ ∧ v = .inSet e u₂) ∨
      (∃ (C : (H.deleteVerts X).ConnectedComponent)
          (u₁ u₂ : {w : V // w ∈ V(C.val) ∨ (w ∈ V(H) ∧ ∃ z ∈ V(C.val), H.Adj w z)}),
        u = .comp C u₁ ∧ v = .comp C u₂) := by
  constructor
  · intro h
    cases u with
    | inSet e u₁ =>
      have hv : v ∈ V((edgeComponentGraph H X).induce (inSetBlockVerts H X e)) :=
        (inSetBlock_isClosedSubgraph H X e).mem_vertexSet_of_reachable ⟨u₁, rfl⟩ h
      rcases hv with ⟨u₂, rfl⟩
      exact Or.inl ⟨e, u₁, u₂, rfl, rfl⟩
    | comp C u₁ =>
      have hv : v ∈ V((edgeComponentGraph H X).induce (compBlockVerts H X C)) :=
        (compBlock_isClosedSubgraph H X C).mem_vertexSet_of_reachable ⟨u₁, rfl⟩ h
      rcases hv with ⟨u₂, rfl⟩
      exact Or.inr ⟨C, u₁, u₂, rfl, rfl⟩
  · rintro (⟨e, u₁, u₂, rfl, rfl⟩ | ⟨C, u₁, u₂, rfl, rfl⟩)
    · exact reachable_inSetBlock e u₁ u₂
    · exact reachable_compBlock C u₁ u₂

/-- Every `inSet e` block induces a connected component of `edgeComponentGraph H X`. -/
theorem isConnectedComponentOf_inSetBlock {V β : Type*} (H : Graph V β) (X : Set V)
    (e : {e : β // e ∈ E(H.induce X)}) :
    ((edgeComponentGraph H X).induce (inSetBlockVerts H X e)).IsConnectedComponentOf
      (edgeComponentGraph H X) := by
  obtain ⟨x, _, hxy, _, _⟩ : ∃ x y, H.IsLink e.val x y ∧ x ∈ X ∧ y ∈ X := by
    simpa only [Graph.edgeSet_induce, mem_ofPred_eq] using e.property
  let u₀ : EdgeCompVert H X := .inSet e ⟨x, hxy.inc_left⟩
  have hClosed := inSetBlock_isClosedSubgraph H X e
  refine Graph.isConnectedComponentOf_iff.mpr ⟨hClosed, ⟨u₀, ⟨x, hxy.inc_left⟩, rfl⟩, ?_⟩
  intro K hK ⟨u, huK⟩ hle
  rcases hle.vertexSet_mono huK with ⟨u₁, rfl⟩
  refine hK.isInducedSubgraph.le_of_le_subset hClosed.le (fun v hv ↦ ?_) |>.antisymm' hle
  rcases hv with ⟨u₂, rfl⟩
  exact hK.mem_vertexSet_of_reachable huK (reachable_inSetBlock e u₁ u₂)

/-- Every `comp C` block induces a connected component of `edgeComponentGraph H X`. -/
theorem isConnectedComponentOf_compBlock {V β : Type*} (H : Graph V β) (X : Set V)
    (C : (H.deleteVerts X).ConnectedComponent) :
    ((edgeComponentGraph H X).induce (compBlockVerts H X C)).IsConnectedComponentOf
      (edgeComponentGraph H X) := by
  obtain ⟨x, hxC⟩ := C.property.nonempty
  let u₀ : EdgeCompVert H X := .comp C ⟨x, Or.inl hxC⟩
  have hClosed := compBlock_isClosedSubgraph H X C
  refine Graph.isConnectedComponentOf_iff.mpr ⟨hClosed, ⟨u₀, ⟨x, Or.inl hxC⟩, rfl⟩, ?_⟩
  intro K hK ⟨u, huK⟩ hle
  rcases hle.vertexSet_mono huK with ⟨u₁, rfl⟩
  refine hK.isInducedSubgraph.le_of_le_subset hClosed.le (fun v hv ↦ ?_) |>.antisymm' hle
  rcases hv with ⟨u₂, rfl⟩
  exact hK.mem_vertexSet_of_reachable huK (reachable_compBlock C u₁ u₂)

private def toEdgeCompComponent {V β : Type*} (H : Graph V β) (X : Set V) :
    {e : β // e ∈ E(H.induce X)} ⊕ (H.deleteVerts X).ConnectedComponent →
      (edgeComponentGraph H X).ConnectedComponent
  | .inl e => ⟨_, isConnectedComponentOf_inSetBlock H X e⟩
  | .inr C => ⟨_, isConnectedComponentOf_compBlock H X C⟩

private noncomputable def fromEdgeCompComponent {V β : Type*} (H : Graph V β) (X : Set V)
    (D : (edgeComponentGraph H X).ConnectedComponent) :
    {e : β // e ∈ E(H.induce X)} ⊕ (H.deleteVerts X).ConnectedComponent :=
  match Classical.choose D.property.nonempty with
  | .inSet e _ => .inl e
  | .comp C _ => .inr C

/-- Bijection between connected components of $H^X$ and the disjoint union of $E(H[X])$ and
connected components of $H \setminus X$. -/
noncomputable def edgeComponentGraphComponentEquiv {V β : Type*} (H : Graph V β) (X : Set V) :
    ({e : β // e ∈ E(H.induce X)} ⊕ (H.deleteVerts X).ConnectedComponent) ≃
      (edgeComponentGraph H X).ConnectedComponent where
  toFun := toEdgeCompComponent H X
  invFun := fromEdgeCompComponent H X
  left_inv x := by
    cases x with
    | inl e =>
      unfold fromEdgeCompComponent toEdgeCompComponent
      have hmem := Classical.choose_spec (isConnectedComponentOf_inSetBlock H X e).nonempty
      rcases hmem with ⟨v, hchoose⟩
      rw [hchoose]
    | inr C =>
      unfold fromEdgeCompComponent toEdgeCompComponent
      have hmem := Classical.choose_spec (isConnectedComponentOf_compBlock H X C).nonempty
      rcases hmem with ⟨v, hchoose⟩
      rw [hchoose]
  right_inv D := by
    unfold fromEdgeCompComponent
    have hmem := Classical.choose_spec D.property.nonempty
    generalize h : Classical.choose D.property.nonempty = u at hmem ⊢
    cases u with
    | inSet e v =>
      exact Graph.ConnectedComponent.eq_of_mem_of_mem (G := edgeComponentGraph H X)
        (C := ⟨_, isConnectedComponentOf_inSetBlock H X e⟩) (D := D) ⟨v, rfl⟩ hmem
    | comp C v =>
      exact Graph.ConnectedComponent.eq_of_mem_of_mem (G := edgeComponentGraph H X)
        (C := ⟨_, isConnectedComponentOf_compBlock H X C⟩) (D := D) ⟨v, rfl⟩ hmem

/-- Evaluation of `edgeComponentGraphComponentEquiv` on an `inSet` edge `e`. -/
@[simp, grind =]
theorem edgeComponentGraphComponentEquiv_inl {V β : Type*} (H : Graph V β) (X : Set V)
    (e : {e : β // e ∈ E(H.induce X)}) :
    edgeComponentGraphComponentEquiv H X (.inl e) =
      ⟨_, isConnectedComponentOf_inSetBlock H X e⟩ := by rfl

/-- Evaluation of `edgeComponentGraphComponentEquiv` on a component `C` of `H.deleteVerts X`. -/
@[simp, grind =]
theorem edgeComponentGraphComponentEquiv_inr {V β : Type*} (H : Graph V β) (X : Set V)
    (C : (H.deleteVerts X).ConnectedComponent) :
    edgeComponentGraphComponentEquiv H X (.inr C) =
      ⟨_, isConnectedComponentOf_compBlock H X C⟩ := by rfl

/-- Edge set of an `inSet` block in `edgeComponentGraph H X`. -/
@[simp, grind =]
theorem edgeSet_inSetBlock {V β : Type*} (H : Graph V β) (X : Set V)
    (e : {e : β // e ∈ E(H.induce X)}) :
    E((edgeComponentGraph H X).induce (inSetBlockVerts H X e)) = {e.val} := by
  ext f
  rw [Graph.edgeSet_induce, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨_, _, hlink, ⟨u₁, rfl⟩, ⟨u₂, rfl⟩⟩
    exact (edgeComponentGraph_isLink_inSet_iff.mp hlink).1.symm
  · rintro rfl
    obtain ⟨x, y, hxy, _, _⟩ : ∃ x y, H.IsLink e.val x y ∧ x ∈ X ∧ y ∈ X := by
      simpa only [Graph.edgeSet_induce, mem_ofPred_eq] using e.property
    exact ⟨.inSet e ⟨x, hxy.inc_left⟩, .inSet e ⟨y, hxy.inc_right⟩,
      edgeComponentGraph_isLink_inSet_iff.mpr ⟨rfl, rfl, hxy⟩,
      ⟨⟨x, hxy.inc_left⟩, rfl⟩, ⟨⟨y, hxy.inc_right⟩, rfl⟩⟩

/-- Edge set of a `comp` block in `edgeComponentGraph H X`. -/
theorem edgeSet_compBlock {V β : Type*} (H : Graph V β) (X : Set V)
    (C : (H.deleteVerts X).ConnectedComponent) :
    E((edgeComponentGraph H X).induce (compBlockVerts H X C)) =
      {e' ∈ E(H) | ∃ w ∈ V(C.val), H.Inc e' w} := by
  ext f
  rw [Graph.edgeSet_induce, mem_ofPred_eq, mem_sep_iff]
  constructor
  · rintro ⟨_, _, hlink, ⟨u₁, rfl⟩, ⟨u₂, rfl⟩⟩
    rcases edgeComponentGraph_isLink_comp_iff.mp hlink with ⟨-, hf, hmem⟩
    refine ⟨hf.edge_mem, ?_⟩
    rcases hmem with hu₁ | hu₂
    · exact ⟨u₁.val, hu₁, hf.inc_left⟩
    · exact ⟨u₂.val, hu₂, hf.inc_right⟩
  · rintro ⟨_, w, hw, z, hwz⟩
    have hz_mem : z ∈ V(C.val) ∨ (z ∈ V(H) ∧ ∃ w' ∈ V(C.val), H.Adj z w') :=
      Or.inr ⟨hwz.right_mem, w, hw, hwz.symm.adj⟩
    exact ⟨.comp C ⟨w, Or.inl hw⟩, .comp C ⟨z, hz_mem⟩,
      edgeComponentGraph_isLink_comp_iff.mpr ⟨rfl, hwz, Or.inl hw⟩,
      ⟨⟨w, Or.inl hw⟩, rfl⟩, ⟨⟨z, hz_mem⟩, rfl⟩⟩

/-! ### 2. Edge components $\gamma^X_e$ (`edgeComponent`) -/

/-- The edge component $\gamma^X_e \subseteq E(H)$ of $e$ in $H$ with respect to $X$: defined as
the edge set of the connected component of $H^X$ containing $e$ (and $\emptyset$ if
$e \notin E(H)$). -/
def edgeComponent {V β : Type*} (H : Graph V β) (X : Set V) (e : β) : Set β :=
  {e' : β | ∃ D : (edgeComponentGraph H X).ConnectedComponent, e ∈ E(D.val) ∧ e' ∈ E(D.val)}

/-- Explicit set-builder definition of `edgeComponent`. -/
theorem edgeComponent_def {V β : Type*} (H : Graph V β) (X : Set V) (e : β) :
    edgeComponent H X e =
      {e' : β | ∃ D : (edgeComponentGraph H X).ConnectedComponent, e ∈ E(D.val) ∧
          e' ∈ E(D.val)} := by
  rfl

/-- Membership in `edgeComponent H X e` in terms of connected components of
`edgeComponentGraph H X`. -/
@[simp, grind =]
theorem mem_edgeComponent_iff_exists_component {V β : Type*} {H : Graph V β} {X : Set V}
    {e e' : β} :
    e' ∈ edgeComponent H X e ↔
      ∃ D : (edgeComponentGraph H X).ConnectedComponent, e ∈ E(D.val) ∧ e' ∈ E(D.val) := by rfl

private theorem eq_of_mem_edgeSet_component {V β : Type*} {H : Graph V β} {X : Set V}
    {D₁ D₂ : (edgeComponentGraph H X).ConnectedComponent} {e : β}
    (h₁ : e ∈ E(D₁.val)) (h₂ : e ∈ E(D₂.val)) : D₁ = D₂ := by
  obtain ⟨u₁, v₁, huv₁⟩ := D₁.val.exists_isLink_of_mem_edgeSet h₁
  obtain ⟨u₂, v₂, huv₂⟩ := D₂.val.exists_isLink_of_mem_edgeSet h₂
  have hlink₁ := huv₁.mono D₁.property.le
  have hlink₂ := huv₂.mono D₂.property.le
  rcases hlink₁.left_eq_or_eq hlink₂ with rfl | rfl
  · exact D₁.eq_of_mem_of_mem huv₁.left_mem huv₂.left_mem
  · exact D₁.eq_of_mem_of_mem huv₁.left_mem huv₂.right_mem

/-- Every edge in `edgeComponent H X e` belongs to `E(H)`. -/
theorem edgeComponent_subset_edgeSet {V β : Type*} (H : Graph V β) (X : Set V) (e : β) :
    edgeComponent H X e ⊆ E(H) := by
  rintro e' ⟨D, _, he'⟩
  exact D.property.le.edgeSet_mono he'

/-- If $e \notin E(H)$, its edge component is empty. -/
theorem edgeComponent_eq_empty_of_notMem {V β : Type*} {H : Graph V β} {X : Set V} {e : β}
    (he : e ∉ E(H)) : edgeComponent H X e = ∅ := by
  ext e'
  simp only [mem_edgeComponent_iff_exists_component, mem_empty_iff_false, iff_false, not_exists,
    not_and]
  intro D heD _
  exact he (D.property.le.edgeSet_mono heD)

/-- Every edge $e \in E(H)$ belongs to its own edge component $\gamma^X_e$. -/
theorem mem_edgeComponent_self {V β : Type*} {H : Graph V β} {X : Set V} {e : β}
    (he : e ∈ E(H)) : e ∈ edgeComponent H X e := by
  obtain ⟨u, v, huv⟩ := (edgeComponentGraph H X).exists_isLink_of_mem_edgeSet he
  let D := (edgeComponentGraph H X).connectedComponentOf u (mem_univ u)
  have huD : u ∈ V(D.val) := Graph.mem_vertexSet_connectedComponentOf_self (mem_univ u)
  have heD : e ∈ E(D.val) := D.property.isClosedSubgraph.closed huv.inc_left huD
  exact ⟨D, heD, heD⟩

/-- If all endpoints of $e \in E(H)$ lie in $X$, then $\gamma^X_e = \{e\}$. -/
theorem edgeComponent_eq_singleton_of_captured {V β : Type*} {H : Graph V β} {X : Set V}
    {e : β} (he : e ∈ E(H)) (hcap : ∀ v, H.Inc e v → v ∈ X) :
    edgeComponent H X e = {e} := by
  obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet he
  have he_ind : e ∈ E(H.induce X) := by
    rw [Graph.edgeSet_induce]
    exact ⟨x, y, hxy, hcap x hxy.inc_left, hcap y hxy.inc_right⟩
  let D : (edgeComponentGraph H X).ConnectedComponent :=
    ⟨_, isConnectedComponentOf_inSetBlock H X ⟨e, he_ind⟩⟩
  have hED : E(D.val) = {e} := edgeSet_inSetBlock H X ⟨e, he_ind⟩
  have heD : e ∈ E(D.val) := hED ▸ mem_singleton e
  ext e'
  constructor
  · rintro ⟨D', heD', he'D'⟩
    have hDD' := eq_of_mem_edgeSet_component heD heD'
    subst hDD'
    rwa [← hED]
  · rintro rfl
    exact ⟨D, heD, heD⟩

/-- If $e \in E(H)$ is incident to $u \notin X$ and $C$ is the component of $u$ in
$H \setminus X$, then $\gamma^X_e$ consists of all edges of $H$ incident to $V(C)$. -/
theorem edgeComponent_eq_comp_of_not_captured {V β : Type*} {H : Graph V β} {X : Set V}
    {e : β} {u : V} (huX : u ∉ X) (hinc : H.Inc e u) :
    let hu_del : u ∈ V(H.deleteVerts X) :=
      (Graph.vertexSet_deleteVerts H X).symm ▸ ⟨hinc.vertex_mem, huX⟩
    let C := (H.deleteVerts X).connectedComponentOf u hu_del
    edgeComponent H X e = {e' ∈ E(H) | ∃ w ∈ V(C.val), H.Inc e' w} := by
  intro hu_del C
  let D : (edgeComponentGraph H X).ConnectedComponent :=
    ⟨_, isConnectedComponentOf_compBlock H X C⟩
  have hED : E(D.val) = {e' ∈ E(H) | ∃ w ∈ V(C.val), H.Inc e' w} := edgeSet_compBlock H X C
  have huC : u ∈ V(C.val) := Graph.mem_vertexSet_connectedComponentOf_self hu_del
  have heD : e ∈ E(D.val) := by
    rw [hED]
    exact ⟨hinc.edge_mem, u, huC, hinc⟩
  ext e'
  constructor
  · rintro ⟨D', heD', he'D'⟩
    have hDD' := eq_of_mem_edgeSet_component heD heD'
    subst hDD'
    rwa [← hED]
  · intro he'
    rw [← hED] at he'
    exact ⟨D, heD, he'⟩

/-- If $e' \in \gamma^X_e$, then $\gamma^X_{e'} = \gamma^X_e$. -/
theorem edgeComponent_eq_of_mem {V β : Type*} {H : Graph V β} {X : Set V} {e e' : β}
    (h : e' ∈ edgeComponent H X e) : edgeComponent H X e' = edgeComponent H X e := by
  rcases h with ⟨D, heD, he'D⟩
  ext f
  constructor
  · rintro ⟨D', he'D', hfD'⟩
    rcases eq_of_mem_edgeSet_component he'D he'D' with rfl
    exact ⟨D, heD, hfD'⟩
  · rintro ⟨D', heD', hfD'⟩
    rcases eq_of_mem_edgeSet_component heD heD' with rfl
    exact ⟨D, he'D, hfD'⟩

/-- Any two edge components in $H$ with respect to $X$ are either disjoint or equal. -/
theorem disjoint_or_eq_edgeComponent {V β : Type*} (H : Graph V β) (X : Set V) (e₁ e₂ : β) :
    Disjoint (edgeComponent H X e₁) (edgeComponent H X e₂) ∨
      edgeComponent H X e₁ = edgeComponent H X e₂ := by
  classical
  by_cases h : (edgeComponent H X e₁ ∩ edgeComponent H X e₂).Nonempty
  · obtain ⟨f, hf₁, hf₂⟩ := h
    exact Or.inr ((edgeComponent_eq_of_mem hf₁).symm.trans (edgeComponent_eq_of_mem hf₂))
  · exact Or.inl (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h))

/-- If `edgeComponent H X e` is nonempty, then `e ∈ E(H)`. -/
theorem mem_edgeSet_of_mem_edgeComponent {V β : Type*} {H : Graph V β} {X : Set V}
    {e e' : β} (h : e' ∈ edgeComponent H X e) : e ∈ E(H) := by
  by_contra he
  rw [edgeComponent_eq_empty_of_notMem he] at h
  exact h

/-- Walk characterization of $\gamma^X_e$: $e' \in \gamma^X_e$ if and only if either
$e' = e \in E(H)$ or there are non-$X$ endpoints of $e$ and $e'$ connected by a walk in $H$
avoiding $X$. -/
theorem mem_edgeComponent_iff_exists_walk {V β : Type*} {H : Graph V β} {X : Set V} {e e' : β} :
    e' ∈ edgeComponent H X e ↔
      (e ∈ E(H) ∧ e' = e) ∨
      ∃ u v : V, H.Inc e u ∧ H.Inc e' v ∧ u ∉ X ∧ v ∉ X ∧
        ∃ p : H.Walk u v, ∀ w ∈ p.support, w ∉ X := by
  classical
  by_cases he : e ∈ E(H)
  · by_cases hcap : ∀ u, H.Inc e u → u ∈ X
    · rw [edgeComponent_eq_singleton_of_captured he hcap, mem_singleton_iff]
      constructor
      · intro rfl; exact Or.inl ⟨he, rfl⟩
      · rintro (⟨_, rfl⟩ | ⟨u, _, hinc, _, huX, _, _⟩)
        · rfl
        · exact (huX (hcap u hinc)).elim
    · push Not at hcap
      obtain ⟨u₀, hinc₀, hu₀X⟩ := hcap
      rw [edgeComponent_eq_comp_of_not_captured hu₀X hinc₀]
      simp only [mem_sep_iff, Graph.mem_vertexSet_connectedComponentOf_iff,
        Graph.reachable_deleteVerts_iff_exists_walk]
      constructor
      · rintro ⟨_, v, ⟨p, _, hp⟩, hinc'⟩
        exact Or.inr ⟨u₀, v, hinc₀, hinc', hu₀X, hp v p.end_mem_support, p, hp⟩
      · rintro (⟨_, rfl⟩ | ⟨u, v, hinc_u, hinc_v, huX, _, p, hp⟩)
        · exact ⟨he, u₀, ⟨.nil, hinc₀.vertex_mem, by simp [hu₀X]⟩, hinc₀⟩
        · by_cases hu_eq : u = u₀
          · subst hu_eq
            exact ⟨hinc_v.edge_mem, v, ⟨p, hinc₀.vertex_mem, hp⟩, hinc_v⟩
          · obtain ⟨a, b, hab⟩ := H.exists_isLink_of_mem_edgeSet he
            have hlink : H.IsLink e u₀ u := by
              rcases hinc₀.eq_or_eq_of_isLink hab with rfl | rfl <;>
                rcases hinc_u.eq_or_eq_of_isLink hab with rfl | rfl
              · exact (hu_eq rfl).elim
              · exact hab
              · exact hab.symm
              · exact (hu_eq rfl).elim
            refine ⟨hinc_v.edge_mem, v, ⟨.cons e hlink p, hinc₀.vertex_mem, ?_⟩, hinc_v⟩
            intro w hw
            rw [Graph.Walk.support_cons, List.mem_cons] at hw
            exact hw.elim (fun hw_eq ↦ hw_eq ▸ hu₀X) (hp w)
  · rw [edgeComponent_eq_empty_of_notMem he]
    simp only [mem_empty_iff_false, he, false_and, false_or]
    exact ⟨False.elim, fun ⟨u, _, hinc, _⟩ ↦ he hinc.edge_mem⟩

/-- Reverse monotonicity of edge components: if $X_1 \subseteq X_2$ and $e \in E(H)$, then
$\gamma^{X_2}_e \subseteq \gamma^{X_1}_e$. -/
theorem edgeComponent_mono_of_subset {V β : Type*} {H : Graph V β} {X₁ X₂ : Set V} {e : β}
    (hsub : X₁ ⊆ X₂) (he : e ∈ E(H)) :
    edgeComponent H X₂ e ⊆ edgeComponent H X₁ e := by
  intro e' he'
  rw [mem_edgeComponent_iff_exists_walk] at he' ⊢
  rcases he' with ⟨_, rfl⟩ | ⟨u, v, hu, hv, huX₂, hvX₂, p, hp⟩
  · exact Or.inl ⟨he, rfl⟩
  · exact Or.inr ⟨u, v, hu, hv, fun h ↦ huX₂ (hsub h), fun h ↦ hvX₂ (hsub h),
      p, fun w hw h ↦ hp w hw (hsub h)⟩

/-- Every vertex in the edge boundary $\delta_H(\gamma^X_e)$ lies in $X$. -/
theorem edgeBoundary_edgeComponent_subset {V β : Type*} {H : Graph V β} (X : Set V) {e : β} :
    edgeBoundary H (edgeComponent H X e) ⊆ X := by
  intro v hv
  rw [mem_edgeBoundary_iff] at hv
  rcases hv with ⟨e₁, he₁, e₂, he₂, hinc₁, hinc₂⟩
  by_contra hvX
  apply he₂
  rw [← edgeComponent_eq_of_mem he₁, mem_edgeComponent_iff_exists_walk]
  exact Or.inr ⟨v, v, hinc₁, hinc₂, hvX, hvX, .nil, by simp [hvX]⟩

end SimpleGraph.PlacementCopRobber
