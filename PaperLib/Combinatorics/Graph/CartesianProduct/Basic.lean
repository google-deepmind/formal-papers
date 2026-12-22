module

public import PaperLib.Combinatorics.SpectralGraph.DistanceMatrix.Basic
public import PaperLib.Combinatorics.Graph.Bipartite
public import PaperLib.Combinatorics.Graph.Degree
public import PaperLib.Combinatorics.SignedGraph.BoxProduct
public import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
public import Mathlib.Data.Fintype.Prod
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.Simple

import Mathlib.Data.Fintype.Sum
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Binary Cartesian Box Products of Multigraphs: Metric, Valency, and Monoidal API

This module extends `Graph.boxProd` (from `PaperLib.Combinatorics.SignedGraph.BoxProduct`) with
metric, degree, simple-graph, induced-subgraph, and monoidal isomorphism structure for binary
Cartesian (box) products `G₁ □ G₂` of arbitrary multigraphs `G₁ : Graph α₁ β₁` and
`G₂ : Graph α₂ β₂`:

1. **Notation, adjacency, and coordinate equivalences**:
   - Scoped notations `G₁ □ G₂` (`Graph.boxProd`) and `G₁ ≃g G₂` (`Graph.Iso`), adjacency
     characterization `Graph.boxProd_adj_iff`, vertex/edge equivalences `Graph.boxProdVertexEquiv`,
     `Graph.boxProdEdgeEquiv`, and scoped finiteness/looplessness/simplicity instances.
2. **Preservation of graph properties and invariants**:
   - Simple-graph comparison `Graph.toSimpleGraphBoxProdIso`, connectedness
     `Graph.connected_boxProd_iff`, additive extended and natural-number distance formulas
     (`Graph.edist_toSimpleGraph_boxProd`, `Graph.dist_toSimpleGraph_boxProd`), and additive
     extended/finite vertex valencies (`Graph.eDegree_boxProd`, `Graph.degree_boxProd`).
3. **Monoidal category isomorphisms and induced subgraphs**:
   - Canonical associativity (`Graph.boxProdAssoc`), right/left unit laws
     (`Graph.boxProdUnitRight`, `Graph.boxProdUnitLeft`), cardinality invariance
     (`Graph.Iso.card_vertexSet_eq`, `Graph.Iso.card_edgeSet_eq`), induced subgraph product
     distributivity (`Graph.induceBoxProdIso`), induced subgraph isomorphism transport
     (`Graph.isoInduce`), and factor finiteness (`Graph.finite_factors_of_iso_boxProd`).

## Main declarations

* `Graph.boxProd_adj_iff`, `Graph.instLooplessBoxProd`, `Graph.instSimpleBoxProd`,
  `Graph.boxProdVertexEquiv`, `Graph.boxProdVertexEquiv_apply`,
  `Graph.boxProdVertexEquiv_symm_apply`, `Graph.boxProdEdgeEquiv`,
  `Graph.instFintypeVertexSetBoxProd`, `Graph.instFiniteVertexSetBoxProd`,
  `Graph.instFiniteEdgeSetBoxProd`.
* `Graph.toSimpleGraphBoxProdIso`, `Graph.connected_boxProd_iff`,
  `Graph.edist_toSimpleGraph_boxProd`, `Graph.dist_toSimpleGraph_boxProd`, `Graph.eDegree_boxProd`,
  `Graph.degree_boxProd`.
* `Graph.boxProdAssoc`, `Graph.boxProdAssoc_apply`, `Graph.boxProdAssoc_symm_apply`,
  `Graph.boxProdUnitRight`, `Graph.boxProdUnitLeft`, `Graph.Iso.card_vertexSet_eq`,
  `Graph.Iso.card_edgeSet_eq`, `Graph.isoOfSimpleVertexEquiv`, `Graph.isoToSimpleGraphIso`,
  `Graph.isoInduce`, `Graph.induceBoxProdIso`, `Graph.isoLooplessIff`,
  `Graph.finite_factors_of_iso_boxProd`.

## References

* A. D. Mednykh, I. A. Mednykh, G. K. Sokolova, *One can hear a discrete rectangular torus*,
  arXiv:2411.18120 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped Graph

namespace Graph

section BoxProd

variable {α₁ : Type*} {β₁ : Type*} {α₂ : Type*} {β₂ : Type*}
variable {α₃ : Type*} {β₃ : Type*} {α₁' : Type*} {β₁' : Type*} {α₂' : Type*} {β₂' : Type*}

/-- Binary Cartesian box product of multigraphs. -/
scoped infixl:70 " □ " => boxProd

/-- Graph isomorphism of multigraphs. -/
scoped infixl:50 " ≃g " => Iso

/-- Characterization of vertex adjacency in `G₁ □ G₂`. -/
@[simp] theorem boxProd_adj_iff (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂) (x y : α₁ × α₂) :
    (G₁ □ G₂).Adj x y ↔
      (G₁.Adj x.1 y.1 ∧ x.2 = y.2 ∧ x.2 ∈ V(G₂)) ∨
      (x.1 = y.1 ∧ x.1 ∈ V(G₁) ∧ G₂.Adj x.2 y.2) := by
  constructor
  · rintro ⟨⟨e₁, b⟩ | ⟨a, e₂⟩, h⟩
    · exact Or.inl ⟨⟨e₁, h.2.2.2⟩, h.1.trans h.2.1.symm, h.1 ▸ h.2.2.1⟩
    · exact Or.inr ⟨h.1.trans h.2.1.symm, h.1 ▸ h.2.2.1, ⟨e₂, h.2.2.2⟩⟩
  · rintro (⟨⟨e₁, he₁⟩, h2, hx2⟩ | ⟨h1, hx1, ⟨e₂, he₂⟩⟩)
    · exact ⟨.inl (e₁, x.2), rfl, h2.symm, hx2, he₁⟩
    · exact ⟨.inr (x.1, e₂), rfl, h1.symm, hx1, he₂⟩

/-- Scoped looplessness instance for `G₁ □ G₂`. -/
scoped instance instLooplessBoxProd (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂)
    [G₁.Loopless] [G₂.Loopless] : (G₁ □ G₂).Loopless :=
  boxProd_loopless G₁ G₂

/-- Scoped simplicity instance for `G₁ □ G₂`. -/
scoped instance instSimpleBoxProd (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂)
    [G₁.Simple] [G₂.Simple] : (G₁ □ G₂).Simple :=
  boxProd_simple G₁ G₂

/-- Canonical equivalence `V(G₁ □ G₂) ≃ V(G₁) × V(G₂)`. -/
def boxProdVertexEquiv (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂) :
    V(G₁ □ G₂) ≃ V(G₁) × V(G₂) where
  toFun x := (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
  invFun p := ⟨(p.1.val, p.2.val), ⟨p.1.property, p.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward vertex action of `Graph.boxProdVertexEquiv`. -/
theorem boxProdVertexEquiv_apply (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂) (x : V(G₁ □ G₂)) :
    boxProdVertexEquiv G₁ G₂ x = (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩) := rfl

/-- Inverse vertex action of `Graph.boxProdVertexEquiv`. -/
theorem boxProdVertexEquiv_symm_apply (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂)
    (p : V(G₁) × V(G₂)) :
    (boxProdVertexEquiv G₁ G₂).symm p = ⟨(p.1.val, p.2.val), ⟨p.1.property, p.2.property⟩⟩ := rfl

/-- Canonical equivalence `E(G₁ □ G₂) ≃ (E(G₁) × V(G₂)) ⊕ (V(G₁) × E(G₂))`. -/
def boxProdEdgeEquiv (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂) :
    E(G₁ □ G₂) ≃ (E(G₁) × V(G₂)) ⊕ (V(G₁) × E(G₂)) where
  toFun
    | ⟨.inl (e₁, b), he⟩ =>
      .inl (⟨e₁, ((mem_edgeSet_boxProd_inl G₁ G₂ e₁ b).mp he).1⟩,
        ⟨b, ((mem_edgeSet_boxProd_inl G₁ G₂ e₁ b).mp he).2⟩)
    | ⟨.inr (a, e₂), he⟩ =>
      .inr (⟨a, ((mem_edgeSet_boxProd_inr G₁ G₂ a e₂).mp he).1⟩,
        ⟨e₂, ((mem_edgeSet_boxProd_inr G₁ G₂ a e₂).mp he).2⟩)
  invFun
    | .inl (e₁, b) =>
      ⟨.inl (e₁.val, b.val), Or.inl ⟨(e₁.val, b.val), ⟨e₁.property, b.property⟩, rfl⟩⟩
    | .inr (a, e₂) =>
      ⟨.inr (a.val, e₂.val), Or.inr ⟨(a.val, e₂.val), ⟨a.property, e₂.property⟩, rfl⟩⟩
  left_inv := by rintro ⟨⟨_, _⟩ | ⟨_, _⟩, _⟩ <;> rfl
  right_inv := by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl

/-- Scoped finite-type structure on vertex sets of `G₁ □ G₂`. -/
scoped instance instFintypeVertexSetBoxProd (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂)
    [Fintype V(G₁)] [Fintype V(G₂)] : Fintype V(G₁ □ G₂) :=
  Fintype.ofEquiv (V(G₁) × V(G₂)) (boxProdVertexEquiv G₁ G₂).symm

/-- Scoped finiteness instance on vertex sets of `G₁ □ G₂`. -/
scoped instance instFiniteVertexSetBoxProd (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂)
    [Finite V(G₁)] [Finite V(G₂)] : Finite V(G₁ □ G₂) :=
  boxProd_finite_vertexSet G₁ G₂

/-- Scoped finiteness instance on edge sets of `G₁ □ G₂`. -/
scoped instance instFiniteEdgeSetBoxProd (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂)
    [Finite V(G₁)] [Finite E(G₁)] [Finite V(G₂)] [Finite E(G₂)] : Finite E(G₁ □ G₂) :=
  boxProd_finite_edgeSet G₁ G₂

/-- Canonical simple-graph isomorphism
`(G₁ □ G₂).toSimpleGraph ≃g G₁.toSimpleGraph □ G₂.toSimpleGraph`. -/
def toSimpleGraphBoxProdIso (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂) :
    (G₁ □ G₂).toSimpleGraph ≃g G₁.toSimpleGraph □ G₂.toSimpleGraph where
  toEquiv := boxProdVertexEquiv G₁ G₂
  map_rel_iff' {x y} := by
    simp only [toSimpleGraph_adj, boxProd_adj_iff, SimpleGraph.boxProd_adj,
      boxProdVertexEquiv_apply, ne_eq, Subtype.ext_iff, Prod.ext_iff]
    have hx1 : x.val.1 ∈ V(G₁) := x.property.1
    have hx2 : x.val.2 ∈ V(G₂) := x.property.2
    tauto

/-- A binary Cartesian box product `G₁ □ G₂` is connected if and only if both `G₁` and `G₂`
are connected. -/
theorem connected_boxProd_iff (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂) :
    (G₁ □ G₂).Connected ↔ G₁.Connected ∧ G₂.Connected := by
  rw [connected_iff_toSimpleGraph_connected, (toSimpleGraphBoxProdIso G₁ G₂).connected_iff,
    SimpleGraph.connected_boxProd, ← connected_iff_toSimpleGraph_connected,
    ← connected_iff_toSimpleGraph_connected]

/-- Extended distance on the underlying simple graph of `G₁ □ G₂` equals the sum of coordinate
extended distances. -/
theorem edist_toSimpleGraph_boxProd (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂)
    (x y : V(G₁ □ G₂)) :
    (G₁ □ G₂).toSimpleGraph.edist x y =
      G₁.toSimpleGraph.edist ⟨x.val.1, x.property.1⟩ ⟨y.val.1, y.property.1⟩ +
      G₂.toSimpleGraph.edist ⟨x.val.2, x.property.2⟩ ⟨y.val.2, y.property.2⟩ := by
  rw [← (toSimpleGraphBoxProdIso G₁ G₂).edist_eq, SimpleGraph.edist_boxProd]; rfl

/-- Natural-number distance on the underlying simple graph of `G₁ □ G₂` for connected factors
equals the sum of coordinate distances. -/
theorem dist_toSimpleGraph_boxProd (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂)
    (hG₁ : G₁.Connected) (hG₂ : G₂.Connected) (x y : V(G₁ □ G₂)) :
    (G₁ □ G₂).toSimpleGraph.dist x y =
      G₁.toSimpleGraph.dist ⟨x.val.1, x.property.1⟩ ⟨y.val.1, y.property.1⟩ +
      G₂.toSimpleGraph.dist ⟨x.val.2, x.property.2⟩ ⟨y.val.2, y.property.2⟩ := by
  rw [← (toSimpleGraphBoxProdIso G₁ G₂).dist_eq,
    PaperLib.SimpleGraph.dist_boxProd (connected_iff_toSimpleGraph_connected.mp hG₁)
      (connected_iff_toSimpleGraph_connected.mp hG₂)]; rfl

private noncomputable def boxProdIncidenceEquiv (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂)
    {x : α₁} {y : α₂} (hx : x ∈ V(G₁)) (hy : y ∈ V(G₂)) :
    (G₁ □ G₂).incidenceSet (x, y) ≃ G₁.incidenceSet x ⊕ G₂.incidenceSet y where
  toFun
    | ⟨.inl (e₁, b), hz⟩ => .inl ⟨e₁, ⟨hz.choose.1,
        by obtain rfl : b = y := hz.choose_spec.1.symm; exact hz.choose_spec.2.2.2⟩⟩
    | ⟨.inr (a, e₂), hz⟩ => .inr ⟨e₂, ⟨hz.choose.2,
        by obtain rfl : a = x := hz.choose_spec.1.symm; exact hz.choose_spec.2.2.2⟩⟩
  invFun
    | .inl ⟨e₁, hz₁⟩ => ⟨.inl (e₁, y), ⟨(hz₁.choose, y), rfl, rfl, hy, hz₁.choose_spec⟩⟩
    | .inr ⟨e₂, hz₂⟩ => ⟨.inr (x, e₂), ⟨(x, hz₂.choose), rfl, rfl, hx, hz₂.choose_spec⟩⟩
  left_inv := by
    rintro ⟨⟨e₁, b⟩ | ⟨a, e₂⟩, hz⟩
    · obtain rfl : b = y := hz.choose_spec.1.symm; rfl
    · obtain rfl : a = x := hz.choose_spec.1.symm; rfl
  right_inv := by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl

private def boxProdLoopEquiv (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂)
    {x : α₁} {y : α₂} (hx : x ∈ V(G₁)) (hy : y ∈ V(G₂)) :
    (G₁ □ G₂).loopSet (x, y) ≃ G₁.loopSet x ⊕ G₂.loopSet y where
  toFun
    | ⟨.inl (e₁, b), hz⟩ => .inl ⟨e₁, by obtain rfl : b = y := hz.1.symm; exact hz.2.2.2⟩
    | ⟨.inr (a, e₂), hz⟩ => .inr ⟨e₂, by obtain rfl : a = x := hz.1.symm; exact hz.2.2.2⟩
  invFun
    | .inl ⟨e₁, hz₁⟩ => ⟨.inl (e₁, y), rfl, rfl, hy, hz₁⟩
    | .inr ⟨e₂, hz₂⟩ => ⟨.inr (x, e₂), rfl, rfl, hx, hz₂⟩
  left_inv := by
    rintro ⟨⟨e₁, b⟩ | ⟨a, e₂⟩, hz⟩
    · obtain rfl : b = y := hz.1.symm; rfl
    · obtain rfl : a = x := hz.1.symm; rfl
  right_inv := by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl

/-- Extended valency is additive on `G₁ □ G₂`:
`(G₁ □ G₂).eDegree (x, y) = G₁.eDegree x + G₂.eDegree y`. -/
theorem eDegree_boxProd (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂)
    {x : α₁} {y : α₂} (hx : x ∈ V(G₁)) (hy : y ∈ V(G₂)) :
    (G₁ □ G₂).eDegree (x, y) = G₁.eDegree x + G₂.eDegree y := by
  rw [eDegree_def, eDegree_def, eDegree_def]
  have hinc : ((G₁ □ G₂).incidenceSet (x, y)).encard =
      (G₁.incidenceSet x).encard + (G₂.incidenceSet y).encard := by
    rw [← ENat.card_coe_set_eq, ENat.card_congr (boxProdIncidenceEquiv G₁ G₂ hx hy),
      ENat.card_sum, ENat.card_coe_set_eq, ENat.card_coe_set_eq]
  have hloop : ((G₁ □ G₂).loopSet (x, y)).encard =
      (G₁.loopSet x).encard + (G₂.loopSet y).encard := by
    rw [← ENat.card_coe_set_eq, ENat.card_congr (boxProdLoopEquiv G₁ G₂ hx hy),
      ENat.card_sum, ENat.card_coe_set_eq, ENat.card_coe_set_eq]
  rw [hinc, hloop]; ac_rfl

/-- Vertex degree is additive on `G₁ □ G₂` for finite-edge multigraphs:
`(G₁ □ G₂).degree (x, y) = G₁.degree x + G₂.degree y`. -/
theorem degree_boxProd (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂)
    [Finite E(G₁)] [Finite E(G₂)] {x : α₁} {y : α₂} (hx : x ∈ V(G₁)) (hy : y ∈ V(G₂)) :
    (G₁ □ G₂).degree (x, y) = G₁.degree x + G₂.degree y := by
  have hfin₁ : (G₁.incidenceSet x).Finite := G₁.finite_incidenceSet x
  have hfin₂ : (G₂.incidenceSet y).Finite := G₂.finite_incidenceSet y
  have hfin₁₂ : ((G₁ □ G₂).incidenceSet (x, y)).Finite :=
    (boxProdIncidenceEquiv G₁ G₂ hx hy).symm.finite_iff.mp (by
      have := hfin₁.to_subtype; have := hfin₂.to_subtype; infer_instance)
  exact Nat.cast_injective (by
    rw [cast_degree_eq hfin₁₂, eDegree_boxProd G₁ G₂ hx hy, Nat.cast_add,
      cast_degree_eq hfin₁, cast_degree_eq hfin₂])

/-- Canonical associativity isomorphism `(G₁ □ G₂) □ G₃ ≃g G₁ □ (G₂ □ G₃)`. -/
def boxProdAssoc (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂) (G₃ : Graph α₃ β₃) :
    (G₁ □ G₂) □ G₃ ≃g G₁ □ (G₂ □ G₃) where
  vertexEquiv :=
    { toFun := fun x ↦
        ⟨(x.val.1.1, (x.val.1.2, x.val.2)), x.property.1.1, x.property.1.2, x.property.2⟩
      invFun := fun y ↦
        ⟨((y.val.1, y.val.2.1), y.val.2.2), ⟨y.property.1, y.property.2.1⟩, y.property.2.2⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ ↦ rfl }
  edgeEquiv :=
    { toFun
        | ⟨.inl (.inl (e₁, b), c), he⟩ =>
          have h := (mem_edgeSet_boxProd_inl _ _ _ _).mp he
          have h₁ := (mem_edgeSet_boxProd_inl _ _ _ _).mp h.1
          ⟨.inl (e₁, (b, c)), (mem_edgeSet_boxProd_inl _ _ _ _).mpr ⟨h₁.1, h₁.2, h.2⟩⟩
        | ⟨.inl (.inr (a, e₂), c), he⟩ =>
          have h := (mem_edgeSet_boxProd_inl _ _ _ _).mp he
          have h₁ := (mem_edgeSet_boxProd_inr _ _ _ _).mp h.1
          ⟨.inr (a, .inl (e₂, c)),
            (mem_edgeSet_boxProd_inr _ _ _ _).mpr
              ⟨h₁.1, (mem_edgeSet_boxProd_inl _ _ _ _).mpr ⟨h₁.2, h.2⟩⟩⟩
        | ⟨.inr ((a, b), e₃), he⟩ =>
          have h := (mem_edgeSet_boxProd_inr _ _ _ _).mp he
          ⟨.inr (a, .inr (b, e₃)),
            (mem_edgeSet_boxProd_inr _ _ _ _).mpr
              ⟨h.1.1, (mem_edgeSet_boxProd_inr _ _ _ _).mpr ⟨h.1.2, h.2⟩⟩⟩
      invFun
        | ⟨.inl (e₁, (b, c)), he⟩ =>
          have h := (mem_edgeSet_boxProd_inl _ _ _ _).mp he
          ⟨.inl (.inl (e₁, b), c),
            (mem_edgeSet_boxProd_inl _ _ _ _).mpr
              ⟨(mem_edgeSet_boxProd_inl _ _ _ _).mpr ⟨h.1, h.2.1⟩, h.2.2⟩⟩
        | ⟨.inr (a, .inl (e₂, c)), he⟩ =>
          have h := (mem_edgeSet_boxProd_inr _ _ _ _).mp he
          have h₂ := (mem_edgeSet_boxProd_inl _ _ _ _).mp h.2
          ⟨.inl (.inr (a, e₂), c),
            (mem_edgeSet_boxProd_inl _ _ _ _).mpr
              ⟨(mem_edgeSet_boxProd_inr _ _ _ _).mpr ⟨h.1, h₂.1⟩, h₂.2⟩⟩
        | ⟨.inr (a, .inr (b, e₃)), he⟩ =>
          have h := (mem_edgeSet_boxProd_inr _ _ _ _).mp he
          have h₂ := (mem_edgeSet_boxProd_inr _ _ _ _).mp h.2
          ⟨.inr ((a, b), e₃),
            (mem_edgeSet_boxProd_inr _ _ _ _).mpr ⟨⟨h.1, h₂.1⟩, h₂.2⟩⟩
      left_inv := by rintro ⟨(⟨_, _⟩ | ⟨_, _⟩) | ⟨⟨_, _⟩, _⟩, _⟩ <;> rfl
      right_inv := by rintro ⟨⟨_, ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩, _⟩ <;> rfl }
  map_isLink_iff := by
    rintro ⟨⟨⟨e₁, b⟩ | ⟨a, e₂⟩, c⟩ | ⟨⟨a, b⟩, e₃⟩, _⟩ ⟨⟨⟨x₁, x₂⟩, x₃⟩, _⟩ ⟨⟨⟨y₁, y₂⟩, y₃⟩, _⟩
    · change (G₁ □ (G₂ □ G₃)).IsLink (.inl (e₁, (b, c))) (x₁, (x₂, x₃)) (y₁, (y₂, y₃)) ↔
        ((G₁ □ G₂) □ G₃).IsLink (.inl (.inl (e₁, b), c)) ((x₁, x₂), x₃) ((y₁, y₂), y₃)
      rw [boxProd_isLink_inl, boxProd_isLink_inl, boxProd_isLink_inl, vertexSet_boxProd,
        mem_prod, Prod.mk.injEq, Prod.mk.injEq]
      tauto
    · change (G₁ □ (G₂ □ G₃)).IsLink (.inr (a, .inl (e₂, c))) (x₁, (x₂, x₃)) (y₁, (y₂, y₃)) ↔
        ((G₁ □ G₂) □ G₃).IsLink (.inl (.inr (a, e₂), c)) ((x₁, x₂), x₃) ((y₁, y₂), y₃)
      rw [boxProd_isLink_inr, boxProd_isLink_inl, boxProd_isLink_inl, boxProd_isLink_inr]
      tauto
    · change (G₁ □ (G₂ □ G₃)).IsLink (.inr (a, .inr (b, e₃))) (x₁, (x₂, x₃)) (y₁, (y₂, y₃)) ↔
        ((G₁ □ G₂) □ G₃).IsLink (.inr ((a, b), e₃)) ((x₁, x₂), x₃) ((y₁, y₂), y₃)
      rw [boxProd_isLink_inr, boxProd_isLink_inr, boxProd_isLink_inr, vertexSet_boxProd,
        mem_prod, Prod.mk.injEq, Prod.mk.injEq]
      tauto

/-- Forward vertex action of `Graph.boxProdAssoc`. -/
theorem boxProdAssoc_apply (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂) (G₃ : Graph α₃ β₃)
    (x : V((G₁ □ G₂) □ G₃)) :
    ((boxProdAssoc G₁ G₂ G₃).vertexEquiv x : α₁ × α₂ × α₃) =
      (x.val.1.1, (x.val.1.2, x.val.2)) := rfl

/-- Inverse vertex action of `Graph.boxProdAssoc`. -/
theorem boxProdAssoc_symm_apply (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂) (G₃ : Graph α₃ β₃)
    (y : V(G₁ □ (G₂ □ G₃))) :
    ((boxProdAssoc G₁ G₂ G₃).vertexEquiv.symm y : (α₁ × α₂) × α₃) =
      ((y.val.1, y.val.2.1), y.val.2.2) := rfl

/-- Right unit isomorphism `G □ Graph.noEdge {()} Empty ≃g G`. -/
def boxProdUnitRight (G : Graph α₁ β₁) :
    G □ Graph.noEdge ({()} : Set Unit) Empty ≃g G where
  vertexEquiv :=
    { toFun := fun x ↦ ⟨x.val.1, x.property.1⟩
      invFun := fun x ↦ ⟨(x.val, ()), x.property, Set.mem_singleton ()⟩
      left_inv := fun ⟨⟨_, u⟩, _, hu⟩ ↦ by obtain rfl : u = () := hu; rfl
      right_inv := fun _ ↦ rfl }
  edgeEquiv :=
    { toFun
        | ⟨.inl (e₁, _), he⟩ => ⟨e₁, ((mem_edgeSet_boxProd_inl _ _ _ _).mp he).1⟩
        | ⟨.inr (_, e₂), _⟩ => Empty.elim e₂
      invFun := fun e₁ ↦
        ⟨.inl (e₁.val, ()),
          (mem_edgeSet_boxProd_inl _ _ _ _).mpr ⟨e₁.property, Set.mem_singleton ()⟩⟩
      left_inv := by
        rintro ⟨⟨e₁, u⟩ | ⟨_, e₂⟩, he⟩
        · obtain rfl : u = () := ((mem_edgeSet_boxProd_inl _ _ _ _).mp he).2; rfl
        · exact Empty.elim e₂
      right_inv := fun _ ↦ rfl }
  map_isLink_iff := by
    rintro ⟨⟨e₁, u⟩ | ⟨_, e₂⟩, he⟩ ⟨⟨x₁, ux⟩, hx⟩ ⟨⟨y₁, uy⟩, hy⟩
    · obtain rfl : u = () := ((mem_edgeSet_boxProd_inl _ _ _ _).mp he).2
      obtain rfl : ux = () := hx.2; obtain rfl : uy = () := hy.2
      simp only [Equiv.coe_fn_mk, boxProd_isLink_inl, vertexSet_noEdge, mem_singleton_iff, true_and]
    · exact Empty.elim e₂

/-- Left unit isomorphism `Graph.noEdge {()} Empty □ G ≃g G`. -/
def boxProdUnitLeft (G : Graph α₁ β₁) :
    Graph.noEdge ({()} : Set Unit) Empty □ G ≃g G :=
  (boxProdCommIso _ G).trans (boxProdUnitRight G)

/-- Graph isomorphisms preserve the cardinality of actual vertex sets. -/
theorem Iso.card_vertexSet_eq {G : Graph α₁ β₁} {H : Graph α₂ β₂} (Φ : G ≃g H) :
    Nat.card V(G) = Nat.card V(H) :=
  Nat.card_congr Φ.vertexEquiv

/-- Graph isomorphisms preserve the cardinality of actual edge sets. -/
theorem Iso.card_edgeSet_eq {G : Graph α₁ β₁} {H : Graph α₂ β₂} (Φ : G ≃g H) :
    Nat.card E(G) = Nat.card E(H) :=
  Nat.card_congr Φ.edgeEquiv

/-- Graph isomorphism between two simple multigraphs induced by an adjacency-preserving vertex
equivalence. -/
noncomputable def isoOfSimpleVertexEquiv {α β α' β' : Type*}
    (G : Graph α β) (H : Graph α' β') [G.Simple] [H.Simple] (eV : V(G) ≃ V(H))
    (hadj : ∀ u v : V(G), H.Adj (eV u) (eV v) ↔ G.Adj u v) : G ≃g H :=
  let eS : G.toSimpleGraph ≃g H.toSimpleGraph :=
    { toEquiv := eV
      map_rel_iff' := fun {u v} ↦ by
        simp only [toSimpleGraph_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
        exact and_congr_right fun _ ↦ hadj u v }
  let ΦS : Graph.ofSimpleGraph G.toSimpleGraph ≃g Graph.ofSimpleGraph H.toSimpleGraph :=
    { vertexEquiv :=
        { toFun := fun x ↦ ⟨eS x.val, Set.mem_univ _⟩
          invFun := fun y ↦ ⟨eS.symm y.val, Set.mem_univ _⟩
          left_inv := fun x ↦ Subtype.ext (eS.symm_apply_apply x.val)
          right_inv := fun y ↦ Subtype.ext (eS.apply_symm_apply y.val) }
      edgeEquiv :=
        { toFun := fun ⟨p, hp⟩ ↦ ⟨Sym2.map eS p, by
            induction p using Sym2.ind with | _ u v => exact eS.map_rel_iff.mpr hp⟩
          invFun := fun ⟨q, hq⟩ ↦ ⟨Sym2.map eS.symm q, by
            induction q using Sym2.ind with | _ u v => exact eS.symm.map_rel_iff.mpr hq⟩
          left_inv := fun ⟨p, _⟩ ↦ Subtype.ext (by simp [Sym2.map_map])
          right_inv := fun ⟨q, _⟩ ↦ Subtype.ext (by simp [Sym2.map_map]) }
      map_isLink_iff := fun ⟨p, hp⟩ x y ↦ by
        simp only [ofSimpleGraph_isLink, Equiv.coe_fn_mk]
        have hpG : p ∈ G.toSimpleGraph.edgeSet := hp
        rw [and_iff_left (by
          induction p using Sym2.ind with | _ u v => exact eS.map_rel_iff.mpr hp)]
        rw [and_iff_left hpG]
        have heq : s(eS x.val, eS y.val) = Sym2.map eS s(x.val, y.val) := rfl
        rw [heq, (Sym2.map.injective eS.injective).eq_iff] }
  G.ofSimpleGraphToSimpleGraphIso.symm.trans (ΦS.trans H.ofSimpleGraphToSimpleGraphIso)

/-- Transport a multigraph isomorphism `Φ : G ≃g H` to the underlying simple graphs. -/
def isoToSimpleGraphIso {α β α' β' : Type*} {G : Graph α β} {H : Graph α' β'}
    (Φ : G ≃g H) : G.toSimpleGraph ≃g H.toSimpleGraph where
  toEquiv := Φ.vertexEquiv
  map_rel_iff' := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    simp only [toSimpleGraph_adj, Subtype.ext_iff, ne_eq]
    rw [Subtype.ext_iff.symm.trans (Φ.vertexEquiv.injective.eq_iff.trans Subtype.ext_iff)]
    refine and_congr_right fun _ ↦ ⟨fun ⟨e', he'⟩ ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · exact ⟨Φ.edgeEquiv.symm ⟨e', he'.edge_mem⟩,
        (Φ.map_isLink_iff (Φ.edgeEquiv.symm ⟨e', he'.edge_mem⟩) ⟨x, hx⟩ ⟨y, hy⟩).mp
          (by simpa using he')⟩
    · exact ⟨Φ.edgeEquiv ⟨e, he.edge_mem⟩,
        (Φ.map_isLink_iff ⟨e, he.edge_mem⟩ ⟨x, hx⟩ ⟨y, hy⟩).mpr he⟩

/-- Induced-subgraph isomorphism induced by a multigraph isomorphism `Φ : G ≃g H`. -/
noncomputable def isoInduce {α β α' β' : Type*} {G : Graph α β} {H : Graph α' β'}
    (Φ : G ≃g H) {S : Set α} (hS : S ⊆ V(G)) :
    G.induce S ≃g H.induce (Φ.mapVertexSet S) where
  vertexEquiv :=
    { toFun := fun x ↦ ⟨(Φ.vertexEquiv ⟨x.val, hS x.property⟩ : α'),
        (Φ.mem_mapVertexSet_iff S (Φ.vertexEquiv ⟨x.val, hS x.property⟩)).mpr
          (by simpa using x.property)⟩
      invFun := fun y ↦
        ⟨(Φ.vertexEquiv.symm ⟨y.val, Φ.mapVertexSet_subset_vertexSet S y.property⟩ : α), by
        have hy :=
          (Φ.mem_mapVertexSet_iff S ⟨y.val, Φ.mapVertexSet_subset_vertexSet S y.property⟩).mp
            y.property
        simpa using hy⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp) }
  edgeEquiv :=
    { toFun := fun e ↦ ⟨(Φ.edgeEquiv ⟨e.val, (G.induce_le hS).edgeSet_mono e.property⟩ : β'), by
        obtain ⟨x, y, hxy, hxS, hyS⟩ := (G.induce S).exists_isLink_of_mem_edgeSet e.property
        rw [← Φ.map_isLink_iff ⟨e.val, (G.induce_le hS).edgeSet_mono e.property⟩
          ⟨x, hS hxS⟩ ⟨y, hS hyS⟩] at hxy
        exact IsLink.edge_mem (G := H.induce (Φ.mapVertexSet S)) ⟨hxy,
          (Φ.mem_mapVertexSet_iff S (Φ.vertexEquiv ⟨x, hS hxS⟩)).mpr (by simpa using hxS),
          (Φ.mem_mapVertexSet_iff S (Φ.vertexEquiv ⟨y, hS hyS⟩)).mpr (by simpa using hyS)⟩⟩
      invFun := fun e' ↦
        ⟨(Φ.edgeEquiv.symm ⟨e'.val,
          (H.induce_le (Φ.mapVertexSet_subset_vertexSet S)).edgeSet_mono e'.property⟩ : β), by
        obtain ⟨x', y', hx'y', hx'S, hy'S⟩ :=
          (H.induce (Φ.mapVertexSet S)).exists_isLink_of_mem_edgeSet e'.property
        have hx'V := Φ.mapVertexSet_subset_vertexSet S hx'S
        have hy'V := Φ.mapVertexSet_subset_vertexSet S hy'S
        have hxS : (Φ.vertexEquiv.symm ⟨x', hx'V⟩ : α) ∈ S := by
          simpa using (Φ.mem_mapVertexSet_iff S ⟨x', hx'V⟩).mp hx'S
        have hyS : (Φ.vertexEquiv.symm ⟨y', hy'V⟩ : α) ∈ S := by
          simpa using (Φ.mem_mapVertexSet_iff S ⟨y', hy'V⟩).mp hy'S
        have hlink : G.IsLink
            (Φ.edgeEquiv.symm ⟨e'.val,
              (H.induce_le (Φ.mapVertexSet_subset_vertexSet S)).edgeSet_mono e'.property⟩ : β)
            (Φ.vertexEquiv.symm ⟨x', hx'V⟩ : α) (Φ.vertexEquiv.symm ⟨y', hy'V⟩ : α) := by
          rw [← Φ.map_isLink_iff]
          simpa using hx'y'
        exact IsLink.edge_mem (G := G.induce S) ⟨hlink, hxS, hyS⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp) }
  map_isLink_iff := by
    rintro ⟨e, he⟩ ⟨x, hx⟩ ⟨y, hy⟩
    have hx' : (Φ.vertexEquiv ⟨x, hS hx⟩ : α') ∈ Φ.mapVertexSet S :=
      (Φ.mem_mapVertexSet_iff S (Φ.vertexEquiv ⟨x, hS hx⟩)).mpr (by simpa using hx)
    have hy' : (Φ.vertexEquiv ⟨y, hS hy⟩ : α') ∈ Φ.mapVertexSet S :=
      (Φ.mem_mapVertexSet_iff S (Φ.vertexEquiv ⟨y, hS hy⟩)).mpr (by simpa using hy)
    have h1 : (H.induce (Φ.mapVertexSet S)).IsLink
        (Φ.edgeEquiv ⟨e, (G.induce_le hS).edgeSet_mono he⟩ : β')
        (Φ.vertexEquiv ⟨x, hS hx⟩ : α') (Φ.vertexEquiv ⟨y, hS hy⟩ : α') ↔
        H.IsLink (Φ.edgeEquiv ⟨e, (G.induce_le hS).edgeSet_mono he⟩ : β')
          (Φ.vertexEquiv ⟨x, hS hx⟩ : α') (Φ.vertexEquiv ⟨y, hS hy⟩ : α') :=
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx', hy'⟩⟩
    have h2 : (G.induce S).IsLink e x y ↔ G.IsLink e x y :=
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx, hy⟩⟩
    exact h1.trans ((Φ.map_isLink_iff ⟨e, (G.induce_le hS).edgeSet_mono he⟩
      ⟨x, hS hx⟩ ⟨y, hS hy⟩).trans h2.symm)

/-- Canonical isomorphism `G₁.induce S₁ □ G₂.induce S₂ ≃g (G₁ □ G₂).induce (S₁ ×ˢ S₂)`. -/
noncomputable def induceBoxProdIso {α₁ β₁ α₂ β₂ : Type*}
    (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂) {S₁ : Set α₁} {S₂ : Set α₂}
    (hS₁ : S₁ ⊆ V(G₁)) (hS₂ : S₂ ⊆ V(G₂)) :
    G₁.induce S₁ □ G₂.induce S₂ ≃g (G₁ □ G₂).induce (S₁ ×ˢ S₂) where
  vertexEquiv :=
    { toFun := fun x ↦ ⟨x.val, x.property⟩
      invFun := fun x ↦ ⟨x.val, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  edgeEquiv :=
    { toFun
        | ⟨.inl (e₁, b), he⟩ =>
          ⟨.inl (e₁, b), by
            obtain ⟨h1, hb⟩ := (mem_edgeSet_boxProd_inl _ _ _ _).mp he
            obtain ⟨x₁, y₁, hlink₁, hx₁, hy₁⟩ := (G₁.induce S₁).exists_isLink_of_mem_edgeSet h1
            exact IsLink.edge_mem (G := (G₁ □ G₂).induce (S₁ ×ˢ S₂))
              (x := (x₁, b)) (y := (y₁, b))
              ⟨⟨rfl, rfl, hS₂ hb, hlink₁⟩, ⟨hx₁, hb⟩, ⟨hy₁, hb⟩⟩⟩
        | ⟨.inr (a, e₂), he⟩ =>
          ⟨.inr (a, e₂), by
            obtain ⟨ha, h2⟩ := (mem_edgeSet_boxProd_inr _ _ _ _).mp he
            obtain ⟨x₂, y₂, hlink₂, hx₂, hy₂⟩ := (G₂.induce S₂).exists_isLink_of_mem_edgeSet h2
            exact IsLink.edge_mem (G := (G₁ □ G₂).induce (S₁ ×ˢ S₂))
              (x := (a, x₂)) (y := (a, y₂))
              ⟨⟨rfl, rfl, hS₁ ha, hlink₂⟩, ⟨ha, hx₂⟩, ⟨ha, hy₂⟩⟩⟩
      invFun
        | ⟨.inl (e₁, b), he⟩ =>
          ⟨.inl (e₁, b), by
            obtain ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, ⟨rfl, _, _, hlink₁⟩, ⟨hx₁, hx₂⟩, ⟨hy₁, _⟩⟩ :=
              ((G₁ □ G₂).induce (S₁ ×ˢ S₂)).exists_isLink_of_mem_edgeSet he
            exact (mem_edgeSet_boxProd_inl _ _ _ _).mpr
              ⟨IsLink.edge_mem (G := G₁.induce S₁) ⟨hlink₁, hx₁, hy₁⟩, hx₂⟩⟩
        | ⟨.inr (a, e₂), he⟩ =>
          ⟨.inr (a, e₂), by
            obtain ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, ⟨rfl, _, _, hlink₂⟩, ⟨hx₁, hx₂⟩, ⟨_, hy₂⟩⟩ :=
              ((G₁ □ G₂).induce (S₁ ×ˢ S₂)).exists_isLink_of_mem_edgeSet he
            exact (mem_edgeSet_boxProd_inr _ _ _ _).mpr
              ⟨hx₁, IsLink.edge_mem (G := G₂.induce S₂) ⟨hlink₂, hx₂, hy₂⟩⟩⟩
      left_inv := by rintro ⟨⟨_, _⟩ | ⟨_, _⟩, _⟩ <;> rfl
      right_inv := by rintro ⟨⟨_, _⟩ | ⟨_, _⟩, _⟩ <;> rfl }
  map_isLink_iff := by
    rintro ⟨⟨e₁, b⟩ | ⟨a, e₂⟩, _⟩ ⟨⟨x₁, x₂⟩, _⟩ ⟨⟨y₁, y₂⟩, _⟩
    · refine ⟨fun ⟨⟨h1, h2, _, h3⟩, ⟨hx1, hx2⟩, ⟨hy1, _⟩⟩ ↦
          ⟨h1, h2, h1 ▸ hx2, h3, hx1, hy1⟩,
        fun ⟨h1, h2, hb, h3, hx1, hy1⟩ ↦
          ⟨⟨h1, h2, hS₂ hb, h3⟩, ⟨hx1, h1 ▸ hb⟩, ⟨hy1, h2 ▸ hb⟩⟩⟩
    · refine ⟨fun ⟨⟨h1, h2, _, h3⟩, ⟨ha, hx2⟩, ⟨_, hy2⟩⟩ ↦
          ⟨h1, h2, h1 ▸ ha, h3, hx2, hy2⟩,
        fun ⟨h1, h2, ha, h3, hx2, hy2⟩ ↦
          ⟨⟨h1, h2, hS₁ ha, h3⟩, ⟨h1 ▸ ha, hx2⟩, ⟨h2 ▸ ha, hy2⟩⟩⟩

/-- Isomorphism invariance of `Graph.Loopless`. -/
theorem isoLooplessIff {α β α' β' : Type*} {G : Graph α β} {H : Graph α' β'}
    (Φ : G ≃g H) : G.Loopless ↔ H.Loopless := by
  refine ⟨fun h ↦ ⟨fun e' y hy ↦ ?_⟩, fun h ↦ ⟨fun e x hx ↦ ?_⟩⟩
  · exact h.not_isLoopAt (Φ.edgeEquiv.symm ⟨e', hy.edge_mem⟩)
      (Φ.vertexEquiv.symm ⟨y, hy.left_mem⟩)
      ((Φ.map_isLink_iff (Φ.edgeEquiv.symm ⟨e', hy.edge_mem⟩)
        (Φ.vertexEquiv.symm ⟨y, hy.left_mem⟩) (Φ.vertexEquiv.symm ⟨y, hy.left_mem⟩)).mp
        (by simpa using hy))
  · exact h.not_isLoopAt (Φ.edgeEquiv ⟨e, hx.edge_mem⟩)
      (Φ.vertexEquiv ⟨x, hx.left_mem⟩)
      ((Φ.map_isLink_iff ⟨e, hx.edge_mem⟩ ⟨x, hx.left_mem⟩ ⟨x, hx.left_mem⟩).mpr hx)

/-- If `G` is finite with nonempty vertex set and `G ≃g G₁ □ G₂`, then both factors `G₁` and
`G₂` have finite vertex and edge sets. -/
theorem finite_factors_of_iso_boxProd {α β α₁ β₁ α₂ β₂ : Type*}
    {G : Graph α β} {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    [Finite V(G)] [Finite E(G)] (hpos : 0 < Nat.card V(G)) (Φ : G ≃g G₁ □ G₂) :
    Finite V(G₁) ∧ Finite E(G₁) ∧ Finite V(G₂) ∧ Finite E(G₂) := by
  have _ : Finite V(G₁ □ G₂) := Φ.vertexEquiv.finite_iff.mp inferInstance
  have _ : Finite E(G₁ □ G₂) := Φ.edgeEquiv.finite_iff.mp inferInstance
  have hpos' : 0 < Nat.card V(G₁ □ G₂) := Φ.card_vertexSet_eq ▸ hpos
  obtain ⟨⟨⟨v₁, v₂⟩, hv₁, hv₂⟩⟩ := Nat.card_pos_iff.mp hpos'
  have hV₁ : Finite V(G₁) :=
    Finite.of_injective (fun x : V(G₁) ↦ (⟨(x.val, v₂), x.property, hv₂⟩ : V(G₁ □ G₂)))
      (fun _ _ h ↦ Subtype.ext (congrArg Prod.fst (congrArg Subtype.val h)))
  have hV₂ : Finite V(G₂) :=
    Finite.of_injective (fun y : V(G₂) ↦ (⟨(v₁, y.val), hv₁, y.property⟩ : V(G₁ □ G₂)))
      (fun _ _ h ↦ Subtype.ext (congrArg Prod.snd (congrArg Subtype.val h)))
  have hE₁ : Finite E(G₁) :=
    Finite.of_injective (fun e₁ : E(G₁) ↦
        (⟨Sum.inl (e₁.val, v₂), Or.inl ⟨(e₁.val, v₂), ⟨e₁.property, hv₂⟩, rfl⟩⟩ : E(G₁ □ G₂)))
      (fun _ _ h ↦ Subtype.ext (congrArg Prod.fst (Sum.inl.inj (congrArg Subtype.val h))))
  have hE₂ : Finite E(G₂) :=
    Finite.of_injective (fun e₂ : E(G₂) ↦
        (⟨Sum.inr (v₁, e₂.val), Or.inr ⟨(v₁, e₂.val), ⟨hv₁, e₂.property⟩, rfl⟩⟩ : E(G₁ □ G₂)))
      (fun _ _ h ↦ Subtype.ext (congrArg Prod.snd (Sum.inr.inj (congrArg Subtype.val h))))
  exact ⟨hV₁, hE₁, hV₂, hE₂⟩

end BoxProd

end Graph
