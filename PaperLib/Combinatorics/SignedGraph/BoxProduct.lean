/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SignedGraph.Switching
public import Mathlib.Combinatorics.SimpleGraph.Prod

import TauCeti.Combinatorics.Graph.Simple

/-!
# Cartesian Products of Multigraphs and Signed Multigraphs

This module develops the Cartesian (box) product `Graph.boxProd` on arbitrary undirected
multigraphs `G : Graph α₁ β₁` and `H : Graph α₂ β₂` (preserving edge multiplicity and loops in
every fiber), establishes its structural properties (looplessness, simplicity, finiteness,
subgraph monotonicity, empty-factor collapse), constructs factor layer homomorphisms, induced layer
isomorphisms, coordinate-swap commutativity, functoriality on morphisms and isomorphisms, and
compatibility with `SimpleGraph.boxProd`.

On signed multigraphs `Sg₁ : SignedGraph α₁ β₁` and `Sg₂ : SignedGraph α₂ β₂`, we define induced
signed multigraphs (`SignedGraph.induce`) and the Type 1 signed Cartesian product
(`SignedGraph.boxProd`), prove sign-operation laws, signed subgraph monotonicity, layer embeddings,
commutativity, functoriality, and the signed digon-graph Cartesian product isomorphism, establish
the **Germina--Zaslavsky balance theorem** characterizing Harary balance of `Sg₁.boxProd Sg₂`
(together with preservation of Davis clusterability), and construct explicit boundary and `K₃`
triangle witnesses.

## Main declarations

* **Multigraph Cartesian product**:
  `Graph.boxProd`, `Graph.boxProd_def`, `Graph.vertexSet_boxProd`, `Graph.edgeSet_boxProd`,
  `Graph.mem_edgeSet_boxProd_inl`, `Graph.mem_edgeSet_boxProd_inr`, `Graph.boxProd_isLink_inl`,
  `Graph.boxProd_isLink_inr`, `Graph.boxProd_isLink_iff`.
* **Structural properties of multigraph Cartesian products**:
  `Graph.boxProd_loopless`, `Graph.boxProd_simple`, `Graph.boxProd_finite_vertexSet`,
  `Graph.boxProd_finite_edgeSet`, `Graph.boxProd_mono_left`, `Graph.boxProd_mono_right`,
  `Graph.boxProd_mono`, `Graph.boxProd_eq_bot_of_left_vertexSet_eq_empty`,
  `Graph.boxProd_eq_bot_of_right_vertexSet_eq_empty`.
* **Layers, commutativity, functoriality, and simple-graph compatibility**:
  `Graph.boxProdLayerLeftHom`, `Graph.boxProdLayerRightHom`, `Graph.boxProdLayerLeftIso`,
  `Graph.boxProdLayerRightIso`, `Graph.boxProdCommIso`, `Graph.Hom.boxProd`, `Graph.Iso.boxProd`,
  `Graph.ofSimpleGraphBoxProdIso`.
* **Induced signed multigraphs and Type 1 signed Cartesian products**:
  `SignedGraph.induce`, `SignedGraph.induce_isSignedSubgraph`, `SignedGraph.boxProd`,
  `SignedGraph.posGraph_boxProd`, `SignedGraph.neg_boxProd`, `SignedGraph.allPos_boxProd`,
  `SignedGraph.allNeg_boxProd`, `SignedGraph.IsSignedSubgraph.boxProd`,
  `SignedGraph.boxProdLayerLeftHom`, `SignedGraph.boxProdLayerRightHom`,
  `SignedGraph.boxProdLayerLeftIso`, `SignedGraph.boxProdLayerRightIso`,
  `SignedGraph.boxProdCommIso`, `SignedGraph.Hom.boxProd`, `SignedGraph.Iso.boxProd`.
* **Signed digon-graph Cartesian product isomorphism**:
  `SignedGraph.digonGraphBoxProdIso`,
  `SignedGraph.digonGraphBoxProdIso_comp_homDigonGraph_map_sign`,
  `SignedGraph.digonGraphBoxProd_switch_iso`.
* **Germina--Zaslavsky balance theorem, clusterability, and witnesses**:
  `SignedGraph.Hom.isBalanced`, `SignedGraph.IsBalanced.induce`, `SignedGraph.IsBalanced.boxProd`,
  `SignedGraph.isBalanced_boxProd_iff`, `SignedGraph.IsClusterable.boxProd`,
  `SignedGraph.isBalanced_boxProd_of_left_vertexSet_eq_empty`,
  `SignedGraph.isBalanced_boxProd_of_right_vertexSet_eq_empty`,
  `SignedGraph.isBalanced_allPos_boxProd`, `SignedGraph.isBalanced_balancedTriangle_boxProd`,
  `SignedGraph.not_isBalanced_balancedTriangle_boxProd_weaklyNeg`,
  `SignedGraph.not_isBalanced_weaklyNegTriangle_boxProd_balanced`,
  `SignedGraph.isClusterable_allNegTriangle_boxProd`.

## References

* Ebode Atangana Pie Desire, *Circular chromatic number of Cartesian product of signed graphs*,
  arXiv:2404.06360 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped Graph Sym2 SimpleGraph

universe u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄

namespace Graph

/-! ### 1. The Multigraph Cartesian Product -/

section BoxProdDef

variable {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}

/-- The Cartesian (box) product `G.boxProd H` of two undirected multigraphs `G` and `H`, with
vertex set `V(G) ×ˢ V(H)` and disjoint edge copies `(E(G) ×ˢ V(H)) ⊕ (V(G) ×ˢ E(H))`. -/
def boxProd (G : Graph α₁ β₁) (H : Graph α₂ β₂) :
    Graph (α₁ × α₂) ((β₁ × α₂) ⊕ (α₁ × β₂)) where
  vertexSet := V(G) ×ˢ V(H)
  edgeSet := (Sum.inl '' (E(G) ×ˢ V(H))) ∪ (Sum.inr '' (V(G) ×ˢ E(H)))
  IsLink
    | .inl (e₁, x), p, q => p.2 = x ∧ q.2 = x ∧ x ∈ V(H) ∧ G.IsLink e₁ p.1 q.1
    | .inr (u, e₂), p, q => p.1 = u ∧ q.1 = u ∧ u ∈ V(G) ∧ H.IsLink e₂ p.2 q.2
  isLink_symm := by
    rintro (⟨e₁, x⟩ | ⟨u, e₂⟩) -
    · exact ⟨fun _ _ ⟨hp, hq, hx, hlink⟩ ↦ ⟨hq, hp, hx, hlink.symm⟩⟩
    · exact ⟨fun _ _ ⟨hp, hq, hu, hlink⟩ ↦ ⟨hq, hp, hu, hlink.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro (⟨e₁, x⟩ | ⟨u, e₂⟩) p q v w h₁ h₂
    · rcases h₁ with ⟨hp2, hq2, -, hpq⟩
      rcases h₂ with ⟨hv2, hw2, -, hvw⟩
      rcases hpq.left_eq_or_eq hvw with hpv | hpw
      · exact Or.inl (Prod.ext hpv (hp2.trans hv2.symm))
      · exact Or.inr (Prod.ext hpw (hp2.trans hw2.symm))
    · rcases h₁ with ⟨hp1, hq1, -, hpq⟩
      rcases h₂ with ⟨hv1, hw1, -, hvw⟩
      rcases hpq.left_eq_or_eq hvw with hpv | hpw
      · exact Or.inl (Prod.ext (hp1.trans hv1.symm) hpv)
      · exact Or.inr (Prod.ext (hp1.trans hw1.symm) hpw)
  edge_mem_iff_exists_isLink := by
    rintro (⟨e₁, x⟩ | ⟨u, e₂⟩)
    · refine ⟨?_, fun ⟨_, _, _, _, hx, hab⟩ ↦ Or.inl ⟨(e₁, x), ⟨hab.edge_mem, hx⟩, rfl⟩⟩
      rintro (⟨⟨e₁', x'⟩, ⟨he₁', hx'⟩, h⟩ | ⟨_, _, h⟩)
      · cases h
        obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet he₁'
        exact ⟨(a, x), (b, x), rfl, rfl, hx', hab⟩
      · cases h
    · refine ⟨?_, fun ⟨_, _, _, _, hu, hab⟩ ↦ Or.inr ⟨(u, e₂), ⟨hu, hab.edge_mem⟩, rfl⟩⟩
      rintro (⟨_, _, h⟩ | ⟨⟨u', e₂'⟩, ⟨hu', he₂'⟩, h⟩)
      · cases h
      · cases h
        obtain ⟨a, b, hab⟩ := H.exists_isLink_of_mem_edgeSet he₂'
        exact ⟨(u, a), (u, b), rfl, rfl, hu', hab⟩
  left_mem_of_isLink := by
    rintro (⟨e₁, x⟩ | ⟨u, e₂⟩) p q
    · rintro ⟨hp2, -, hx, hab⟩; exact ⟨hab.left_mem, hp2 ▸ hx⟩
    · rintro ⟨hp1, -, hu, hab⟩; exact ⟨hp1 ▸ hu, hab.left_mem⟩

/-- Definitional unfolding of `Graph.boxProd`. -/
theorem boxProd_def (G : Graph α₁ β₁) (H : Graph α₂ β₂) :
    G.boxProd H =
      { vertexSet := V(G) ×ˢ V(H)
        edgeSet := (Sum.inl '' (E(G) ×ˢ V(H))) ∪ (Sum.inr '' (V(G) ×ˢ E(H)))
        IsLink := fun
          | .inl (e₁, x), p, q => p.2 = x ∧ q.2 = x ∧ x ∈ V(H) ∧ G.IsLink e₁ p.1 q.1
          | .inr (u, e₂), p, q => p.1 = u ∧ q.1 = u ∧ u ∈ V(G) ∧ H.IsLink e₂ p.2 q.2
        isLink_symm := (G.boxProd H).isLink_symm
        eq_or_eq_of_isLink_of_isLink := (G.boxProd H).eq_or_eq_of_isLink_of_isLink
        edge_mem_iff_exists_isLink := (G.boxProd H).edge_mem_iff_exists_isLink
        left_mem_of_isLink := (G.boxProd H).left_mem_of_isLink } := rfl

/-- The vertex set of `G.boxProd H` is `V(G) ×ˢ V(H)`. -/
@[simp, grind =]
theorem vertexSet_boxProd (G : Graph α₁ β₁) (H : Graph α₂ β₂) :
    V(G.boxProd H) = V(G) ×ˢ V(H) := rfl

/-- The edge set of `G.boxProd H` is `(Sum.inl '' (E(G) ×ˢ V(H))) ∪ (Sum.inr '' (V(G) ×ˢ E(H)))`. -/
theorem edgeSet_boxProd (G : Graph α₁ β₁) (H : Graph α₂ β₂) :
    E(G.boxProd H) = (Sum.inl '' (E(G) ×ˢ V(H))) ∪ (Sum.inr '' (V(G) ×ˢ E(H))) := rfl

/-- Membership of a left-factor edge `Sum.inl (e₁, x)` in `E(G.boxProd H)`. -/
@[simp]
theorem mem_edgeSet_boxProd_inl (G : Graph α₁ β₁) (H : Graph α₂ β₂) (e₁ : β₁) (x : α₂) :
    Sum.inl (e₁, x) ∈ E(G.boxProd H) ↔ e₁ ∈ E(G) ∧ x ∈ V(H) := by
  simp [edgeSet_boxProd]

/-- Membership of a right-factor edge `Sum.inr (u, e₂)` in `E(G.boxProd H)`. -/
@[simp]
theorem mem_edgeSet_boxProd_inr (G : Graph α₁ β₁) (H : Graph α₂ β₂) (u : α₁) (e₂ : β₂) :
    Sum.inr (u, e₂) ∈ E(G.boxProd H) ↔ u ∈ V(G) ∧ e₂ ∈ E(H) := by
  simp [edgeSet_boxProd]

/-- Link characterization for a left-factor edge `Sum.inl (e₁, x)` in `G.boxProd H`. -/
@[simp, grind =]
theorem boxProd_isLink_inl (G : Graph α₁ β₁) (H : Graph α₂ β₂) (e₁ : β₁) (x : α₂)
    (p q : α₁ × α₂) :
    (G.boxProd H).IsLink (.inl (e₁, x)) p q ↔
      p.2 = x ∧ q.2 = x ∧ x ∈ V(H) ∧ G.IsLink e₁ p.1 q.1 := Iff.rfl

/-- Link characterization for a right-factor edge `Sum.inr (u, e₂)` in `G.boxProd H`. -/
@[simp, grind =]
theorem boxProd_isLink_inr (G : Graph α₁ β₁) (H : Graph α₂ β₂) (u : α₁) (e₂ : β₂)
    (p q : α₁ × α₂) :
    (G.boxProd H).IsLink (.inr (u, e₂)) p q ↔
      p.1 = u ∧ q.1 = u ∧ u ∈ V(G) ∧ H.IsLink e₂ p.2 q.2 := Iff.rfl

/-- General link characterization in `G.boxProd H`. -/
theorem boxProd_isLink_iff (G : Graph α₁ β₁) (H : Graph α₂ β₂)
    (f : (β₁ × α₂) ⊕ (α₁ × β₂)) (p q : α₁ × α₂) :
    (G.boxProd H).IsLink f p q ↔
      (∃ e₁ x, f = .inl (e₁, x) ∧ p.2 = x ∧ q.2 = x ∧ x ∈ V(H) ∧ G.IsLink e₁ p.1 q.1) ∨
        (∃ u e₂, f = .inr (u, e₂) ∧ p.1 = u ∧ q.1 = u ∧ u ∈ V(G) ∧ H.IsLink e₂ p.2 q.2) := by
  rcases f with ⟨e₁, x⟩ | ⟨u, e₂⟩
  · constructor
    · intro h; exact Or.inl ⟨e₁, x, rfl, h⟩
    · rintro (⟨e₁', x', h, hpq⟩ | ⟨_, _, h, _⟩)
      · cases h; exact hpq
      · cases h
  · constructor
    · intro h; exact Or.inr ⟨u, e₂, rfl, h⟩
    · rintro (⟨_, _, h, _⟩ | ⟨u', e₂', h, hpq⟩)
      · cases h
      · cases h; exact hpq

end BoxProdDef

/-! ### 2. Structural Properties of Multigraph Cartesian Products -/

section StructuralProperties

variable {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}

/-- If `G` and `H` are loopless, then `G.boxProd H` is loopless. -/
theorem boxProd_loopless (G : Graph α₁ β₁) (H : Graph α₂ β₂) [G.Loopless] [H.Loopless] :
    (G.boxProd H).Loopless where
  not_isLoopAt := by
    rintro (⟨e₁, x⟩ | ⟨u, e₂⟩) p
    · rintro ⟨-, -, -, hp⟩; exact G.not_isLoopAt e₁ p.1 hp
    · rintro ⟨-, -, -, hp⟩; exact H.not_isLoopAt e₂ p.2 hp

/-- If `G` and `H` are simple, then `G.boxProd H` is simple. -/
theorem boxProd_simple (G : Graph α₁ β₁) (H : Graph α₂ β₂) [G.Simple] [H.Simple] :
    (G.boxProd H).Simple where
  toLoopless := boxProd_loopless G H
  eq_of_isLink := by
    rintro (⟨e₁, x⟩ | ⟨u, e₂⟩) (⟨e₁', x'⟩ | ⟨u', e₂'⟩) p q h₁ h₂
    · rcases h₁ with ⟨hp2, -, -, hpq⟩; rcases h₂ with ⟨hp2', -, -, hpq'⟩
      exact congrArg Sum.inl (Prod.ext (hpq.eq hpq') (hp2.symm.trans hp2'))
    · rcases h₁ with ⟨-, -, -, hpq⟩; rcases h₂ with ⟨hp1, hq1, -, -⟩
      exact absurd (hp1.trans hq1.symm) hpq.ne
    · rcases h₁ with ⟨hp1, hq1, -, -⟩; rcases h₂ with ⟨-, -, -, hpq'⟩
      exact absurd (hp1.trans hq1.symm) hpq'.ne
    · rcases h₁ with ⟨hp1, -, -, hpq⟩; rcases h₂ with ⟨hp1', -, -, hpq'⟩
      exact congrArg Sum.inr (Prod.ext (hp1.symm.trans hp1') (hpq.eq hpq'))

/-- If `V(G)` and `V(H)` are finite, then `V(G.boxProd H)` is finite. -/
theorem boxProd_finite_vertexSet (G : Graph α₁ β₁) (H : Graph α₂ β₂)
    [Finite V(G)] [Finite V(H)] : Finite V(G.boxProd H) := by
  rw [vertexSet_boxProd]
  exact ((Set.toFinite V(G)).prod (Set.toFinite V(H))).to_subtype

/-- If `V(G)`, `E(G)`, `V(H)`, and `E(H)` are finite, then `E(G.boxProd H)` is finite. -/
theorem boxProd_finite_edgeSet (G : Graph α₁ β₁) (H : Graph α₂ β₂)
    [Finite V(G)] [Finite E(G)] [Finite V(H)] [Finite E(H)] : Finite E(G.boxProd H) := by
  rw [edgeSet_boxProd]
  have h₁ : (Sum.inl '' (E(G) ×ˢ V(H)) : Set ((β₁ × α₂) ⊕ (α₁ × β₂))).Finite :=
    ((Set.toFinite E(G)).prod (Set.toFinite V(H))).image _
  have h₂ : (Sum.inr '' (V(G) ×ˢ E(H)) : Set ((β₁ × α₂) ⊕ (α₁ × β₂))).Finite :=
    ((Set.toFinite V(G)).prod (Set.toFinite E(H))).image _
  exact (h₁.union h₂).to_subtype

/-- Left subgraph monotonicity of `Graph.boxProd`. -/
theorem boxProd_mono_left {G₁ G₂ : Graph α₁ β₁} (hG : G₁ ≤ G₂) (H : Graph α₂ β₂) :
    G₁.boxProd H ≤ G₂.boxProd H where
  vertexSet_mono _ hp := ⟨hG.vertexSet_mono hp.1, hp.2⟩
  isLink_mono := by
    rintro (⟨e₁, x⟩ | ⟨u, e₂⟩) p q
    · rintro ⟨hp2, hq2, hx, hpq⟩; exact ⟨hp2, hq2, hx, hpq.mono hG⟩
    · rintro ⟨hp1, hq1, hu, hpq⟩; exact ⟨hp1, hq1, hG.vertexSet_mono hu, hpq⟩

/-- Right subgraph monotonicity of `Graph.boxProd`. -/
theorem boxProd_mono_right (G : Graph α₁ β₁) {H₁ H₂ : Graph α₂ β₂} (hH : H₁ ≤ H₂) :
    G.boxProd H₁ ≤ G.boxProd H₂ where
  vertexSet_mono _ hp := ⟨hp.1, hH.vertexSet_mono hp.2⟩
  isLink_mono := by
    rintro (⟨e₁, x⟩ | ⟨u, e₂⟩) p q
    · rintro ⟨hp2, hq2, hx, hpq⟩; exact ⟨hp2, hq2, hH.vertexSet_mono hx, hpq⟩
    · rintro ⟨hp1, hq1, hu, hpq⟩; exact ⟨hp1, hq1, hu, hpq.mono hH⟩

/-- Subgraph monotonicity of `Graph.boxProd` in both factors. -/
@[gcongr]
theorem boxProd_mono {G₁ G₂ : Graph α₁ β₁} {H₁ H₂ : Graph α₂ β₂}
    (hG : G₁ ≤ G₂) (hH : H₁ ≤ H₂) : G₁.boxProd H₁ ≤ G₂.boxProd H₂ :=
  (boxProd_mono_left hG H₁).trans (boxProd_mono_right G₂ hH)

/-- If `V(G) = ∅`, then `G.boxProd H = ⊥`. -/
theorem boxProd_eq_bot_of_left_vertexSet_eq_empty (G : Graph α₁ β₁) (H : Graph α₂ β₂)
    (hG : V(G) = ∅) : G.boxProd H = ⊥ :=
  vertexSet_eq_empty_iff.mp (by simp [hG])

/-- If `V(H) = ∅`, then `G.boxProd H = ⊥`. -/
theorem boxProd_eq_bot_of_right_vertexSet_eq_empty (G : Graph α₁ β₁) (H : Graph α₂ β₂)
    (hH : V(H) = ∅) : G.boxProd H = ⊥ :=
  vertexSet_eq_empty_iff.mp (by simp [hH])

end StructuralProperties

/-! ### 3. Layer Morphisms, Induced Layer Isomorphisms, Commutativity, and Functoriality -/

section LayersAndFunctoriality

variable {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
variable {α₃ : Type u₃} {β₃ : Type v₃} {α₄ : Type u₄} {β₄ : Type v₄}

/-- The left-factor layer homomorphism `G → G.boxProd H` at `x ∈ V(H)`. -/
def boxProdLayerLeftHom (G : Graph α₁ β₁) (H : Graph α₂ β₂) (x : V(H)) :
    G.Hom (G.boxProd H) where
  vertexFun u := ⟨(u.val, x.val), ⟨u.property, x.property⟩⟩
  edgeFun e := ⟨.inl (e.val, x.val),
      (mem_edgeSet_boxProd_inl G H e.val x.val).mpr ⟨e.property, x.property⟩⟩
  map_isLink _ _ _ h := ⟨rfl, rfl, x.property, h⟩

/-- Vertex action of `Graph.boxProdLayerLeftHom`. -/
@[simp]
theorem boxProdLayerLeftHom_vertexFun (G : Graph α₁ β₁) (H : Graph α₂ β₂) (x : V(H))
    (u : V(G)) : ((G.boxProdLayerLeftHom H x).vertexFun u : α₁ × α₂) = (u.val, x.val) := rfl

/-- Edge action of `Graph.boxProdLayerLeftHom`. -/
@[simp]
theorem boxProdLayerLeftHom_edgeFun (G : Graph α₁ β₁) (H : Graph α₂ β₂) (x : V(H))
    (e : E(G)) : ((G.boxProdLayerLeftHom H x).edgeFun e : (β₁ × α₂) ⊕ (α₁ × β₂)) =
      .inl (e.val, x.val) := rfl

/-- The right-factor layer homomorphism `H → G.boxProd H` at `u ∈ V(G)`. -/
def boxProdLayerRightHom (G : Graph α₁ β₁) (H : Graph α₂ β₂) (u : V(G)) :
    H.Hom (G.boxProd H) where
  vertexFun x := ⟨(u.val, x.val), ⟨u.property, x.property⟩⟩
  edgeFun e := ⟨.inr (u.val, e.val),
      (mem_edgeSet_boxProd_inr G H u.val e.val).mpr ⟨u.property, e.property⟩⟩
  map_isLink _ _ _ h := ⟨rfl, rfl, u.property, h⟩

/-- Vertex action of `Graph.boxProdLayerRightHom`. -/
@[simp]
theorem boxProdLayerRightHom_vertexFun (G : Graph α₁ β₁) (H : Graph α₂ β₂) (u : V(G))
    (x : V(H)) : ((G.boxProdLayerRightHom H u).vertexFun x : α₁ × α₂) = (u.val, x.val) := rfl

/-- Edge action of `Graph.boxProdLayerRightHom`. -/
@[simp]
theorem boxProdLayerRightHom_edgeFun (G : Graph α₁ β₁) (H : Graph α₂ β₂) (u : V(G))
    (e : E(H)) : ((G.boxProdLayerRightHom H u).edgeFun e : (β₁ × α₂) ⊕ (α₁ × β₂)) =
      .inr (u.val, e.val) := rfl

/-- When `H` is loopless, `G` is isomorphic to the induced layer `(G.boxProd H)[V(G) ×ˢ {x}]`. -/
def boxProdLayerLeftIso (G : Graph α₁ β₁) (H : Graph α₂ β₂) [H.Loopless] (x : V(H)) :
    G.Iso ((G.boxProd H).induce (V(G) ×ˢ {x.val})) where
  vertexEquiv :=
    { toFun u := ⟨(u.val, x.val), ⟨u.property, rfl⟩⟩
      invFun p := ⟨p.val.1, p.property.1⟩
      left_inv _ := rfl
      right_inv p := Subtype.ext (Prod.ext rfl p.property.2.symm) }
  edgeEquiv :=
    { toFun e :=
        ⟨.inl (e.val, x.val), by
          obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet e.property
          exact ⟨(a, x.val), (b, x.val), ⟨rfl, rfl, x.property, hab⟩,
            ⟨hab.left_mem, rfl⟩, ⟨hab.right_mem, rfl⟩⟩⟩
      invFun f :=
        match f with
        | ⟨.inl (e₁, _), hf⟩ =>
          ⟨e₁, by obtain ⟨_, _, ⟨-, -, -, hpq⟩, -, -⟩ := hf; exact hpq.edge_mem⟩
        | ⟨.inr (_, e₂), hf⟩ =>
          False.elim (by
            obtain ⟨_, _, ⟨-, -, -, hpq⟩, ⟨-, hp2⟩, ⟨-, hq2⟩⟩ := hf
            rw [mem_singleton_iff] at hp2 hq2
            rw [hp2, hq2] at hpq
            exact H.not_isLoopAt e₂ x.val hpq)
      left_inv _ := rfl
      right_inv := by
        rintro ⟨⟨e₁, y⟩ | ⟨_, e₂⟩, hf⟩
        · obtain ⟨_, _, ⟨hp2, -, -, _⟩, ⟨-, hpx⟩, -⟩ := hf
          obtain rfl : y = x.val := hp2.symm.trans hpx
          rfl
        · obtain ⟨_, _, ⟨-, -, -, hpq⟩, ⟨-, hp2⟩, ⟨-, hq2⟩⟩ := hf
          rw [mem_singleton_iff] at hp2 hq2
          rw [hp2, hq2] at hpq
          exact (H.not_isLoopAt e₂ x.val hpq).elim }
  map_isLink_iff e u v := by
    simp [induce_isLink]

/-- Vertex action of `Graph.boxProdLayerLeftIso`. -/
@[simp]
theorem boxProdLayerLeftIso_vertexEquiv_apply (G : Graph α₁ β₁) (H : Graph α₂ β₂) [H.Loopless]
    (x : V(H)) (u : V(G)) :
    ((G.boxProdLayerLeftIso H x).vertexEquiv u : α₁ × α₂) = (u.val, x.val) := rfl

/-- Edge action of `Graph.boxProdLayerLeftIso`. -/
@[simp]
theorem boxProdLayerLeftIso_edgeEquiv_apply (G : Graph α₁ β₁) (H : Graph α₂ β₂) [H.Loopless]
    (x : V(H)) (e : E(G)) :
    ((G.boxProdLayerLeftIso H x).edgeEquiv e : (β₁ × α₂) ⊕ (α₁ × β₂)) = .inl (e.val, x.val) := rfl

/-- When `G` is loopless, `H` is isomorphic to the induced layer `(G.boxProd H)[{u} ×ˢ V(H)]`. -/
def boxProdLayerRightIso (G : Graph α₁ β₁) (H : Graph α₂ β₂) [G.Loopless] (u : V(G)) :
    H.Iso ((G.boxProd H).induce ({u.val} ×ˢ V(H))) where
  vertexEquiv :=
    { toFun x := ⟨(u.val, x.val), ⟨rfl, x.property⟩⟩
      invFun p := ⟨p.val.2, p.property.2⟩
      left_inv _ := rfl
      right_inv p := Subtype.ext (Prod.ext p.property.1.symm rfl) }
  edgeEquiv :=
    { toFun e :=
        ⟨.inr (u.val, e.val), by
          obtain ⟨a, b, hab⟩ := H.exists_isLink_of_mem_edgeSet e.property
          exact ⟨(u.val, a), (u.val, b), ⟨rfl, rfl, u.property, hab⟩,
            ⟨rfl, hab.left_mem⟩, ⟨rfl, hab.right_mem⟩⟩⟩
      invFun f :=
        match f with
        | ⟨.inl (e₁, _), hf⟩ =>
          False.elim (by
            obtain ⟨_, _, ⟨-, -, -, hpq⟩, ⟨hp1, -⟩, ⟨hq1, -⟩⟩ := hf
            rw [mem_singleton_iff] at hp1 hq1
            rw [hp1, hq1] at hpq
            exact G.not_isLoopAt e₁ u.val hpq)
        | ⟨.inr (_, e₂), hf⟩ =>
          ⟨e₂, by obtain ⟨_, _, ⟨-, -, -, hpq⟩, -, -⟩ := hf; exact hpq.edge_mem⟩
      left_inv _ := rfl
      right_inv := by
        rintro ⟨⟨e₁, _⟩ | ⟨w, e₂⟩, hf⟩
        · obtain ⟨_, _, ⟨-, -, -, hpq⟩, ⟨hp1, -⟩, ⟨hq1, -⟩⟩ := hf
          rw [mem_singleton_iff] at hp1 hq1
          rw [hp1, hq1] at hpq
          exact (G.not_isLoopAt e₁ u.val hpq).elim
        · obtain ⟨_, _, ⟨hp1, -, -, _⟩, ⟨hpu, -⟩, -⟩ := hf
          obtain rfl : w = u.val := hp1.symm.trans hpu
          rfl }
  map_isLink_iff e x y := by
    simp [induce_isLink]

/-- Vertex action of `Graph.boxProdLayerRightIso`. -/
@[simp]
theorem boxProdLayerRightIso_vertexEquiv_apply (G : Graph α₁ β₁) (H : Graph α₂ β₂) [G.Loopless]
    (u : V(G)) (x : V(H)) :
    ((G.boxProdLayerRightIso H u).vertexEquiv x : α₁ × α₂) = (u.val, x.val) := rfl

/-- Edge action of `Graph.boxProdLayerRightIso`. -/
@[simp]
theorem boxProdLayerRightIso_edgeEquiv_apply (G : Graph α₁ β₁) (H : Graph α₂ β₂) [G.Loopless]
    (u : V(G)) (e : E(H)) :
    ((G.boxProdLayerRightIso H u).edgeEquiv e : (β₁ × α₂) ⊕ (α₁ × β₂)) = .inr (u.val, e.val) := rfl

/-- Coordinate-swap commutativity isomorphism `(G.boxProd H).Iso (H.boxProd G)`. -/
def boxProdCommIso (G : Graph α₁ β₁) (H : Graph α₂ β₂) :
    (G.boxProd H).Iso (H.boxProd G) where
  vertexEquiv :=
    { toFun p := ⟨(p.val.2, p.val.1), ⟨p.property.2, p.property.1⟩⟩
      invFun p := ⟨(p.val.2, p.val.1), ⟨p.property.2, p.property.1⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  edgeEquiv :=
    { toFun f :=
        match f with
        | ⟨.inl (e₁, x), hf⟩ =>
          ⟨.inr (x, e₁), by
            rw [mem_edgeSet_boxProd_inl] at hf
            exact (mem_edgeSet_boxProd_inr H G x e₁).mpr ⟨hf.2, hf.1⟩⟩
        | ⟨.inr (u, e₂), hf⟩ =>
          ⟨.inl (e₂, u), by
            rw [mem_edgeSet_boxProd_inr] at hf
            exact (mem_edgeSet_boxProd_inl H G e₂ u).mpr ⟨hf.2, hf.1⟩⟩
      invFun f :=
        match f with
        | ⟨.inl (e₂, u), hf⟩ =>
          ⟨.inr (u, e₂), by
            rw [mem_edgeSet_boxProd_inl] at hf
            exact (mem_edgeSet_boxProd_inr G H u e₂).mpr ⟨hf.2, hf.1⟩⟩
        | ⟨.inr (x, e₁), hf⟩ =>
          ⟨.inl (e₁, x), by
            rw [mem_edgeSet_boxProd_inr] at hf
            exact (mem_edgeSet_boxProd_inl G H e₁ x).mpr ⟨hf.2, hf.1⟩⟩
      left_inv := by rintro ⟨⟨_, _⟩ | ⟨_, _⟩, _⟩ <;> rfl
      right_inv := by rintro ⟨⟨_, _⟩ | ⟨_, _⟩, _⟩ <;> rfl }
  map_isLink_iff := by
    rintro ⟨⟨e₁, x⟩ | ⟨u, e₂⟩, _⟩ p q <;> exact Iff.rfl

/-- Vertex action of `Graph.boxProdCommIso`. -/
theorem boxProdCommIso_vertexEquiv_apply (G : Graph α₁ β₁) (H : Graph α₂ β₂)
    (p : V(G.boxProd H)) :
    ((G.boxProdCommIso H).vertexEquiv p : α₂ × α₁) = (p.val.2, p.val.1) := rfl

/-- Left-edge action of `Graph.boxProdCommIso`. -/
@[simp]
theorem boxProdCommIso_edgeEquiv_apply_inl (G : Graph α₁ β₁) (H : Graph α₂ β₂)
    {e₁ : β₁} {x : α₂} (he : Sum.inl (e₁, x) ∈ E(G.boxProd H)) :
    ((G.boxProdCommIso H).edgeEquiv ⟨.inl (e₁, x), he⟩ : (β₂ × α₁) ⊕ (α₂ × β₁)) =
      .inr (x, e₁) := rfl

/-- Right-edge action of `Graph.boxProdCommIso`. -/
@[simp]
theorem boxProdCommIso_edgeEquiv_apply_inr (G : Graph α₁ β₁) (H : Graph α₂ β₂)
    {u : α₁} {e₂ : β₂} (he : Sum.inr (u, e₂) ∈ E(G.boxProd H)) :
    ((G.boxProdCommIso H).edgeEquiv ⟨.inr (u, e₂), he⟩ : (β₂ × α₁) ⊕ (α₂ × β₁)) =
      .inl (e₂, u) := rfl

/-- Functorial Cartesian product `φ.boxProd ψ : (G₁.boxProd H₁).Hom (G₂.boxProd H₂)` of two
multigraph homomorphisms. -/
def Hom.boxProd {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} {H₁ : Graph α₃ β₃} {H₂ : Graph α₄ β₄}
    (φ : G₁.Hom G₂) (ψ : H₁.Hom H₂) : (G₁.boxProd H₁).Hom (G₂.boxProd H₂) where
  vertexFun p :=
    ⟨((φ.vertexFun ⟨p.val.1, p.property.1⟩).val, (ψ.vertexFun ⟨p.val.2, p.property.2⟩).val),
      ⟨(φ.vertexFun ⟨p.val.1, p.property.1⟩).property,
          (ψ.vertexFun ⟨p.val.2, p.property.2⟩).property⟩⟩
  edgeFun f :=
    match f with
    | ⟨.inl (e₁, x), hf⟩ =>
      have hf' := (mem_edgeSet_boxProd_inl G₁ H₁ e₁ x).mp hf
      ⟨.inl ((φ.edgeFun ⟨e₁, hf'.1⟩).val, (ψ.vertexFun ⟨x, hf'.2⟩).val),
        (mem_edgeSet_boxProd_inl G₂ H₂ _ _).mpr
          ⟨(φ.edgeFun ⟨e₁, hf'.1⟩).property, (ψ.vertexFun ⟨x, hf'.2⟩).property⟩⟩
    | ⟨.inr (u, e₂), hf⟩ =>
      have hf' := (mem_edgeSet_boxProd_inr G₁ H₁ u e₂).mp hf
      ⟨.inr ((φ.vertexFun ⟨u, hf'.1⟩).val, (ψ.edgeFun ⟨e₂, hf'.2⟩).val),
        (mem_edgeSet_boxProd_inr G₂ H₂ _ _).mpr
          ⟨(φ.vertexFun ⟨u, hf'.1⟩).property, (ψ.edgeFun ⟨e₂, hf'.2⟩).property⟩⟩
  map_isLink := by
    rintro (⟨e₁, x⟩ | ⟨u, e₂⟩) p q h
    · rcases h with ⟨hp2, hq2, hx, hpq⟩
      refine ⟨?_, ?_, (ψ.vertexFun ⟨x, hx⟩).property, φ.map_isLink hpq⟩
      · exact congrArg (fun z : V(H₁) ↦ (ψ.vertexFun z).val) (Subtype.ext hp2)
      · exact congrArg (fun z : V(H₁) ↦ (ψ.vertexFun z).val) (Subtype.ext hq2)
    · rcases h with ⟨hp1, hq1, hu, hpq⟩
      refine ⟨?_, ?_, (φ.vertexFun ⟨u, hu⟩).property, ψ.map_isLink hpq⟩
      · exact congrArg (fun z : V(G₁) ↦ (φ.vertexFun z).val) (Subtype.ext hp1)
      · exact congrArg (fun z : V(G₁) ↦ (φ.vertexFun z).val) (Subtype.ext hq1)

/-- Vertex action of `Graph.Hom.boxProd`. -/
@[simp]
theorem Hom.boxProd_vertexFun {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    {H₁ : Graph α₃ β₃} {H₂ : Graph α₄ β₄} (φ : G₁.Hom G₂) (ψ : H₁.Hom H₂)
    (p : V(G₁.boxProd H₁)) :
    ((φ.boxProd ψ).vertexFun p : α₂ × α₄) =
      ((φ.vertexFun ⟨p.val.1, p.property.1⟩).val, (ψ.vertexFun ⟨p.val.2, p.property.2⟩).val) := rfl

/-- Left-edge action of `Graph.Hom.boxProd`. -/
@[simp]
theorem Hom.boxProd_edgeFun_inl {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    {H₁ : Graph α₃ β₃} {H₂ : Graph α₄ β₄} (φ : G₁.Hom G₂) (ψ : H₁.Hom H₂)
    {e₁ : β₁} {x : α₃} (he : Sum.inl (e₁, x) ∈ E(G₁.boxProd H₁)) :
    ((φ.boxProd ψ).edgeFun ⟨.inl (e₁, x), he⟩ : (β₂ × α₄) ⊕ (α₂ × β₄)) =
      .inl ((φ.edgeFun ⟨e₁, ((mem_edgeSet_boxProd_inl G₁ H₁ e₁ x).mp he).1⟩).val,
        (ψ.vertexFun ⟨x, ((mem_edgeSet_boxProd_inl G₁ H₁ e₁ x).mp he).2⟩).val) := rfl

/-- Right-edge action of `Graph.Hom.boxProd`. -/
@[simp]
theorem Hom.boxProd_edgeFun_inr {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    {H₁ : Graph α₃ β₃} {H₂ : Graph α₄ β₄} (φ : G₁.Hom G₂) (ψ : H₁.Hom H₂)
    {u : α₁} {e₂ : β₃} (he : Sum.inr (u, e₂) ∈ E(G₁.boxProd H₁)) :
    ((φ.boxProd ψ).edgeFun ⟨.inr (u, e₂), he⟩ : (β₂ × α₄) ⊕ (α₂ × β₄)) =
      .inr ((φ.vertexFun ⟨u, ((mem_edgeSet_boxProd_inr G₁ H₁ u e₂).mp he).1⟩).val,
        (ψ.edgeFun ⟨e₂, ((mem_edgeSet_boxProd_inr G₁ H₁ u e₂).mp he).2⟩).val) := rfl

/-- Functorial Cartesian product `Φ.boxProd Ψ : (G₁.boxProd H₁).Iso (G₂.boxProd H₂)` of two
multigraph isomorphisms. -/
def Iso.boxProd {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} {H₁ : Graph α₃ β₃} {H₂ : Graph α₄ β₄}
    (Φ : G₁.Iso G₂) (Ψ : H₁.Iso H₂) : (G₁.boxProd H₁).Iso (G₂.boxProd H₂) where
  vertexEquiv :=
    { toFun p :=
        ⟨((Φ.vertexEquiv ⟨p.val.1, p.property.1⟩).val, (Ψ.vertexEquiv ⟨p.val.2, p.property.2⟩).val),
          ⟨(Φ.vertexEquiv ⟨p.val.1, p.property.1⟩).property,
              (Ψ.vertexEquiv ⟨p.val.2, p.property.2⟩).property⟩⟩
      invFun p :=
        ⟨((Φ.vertexEquiv.symm ⟨p.val.1, p.property.1⟩).val,
            (Ψ.vertexEquiv.symm ⟨p.val.2, p.property.2⟩).val),
          ⟨(Φ.vertexEquiv.symm ⟨p.val.1, p.property.1⟩).property,
              (Ψ.vertexEquiv.symm ⟨p.val.2, p.property.2⟩).property⟩⟩
      left_inv p := by
        apply Subtype.ext
        exact Prod.ext
          (congrArg Subtype.val (Φ.vertexEquiv.symm_apply_apply ⟨p.val.1, p.property.1⟩))
          (congrArg Subtype.val (Ψ.vertexEquiv.symm_apply_apply ⟨p.val.2, p.property.2⟩))
      right_inv p := by
        apply Subtype.ext
        exact Prod.ext
          (congrArg Subtype.val (Φ.vertexEquiv.apply_symm_apply ⟨p.val.1, p.property.1⟩))
          (congrArg Subtype.val (Ψ.vertexEquiv.apply_symm_apply ⟨p.val.2, p.property.2⟩)) }
  edgeEquiv :=
    { toFun f :=
        match f with
        | ⟨.inl (e₁, x), hf⟩ =>
          have hf' := (mem_edgeSet_boxProd_inl G₁ H₁ e₁ x).mp hf
          ⟨.inl ((Φ.edgeEquiv ⟨e₁, hf'.1⟩).val, (Ψ.vertexEquiv ⟨x, hf'.2⟩).val),
            (mem_edgeSet_boxProd_inl G₂ H₂ _ _).mpr
              ⟨(Φ.edgeEquiv ⟨e₁, hf'.1⟩).property, (Ψ.vertexEquiv ⟨x, hf'.2⟩).property⟩⟩
        | ⟨.inr (u, e₂), hf⟩ =>
          have hf' := (mem_edgeSet_boxProd_inr G₁ H₁ u e₂).mp hf
          ⟨.inr ((Φ.vertexEquiv ⟨u, hf'.1⟩).val, (Ψ.edgeEquiv ⟨e₂, hf'.2⟩).val),
            (mem_edgeSet_boxProd_inr G₂ H₂ _ _).mpr
              ⟨(Φ.vertexEquiv ⟨u, hf'.1⟩).property, (Ψ.edgeEquiv ⟨e₂, hf'.2⟩).property⟩⟩
      invFun f :=
        match f with
        | ⟨.inl (e₂, x), hf⟩ =>
          have hf' := (mem_edgeSet_boxProd_inl G₂ H₂ e₂ x).mp hf
          ⟨.inl ((Φ.edgeEquiv.symm ⟨e₂, hf'.1⟩).val, (Ψ.vertexEquiv.symm ⟨x, hf'.2⟩).val),
            (mem_edgeSet_boxProd_inl G₁ H₁ _ _).mpr
              ⟨(Φ.edgeEquiv.symm ⟨e₂, hf'.1⟩).property, (Ψ.vertexEquiv.symm ⟨x, hf'.2⟩).property⟩⟩
        | ⟨.inr (u, e₄), hf⟩ =>
          have hf' := (mem_edgeSet_boxProd_inr G₂ H₂ u e₄).mp hf
          ⟨.inr ((Φ.vertexEquiv.symm ⟨u, hf'.1⟩).val, (Ψ.edgeEquiv.symm ⟨e₄, hf'.2⟩).val),
            (mem_edgeSet_boxProd_inr G₁ H₁ _ _).mpr
              ⟨(Φ.vertexEquiv.symm ⟨u, hf'.1⟩).property, (Ψ.edgeEquiv.symm ⟨e₄, hf'.2⟩).property⟩⟩
      left_inv := by
        rintro ⟨⟨e₁, x⟩ | ⟨u, e₂⟩, hf⟩
        · apply Subtype.ext
          exact congrArg Sum.inl (Prod.ext
            (congrArg Subtype.val (Φ.edgeEquiv.symm_apply_apply _))
            (congrArg Subtype.val (Ψ.vertexEquiv.symm_apply_apply _)))
        · apply Subtype.ext
          exact congrArg Sum.inr (Prod.ext
            (congrArg Subtype.val (Φ.vertexEquiv.symm_apply_apply _))
            (congrArg Subtype.val (Ψ.edgeEquiv.symm_apply_apply _)))
      right_inv := by
        rintro ⟨⟨e₂, x⟩ | ⟨u, e₄⟩, hf⟩
        · apply Subtype.ext
          exact congrArg Sum.inl (Prod.ext
            (congrArg Subtype.val (Φ.edgeEquiv.apply_symm_apply _))
            (congrArg Subtype.val (Ψ.vertexEquiv.apply_symm_apply _)))
        · apply Subtype.ext
          exact congrArg Sum.inr (Prod.ext
            (congrArg Subtype.val (Φ.vertexEquiv.apply_symm_apply _))
            (congrArg Subtype.val (Ψ.edgeEquiv.apply_symm_apply _))) }
  map_isLink_iff := by
    rintro ⟨⟨e₁, x⟩ | ⟨u, e₂⟩, hf⟩ p q
    · have hf' := (mem_edgeSet_boxProd_inl G₁ H₁ e₁ x).mp hf
      simp only [Equiv.coe_fn_mk, boxProd_isLink_inl]
      refine ⟨fun ⟨hp2, hq2, _, hpq⟩ ↦ ?_, fun ⟨hp2, hq2, _, hpq⟩ ↦ ?_⟩
      · have hp2' : p.val.2 = x :=
          congrArg Subtype.val (Ψ.vertexEquiv.injective (Subtype.ext hp2))
        have hq2' : q.val.2 = x :=
          congrArg Subtype.val (Ψ.vertexEquiv.injective (Subtype.ext hq2))
        exact ⟨hp2', hq2', hf'.2,
          (Φ.map_isLink_iff ⟨e₁, hf'.1⟩ ⟨p.val.1, p.property.1⟩ ⟨q.val.1, q.property.1⟩).mp hpq⟩
      · refine ⟨congrArg (fun z : V(H₁) ↦ (Ψ.vertexEquiv z).val) (Subtype.ext hp2),
          congrArg (fun z : V(H₁) ↦ (Ψ.vertexEquiv z).val) (Subtype.ext hq2),
          (Ψ.vertexEquiv ⟨x, hf'.2⟩).property, ?_⟩
        exact (Φ.map_isLink_iff ⟨e₁, hf'.1⟩ ⟨p.val.1, p.property.1⟩ ⟨q.val.1, q.property.1⟩).mpr hpq
    · have hf' := (mem_edgeSet_boxProd_inr G₁ H₁ u e₂).mp hf
      simp only [Equiv.coe_fn_mk, boxProd_isLink_inr]
      refine ⟨fun ⟨hp1, hq1, _, hpq⟩ ↦ ?_, fun ⟨hp1, hq1, _, hpq⟩ ↦ ?_⟩
      · have hp1' : p.val.1 = u :=
          congrArg Subtype.val (Φ.vertexEquiv.injective (Subtype.ext hp1))
        have hq1' : q.val.1 = u :=
          congrArg Subtype.val (Φ.vertexEquiv.injective (Subtype.ext hq1))
        exact ⟨hp1', hq1', hf'.1,
          (Ψ.map_isLink_iff ⟨e₂, hf'.2⟩ ⟨p.val.2, p.property.2⟩ ⟨q.val.2, q.property.2⟩).mp hpq⟩
      · refine ⟨congrArg (fun z : V(G₁) ↦ (Φ.vertexEquiv z).val) (Subtype.ext hp1),
          congrArg (fun z : V(G₁) ↦ (Φ.vertexEquiv z).val) (Subtype.ext hq1),
          (Φ.vertexEquiv ⟨u, hf'.1⟩).property, ?_⟩
        exact (Ψ.map_isLink_iff ⟨e₂, hf'.2⟩ ⟨p.val.2, p.property.2⟩ ⟨q.val.2, q.property.2⟩).mpr hpq

/-- Vertex action of `Graph.Iso.boxProd`. -/
theorem Iso.boxProd_vertexEquiv_apply {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    {H₁ : Graph α₃ β₃} {H₂ : Graph α₄ β₄} (Φ : G₁.Iso G₂) (Ψ : H₁.Iso H₂)
    (p : V(G₁.boxProd H₁)) :
    ((Φ.boxProd Ψ).vertexEquiv p : α₂ × α₄) =
      ((Φ.vertexEquiv ⟨p.val.1, p.property.1⟩).val,
          (Ψ.vertexEquiv ⟨p.val.2, p.property.2⟩).val) := rfl

/-- Left-edge action of `Graph.Iso.boxProd`. -/
@[simp]
theorem Iso.boxProd_edgeEquiv_apply_inl {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    {H₁ : Graph α₃ β₃} {H₂ : Graph α₄ β₄} (Φ : G₁.Iso G₂) (Ψ : H₁.Iso H₂)
    {e₁ : β₁} {x : α₃} (he : Sum.inl (e₁, x) ∈ E(G₁.boxProd H₁)) :
    ((Φ.boxProd Ψ).edgeEquiv ⟨.inl (e₁, x), he⟩ : (β₂ × α₄) ⊕ (α₂ × β₄)) =
      .inl ((Φ.edgeEquiv ⟨e₁, ((mem_edgeSet_boxProd_inl G₁ H₁ e₁ x).mp he).1⟩).val,
        (Ψ.vertexEquiv ⟨x, ((mem_edgeSet_boxProd_inl G₁ H₁ e₁ x).mp he).2⟩).val) := rfl

/-- Right-edge action of `Graph.Iso.boxProd`. -/
@[simp]
theorem Iso.boxProd_edgeEquiv_apply_inr {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    {H₁ : Graph α₃ β₃} {H₂ : Graph α₄ β₄} (Φ : G₁.Iso G₂) (Ψ : H₁.Iso H₂)
    {u : α₁} {e₂ : β₃} (he : Sum.inr (u, e₂) ∈ E(G₁.boxProd H₁)) :
    ((Φ.boxProd Ψ).edgeEquiv ⟨.inr (u, e₂), he⟩ : (β₂ × α₄) ⊕ (α₂ × β₄)) =
      .inr ((Φ.vertexEquiv ⟨u, ((mem_edgeSet_boxProd_inr G₁ H₁ u e₂).mp he).1⟩).val,
        (Ψ.edgeEquiv ⟨e₂, ((mem_edgeSet_boxProd_inr G₁ H₁ u e₂).mp he).2⟩).val) := rfl

end LayersAndFunctoriality

/-! ### 4. Compatibility with `SimpleGraph.boxProd` -/

section SimpleCompatibility

variable {α₁ : Type u₁} {α₂ : Type u₂}

/-- Canonical multigraph isomorphism between
`(Graph.ofSimpleGraph G).boxProd (Graph.ofSimpleGraph H)` and `Graph.ofSimpleGraph (G □ H)`. -/
noncomputable def ofSimpleGraphBoxProdIso (G : SimpleGraph α₁) (H : SimpleGraph α₂) :
    ((Graph.ofSimpleGraph G).boxProd (Graph.ofSimpleGraph H)).Iso (Graph.ofSimpleGraph (G □ H)) :=
  let toFun : E((Graph.ofSimpleGraph G).boxProd (Graph.ofSimpleGraph H)) →
      E(Graph.ofSimpleGraph (G □ H)) := fun f ↦
    match f with
    | ⟨.inl (e₁, x), hf⟩ =>
      ⟨Sym2.map (fun a ↦ (a, x)) e₁, by
        have he₁ : e₁ ∈ G.edgeSet := ((mem_edgeSet_boxProd_inl _ _ e₁ x).mp hf).1
        induction e₁ using Sym2.ind with
        | _ a₁ a₂ =>
          rw [SimpleGraph.mem_edgeSet] at he₁
          change s((a₁, x), (a₂, x)) ∈ (G □ H).edgeSet
          rw [SimpleGraph.mem_edgeSet]
          exact SimpleGraph.boxProd_adj_left.mpr he₁⟩
    | ⟨.inr (u, e₂), hf⟩ =>
      ⟨Sym2.map (fun b ↦ (u, b)) e₂, by
        have he₂ : e₂ ∈ H.edgeSet := ((mem_edgeSet_boxProd_inr _ _ u e₂).mp hf).2
        induction e₂ using Sym2.ind with
        | _ b₁ b₂ =>
          rw [SimpleGraph.mem_edgeSet] at he₂
          change s((u, b₁), (u, b₂)) ∈ (G □ H).edgeSet
          rw [SimpleGraph.mem_edgeSet]
          exact SimpleGraph.boxProd_adj_right.mpr he₂⟩
  have hlink : ∀ (f : E((Graph.ofSimpleGraph G).boxProd (Graph.ofSimpleGraph H)))
      (p q : V((Graph.ofSimpleGraph G).boxProd (Graph.ofSimpleGraph H))),
      (Graph.ofSimpleGraph (G □ H)).IsLink (toFun f).val p.val q.val ↔
        ((Graph.ofSimpleGraph G).boxProd (Graph.ofSimpleGraph H)).IsLink f.val p.val q.val := by
    rintro ⟨⟨e₁, x⟩ | ⟨u, e₂⟩, hf⟩ p q
    · have he₁ : e₁ ∈ G.edgeSet := ((mem_edgeSet_boxProd_inl _ _ e₁ x).mp hf).1
      induction e₁ using Sym2.ind with
      | _ a₁ a₂ =>
        simp only [toFun, Sym2.map, ofSimpleGraph_isLink, boxProd_isLink_inl,
          vertexSet_ofSimpleGraph, mem_univ, true_and]
        have hadj : s((a₁, x), (a₂, x)) ∈ (G □ H).edgeSet := by
          rw [SimpleGraph.mem_edgeSet] at he₁ ⊢
          exact SimpleGraph.boxProd_adj_left.mpr he₁
        refine ⟨fun ⟨hpair, _⟩ ↦ ?_, fun ⟨hp2, hq2, hpair, _⟩ ↦ ?_⟩
        · rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [Prod.ext_iff] at h1 h2
            exact ⟨h1.2.symm, h2.2.symm, Sym2.eq_iff.mpr (Or.inl ⟨h1.1, h2.1⟩), he₁⟩
          · rw [Prod.ext_iff] at h1 h2
            exact ⟨h2.2.symm, h1.2.symm, Sym2.eq_iff.mpr (Or.inr ⟨h1.1, h2.1⟩), he₁⟩
        · refine ⟨Sym2.eq_iff.mpr ?_, hadj⟩
          rcases Sym2.eq_iff.mp hpair with ⟨ha₁, ha₂⟩ | ⟨ha₁, ha₂⟩
          · exact Or.inl ⟨Prod.ext ha₁ hp2.symm, Prod.ext ha₂ hq2.symm⟩
          · exact Or.inr ⟨Prod.ext ha₁ hq2.symm, Prod.ext ha₂ hp2.symm⟩
    · have he₂ : e₂ ∈ H.edgeSet := ((mem_edgeSet_boxProd_inr _ _ u e₂).mp hf).2
      induction e₂ using Sym2.ind with
      | _ b₁ b₂ =>
        simp only [toFun, Sym2.map, ofSimpleGraph_isLink, boxProd_isLink_inr,
          vertexSet_ofSimpleGraph, mem_univ, true_and]
        have hadj : s((u, b₁), (u, b₂)) ∈ (G □ H).edgeSet := by
          rw [SimpleGraph.mem_edgeSet] at he₂ ⊢
          exact SimpleGraph.boxProd_adj_right.mpr he₂
        refine ⟨fun ⟨hpair, _⟩ ↦ ?_, fun ⟨hp1, hq1, hpair, _⟩ ↦ ?_⟩
        · rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [Prod.ext_iff] at h1 h2
            exact ⟨h1.1.symm, h2.1.symm, Sym2.eq_iff.mpr (Or.inl ⟨h1.2, h2.2⟩), he₂⟩
          · rw [Prod.ext_iff] at h1 h2
            exact ⟨h2.1.symm, h1.1.symm, Sym2.eq_iff.mpr (Or.inr ⟨h1.2, h2.2⟩), he₂⟩
        · refine ⟨Sym2.eq_iff.mpr ?_, hadj⟩
          rcases Sym2.eq_iff.mp hpair with ⟨hb₁, hb₂⟩ | ⟨hb₁, hb₂⟩
          · exact Or.inl ⟨Prod.ext hp1.symm hb₁, Prod.ext hq1.symm hb₂⟩
          · exact Or.inr ⟨Prod.ext hq1.symm hb₁, Prod.ext hp1.symm hb₂⟩
  have hbij : Function.Bijective toFun := by
    have hsimp : ((Graph.ofSimpleGraph G).boxProd (Graph.ofSimpleGraph H)).Simple :=
      boxProd_simple _ _
    refine ⟨fun f₁ f₂ hfeq ↦ ?_, fun e ↦ ?_⟩
    · obtain ⟨p, q, hpq⟩ :=
        ((Graph.ofSimpleGraph G).boxProd
            (Graph.ofSimpleGraph H)).exists_isLink_of_mem_edgeSet f₁.property
      have h1 : (Graph.ofSimpleGraph (G □ H)).IsLink (toFun f₁).val p q :=
        (hlink f₁ ⟨p, hpq.left_mem⟩ ⟨q, hpq.right_mem⟩).mpr hpq
      rw [hfeq] at h1
      have h2 : ((Graph.ofSimpleGraph G).boxProd (Graph.ofSimpleGraph H)).IsLink f₂.val p q :=
        (hlink f₂ ⟨p, hpq.left_mem⟩ ⟨q, hpq.right_mem⟩).mp h1
      exact Subtype.ext (hpq.eq h2)
    · rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ p q =>
        have hadj : (G □ H).Adj p q := by simpa [edgeSet_ofSimpleGraph] using he
        rcases SimpleGraph.boxProd_adj.mp hadj with ⟨ha, h2⟩ | ⟨hb, h1⟩
        · refine ⟨⟨.inl (s(p.1, q.1), p.2), by simp [edgeSet_ofSimpleGraph, ha]⟩, Subtype.ext ?_⟩
          dsimp only [toFun, Sym2.map]
          exact congrArg (fun z ↦ s(p, (q.1, z))) h2
        · refine ⟨⟨.inr (p.1, s(p.2, q.2)), by simp [edgeSet_ofSimpleGraph, hb]⟩, Subtype.ext ?_⟩
          dsimp only [toFun, Sym2.map]
          exact congrArg (fun z ↦ s(p, (z, q.2))) h1
  { vertexEquiv :=
      { toFun p := ⟨p.val, Set.mem_univ _⟩
        invFun p := ⟨p.val, ⟨Set.mem_univ _, Set.mem_univ _⟩⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    edgeEquiv := Equiv.ofBijective toFun hbij
    map_isLink_iff := hlink }

end SimpleCompatibility

end Graph

namespace SignedGraph

/-! ### 5. Induced Signed Multigraphs and Type 1 Signed Cartesian Products -/

section SignedBoxProd

variable {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
variable {α₃ : Type u₃} {β₃ : Type v₃} {α₄ : Type u₄} {β₄ : Type v₄}

/-- The signed multigraph induced by a vertex subset `S : Set α₁`, retaining `Sg.sign`. -/
def induce (Sg : SignedGraph α₁ β₁) (S : Set α₁) : SignedGraph α₁ β₁ :=
  ⟨Sg.graph.induce S, Sg.sign⟩

/-- Definitional unfolding of `SignedGraph.induce`. -/
theorem induce_def (Sg : SignedGraph α₁ β₁) (S : Set α₁) :
    Sg.induce S = ⟨Sg.graph.induce S, Sg.sign⟩ := rfl

/-- The underlying multigraph of `Sg.induce S` is `Sg.graph.induce S`. -/
@[simp, grind =]
theorem graph_induce (Sg : SignedGraph α₁ β₁) (S : Set α₁) :
    (Sg.induce S).graph = Sg.graph.induce S := rfl

/-- Edge signs are unchanged under `SignedGraph.induce`. -/
@[simp, grind =]
theorem sign_induce (Sg : SignedGraph α₁ β₁) (S : Set α₁) :
    (Sg.induce S).sign = Sg.sign := rfl

/-- When `S ⊆ V(Sg.graph)`, `Sg.induce S` is a signed subgraph of `Sg`. -/
theorem induce_isSignedSubgraph (Sg : SignedGraph α₁ β₁) {S : Set α₁} (hS : S ⊆ V(Sg.graph)) :
    (Sg.induce S).IsSignedSubgraph Sg :=
  ⟨Sg.graph.induce_le hS, fun _ _ ↦ rfl⟩

/-- The Type 1 signed Cartesian product `Sg₁.boxProd Sg₂` of Germina and Zaslavsky, assigning
`Sg₁.sign e₁` to horizontal edges `.inl (e₁, x)` and `Sg₂.sign e₂` to vertical edges
`.inr (u, e₂)`. -/
def boxProd (Sg₁ : SignedGraph α₁ β₁) (Sg₂ : SignedGraph α₂ β₂) :
    SignedGraph (α₁ × α₂) ((β₁ × α₂) ⊕ (α₁ × β₂)) where
  graph := Sg₁.graph.boxProd Sg₂.graph
  sign
    | .inl (e₁, _) => Sg₁.sign e₁
    | .inr (_, e₂) => Sg₂.sign e₂

/-- Definitional unfolding of `SignedGraph.boxProd`. -/
theorem boxProd_def (Sg₁ : SignedGraph α₁ β₁) (Sg₂ : SignedGraph α₂ β₂) :
    Sg₁.boxProd Sg₂ =
      ⟨Sg₁.graph.boxProd Sg₂.graph,
        fun | .inl (e₁, _) => Sg₁.sign e₁ | .inr (_, e₂) => Sg₂.sign e₂⟩ := rfl

/-- The underlying multigraph of `Sg₁.boxProd Sg₂` is `Sg₁.graph.boxProd Sg₂.graph`. -/
@[simp, grind =]
theorem graph_boxProd (Sg₁ : SignedGraph α₁ β₁) (Sg₂ : SignedGraph α₂ β₂) :
    (Sg₁.boxProd Sg₂).graph = Sg₁.graph.boxProd Sg₂.graph := rfl

/-- Edge sign of a horizontal edge `.inl (e₁, x)` in `Sg₁.boxProd Sg₂`. -/
@[simp, grind =]
theorem sign_boxProd_inl (Sg₁ : SignedGraph α₁ β₁) (Sg₂ : SignedGraph α₂ β₂)
    (e₁ : β₁) (x : α₂) : (Sg₁.boxProd Sg₂).sign (.inl (e₁, x)) = Sg₁.sign e₁ := rfl

/-- Edge sign of a vertical edge `.inr (u, e₂)` in `Sg₁.boxProd Sg₂`. -/
@[simp, grind =]
theorem sign_boxProd_inr (Sg₁ : SignedGraph α₁ β₁) (Sg₂ : SignedGraph α₂ β₂)
    (u : α₁) (e₂ : β₂) : (Sg₁.boxProd Sg₂).sign (.inr (u, e₂)) = Sg₂.sign e₂ := rfl

/-- The positive subgraph of `Sg₁.boxProd Sg₂` equals `Sg₁.posGraph.boxProd Sg₂.posGraph`. -/
@[simp]
theorem posGraph_boxProd (Sg₁ : SignedGraph α₁ β₁) (Sg₂ : SignedGraph α₂ β₂) :
    (Sg₁.boxProd Sg₂).posGraph = Sg₁.posGraph.boxProd Sg₂.posGraph := by
  refine Graph.ext rfl fun f p q ↦ ?_
  rcases f with ⟨e₁, x⟩ | ⟨u, e₂⟩ <;> simp <;> tauto

/-- Negating `Sg₁.boxProd Sg₂` equals `Sg₁.neg.boxProd Sg₂.neg`. -/
@[simp]
theorem neg_boxProd (Sg₁ : SignedGraph α₁ β₁) (Sg₂ : SignedGraph α₂ β₂) :
    (Sg₁.boxProd Sg₂).neg = Sg₁.neg.boxProd Sg₂.neg := by
  refine SignedGraph.ext rfl (funext fun f ↦ ?_)
  rcases f with ⟨e₁, x⟩ | ⟨u, e₂⟩ <;> rfl

/-- The Type 1 Cartesian product of `allPos G` and `allPos H` equals `allPos (G.boxProd H)`. -/
@[simp]
theorem allPos_boxProd (G : Graph α₁ β₁) (H : Graph α₂ β₂) :
    (allPos G).boxProd (allPos H) = allPos (G.boxProd H) := by
  refine SignedGraph.ext rfl (funext fun f ↦ ?_)
  rcases f with ⟨e₁, x⟩ | ⟨u, e₂⟩ <;> rfl

/-- The Type 1 Cartesian product of `allNeg G` and `allNeg H` equals `allNeg (G.boxProd H)`. -/
@[simp]
theorem allNeg_boxProd (G : Graph α₁ β₁) (H : Graph α₂ β₂) :
    (allNeg G).boxProd (allNeg H) = allNeg (G.boxProd H) := by
  refine SignedGraph.ext rfl (funext fun f ↦ ?_)
  rcases f with ⟨e₁, x⟩ | ⟨u, e₂⟩ <;> rfl

/-- Left signed-subgraph monotonicity of `SignedGraph.boxProd`. -/
theorem IsSignedSubgraph.boxProd_left {Sg₁ Sg₁' : SignedGraph α₁ β₁}
    (h₁ : Sg₁.IsSignedSubgraph Sg₁') (Sg₂ : SignedGraph α₂ β₂) :
    (Sg₁.boxProd Sg₂).IsSignedSubgraph (Sg₁'.boxProd Sg₂) := by
  refine ⟨Graph.boxProd_mono_left h₁.1 Sg₂.graph, fun f hf ↦ ?_⟩
  rcases f with ⟨e₁, x⟩ | ⟨u, e₂⟩
  · exact h₁.2 e₁ ((Graph.mem_edgeSet_boxProd_inl _ _ e₁ x).mp hf).1
  · rfl

/-- Right signed-subgraph monotonicity of `SignedGraph.boxProd`. -/
theorem IsSignedSubgraph.boxProd_right (Sg₁ : SignedGraph α₁ β₁)
    {Sg₂ Sg₂' : SignedGraph α₂ β₂} (h₂ : Sg₂.IsSignedSubgraph Sg₂') :
    (Sg₁.boxProd Sg₂).IsSignedSubgraph (Sg₁.boxProd Sg₂') := by
  refine ⟨Graph.boxProd_mono_right Sg₁.graph h₂.1, fun f hf ↦ ?_⟩
  rcases f with ⟨e₁, x⟩ | ⟨u, e₂⟩
  · rfl
  · exact h₂.2 e₂ ((Graph.mem_edgeSet_boxProd_inr _ _ u e₂).mp hf).2

/-- Signed-subgraph monotonicity of `SignedGraph.boxProd` in both factors. -/
theorem IsSignedSubgraph.boxProd {Sg₁ Sg₁' : SignedGraph α₁ β₁} {Sg₂ Sg₂' : SignedGraph α₂ β₂}
    (h₁ : Sg₁.IsSignedSubgraph Sg₁') (h₂ : Sg₂.IsSignedSubgraph Sg₂') :
    (Sg₁.boxProd Sg₂).IsSignedSubgraph (Sg₁'.boxProd Sg₂') :=
  (h₁.boxProd_left Sg₂).trans (h₂.boxProd_right Sg₁')

/-- The left-factor layer homomorphism `Sg₁ → Sg₁.boxProd Sg₂` at `x ∈ V(Sg₂.graph)`. -/
def boxProdLayerLeftHom (Sg₁ : SignedGraph α₁ β₁) (Sg₂ : SignedGraph α₂ β₂)
    (x : V(Sg₂.graph)) : Sg₁.Hom (Sg₁.boxProd Sg₂) where
  toGraphHom := Sg₁.graph.boxProdLayerLeftHom Sg₂.graph x
  map_sign _ := rfl

/-- The right-factor layer homomorphism `Sg₂ → Sg₁.boxProd Sg₂` at `u ∈ V(Sg₁.graph)`. -/
def boxProdLayerRightHom (Sg₁ : SignedGraph α₁ β₁) (Sg₂ : SignedGraph α₂ β₂)
    (u : V(Sg₁.graph)) : Sg₂.Hom (Sg₁.boxProd Sg₂) where
  toGraphHom := Sg₁.graph.boxProdLayerRightHom Sg₂.graph u
  map_sign _ := rfl

/-- When `Sg₂.graph` is loopless, `Sg₁` is isomorphic to the induced layer
`(Sg₁.boxProd Sg₂).induce (V(Sg₁.graph) ×ˢ {x})`. -/
def boxProdLayerLeftIso (Sg₁ : SignedGraph α₁ β₁) (Sg₂ : SignedGraph α₂ β₂)
    [Sg₂.graph.Loopless] (x : V(Sg₂.graph)) :
    Sg₁.Iso ((Sg₁.boxProd Sg₂).induce (V(Sg₁.graph) ×ˢ {x.val})) where
  toGraphIso := Sg₁.graph.boxProdLayerLeftIso Sg₂.graph x
  map_sign _ := rfl

/-- When `Sg₁.graph` is loopless, `Sg₂` is isomorphic to the induced layer
`(Sg₁.boxProd Sg₂).induce ({u} ×ˢ V(Sg₂.graph))`. -/
def boxProdLayerRightIso (Sg₁ : SignedGraph α₁ β₁) (Sg₂ : SignedGraph α₂ β₂)
    [Sg₁.graph.Loopless] (u : V(Sg₁.graph)) :
    Sg₂.Iso ((Sg₁.boxProd Sg₂).induce ({u.val} ×ˢ V(Sg₂.graph))) where
  toGraphIso := Sg₁.graph.boxProdLayerRightIso Sg₂.graph u
  map_sign _ := rfl

/-- Coordinate-swap commutativity isomorphism `(Sg₁.boxProd Sg₂).Iso (Sg₂.boxProd Sg₁)`. -/
def boxProdCommIso (Sg₁ : SignedGraph α₁ β₁) (Sg₂ : SignedGraph α₂ β₂) :
    (Sg₁.boxProd Sg₂).Iso (Sg₂.boxProd Sg₁) where
  toGraphIso := Sg₁.graph.boxProdCommIso Sg₂.graph
  map_sign := by rintro ⟨⟨e₁, x⟩ | ⟨u, e₂⟩, _⟩ <;> rfl

/-- Functorial Cartesian product `φ.boxProd ψ : (Sg₁.boxProd Sg₃).Hom (Sg₂.boxProd Sg₄)` of two
signed multigraph homomorphisms. -/
def Hom.boxProd {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂}
    {Sg₃ : SignedGraph α₃ β₃} {Sg₄ : SignedGraph α₄ β₄}
    (φ : Sg₁.Hom Sg₂) (ψ : Sg₃.Hom Sg₄) : (Sg₁.boxProd Sg₃).Hom (Sg₂.boxProd Sg₄) where
  toGraphHom := φ.toGraphHom.boxProd ψ.toGraphHom
  map_sign := by
    rintro ⟨⟨e₁, x⟩ | ⟨u, e₂⟩, hf⟩
    · have hf' := (Graph.mem_edgeSet_boxProd_inl Sg₁.graph Sg₃.graph e₁ x).mp hf
      exact φ.map_sign ⟨e₁, hf'.1⟩
    · have hf' := (Graph.mem_edgeSet_boxProd_inr Sg₁.graph Sg₃.graph u e₂).mp hf
      exact ψ.map_sign ⟨e₂, hf'.2⟩

/-- The underlying multigraph homomorphism of `φ.boxProd ψ` is
`φ.toGraphHom.boxProd ψ.toGraphHom`. -/
@[simp]
theorem Hom.boxProd_toGraphHom {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂}
    {Sg₃ : SignedGraph α₃ β₃} {Sg₄ : SignedGraph α₄ β₄}
    (φ : Sg₁.Hom Sg₂) (ψ : Sg₃.Hom Sg₄) :
    (φ.boxProd ψ).toGraphHom = φ.toGraphHom.boxProd ψ.toGraphHom := rfl

/-- Functorial Cartesian product `Φ.boxProd Ψ : (Sg₁.boxProd Sg₃).Iso (Sg₂.boxProd Sg₄)` of two
signed multigraph isomorphisms. -/
def Iso.boxProd {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂}
    {Sg₃ : SignedGraph α₃ β₃} {Sg₄ : SignedGraph α₄ β₄}
    (Φ : Sg₁.Iso Sg₂) (Ψ : Sg₃.Iso Sg₄) : (Sg₁.boxProd Sg₃).Iso (Sg₂.boxProd Sg₄) where
  toGraphIso := Φ.toGraphIso.boxProd Ψ.toGraphIso
  map_sign := by
    rintro ⟨⟨e₁, x⟩ | ⟨u, e₂⟩, hf⟩
    · have hf' := (Graph.mem_edgeSet_boxProd_inl Sg₁.graph Sg₃.graph e₁ x).mp hf
      exact Φ.map_sign ⟨e₁, hf'.1⟩
    · have hf' := (Graph.mem_edgeSet_boxProd_inr Sg₁.graph Sg₃.graph u e₂).mp hf
      exact Ψ.map_sign ⟨e₂, hf'.2⟩

end SignedBoxProd

/-! ### 6. Digon-Graph Cartesian Product Isomorphism -/

section DigonBoxProd

variable {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}

/-- Canonical signed multigraph isomorphism
`((digonGraph G).boxProd (digonGraph H)).Iso (digonGraph (G.boxProd H))`. -/
def digonGraphBoxProdIso (G : Graph α₁ β₁) (H : Graph α₂ β₂) :
    ((digonGraph G).boxProd (digonGraph H)).Iso (digonGraph (G.boxProd H)) where
  toGraphIso :=
    { vertexEquiv := Equiv.refl _
      edgeEquiv :=
        { toFun f :=
            match f with
            | ⟨.inl ((e₁, s), x), hf⟩ =>
              have hf' := (Graph.mem_edgeSet_boxProd_inl _ _ (e₁, s) x).mp hf
              ⟨(.inl (e₁, x), s), ⟨(Graph.mem_edgeSet_boxProd_inl G H e₁ x).mpr
                ⟨hf'.1.1, hf'.2⟩, Set.mem_univ _⟩⟩
            | ⟨.inr (u, (e₂, s)), hf⟩ =>
              have hf' := (Graph.mem_edgeSet_boxProd_inr _ _ u (e₂, s)).mp hf
              ⟨(.inr (u, e₂), s), ⟨(Graph.mem_edgeSet_boxProd_inr G H u e₂).mpr
                ⟨hf'.1, hf'.2.1⟩, Set.mem_univ _⟩⟩
          invFun f :=
            match f with
            | ⟨(.inl (e₁, x), s), hf⟩ =>
              have hf' := (Graph.mem_edgeSet_boxProd_inl G H e₁ x).mp hf.1
              ⟨.inl ((e₁, s), x), (Graph.mem_edgeSet_boxProd_inl _ _ (e₁, s) x).mpr
                ⟨⟨hf'.1, Set.mem_univ _⟩, hf'.2⟩⟩
            | ⟨(.inr (u, e₂), s), hf⟩ =>
              have hf' := (Graph.mem_edgeSet_boxProd_inr G H u e₂).mp hf.1
              ⟨.inr (u, (e₂, s)), (Graph.mem_edgeSet_boxProd_inr _ _ u (e₂, s)).mpr
                ⟨hf'.1, ⟨hf'.2, Set.mem_univ _⟩⟩⟩
          left_inv := by rintro ⟨⟨⟨_, _⟩, _⟩ | ⟨_, ⟨_, _⟩⟩, _⟩ <;> rfl
          right_inv := by rintro ⟨⟨⟨_, _⟩ | ⟨_, _⟩, _⟩, _⟩ <;> rfl }
      map_isLink_iff := by
        rintro ⟨⟨⟨e₁, s⟩, x⟩ | ⟨u, ⟨e₂, s⟩⟩, _⟩ p q <;> rfl }
  map_sign := by
    rintro ⟨⟨⟨e₁, s⟩, x⟩ | ⟨u, ⟨e₂, s⟩⟩, _⟩ <;> rfl

/-- Vertex action of `SignedGraph.digonGraphBoxProdIso`. -/
theorem digonGraphBoxProdIso_vertexEquiv_apply (G : Graph α₁ β₁) (H : Graph α₂ β₂)
    (p : V(((digonGraph G).boxProd (digonGraph H)).graph)) :
    (digonGraphBoxProdIso G H).toGraphIso.vertexEquiv p = p := rfl

/-- Left-edge action of `SignedGraph.digonGraphBoxProdIso`. -/
theorem digonGraphBoxProdIso_edgeEquiv_inl (G : Graph α₁ β₁) (H : Graph α₂ β₂)
    {e₁ : β₁} {s : Graph.Sign} {x : α₂}
    (he : Sum.inl ((e₁, s), x) ∈ E(((digonGraph G).boxProd (digonGraph H)).graph)) :
    ((digonGraphBoxProdIso G H).toGraphIso.edgeEquiv ⟨.inl ((e₁, s), x), he⟩ :
      ((β₁ × α₂) ⊕ (α₁ × β₂)) × Graph.Sign) = (.inl (e₁, x), s) := rfl

/-- Right-edge action of `SignedGraph.digonGraphBoxProdIso`. -/
theorem digonGraphBoxProdIso_edgeEquiv_inr (G : Graph α₁ β₁) (H : Graph α₂ β₂)
    {u : α₁} {e₂ : β₂} {s : Graph.Sign}
    (he : Sum.inr (u, (e₂, s)) ∈ E(((digonGraph G).boxProd (digonGraph H)).graph)) :
    ((digonGraphBoxProdIso G H).toGraphIso.edgeEquiv ⟨.inr (u, (e₂, s)), he⟩ :
      ((β₁ × α₂) ⊕ (α₁ × β₂)) × Graph.Sign) = (.inr (u, e₂), s) := rfl

/-- Composing `digonGraphBoxProdIso` with `Sg₁.homDigonGraph.boxProd Sg₂.homDigonGraph` yields a
sign-preserving homomorphism `(Sg₁.boxProd Sg₂).Hom (digonGraph (Sg₁.graph.boxProd Sg₂.graph))`. -/
theorem digonGraphBoxProdIso_comp_homDigonGraph_map_sign
    (Sg₁ : SignedGraph α₁ β₁) (Sg₂ : SignedGraph α₂ β₂)
    (e : E((Sg₁.boxProd Sg₂).graph)) :
    (digonGraph (Sg₁.graph.boxProd Sg₂.graph)).sign
      (((digonGraphBoxProdIso Sg₁.graph Sg₂.graph).toHom.comp
        (Sg₁.homDigonGraph.boxProd Sg₂.homDigonGraph)).toGraphHom.edgeFun e).val =
      (Sg₁.boxProd Sg₂).sign e.val :=
  ((digonGraphBoxProdIso Sg₁.graph Sg₂.graph).toHom.comp
    (Sg₁.homDigonGraph.boxProd Sg₂.homDigonGraph)).map_sign e

/-- Switching `(digonGraph G).boxProd (digonGraph H)` along any vertex subset `X` produces an
isomorphic signed multigraph. -/
theorem digonGraphBoxProd_switch_iso (G : Graph α₁ β₁) (H : Graph α₂ β₂) (X : Set (α₁ × α₂)) :
    Nonempty ((((digonGraph G).boxProd (digonGraph H)).switch X).Iso
      ((digonGraph G).boxProd (digonGraph H))) := by
  let Φ := digonGraphBoxProdIso G H
  let Y := Φ.toGraphIso.mapVertexSet X
  exact ⟨(Φ.switch X).trans ((digonGraphSwitchIso (G.boxProd H) Y).trans Φ.symm)⟩

end DigonBoxProd

/-! ### 7. Germina--Zaslavsky Balance Characterization -/

section BalanceCharacterization

variable {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}

/-- Signed multigraph homomorphisms reflect balance: if `φ : Sg₁.Hom Sg₂` and `Sg₂` is balanced,
then `Sg₁` is balanced. -/
theorem Hom.isBalanced {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂}
    (φ : Sg₁.Hom Sg₂) (h : Sg₂.IsBalanced) : Sg₁.IsBalanced := by
  rw [isBalanced_iff_forall_isCycle]
  intro u c hc
  have hpos : 0 < c.length :=
    Nat.pos_of_ne_zero fun h0 ↦ hc.not_nil (Graph.Walk.length_eq_zero_iff.mp h0)
  have hu : u ∈ V(Sg₁.graph) := c.support_subset_vertexSet_of_pos hpos u c.start_mem_support
  rw [← φ.walkSign_mapWalk c hu]
  exact (Sg₂.isBalanced_iff_forall_walkSign.mp h) (φ.toGraphHom.mapWalk c hu)

/-- Induced subgraphs of balanced signed multigraphs are balanced. -/
theorem IsBalanced.induce {Sg : SignedGraph α₁ β₁} (h : Sg.IsBalanced)
    {S : Set α₁} (hS : S ⊆ V(Sg.graph)) : (Sg.induce S).IsBalanced :=
  (Hom.ofIsSignedSubgraph (Sg.induce_isSignedSubgraph hS)).isBalanced h

/-- Unconditional sufficiency: if `Sg₁` and `Sg₂` are balanced, then `Sg₁.boxProd Sg₂` is
balanced (via the checkerboard Harary bipartition). -/
theorem IsBalanced.boxProd {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂}
    (h₁ : Sg₁.IsBalanced) (h₂ : Sg₂.IsBalanced) : (Sg₁.boxProd Sg₂).IsBalanced := by
  rw [isBalanced_iff_exists_bipartition] at h₁ h₂ ⊢
  obtain ⟨A₁, B₁, hdisj₁, hunion₁, hlink₁⟩ := h₁
  obtain ⟨A₂, B₂, hdisj₂, hunion₂, hlink₂⟩ := h₂
  have hnd₁ : ∀ z, ¬ (z ∈ A₁ ∧ z ∈ B₁) := fun _ ⟨hA, hB⟩ ↦ Set.disjoint_left.mp hdisj₁ hA hB
  have hnd₂ : ∀ z, ¬ (z ∈ A₂ ∧ z ∈ B₂) := fun _ ⟨hA, hB⟩ ↦ Set.disjoint_left.mp hdisj₂ hA hB
  let A : Set (α₁ × α₂) := (A₁ ×ˢ A₂) ∪ (B₁ ×ˢ B₂)
  let B : Set (α₁ × α₂) := (A₁ ×ˢ B₂) ∪ (B₁ ×ˢ A₂)
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro ⟨u, x⟩ (⟨hu, hx⟩ | ⟨hu, hx⟩) (⟨hu', hx'⟩ | ⟨hu', hx'⟩)
    · exact hnd₂ x ⟨hx, hx'⟩
    · exact hnd₁ u ⟨hu, hu'⟩
    · exact hnd₁ u ⟨hu', hu⟩
    · exact hnd₂ x ⟨hx', hx⟩
  have hunion : A ∪ B = V((Sg₁.boxProd Sg₂).graph) := by
    ext ⟨u, x⟩
    simp only [A, B, graph_boxProd, Graph.vertexSet_boxProd, mem_union, mem_prod]
    constructor
    · rintro ((⟨hu, hx⟩ | ⟨hu, hx⟩) | (⟨hu, hx⟩ | ⟨hu, hx⟩))
      · exact ⟨hunion₁ ▸ Or.inl hu, hunion₂ ▸ Or.inl hx⟩
      · exact ⟨hunion₁ ▸ Or.inr hu, hunion₂ ▸ Or.inr hx⟩
      · exact ⟨hunion₁ ▸ Or.inl hu, hunion₂ ▸ Or.inr hx⟩
      · exact ⟨hunion₁ ▸ Or.inr hu, hunion₂ ▸ Or.inl hx⟩
    · rintro ⟨huV, hxV⟩
      rw [← hunion₁, mem_union] at huV
      rw [← hunion₂, mem_union] at hxV
      rcases huV with hu | hu <;> rcases hxV with hx | hx
      · exact Or.inl (Or.inl ⟨hu, hx⟩)
      · exact Or.inr (Or.inl ⟨hu, hx⟩)
      · exact Or.inr (Or.inr ⟨hu, hx⟩)
      · exact Or.inl (Or.inr ⟨hu, hx⟩)
  refine ⟨A, B, hdisj, hunion, ?_⟩
  rintro (⟨e₁, x⟩ | ⟨u, e₂⟩) p q
  · rintro ⟨hp2, hq2, hx, hpq⟩
    have hxAB : x ∈ A₂ ∨ x ∈ B₂ := by rw [← mem_union, hunion₂]; exact hx
    have hAB : ((p ∈ A ∧ q ∈ A) ∨ (p ∈ B ∧ q ∈ B)) ↔
        ((p.1 ∈ A₁ ∧ q.1 ∈ A₁) ∨ (p.1 ∈ B₁ ∧ q.1 ∈ B₁)) := by
      simp only [A, B, mem_union, mem_prod, hp2, hq2]
      rcases hxAB with hxA | hxB
      · have hxB : x ∉ B₂ := fun hB ↦ hnd₂ x ⟨hxA, hB⟩
        simp [hxA, hxB]
      · have hxA : x ∉ A₂ := fun hA ↦ hnd₂ x ⟨hA, hxB⟩
        simp [hxA, hxB, or_comm]
    rw [sign_boxProd_inl, hlink₁ hpq, hAB]
  · rintro ⟨hp1, hq1, hu, hpq⟩
    have huAB : u ∈ A₁ ∨ u ∈ B₁ := by rw [← mem_union, hunion₁]; exact hu
    have hAB : ((p ∈ A ∧ q ∈ A) ∨ (p ∈ B ∧ q ∈ B)) ↔
        ((p.2 ∈ A₂ ∧ q.2 ∈ A₂) ∨ (p.2 ∈ B₂ ∧ q.2 ∈ B₂)) := by
      simp only [A, B, mem_union, mem_prod, hp1, hq1]
      rcases huAB with huA | huB
      · have huB : u ∉ B₁ := fun hB ↦ hnd₁ u ⟨huA, hB⟩
        simp [huA, huB]
      · have huA : u ∉ A₁ := fun hA ↦ hnd₁ u ⟨hA, huB⟩
        simp [huA, huB, or_comm]
    rw [sign_boxProd_inr, hlink₂ hpq, hAB]

/-- **Germina--Zaslavsky balance theorem**: when both `V(Sg₁.graph)` and `V(Sg₂.graph)` are
nonempty, `Sg₁.boxProd Sg₂` is balanced if and only if both `Sg₁` and `Sg₂` are balanced. -/
theorem isBalanced_boxProd_iff {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂}
    (hV₁ : V(Sg₁.graph).Nonempty) (hV₂ : V(Sg₂.graph).Nonempty) :
    (Sg₁.boxProd Sg₂).IsBalanced ↔ Sg₁.IsBalanced ∧ Sg₂.IsBalanced := by
  refine ⟨fun hbal ↦ ?_, fun ⟨h₁, h₂⟩ ↦ h₁.boxProd h₂⟩
  obtain ⟨u, hu⟩ := hV₁
  obtain ⟨x, hx⟩ := hV₂
  exact ⟨(Sg₁.boxProdLayerLeftHom Sg₂ ⟨x, hx⟩).isBalanced hbal,
    (Sg₁.boxProdLayerRightHom Sg₂ ⟨u, hu⟩).isBalanced hbal⟩

end BalanceCharacterization

/-! ### 8. Boundary Cases, Clusterability, and Concrete Witnesses -/

section BoundaryAndWitnesses

variable {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}

/-- If `V(Sg₁.graph) = ∅`, then `Sg₁.boxProd Sg₂` is vacuously balanced. -/
theorem isBalanced_boxProd_of_left_vertexSet_eq_empty
    (Sg₁ : SignedGraph α₁ β₁) (Sg₂ : SignedGraph α₂ β₂) (hV₁ : V(Sg₁.graph) = ∅) :
    (Sg₁.boxProd Sg₂).IsBalanced := by
  have hbot : (Sg₁.boxProd Sg₂).graph = ⊥ :=
    Graph.boxProd_eq_bot_of_left_vertexSet_eq_empty Sg₁.graph Sg₂.graph hV₁
  refine Graph.IsForest.isBalanced (Graph.isForest_def.mpr fun u c hc ↦ ?_)
  have hpos : 0 < c.length :=
    Nat.pos_of_ne_zero fun h0 ↦ hc.not_nil (Graph.Walk.length_eq_zero_iff.mp h0)
  have hu := c.support_subset_vertexSet_of_pos hpos u c.start_mem_support
  rw [hbot, Graph.vertexSet_bot] at hu
  exact hu

/-- If `V(Sg₂.graph) = ∅`, then `Sg₁.boxProd Sg₂` is vacuously balanced. -/
theorem isBalanced_boxProd_of_right_vertexSet_eq_empty
    (Sg₁ : SignedGraph α₁ β₁) (Sg₂ : SignedGraph α₂ β₂) (hV₂ : V(Sg₂.graph) = ∅) :
    (Sg₁.boxProd Sg₂).IsBalanced := by
  have hbot : (Sg₁.boxProd Sg₂).graph = ⊥ :=
    Graph.boxProd_eq_bot_of_right_vertexSet_eq_empty Sg₁.graph Sg₂.graph hV₂
  refine Graph.IsForest.isBalanced (Graph.isForest_def.mpr fun u c hc ↦ ?_)
  have hpos : 0 < c.length :=
    Nat.pos_of_ne_zero fun h0 ↦ hc.not_nil (Graph.Walk.length_eq_zero_iff.mp h0)
  have hu := c.support_subset_vertexSet_of_pos hpos u c.start_mem_support
  rw [hbot, Graph.vertexSet_bot] at hu
  exact hu

/-- The Type 1 Cartesian product of two all-positive signed multigraphs is balanced. -/
theorem isBalanced_allPos_boxProd (G : Graph α₁ β₁) (H : Graph α₂ β₂) :
    ((allPos G).boxProd (allPos H)).IsBalanced :=
  (isBalanced_allPos G).boxProd (isBalanced_allPos H)

/-- Davis clusterability is preserved by Type 1 signed Cartesian products via the product of two
clustering partitions. -/
theorem IsClusterable.boxProd {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂}
    (h₁ : Sg₁.IsClusterable) (h₂ : Sg₂.IsClusterable) : (Sg₁.boxProd Sg₂).IsClusterable := by
  obtain ⟨P₁, hP₁⟩ := h₁
  obtain ⟨P₂, hP₂⟩ := h₂
  let P : Partition V((Sg₁.boxProd Sg₂).graph) :=
    { parts := {S | ∃ A ∈ P₁.parts, ∃ B ∈ P₂.parts, S = A ×ˢ B}
      sSupIndep' := PairwiseDisjoint.sSupIndep <| by
        rintro _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ _ ⟨A₂, hA₂, B₂, hB₂, rfl⟩ hne
        change Disjoint (A₁ ×ˢ B₁) (A₂ ×ˢ B₂)
        rw [Set.disjoint_prod]
        by_cases hA : A₁ = A₂
        · subst hA
          exact Or.inr (P₂.pairwiseDisjoint hB₁ hB₂ fun hB ↦ hne (by rw [hB]))
        · exact Or.inl (P₁.pairwiseDisjoint hA₁ hA₂ hA)
      bot_notMem' := by
        rintro ⟨A, hA, B, hB, hAB⟩
        obtain ⟨x, hx⟩ := P₁.nonempty_of_mem hA
        obtain ⟨y, hy⟩ := P₂.nonempty_of_mem hB
        exact (hAB ▸ ⟨hx, hy⟩ : (x, y) ∈ (⊥ : Set (α₁ × α₂)))
      sSup_eq' := by
        rw [sSup_eq_sUnion]
        ext ⟨x, y⟩
        simp only [mem_sUnion, mem_ofPred_eq, graph_boxProd, Graph.vertexSet_boxProd, mem_prod]
        refine ⟨?_, fun ⟨hx, hy⟩ ↦ ?_⟩
        · rintro ⟨_, ⟨A, hA, B, hB, rfl⟩, hx, hy⟩
          exact ⟨P₁.le_of_mem hA hx, P₂.le_of_mem hB hy⟩
        · rw [← P₁.sSup_eq, sSup_eq_sUnion, mem_sUnion] at hx
          rw [← P₂.sSup_eq, sSup_eq_sUnion, mem_sUnion] at hy
          obtain ⟨A, hA, hxA⟩ := hx
          obtain ⟨B, hB, hyB⟩ := hy
          exact ⟨A ×ˢ B, ⟨A, hA, B, hB, rfl⟩, ⟨hxA, hyB⟩⟩ }
  have hrel : ∀ p q : α₁ × α₂, P.Rel p q ↔ P₁.Rel p.1 q.1 ∧ P₂.Rel p.2 q.2 := by
    intro p q
    refine ⟨?_, fun ⟨⟨A, hA, hp1, hq1⟩, ⟨B, hB, hp2, hq2⟩⟩ ↦
      ⟨A ×ˢ B, ⟨A, hA, B, hB, rfl⟩, ⟨hp1, hp2⟩, ⟨hq1, hq2⟩⟩⟩
    rintro ⟨_, ⟨A, hA, B, hB, rfl⟩, ⟨hp1, hp2⟩, ⟨hq1, hq2⟩⟩
    exact ⟨⟨A, hA, hp1, hq1⟩, ⟨B, hB, hp2, hq2⟩⟩
  refine ⟨P, isClustering_iff_forall_isLink.mpr ?_⟩
  have hcl₁ := isClustering_iff_forall_isLink.mp hP₁
  have hcl₂ := isClustering_iff_forall_isLink.mp hP₂
  rintro (⟨e₁, x⟩ | ⟨u, e₂⟩) p q
  · rintro ⟨rfl, hq2, hx, hpq⟩
    rw [sign_boxProd_inl, hrel, hq2, hcl₁ hpq, and_iff_left (Partition.rel_rfl_iff.mpr hx)]
  · rintro ⟨rfl, hq1, hu, hpq⟩
    rw [sign_boxProd_inr, hrel, hq1, hcl₂ hpq, and_iff_right (Partition.rel_rfl_iff.mpr hu)]

/-- The Type 1 Cartesian product of two all-negative triangles is clusterable (even though each
factor is unbalanced). -/
theorem isClusterable_allNegTriangle_boxProd :
    (allNegTriangle.boxProd allNegTriangle).IsClusterable :=
  isClusterable_allNegTriangle.boxProd isClusterable_allNegTriangle

/-- The Type 1 Cartesian product of two balanced triangles is balanced. -/
theorem isBalanced_balancedTriangle_boxProd :
    (balancedTriangle.boxProd balancedTriangle).IsBalanced :=
  isBalanced_balancedTriangle.boxProd isBalanced_balancedTriangle

/-- The Type 1 Cartesian product of `balancedTriangle` and `weaklyNegTriangle` is not balanced. -/
theorem not_isBalanced_balancedTriangle_boxProd_weaklyNeg :
    ¬ (balancedTriangle.boxProd weaklyNegTriangle).IsBalanced := fun h ↦
  not_isBalanced_weaklyNegTriangle
    ((isBalanced_boxProd_iff ⟨0, trivial⟩ ⟨0, trivial⟩).mp h).2

/-- The Type 1 Cartesian product of `weaklyNegTriangle` and `balancedTriangle` is not balanced. -/
theorem not_isBalanced_weaklyNegTriangle_boxProd_balanced :
    ¬ (weaklyNegTriangle.boxProd balancedTriangle).IsBalanced := fun h ↦
  not_isBalanced_weaklyNegTriangle
    ((isBalanced_boxProd_iff ⟨0, trivial⟩ ⟨0, trivial⟩).mp h).1

end BoundaryAndWitnesses

end SignedGraph
