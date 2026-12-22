/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.Graph.Basic
public import TauCeti.Combinatorics.Graph.Isomorphism.Basic
public import TauCeti.Combinatorics.Graph.Isomorphism.Subgraph

/-!
# Two-Terminal Multigraphs and Series/Parallel Compositions

Canonical two-terminal multigraphs `Graph.TwoTerminal α β` equipped with distinguished source and
sink terminals `src, snk ∈ V(graph)`, terminal-preserving multigraph isomorphisms
`Graph.TwoTerminal.Iso`, single-edge blocks `Graph.TwoTerminal.singleEdge`, and disjoint-union
series (`+_S`) and parallel (`+_P`) compositions `Graph.TwoTerminal.seriesComp` and
`Graph.TwoTerminal.parallelComp`.

## Main declarations

* `Graph.TwoTerminal`, `Graph.TwoTerminal.ext`.
* `Graph.TwoTerminal.singleEdge`, `Graph.TwoTerminal.singleEdge_graph`,
  `Graph.TwoTerminal.singleEdge_src`, `Graph.TwoTerminal.singleEdge_snk`.
* `Graph.TwoTerminal.Iso`, `Graph.TwoTerminal.Iso.refl`.
* `Graph.TwoTerminal.seriesSetoid`, `Graph.TwoTerminal.seriesComp`,
  `Graph.TwoTerminal.seriesComp_src`, `Graph.TwoTerminal.seriesComp_snk`,
  `Graph.TwoTerminal.mem_edgeSet_seriesComp_iff`.
* `Graph.TwoTerminal.parallelSetoid`, `Graph.TwoTerminal.parallelComp`,
  `Graph.TwoTerminal.parallelComp_src`, `Graph.TwoTerminal.parallelComp_snk`,
  `Graph.TwoTerminal.mem_edgeSet_parallelComp_iff`.

## References

* Javiera Barrera, Eduardo Moreno, Gonzalo Muñoz, Pablo Romero, *Exact reliability optimization
  for series-parallel graphs using convex envelopes*, arXiv:2107.13333 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Graph

/-- A two-terminal multigraph `(G, s, t)` consisting of a multigraph `G : Graph α β` together with
two distinguished terminal vertices `src, snk ∈ V(G)`. -/
@[ext]
structure TwoTerminal (α β : Type*) where
  /-- Underlying multigraph. -/
  graph : Graph α β
  /-- Source terminal vertex. -/
  src : α
  /-- Sink terminal vertex. -/
  snk : α
  /-- Membership of the source terminal in `V(graph)`. -/
  src_mem : src ∈ V(graph)
  /-- Membership of the sink terminal in `V(graph)`. -/
  snk_mem : snk ∈ V(graph)

namespace TwoTerminal

variable {α β α' β' : Type*}

/-- A single-edge two-terminal multigraph with source `u`, sink `v`, and edge `e`. -/
def singleEdge (u v : α) (e : β) : TwoTerminal α β where
  graph := Graph.banana u v {e}
  src := u
  snk := v
  src_mem := by simp
  snk_mem := by simp

@[simp]
theorem singleEdge_graph (u v : α) (e : β) :
    (singleEdge u v e).graph = Graph.banana u v {e} := rfl

@[simp]
theorem singleEdge_src (u v : α) (e : β) : (singleEdge u v e).src = u := rfl

@[simp]
theorem singleEdge_snk (u v : α) (e : β) : (singleEdge u v e).snk = v := rfl

/-- Terminal-preserving isomorphism between two-terminal multigraphs. -/
structure Iso (G : TwoTerminal α β) (H : TwoTerminal α' β') where
  /-- Underlying multigraph isomorphism. -/
  graphIso : G.graph.Iso H.graph
  /-- Source preservation. -/
  map_src : (graphIso.vertexEquiv ⟨G.src, G.src_mem⟩ : α') = H.src
  /-- Sink preservation. -/
  map_snk : (graphIso.vertexEquiv ⟨G.snk, G.snk_mem⟩ : α') = H.snk

/-- Reflexivity of terminal-preserving isomorphism. -/
def Iso.refl (G : TwoTerminal α β) : G.Iso G where
  graphIso :=
    { vertexEquiv := Equiv.refl _
      edgeEquiv := Equiv.refl _
      map_isLink_iff _ _ _ := Iff.rfl }
  map_src := rfl
  map_snk := rfl

/-- Setoid on `α ⊕ α'` identifying `Sum.inr G₂.src` with `Sum.inl G₁.snk` for series composition
$G_1 +_S G_2$. -/
def seriesSetoid (G₁ : TwoTerminal α β) (G₂ : TwoTerminal α' β') : Setoid (α ⊕ α') :=
  Setoid.mk (Relation.EqvGen fun x y ↦ x = Sum.inl G₁.snk ∧ y = Sum.inr G₂.src)
    (Relation.EqvGen.equivalence _)

private lemma sym2_eq_or_eq_of_eq {γ : Type*} {a b c d : γ} (h : s(a, b) = s(c, d)) :
    a = c ∨ a = d := by
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Or.inl h1
  · exact Or.inr h1

/-- Disjoint-union series composition $G_1 +_S G_2$ merging `G₁.snk` with `G₂.src`. -/
def seriesComp (G₁ : TwoTerminal α β) (G₂ : TwoTerminal α' β') :
    TwoTerminal (Quotient (seriesSetoid G₁ G₂)) (β ⊕ β') where
  graph :=
    { vertexSet := {q | ∃ x : α ⊕ α', Quotient.mk (seriesSetoid G₁ G₂) x = q ∧
        Sum.elim (· ∈ V(G₁.graph)) (· ∈ V(G₂.graph)) x}
      edgeSet := {e | Sum.elim (· ∈ E(G₁.graph)) (· ∈ E(G₂.graph)) e}
      IsLink e q₁ q₂ := match e with
        | Sum.inl e₁ => ∃ x y : α, G₁.graph.IsLink e₁ x y ∧
            s(Quotient.mk (seriesSetoid G₁ G₂) (Sum.inl x),
              Quotient.mk (seriesSetoid G₁ G₂) (Sum.inl y)) = s(q₁, q₂)
        | Sum.inr e₂ => ∃ x y : α', G₂.graph.IsLink e₂ x y ∧
            s(Quotient.mk (seriesSetoid G₁ G₂) (Sum.inr x),
              Quotient.mk (seriesSetoid G₁ G₂) (Sum.inr y)) = s(q₁, q₂)
      isLink_symm e _ := match e with
        | Sum.inl _ => { symm _ _ := fun ⟨x, y, hl, hs⟩ ↦ ⟨x, y, hl, hs.trans Sym2.eq_swap⟩ }
        | Sum.inr _ => { symm _ _ := fun ⟨x, y, hl, hs⟩ ↦ ⟨x, y, hl, hs.trans Sym2.eq_swap⟩ }
      eq_or_eq_of_isLink_of_isLink e _ _ _ _ h h' := match e with
        | Sum.inl _ => by
          rcases h with ⟨x, y, hl, hs⟩
          rcases h' with ⟨x', y', hl', hs'⟩
          rcases hl.eq_and_eq_or_eq_and_eq hl' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact sym2_eq_or_eq_of_eq (hs.symm.trans hs')
          · exact sym2_eq_or_eq_of_eq (hs.symm.trans ((Sym2.eq_swap (a := _) (b := _)).trans hs'))
        | Sum.inr _ => by
          rcases h with ⟨x, y, hl, hs⟩
          rcases h' with ⟨x', y', hl', hs'⟩
          rcases hl.eq_and_eq_or_eq_and_eq hl' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact sym2_eq_or_eq_of_eq (hs.symm.trans hs')
          · exact sym2_eq_or_eq_of_eq (hs.symm.trans ((Sym2.eq_swap (a := _) (b := _)).trans hs'))
      edge_mem_iff_exists_isLink e := match e with
        | Sum.inl e₁ =>
          ⟨fun he ↦ let ⟨x, y, hl⟩ := G₁.graph.exists_isLink_of_mem_edgeSet he
            ⟨_, _, x, y, hl, rfl⟩,
           fun ⟨_, _, _, _, hl, _⟩ ↦ hl.edge_mem⟩
        | Sum.inr e₂ =>
          ⟨fun he ↦ let ⟨x, y, hl⟩ := G₂.graph.exists_isLink_of_mem_edgeSet he
            ⟨_, _, x, y, hl, rfl⟩,
           fun ⟨_, _, _, _, hl, _⟩ ↦ hl.edge_mem⟩ }
  src := Quotient.mk (seriesSetoid G₁ G₂) (Sum.inl G₁.src)
  snk := Quotient.mk (seriesSetoid G₁ G₂) (Sum.inr G₂.snk)
  src_mem := ⟨Sum.inl G₁.src, rfl, G₁.src_mem⟩
  snk_mem := ⟨Sum.inr G₂.snk, rfl, G₂.snk_mem⟩

@[simp]
theorem seriesComp_src (G₁ : TwoTerminal α β) (G₂ : TwoTerminal α' β') :
    (seriesComp G₁ G₂).src = Quotient.mk (seriesSetoid G₁ G₂) (Sum.inl G₁.src) := rfl

@[simp]
theorem seriesComp_snk (G₁ : TwoTerminal α β) (G₂ : TwoTerminal α' β') :
    (seriesComp G₁ G₂).snk = Quotient.mk (seriesSetoid G₁ G₂) (Sum.inr G₂.snk) := rfl

@[simp]
theorem mem_edgeSet_seriesComp_iff (G₁ : TwoTerminal α β) (G₂ : TwoTerminal α' β') (e : β ⊕ β') :
    e ∈ E((seriesComp G₁ G₂).graph) ↔
      Sum.elim (· ∈ E(G₁.graph)) (· ∈ E(G₂.graph)) e := Iff.rfl

@[simp]
theorem seriesComp_isLink_inl (G₁ : TwoTerminal α β) (G₂ : TwoTerminal α' β') (e₁ : β)
    (q₁ q₂ : Quotient (seriesSetoid G₁ G₂)) :
    (seriesComp G₁ G₂).graph.IsLink (Sum.inl e₁) q₁ q₂ ↔
      ∃ x y : α, G₁.graph.IsLink e₁ x y ∧
        s(Quotient.mk (seriesSetoid G₁ G₂) (Sum.inl x),
          Quotient.mk (seriesSetoid G₁ G₂) (Sum.inl y)) = s(q₁, q₂) := Iff.rfl

@[simp]
theorem seriesComp_isLink_inr (G₁ : TwoTerminal α β) (G₂ : TwoTerminal α' β') (e₂ : β')
    (q₁ q₂ : Quotient (seriesSetoid G₁ G₂)) :
    (seriesComp G₁ G₂).graph.IsLink (Sum.inr e₂) q₁ q₂ ↔
      ∃ x y : α', G₂.graph.IsLink e₂ x y ∧
        s(Quotient.mk (seriesSetoid G₁ G₂) (Sum.inr x),
          Quotient.mk (seriesSetoid G₁ G₂) (Sum.inr y)) = s(q₁, q₂) := Iff.rfl

/-- Setoid on `α ⊕ α'` identifying `Sum.inl G₁.src ~ Sum.inr G₂.src` and
`Sum.inl G₁.snk ~ Sum.inr G₂.snk` for parallel composition $G_1 +_P G_2$. -/
def parallelSetoid (G₁ : TwoTerminal α β) (G₂ : TwoTerminal α' β') : Setoid (α ⊕ α') :=
  Setoid.mk (Relation.EqvGen fun x y ↦
    (x = Sum.inl G₁.src ∧ y = Sum.inr G₂.src) ∨ (x = Sum.inl G₁.snk ∧ y = Sum.inr G₂.snk))
    (Relation.EqvGen.equivalence _)

/-- Disjoint-union parallel composition $G_1 +_P G_2$ merging `G₁.src` with `G₂.src` and `G₁.snk`
with `G₂.snk`. -/
def parallelComp (G₁ : TwoTerminal α β) (G₂ : TwoTerminal α' β') :
    TwoTerminal (Quotient (parallelSetoid G₁ G₂)) (β ⊕ β') where
  graph :=
    { vertexSet := {q | ∃ x : α ⊕ α', Quotient.mk (parallelSetoid G₁ G₂) x = q ∧
        Sum.elim (· ∈ V(G₁.graph)) (· ∈ V(G₂.graph)) x}
      edgeSet := {e | Sum.elim (· ∈ E(G₁.graph)) (· ∈ E(G₂.graph)) e}
      IsLink e q₁ q₂ := match e with
        | Sum.inl e₁ => ∃ x y : α, G₁.graph.IsLink e₁ x y ∧
            s(Quotient.mk (parallelSetoid G₁ G₂) (Sum.inl x),
              Quotient.mk (parallelSetoid G₁ G₂) (Sum.inl y)) = s(q₁, q₂)
        | Sum.inr e₂ => ∃ x y : α', G₂.graph.IsLink e₂ x y ∧
            s(Quotient.mk (parallelSetoid G₁ G₂) (Sum.inr x),
              Quotient.mk (parallelSetoid G₁ G₂) (Sum.inr y)) = s(q₁, q₂)
      isLink_symm e _ := match e with
        | Sum.inl _ => { symm _ _ := fun ⟨x, y, hl, hs⟩ ↦ ⟨x, y, hl, hs.trans Sym2.eq_swap⟩ }
        | Sum.inr _ => { symm _ _ := fun ⟨x, y, hl, hs⟩ ↦ ⟨x, y, hl, hs.trans Sym2.eq_swap⟩ }
      eq_or_eq_of_isLink_of_isLink e _ _ _ _ h h' := match e with
        | Sum.inl _ => by
          rcases h with ⟨x, y, hl, hs⟩
          rcases h' with ⟨x', y', hl', hs'⟩
          rcases hl.eq_and_eq_or_eq_and_eq hl' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact sym2_eq_or_eq_of_eq (hs.symm.trans hs')
          · exact sym2_eq_or_eq_of_eq (hs.symm.trans ((Sym2.eq_swap (a := _) (b := _)).trans hs'))
        | Sum.inr _ => by
          rcases h with ⟨x, y, hl, hs⟩
          rcases h' with ⟨x', y', hl', hs'⟩
          rcases hl.eq_and_eq_or_eq_and_eq hl' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact sym2_eq_or_eq_of_eq (hs.symm.trans hs')
          · exact sym2_eq_or_eq_of_eq (hs.symm.trans ((Sym2.eq_swap (a := _) (b := _)).trans hs'))
      edge_mem_iff_exists_isLink e := match e with
        | Sum.inl e₁ =>
          ⟨fun he ↦ let ⟨x, y, hl⟩ := G₁.graph.exists_isLink_of_mem_edgeSet he
            ⟨_, _, x, y, hl, rfl⟩,
           fun ⟨_, _, _, _, hl, _⟩ ↦ hl.edge_mem⟩
        | Sum.inr e₂ =>
          ⟨fun he ↦ let ⟨x, y, hl⟩ := G₂.graph.exists_isLink_of_mem_edgeSet he
            ⟨_, _, x, y, hl, rfl⟩,
           fun ⟨_, _, _, _, hl, _⟩ ↦ hl.edge_mem⟩ }
  src := Quotient.mk (parallelSetoid G₁ G₂) (Sum.inl G₁.src)
  snk := Quotient.mk (parallelSetoid G₁ G₂) (Sum.inl G₁.snk)
  src_mem := ⟨Sum.inl G₁.src, rfl, G₁.src_mem⟩
  snk_mem := ⟨Sum.inl G₁.snk, rfl, G₁.snk_mem⟩

@[simp]
theorem parallelComp_src (G₁ : TwoTerminal α β) (G₂ : TwoTerminal α' β') :
    (parallelComp G₁ G₂).src = Quotient.mk (parallelSetoid G₁ G₂) (Sum.inl G₁.src) := rfl

@[simp]
theorem parallelComp_snk (G₁ : TwoTerminal α β) (G₂ : TwoTerminal α' β') :
    (parallelComp G₁ G₂).snk = Quotient.mk (parallelSetoid G₁ G₂) (Sum.inl G₁.snk) := rfl

@[simp]
theorem mem_edgeSet_parallelComp_iff (G₁ : TwoTerminal α β) (G₂ : TwoTerminal α' β') (e : β ⊕ β') :
    e ∈ E((parallelComp G₁ G₂).graph) ↔
      Sum.elim (· ∈ E(G₁.graph)) (· ∈ E(G₂.graph)) e := Iff.rfl

@[simp]
theorem parallelComp_isLink_inl (G₁ : TwoTerminal α β) (G₂ : TwoTerminal α' β') (e₁ : β)
    (q₁ q₂ : Quotient (parallelSetoid G₁ G₂)) :
    (parallelComp G₁ G₂).graph.IsLink (Sum.inl e₁) q₁ q₂ ↔
      ∃ x y : α, G₁.graph.IsLink e₁ x y ∧
        s(Quotient.mk (parallelSetoid G₁ G₂) (Sum.inl x),
          Quotient.mk (parallelSetoid G₁ G₂) (Sum.inl y)) = s(q₁, q₂) := Iff.rfl

@[simp]
theorem parallelComp_isLink_inr (G₁ : TwoTerminal α β) (G₂ : TwoTerminal α' β') (e₂ : β')
    (q₁ q₂ : Quotient (parallelSetoid G₁ G₂)) :
    (parallelComp G₁ G₂).graph.IsLink (Sum.inr e₂) q₁ q₂ ↔
      ∃ x y : α', G₂.graph.IsLink e₂ x y ∧
        s(Quotient.mk (parallelSetoid G₁ G₂) (Sum.inr x),
          Quotient.mk (parallelSetoid G₁ G₂) (Sum.inr y)) = s(q₁, q₂) := Iff.rfl

end TwoTerminal

end Graph
