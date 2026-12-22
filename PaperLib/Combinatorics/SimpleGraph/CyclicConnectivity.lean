/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Fragment
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Cyclic Vertex Cutsets, Cyclic Separability, and Cyclic Vertex Connectivity

This module develops cyclic vertex cutsets, cyclic separability, and cyclic vertex connectivity for
simple graphs on arbitrary (finite or infinite) vertex types, building on
`Mathlib.Combinatorics.SimpleGraph.Acyclic`,
`TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity`, and
`PaperLib.Combinatorics.SimpleGraph.Fragment`:

1. **Core definitions and vertex-cutset interface**: `SimpleGraph.IsCyclicVertexCutset`,
   `SimpleGraph.IsCyclicallySeparable`, and `SimpleGraph.cyclicVertexConnectivity` (valued in `ℕ∞`
   so graphs with no cyclic vertex cutset have cyclic vertex connectivity `⊤`), together with
   `SimpleGraph.IsCyclicVertexCutset.isVertexCut`.
2. **Walk, cycle, and component characterizations**: equivalence between non-acyclicity of a
   connected component's induced subgraph and existence of a cycle in the ambient graph based at a
   vertex of that component (`SimpleGraph.not_isAcyclic_induce_supp_iff`), and characterization of
   `SimpleGraph.IsCyclicVertexCutset` via two cycles in `G.induce Sᶜ` whose basepoints are not
   mutually reachable (`SimpleGraph.isCyclicVertexCutset_iff_exists_cycles`).
3. **Bounds, finite attainment, and isomorphism invariance**: upper bound by cutset cardinality,
   lower bound `1 ≤ G.cyclicVertexConnectivity` on preconnected graphs, unconditional comparison
   `G.vertexConnectivity ≤ G.cyclicVertexConnectivity`, finite finiteness/attainment criteria, and
   invariance under `G ≃g H`.
4. **Acyclicity, completeness, and minimum-order obstructions**: non-separability of `⊤` and of
   acyclic graphs, acyclicity on at most two vertices (`SimpleGraph.isAcyclic_of_encard_le_two`),
   the sharp cardinality bound `G.cyclicVertexConnectivity + 6 ≤ ENat.card V` (whence
   `6 ≤ ENat.card V`), and non-separability of preconnected graphs on at most six vertices.
5. **Clique separation, universal domination, anti-complete clique covers, and four-clique chains**:
   cycles in cliques of size at least `3`, cyclic vertex cutsets from disjoint anti-complete
   cliques of size at least `3`, preservation and reflection of cyclic separability under deleting
   universal vertices, exact criterion for partitions into pairwise anti-complete cliques, and
   obstructions for `A ∪ B` (`|A| ≤ 2`, `B` clique) and four-clique chains `A₁ - A₂ - A₃ - A₄`
   (`|A₁| ≤ 2`, `|A₄| ≤ 2`).
6. **Concrete positive and negative benchmarks**: non-separability of `cycleGraph 6`, zero cyclic
   vertex connectivity of `SimpleGraph.twoDisjointTrianglesGraph` on `Fin 6` (sharpness of
   `|V| ≥ 6`), and cyclic vertex connectivity `1` of the connected subdivided triangle-barbell
   graph `SimpleGraph.barbellTriangleGraph` on `Fin 7` (sharpness of `|V| ≥ 7` for connected
   cyclically separable graphs).

## Main declarations

* Core predicates and invariant: `SimpleGraph.IsCyclicVertexCutset`,
  `SimpleGraph.isCyclicVertexCutset_def`, `SimpleGraph.isCyclicVertexCutset_iff`,
  `SimpleGraph.IsCyclicVertexCutset.not_preconnected_induce_compl`,
  `SimpleGraph.IsCyclicVertexCutset.isVertexCut`, `SimpleGraph.IsCyclicallySeparable`,
  `SimpleGraph.isCyclicallySeparable_def`, `SimpleGraph.isCyclicallySeparable_iff`,
  `SimpleGraph.cyclicVertexConnectivity`, `SimpleGraph.cyclicVertexConnectivity_def`.
* Cycle and component characterizations: `SimpleGraph.not_isAcyclic_induce_supp_iff`,
  `SimpleGraph.isCyclicVertexCutset_iff_exists_cycles`.
* Bounds, attainment, and isomorphism invariance:
  `SimpleGraph.IsCyclicVertexCutset.cyclicVertexConnectivity_le`,
  `SimpleGraph.Preconnected.one_le_cyclicVertexConnectivity`,
  `SimpleGraph.vertexConnectivity_le_cyclicVertexConnectivity`,
  `SimpleGraph.cyclicVertexConnectivity_eq_top_of_not_isCyclicallySeparable`,
  `SimpleGraph.cyclicVertexConnectivity_eq_top_iff_not_isCyclicallySeparable`,
  `SimpleGraph.cyclicVertexConnectivity_lt_top_iff_isCyclicallySeparable`,
  `SimpleGraph.exists_isCyclicVertexCutset_encard_eq`, `SimpleGraph.Iso.isCyclicVertexCutset_iff`,
  `SimpleGraph.Iso.isCyclicallySeparable_iff`, `SimpleGraph.Iso.cyclicVertexConnectivity_eq`.
* Acyclicity, completeness, and order bounds: `SimpleGraph.not_isCyclicallySeparable_top`,
  `SimpleGraph.cyclicVertexConnectivity_top`, `SimpleGraph.IsAcyclic.not_isCyclicallySeparable`,
  `SimpleGraph.isAcyclic_of_encard_le_two`,
  `SimpleGraph.IsCyclicVertexCutset.six_le_encard_compl`,
  `SimpleGraph.IsCyclicVertexCutset.encard_add_six_le_card`,
  `SimpleGraph.IsCyclicallySeparable.cyclicVertexConnectivity_add_six_le_card`,
  `SimpleGraph.IsCyclicallySeparable.six_le_encard`,
  `SimpleGraph.not_isCyclicallySeparable_of_natCard_lt_six`,
  `SimpleGraph.not_isCyclicallySeparable_of_preconnected_of_encard_le_six`.
* Clique separation, universal domination, and structural obstructions:
  `SimpleGraph.not_isAcyclic_induce_of_isClique_of_three_le_encard`,
  `SimpleGraph.isCyclicVertexCutset_compl_union_of_cliques`,
  `SimpleGraph.isCyclicallySeparable_of_antiComplete_cliques`,
  `SimpleGraph.subset_of_not_preconnected_induce_compl_of_universal`,
  `SimpleGraph.isCyclicallySeparable_induce_compl_iff_of_universal`,
  `SimpleGraph.not_isCyclicallySeparable_of_clique_union_small`,
  `SimpleGraph.isCyclicallySeparable_iff_of_antiComplete_clique_cover`,
  `SimpleGraph.not_isCyclicallySeparable_of_four_clique_chain`.
* Concrete witnesses: `SimpleGraph.not_isCyclicallySeparable_cycleGraph_six`,
  `SimpleGraph.cyclicVertexConnectivity_cycleGraph_six`, `SimpleGraph.twoDisjointTrianglesGraph`,
  `SimpleGraph.twoDisjointTrianglesGraph_adj`,
  `SimpleGraph.isCyclicallySeparable_twoDisjointTrianglesGraph`,
  `SimpleGraph.cyclicVertexConnectivity_twoDisjointTrianglesGraph`,
  `SimpleGraph.barbellTriangleGraph`, `SimpleGraph.barbellTriangleGraph_adj`,
  `SimpleGraph.isCyclicallySeparable_barbellTriangleGraph`,
  `SimpleGraph.cyclicVertexConnectivity_barbellTriangleGraph`.

## References

* Ramesh Prasad Panda, Papi Ray, *Characterizing finite groups whose order supergraphs satisfy a
  connectivity condition*, arXiv:2501.12307 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set.Notation

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V}

/-! ### 1. Core Definitions and Vertex-Cutset Interface -/

/-- A vertex subset `S` is a **cyclic vertex cutset** of a simple graph `G` if `G.induce Sᶜ` is
not preconnected and admits at least two distinct connected components whose induced subgraphs each
contain a cycle. -/
def IsCyclicVertexCutset (G : SimpleGraph V) (S : Set V) : Prop :=
  ¬ (G.induce Sᶜ).Preconnected ∧
    ∃ C₁ C₂ : (G.induce Sᶜ).ConnectedComponent,
      C₁ ≠ C₂ ∧ ¬ ((G.induce Sᶜ).induce C₁.supp).IsAcyclic ∧
        ¬ ((G.induce Sᶜ).induce C₂.supp).IsAcyclic

/-- Definitional unfolding of `SimpleGraph.IsCyclicVertexCutset`. -/
theorem isCyclicVertexCutset_def (G : SimpleGraph V) (S : Set V) :
    G.IsCyclicVertexCutset S =
      (¬ (G.induce Sᶜ).Preconnected ∧
        ∃ C₁ C₂ : (G.induce Sᶜ).ConnectedComponent,
          C₁ ≠ C₂ ∧ ¬ ((G.induce Sᶜ).induce C₁.supp).IsAcyclic ∧
            ¬ ((G.induce Sᶜ).induce C₂.supp).IsAcyclic) :=
  rfl

@[simp, grind =]
theorem isCyclicVertexCutset_iff {S : Set V} :
    G.IsCyclicVertexCutset S ↔
      ¬ (G.induce Sᶜ).Preconnected ∧
        ∃ C₁ C₂ : (G.induce Sᶜ).ConnectedComponent,
          C₁ ≠ C₂ ∧ ¬ ((G.induce Sᶜ).induce C₁.supp).IsAcyclic ∧
            ¬ ((G.induce Sᶜ).induce C₂.supp).IsAcyclic :=
  Iff.rfl

/-- Deleting a cyclic vertex cutset leaves a non-preconnected induced subgraph. -/
theorem IsCyclicVertexCutset.not_preconnected_induce_compl {S : Set V}
    (h : G.IsCyclicVertexCutset S) : ¬ (G.induce Sᶜ).Preconnected :=
  h.1

/-- Every cyclic vertex cutset is a vertex cutset in the sense of `SimpleGraph.IsVertexCut`. -/
theorem IsCyclicVertexCutset.isVertexCut {S : Set V} (h : G.IsCyclicVertexCutset S) :
    G.IsVertexCut S :=
  (G.isVertexCut_iff_not_preconnected_or_subsingleton S).2 (Or.inl h.1)

/-- A simple graph `G` is **cyclically separable** if it admits a cyclic vertex cutset. -/
def IsCyclicallySeparable (G : SimpleGraph V) : Prop :=
  ∃ S : Set V, G.IsCyclicVertexCutset S

/-- Definitional unfolding of `SimpleGraph.IsCyclicallySeparable`. -/
theorem isCyclicallySeparable_def (G : SimpleGraph V) :
    G.IsCyclicallySeparable = ∃ S : Set V, G.IsCyclicVertexCutset S :=
  rfl

@[grind =]
theorem isCyclicallySeparable_iff :
    G.IsCyclicallySeparable ↔ ∃ S : Set V, G.IsCyclicVertexCutset S :=
  Iff.rfl

/-- The **cyclic vertex connectivity** `cκ(G) ∈ ℕ∞` of a simple graph `G`: the infimum of `S.encard`
over all cyclic vertex cutsets `S` of `G` (equal to `⊤` when `G` is not cyclically separable). -/
noncomputable def cyclicVertexConnectivity (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (S : Set V) (_ : G.IsCyclicVertexCutset S), S.encard

/-- Definitional unfolding of `SimpleGraph.cyclicVertexConnectivity`. -/
theorem cyclicVertexConnectivity_def (G : SimpleGraph V) :
    G.cyclicVertexConnectivity = ⨅ (S : Set V) (_ : G.IsCyclicVertexCutset S), S.encard :=
  rfl

/-! ### 2. Walk, Cycle, and Component Characterizations -/

/-- The subgraph induced by the support of a connected component `C` of `H` fails to be acyclic if
and only if `H` admits a cycle based at a vertex of `C`. -/
theorem not_isAcyclic_induce_supp_iff {H : SimpleGraph W} {C : H.ConnectedComponent} :
    ¬ (H.induce C.supp).IsAcyclic ↔ ∃ (u : W) (_ : u ∈ C.supp) (c : H.Walk u u), c.IsCycle := by
  rw [not_isAcyclic_iff_exists_isCycle]
  constructor
  · rintro ⟨⟨u, hu⟩, c, hc⟩
    exact ⟨u, hu, c.map (Embedding.induce C.supp).toHom, hc.map Subtype.val_injective⟩
  · rintro ⟨u, hu, c, hc⟩
    have hsupp : ∀ x ∈ c.support, x ∈ C.supp := fun x hx ↦ by
      have hreach : H.Reachable u x := c.reachable_of_mem_support c.start_mem_support hx
      rw [ConnectedComponent.mem_supp_iff] at hu ⊢
      exact (ConnectedComponent.sound hreach).symm.trans hu
    refine ⟨⟨u, hu⟩, c.induce C.supp hsupp, ?_⟩
    exact Walk.IsCycle.of_map (f := (Embedding.induce C.supp).toHom) (by rwa [Walk.map_induce])

/-- A vertex subset `S` is a cyclic vertex cutset of `G` if and only if `G.induce Sᶜ` contains two
cycles whose basepoints are not mutually reachable in `G.induce Sᶜ`. -/
theorem isCyclicVertexCutset_iff_exists_cycles {S : Set V} :
    G.IsCyclicVertexCutset S ↔
      ∃ (u v : ↑Sᶜ) (c₁ : (G.induce Sᶜ).Walk u u) (c₂ : (G.induce Sᶜ).Walk v v),
        c₁.IsCycle ∧ c₂.IsCycle ∧ ¬ (G.induce Sᶜ).Reachable u v := by
  rw [isCyclicVertexCutset_iff]
  constructor
  · rintro ⟨_, C₁, C₂, hne, h1, h2⟩
    obtain ⟨u, hu, c₁, hc₁⟩ := not_isAcyclic_induce_supp_iff.1 h1
    obtain ⟨v, hv, c₂, hc₂⟩ := not_isAcyclic_induce_supp_iff.1 h2
    refine ⟨u, v, c₁, c₂, hc₁, hc₂, fun hreach ↦ hne ?_⟩
    rw [ConnectedComponent.mem_supp_iff] at hu hv
    exact hu.symm.trans ((ConnectedComponent.sound hreach).trans hv)
  · rintro ⟨u, v, c₁, c₂, hc₁, hc₂, hnreach⟩
    refine ⟨fun hpre ↦ hnreach (hpre u v), (G.induce Sᶜ).connectedComponentMk u,
      (G.induce Sᶜ).connectedComponentMk v, fun heq ↦ hnreach (ConnectedComponent.exact heq),
      not_isAcyclic_induce_supp_iff.2 ⟨u, rfl, c₁, hc₁⟩,
      not_isAcyclic_induce_supp_iff.2 ⟨v, rfl, c₂, hc₂⟩⟩

private lemma isCyclicVertexCutset_of_iso_induce_compl {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {S₁ : Set V} {S₂ : Set W} (φ : G₁.induce S₁ᶜ ≃g G₂.induce S₂ᶜ) :
    G₁.IsCyclicVertexCutset S₁ ↔ G₂.IsCyclicVertexCutset S₂ := by
  rw [isCyclicVertexCutset_iff_exists_cycles, isCyclicVertexCutset_iff_exists_cycles]
  constructor
  · rintro ⟨u, v, c₁, c₂, hc₁, hc₂, hnr⟩
    refine ⟨φ u, φ v, c₁.map φ.toHom, c₂.map φ.toHom, hc₁.map φ.injective, hc₂.map φ.injective,
      fun hr ↦ hnr ?_⟩
    obtain ⟨p⟩ := hr
    simpa using (p.map φ.symm.toHom).reachable
  · rintro ⟨u, v, c₁, c₂, hc₁, hc₂, hnr⟩
    refine ⟨φ.symm u, φ.symm v, c₁.map φ.symm.toHom, c₂.map φ.symm.toHom,
      hc₁.map φ.symm.injective, hc₂.map φ.symm.injective, fun hr ↦ hnr ?_⟩
    obtain ⟨p⟩ := hr
    simpa using (p.map φ.toHom).reachable

/-! ### 3. Bounds, Attainment, and Isomorphism Invariance -/

/-- The cyclic vertex connectivity of `G` is at most the extended cardinality of any cyclic vertex
cutset. -/
theorem IsCyclicVertexCutset.cyclicVertexConnectivity_le {S : Set V}
    (hS : G.IsCyclicVertexCutset S) : G.cyclicVertexConnectivity ≤ S.encard := by
  rw [cyclicVertexConnectivity_def]
  exact iInf₂_le S hS

/-- Every preconnected simple graph has cyclic vertex connectivity at least `1`, since deleting the
empty vertex set leaves a preconnected graph. -/
theorem Preconnected.one_le_cyclicVertexConnectivity (h : G.Preconnected) :
    1 ≤ G.cyclicVertexConnectivity := by
  rw [cyclicVertexConnectivity_def]
  refine le_iInf₂ fun S hS ↦ Order.one_le_iff_ne_zero.2 fun h0 ↦ ?_
  have hS_empty : S = ∅ := Set.encard_eq_zero.1 h0
  subst hS_empty
  refine hS.not_preconnected_induce_compl ?_
  rw [Set.compl_empty]
  exact fun x y ↦ by
    obtain ⟨p⟩ := h x.val y.val
    exact ⟨p.induce Set.univ fun _ _ ↦ trivial⟩

/-- For every simple graph `G`, ordinary vertex connectivity is at most cyclic vertex
connectivity. -/
theorem vertexConnectivity_le_cyclicVertexConnectivity (G : SimpleGraph V) :
    G.vertexConnectivity ≤ G.cyclicVertexConnectivity := by
  rw [cyclicVertexConnectivity_def]
  exact le_iInf₂ fun _ hS ↦ hS.isVertexCut.vertexConnectivity_le

/-- If `G` is not cyclically separable, its cyclic vertex connectivity is `⊤`. -/
theorem cyclicVertexConnectivity_eq_top_of_not_isCyclicallySeparable
    (h : ¬ G.IsCyclicallySeparable) : G.cyclicVertexConnectivity = ⊤ := by
  rw [cyclicVertexConnectivity_def, iInf_eq_top]
  intro S
  rw [iInf_eq_top]
  exact fun hS ↦ (h ⟨S, hS⟩).elim

/-- On a finite vertex type, `G.cyclicVertexConnectivity = ⊤` if and only if `G` is not cyclically
separable. -/
@[simp]
theorem cyclicVertexConnectivity_eq_top_iff_not_isCyclicallySeparable [Finite V] :
    G.cyclicVertexConnectivity = ⊤ ↔ ¬ G.IsCyclicallySeparable := by
  refine ⟨fun htop ⟨S, hS⟩ ↦ ?_, cyclicVertexConnectivity_eq_top_of_not_isCyclicallySeparable⟩
  have hle := hS.cyclicVertexConnectivity_le
  rw [htop, top_le_iff] at hle
  exact S.toFinite.encard_lt_top.ne hle

/-- On a finite vertex type, `G.cyclicVertexConnectivity < ⊤` if and only if `G` is cyclically
separable. -/
theorem cyclicVertexConnectivity_lt_top_iff_isCyclicallySeparable [Finite V] :
    G.cyclicVertexConnectivity < ⊤ ↔ G.IsCyclicallySeparable := by
  rw [lt_top_iff_ne_top, ne_eq, cyclicVertexConnectivity_eq_top_iff_not_isCyclicallySeparable,
    Classical.not_not]

/-- Every cyclically separable simple graph on a finite vertex type admits a minimum-cardinality
cyclic vertex cutset attaining `G.cyclicVertexConnectivity`. -/
theorem exists_isCyclicVertexCutset_encard_eq [Finite V] (h : G.IsCyclicallySeparable) :
    ∃ S : Set V, G.IsCyclicVertexCutset S ∧ S.encard = G.cyclicVertexConnectivity := by
  classical
  have hlt : G.cyclicVertexConnectivity < ⊤ :=
    cyclicVertexConnectivity_lt_top_iff_isCyclicallySeparable.2 h
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hlt.ne
  by_contra! hall
  have hge : (k : ℕ∞) + 1 ≤ G.cyclicVertexConnectivity := by
    rw [cyclicVertexConnectivity_def]
    refine le_iInf₂ fun S hS ↦ Order.add_one_le_of_lt ?_
    exact lt_of_le_of_ne (hk ▸ hS.cyclicVertexConnectivity_le) (Ne.symm (hk ▸ hall S hS))
  rw [← hk] at hge
  exact (by exact_mod_cast Nat.lt_succ_self k : (k : ℕ∞) < k + 1).not_ge hge

private def isoInduceCompl {H : SimpleGraph W} (e : G ≃g H) (S : Set V) :
    G.induce Sᶜ ≃g H.induce (e '' S)ᶜ where
  toFun x := ⟨e x.val, fun ⟨_, hu, hux⟩ ↦ x.property (e.injective hux ▸ hu)⟩
  invFun y := ⟨e.symm y.val, fun h ↦ y.property ⟨e.symm y.val, h, e.apply_symm_apply y.val⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' := e.map_adj_iff

namespace Iso

/-- Cyclic vertex cutsets are preserved and reflected by graph isomorphisms. -/
theorem isCyclicVertexCutset_iff {H : SimpleGraph W} (e : G ≃g H) (S : Set V) :
    H.IsCyclicVertexCutset (e '' S) ↔ G.IsCyclicVertexCutset S :=
  (isCyclicVertexCutset_of_iso_induce_compl (isoInduceCompl e S)).symm

/-- Cyclic separability is invariant under graph isomorphisms. -/
theorem isCyclicallySeparable_iff {H : SimpleGraph W} (e : G ≃g H) :
    H.IsCyclicallySeparable ↔ G.IsCyclicallySeparable := by
  refine ⟨fun ⟨T, hT⟩ ↦ ⟨e.symm '' T, (e.symm.isCyclicVertexCutset_iff T).2 hT⟩,
    fun ⟨S, hS⟩ ↦ ⟨e '' S, (e.isCyclicVertexCutset_iff S).2 hS⟩⟩

private lemma cyclicVertexConnectivity_le_of_iso {H : SimpleGraph W} (e : G ≃g H) :
    G.cyclicVertexConnectivity ≤ H.cyclicVertexConnectivity := by
  rw [cyclicVertexConnectivity_def]
  refine le_iInf₂ fun T hT ↦ ?_
  have hcut : G.IsCyclicVertexCutset (e.symm '' T) := (e.symm.isCyclicVertexCutset_iff T).2 hT
  exact hcut.cyclicVertexConnectivity_le.trans_eq (e.symm.injective.encard_image T)

/-- Cyclic vertex connectivity is invariant under graph isomorphisms. -/
theorem cyclicVertexConnectivity_eq {H : SimpleGraph W} (e : G ≃g H) :
    H.cyclicVertexConnectivity = G.cyclicVertexConnectivity :=
  le_antisymm (cyclicVertexConnectivity_le_of_iso e.symm) (cyclicVertexConnectivity_le_of_iso e)

end Iso

/-! ### 4. Acyclicity, Completeness, and Minimum-Order Obstructions -/

/-- No complete simple graph is cyclically separable, since every induced subgraph of `⊤` is
complete and hence preconnected. -/
@[simp]
theorem not_isCyclicallySeparable_top : ¬ (⊤ : SimpleGraph V).IsCyclicallySeparable := by
  rintro ⟨S, hS⟩
  refine hS.not_preconnected_induce_compl fun x y ↦ ?_
  obtain rfl | hne := eq_or_ne x y
  · exact .rfl
  · exact Adj.reachable (Subtype.coe_ne_coe.2 hne)

/-- The cyclic vertex connectivity of the complete simple graph `⊤` is `⊤`. -/
@[simp]
theorem cyclicVertexConnectivity_top :
    (⊤ : SimpleGraph V).cyclicVertexConnectivity = ⊤ :=
  cyclicVertexConnectivity_eq_top_of_not_isCyclicallySeparable not_isCyclicallySeparable_top

/-- An acyclic simple graph is never cyclically separable. -/
theorem IsAcyclic.not_isCyclicallySeparable (h : G.IsAcyclic) : ¬ G.IsCyclicallySeparable := by
  rintro ⟨S, hS⟩
  obtain ⟨_, _, c₁, _, hc₁, -, -⟩ := isCyclicVertexCutset_iff_exists_cycles.1 hS
  exact h.induce Sᶜ c₁ hc₁

/-- Every simple graph on at most two vertices is acyclic. -/
theorem isAcyclic_of_encard_le_two (h : ENat.card V ≤ 2) : G.IsAcyclic :=
  IsAcyclic.of_card_le_two h

private lemma Walk.IsCycle.three_le_encard_image_support {W₁ W₂ : Type*} {H : SimpleGraph W₁}
    {u : W₁} {c : H.Walk u u} (hc : c.IsCycle) {f : W₁ → W₂} (hf : Function.Injective f) :
    3 ≤ (f '' {x : W₁ | x ∈ c.support}).encard := by
  classical
  let F : Finset W₂ := (c.support.tail.map f).toFinset
  have hnodup : (c.support.tail.map f).Nodup := hc.support_nodup.map hf
  have hcard : 3 ≤ F.card := by
    rw [List.toFinset_card_of_nodup hnodup, List.length_map, List.length_tail, c.length_support,
      Nat.add_sub_cancel]
    exact hc.three_le_length
  have hsub : (F : Set W₂) ⊆ f '' {x : W₁ | x ∈ c.support} := by
    intro y hy
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, List.tail_subset c.support hx, rfl⟩
  calc (3 : ℕ∞) ≤ (F.card : ℕ∞) := by exact_mod_cast hcard
    _ = (F : Set W₂).encard := (Set.encard_coe_eq_coe_finsetCard F).symm
    _ ≤ (f '' {x : W₁ | x ∈ c.support}).encard := Set.encard_le_encard hsub

/-- After deleting any cyclic vertex cutset `S`, at least six vertices remain outside `S` because
`G.induce Sᶜ` contains two vertex-disjoint cycles of length at least `3`. -/
theorem IsCyclicVertexCutset.six_le_encard_compl {S : Set V} (hS : G.IsCyclicVertexCutset S) :
    6 ≤ Sᶜ.encard := by
  obtain ⟨u, v, c₁, c₂, hc₁, hc₂, hnr⟩ := isCyclicVertexCutset_iff_exists_cycles.1 hS
  let A₁ : Set V := Subtype.val '' {x : ↑Sᶜ | x ∈ c₁.support}
  let A₂ : Set V := Subtype.val '' {x : ↑Sᶜ | x ∈ c₂.support}
  have h1 : 3 ≤ A₁.encard := hc₁.three_le_encard_image_support Subtype.val_injective
  have h2 : 3 ≤ A₂.encard := hc₂.three_le_encard_image_support Subtype.val_injective
  have hdisj : Disjoint A₁ A₂ := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have heq : x = y := Subtype.ext hxy.symm
    subst heq
    exact hnr ((c₁.reachable_of_mem_support c₁.start_mem_support hx).trans
      (c₂.reachable_of_mem_support hy c₂.end_mem_support))
  have hsub : A₁ ∪ A₂ ⊆ Sᶜ := by
    rintro _ (⟨x, -, rfl⟩ | ⟨x, -, rfl⟩) <;> exact x.property
  calc (6 : ℕ∞) = 3 + 3 := rfl
    _ ≤ A₁.encard + A₂.encard := add_le_add h1 h2
    _ = (A₁ ∪ A₂).encard := (Set.encard_union_eq hdisj).symm
    _ ≤ Sᶜ.encard := Set.encard_le_encard hsub

/-- Every cyclic vertex cutset `S` of `G` satisfies `S.encard + 6 ≤ ENat.card V`. -/
theorem IsCyclicVertexCutset.encard_add_six_le_card {S : Set V} (hS : G.IsCyclicVertexCutset S) :
    S.encard + 6 ≤ ENat.card V := by
  rw [← Set.encard_add_encard_compl S]
  exact add_le_add le_rfl hS.six_le_encard_compl

/-- Every cyclically separable simple graph satisfies
`G.cyclicVertexConnectivity + 6 ≤ ENat.card V`. -/
theorem IsCyclicallySeparable.cyclicVertexConnectivity_add_six_le_card
    (h : G.IsCyclicallySeparable) : G.cyclicVertexConnectivity + 6 ≤ ENat.card V := by
  obtain ⟨S, hS⟩ := h
  exact (add_le_add hS.cyclicVertexConnectivity_le le_rfl).trans hS.encard_add_six_le_card

/-- Every cyclically separable simple graph has at least six vertices. -/
theorem IsCyclicallySeparable.six_le_encard (h : G.IsCyclicallySeparable) :
    6 ≤ ENat.card V :=
  le_add_self.trans h.cyclicVertexConnectivity_add_six_le_card

/-- A finite simple graph on fewer than six vertices is not cyclically separable. -/
theorem not_isCyclicallySeparable_of_natCard_lt_six [Finite V] (h : Nat.card V < 6) :
    ¬ G.IsCyclicallySeparable := fun hsep ↦ by
  have h6 := hsep.six_le_encard
  rw [ENat.card_eq_coe_natCard] at h6
  exact h.not_ge (by exact_mod_cast h6)

/-- A preconnected simple graph on at most six vertices is not cyclically separable: any cyclic
vertex cutset would have size `0` and hence could not disconnect `G`. -/
theorem not_isCyclicallySeparable_of_preconnected_of_encard_le_six
    (hpre : G.Preconnected) (hcard : ENat.card V ≤ 6) : ¬ G.IsCyclicallySeparable := fun hsep ↦ by
  have h1 : 1 + 6 ≤ G.cyclicVertexConnectivity + 6 :=
    add_le_add hpre.one_le_cyclicVertexConnectivity le_rfl
  have hle : (7 : ℕ∞) ≤ 6 := h1.trans (hsep.cyclicVertexConnectivity_add_six_le_card.trans hcard)
  exact (by decide : ¬ ((7 : ℕ∞) ≤ 6)) hle

/-! ### 5. Clique Separation, Universal Domination, and Clique-Cover Criteria -/

/-- Any clique of extended cardinality at least `3` induces a non-acyclic subgraph. -/
theorem not_isAcyclic_induce_of_isClique_of_three_le_encard {A : Set V}
    (hcl : G.IsClique A) (hcard : 3 ≤ A.encard) : ¬ (G.induce A).IsAcyclic := by
  have ha_ne : A.Nonempty := Set.encard_pos.1 (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 3) hcard)
  obtain ⟨a, ha⟩ := ha_ne
  have hA1 : 2 ≤ (A \ {a}).encard := by
    have hsum := Set.encard_sdiff_singleton_add_one ha
    have hle : (2 : ℕ∞) + 1 ≤ (A \ {a}).encard + 1 := hsum.symm ▸ hcard
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 hle
  obtain ⟨b, hbA, hba⟩ :=
    Set.encard_pos.1 (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 2) hA1)
  have hA2 : 1 ≤ ((A \ {a}) \ {b}).encard := by
    have hsum := Set.encard_sdiff_singleton_add_one (s := A \ {a}) ⟨hbA, hba⟩
    have hle : (1 : ℕ∞) + 1 ≤ ((A \ {a}) \ {b}).encard + 1 := hsum.symm ▸ hA1
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 hle
  obtain ⟨c, ⟨hcA, hca⟩, hcb⟩ :=
    Set.encard_pos.1 (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hA2)
  rw [Set.mem_singleton_iff] at hba hca hcb
  let x : ↑A := ⟨a, ha⟩
  let y : ↑A := ⟨b, hbA⟩
  let z : ↑A := ⟨c, hcA⟩
  have hxy : (G.induce A).Adj x y := hcl ha hbA (Ne.symm hba)
  have hyz : (G.induce A).Adj y z := hcl hbA hcA (Ne.symm hcb)
  have hzx : (G.induce A).Adj z x := hcl hcA ha hca
  rw [not_isAcyclic_iff_exists_isCycle]
  refine ⟨x, Walk.cons hxy (Walk.cons hyz (Walk.cons hzx Walk.nil)), ?_⟩
  refine Walk.isCycle_iff_isPath_tail_and_le_length.2 ⟨?_, by simp⟩
  rw [Walk.isPath_def]
  simp [x, y, z, Subtype.ext_iff, Ne.symm hcb, hba, hca]

/-- If `A` and `B` are disjoint cliques of size at least `3` with no edges between them, then
`(A ∪ B)ᶜ` is a cyclic vertex cutset of `G`. -/
theorem isCyclicVertexCutset_compl_union_of_cliques {A B : Set V}
    (hclA : G.IsClique A) (hclB : G.IsClique B)
    (hcardA : 3 ≤ A.encard) (hcardB : 3 ≤ B.encard)
    (hdisj : Disjoint A B) (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    G.IsCyclicVertexCutset (A ∪ B)ᶜ := by
  obtain ⟨u₀, cA, hcA⟩ := not_isAcyclic_iff_exists_isCycle.1
    (not_isAcyclic_induce_of_isClique_of_three_le_encard hclA hcardA)
  obtain ⟨v₀, cB, hcB⟩ := not_isAcyclic_iff_exists_isCycle.1
    (not_isAcyclic_induce_of_isClique_of_three_le_encard hclB hcardB)
  have hsubA : A ⊆ ((A ∪ B)ᶜ)ᶜ := by rw [compl_compl]; exact Set.subset_union_left
  have hsubB : B ⊆ ((A ∪ B)ᶜ)ᶜ := by rw [compl_compl]; exact Set.subset_union_right
  let embA := G.induceHomOfLE hsubA
  let embB := G.induceHomOfLE hsubB
  rw [isCyclicVertexCutset_iff_exists_cycles]
  refine ⟨embA u₀, embB v₀, cA.map embA.toHom, cB.map embB.toHom,
    hcA.map embA.injective, hcB.map embB.injective, ?_⟩
  rintro ⟨p⟩
  have hstay : ∀ {x y : ↑((A ∪ B)ᶜ)ᶜ}, (G.induce ((A ∪ B)ᶜ)ᶜ).Walk x y → x.val ∈ A → y.val ∈ A := by
    intro x y q
    induction q with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hxA
      rcases (by simpa using y.property : y.val ∈ A ∨ y.val ∈ B) with hyA | hyB
      · exact ih hyA
      · exact (hno x.val hxA y.val hyB hxy).elim
  exact Set.disjoint_left.1 hdisj (hstay p u₀.property) v₀.property

/-- Two disjoint anti-complete cliques of size at least `3` certify that `G` is cyclically
separable. -/
theorem isCyclicallySeparable_of_antiComplete_cliques {A B : Set V}
    (hclA : G.IsClique A) (hclB : G.IsClique B)
    (hcardA : 3 ≤ A.encard) (hcardB : 3 ≤ B.encard)
    (hdisj : Disjoint A B) (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    G.IsCyclicallySeparable :=
  ⟨(A ∪ B)ᶜ, isCyclicVertexCutset_compl_union_of_cliques hclA hclB hcardA hcardB hdisj hno⟩

/-- Every vertex `u ∈ U` that is adjacent to all other vertices of `G` must belong to any vertex
set `S` whose deletion leaves `G.induce Sᶜ` non-preconnected. -/
theorem subset_of_not_preconnected_induce_compl_of_universal {U S : Set V}
    (hU : ∀ u ∈ U, ∀ v : V, u ≠ v → G.Adj u v)
    (hnp : ¬ (G.induce Sᶜ).Preconnected) : U ⊆ S := by
  intro u hu
  by_contra huS
  let u₀ : ↑Sᶜ := ⟨u, huS⟩
  have hreach : ∀ x : ↑Sᶜ, (G.induce Sᶜ).Reachable u₀ x := fun x ↦ by
    obtain rfl | hne := eq_or_ne u₀ x
    · exact .rfl
    · exact Adj.reachable (hU u hu x.val (Subtype.coe_ne_coe.2 hne))
  exact hnp fun x y ↦ (hreach x).symm.trans (hreach y)

/-- Deleting a set `U` of universal (dominating) vertices preserves and reflects cyclic
separability. -/
theorem isCyclicallySeparable_induce_compl_iff_of_universal {U : Set V}
    (hU : ∀ u ∈ U, ∀ v : V, u ≠ v → G.Adj u v) :
    (G.induce Uᶜ).IsCyclicallySeparable ↔ G.IsCyclicallySeparable := by
  constructor
  · rintro ⟨T, hT⟩
    exact ⟨U ∪ Subtype.val '' T,
      (isCyclicVertexCutset_of_iso_induce_compl (G.induceComplInduceComplIso U T)).1 hT⟩
  · rintro ⟨S, hS⟩
    have hUS : U ⊆ S :=
      subset_of_not_preconnected_induce_compl_of_universal hU hS.not_preconnected_induce_compl
    let T : Set ↑Uᶜ := Subtype.val ⁻¹' S
    have heq : (U ∪ Subtype.val '' T)ᶜ = Sᶜ := by
      ext x
      simp only [T, Set.mem_compl_iff, Set.mem_union, Set.mem_image, Set.mem_preimage,
        Subtype.exists]
      refine not_congr ⟨?_, fun hxS ↦ ?_⟩
      · rintro (hxU | ⟨y, _, hyS, rfl⟩)
        · exact hUS hxU
        · exact hyS
      · exact Classical.byCases Or.inl fun hxU ↦ Or.inr ⟨x, hxU, hxS, rfl⟩
    let φ := (G.induceComplInduceComplIso U T).trans (G.induceEqIso heq)
    exact ⟨T, (isCyclicVertexCutset_of_iso_induce_compl φ).2 hS⟩

private lemma reachable_of_isClique {H : SimpleGraph W} {B : Set W} (hclB : H.IsClique B)
    {x y : W} (hx : x ∈ B) (hy : y ∈ B) : H.Reachable x y := by
  obtain rfl | hne := eq_or_ne x y
  · exact .rfl
  · exact (hclB hx hy hne).reachable

private lemma exists_mem_support_mem_of_clique_union_small {H : SimpleGraph W} {A B : Set W}
    (hcov : A ∪ B = Set.univ) (hA : A.encard ≤ 2) {u : W} {c : H.Walk u u} (hc : c.IsCycle) :
    ∃ x ∈ c.support, x ∈ B := by
  by_contra! hall
  have hsub : (id '' {x : W | x ∈ c.support}) ⊆ A := by
    rintro x ⟨y, hy, rfl⟩
    have hmem : y ∈ A ∪ B := hcov.symm ▸ Set.mem_univ y
    exact hmem.resolve_right (hall y hy)
  have h3 : 3 ≤ A.encard :=
    (hc.three_le_encard_image_support Function.injective_id).trans (Set.encard_le_encard hsub)
  exact (by decide : ¬ ((3 : ℕ∞) ≤ 2)) (h3.trans hA)

private lemma reachable_of_cycles_of_clique_union_small {H : SimpleGraph W} {A B : Set W}
    (hcov : A ∪ B = Set.univ) (hclB : H.IsClique B) (hA : A.encard ≤ 2)
    {u v : W} {c₁ : H.Walk u u} {c₂ : H.Walk v v} (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle) :
    H.Reachable u v := by
  obtain ⟨x₁, hx₁s, hx₁B⟩ := exists_mem_support_mem_of_clique_union_small hcov hA hc₁
  obtain ⟨x₂, hx₂s, hx₂B⟩ := exists_mem_support_mem_of_clique_union_small hcov hA hc₂
  exact (c₁.reachable_of_mem_support c₁.start_mem_support hx₁s).trans
    ((reachable_of_isClique hclB hx₁B hx₂B).trans
      (c₂.reachable_of_mem_support hx₂s c₂.end_mem_support))

private lemma isClique_preimage_induce (G : SimpleGraph V) {S B : Set V} (hB : G.IsClique B) :
    (G.induce S).IsClique (Subtype.val ⁻¹' B) :=
  fun _ hx _ hy hne ↦ hB hx hy (Subtype.coe_ne_coe.2 hne)

/-- If `V = A ∪ B` where `B` is a clique of `G` and `A.encard ≤ 2`, then `G` is not cyclically
separable. -/
theorem not_isCyclicallySeparable_of_clique_union_small {A B : Set V}
    (hcov : A ∪ B = Set.univ) (hclB : G.IsClique B) (hA : A.encard ≤ 2) :
    ¬ G.IsCyclicallySeparable := by
  rintro ⟨S, hS⟩
  obtain ⟨u, v, c₁, c₂, hc₁, hc₂, hnr⟩ := isCyclicVertexCutset_iff_exists_cycles.1 hS
  have hcov' : Subtype.val ⁻¹' A ∪ Subtype.val ⁻¹' B = (Set.univ : Set ↑Sᶜ) := by
    rw [← Set.preimage_union, hcov, Set.preimage_univ]
  have hA' : (Subtype.val ⁻¹' A : Set ↑Sᶜ).encard ≤ 2 :=
    (Set.encard_le_encard_of_injOn (Set.mapsTo_preimage _ _)
      Subtype.val_injective.injOn).trans hA
  exact hnr (reachable_of_cycles_of_clique_union_small hcov'
    (G.isClique_preimage_induce hclB) hA' hc₁ hc₂)

/-- Suppose `V` is partitioned into pairwise disjoint, pairwise anti-complete cliques `P i`. Then
`G` is cyclically separable if and only if at least two distinct parts have extended cardinality at
least `3`. -/
theorem isCyclicallySeparable_iff_of_antiComplete_clique_cover {ι : Type*} {P : ι → Set V}
    (hcover : ⋃ i, P i = Set.univ)
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hcl : ∀ i, G.IsClique (P i))
    (hanti : ∀ i j, i ≠ j → ∀ x ∈ P i, ∀ y ∈ P j, ¬ G.Adj x y) :
    G.IsCyclicallySeparable ↔ ∃ i j : ι, i ≠ j ∧ 3 ≤ (P i).encard ∧ 3 ≤ (P j).encard := by
  refine ⟨fun ⟨S, hS⟩ ↦ ?_, fun ⟨i, j, hij, hi, hj⟩ ↦
    isCyclicallySeparable_of_antiComplete_cliques (hcl i) (hcl j) hi hj (hdisj hij)
      (hanti i j hij)⟩
  obtain ⟨u, v, c₁, c₂, hc₁, hc₂, hnr⟩ := isCyclicVertexCutset_iff_exists_cycles.1 hS
  obtain ⟨i, hui⟩ := Set.mem_iUnion.1 (hcover.symm ▸ Set.mem_univ u.val)
  obtain ⟨j, hvj⟩ := Set.mem_iUnion.1 (hcover.symm ▸ Set.mem_univ v.val)
  have hadj_stay : ∀ {k : ι} {x y : V}, x ∈ P k → G.Adj x y → y ∈ P k := fun {k x y} hx hxy ↦ by
    obtain ⟨m, hym⟩ := Set.mem_iUnion.1 (hcover.symm ▸ Set.mem_univ y)
    by_contra hne
    have hkm : k ≠ m := fun heq ↦ hne (heq ▸ hym)
    exact hanti k m hkm x hx y hym hxy
  have hwalk_stay : ∀ {k : ι} {a b : ↑Sᶜ} (q : (G.induce Sᶜ).Walk a b),
      a.val ∈ P k → ∀ z ∈ q.support, z.val ∈ P k := by
    intro k a b q
    induction q with
    | nil =>
      intro ha z hz
      simp only [Walk.support_nil, List.mem_singleton] at hz
      exact hz ▸ ha
    | @cons x y w hxy _ ih =>
      intro hx z hz
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact hx
      · exact ih (hadj_stay hx hxy) z hz'
  have hsub₁ : Subtype.val '' {z : ↑Sᶜ | z ∈ c₁.support} ⊆ P i := by
    rintro _ ⟨z, hz, rfl⟩
    exact hwalk_stay c₁ hui z hz
  have hsub₂ : Subtype.val '' {z : ↑Sᶜ | z ∈ c₂.support} ⊆ P j := by
    rintro _ ⟨z, hz, rfl⟩
    exact hwalk_stay c₂ hvj z hz
  have hij : i ≠ j := fun heq ↦ by
    subst heq
    exact hnr (reachable_of_isClique (G.isClique_preimage_induce (hcl i)) hui hvj)
  exact ⟨i, j, hij,
    (hc₁.three_le_encard_image_support Subtype.val_injective).trans (Set.encard_le_encard hsub₁),
    (hc₂.three_le_encard_image_support Subtype.val_injective).trans (Set.encard_le_encard hsub₂)⟩

/-- **Four-clique chain obstruction.** If `V = A₁ ∪ A₂ ∪ A₃ ∪ A₄` where `A₁ ∪ A₂`, `A₂ ∪ A₃`, and
`A₃ ∪ A₄` are cliques of `G` and the outer sets satisfy `A₁.encard ≤ 2` and `A₄.encard ≤ 2`, then
`G` is not cyclically separable. -/
theorem not_isCyclicallySeparable_of_four_clique_chain {A₁ A₂ A₃ A₄ : Set V}
    (hcov : A₁ ∪ A₂ ∪ A₃ ∪ A₄ = Set.univ)
    (hcl12 : G.IsClique (A₁ ∪ A₂))
    (hcl23 : G.IsClique (A₂ ∪ A₃))
    (hcl34 : G.IsClique (A₃ ∪ A₄))
    (h1 : A₁.encard ≤ 2) (h4 : A₄.encard ≤ 2) :
    ¬ G.IsCyclicallySeparable := by
  rintro ⟨S, hS⟩
  obtain ⟨u, v, c₁, c₂, hc₁, hc₂, hnr⟩ := isCyclicVertexCutset_iff_exists_cycles.1 hS
  by_cases h2 : ∃ b₂ : ↑Sᶜ, b₂.val ∈ A₂
  · by_cases h3 : ∃ b₃ : ↑Sᶜ, b₃.val ∈ A₃
    · obtain ⟨b₂, hb₂⟩ := h2
      obtain ⟨b₃, hb₃⟩ := h3
      have hb23 : (G.induce Sᶜ).Reachable b₂ b₃ :=
        reachable_of_isClique (G.isClique_preimage_induce hcl23) (Or.inl hb₂) (Or.inr hb₃)
      have hall : ∀ z : ↑Sᶜ, (G.induce Sᶜ).Reachable z b₂ := fun z ↦ by
        have hz : z.val ∈ A₁ ∪ A₂ ∪ A₃ ∪ A₄ := hcov.symm ▸ Set.mem_univ z.val
        rcases hz with ((hz1 | hz2) | hz3) | hz4
        · exact reachable_of_isClique (G.isClique_preimage_induce hcl12) (Or.inl hz1) (Or.inr hb₂)
        · exact reachable_of_isClique (G.isClique_preimage_induce hcl12) (Or.inr hz2) (Or.inr hb₂)
        · exact (reachable_of_isClique (G.isClique_preimage_induce hcl34)
            (Or.inl hz3) (Or.inl hb₃)).trans hb23.symm
        · exact (reachable_of_isClique (G.isClique_preimage_induce hcl34)
            (Or.inr hz4) (Or.inl hb₃)).trans hb23.symm
      exact hnr ((hall u).trans (hall v).symm)
    · push Not at h3
      have hcov' : Subtype.val ⁻¹' A₄ ∪ Subtype.val ⁻¹' (A₁ ∪ A₂) = (Set.univ : Set ↑Sᶜ) := by
        ext z
        simp only [Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true]
        have hz : z.val ∈ A₁ ∪ A₂ ∪ A₃ ∪ A₄ := hcov.symm ▸ Set.mem_univ z.val
        rcases hz with (hz12 | hz3) | hz4
        · exact Or.inr hz12
        · exact (h3 z hz3).elim
        · exact Or.inl hz4
      have h4' : (Subtype.val ⁻¹' A₄ : Set ↑Sᶜ).encard ≤ 2 :=
        (Set.encard_le_encard_of_injOn (Set.mapsTo_preimage _ _)
          Subtype.val_injective.injOn).trans h4
      exact hnr (reachable_of_cycles_of_clique_union_small hcov'
        (G.isClique_preimage_induce hcl12) h4' hc₁ hc₂)
  · push Not at h2
    have hcov' : Subtype.val ⁻¹' A₁ ∪ Subtype.val ⁻¹' (A₃ ∪ A₄) = (Set.univ : Set ↑Sᶜ) := by
      ext z
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true]
      have hz : z.val ∈ A₁ ∪ A₂ ∪ A₃ ∪ A₄ := hcov.symm ▸ Set.mem_univ z.val
      rcases hz with ((hz1 | hz2) | hz3) | hz4
      · exact Or.inl hz1
      · exact (h2 z hz2).elim
      · exact Or.inr (Or.inl hz3)
      · exact Or.inr (Or.inr hz4)
    have h1' : (Subtype.val ⁻¹' A₁ : Set ↑Sᶜ).encard ≤ 2 :=
      (Set.encard_le_encard_of_injOn (Set.mapsTo_preimage _ _)
        Subtype.val_injective.injOn).trans h1
    exact hnr (reachable_of_cycles_of_clique_union_small hcov'
      (G.isClique_preimage_induce hcl34) h1' hc₁ hc₂)

/-! ### 6. Concrete Positive and Negative Benchmarks -/

/-- The `6`-cycle `cycleGraph 6` is not cyclically separable. -/
theorem not_isCyclicallySeparable_cycleGraph_six : ¬ (cycleGraph 6).IsCyclicallySeparable :=
  not_isCyclicallySeparable_of_preconnected_of_encard_le_six preconnected_cycleGraph (by simp)

/-- The `6`-cycle `cycleGraph 6` has cyclic vertex connectivity `⊤`. -/
theorem cyclicVertexConnectivity_cycleGraph_six :
    (cycleGraph 6).cyclicVertexConnectivity = ⊤ :=
  cyclicVertexConnectivity_eq_top_of_not_isCyclicallySeparable
    not_isCyclicallySeparable_cycleGraph_six

/-- Two vertex-disjoint triangles `{0, 1, 2}` and `{3, 4, 5}` on `Fin 6`, witnessing the sharpness
of the minimum-order bound `6 ≤ ENat.card V` for cyclically separable graphs. -/
def twoDisjointTrianglesGraph : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.imp (fun p ↦ ⟨p.2, p.1⟩) (fun p ↦ ⟨p.2, p.1⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem twoDisjointTrianglesGraph_adj {u v : Fin 6} :
    twoDisjointTrianglesGraph.Adj u v ↔
      u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val)) :=
  Iff.rfl

/-- Adjacency in `twoDisjointTrianglesGraph` is decidable. -/
instance instDecidableRelTwoDisjointTrianglesGraphAdj :
    DecidableRel twoDisjointTrianglesGraph.Adj :=
  fun _ _ ↦ decidable_of_iff' _ twoDisjointTrianglesGraph_adj

private lemma isCyclicVertexCutset_twoDisjointTrianglesGraph_empty :
    twoDisjointTrianglesGraph.IsCyclicVertexCutset ∅ := by
  let A : Set (Fin 6) := ({0, 1, 2} : Finset (Fin 6))
  let B : Set (Fin 6) := ({3, 4, 5} : Finset (Fin 6))
  have hclA : twoDisjointTrianglesGraph.IsClique A := by
    intro u hu v hv hne
    simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    refine ⟨hne, Or.inl ⟨?_, ?_⟩⟩ <;> rcases hu with rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl <;> decide
  have hclB : twoDisjointTrianglesGraph.IsClique B := by
    intro u hu v hv hne
    simp only [B, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    refine ⟨hne, Or.inr ⟨?_, ?_⟩⟩ <;> rcases hu with rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl <;> decide
  have hcardA : 3 ≤ A.encard := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    decide
  have hcardB : 3 ≤ B.encard := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    decide
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    simp only [A, B, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hxA hxB
    rcases hxA with rfl | rfl | rfl <;> rcases hxB with h | h | h <;> exact absurd h (by decide)
  have hno : ∀ a ∈ A, ∀ b ∈ B, ¬ twoDisjointTrianglesGraph.Adj a b := by
    intro a ha b hb hadj
    simp only [A, B, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      exact absurd hadj (by decide)
  have hcompl : (A ∪ B)ᶜ = (∅ : Set (Fin 6)) := by
    ext x
    simp only [A, B, Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
      Classical.not_not]
    fin_cases x <;> simp
  rw [← hcompl]
  exact isCyclicVertexCutset_compl_union_of_cliques hclA hclB hcardA hcardB hdisj hno

/-- `twoDisjointTrianglesGraph` on `Fin 6` is cyclically separable. -/
theorem isCyclicallySeparable_twoDisjointTrianglesGraph :
    twoDisjointTrianglesGraph.IsCyclicallySeparable :=
  ⟨∅, isCyclicVertexCutset_twoDisjointTrianglesGraph_empty⟩

/-- `twoDisjointTrianglesGraph` on `Fin 6` has cyclic vertex connectivity `0`. -/
theorem cyclicVertexConnectivity_twoDisjointTrianglesGraph :
    twoDisjointTrianglesGraph.cyclicVertexConnectivity = 0 :=
  le_antisymm
    (isCyclicVertexCutset_twoDisjointTrianglesGraph_empty.cyclicVertexConnectivity_le.trans_eq
      Set.encard_empty)
    bot_le

/-- The **subdivided triangle-barbell graph** on `Fin 7`: two vertex-disjoint triangles `{0, 1, 2}`
and `{4, 5, 6}` joined through the central cut-vertex `3` via edges `{2, 3}` and `{3, 4}`. By
`not_isCyclicallySeparable_of_preconnected_of_encard_le_six`, `7` is the minimum vertex count of a
connected cyclically separable simple graph. -/
def barbellTriangleGraph : SimpleGraph (Fin 7) where
  Adj u v :=
    u ≠ v ∧ ((u.val ≤ 2 ∧ v.val ≤ 2) ∨ (4 ≤ u.val ∧ 4 ≤ v.val) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3))
  symm := ⟨by intro u v h; grind⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem barbellTriangleGraph_adj {u v : Fin 7} :
    barbellTriangleGraph.Adj u v ↔
      u ≠ v ∧ ((u.val ≤ 2 ∧ v.val ≤ 2) ∨ (4 ≤ u.val ∧ 4 ≤ v.val) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)) :=
  Iff.rfl

/-- Adjacency in `barbellTriangleGraph` is decidable. -/
instance instDecidableRelBarbellTriangleGraphAdj : DecidableRel barbellTriangleGraph.Adj :=
  fun _ _ ↦ decidable_of_iff' _ barbellTriangleGraph_adj

private lemma isCyclicVertexCutset_barbellTriangleGraph_singleton_three :
    barbellTriangleGraph.IsCyclicVertexCutset {3} := by
  let A : Set (Fin 7) := ({0, 1, 2} : Finset (Fin 7))
  let B : Set (Fin 7) := ({4, 5, 6} : Finset (Fin 7))
  have hclA : barbellTriangleGraph.IsClique A := by
    intro u hu v hv hne
    simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    refine ⟨hne, Or.inl ⟨?_, ?_⟩⟩ <;> rcases hu with rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl <;> decide
  have hclB : barbellTriangleGraph.IsClique B := by
    intro u hu v hv hne
    simp only [B, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    refine ⟨hne, Or.inr (Or.inl ⟨?_, ?_⟩)⟩ <;> rcases hu with rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl <;> decide
  have hcardA : 3 ≤ A.encard := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    decide
  have hcardB : 3 ≤ B.encard := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    decide
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    simp only [A, B, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hxA hxB
    rcases hxA with rfl | rfl | rfl <;> rcases hxB with h | h | h <;> exact absurd h (by decide)
  have hno : ∀ a ∈ A, ∀ b ∈ B, ¬ barbellTriangleGraph.Adj a b := by
    intro a ha b hb hadj
    simp only [A, B, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      exact absurd hadj (by decide)
  have hcompl : (A ∪ B)ᶜ = ({3} : Set (Fin 7)) := by
    ext x
    simp only [A, B, Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  rw [← hcompl]
  exact isCyclicVertexCutset_compl_union_of_cliques hclA hclB hcardA hcardB hdisj hno

private lemma preconnected_barbellTriangleGraph : barbellTriangleGraph.Preconnected := by
  have h01 : barbellTriangleGraph.Adj 0 1 := by decide
  have h12 : barbellTriangleGraph.Adj 1 2 := by decide
  have h23 : barbellTriangleGraph.Adj 2 3 := by decide
  have h34 : barbellTriangleGraph.Adj 3 4 := by decide
  have h45 : barbellTriangleGraph.Adj 4 5 := by decide
  have h56 : barbellTriangleGraph.Adj 5 6 := by decide
  let w : barbellTriangleGraph.Walk 0 6 :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 (Walk.cons h45
      (Walk.cons h56 Walk.nil)))))
  have hmem : ∀ x : Fin 7, x ∈ w.support := by
    intro x
    fin_cases x <;> simp [w]
  exact fun u v ↦ w.reachable_of_mem_support (hmem u) (hmem v)

/-- `barbellTriangleGraph` is cyclically separable. -/
theorem isCyclicallySeparable_barbellTriangleGraph :
    barbellTriangleGraph.IsCyclicallySeparable :=
  ⟨{3}, isCyclicVertexCutset_barbellTriangleGraph_singleton_three⟩

/-- `barbellTriangleGraph` has cyclic vertex connectivity equal to `1`. -/
theorem cyclicVertexConnectivity_barbellTriangleGraph :
    barbellTriangleGraph.cyclicVertexConnectivity = 1 :=
  le_antisymm
    (isCyclicVertexCutset_barbellTriangleGraph_singleton_three.cyclicVertexConnectivity_le.trans_eq
      (Set.encard_singleton 3))
    preconnected_barbellTriangleGraph.one_le_cyclicVertexConnectivity

end SimpleGraph
