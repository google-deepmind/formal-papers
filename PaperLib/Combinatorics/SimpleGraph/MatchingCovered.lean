/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.Matching.Basic

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Set.Card
import TauCeti.Combinatorics.Graph.Simple
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Matching Covered Simple Graphs and Multigraphs

This module establishes the foundations of perfect matching edge sets and matching covered graphs on
canonical Mathlib `SimpleGraph` and `Graph` (multigraph) carriers.

## Main declarations

* **Perfect matching edge sets**: `SimpleGraph.IsPerfectMatchingSet`,
  `SimpleGraph.isPerfectMatchingSet_def`, `SimpleGraph.isPerfectMatchingSet_iff`,
  `SimpleGraph.IsMatchingSet.eq_of_mem_of_mem`, `SimpleGraph.IsMatchingSet.existsUnique_of_mem`,
  `SimpleGraph.Subgraph.isPerfectMatching_iff_isPerfectMatchingSet`,
  `SimpleGraph.isPerfectMatchingSet_iff_exists_subgraph`,
  `SimpleGraph.Iso.isPerfectMatchingSet_image_iff`.
* **Matching covered multigraphs**: `Graph.IsMatchingCovered`, `Graph.isMatchingCovered_def`,
  `Graph.isMatchingCovered_iff`, `Graph.IsMatchingCovered.connected`,
  `Graph.IsMatchingCovered.edgeSet_nonempty`, `Graph.IsMatchingCovered.exists_isPerfectMatching`.
* **Matching covered simple graphs**: `SimpleGraph.IsMatchingCovered`,
  `SimpleGraph.isMatchingCovered_def`, `SimpleGraph.isMatchingCovered_iff`,
  `SimpleGraph.IsMatchingCovered.connected`, `SimpleGraph.IsMatchingCovered.edgeSet_nonempty`,
  `SimpleGraph.IsMatchingCovered.exists_isPerfectMatching_of_mem`,
  `SimpleGraph.IsMatchingCovered.exists_isPerfectMatching`,
  `SimpleGraph.IsMatchingCovered.even_card`, `SimpleGraph.IsMatchingCovered.two_le_card`,
  `SimpleGraph.IsMatchingCovered.one_le_degree`,
  `SimpleGraph.IsMatchingCovered.bipartite_union_eq_univ`,
  `SimpleGraph.Iso.isMatchingCovered_iff`, `SimpleGraph.isMatchingCovered_ofSimpleGraph_iff`.
* **Witnesses**: `SimpleGraph.isMatchingCovered_cycleGraph_four`,
  `SimpleGraph.not_isMatchingCovered_pathGraph_four`.

## References

* Koustav De, *A Tight Lower Bound on Cubic Vertices and Upper Bounds on Thin and Non-thin edges
  in Planar Braces*, arXiv:2510.25188 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set Function
open scoped Graph

universe u v

namespace SimpleGraph

section PerfectMatchingSets

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A set of edges `M : Set (Sym2 V)` is a **perfect matching set** of `G` if `M` is a matching
set in `G` and every vertex of `G` is incident to an edge in `M`. -/
def IsPerfectMatchingSet (G : SimpleGraph V) (M : Set (Sym2 V)) : Prop :=
  G.IsMatchingSet M ∧ ∀ v : V, ∃ e ∈ M, v ∈ e

/-- Unfolding characterization of `SimpleGraph.IsPerfectMatchingSet`. -/
theorem isPerfectMatchingSet_def (G : SimpleGraph V) (M : Set (Sym2 V)) :
    G.IsPerfectMatchingSet M ↔ G.IsMatchingSet M ∧ ∀ v : V, ∃ e ∈ M, v ∈ e :=
  Iff.rfl

@[simp, grind =]
theorem isPerfectMatchingSet_iff {G : SimpleGraph V} {M : Set (Sym2 V)} :
    G.IsPerfectMatchingSet M ↔ G.IsMatchingSet M ∧ ∀ v : V, ∃ e ∈ M, v ∈ e :=
  Iff.rfl

/-- Every perfect matching set is a matching set. -/
theorem IsPerfectMatchingSet.isMatchingSet {M : Set (Sym2 V)} (hM : G.IsPerfectMatchingSet M) :
    G.IsMatchingSet M :=
  hM.1

/-- Two edges in a matching set sharing a common vertex must coincide. -/
theorem IsMatchingSet.eq_of_mem_of_mem {M : Set (Sym2 V)} (hM : G.IsMatchingSet M)
    {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ M) (he₂ : e₂ ∈ M) {v : V} (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) :
    e₁ = e₂ := by
  by_contra hne
  exact Set.disjoint_left.mp (hM.2 he₁ he₂ hne) hv₁ hv₂

/-- Each vertex covered by a matching set `M` lies on a unique edge of `M`. -/
theorem IsMatchingSet.existsUnique_of_mem {M : Set (Sym2 V)} (hM : G.IsMatchingSet M)
    {v : V} (h : ∃ e ∈ M, v ∈ e) : ∃! e, e ∈ M ∧ v ∈ e := by
  obtain ⟨e, heM, hve⟩ := h
  exact ⟨e, ⟨heM, hve⟩, fun f ⟨hfM, hvf⟩ ↦ hM.eq_of_mem_of_mem hfM heM hvf hve⟩

private lemma adj_of_mem_sym2 {M : G.Subgraph} {v a b : V} (hv : v ∈ s(a, b)) (he : M.Adj a b) :
    ∃ z, M.Adj v z ∧ s(a, b) = s(v, z) := by
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact ⟨b, he, rfl⟩
  · exact ⟨a, he.symm, Sym2.eq_swap⟩

/-- A spanning subgraph `M : G.Subgraph` is a matching if and only if `M.verts = univ` and
`M.edgeSet` is a perfect matching set in `G`. -/
theorem Subgraph.isPerfectMatching_iff_isPerfectMatchingSet {M : G.Subgraph} :
    M.IsPerfectMatching ↔ M.verts = Set.univ ∧ G.IsPerfectMatchingSet M.edgeSet := by
  rw [Subgraph.isPerfectMatching_iff]
  constructor
  · intro h
    have hverts : M.verts = Set.univ := Set.eq_univ_iff_forall.mpr fun v ↦
      let ⟨w, hw, _⟩ := h v; M.edge_vert hw
    refine ⟨hverts, ⟨M.edgeSet_subset, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩, fun v ↦ ?_⟩
    · dsimp only
      rw [Set.disjoint_left]
      intro v hv₁ hv₂
      induction e₁ using Sym2.ind with
      | _ a b =>
        induction e₂ using Sym2.ind with
        | _ c d =>
          have he₁' : M.Adj a b := Subgraph.mem_edgeSet.mp he₁
          have he₂' : M.Adj c d := Subgraph.mem_edgeSet.mp he₂
          obtain ⟨w₁, hw₁, huniq₁⟩ := h v
          obtain ⟨z₁, hz₁, heq₁⟩ := adj_of_mem_sym2 hv₁ he₁'
          obtain ⟨z₂, hz₂, heq₂⟩ := adj_of_mem_sym2 hv₂ he₂'
          have hz_eq : z₁ = z₂ := (huniq₁ z₁ hz₁).trans (huniq₁ z₂ hz₂).symm
          exact hne (heq₁.trans (hz_eq ▸ heq₂.symm))
    · obtain ⟨w, hw, _⟩ := h v
      exact ⟨s(v, w), hw, Sym2.mem_mk_left v w⟩
  · rintro ⟨_, ⟨_, hdisj⟩, hcov⟩ v
    obtain ⟨e, heM, hve⟩ := hcov v
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : M.Adj a b := Subgraph.mem_edgeSet.mp heM
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · refine ⟨b, hadj, fun w hw ↦ ?_⟩
        by_contra hwb
        have hne : s(v, w) ≠ s(v, b) := by
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨_, h1⟩ | ⟨rfl, _⟩
          · exact hwb h1
          · exact hadj.ne rfl
        have hdis : Disjoint (s(v, w) : Set V) (s(v, b) : Set V) := hdisj hw heM hne
        exact Set.disjoint_left.mp hdis (Sym2.mem_mk_left v w) (Sym2.mem_mk_left v b)
      · refine ⟨a, hadj.symm, fun w hw ↦ ?_⟩
        by_contra hwa
        have hne : s(v, w) ≠ s(a, v) := by
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨hva, _⟩ | ⟨_, h2⟩
          · exact hadj.ne hva.symm
          · exact hwa h2
        have hdis : Disjoint (s(v, w) : Set V) (s(a, v) : Set V) := hdisj hw heM hne
        exact Set.disjoint_left.mp hdis (Sym2.mem_mk_left v w) (Sym2.mem_mk_right a v)

/-- A set `M : Set (Sym2 V)` is a perfect matching set of `G` if and only if it is the edge set
of some perfect matching subgraph of `G`. -/
theorem isPerfectMatchingSet_iff_exists_subgraph {M : Set (Sym2 V)} :
    G.IsPerfectMatchingSet M ↔ ∃ N : G.Subgraph, N.IsPerfectMatching ∧ N.edgeSet = M := by
  constructor
  · intro hM
    let N : G.Subgraph :=
      { verts := Set.univ
        Adj := fun u v ↦ s(u, v) ∈ M
        adj_sub := fun h ↦ G.mem_edgeSet.mp (hM.1.1 h)
        edge_vert := fun _ ↦ trivial
        symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩ }
    have hNe : N.edgeSet = M := by
      ext e
      induction e using Sym2.ind with
      | _ u v => simp [N]
    refine ⟨N, Subgraph.isPerfectMatching_iff_isPerfectMatchingSet.mpr ⟨rfl, hNe ▸ hM⟩, hNe⟩
  · rintro ⟨N, hN, rfl⟩
    exact (Subgraph.isPerfectMatching_iff_isPerfectMatchingSet.mp hN).2

/-- Graph isomorphisms preserve perfect matching sets. -/
theorem Iso.isPerfectMatchingSet_image_iff (e : G ≃g H) (M : Set (Sym2 V)) :
    H.IsPerfectMatchingSet (Sym2.map e '' M) ↔ G.IsPerfectMatchingSet M := by
  refine ⟨fun ⟨hmatch, hcov⟩ ↦ ⟨(e.isMatchingSet_image_iff M).mp hmatch, fun v ↦ ?_⟩,
    fun ⟨hmatch, hcov⟩ ↦ ⟨(e.isMatchingSet_image_iff M).mpr hmatch, fun w ↦ ?_⟩⟩
  · obtain ⟨f, ⟨x, hxM, rfl⟩, hvf⟩ := hcov (e v)
    refine ⟨x, hxM, ?_⟩
    induction x using Sym2.ind with
    | _ a b =>
      simp only [Sym2.map_mk, Sym2.mem_iff] at hvf ⊢
      rcases hvf with h | h
      · exact Or.inl (e.injective h)
      · exact Or.inr (e.injective h)
  · obtain ⟨x, hxM, hwx⟩ := hcov (e.symm w)
    refine ⟨Sym2.map e x, ⟨x, hxM, rfl⟩, ?_⟩
    induction x using Sym2.ind with
    | _ a b =>
      simp only [Sym2.map_mk, Sym2.mem_iff] at hwx ⊢
      rcases hwx with h | h
      · exact Or.inl (by rw [← h, e.apply_symm_apply])
      · exact Or.inr (by rw [← h, e.apply_symm_apply])

end PerfectMatchingSets

end SimpleGraph

namespace Graph

section MatchingCovered

variable {α : Type u} {β : Type v}

/-- A multigraph `G : Graph α β` is **matching covered** if it is connected, has at least one
edge, and every actual edge belongs to a perfect matching of `G`. -/
def IsMatchingCovered (G : Graph α β) : Prop :=
  G.Connected ∧ E(G).Nonempty ∧ ∀ e : E(G), ∃ M : Set E(G), G.IsPerfectMatching M ∧ e ∈ M

/-- Unfolding characterization of `Graph.IsMatchingCovered`. -/
theorem isMatchingCovered_def (G : Graph α β) :
    G.IsMatchingCovered ↔
      G.Connected ∧ E(G).Nonempty ∧ ∀ e : E(G), ∃ M : Set E(G), G.IsPerfectMatching M ∧ e ∈ M :=
  Iff.rfl

@[simp]
theorem isMatchingCovered_iff {G : Graph α β} :
    G.IsMatchingCovered ↔
      G.Connected ∧ E(G).Nonempty ∧ ∀ e : E(G), ∃ M : Set E(G), G.IsPerfectMatching M ∧ e ∈ M :=
  Iff.rfl

/-- A matching covered multigraph is connected. -/
theorem IsMatchingCovered.connected {G : Graph α β} (hG : G.IsMatchingCovered) : G.Connected :=
  hG.1

/-- A matching covered multigraph has a nonempty edge set. -/
theorem IsMatchingCovered.edgeSet_nonempty {G : Graph α β} (hG : G.IsMatchingCovered) :
    E(G).Nonempty :=
  hG.2.1

/-- Every actual edge of a matching covered multigraph lies in a perfect matching. -/
theorem IsMatchingCovered.exists_isPerfectMatching {G : Graph α β} (hG : G.IsMatchingCovered)
    (e : E(G)) : ∃ M : Set E(G), G.IsPerfectMatching M ∧ e ∈ M :=
  hG.2.2 e

end MatchingCovered

end Graph

namespace SimpleGraph

section MatchingCovered

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G` is **matching covered** if it is connected, has at least one edge, and
every edge belongs to some perfect matching of `G`. -/
def IsMatchingCovered (G : SimpleGraph V) : Prop :=
  G.Connected ∧ G.edgeSet.Nonempty ∧
    ∀ e ∈ G.edgeSet, ∃ M : G.Subgraph, M.IsPerfectMatching ∧ e ∈ M.edgeSet

/-- Unfolding characterization of `SimpleGraph.IsMatchingCovered`. -/
theorem isMatchingCovered_def (G : SimpleGraph V) :
    G.IsMatchingCovered ↔
      G.Connected ∧ G.edgeSet.Nonempty ∧
        ∀ e ∈ G.edgeSet, ∃ M : G.Subgraph, M.IsPerfectMatching ∧ e ∈ M.edgeSet :=
  Iff.rfl

@[simp]
theorem isMatchingCovered_iff {G : SimpleGraph V} :
    G.IsMatchingCovered ↔
      G.Connected ∧ G.edgeSet.Nonempty ∧
        ∀ e ∈ G.edgeSet, ∃ M : G.Subgraph, M.IsPerfectMatching ∧ e ∈ M.edgeSet :=
  Iff.rfl

/-- A matching covered simple graph is connected. -/
theorem IsMatchingCovered.connected (hG : G.IsMatchingCovered) : G.Connected :=
  hG.1

/-- A matching covered simple graph has a nonempty edge set. -/
theorem IsMatchingCovered.edgeSet_nonempty (hG : G.IsMatchingCovered) : G.edgeSet.Nonempty :=
  hG.2.1

/-- Every edge of a matching covered simple graph belongs to a perfect matching. -/
theorem IsMatchingCovered.exists_isPerfectMatching_of_mem (hG : G.IsMatchingCovered)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ e ∈ M.edgeSet :=
  hG.2.2 e he

/-- A matching covered simple graph admits at least one perfect matching. -/
theorem IsMatchingCovered.exists_isPerfectMatching (hG : G.IsMatchingCovered) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  obtain ⟨e, he⟩ := hG.edgeSet_nonempty
  obtain ⟨M, hM, _⟩ := hG.exists_isPerfectMatching_of_mem he
  exact ⟨M, hM⟩

/-- A finite matching covered graph has an even number of vertices. -/
theorem IsMatchingCovered.even_card [Finite V] (hG : G.IsMatchingCovered) : Even (Nat.card V) := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨M, hM⟩ := hG.exists_isPerfectMatching
  simpa [Nat.card_eq_fintype_card] using hM.even_card

/-- A finite matching covered graph has at least two vertices. -/
theorem IsMatchingCovered.two_le_card [Finite V] (hG : G.IsMatchingCovered) : 2 ≤ Nat.card V := by
  obtain ⟨e, he⟩ := hG.edgeSet_nonempty
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := (G.mem_edgeSet.mp he).ne
    have hfin : 2 ≤ ({u, v} : Set V).ncard := by
      rw [Set.ncard_pair huv]
    exact hfin.trans (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ |>.trans_eq
      (Set.ncard_univ V))

/-- Every vertex in a matching covered simple graph has at least one neighbor. -/
theorem IsMatchingCovered.one_le_degree [G.LocallyFinite] (hG : G.IsMatchingCovered) (v : V) :
    1 ≤ G.degree v := by
  obtain ⟨M, hM⟩ := hG.exists_isPerfectMatching
  obtain ⟨w, hw, _⟩ := (Subgraph.isPerfectMatching_iff.mp hM) v
  exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr (M.adj_sub hw)⟩

/-- In a matching covered graph with a bipartition `(A, B)`, the two parts cover all vertices. -/
theorem IsMatchingCovered.bipartite_union_eq_univ (hG : G.IsMatchingCovered)
    {A B : Set V} (hbip : G.IsBipartiteWith A B) : A ∪ B = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
  obtain ⟨M, hM⟩ := hG.exists_isPerfectMatching
  obtain ⟨w, hw, _⟩ := (Subgraph.isPerfectMatching_iff.mp hM) v
  exact isBipartiteWith_support_subset hbip ⟨w, M.adj_sub hw⟩

private lemma iso_isMatchingCovered_imp {A B : Type*} {GA : SimpleGraph A} {GB : SimpleGraph B}
    (φ : GA ≃g GB) (hGA : GA.IsMatchingCovered) : GB.IsMatchingCovered := by
  let _ : Nonempty B := ⟨φ hGA.connected.nonempty.some⟩
  refine ⟨⟨fun x y ↦ ?_⟩, ?_, ?_⟩
  · obtain ⟨w⟩ := hGA.connected.preconnected (φ.symm x) (φ.symm y)
    exact ⟨(w.map φ.toHom).copy (φ.apply_symm_apply x) (φ.apply_symm_apply y)⟩
  · obtain ⟨ed, hed⟩ := hGA.edgeSet_nonempty
    exact ⟨Sym2.map φ ed, φ.map_mem_edgeSet_iff.mpr hed⟩
  · intro ed hed
    have hed' : Sym2.map φ.symm ed ∈ GA.edgeSet := φ.symm.map_mem_edgeSet_iff.mpr hed
    obtain ⟨M, hM, heM⟩ := hGA.exists_isPerfectMatching_of_mem hed'
    have hMset := (Subgraph.isPerfectMatching_iff_isPerfectMatchingSet.mp hM).2
    have hMimg : GB.IsPerfectMatchingSet (Sym2.map φ '' M.edgeSet) :=
      (φ.isPerfectMatchingSet_image_iff M.edgeSet).mpr hMset
    obtain ⟨N, hN, hNeq⟩ := isPerfectMatchingSet_iff_exists_subgraph.mp hMimg
    refine ⟨N, hN, ?_⟩
    rw [hNeq]
    refine ⟨Sym2.map φ.symm ed, heM, ?_⟩
    simp [Sym2.map_map, φ.apply_symm_apply]

/-- Isomorphisms preserve matching coveredness. -/
theorem Iso.isMatchingCovered_iff (e : G ≃g H) :
    G.IsMatchingCovered ↔ H.IsMatchingCovered :=
  ⟨iso_isMatchingCovered_imp e, iso_isMatchingCovered_imp e.symm⟩

/-- `Graph.ofSimpleGraph G` is matching covered if and only if `G` is matching covered. -/
theorem isMatchingCovered_ofSimpleGraph_iff (G : SimpleGraph V) :
    (Graph.ofSimpleGraph G).IsMatchingCovered ↔ G.IsMatchingCovered := by
  have hconn : (Graph.ofSimpleGraph G).Connected ↔ G.Connected := by
    rw [← Graph.componentCount_eq_one_iff, Graph.componentCount_ofSimpleGraph,
      connected_iff_exists_forall_reachable]
    constructor
    · intro h
      have _ : Finite G.ConnectedComponent := Nat.finite_of_card_ne_zero (by omega)
      have hne : Nonempty G.ConnectedComponent := by
        by_contra hempty
        have _ : IsEmpty G.ConnectedComponent := not_nonempty_iff.mp hempty
        rw [Nat.card_of_isEmpty] at h
        omega
      obtain ⟨c₀⟩ := hne
      obtain ⟨v₀⟩ := c₀.nonempty_supp
      refine ⟨v₀, fun w ↦ ?_⟩
      have hsub : Subsingleton G.ConnectedComponent :=
        Finite.card_le_one_iff_subsingleton.mp (by rw [h])
      exact ConnectedComponent.exact (Subsingleton.elim _ _)
    · rintro ⟨v₀, hreach⟩
      have hsub : Subsingleton G.ConnectedComponent := ⟨fun a b ↦ by
        obtain ⟨x, rfl⟩ := a.exists_rep
        obtain ⟨y, rfl⟩ := b.exists_rep
        exact ConnectedComponent.eq.mpr ((hreach x).symm.trans (hreach y))⟩
      have hne : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk v₀⟩
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨hsub, hne⟩
  have hedge : E(Graph.ofSimpleGraph G).Nonempty ↔ G.edgeSet.Nonempty := by
    simp [Graph.edgeSet_ofSimpleGraph]
  have hmatch_iff : ∀ M : Set E(Graph.ofSimpleGraph G),
      (Graph.ofSimpleGraph G).IsPerfectMatching M ↔
        G.IsPerfectMatchingSet (Subtype.val '' M) := by
    intro M
    rw [Graph.isPerfectMatching_def, Graph.isMatching_def]
    constructor
    · rintro ⟨⟨hnoLoop, hdisj⟩, hcov⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rintro _ ⟨e, _, rfl⟩
        simpa using e.property
      · rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne
        rw [Set.disjoint_left]
        intro v hv₁ hv₂
        have hinc_of : ∀ (e : E(Graph.ofSimpleGraph G)), v ∈ e.val →
            (Graph.ofSimpleGraph G).Inc e.val v := by
          intro e hv
          have heG : e.val ∈ G.edgeSet := by simpa [Graph.edgeSet_ofSimpleGraph] using e.property
          induction h : e.val using Sym2.ind with
          | _ a b =>
            have heG' : s(a, b) ∈ G.edgeSet := h ▸ heG
            rw [h] at hv
            rcases Sym2.mem_iff.mp hv with rfl | rfl
            · refine ⟨b, ?_⟩
              rw [Graph.ofSimpleGraph_isLink]
              exact ⟨rfl, heG'⟩
            · refine ⟨a, ?_⟩
              rw [Graph.ofSimpleGraph_isLink]
              exact ⟨Sym2.eq_swap, heG'⟩
        exact hdisj e₁ he₁ e₂ he₂ (fun h ↦ hne (congrArg Subtype.val h)) v
          ⟨hinc_of e₁ hv₁, hinc_of e₂ hv₂⟩
      · intro v
        obtain ⟨e, heM, hv⟩ := hcov ⟨v, by simp⟩
        refine ⟨e.val, ⟨e, heM, rfl⟩, ?_⟩
        obtain ⟨w, hw⟩ := hv
        rw [Graph.ofSimpleGraph_isLink] at hw
        have heq : s(v, w) = e.val := hw.1.symm
        rw [← heq]
        exact Sym2.mem_mk_left v w
    · intro hM
      refine ⟨⟨fun e _ v hv ↦ ?_, fun e₁ he₁ e₂ he₂ hne v ⟨hv₁, hv₂⟩ ↦ ?_⟩, ?_⟩
      · rw [Graph.isLink_self_iff.symm, Graph.ofSimpleGraph_isLink] at hv
        exact (G.not_isDiag_of_mem_edgeSet hv.2) (hv.1 ▸ Sym2.mk_isDiag_iff.mpr rfl)
      · have hne' : e₁.val ≠ e₂.val := fun h ↦ hne (Subtype.ext h)
        have hdis : Disjoint (e₁.val : Set V) (e₂.val : Set V) :=
          hM.1.2 ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, rfl⟩ hne'
        obtain ⟨w₁, hw₁⟩ := hv₁
        obtain ⟨w₂, hw₂⟩ := hv₂
        rw [Graph.ofSimpleGraph_isLink] at hw₁ hw₂
        exact Set.disjoint_left.mp hdis
          (hw₁.1 ▸ Sym2.mem_mk_left v w₁) (hw₂.1 ▸ Sym2.mem_mk_left v w₂)
      · intro ⟨v, _⟩
        obtain ⟨e, heM, hve⟩ := hM.2 v
        obtain ⟨e', he'M, rfl⟩ := heM
        refine ⟨e', he'M, ?_⟩
        have heG : e'.val ∈ G.edgeSet := by simpa [Graph.edgeSet_ofSimpleGraph] using e'.property
        induction h : e'.val using Sym2.ind with
        | _ a b =>
          have heG' : s(a, b) ∈ G.edgeSet := h ▸ heG
          rw [h] at hve
          rcases Sym2.mem_iff.mp hve with rfl | rfl
          · refine ⟨b, ?_⟩
            rw [Graph.ofSimpleGraph_isLink]
            exact ⟨rfl, heG'⟩
          · refine ⟨a, ?_⟩
            rw [Graph.ofSimpleGraph_isLink]
            exact ⟨Sym2.eq_swap, heG'⟩
  rw [Graph.isMatchingCovered_iff, SimpleGraph.isMatchingCovered_iff, hconn, hedge]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h e he ↦ ?_, fun h e ↦ ?_⟩
  · have heE : e ∈ E(Graph.ofSimpleGraph G) := by rwa [Graph.edgeSet_ofSimpleGraph]
    obtain ⟨M, hM, heM⟩ := h ⟨e, heE⟩
    obtain ⟨N, hN, hNeq⟩ := isPerfectMatchingSet_iff_exists_subgraph.mp ((hmatch_iff M).mp hM)
    exact ⟨N, hN, hNeq ▸ ⟨⟨e, heE⟩, heM, rfl⟩⟩
  · have heG : e.val ∈ G.edgeSet := by
      simpa [Graph.edgeSet_ofSimpleGraph] using e.property
    obtain ⟨N, hN, heN⟩ := h e.val heG
    let M : Set E(Graph.ofSimpleGraph G) := {f | f.val ∈ N.edgeSet}
    have hMimg : Subtype.val '' M = N.edgeSet := by
      ext f
      refine ⟨fun ⟨g, hg, hgf⟩ ↦ hgf ▸ hg, fun hf ↦ ?_⟩
      have hfE : f ∈ E(Graph.ofSimpleGraph G) := by
        rw [Graph.edgeSet_ofSimpleGraph]
        exact N.edgeSet_subset hf
      exact ⟨⟨f, hfE⟩, hf, rfl⟩
    refine ⟨M, (hmatch_iff M).mpr ?_, heN⟩
    rw [hMimg]
    exact (Subgraph.isPerfectMatching_iff_isPerfectMatchingSet.mp hN).2

end MatchingCovered

section Witnesses

private def cycleFourSubgraph (off : Bool) : (cycleGraph 4).Subgraph where
  verts := Set.univ
  Adj u v := if off then
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3)
    else (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  adj_sub := by
    intro u v h
    cases off <;> fin_cases u <;> fin_cases v <;> simp at h <;> decide
  edge_vert := fun _ ↦ trivial
  symm := ⟨fun u v h ↦ by
    cases off <;> fin_cases u <;> fin_cases v <;> simp at h ⊢⟩

private lemma cycleFourSubgraph_isPerfectMatching (b : Bool) :
    (cycleFourSubgraph b).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro v
  cases b <;> fin_cases v
  · exact ⟨1, by simp [cycleFourSubgraph],
      fun w hw ↦ by fin_cases w <;> simp_all [cycleFourSubgraph]⟩
  · exact ⟨0, by simp [cycleFourSubgraph],
      fun w hw ↦ by fin_cases w <;> simp_all [cycleFourSubgraph]⟩
  · exact ⟨3, by simp [cycleFourSubgraph],
      fun w hw ↦ by fin_cases w <;> simp_all [cycleFourSubgraph]⟩
  · exact ⟨2, by simp [cycleFourSubgraph],
      fun w hw ↦ by fin_cases w <;> simp_all [cycleFourSubgraph]⟩
  · exact ⟨3, by simp [cycleFourSubgraph],
      fun w hw ↦ by fin_cases w <;> simp_all [cycleFourSubgraph]⟩
  · exact ⟨2, by simp [cycleFourSubgraph],
      fun w hw ↦ by fin_cases w <;> simp_all [cycleFourSubgraph]⟩
  · exact ⟨1, by simp [cycleFourSubgraph],
      fun w hw ↦ by fin_cases w <;> simp_all [cycleFourSubgraph]⟩
  · exact ⟨0, by simp [cycleFourSubgraph],
      fun w hw ↦ by fin_cases w <;> simp_all [cycleFourSubgraph]⟩

private lemma cycleFourSubgraph_covers (u v : Fin 4) (hadj : (cycleGraph 4).Adj u v) :
    (cycleFourSubgraph false).Adj u v ∨ (cycleFourSubgraph true).Adj u v := by
  fin_cases u <;> fin_cases v
  all_goals first
    | exact False.elim (by revert hadj; decide)
    | simp [cycleFourSubgraph]

/-- **Positive matching-covered witness**: the 4-cycle `cycleGraph 4` is matching covered. -/
theorem isMatchingCovered_cycleGraph_four : (cycleGraph 4).IsMatchingCovered := by
  have h0 : ∀ v : Fin 4, (cycleGraph 4).Reachable 0 v := by
    intro v
    fin_cases v
    · exact .refl 0
    · exact ⟨.cons (by decide) .nil⟩
    · exact ⟨.cons (u := 0) (v := 1) (by decide) (.cons (by decide) .nil)⟩
    · exact ⟨.cons (by decide) .nil⟩
  have hconn : (cycleGraph 4).Connected := by
    let _ : Nonempty (Fin 4) := ⟨0⟩
    exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩
  refine ⟨hconn, ⟨s(0, 1), by decide⟩, fun e he ↦ ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    rcases cycleFourSubgraph_covers u v ((cycleGraph 4).mem_edgeSet.mp he) with h | h
    · exact ⟨cycleFourSubgraph false, cycleFourSubgraph_isPerfectMatching false, h⟩
    · exact ⟨cycleFourSubgraph true, cycleFourSubgraph_isPerfectMatching true, h⟩

/-- **Negative matching-covered witness**: the path of length three `pathGraph 4` is not
matching covered because its middle edge `s(1, 2)` belongs to no perfect matching. -/
theorem not_isMatchingCovered_pathGraph_four : ¬ (pathGraph 4).IsMatchingCovered := by
  intro hMC
  obtain ⟨M, hM, heM⟩ := hMC.exists_isPerfectMatching_of_mem (by decide : s((1 : Fin 4), 2) ∈ _)
  obtain ⟨w, hw0, _⟩ := (Subgraph.isPerfectMatching_iff.mp hM) 0
  have hadj0 : (pathGraph 4).Adj 0 w := M.adj_sub hw0
  have hw1 : w = 1 := by fin_cases w <;> simp_all [pathGraph_adj]
  subst hw1
  obtain ⟨u, _, huniq⟩ := (Subgraph.isPerfectMatching_iff.mp hM) 1
  have : (0 : Fin 4) = 2 := (huniq 0 hw0.symm).trans (huniq 2 heM).symm
  cases this

end Witnesses

end SimpleGraph
