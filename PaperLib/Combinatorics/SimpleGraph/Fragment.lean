/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.GraphTransport
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Tactic.FinCases

/-!
# Vertex Cutsets, Fragments, Ends, and Clique Completions

Reusable Layer-3 simple-graph infrastructure for Mader's fragment theory of `k`-vertex-connected
graphs: external-neighborhood structural lemmas (building on `SimpleGraph.externalNeighborSet`),
clique completions along vertex subsets, vertex cutsets, semifragments, minimum-order fragments,
inclusion-minimal ends, induced-subgraph isomorphism lemmas, and five foundational connectivity
preservation theorems.

## Main declarations

* External-neighborhood structural lemmas (extending `SimpleGraph.externalNeighborSet`):
  `SimpleGraph.externalNeighborSet_singleton`, `SimpleGraph.externalNeighborSet_mono_graph`,
  `SimpleGraph.externalNeighborSet_union_subset`, `SimpleGraph.externalNeighborSet_subset_compl`,
  `SimpleGraph.externalNeighborSet_eq_biUnion_sdiff`,
  `SimpleGraph.externalNeighborSet_induce_compl`, `SimpleGraph.Iso.externalNeighborSet_image`.
* Clique completions: `SimpleGraph.cliqueComplete`, `SimpleGraph.cliqueComplete_adj`,
  `SimpleGraph.le_cliqueComplete`, `SimpleGraph.cliqueComplete_empty`,
  `SimpleGraph.cliqueComplete_isClique`, `SimpleGraph.cliqueComplete_adj_of_notMem`,
  `SimpleGraph.neighborSet_cliqueComplete_of_notMem`,
  `SimpleGraph.induce_cliqueComplete_of_disjoint`, `SimpleGraph.cliqueComplete_induce_compl`,
  `SimpleGraph.IsVertexConnected.cliqueComplete`, `SimpleGraph.cliqueCompleteIso`.
* Induced-subgraph isomorphisms: `SimpleGraph.induceInduceIso`,
  `SimpleGraph.induceComplInduceComplIso`, `SimpleGraph.induceEqIso`.
* Vertex cutsets: `SimpleGraph.IsVertexCut`, `SimpleGraph.isVertexCut_def`,
  `SimpleGraph.isVertexCut_iff_not_preconnected_or_subsingleton`, `SimpleGraph.Iso.isVertexCut_iff`,
  `SimpleGraph.IsVertexConnected.le_encard_of_isVertexCut`,
  `SimpleGraph.not_isVertexConnected_iff_exists_isVertexCut`,
  `SimpleGraph.IsVertexCut.vertexConnectivity_le`,
  `SimpleGraph.exists_isVertexCut_encard_eq_vertexConnectivity`.
* Semifragments: `SimpleGraph.IsSemifragment`, `SimpleGraph.isSemifragment_def`,
  `SimpleGraph.Iso.isSemifragment_iff`, `SimpleGraph.IsSemifragment.compl`,
  `SimpleGraph.IsSemifragment.subset_compl`, `SimpleGraph.IsSemifragment.not_adj`,
  `SimpleGraph.IsSemifragment.mem_or_mem_of_adj`, `SimpleGraph.IsSemifragment.neighborSet_subset`,
  `SimpleGraph.IsSemifragment.not_preconnected`, `SimpleGraph.IsSemifragment.isVertexCut`,
  `SimpleGraph.isSemifragment_iff_exists_connectedComponents`,
  `SimpleGraph.exists_isSemifragment_of_not_preconnected`,
  `SimpleGraph.IsSemifragment.isSemifragment_externalNeighborSet`,
  `SimpleGraph.IsSemifragment.isVertexCut_externalNeighborSet`,
  `SimpleGraph.IsSemifragment.le_encard_of_isVertexConnected`,
  `SimpleGraph.IsSemifragment.inter`.
* Fragments and ends: `SimpleGraph.IsFragment`, `SimpleGraph.isFragment_def`,
  `SimpleGraph.Iso.isFragment_iff`, `SimpleGraph.IsFragment.externalNeighborSet_eq`,
  `SimpleGraph.IsFragment.compl`, `SimpleGraph.IsFragment.isVertexCut`,
  `SimpleGraph.exists_isFragment_of_ne_top`,
  `SimpleGraph.IsFragment.ncard_eq_of_vertexConnectivity_eq`,
  `SimpleGraph.IsEnd`, `SimpleGraph.isEnd_def`, `SimpleGraph.Iso.isEnd_iff`,
  `SimpleGraph.IsFragment.exists_isEnd_subset`, `SimpleGraph.exists_isEnd_of_ne_top`,
  `SimpleGraph.exists_two_disjoint_isEnd_of_ne_top`, `SimpleGraph.IsEnd.connected_induce`.
* Structural theorems: `SimpleGraph.isVertexConnected_of_induce_compl`,
  `SimpleGraph.IsFragment.isVertexConnected_cliqueComplete_induce`,
  `SimpleGraph.IsEnd.isVertexConnected_succ_cliqueComplete_induce`,
  `SimpleGraph.IsEnd.exists_isEnd_induce_compl`,
  `SimpleGraph.IsSemifragment.exists_connectedComponent_superset`,
  `SimpleGraph.IsSemifragment.reachable_induce_compl_of_notMem`,
  `SimpleGraph.isEnd_of_induce_compl`.
* Witnesses: `SimpleGraph.isEnd_cycleGraph_four`, `SimpleGraph.not_isSemifragment_top`,
  `SimpleGraph.not_isFragment_top`, `SimpleGraph.not_isEnd_top`,
  `SimpleGraph.not_isFragment_top_fin_four`.
-/

@[expose] public section

open Set.Notation

namespace SimpleGraph

variable {V W : Type*} {G H : SimpleGraph V} {k : ℕ∞}

/-! ### 1. Structural Lemmas for External Neighborhoods -/

theorem externalNeighborSet_singleton (G : SimpleGraph V) (u : V) :
    G.externalNeighborSet {u} = G.neighborSet u := by
  ext v
  simp only [mem_externalNeighborSet_iff, Set.mem_singleton_iff, exists_eq_left, mem_neighborSet]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne', h⟩⟩

@[gcongr]
theorem externalNeighborSet_mono_graph (hGH : G ≤ H) (S : Set V) :
    G.externalNeighborSet S ⊆ H.externalNeighborSet S :=
  fun _ ⟨hv, u, hu, hadj⟩ ↦ ⟨hv, u, hu, hGH hadj⟩

theorem externalNeighborSet_union_subset (G : SimpleGraph V) (S T : Set V) :
    G.externalNeighborSet (S ∪ T) ⊆ G.externalNeighborSet S ∪ G.externalNeighborSet T := by
  rintro v ⟨hv, u, hu | hu, hadj⟩
  · exact Or.inl ⟨fun h ↦ hv (Or.inl h), u, hu, hadj⟩
  · exact Or.inr ⟨fun h ↦ hv (Or.inr h), u, hu, hadj⟩

theorem externalNeighborSet_subset_compl (G : SimpleGraph V) (S : Set V) :
    G.externalNeighborSet S ⊆ Sᶜ := fun _ hv ↦ hv.1

theorem externalNeighborSet_eq_biUnion_sdiff (G : SimpleGraph V) (S : Set V) :
    G.externalNeighborSet S = (⋃ u ∈ S, G.neighborSet u) \ S := by
  ext v
  simp only [mem_externalNeighborSet_iff, Set.mem_sdiff, Set.mem_iUnion, mem_neighborSet]
  tauto

theorem externalNeighborSet_induce_compl (G : SimpleGraph V) (Q : Set V) (A : Set ↥Qᶜ) :
    Subtype.val '' (G.induce Qᶜ).externalNeighborSet A =
      G.externalNeighborSet (Subtype.val '' A) \ Q := by
  ext v
  constructor
  · rintro ⟨⟨v, hvQ⟩, ⟨hvA, ⟨u, huQ⟩, huA, hadj⟩, rfl⟩
    refine ⟨⟨?_, u, ⟨⟨u, huQ⟩, huA, rfl⟩, hadj⟩, hvQ⟩
    rintro ⟨x, hxA, hxv⟩; exact hvA (Subtype.ext hxv ▸ hxA)
  · rintro ⟨⟨hvA, u, ⟨x, hxA, rfl⟩, hadj⟩, hvQ⟩
    exact ⟨⟨v, hvQ⟩, ⟨fun hv ↦ hvA ⟨⟨v, hvQ⟩, hv, rfl⟩, x, hxA, hadj⟩, rfl⟩

namespace Iso

theorem externalNeighborSet_image {H : SimpleGraph W} (e : G ≃g H) (S : Set V) :
    H.externalNeighborSet (e '' S) = e '' G.externalNeighborSet S := by
  ext w
  constructor
  · rintro ⟨hw, _, ⟨u, hu, rfl⟩, hadj⟩
    refine ⟨e.symm w, ⟨fun hmem ↦ hw ⟨e.symm w, hmem, e.apply_symm_apply w⟩, u, hu, ?_⟩,
      e.apply_symm_apply w⟩
    exact e.map_adj_iff.1 (by simpa using hadj)
  · rintro ⟨v, ⟨hv, u, hu, hadj⟩, rfl⟩
    exact ⟨fun ⟨x, hx, hxe⟩ ↦ hv (e.injective hxe ▸ hx), e u, ⟨u, hu, rfl⟩, e.map_adj_iff.2 hadj⟩

end Iso

/-! ### 2. Clique Completion -/

/-- The clique completion `G⟨S⟩ = G ∪ K(S)` of `G` along a vertex set `S`, obtained by adding all
edges between distinct vertices of `S`. -/
def cliqueComplete (G : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∨ (u ≠ v ∧ u ∈ S ∧ v ∈ S)
  symm := ⟨fun _ _ h ↦ h.imp Adj.symm fun ⟨hne, hu, hv⟩ ↦ ⟨hne.symm, hv, hu⟩⟩
  loopless := ⟨fun _ h ↦ h.elim (G.loopless.irrefl _) fun ⟨hne, _, _⟩ ↦ hne rfl⟩

@[simp, grind =]
theorem cliqueComplete_adj {S : Set V} {u v : V} :
    (G.cliqueComplete S).Adj u v ↔ G.Adj u v ∨ (u ≠ v ∧ u ∈ S ∧ v ∈ S) := Iff.rfl

theorem le_cliqueComplete (G : SimpleGraph V) (S : Set V) : G ≤ G.cliqueComplete S :=
  fun _ _ h ↦ Or.inl h

@[simp]
theorem cliqueComplete_empty (G : SimpleGraph V) : G.cliqueComplete ∅ = G := by ext u v; simp

theorem cliqueComplete_isClique (G : SimpleGraph V) (S : Set V) :
    (G.cliqueComplete S).IsClique S :=
  fun _ hu _ hv hne ↦ Or.inr ⟨hne, hu, hv⟩

theorem cliqueComplete_adj_of_notMem {S : Set V} {u v : V} (hu : u ∉ S) :
    (G.cliqueComplete S).Adj u v ↔ G.Adj u v := by simp [cliqueComplete_adj, hu]

theorem neighborSet_cliqueComplete_of_notMem {S : Set V} {u : V} (hu : u ∉ S) :
    (G.cliqueComplete S).neighborSet u = G.neighborSet u := by
  ext v; simp [mem_neighborSet, hu]

theorem induce_cliqueComplete_of_disjoint {S T : Set V} (h : Disjoint T S) :
    (G.cliqueComplete S).induce T = G.induce T := by
  ext u v; exact cliqueComplete_adj_of_notMem (Set.disjoint_left.1 h u.property)

theorem cliqueComplete_induce_compl (G : SimpleGraph V) (S : Set V) :
    (G.cliqueComplete S).induce Sᶜ = G.induce Sᶜ :=
  induce_cliqueComplete_of_disjoint disjoint_compl_left

theorem IsVertexConnected.cliqueComplete (h : G.IsVertexConnected k) (S : Set V) :
    (G.cliqueComplete S).IsVertexConnected k :=
  h.mono (G.le_cliqueComplete S)

/-- A graph isomorphism `e : G ≃g H` induces an isomorphism between clique completions
`G.cliqueComplete S` and `H.cliqueComplete (e '' S)`. -/
def cliqueCompleteIso {H : SimpleGraph W} (e : G ≃g H) (S : Set V) :
    G.cliqueComplete S ≃g H.cliqueComplete (e '' S) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    simp only [RelIso.coe_fn_toEquiv, cliqueComplete_adj, e.map_adj_iff,
      e.injective.ne_iff, e.injective.mem_set_image]

@[simp]
theorem cliqueCompleteIso_apply {H : SimpleGraph W} (e : G ≃g H) (S : Set V) (v : V) :
    cliqueCompleteIso e S v = e v := rfl

@[simp]
theorem cliqueCompleteIso_symm_apply {H : SimpleGraph W} (e : G ≃g H) (S : Set V) (w : W) :
    (cliqueCompleteIso e S).symm w = e.symm w := rfl

/-! ### 3. Induced-Subgraph Isomorphism Helpers -/

/-- Iterated vertex induction `(G.induce s).induce t` is canonically isomorphic to
`G.induce (Subtype.val '' t)`. -/
def induceInduceIso (G : SimpleGraph V) (s : Set V) (t : Set ↥s) :
    (G.induce s).induce t ≃g G.induce (Subtype.val '' t) where
  toFun x := ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
  invFun y :=
    ⟨⟨y.val, by obtain ⟨x, _, hxy⟩ := y.property; exact hxy ▸ x.property⟩, by
      obtain ⟨x, hx, hxy⟩ := y.property
      exact (show (⟨y.val, _⟩ : ↥s) = x from Subtype.ext hxy.symm) ▸ hx⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem induceInduceIso_apply (G : SimpleGraph V) (s : Set V) (t : Set ↥s) (x : ↥t) :
    (G.induceInduceIso s t x).val = x.val.val := rfl

@[simp]
theorem induceInduceIso_symm_apply (G : SimpleGraph V) (s : Set V) (t : Set ↥s)
    (y : ↥(Subtype.val '' t)) : ((G.induceInduceIso s t).symm y).val.val = y.val := rfl

/-- Deleting `t` from `G.induce sᶜ` is canonically isomorphic to deleting `s ∪ Subtype.val '' t`
from `G`. -/
def induceComplInduceComplIso (G : SimpleGraph V) (s : Set V) (t : Set ↥sᶜ) :
    (G.induce sᶜ).induce tᶜ ≃g G.induce (s ∪ Subtype.val '' t)ᶜ where
  toFun x := ⟨x.val.val, by
    rintro (h | ⟨y, hy, hyx⟩)
    · exact x.val.property h
    · exact x.property (Subtype.ext hyx ▸ hy)⟩
  invFun y := ⟨⟨y.val, fun h ↦ y.property (Or.inl h)⟩, fun ht ↦ y.property (Or.inr ⟨_, ht, rfl⟩)⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem induceComplInduceComplIso_apply (G : SimpleGraph V) (s : Set V) (t : Set ↥sᶜ)
    (x : ↥(tᶜ : Set ↥sᶜ)) : (G.induceComplInduceComplIso s t x).val = x.val.val := rfl

@[simp]
theorem induceComplInduceComplIso_symm_apply (G : SimpleGraph V) (s : Set V) (t : Set ↥sᶜ)
    (y : ↥(s ∪ Subtype.val '' t)ᶜ) :
    ((G.induceComplInduceComplIso s t).symm y).val.val = y.val := rfl

/-- Equal vertex sets induce canonically isomorphic subgraphs. -/
def induceEqIso (G : SimpleGraph V) {s t : Set V} (h : s = t) : G.induce s ≃g G.induce t where
  toFun x := ⟨x.val, h ▸ x.property⟩
  invFun y := ⟨y.val, h.symm ▸ y.property⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem induceEqIso_apply (G : SimpleGraph V) {s t : Set V} (h : s = t) (x : ↥s) :
    (G.induceEqIso h x).val = x.val := rfl

@[simp]
theorem induceEqIso_symm_apply (G : SimpleGraph V) {s t : Set V} (h : s = t) (y : ↥t) :
    ((G.induceEqIso h).symm y).val = y.val := rfl

/-- A graph isomorphism restricts to an isomorphism between induced subgraphs on complements. -/
private def isoInduceCompl {H : SimpleGraph W} (e : G ≃g H) (S : Set V) :
    G.induce Sᶜ ≃g H.induce (e '' S)ᶜ where
  toFun x := ⟨e x.val, fun ⟨_, hu, hux⟩ ↦ x.property (e.injective hux ▸ hu)⟩
  invFun y := ⟨e.symm y.val, fun h ↦ y.property ⟨e.symm y.val, h, e.apply_symm_apply y.val⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' := e.map_adj_iff

/-! ### 4. Vertex Cutsets -/

/-- A vertex set `S` is a **vertex cutset** of `G` if deleting `S` either disconnects `G` or leaves
at most one vertex. -/
def IsVertexCut (G : SimpleGraph V) (S : Set V) : Prop :=
  ¬ (G.induce Sᶜ).Connected ∨ Subsingleton ↑(Sᶜ : Set V)

theorem isVertexCut_def (G : SimpleGraph V) (S : Set V) :
    G.IsVertexCut S ↔ ¬ (G.induce Sᶜ).Connected ∨ Subsingleton ↑(Sᶜ : Set V) := Iff.rfl

/-- A vertex cutset equivalently makes `G.induce Sᶜ` either non-preconnected or subsingleton. -/
theorem isVertexCut_iff_not_preconnected_or_subsingleton (G : SimpleGraph V) (S : Set V) :
    G.IsVertexCut S ↔ ¬ (G.induce Sᶜ).Preconnected ∨ Subsingleton ↑(Sᶜ : Set V) := by
  rw [isVertexCut_def, connected_iff]
  refine ⟨?_, fun h ↦ h.imp (fun hnp hc ↦ hnp hc.1) id⟩
  rintro (h | hsub)
  · by_cases hp : (G.induce Sᶜ).Preconnected
    · exact Or.inr ⟨fun a _ ↦ (h ⟨hp, ⟨a⟩⟩).elim⟩
    · exact Or.inl hp
  · exact Or.inr hsub

namespace Iso

theorem isVertexCut_iff {H : SimpleGraph W} (e : G ≃g H) (S : Set V) :
    H.IsVertexCut (e '' S) ↔ G.IsVertexCut S := by
  let φ := isoInduceCompl e S
  rw [isVertexCut_def, isVertexCut_def, φ.connected_iff]
  exact or_congr_right ⟨fun _ ↦ φ.toEquiv.subsingleton, fun _ ↦ φ.symm.toEquiv.subsingleton⟩

end Iso

/-- Every vertex cutset of a `k`-vertex-connected graph has cardinality at least `k`. -/
theorem IsVertexConnected.le_encard_of_isVertexCut {S : Set V}
    (h : G.IsVertexConnected k) (hS : G.IsVertexCut S) : k ≤ S.encard := by
  by_contra! hlt
  have hiff := isVertexConnected_iff.1 h
  rcases (isVertexCut_iff_not_preconnected_or_subsingleton G S).1 hS with hnp | hsub
  · exact hnp (hiff.2 hlt)
  · have hcompl : Sᶜ.encard ≤ 1 := by rw [← ENat.card_coe_set_eq]; exact ENat.card_le_one
    have hcard : ENat.card V ≤ S.encard + 1 := by
      rw [← Set.encard_add_encard_compl S]; exact add_le_add le_rfl hcompl
    have hS_ne_top : S.encard ≠ ⊤ := ne_top_of_lt hlt
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hS_ne_top
    have hn_add : S.encard + 1 ≤ k := by rw [← hn]; exact Order.add_one_le_of_lt (hn ▸ hlt)
    have hle : k + 1 ≤ k := hiff.1.trans (hcard.trans hn_add)
    cases k with
    | top =>
      have hne : S.encard + 1 ≠ ⊤ := by simp [hS_ne_top]
      exact ne_top_of_le_ne_top hne hcard (top_le_iff.1 (by simpa using hiff.1))
    | coe m => exact (by exact_mod_cast Nat.lt_succ_self m : (m : ℕ∞) < m + 1).not_ge hle

/-- On a nonempty vertex type, failing to be `k`-vertex-connected is equivalent to possessing a
vertex cutset of cardinality strictly less than `k`. -/
theorem not_isVertexConnected_iff_exists_isVertexCut [Nonempty V] :
    ¬ G.IsVertexConnected k ↔ ∃ S : Set V, S.encard < k ∧ G.IsVertexCut S := by
  constructor
  · intro hnot
    rw [isVertexConnected_iff] at hnot
    push Not at hnot
    by_cases hcard : k + 1 ≤ ENat.card V
    · obtain ⟨S, hS, hnp⟩ := hnot hcard
      exact ⟨S, hS, (isVertexCut_iff_not_preconnected_or_subsingleton G S).2 (Or.inl hnp)⟩
    · push Not at hcard
      obtain ⟨v⟩ := ‹Nonempty V›
      refine ⟨({v} : Set V)ᶜ, ?_,
        (isVertexCut_iff_not_preconnected_or_subsingleton G _).2 (Or.inr ?_)⟩
      · have hsum : (({v} : Set V)ᶜ).encard + 1 = ENat.card V := by
          simpa [add_comm] using Set.encard_add_encard_compl ({v} : Set V)
        cases k with
        | top =>
          have hfin : ENat.card V ≠ ⊤ := by rwa [top_add, lt_top_iff_ne_top] at hcard
          exact lt_top_iff_ne_top.2 fun htop ↦ hfin (by rw [← hsum, htop]; simp)
        | coe n => exact (ENat.add_lt_add_iff_right ENat.one_ne_top).1 (hsum.symm ▸ hcard)
      · rw [compl_compl]; exact inferInstanceAs (Subsingleton ({v} : Set V))
  · rintro ⟨S, hS, hcut⟩ hk; exact hS.not_ge (hk.le_encard_of_isVertexCut hcut)

/-- The vertex connectivity of `G` is at most the cardinality of any vertex cutset. -/
theorem IsVertexCut.vertexConnectivity_le {S : Set V} (hS : G.IsVertexCut S) :
    G.vertexConnectivity ≤ S.encard := by
  rw [vertexConnectivity_def]
  exact iSup₂_le fun _ hk ↦ hk.le_encard_of_isVertexCut hS

/-- Every non-complete finite simple graph admits a disconnecting vertex set of cardinality equal
to its vertex connectivity. -/
theorem exists_isVertexCut_encard_eq_vertexConnectivity [Finite V] (hne : G ≠ ⊤) :
    ∃ S : Set V, S.encard = G.vertexConnectivity ∧ ¬ (G.induce Sᶜ).Preconnected := by
  classical
  have ⟨u, v, huv, hnadj⟩ : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra! hall; exact hne (by ext a b; exact ⟨fun h ↦ h.ne, fun h ↦ hall a b h⟩)
  have : Nonempty V := ⟨u⟩
  let S₀ : Set V := ({u, v} : Set V)ᶜ
  have hS₀_np : ¬ (G.induce S₀ᶜ).Preconnected := by
    intro hpre
    obtain ⟨p⟩ := hpre ⟨u, by simp [S₀]⟩ ⟨v, by simp [S₀]⟩
    have hstay : ∀ {a b : ↥S₀ᶜ}, (G.induce S₀ᶜ).Walk a b → a.val = u → b.val = u := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons x y z hxy _ ih =>
        intro hx
        rcases (by simpa [S₀] using y.property : y.val = u ∨ y.val = v) with hyu | hyv
        · exact ih hyu
        · exact (hnadj (hx ▸ hyv ▸ hxy)).elim
    exact huv (hstay p rfl).symm
  have hle_S₀ : G.vertexConnectivity ≤ S₀.encard :=
    ((isVertexCut_iff_not_preconnected_or_subsingleton G S₀).2
      (Or.inl hS₀_np)).vertexConnectivity_le
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 G.vertexConnectivity_ne_top
  have hcard : ((k + 1 : ℕ) : ℕ∞) + 1 ≤ ENat.card V := by
    have hsum : S₀.encard + 2 = ENat.card V := by
      have := Set.encard_add_encard_compl ({u, v} : Set V)
      rwa [Set.encard_pair huv, add_comm] at this
    rw [← hsum]
    have h1 : ((k + 1 : ℕ) : ℕ∞) + 1 = (k : ℕ∞) + 2 := by norm_cast
    rw [h1, hk]
    exact add_le_add hle_S₀ le_rfl
  have hnot : ¬ G.IsVertexConnected (k + 1 : ℕ) := by
    rw [isVertexConnected_iff_le_vertexConnectivity, ← hk]
    exact_mod_cast Nat.not_succ_le_self k
  rw [isVertexConnected_iff] at hnot
  push Not at hnot
  obtain ⟨S, hS_lt, hS_np⟩ := hnot hcard
  have hS_le : S.encard ≤ G.vertexConnectivity := by
    rw [← hk]; exact Order.le_of_lt_add_one (by simpa using hS_lt)
  have hS_ge : G.vertexConnectivity ≤ S.encard :=
    ((isVertexCut_iff_not_preconnected_or_subsingleton G S).2 (Or.inl hS_np)).vertexConnectivity_le
  exact ⟨S, le_antisymm hS_le hS_ge, hS_np⟩

/-! ### 5. Semifragments -/

/-- A pair `(S, F)` of vertex sets is a **semifragment** of `G` if `F` is a nonempty subset
disjoint from `S`, its exterior `(S ∪ F)ᶜ` is nonempty, and every external neighbor of `F` lies
in `S`. -/
def IsSemifragment (G : SimpleGraph V) (S F : Set V) : Prop :=
  Disjoint F S ∧ F.Nonempty ∧ (S ∪ F)ᶜ.Nonempty ∧ G.externalNeighborSet F ⊆ S

theorem isSemifragment_def (G : SimpleGraph V) (S F : Set V) :
    G.IsSemifragment S F ↔
      Disjoint F S ∧ F.Nonempty ∧ (S ∪ F)ᶜ.Nonempty ∧ G.externalNeighborSet F ⊆ S := Iff.rfl

namespace Iso

theorem isSemifragment_iff {H : SimpleGraph W} (e : G ≃g H) (S F : Set V) :
    H.IsSemifragment (e '' S) (e '' F) ↔ G.IsSemifragment S F := by
  have hunion : (e '' S ∪ e '' F)ᶜ = e '' (S ∪ F)ᶜ := by
    rw [← Set.image_union, Set.image_compl_eq e.bijective]
  rw [isSemifragment_def, isSemifragment_def, Set.disjoint_image_iff e.injective,
    Set.image_nonempty, hunion, Set.image_nonempty, e.externalNeighborSet_image,
    Set.image_subset_image_iff e.injective]

end Iso

theorem IsSemifragment.subset_compl {S F : Set V} (h : G.IsSemifragment S F) : F ⊆ Sᶜ :=
  h.1.subset_compl_right

theorem IsSemifragment.not_adj {S F : Set V} (h : G.IsSemifragment S F)
    {u v : V} (hu : u ∈ F) (hv : v ∈ (S ∪ F)ᶜ) : ¬ G.Adj u v := fun hadj ↦
  hv (Or.inl (h.2.2.2 ⟨fun hvF ↦ hv (Or.inr hvF), u, hu, hadj⟩))

theorem IsSemifragment.mem_or_mem_of_adj {S F : Set V} (h : G.IsSemifragment S F)
    {u v : V} (hu : u ∈ F) (huv : G.Adj u v) : v ∈ F ∨ v ∈ S := by
  by_cases hv : v ∈ F
  · exact Or.inl hv
  · exact Or.inr (h.2.2.2 ⟨hv, u, hu, huv⟩)

theorem IsSemifragment.neighborSet_subset {S F : Set V} (h : G.IsSemifragment S F)
    {u : V} (hu : u ∈ F) : G.neighborSet u ⊆ F ∪ S :=
  fun _ hv ↦ h.mem_or_mem_of_adj hu hv

/-- The exterior `(S ∪ F)ᶜ` of a semifragment `(S, F)` is again a semifragment with the same
separator `S`. -/
theorem IsSemifragment.compl {S F : Set V} (h : G.IsSemifragment S F) :
    G.IsSemifragment S (S ∪ F)ᶜ := by
  refine ⟨Set.disjoint_left.2 fun _ hx hS ↦ hx (Or.inl hS), h.2.2.1, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := h.2.1
    exact ⟨u, fun hmem ↦ hmem.elim (Set.disjoint_left.1 h.1 hu) (fun hc ↦ hc (Or.inr hu))⟩
  · rintro v ⟨hv, u, hu, hadj⟩
    by_contra hvS
    have hvF : v ∈ F := by by_contra hvF; exact hv fun hmem ↦ hmem.elim hvS hvF
    exact h.not_adj hvF hu hadj.symm

/-- Deleting the separator `S` of a semifragment `(S, F)` disconnects `G`. -/
theorem IsSemifragment.not_preconnected {S F : Set V} (h : G.IsSemifragment S F) :
    ¬ (G.induce Sᶜ).Preconnected := by
  intro hpre
  obtain ⟨u, hu⟩ := h.2.1
  obtain ⟨v, hv⟩ := h.2.2.1
  obtain ⟨p⟩ := hpre ⟨u, h.subset_compl hu⟩ ⟨v, fun hS ↦ hv (Or.inl hS)⟩
  have hstay : ∀ {a b : ↥Sᶜ}, (G.induce Sᶜ).Walk a b → a.val ∈ F → b.val ∈ F := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hx; exact ih ((h.mem_or_mem_of_adj hx hxy).resolve_right y.property)
  exact hv (Or.inr (hstay p hu))

theorem IsSemifragment.isVertexCut {S F : Set V} (h : G.IsSemifragment S F) : G.IsVertexCut S :=
  (isVertexCut_iff_not_preconnected_or_subsingleton G S).2 (Or.inl h.not_preconnected)

/-- A pair `(S, F)` is a semifragment if and only if `F` is the union of a nonempty proper
collection of connected components of `G.induce Sᶜ`. -/
theorem isSemifragment_iff_exists_connectedComponents (G : SimpleGraph V) (S F : Set V) :
    G.IsSemifragment S F ↔
      ∃ C : Set (G.induce Sᶜ).ConnectedComponent,
        C.Nonempty ∧ Cᶜ.Nonempty ∧ F = Subtype.val '' (⋃ c ∈ C, c.supp) := by
  constructor
  · intro h
    let C : Set (G.induce Sᶜ).ConnectedComponent :=
      {c | ∃ x : ↥Sᶜ, x.val ∈ F ∧ (G.induce Sᶜ).connectedComponentMk x = c}
    have hstay : ∀ {a b : ↥Sᶜ}, (G.induce Sᶜ).Reachable a b → a.val ∈ F → b.val ∈ F := by
      intro a b ⟨p⟩
      induction p with
      | nil => exact id
      | @cons x y z hxy _ ih =>
        intro hx; exact ih ((h.mem_or_mem_of_adj hx hxy).resolve_right y.property)
    refine ⟨C, ?_, ?_, ?_⟩
    · obtain ⟨u, hu⟩ := h.2.1
      exact ⟨(G.induce Sᶜ).connectedComponentMk ⟨u, h.subset_compl hu⟩,
        ⟨u, h.subset_compl hu⟩, hu, rfl⟩
    · obtain ⟨v, hv⟩ := h.2.2.1
      have hvS : v ∈ Sᶜ := fun hS ↦ hv (Or.inl hS)
      refine ⟨(G.induce Sᶜ).connectedComponentMk ⟨v, hvS⟩, fun ⟨x, hxF, hxeq⟩ ↦ ?_⟩
      exact hv (Or.inr (hstay (ConnectedComponent.exact hxeq) hxF))
    · ext w
      constructor
      · intro hw
        exact ⟨⟨w, h.subset_compl hw⟩, Set.mem_iUnion₂.2
          ⟨(G.induce Sᶜ).connectedComponentMk ⟨w, h.subset_compl hw⟩,
            ⟨⟨w, h.subset_compl hw⟩, hw, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨c, ⟨y, hyF, rfl⟩, hxc⟩ := Set.mem_iUnion₂.1 hx
        exact hstay (ConnectedComponent.exact hxc).symm hyF
  · rintro ⟨C, ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩, rfl⟩
    refine ⟨Set.disjoint_left.2 fun _ ⟨x, _, hxv⟩ hS ↦ x.property (hxv ▸ hS), ?_, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := c₁.nonempty_supp
      exact ⟨x.val, x, Set.mem_iUnion₂.2 ⟨c₁, hc₁, hx⟩, rfl⟩
    · obtain ⟨y, hy⟩ := c₂.nonempty_supp
      refine ⟨y.val, ?_⟩
      rintro (hS | ⟨x, hx, hxy⟩)
      · exact y.property hS
      · obtain ⟨c, hcC, hxc⟩ := Set.mem_iUnion₂.1 hx
        have hxc' : y ∈ c.supp := Subtype.ext hxy ▸ hxc
        exact hc₂ ((hxc'.symm.trans hy) ▸ hcC)
    · rintro v ⟨hv, _, ⟨x, hx, rfl⟩, hadj⟩
      by_contra hvS
      obtain ⟨c, hcC, hxc⟩ := Set.mem_iUnion₂.1 hx
      have hadj' : (G.induce Sᶜ).Adj x ⟨v, hvS⟩ := hadj
      exact hv ⟨⟨v, hvS⟩, Set.mem_iUnion₂.2
        ⟨c, hcC, (ConnectedComponent.mem_supp_congr_adj c hadj').1 hxc⟩, rfl⟩

/-- Any vertex set `S` whose deletion leaves `G.induce Sᶜ` non-preconnected is the separator of
some semifragment `(S, F)`. -/
theorem exists_isSemifragment_of_not_preconnected {S : Set V} (h : ¬ (G.induce Sᶜ).Preconnected) :
    ∃ F : Set V, G.IsSemifragment S F := by
  unfold Preconnected at h; push Not at h
  obtain ⟨u, v, huv⟩ := h
  refine ⟨{w | ∃ hw : w ∈ Sᶜ, (G.induce Sᶜ).Reachable u ⟨w, hw⟩},
    Set.disjoint_left.2 fun _ ⟨hw, _⟩ hS ↦ hw hS,
    ⟨u.val, u.property, .rfl⟩, ⟨v.val, fun hmem ↦ hmem.elim v.property fun ⟨_, hr⟩ ↦ huv hr⟩, ?_⟩
  rintro w ⟨hwF, x, ⟨hxS, hux⟩, hadj⟩
  by_contra hwS
  exact hwF ⟨hwS, hux.trans (Adj.reachable hadj)⟩

theorem IsSemifragment.isSemifragment_externalNeighborSet {S F : Set V} (h : G.IsSemifragment S F) :
    G.IsSemifragment (G.externalNeighborSet F) F := by
  refine ⟨G.disjoint_externalNeighborSet F, h.2.1, ?_, Set.Subset.rfl⟩
  obtain ⟨v, hv⟩ := h.2.2.1
  exact ⟨v, fun hmem ↦ hmem.elim (fun hN ↦ hv (Or.inl (h.2.2.2 hN))) (fun hF ↦ hv (Or.inr hF))⟩

theorem IsSemifragment.isVertexCut_externalNeighborSet {S F : Set V} (h : G.IsSemifragment S F) :
    G.IsVertexCut (G.externalNeighborSet F) := h.isSemifragment_externalNeighborSet.isVertexCut

theorem IsSemifragment.le_encard_of_isVertexConnected {S F : Set V}
    (h : G.IsSemifragment S F) (hk : G.IsVertexConnected k) : k ≤ S.encard :=
  hk.le_encard_of_isVertexCut h.isVertexCut

/-- **Crossing semifragment lemma.** If `(S₁, F₁)` and `(S₂, F₂)` are semifragments of `G` whose
interiors intersect nontrivially, then `F₁ ∩ F₂` is a semifragment with separator
`(S₁ ∩ F₂) ∪ (S₁ ∩ S₂) ∪ (F₁ ∩ S₂)`. -/
theorem IsSemifragment.inter {S₁ F₁ S₂ F₂ : Set V}
    (h₁ : G.IsSemifragment S₁ F₁) (h₂ : G.IsSemifragment S₂ F₂) (hF : (F₁ ∩ F₂).Nonempty) :
    G.IsSemifragment ((S₁ ∩ F₂) ∪ (S₁ ∩ S₂) ∪ (F₁ ∩ S₂)) (F₁ ∩ F₂) := by
  refine ⟨?_, hF, ?_, ?_⟩
  · refine Set.disjoint_left.2 fun v ⟨hv₁, hv₂⟩ hvS ↦ ?_
    rcases hvS with (⟨hS₁, _⟩ | ⟨hS₁, _⟩) | ⟨_, hS₂⟩
    · exact Set.disjoint_left.1 h₁.1 hv₁ hS₁
    · exact Set.disjoint_left.1 h₁.1 hv₁ hS₁
    · exact Set.disjoint_left.1 h₂.1 hv₂ hS₂
  · obtain ⟨w, hw⟩ := h₁.2.2.1
    refine ⟨w, fun hmem ↦ ?_⟩
    rcases hmem with ((⟨hS₁, _⟩ | ⟨hS₁, _⟩) | ⟨hF₁, _⟩) | ⟨hF₁, _⟩
    · exact hw (Or.inl hS₁)
    · exact hw (Or.inl hS₁)
    · exact hw (Or.inr hF₁)
    · exact hw (Or.inr hF₁)
  · rintro v ⟨hv, u, ⟨hu₁, hu₂⟩, hadj⟩
    rcases h₁.mem_or_mem_of_adj hu₁ hadj with hvF₁ | hvS₁ <;>
      rcases h₂.mem_or_mem_of_adj hu₂ hadj with hvF₂ | hvS₂
    · exact (hv ⟨hvF₁, hvF₂⟩).elim
    · exact Or.inr ⟨hvF₁, hvS₂⟩
    · exact Or.inl (Or.inl ⟨hvS₁, hvF₂⟩)
    · exact Or.inl (Or.inr ⟨hvS₁, hvS₂⟩)

/-! ### 6. Fragments and Ends -/

/-- A **fragment** of `G` is a semifragment `(S, F)` whose separator `S` attains minimum
cardinality `G.vertexConnectivity`. -/
def IsFragment (G : SimpleGraph V) (S F : Set V) : Prop :=
  G.IsSemifragment S F ∧ S.encard = G.vertexConnectivity

theorem isFragment_def (G : SimpleGraph V) (S F : Set V) :
    G.IsFragment S F ↔ G.IsSemifragment S F ∧ S.encard = G.vertexConnectivity := Iff.rfl

namespace Iso

theorem isFragment_iff {H : SimpleGraph W} (e : G ≃g H) (S F : Set V) :
    H.IsFragment (e '' S) (e '' F) ↔ G.IsFragment S F := by
  rw [isFragment_def, isFragment_def, e.isSemifragment_iff, e.injective.encard_image,
    e.vertexConnectivity_eq]

end Iso

/-- For any fragment `(S, F)` with finite separator `S`, the external neighborhood of `F` equals
`S`. -/
theorem IsFragment.externalNeighborSet_eq {S F : Set V} (h : G.IsFragment S F) (hfin : S.Finite) :
    G.externalNeighborSet F = S :=
  (hfin.subset h.1.2.2.2).eq_of_subset_of_encard_le h.1.2.2.2
    (h.2.symm ▸ h.1.isVertexCut_externalNeighborSet.vertexConnectivity_le)

theorem IsFragment.compl {S F : Set V} (h : G.IsFragment S F) :
    G.IsFragment S (S ∪ F)ᶜ := ⟨h.1.compl, h.2⟩

theorem IsFragment.isVertexCut {S F : Set V} (h : G.IsFragment S F) :
    G.IsVertexCut S := h.1.isVertexCut

/-- Every non-complete finite simple graph admits at least one fragment. -/
theorem exists_isFragment_of_ne_top [Finite V] (hne : G ≠ ⊤) :
    ∃ S F : Set V, G.IsFragment S F := by
  obtain ⟨S, hS, hnp⟩ := exists_isVertexCut_encard_eq_vertexConnectivity hne
  obtain ⟨F, hF⟩ := exists_isSemifragment_of_not_preconnected hnp
  exact ⟨S, F, hF, hS⟩

theorem IsFragment.ncard_eq_of_vertexConnectivity_eq {S F : Set V} {n : ℕ}
    (h : G.IsFragment S F) (hn : G.vertexConnectivity = n) : S.ncard = n := by
  rw [Set.ncard_def, h.2, hn, ENat.toNat_natCast]

/-- An **end** of `G` is an inclusion-minimal fragment `(S, F)`. -/
def IsEnd (G : SimpleGraph V) (S F : Set V) : Prop :=
  G.IsFragment S F ∧ ∀ S' F', G.IsFragment S' F' → F' ⊆ F → F' = F

theorem isEnd_def (G : SimpleGraph V) (S F : Set V) :
    G.IsEnd S F ↔ G.IsFragment S F ∧ ∀ S' F', G.IsFragment S' F' → F' ⊆ F → F' = F := Iff.rfl

namespace Iso

theorem isEnd_iff {H : SimpleGraph W} (e : G ≃g H) (S F : Set V) :
    H.IsEnd (e '' S) (e '' F) ↔ G.IsEnd S F := by
  rw [isEnd_def, isEnd_def, e.isFragment_iff]
  refine and_congr_right fun _ ↦ ⟨fun h S' F' hF' hsub ↦ ?_, fun h S' F' hF' hsub ↦ ?_⟩
  · exact Set.image_injective.2 e.injective
      (h (e '' S') (e '' F') ((e.isFragment_iff S' F').2 hF') (Set.image_mono hsub))
  · have hS' : e '' (e.symm '' S') = S' := by simp [Set.image_image]
    have hF'' : e '' (e.symm '' F') = F' := by simp [Set.image_image]
    have hfrag : G.IsFragment (e.symm '' S') (e.symm '' F') := by
      rwa [← e.isFragment_iff, hS', hF'']
    have hsub' : e.symm '' F' ⊆ F := by
      rintro v ⟨w, hw, rfl⟩
      obtain ⟨x, hx, hxw⟩ := hsub hw
      rw [← hxw, e.symm_apply_apply]; exact hx
    rw [← hF'', h (e.symm '' S') (e.symm '' F') hfrag hsub']

end Iso

/-- On a finite vertex type, every fragment contains an end. -/
theorem IsFragment.exists_isEnd_subset [Finite V] {S F : Set V} (h : G.IsFragment S F) :
    ∃ S' F' : Set V, G.IsEnd S' F' ∧ F' ⊆ F := by
  suffices ∀ n : ℕ, ∀ S F : Set V, F.ncard ≤ n → G.IsFragment S F →
      ∃ S' F' : Set V, G.IsEnd S' F' ∧ F' ⊆ F from this F.ncard S F le_rfl h
  intro n
  induction n with
  | zero =>
    intro S F hcard hF
    have hpos : 0 < F.ncard := (Set.ncard_pos (Set.toFinite F)).2 hF.1.2.1
    omega
  | succ n ih =>
    intro S F hcard hF
    by_cases hmin : ∀ S' F', G.IsFragment S' F' → F' ⊆ F → F' = F
    · exact ⟨S, F, ⟨hF, hmin⟩, Set.Subset.rfl⟩
    · push Not at hmin
      obtain ⟨S₁, F₁, hF₁, hsub, hne⟩ := hmin
      have hlt : F₁.ncard < F.ncard :=
        Set.ncard_lt_ncard ⟨hsub, fun h ↦ hne (Set.Subset.antisymm hsub h)⟩ (Set.toFinite F)
      obtain ⟨S', F', hEnd, hsub'⟩ := ih S₁ F₁ (by omega) hF₁
      exact ⟨S', F', hEnd, hsub'.trans hsub⟩

/-- Every non-complete finite simple graph admits an end. -/
theorem exists_isEnd_of_ne_top [Finite V] (hne : G ≠ ⊤) : ∃ S F : Set V, G.IsEnd S F := by
  obtain ⟨S, F, hF⟩ := exists_isFragment_of_ne_top hne
  obtain ⟨S', F', hEnd, _⟩ := hF.exists_isEnd_subset
  exact ⟨S', F', hEnd⟩

/-- Every non-complete finite simple graph admits two ends with disjoint interiors. -/
theorem exists_two_disjoint_isEnd_of_ne_top [Finite V] (hne : G ≠ ⊤) :
    ∃ S₁ F₁ S₂ F₂ : Set V, G.IsEnd S₁ F₁ ∧ G.IsEnd S₂ F₂ ∧ Disjoint F₁ F₂ := by
  obtain ⟨S₁, F₁, hEnd₁⟩ := exists_isEnd_of_ne_top hne
  obtain ⟨S₂, F₂, hEnd₂, hsub₂⟩ := hEnd₁.1.compl.exists_isEnd_subset
  exact ⟨S₁, F₁, S₂, F₂, hEnd₁, hEnd₂,
    Set.disjoint_left.2 fun _ hv₁ hv₂ ↦ hsub₂ hv₂ (Or.inr hv₁)⟩

/-- The subgraph induced by an end is always connected. -/
theorem IsEnd.connected_induce {S F : Set V} (h : G.IsEnd S F) : (G.induce F).Connected := by
  refine (connected_iff _).2 ⟨?_, let ⟨u, hu⟩ := h.1.1.2.1; ⟨⟨u, hu⟩⟩⟩
  by_contra hnp
  unfold Preconnected at hnp; push Not at hnp
  obtain ⟨u, ⟨v, hv⟩, huv⟩ := hnp
  let F₁ : Set V := {w | ∃ hw : w ∈ F, (G.induce F).Reachable u ⟨w, hw⟩}
  have hsub : F₁ ⊆ F := fun _ hw ↦ hw.1
  have hF₁ : G.IsFragment S F₁ := by
    refine ⟨⟨Disjoint.mono_left hsub h.1.1.1, ⟨u.val, u.property, .rfl⟩, ?_, ?_⟩, h.1.2⟩
    · obtain ⟨z, hz⟩ := h.1.1.2.2.1
      exact ⟨z, fun hmem ↦ hmem.elim (fun hS ↦ hz (Or.inl hS)) (fun h1 ↦ hz (Or.inr (hsub h1)))⟩
    · rintro w ⟨hw₁, x, ⟨hxF, hux⟩, hadj⟩
      by_cases hwF : w ∈ F
      · exact (hw₁ ⟨hwF, hux.trans (Adj.reachable hadj)⟩).elim
      · exact h.1.1.2.2.2 ⟨hwF, x, hxF, hadj⟩
  have hv₁ : v ∈ F₁ := (h.2 S F₁ hF₁ hsub) ▸ hv
  exact huv hv₁.2

/-! ### 7. Five Major Reusable Connectivity Theorems -/

/-- **Multi-vertex expansion lemma.** If deleting a vertex set `Q` leaves a `k`-vertex-connected
graph and every vertex of `Q` has at least `k` neighbors outside `Q`, then `G` itself is
`k`-vertex-connected. -/
theorem isVertexConnected_of_induce_compl {Q : Set V}
    (hconn : (G.induce Qᶜ).IsVertexConnected k)
    (hdeg : ∀ u ∈ Q, k ≤ (G.neighborSet u \ Q).encard) :
    G.IsVertexConnected k := by
  refine isVertexConnected_iff.2 ⟨?_, fun s hs ↦ ?_⟩
  · grw [hconn.add_one_le_card, ENat.card_coe_set_eq]; exact Set.encard_le_card
  have hreach_outside (a b : ↥sᶜ) (ha : a.val ∉ Q) (hb : b.val ∉ Q) :
      (G.induce sᶜ).Reachable a b := by
    have hs' : (Qᶜ ↓∩ s).encard < k :=
      (Set.encard_preimage_val_le_encard_right _ _).trans_lt hs
    have hr :=
      isVertexReachable_def.1 (hconn.isVertexReachable ⟨a.val, ha⟩ ⟨b.val, hb⟩)
        hs' a.property b.property
    let φ : (G.induce Qᶜ).induce (Qᶜ ↓∩ s)ᶜ →g G.induce sᶜ :=
      induceHom (Embedding.induce Qᶜ).toHom fun _ hy ↦ by simpa using hy
    exact hr.map φ
  have hstep (a : ↥sᶜ) : ∃ c : ↥sᶜ, c.val ∉ Q ∧ (G.induce sᶜ).Reachable a c := by
    by_cases ha : a.val ∈ Q
    · obtain ⟨w, ⟨hwN, hwQ⟩, hws⟩ : ∃ w ∈ G.neighborSet a.val \ Q, w ∉ s := by
        by_contra! hsub
        exact ((hdeg a.val ha).trans (Set.encard_le_encard hsub)).not_gt hs
      exact ⟨⟨w, hws⟩, hwQ, Adj.reachable hwN⟩
    · exact ⟨a, ha, .rfl⟩
  intro a b
  obtain ⟨c, hc, hac⟩ := hstep a
  obtain ⟨d, hd, hbd⟩ := hstep b
  exact hac.trans ((hreach_outside c d hc hd).trans hbd.symm)

/-- Internal helper for Mader's completion lemmas: if deleting `T` from
`(G.cliqueComplete S)[F ∪ S]` disconnects it while some vertex `s₀ ∈ S` survives outside `T`, then
some component disjoint from `S` forms a semifragment of `G` with separator `Subtype.val '' T`
contained in `F`. -/
private theorem exists_semifragment_subset_of_not_preconnected_cliqueComplete
    {S F : Set V} {T : Set ↥(F ∪ S)} (hF : G.IsSemifragment S F)
    {s₀ : V} (hs₀S : s₀ ∈ S) (hs₀T : s₀ ∉ Subtype.val '' T)
    (hnp : ¬ (((G.cliqueComplete S).induce (F ∪ S)).induce Tᶜ).Preconnected) :
    ∃ A : Set V, G.IsSemifragment (Subtype.val '' T) A ∧ A ⊆ F := by
  let H := (G.cliqueComplete S).induce (F ∪ S)
  let s₀' : ↥(Tᶜ : Set ↥(F ∪ S)) := ⟨⟨s₀, Or.inr hs₀S⟩, fun hmem ↦ hs₀T ⟨_, hmem, rfl⟩⟩
  have ⟨x, hx⟩ : ∃ x : ↥(Tᶜ : Set ↥(F ∪ S)), ¬ (H.induce Tᶜ).Reachable s₀' x := by
    by_contra! hall; exact hnp fun a b ↦ (hall a).symm.trans (hall b)
  let A : Set V :=
    {w | ∃ (hwFS : w ∈ F ∪ S) (hwT : (⟨w, hwFS⟩ : ↥(F ∪ S)) ∉ T),
      (H.induce Tᶜ).Reachable x ⟨⟨w, hwFS⟩, hwT⟩}
  have hAS : Disjoint A S := by
    refine Set.disjoint_left.2 fun w ⟨hwFS, hwT, hxw⟩ hwS ↦ hx ?_
    have hadj : (H.induce Tᶜ).Reachable s₀' ⟨⟨w, hwFS⟩, hwT⟩ := by
      by_cases heq : s₀ = w
      · exact (show s₀' = ⟨⟨w, hwFS⟩, hwT⟩ from Subtype.ext (Subtype.ext heq)) ▸ .rfl
      · exact Adj.reachable (Or.inr ⟨heq, hs₀S, hwS⟩)
    exact hadj.trans hxw.symm
  have hAF : A ⊆ F := fun w hw ↦ hw.1.resolve_right (Set.disjoint_left.1 hAS hw)
  refine ⟨A, ⟨?_, ⟨x.val.val, x.val.property, x.property, .rfl⟩, ?_, ?_⟩, hAF⟩
  · refine Set.disjoint_left.2 fun w ⟨hwFS, hwT, _⟩ ⟨y, hyT, hyw⟩ ↦ ?_
    have heq : (⟨w, hwFS⟩ : ↥(F ∪ S)) = y := Subtype.ext hyw.symm
    exact hwT (heq ▸ hyT)
  · exact ⟨s₀, fun hmem ↦ hmem.elim hs₀T (fun hA ↦ Set.disjoint_left.1 hAS hA hs₀S)⟩
  · rintro v ⟨hvA, u, ⟨huFS, huT, hxu⟩, hadj⟩
    have hvFS : v ∈ F ∪ S := hF.mem_or_mem_of_adj (hAF ⟨huFS, huT, hxu⟩) hadj
    by_contra hvT
    have hvT' : (⟨v, hvFS⟩ : ↥(F ∪ S)) ∉ T := fun h ↦ hvT ⟨_, h, rfl⟩
    have hadj' : (H.induce Tᶜ).Adj ⟨⟨u, huFS⟩, huT⟩ ⟨⟨v, hvFS⟩, hvT'⟩ := Or.inl hadj
    exact hvA ⟨hvFS, hvT', hxu.trans hadj'.reachable⟩

/-- **Mader's completion lemma (fragment form).** For any fragment `(S, F)` of `G`, completing `S`
to a clique in the induced subgraph on `F ∪ S` yields a `G.vertexConnectivity`-vertex-connected
graph. -/
theorem IsFragment.isVertexConnected_cliqueComplete_induce {S F : Set V}
    (hF : G.IsFragment S F) :
    ((G.cliqueComplete S).induce (F ∪ S)).IsVertexConnected G.vertexConnectivity := by
  refine isVertexConnected_iff.2 ⟨?_, fun T hT ↦ ?_⟩
  · rw [ENat.card_coe_set_eq, Set.encard_union_eq hF.1.1, hF.2, add_comm F.encard]
    exact add_le_add le_rfl (Set.one_le_encard_iff_nonempty.2 hF.1.2.1)
  · by_contra hnp
    have hT' : (Subtype.val '' T).encard < S.encard := by
      rwa [Subtype.val_injective.encard_image, hF.2]
    have ⟨s₀, hs₀S, hs₀T⟩ : ∃ s₀ ∈ S, s₀ ∉ Subtype.val '' T := by
      by_contra! hsub; exact hT'.not_ge (Set.encard_le_encard hsub)
    obtain ⟨A, hA, -⟩ :=
      exists_semifragment_subset_of_not_preconnected_cliqueComplete hF.1 hs₀S hs₀T hnp
    have hle := hA.isVertexCut.vertexConnectivity_le
    rw [Subtype.val_injective.encard_image] at hle
    exact hT.not_ge hle

/-- **Mader's completion lemma (end form).** For any end `(S, F)` of a graph of finite vertex
connectivity `n` with `2 ≤ F.encard`, completing `S` to a clique in the induced subgraph on
`F ∪ S` yields an `(n + 1)`-vertex-connected graph. -/
theorem IsEnd.isVertexConnected_succ_cliqueComplete_induce {S F : Set V} {n : ℕ}
    (hn : G.vertexConnectivity = n) (hF : G.IsEnd S F) (hcard : 2 ≤ F.encard) :
    ((G.cliqueComplete S).induce (F ∪ S)).IsVertexConnected (n + 1 : ℕ) := by
  refine isVertexConnected_iff.2 ⟨?_, fun T hT ↦ ?_⟩
  · rw [ENat.card_coe_set_eq, Set.encard_union_eq hF.1.1.1, hF.1.2.trans hn]
    have h1 : ((n + 1 : ℕ) : ℕ∞) + 1 = 2 + (n : ℕ∞) := by norm_cast; omega
    rw [h1]
    exact add_le_add hcard le_rfl
  · by_cases hlt : T.encard < n
    · exact (isVertexConnected_iff.1 (hn ▸ hF.1.isVertexConnected_cliqueComplete_induce)).2 hlt
    · have hTeq : T.encard = n :=
        le_antisymm (Order.le_of_lt_add_one (by simpa using hT)) (not_lt.1 hlt)
      have hTval : (Subtype.val '' T).encard = n := by
        rw [Subtype.val_injective.encard_image, hTeq]
      have hSval : S.encard = n := hF.1.2.trans hn
      have hSfin : S.Finite := Set.finite_of_encard_eq_coe hSval
      by_cases hsub : S ⊆ Subtype.val '' T
      · have hTeqS : Subtype.val '' T = S :=
          (hSfin.eq_of_subset_of_encard_le hsub (by rw [hTval, hSval])).symm
        let e₁ : (((G.cliqueComplete S).induce (F ∪ S)).induce Tᶜ) ≃g
            (G.cliqueComplete S).induce ((F ∪ S) \ Subtype.val '' T) :=
          { toFun x := ⟨x.val.val, x.val.property,
              fun ⟨y, hy, hyx⟩ ↦ x.property (Subtype.ext hyx ▸ hy)⟩
            invFun y := ⟨⟨y.val, y.property.1⟩, fun h ↦ y.property.2 ⟨_, h, rfl⟩⟩
            left_inv _ := by ext; rfl
            right_inv _ := by ext; rfl
            map_rel_iff' := Iff.rfl }
        have hdiff : (F ∪ S) \ Subtype.val '' T = F := by
          rw [hTeqS]; ext x; simp only [Set.mem_sdiff, Set.mem_union]
          exact ⟨fun ⟨hx, hxS⟩ ↦ hx.resolve_right hxS,
            fun hxF ↦ ⟨Or.inl hxF, Set.disjoint_left.1 hF.1.1.1 hxF⟩⟩
        have hpre : ((G.cliqueComplete S).induce F).Preconnected := by
          rw [induce_cliqueComplete_of_disjoint hF.1.1.1]
          exact hF.connected_induce.preconnected
        let e : (((G.cliqueComplete S).induce (F ∪ S)).induce Tᶜ) ≃g
            (G.cliqueComplete S).induce F := e₁.trans (induceEqIso _ hdiff)
        intro a b
        have hr := (hpre (e a) (e b)).map e.symm.toHom
        exact (e.symm_apply_apply a ▸ e.symm_apply_apply b ▸ hr : _)
      · obtain ⟨s₀, hs₀S, hs₀T⟩ := Set.not_subset.1 hsub
        by_contra hnp
        obtain ⟨A, hA, hAF⟩ :=
          exists_semifragment_subset_of_not_preconnected_cliqueComplete hF.1.1 hs₀S hs₀T hnp
        have hAeq : A = F := hF.2 _ _ ⟨hA, hTval.trans hn.symm⟩ hAF
        have hdisjF : Disjoint F (Subtype.val '' T) := hAeq ▸ hA.1
        have hTsubS : Subtype.val '' T ⊆ S := by
          rintro v ⟨y, hyT, rfl⟩
          exact y.property.resolve_left fun hyF ↦ Set.disjoint_left.1 hdisjF hyF ⟨y, hyT, rfl⟩
        have hTfin : (Subtype.val '' T).Finite := Set.finite_of_encard_eq_coe hTval
        have hTeqS : Subtype.val '' T = S :=
          hTfin.eq_of_subset_of_encard_le hTsubS (by rw [hTval, hSval])
        exact hs₀T (hTeqS.symm ▸ hs₀S)

/-- **Sub-end lemma.** If `(S, F)` is an end of a finite simple graph `G` with
`G.vertexConnectivity = n` and deleting a nonempty proper subset `W ⊂ F` preserves
`n`-vertex-connectivity, then `G.induce Wᶜ` still has vertex connectivity `n` and admits an end
`(S', F')` contained in `F \ W` that meets the external neighborhood of `W`. -/
theorem IsEnd.exists_isEnd_induce_compl [Finite V] {S F W : Set V} {n : ℕ}
    (hn : G.vertexConnectivity = n) (hF : G.IsEnd S F)
    (hW : W.Nonempty) (hWF : W ⊂ F) (hconn : (G.induce Wᶜ).IsVertexConnected n) :
    (G.induce Wᶜ).vertexConnectivity = n ∧
      ∃ S' F' : Set ↥Wᶜ, (G.induce Wᶜ).IsEnd S' F' ∧
        Subtype.val '' F' ⊆ F \ W ∧
        (G.externalNeighborSet W ∩ Subtype.val '' F').Nonempty := by
  have : Nonempty ↥Wᶜ := hconn.nonempty
  let S₀ : Set ↥Wᶜ := Subtype.val ⁻¹' S
  let F₀ : Set ↥Wᶜ := Subtype.val ⁻¹' (F \ W)
  have hSsub : S ⊆ Wᶜ := fun _ hxS hxW ↦ Set.disjoint_left.1 hF.1.1.1 (hWF.1 hxW) hxS
  have hS₀_img : Subtype.val '' S₀ = S :=
    Set.image_preimage_eq_iff.2 (by rw [Subtype.range_coe]; exact hSsub)
  have hS₀_card : S₀.encard = n := by
    rw [← Subtype.val_injective.encard_image, hS₀_img, hF.1.2, hn]
  have hsemi₀ : (G.induce Wᶜ).IsSemifragment S₀ F₀ := by
    refine ⟨Set.disjoint_left.2 fun _ hxF hxS ↦ Set.disjoint_left.1 hF.1.1.1 hxF.1 hxS,
      ?_, ?_, ?_⟩
    · obtain ⟨x, hxF, hxW⟩ := Set.exists_of_ssubset hWF
      exact ⟨⟨x, hxW⟩, hxF, hxW⟩
    · obtain ⟨y, hy⟩ := hF.1.1.2.2.1
      have hyW : y ∉ W := fun h ↦ hy (Or.inr (hWF.1 h))
      exact ⟨⟨y, hyW⟩, fun hmem ↦ hmem.elim (fun hS ↦ hy (Or.inl hS)) (fun hF ↦ hy (Or.inr hF.1))⟩
    · rintro v ⟨hvF₀, u, huF₀, hadj⟩
      exact hF.1.1.2.2.2 ⟨fun h ↦ hvF₀ ⟨h, v.property⟩, u.val, huF₀.1, hadj⟩
  have hvc : (G.induce Wᶜ).vertexConnectivity = n :=
    le_antisymm (hsemi₀.isVertexCut.vertexConnectivity_le.trans_eq hS₀_card)
      ((isVertexConnected_iff_le_vertexConnectivity n).1 hconn)
  have hfrag₀ : (G.induce Wᶜ).IsFragment S₀ F₀ := ⟨hsemi₀, hS₀_card.trans hvc.symm⟩
  obtain ⟨S', F', hEnd', hsub'⟩ := hfrag₀.exists_isEnd_subset
  have hF'_sub : Subtype.val '' F' ⊆ F \ W := by rintro _ ⟨x, hx, rfl⟩; exact hsub' hx
  refine ⟨hvc, S', F', hEnd', hF'_sub, ?_⟩
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  have hsemi : G.IsSemifragment (Subtype.val '' S') (Subtype.val '' F') := by
    refine ⟨(Set.disjoint_image_iff Subtype.val_injective).2 hEnd'.1.1.1,
      hEnd'.1.1.2.1.image _, ?_, ?_⟩
    · obtain ⟨w, hwW⟩ := hW
      exact ⟨w, fun hmem ↦ hmem.elim
        (fun ⟨x, _, hxw⟩ ↦ x.property (hxw.symm ▸ hwW))
        (fun ⟨x, _, hxw⟩ ↦ x.property (hxw.symm ▸ hwW))⟩
    · rintro v ⟨hvF', _, ⟨u, huF', rfl⟩, hadj⟩
      by_cases hvW : v ∈ W
      · have hmem : u.val ∈ G.externalNeighborSet W ∩ Subtype.val '' F' :=
          ⟨⟨u.property, v, hvW, hadj.symm⟩, u, huF', rfl⟩
        rw [hdisj] at hmem; exact False.elim hmem
      · exact ⟨⟨v, hvW⟩, hEnd'.1.1.2.2.2 ⟨fun h ↦ hvF' ⟨_, h, rfl⟩, u, huF', hadj⟩, rfl⟩
  have hfrag : G.IsFragment (Subtype.val '' S') (Subtype.val '' F') :=
    ⟨hsemi, by rw [Subtype.val_injective.encard_image, hEnd'.1.2, hvc, hn]⟩
  have heq : Subtype.val '' F' = F := hF.2 _ _ hfrag (hF'_sub.trans Set.sdiff_subset)
  obtain ⟨w, hwW⟩ := hW
  exact (hF'_sub (heq.symm ▸ hWF.1 hwW)).2 hwW

/-- Internal counting bound for the common-component lemma: for a semifragment `(S, A)` with
`G⟨S⟩[A ∪ S]` being `n`-vertex-connected, every connected component `X` of `G[A \ S']` sends at
least `n - |S' ∩ A| - |S' ∩ S|` edges into `S \ S'`. -/
private theorem ncard_externalNeighborSet_inter_ge_of_cliqueComplete [Finite V]
    {S A S' : Set V} {n : ℕ}
    (hS : S.ncard = n) (hA : G.IsSemifragment S A)
    (hAconn : ((G.cliqueComplete S).induce (A ∪ S)).IsVertexConnected n)
    {x : ↥(A \ S')} :
    let X : Set V := {w | ∃ hw : w ∈ A \ S', (G.induce (A \ S')).Reachable x ⟨w, hw⟩}
    n ≤ (S' ∩ A).ncard + (S' ∩ S).ncard + (G.externalNeighborSet X ∩ (S \ S')).ncard := by
  intro X
  let N : Set V := G.externalNeighborSet X ∩ (S \ S')
  let T : Set V := (S' ∩ A) ∪ (S' ∩ S) ∪ N
  have hXA : X ⊆ A := fun _ hw ↦ hw.1.1
  have hXT : Disjoint X T := by
    refine Set.disjoint_left.2 fun v hvX hvT ↦ ?_
    rcases hvT with (⟨hvS', _⟩ | ⟨hvS', _⟩) | ⟨_, hvS, _⟩
    · exact hvX.1.2 hvS'
    · exact hvX.1.2 hvS'
    · exact Set.disjoint_left.1 hA.1 (hXA hvX) hvS
  have hT_sub : T ⊆ A ∪ S := by
    rintro v ((⟨_, hvA⟩ | ⟨_, hvS⟩) | ⟨_, hvS, _⟩)
    · exact Or.inl hvA
    · exact Or.inr hvS
    · exact Or.inr hvS
  have hT_card : T.ncard ≤ (S' ∩ A).ncard + (S' ∩ S).ncard + N.ncard :=
    (Set.ncard_union_le _ _).trans (add_le_add (Set.ncard_union_le _ _) le_rfl)
  by_cases hrem : ((A ∪ S) \ (T ∪ X)).Nonempty
  · let T' : Set ↥(A ∪ S) := Subtype.val ⁻¹' T
    let X' : Set ↥(A ∪ S) := Subtype.val ⁻¹' X
    have hT'_img : Subtype.val '' T' = T :=
      Set.image_preimage_eq_iff.2 (by rw [Subtype.range_coe]; exact hT_sub)
    have hsemi : ((G.cliqueComplete S).induce (A ∪ S)).IsSemifragment T' X' := by
      refine ⟨Set.disjoint_left.2 fun _ hvX hvT ↦ Set.disjoint_left.1 hXT hvX hvT,
        ⟨⟨x.val, Or.inl x.property.1⟩, x.property, .rfl⟩, ?_, ?_⟩
      · obtain ⟨w, hwAS, hwTX⟩ := hrem
        exact ⟨⟨w, hwAS⟩, fun hmem ↦ hwTX (hmem.elim Or.inl Or.inr)⟩
      · rintro v ⟨hvX', u, huX', hadj⟩
        have hadjG : G.Adj u.val v.val :=
          (cliqueComplete_adj_of_notMem (Set.disjoint_left.1 hA.1 (hXA huX'))).1 hadj
        rcases v.property with hvA | hvS
        · by_cases hvS' : v.val ∈ S'
          · exact Or.inl (Or.inl ⟨hvS', hvA⟩)
          · exact (hvX' ⟨⟨hvA, hvS'⟩, huX'.2.trans (Adj.reachable hadjG)⟩).elim
        · by_cases hvS' : v.val ∈ S'
          · exact Or.inl (Or.inr ⟨hvS', hvS⟩)
          · exact Or.inr ⟨⟨hvX', u.val, huX', hadjG⟩, hvS, hvS'⟩
    have hle : (n : ℕ∞) ≤ T'.encard := hsemi.le_encard_of_isVertexConnected hAconn
    rw [← Subtype.val_injective.encard_image, hT'_img, ← Set.coe_ncard_eq_encard] at hle
    exact (Nat.cast_le.1 hle).trans hT_card
  · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hrem
    have hSsubN : S \ S' ⊆ N := by
      intro s ⟨hsS, hsS'⟩
      rcases hrem (Or.inr hsS) with ((⟨h, _⟩ | ⟨h, _⟩) | hN) | hX
      · exact (hsS' h).elim
      · exact (hsS' h).elim
      · exact hN
      · exact (Set.disjoint_left.1 hA.1 (hXA hX) hsS).elim
    have hSpart : (S' ∩ S).ncard + (S \ S').ncard = n := by
      have hunion : (S' ∩ S) ∪ (S \ S') = S := by ext v; by_cases hv : v ∈ S' <;> simp [hv]
      have hdisj : Disjoint (S' ∩ S) (S \ S') := Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.1
      rw [← Set.ncard_union_eq hdisj, hunion, hS]
    have hNge : (S \ S').ncard ≤ N.ncard := Set.ncard_le_ncard hSsubN (Set.toFinite N)
    change n ≤ (S' ∩ A).ncard + (S' ∩ S).ncard + N.ncard
    omega

/-- **Crossing / common-component lemma.** If `(S, A)` is a semifragment of a finite graph `G` with
`|S| = n`, `|A| ≥ n`, `|(S ∪ A)ᶜ| ≥ n`, and both clique-completed sides `G⟨S⟩[A ∪ S]` and
`G⟨S⟩[(S ∪ A)ᶜ ∪ S]` are `n`-vertex-connected, then after deleting any set `S'` of fewer than `n`
vertices, all remaining vertices outside `S` lie in a single connected component of `G.induce S'ᶜ`.
-/
theorem IsSemifragment.exists_connectedComponent_superset [Finite V]
    {S A : Set V} {n : ℕ}
    (hS : S.ncard = n) (hA : G.IsSemifragment S A)
    (hAcard : n ≤ A.ncard) (hBcard : n ≤ (S ∪ A)ᶜ.ncard)
    (hAconn : ((G.cliqueComplete S).induce (A ∪ S)).IsVertexConnected n)
    (hBconn : ((G.cliqueComplete S).induce ((S ∪ A)ᶜ ∪ S)).IsVertexConnected n) :
    ∀ S' : Set V, S'.ncard < n →
      ∃ c : (G.induce S'ᶜ).ConnectedComponent,
        ∀ u : ↥S'ᶜ, u.val ∈ A ∪ (S ∪ A)ᶜ → (G.induce S'ᶜ).connectedComponentMk u = c := by
  intro S' hS'
  let B : Set V := (S ∪ A)ᶜ
  have hB : G.IsSemifragment S B := hA.compl
  have hreach_AB : ∀ (a : ↥(A \ S')) (b : ↥(B \ S')),
      (G.induce S'ᶜ).Reachable ⟨a.val, a.property.2⟩ ⟨b.val, b.property.2⟩ := by
    intro a b
    let X : Set V := {w | ∃ hw : w ∈ A \ S', (G.induce (A \ S')).Reachable a ⟨w, hw⟩}
    let Y : Set V := {w | ∃ hw : w ∈ B \ S', (G.induce (B \ S')).Reachable b ⟨w, hw⟩}
    let NX : Set V := G.externalNeighborSet X ∩ (S \ S')
    let NY : Set V := G.externalNeighborSet Y ∩ (S \ S')
    have hX : n ≤ (S' ∩ A).ncard + (S' ∩ S).ncard + NX.ncard :=
      ncard_externalNeighborSet_inter_ge_of_cliqueComplete hS hA hAconn (x := a)
    have hY : n ≤ (S' ∩ B).ncard + (S' ∩ S).ncard + NY.ncard :=
      ncard_externalNeighborSet_inter_ge_of_cliqueComplete hS hB hBconn (x := b)
    have hS'part : (S' ∩ A).ncard + (S' ∩ S).ncard + (S' ∩ B).ncard = S'.ncard := by
      have hAB : Disjoint (S' ∩ A) (S' ∩ S) :=
        Set.disjoint_left.2 fun _ h1 h2 ↦ Set.disjoint_left.1 hA.1 h1.2 h2.2
      have hBdisj : Disjoint ((S' ∩ A) ∪ (S' ∩ S)) (S' ∩ B) := by
        refine Set.disjoint_left.2 fun _ h1 h2 ↦ ?_
        rcases h1 with ⟨_, h1A⟩ | ⟨_, h1S⟩
        · exact h2.2 (Or.inr h1A)
        · exact h2.2 (Or.inl h1S)
      have hunion : ((S' ∩ A) ∪ (S' ∩ S)) ∪ (S' ∩ B) = S' := by
        ext v; by_cases hvS : v ∈ S <;> by_cases hvA : v ∈ A <;> simp [B, hvS, hvA]
      rw [← Set.ncard_union_eq hAB, ← Set.ncard_union_eq hBdisj, hunion]
    have hSpart : (S' ∩ S).ncard + (S \ S').ncard = n := by
      have hunion : (S' ∩ S) ∪ (S \ S') = S := by ext v; by_cases hv : v ∈ S' <;> simp [hv]
      have hdisj : Disjoint (S' ∩ S) (S \ S') := Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.1
      rw [← Set.ncard_union_eq hdisj, hunion, hS]
    have hunion_le : (NX ∪ NY).ncard ≤ (S \ S').ncard :=
      Set.ncard_le_ncard (Set.union_subset Set.inter_subset_right Set.inter_subset_right)
        (Set.toFinite _)
    have hadd := Set.ncard_union_add_ncard_inter NX NY
    have hinter_pos : 0 < (NX ∩ NY).ncard := by omega
    obtain ⟨s, ⟨⟨_, u, huX, hus⟩, _, hsS'⟩, ⟨_, v, hvY, hvs⟩, _⟩ :=
      (Set.ncard_pos (Set.toFinite _)).1 hinter_pos
    have hsubA : A \ S' ⊆ S'ᶜ := fun _ h ↦ h.2
    have hsubB : B \ S' ⊆ S'ᶜ := fun _ h ↦ h.2
    have hrA : (G.induce S'ᶜ).Reachable ⟨a.val, a.property.2⟩ ⟨u, huX.1.2⟩ :=
      huX.2.map (G.induceHomOfLE hsubA).toHom
    have hrB : (G.induce S'ᶜ).Reachable ⟨b.val, b.property.2⟩ ⟨v, hvY.1.2⟩ :=
      hvY.2.map (G.induceHomOfLE hsubB).toHom
    have hrus : (G.induce S'ᶜ).Reachable ⟨u, huX.1.2⟩ ⟨s, hsS'⟩ := Adj.reachable hus
    have hrsv : (G.induce S'ᶜ).Reachable ⟨s, hsS'⟩ ⟨v, hvY.1.2⟩ := Adj.reachable hvs.symm
    exact hrA.trans (hrus.trans (hrsv.trans hrB.symm))
  obtain ⟨a₀, ha₀A, ha₀S'⟩ : ∃ a₀ ∈ A, a₀ ∉ S' := by
    by_contra! hsub; exact hS'.not_ge (hAcard.trans (Set.ncard_le_ncard hsub (Set.toFinite _)))
  obtain ⟨b₀, hb₀B, hb₀S'⟩ : ∃ b₀ ∈ B, b₀ ∉ S' := by
    by_contra! hsub; exact hS'.not_ge (hBcard.trans (Set.ncard_le_ncard hsub (Set.toFinite _)))
  refine ⟨(G.induce S'ᶜ).connectedComponentMk ⟨b₀, hb₀S'⟩, fun u hu ↦ ConnectedComponent.sound ?_⟩
  rcases hu with huA | huB
  · exact hreach_AB ⟨u.val, huA, u.property⟩ ⟨b₀, hb₀B, hb₀S'⟩
  · exact (hreach_AB ⟨a₀, ha₀A, ha₀S'⟩ ⟨u.val, huB, u.property⟩).symm.trans
      (hreach_AB ⟨a₀, ha₀A, ha₀S'⟩ ⟨b₀, hb₀B, hb₀S'⟩)

/-- Reachability corollary of the crossing / common-component lemma: under the same hypotheses, any
two vertices remaining outside `S ∪ S'` are mutually reachable in `G.induce S'ᶜ`. -/
theorem IsSemifragment.reachable_induce_compl_of_notMem [Finite V]
    {S A S' : Set V} {n : ℕ}
    (hS : S.ncard = n) (hA : G.IsSemifragment S A)
    (hAcard : n ≤ A.ncard) (hBcard : n ≤ (S ∪ A)ᶜ.ncard)
    (hAconn : ((G.cliqueComplete S).induce (A ∪ S)).IsVertexConnected n)
    (hBconn : ((G.cliqueComplete S).induce ((S ∪ A)ᶜ ∪ S)).IsVertexConnected n)
    (hS' : S'.ncard < n) {u v : ↥S'ᶜ} (hu : u.val ∉ S) (hv : v.val ∉ S) :
    (G.induce S'ᶜ).Reachable u v := by
  obtain ⟨c, hc⟩ := hA.exists_connectedComponent_superset hS hAcard hBcard hAconn hBconn S' hS'
  have hmem : ∀ w : V, w ∉ S → w ∈ A ∪ (S ∪ A)ᶜ := fun w hw ↦
    by_cases (fun h : w ∈ A ↦ Or.inl h) (fun h ↦ Or.inr fun hm ↦ hm.elim hw h)
  exact ConnectedComponent.exact ((hc u (hmem u.val hu)).trans (hc v (hmem v.val hv)).symm)

/-- **Adjoining vertices outside an end.** If `(S, F)` is an end of `G.induce Qᶜ` with vertex
connectivity `n`, every vertex of `Q` has at least `n` neighbors outside `Q`, and no vertex of `Q`
is adjacent to any vertex of `F`, then `G` still has vertex connectivity `n` and
`(Subtype.val '' S, Subtype.val '' F)` is an end of `G`. -/
theorem isEnd_of_induce_compl [Finite V] {Q : Set V} {S F : Set ↥Qᶜ} {n : ℕ}
    (hn : (G.induce Qᶜ).vertexConnectivity = n)
    (hEnd : (G.induce Qᶜ).IsEnd S F)
    (hdeg : ∀ q ∈ Q, n ≤ (G.neighborSet q \ Q).ncard)
    (hnadj : ∀ q ∈ Q, ∀ x ∈ F, ¬ G.Adj q x.val) :
    G.vertexConnectivity = n ∧ G.IsEnd (Subtype.val '' S) (Subtype.val '' F) := by
  have : Nonempty ↥Qᶜ := let ⟨x, _⟩ := hEnd.1.1.2.1; ⟨x⟩
  have : Nonempty V := ⟨(Classical.arbitrary ↥Qᶜ).val⟩
  have hconn' : (G.induce Qᶜ).IsVertexConnected n :=
    (isVertexConnected_iff_le_vertexConnectivity n).2 hn.symm.le
  have hdeg' : ∀ q ∈ Q, (n : ℕ∞) ≤ (G.neighborSet q \ Q).encard := fun q hq ↦ by
    rw [← Set.coe_ncard_eq_encard]; exact_mod_cast hdeg q hq
  have hconn : G.IsVertexConnected n := isVertexConnected_of_induce_compl hconn' hdeg'
  have hsemi₀ : G.IsSemifragment (Subtype.val '' S) (Subtype.val '' F) := by
    refine ⟨(Set.disjoint_image_iff Subtype.val_injective).2 hEnd.1.1.1,
      hEnd.1.1.2.1.image _, ?_, ?_⟩
    · obtain ⟨z, hz⟩ := hEnd.1.1.2.2.1
      refine ⟨z.val, fun hmem ↦ hmem.elim
        (fun ⟨_, hyS, hyz⟩ ↦ hz (Or.inl (Subtype.ext hyz ▸ hyS)))
        (fun ⟨_, hyF, hyz⟩ ↦ hz (Or.inr (Subtype.ext hyz ▸ hyF)))⟩
    · rintro v ⟨hvF, _, ⟨x, hxF, rfl⟩, hadj⟩
      have hvQ : v ∉ Q := fun hvQ ↦ hnadj v hvQ x hxF hadj.symm
      exact ⟨⟨v, hvQ⟩, hEnd.1.1.2.2.2 ⟨fun h ↦ hvF ⟨_, h, rfl⟩, x, hxF, hadj⟩, rfl⟩
  have hS₀_card : (Subtype.val '' S).encard = n := by
    rw [Subtype.val_injective.encard_image, hEnd.1.2, hn]
  have hvc : G.vertexConnectivity = n :=
    le_antisymm (hsemi₀.isVertexCut.vertexConnectivity_le.trans_eq hS₀_card)
      ((isVertexConnected_iff_le_vertexConnectivity n).1 hconn)
  refine ⟨hvc, ⟨hsemi₀, hS₀_card.trans hvc.symm⟩, fun S₁ F₁ h₁ hsub ↦ ?_⟩
  have hF₁Q : F₁ ⊆ Qᶜ := hsub.trans fun _ ⟨x, _, hxv⟩ ↦ hxv ▸ x.property
  have hS₁Q : S₁ ⊆ Qᶜ := by
    intro v hvS₁ hvQ
    rw [← h₁.externalNeighborSet_eq (Set.toFinite S₁)] at hvS₁
    obtain ⟨_, u, huF₁, hadj⟩ := hvS₁
    obtain ⟨x, hxF, rfl⟩ := hsub huF₁
    exact hnadj v hvQ x hxF hadj.symm
  let S₁' : Set ↥Qᶜ := Subtype.val ⁻¹' S₁
  let F₁' : Set ↥Qᶜ := Subtype.val ⁻¹' F₁
  have hS₁'_img : Subtype.val '' S₁' = S₁ :=
    Set.image_preimage_eq_iff.2 (by rw [Subtype.range_coe]; exact hS₁Q)
  have hF₁'_img : Subtype.val '' F₁' = F₁ :=
    Set.image_preimage_eq_iff.2 (by rw [Subtype.range_coe]; exact hF₁Q)
  have hF₁'_sub : F₁' ⊆ F := fun _ hx ↦ by
    obtain ⟨_, hyF, hyx⟩ := hsub hx; exact Subtype.ext hyx ▸ hyF
  have hS₁'_card : S₁'.encard = n := by
    rw [← Subtype.val_injective.encard_image, hS₁'_img, h₁.2, hvc]
  have hcompl_ne : (S₁' ∪ F₁')ᶜ.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
    have hS_ncard : S.ncard = n := hEnd.1.ncard_eq_of_vertexConnectivity_eq hn
    have hS₁'_ncard : S₁'.ncard = n := by rw [Set.ncard_def, hS₁'_card, ENat.toNat_natCast]
    have hle : (Set.univ : Set ↥Qᶜ).ncard ≤ n + F.ncard := by
      rw [← hempty]
      calc (S₁' ∪ F₁').ncard ≤ S₁'.ncard + F₁'.ncard := Set.ncard_union_le S₁' F₁'
        _ ≤ n + F.ncard := by
          rw [hS₁'_ncard]
          exact add_le_add le_rfl (Set.ncard_le_ncard hF₁'_sub (Set.toFinite F))
    have hge : n + F.ncard + 1 ≤ (Set.univ : Set ↥Qᶜ).ncard := by
      have hpos : 1 ≤ ((S ∪ F)ᶜ).ncard := (Set.ncard_pos (Set.toFinite _)).2 hEnd.1.1.2.2.1
      rw [← Set.union_compl_self (S ∪ F), Set.ncard_union_eq disjoint_compl_right,
        Set.ncard_union_eq hEnd.1.1.1.symm, hS_ncard]
      omega
    omega
  have hfrag₁' : (G.induce Qᶜ).IsFragment S₁' F₁' := by
    refine ⟨⟨Set.disjoint_left.2 fun _ hxF hxS ↦ Set.disjoint_left.1 h₁.1.1 hxF hxS,
      let ⟨u, hu⟩ := h₁.1.2.1; ⟨⟨u, hF₁Q hu⟩, hu⟩, hcompl_ne,
      fun _ ⟨hvF₁', u, huF₁', hadj⟩ ↦ h₁.1.2.2.2 ⟨hvF₁', u.val, huF₁', hadj⟩⟩,
      hS₁'_card.trans hn.symm⟩
  rw [← hF₁'_img, hEnd.2 S₁' F₁' hfrag₁' hF₁'_sub]

/-! ### 8. Non-vacuity Witnesses -/

/-- No complete graph admits a semifragment. -/
theorem not_isSemifragment_top (S F : Set V) : ¬ (⊤ : SimpleGraph V).IsSemifragment S F := by
  intro h
  obtain ⟨u, hu⟩ := h.2.1
  obtain ⟨v, hv⟩ := h.2.2.1
  exact h.not_adj hu hv fun heq ↦ hv (Or.inr (heq ▸ hu))

/-- No complete graph admits a fragment. -/
theorem not_isFragment_top (S F : Set V) : ¬ (⊤ : SimpleGraph V).IsFragment S F :=
  fun h ↦ not_isSemifragment_top S F h.1

/-- No complete graph admits an end. -/
theorem not_isEnd_top (S F : Set V) : ¬ (⊤ : SimpleGraph V).IsEnd S F :=
  fun h ↦ not_isFragment_top S F h.1

/-- Concrete negative witness on the nontrivial vertex type `Fin 4`: `⊤ : SimpleGraph (Fin 4)` has
no fragments. -/
theorem not_isFragment_top_fin_four :
    ∀ S F : Set (Fin 4), ¬ (⊤ : SimpleGraph (Fin 4)).IsFragment S F :=
  not_isFragment_top

/-- Concrete positive witness on the nontrivial vertex type `Fin 4`: in `cycleGraph 4`, the pair
`({0, 2}, {1})` is an end and `(cycleGraph 4).vertexConnectivity = 2`. -/
theorem isEnd_cycleGraph_four :
    (cycleGraph 4).vertexConnectivity = 2 ∧
      (cycleGraph 4).IsEnd ({0, 2} : Set (Fin 4)) ({1} : Set (Fin 4)) := by
  have hsemi : (cycleGraph 4).IsSemifragment ({0, 2} : Set (Fin 4)) ({1} : Set (Fin 4)) := by
    refine ⟨Set.disjoint_left.2 fun _ hx ↦ by subst hx; decide, ⟨1, rfl⟩, ⟨3, by decide⟩, ?_⟩
    rintro v ⟨-, u, hu, hadj⟩
    rw [Set.mem_singleton_iff] at hu; subst hu
    fin_cases v <;> simp [cycleGraph_adj] at hadj ⊢
  have hconn2 : (cycleGraph 4).IsVertexConnected 2 := by
    refine isVertexConnected_iff.2 ⟨by rw [ENat.card_eq_coe_fintype_card]; decide, fun s hs ↦ ?_⟩
    have hsub : s.Subsingleton := Set.encard_le_one_iff_subsingleton.1 (ENat.lt_two_iff.1 hs)
    have h_step : ∀ x : Fin 4, (cycleGraph 4).Adj x (x + 1) := fun x ↦ by
      fin_cases x <;> decide
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · have h0 : ∀ a : ↥(∅ᶜ : Set (Fin 4)), ((cycleGraph 4).induce ∅ᶜ).Reachable ⟨0, by simp⟩ a := by
        rintro ⟨a, ha⟩
        have r01 : ((cycleGraph 4).induce ∅ᶜ).Reachable ⟨0, by simp⟩ ⟨1, by simp⟩ :=
          Adj.reachable (h_step 0)
        have r12 : ((cycleGraph 4).induce ∅ᶜ).Reachable ⟨1, by simp⟩ ⟨2, by simp⟩ :=
          Adj.reachable (h_step 1)
        have r30 : ((cycleGraph 4).induce ∅ᶜ).Reachable ⟨3, by simp⟩ ⟨0, by simp⟩ :=
          Adj.reachable (h_step 3)
        fin_cases a
        · exact .rfl
        · exact r01
        · exact r01.trans r12
        · exact r30.symm
      exact fun a b ↦ (h0 a).symm.trans (h0 b)
    · have hxs : s = {x} :=
        Set.Subset.antisymm (fun _ hy ↦ hsub hy hx) (Set.singleton_subset_iff.2 hx)
      have hx2 : x + 2 ∉ s := by rw [hxs]; fin_cases x <;> decide
      have hr : ∀ a : ↥sᶜ, ((cycleGraph 4).induce sᶜ).Reachable ⟨x + 2, hx2⟩ a := by
        rintro ⟨a, ha⟩
        have hax : a ≠ x := fun h ↦ ha (h ▸ hx)
        have hcases : a = x + 1 ∨ a = x + 2 ∨ a = x + 3 := by
          fin_cases x <;> fin_cases a <;> simp_all
        rcases hcases with rfl | rfl | rfl
        · have hadj : ((cycleGraph 4).induce sᶜ).Adj ⟨x + 1, ha⟩ ⟨x + 2, hx2⟩ := by
            change (cycleGraph 4).Adj (x + 1) (x + 2)
            simpa [add_assoc] using h_step (x + 1)
          exact hadj.reachable.symm
        · exact .rfl
        · have hadj : ((cycleGraph 4).induce sᶜ).Adj ⟨x + 2, hx2⟩ ⟨x + 3, ha⟩ := by
            change (cycleGraph 4).Adj (x + 2) (x + 3)
            simpa [add_assoc] using h_step (x + 2)
          exact hadj.reachable
      exact fun a b ↦ (hr a).symm.trans (hr b)
  have hS_card : ({0, 2} : Set (Fin 4)).encard = 2 := Set.encard_pair (by decide)
  have hvc : (cycleGraph 4).vertexConnectivity = 2 :=
    le_antisymm (hsemi.isVertexCut.vertexConnectivity_le.trans_eq hS_card)
      ((isVertexConnected_iff_le_vertexConnectivity 2).1 hconn2)
  refine ⟨hvc, ⟨hsemi, hS_card.trans hvc.symm⟩, fun _ F' hF' hsub ↦ ?_⟩
  exact (Set.subset_singleton_iff_eq.1 hsub).resolve_left hF'.1.2.1.ne_empty

end SimpleGraph
