module

public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Ends.Defs

import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Stallings 2-Core, Low-Degree Pruning, Hanging-Tree Decomposition, and Unicyclic 2-Cores

This module develops the Stallings `2`-core `SimpleGraph.twoCore` of a simple graph `G` as a
subgraph `G.Subgraph`, proves its equivalence on finite graphs with iterated deletion of vertices
of degree `0` or `1`, establishes its cycle-containment, forest-vanishing, and connectivity
properties, proves the hanging-tree decomposition of `G - V(G.twoCore)` for connected graphs with
nonempty `2`-core, and identifies the `2`-core of a finite unicyclic graph with its unique simple
cycle.

## Main declarations

* `SimpleGraph.HasMinDegreeTwo`, `SimpleGraph.hasMinDegreeTwo_def`,
  `SimpleGraph.hasMinDegreeTwo_iff`, `SimpleGraph.hasMinDegreeTwo_iff_two_le_degree`,
  `SimpleGraph.twoCore`, `SimpleGraph.twoCore_def`, `SimpleGraph.hasMinDegreeTwo_twoCore`,
  `SimpleGraph.le_twoCore_of_hasMinDegreeTwo`, `SimpleGraph.twoCore_le_iff`,
  `SimpleGraph.le_twoCore_iff_of_hasMinDegreeTwo`, `SimpleGraph.isGreatest_twoCore`,
  `SimpleGraph.eq_twoCore_iff_isGreatest`, `SimpleGraph.two_le_degree_twoCore_coe`,
  `SimpleGraph.two_le_degree_twoCore`, `SimpleGraph.two_le_ncard_neighborSet_twoCore_coe`,
  `SimpleGraph.twoCore_isInduced`, `SimpleGraph.twoCore_adj_iff`,
  `SimpleGraph.twoCore_coe_eq_induce`, `SimpleGraph.twoCoreCoeIsoInduce`,
  `SimpleGraph.twoCore_eq_bot_iff_verts_eq_empty`, `SimpleGraph.Iso.map_twoCore`,
  `SimpleGraph.Iso.image_twoCore_verts`, `SimpleGraph.Iso.twoCoreCoeIso`.
* `SimpleGraph.pruneLowDegreeStep`, `SimpleGraph.pruneLowDegreeStep_def`,
  `SimpleGraph.mem_pruneLowDegreeStep_iff`,
  `SimpleGraph.pruneLowDegreeStep_eq_setOf_two_le_degree`,
  `SimpleGraph.iterate_pruneLowDegreeStep_univ_eq_twoCore_verts`,
  `SimpleGraph.iterate_card_pruneLowDegreeStep_univ_eq_twoCore_verts`.
* `SimpleGraph.Walk.IsCycle.toSubgraph_le_twoCore`,
  `SimpleGraph.Walk.IsCycle.mem_twoCore_verts`,
  `SimpleGraph.Walk.IsCycle.edges_subset_twoCore`,
  `SimpleGraph.twoCore_eq_bot_iff_isAcyclic`,
  `SimpleGraph.twoCore_verts_nonempty_iff_not_isAcyclic`,
  `SimpleGraph.Walk.IsPath.toSubgraph_le_twoCore`,
  `SimpleGraph.Connected.twoCore_connected`,
  `SimpleGraph.Connected.twoCore_coe_connected`.
* `SimpleGraph.isBridge_of_notMem_twoCore_edgeSet`,
  `SimpleGraph.isAcyclic_induce_compl_twoCore_verts`,
  `SimpleGraph.isTree_induce_componentCompl_twoCore`,
  `SimpleGraph.existsUnique_adj_twoCore_of_componentCompl`,
  `SimpleGraph.ComponentCompl.twoCoreRoot`, `SimpleGraph.ComponentCompl.twoCoreEntry`,
  `SimpleGraph.adj_mem_insert_componentCompl_twoCore`,
  `SimpleGraph.isTree_induce_insert_componentCompl_twoCore`,
  `SimpleGraph.existsUnique_adj_twoCore_componentComplMk`,
  `SimpleGraph.componentComplMk_injOn_neighborSet_sdiff_twoCore`.
* `SimpleGraph.Walk.IsCycle.toSubgraphCoeIsoCycleGraph`,
  `SimpleGraph.IsUnicyclic.twoCore_verts_nonempty`,
  `SimpleGraph.IsUnicyclic.twoCore_eq_toSubgraph_of_isCycle`,
  `SimpleGraph.IsUnicyclic.twoCore_iso_cycleGraph_of_simpleCycle`,
  `SimpleGraph.IsUnicyclic.exists_twoCore_iso_cycleGraph`,
  `SimpleGraph.IsUnicyclic.twoCore_verts_eq_univ_iff`,
  `SimpleGraph.IsUnicyclic.twoCore_verts_eq_univ_iff_of_iso_cycleGraph`.
* `SimpleGraph.twoCore_verts_attachPendants`, `SimpleGraph.twoCore_cycleGraph_add_three`,
  `SimpleGraph.twoCore_verts_cycleGraph_add_three`, `SimpleGraph.twoCore_pathGraph_three`,
  `SimpleGraph.twoCore_verts_tadpole`.

## References

* Qing Xia, *Curvature-Distortion Numbers of Graphs: Nonnegative Lin--Lu--Yau Curvature*,
  arXiv:2609.12125 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Stallings 2-Core of a Simple Graph -/

section BasicTwoCore

variable {V W : Type*}

private theorem two_le_degree_of_adj_ne {U : Type*} {F : SimpleGraph U} {v u₁ u₂ : U}
    [Fintype (F.neighborSet v)] (hne : u₁ ≠ u₂) (ha₁ : F.Adj v u₁) (ha₂ : F.Adj v u₂) :
    2 ≤ F.degree v := by
  classical
  have hsub : ({u₁, u₂} : Finset U) ⊆ F.neighborFinset v := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [mem_neighborFinset]
    rcases hw with rfl | rfl
    · exact ha₁
    · exact ha₂
  rw [← card_neighborFinset_eq_degree]
  exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)

private theorem exists_adj_ne_of_two_le_degree {U : Type*} {F : SimpleGraph U} {v : U}
    [Fintype (F.neighborSet v)] (hdeg : 2 ≤ F.degree v) :
    ∃ u₁ u₂ : U, u₁ ≠ u₂ ∧ F.Adj v u₁ ∧ F.Adj v u₂ := by
  rw [← card_neighborFinset_eq_degree] at hdeg
  obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (F.neighborFinset v).card)
  exact ⟨u₁, u₂, hne, (mem_neighborFinset _ _ _).mp hu₁, (mem_neighborFinset _ _ _).mp hu₂⟩

/-- Predicate asserting that every vertex of a subgraph `H : G.Subgraph` has at least two distinct
neighbors in `H`. -/
@[expose] def HasMinDegreeTwo (G : SimpleGraph V) (H : G.Subgraph) : Prop :=
  ∀ v ∈ H.verts, ∃ u₁ ∈ H.verts, ∃ u₂ ∈ H.verts, u₁ ≠ u₂ ∧ H.Adj v u₁ ∧ H.Adj v u₂

/-- Definitional unfolding of `SimpleGraph.HasMinDegreeTwo`. -/
theorem hasMinDegreeTwo_def (G : SimpleGraph V) (H : G.Subgraph) :
    G.HasMinDegreeTwo H ↔
      ∀ v ∈ H.verts, ∃ u₁ ∈ H.verts, ∃ u₂ ∈ H.verts, u₁ ≠ u₂ ∧ H.Adj v u₁ ∧ H.Adj v u₂ :=
  Iff.rfl

@[grind =]
theorem hasMinDegreeTwo_iff {G : SimpleGraph V} {H : G.Subgraph} :
    G.HasMinDegreeTwo H ↔
      ∀ v ∈ H.verts, ∃ u₁ ∈ H.verts, ∃ u₂ ∈ H.verts, u₁ ≠ u₂ ∧ H.Adj v u₁ ∧ H.Adj v u₂ :=
  Iff.rfl

/-- On a locally finite subgraph `H`, `G.HasMinDegreeTwo H` is equivalent to every vertex of
`H.coe` having degree at least `2`. -/
theorem hasMinDegreeTwo_iff_two_le_degree {G : SimpleGraph V} {H : G.Subgraph}
    [H.coe.LocallyFinite] :
    G.HasMinDegreeTwo H ↔ ∀ v : H.verts, 2 ≤ H.coe.degree v := by
  constructor
  · intro h v
    obtain ⟨u₁, hu₁, u₂, hu₂, hne, ha₁, ha₂⟩ := h v.val v.property
    exact two_le_degree_of_adj_ne (F := H.coe) (u₁ := ⟨u₁, hu₁⟩) (u₂ := ⟨u₂, hu₂⟩)
      (fun heq ↦ hne (congrArg Subtype.val heq)) ha₁ ha₂
  · intro h v hv
    obtain ⟨u₁, u₂, hne, ha₁, ha₂⟩ := exists_adj_ne_of_two_le_degree (h ⟨v, hv⟩)
    exact ⟨u₁.val, u₁.property, u₂.val, u₂.property, fun heq ↦ hne (Subtype.ext heq), ha₁, ha₂⟩

/-- The empty subgraph `⊥` vacuously satisfies `HasMinDegreeTwo`. -/
theorem hasMinDegreeTwo_bot (G : SimpleGraph V) : G.HasMinDegreeTwo ⊥ :=
  fun _ hv ↦ hv.elim

/-- Binary unions of subgraphs preserve `HasMinDegreeTwo`. -/
theorem HasMinDegreeTwo.sup {G : SimpleGraph V} {H₁ H₂ : G.Subgraph}
    (h₁ : G.HasMinDegreeTwo H₁) (h₂ : G.HasMinDegreeTwo H₂) :
    G.HasMinDegreeTwo (H₁ ⊔ H₂) := by
  rintro v (hv | hv)
  · obtain ⟨u₁, hu₁, u₂, hu₂, hne, ha₁, ha₂⟩ := h₁ v hv
    exact ⟨u₁, Or.inl hu₁, u₂, Or.inl hu₂, hne, Or.inl ha₁, Or.inl ha₂⟩
  · obtain ⟨u₁, hu₁, u₂, hu₂, hne, ha₁, ha₂⟩ := h₂ v hv
    exact ⟨u₁, Or.inr hu₁, u₂, Or.inr hu₂, hne, Or.inr ha₁, Or.inr ha₂⟩

/-- Arbitrary suprema of subgraphs preserve `HasMinDegreeTwo`. -/
theorem hasMinDegreeTwo_sSup {G : SimpleGraph V} {s : Set G.Subgraph}
    (hs : ∀ H ∈ s, G.HasMinDegreeTwo H) : G.HasMinDegreeTwo (sSup s) := by
  intro v hv
  rw [Subgraph.verts_sSup, Set.mem_iUnion₂] at hv
  obtain ⟨H, hHs, hvH⟩ := hv
  obtain ⟨u₁, hu₁, u₂, hu₂, hne, ha₁, ha₂⟩ := hs H hHs v hvH
  exact ⟨u₁, Set.mem_iUnion₂_of_mem hHs hu₁, u₂, Set.mem_iUnion₂_of_mem hHs hu₂, hne,
    ⟨H, hHs, ha₁⟩, ⟨H, hHs, ha₂⟩⟩

/-- Adding edges to a subgraph without adding new vertices preserves `HasMinDegreeTwo`. -/
theorem HasMinDegreeTwo.of_le_of_verts_subset {G : SimpleGraph V} {H₁ H₂ : G.Subgraph}
    (h₁ : G.HasMinDegreeTwo H₁) (hle : H₁ ≤ H₂) (hv : H₂.verts ⊆ H₁.verts) :
    G.HasMinDegreeTwo H₂ := by
  intro v hv₂
  obtain ⟨u₁, hu₁, u₂, hu₂, hne, ha₁, ha₂⟩ := h₁ v (hv hv₂)
  exact ⟨u₁, hle.1 hu₁, u₂, hle.1 hu₂, hne, hle.2 ha₁, hle.2 ha₂⟩

/-- The *Stallings `2`-core* of a simple graph `G`, defined as the supremum of all subgraphs of `G`
in which every vertex has at least two distinct neighbors. -/
@[expose] def twoCore (G : SimpleGraph V) : G.Subgraph :=
  sSup { H : G.Subgraph | G.HasMinDegreeTwo H }

/-- Definitional unfolding of `SimpleGraph.twoCore`. -/
theorem twoCore_def (G : SimpleGraph V) :
    G.twoCore = sSup { H : G.Subgraph | G.HasMinDegreeTwo H } := rfl

/-- The `2`-core of `G` has minimum degree at least `2`. -/
theorem hasMinDegreeTwo_twoCore (G : SimpleGraph V) : G.HasMinDegreeTwo G.twoCore :=
  hasMinDegreeTwo_sSup fun _ hH ↦ hH

/-- Every subgraph of `G` with minimum degree at least `2` is contained in `G.twoCore`. -/
theorem le_twoCore_of_hasMinDegreeTwo {G : SimpleGraph V} {H : G.Subgraph}
    (hH : G.HasMinDegreeTwo H) : H ≤ G.twoCore :=
  le_sSup hH

/-- Universal upper-bound characterization of `G.twoCore`. -/
theorem twoCore_le_iff {G : SimpleGraph V} {K : G.Subgraph} :
    G.twoCore ≤ K ↔ ∀ H : G.Subgraph, G.HasMinDegreeTwo H → H ≤ K :=
  sSup_le_iff

/-- For a subgraph `H` satisfying `G.HasMinDegreeTwo H`, `G.twoCore ≤ H` holds if and only if
`H = G.twoCore`. -/
theorem le_twoCore_iff_of_hasMinDegreeTwo {G : SimpleGraph V} {H : G.Subgraph}
    (hH : G.HasMinDegreeTwo H) : G.twoCore ≤ H ↔ H = G.twoCore :=
  ⟨fun hle ↦ le_antisymm (le_twoCore_of_hasMinDegreeTwo hH) hle, fun h ↦ h ▸ le_rfl⟩

/-- `G.twoCore` is the greatest element of `{ H : G.Subgraph | G.HasMinDegreeTwo H }`. -/
theorem isGreatest_twoCore (G : SimpleGraph V) :
    IsGreatest { H : G.Subgraph | G.HasMinDegreeTwo H } G.twoCore :=
  ⟨G.hasMinDegreeTwo_twoCore, fun _ hH ↦ le_twoCore_of_hasMinDegreeTwo hH⟩

/-- Uniqueness of the `2`-core as the greatest subgraph of `G` with minimum degree at least `2`. -/
theorem eq_twoCore_iff_isGreatest {G : SimpleGraph V} {K : G.Subgraph} :
    K = G.twoCore ↔ IsGreatest { H : G.Subgraph | G.HasMinDegreeTwo H } K :=
  ⟨fun h ↦ h ▸ G.isGreatest_twoCore, fun h ↦ h.unique G.isGreatest_twoCore⟩

/-- Every vertex of `G.twoCore.coe` with finitely many neighbors has degree at least `2`. -/
theorem two_le_degree_twoCore_coe {G : SimpleGraph V} (v : G.twoCore.verts)
    [Fintype (G.twoCore.coe.neighborSet v)] : 2 ≤ G.twoCore.coe.degree v := by
  obtain ⟨u₁, hu₁, u₂, hu₂, hne, ha₁, ha₂⟩ := G.hasMinDegreeTwo_twoCore v.val v.property
  exact two_le_degree_of_adj_ne (F := G.twoCore.coe) (u₁ := ⟨u₁, hu₁⟩) (u₂ := ⟨u₂, hu₂⟩)
    (fun heq ↦ hne (congrArg Subtype.val heq)) ha₁ ha₂

/-- Every vertex `v ∈ G.twoCore.verts` with finitely many neighbors in `G.twoCore` has subgraph
degree at least `2`. -/
theorem two_le_degree_twoCore {G : SimpleGraph V} {v : V} (hv : v ∈ G.twoCore.verts)
    [Fintype (G.twoCore.neighborSet v)] : 2 ≤ G.twoCore.degree v := by
  rw [← G.twoCore.coe_degree ⟨v, hv⟩]
  exact two_le_degree_twoCore_coe ⟨v, hv⟩

/-- When `G` is locally finite, every vertex of `G.twoCore.coe` has neighbor set of `ncard` at
least `2`. -/
theorem two_le_ncard_neighborSet_twoCore_coe {G : SimpleGraph V} [G.LocallyFinite]
    (v : G.twoCore.verts) : 2 ≤ (G.twoCore.coe.neighborSet v).ncard := by
  classical
  have h := two_le_degree_twoCore_coe v
  rwa [← ncard_neighborSet] at h

/-- `G.twoCore` is an induced subgraph of `G`: any edge of `G` between two vertices of `G.twoCore`
already belongs to `G.twoCore`. -/
theorem twoCore_isInduced (G : SimpleGraph V) : G.twoCore.IsInduced := by
  intro u hu v hv hadj
  have hH : G.HasMinDegreeTwo ((⊤ : G.Subgraph).induce G.twoCore.verts) :=
    G.hasMinDegreeTwo_twoCore.of_le_of_verts_subset Subgraph.le_induce_top_verts subset_rfl
  exact (le_twoCore_of_hasMinDegreeTwo hH).2 ⟨hu, hv, hadj⟩

/-- Two vertices of `G.twoCore` are adjacent in `G.twoCore` if and only if they are adjacent in
`G`. -/
theorem twoCore_adj_iff {G : SimpleGraph V} {u v : V}
    (hu : u ∈ G.twoCore.verts) (hv : v ∈ G.twoCore.verts) :
    G.twoCore.Adj u v ↔ G.Adj u v :=
  G.twoCore_isInduced.adj (a := ⟨u, hu⟩) (b := ⟨v, hv⟩)

/-- As simple graphs on `G.twoCore.verts`, `G.twoCore.coe` is equal to `G.induce G.twoCore.verts`.
-/
theorem twoCore_coe_eq_induce (G : SimpleGraph V) :
    G.twoCore.coe = G.induce G.twoCore.verts := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  exact G.twoCore_adj_iff hu hv

/-- Canonical graph isomorphism between `G.twoCore.coe` and `G.induce G.twoCore.verts`. -/
@[expose] def twoCoreCoeIsoInduce (G : SimpleGraph V) :
    G.twoCore.coe ≃g G.induce G.twoCore.verts where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := G.twoCore_isInduced.adj.symm

/-- `G.twoCore = ⊥` if and only if `G.twoCore.verts = ∅`. -/
theorem twoCore_eq_bot_iff_verts_eq_empty {G : SimpleGraph V} :
    G.twoCore = ⊥ ↔ G.twoCore.verts = ∅ :=
  G.twoCore.eq_bot_iff_verts_eq_empty

/-- `G.twoCore ≠ ⊥` if and only if `G.twoCore.verts` is nonempty. -/
theorem twoCore_ne_bot_iff_verts_nonempty {G : SimpleGraph V} :
    G.twoCore ≠ ⊥ ↔ G.twoCore.verts.Nonempty :=
  G.twoCore.ne_bot_iff_nonempty_verts

/-- The `2`-core of the empty simple graph is `⊥`. -/
@[simp]
theorem twoCore_bot : (⊥ : SimpleGraph V).twoCore = ⊥ := by
  rw [twoCore_eq_bot_iff_verts_eq_empty, Set.eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨_, _, _, _, _, ha, _⟩ := (⊥ : SimpleGraph V).hasMinDegreeTwo_twoCore v hv
  exact ha.adj_sub

/-- `G.twoCore = ⊤` if and only if every vertex of `G` has at least two distinct neighbors. -/
theorem twoCore_eq_top_iff {G : SimpleGraph V} :
    G.twoCore = ⊤ ↔ G.HasMinDegreeTwo ⊤ :=
  ⟨fun h ↦ h ▸ G.hasMinDegreeTwo_twoCore, fun h ↦ top_unique (le_twoCore_of_hasMinDegreeTwo h)⟩

/-- Injective graph homomorphisms push `HasMinDegreeTwo` subgraphs forward. -/
theorem HasMinDegreeTwo.map {G : SimpleGraph V} {G' : SimpleGraph W} {f : G →g G'}
    (hf : Function.Injective f) {H : G.Subgraph} (hH : G.HasMinDegreeTwo H) :
    G'.HasMinDegreeTwo (H.map f) := by
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨u₁, hu₁, u₂, hu₂, hne, ha₁, ha₂⟩ := hH v hv
  exact ⟨f u₁, ⟨u₁, hu₁, rfl⟩, f u₂, ⟨u₂, hu₂, rfl⟩, hf.ne hne,
    ⟨v, u₁, ha₁, rfl, rfl⟩, ⟨v, u₂, ha₂, rfl, rfl⟩⟩

/-- Graph isomorphisms transport the `2`-core via `Subgraph.map`. -/
theorem Iso.map_twoCore {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    G.twoCore.map e.toHom = G'.twoCore := by
  apply le_antisymm (le_twoCore_of_hasMinDegreeTwo (G.hasMinDegreeTwo_twoCore.map e.injective))
  have hsymm : G'.twoCore.map e.symm.toHom ≤ G.twoCore :=
    le_twoCore_of_hasMinDegreeTwo (G'.hasMinDegreeTwo_twoCore.map e.symm.injective)
  have hmap := Subgraph.map_mono (f := e.toHom) hsymm
  have hid : e.toHom.comp e.symm.toHom = Hom.id := RelHom.ext fun x ↦ e.apply_symm_apply x
  rwa [← Subgraph.map_comp, hid, Subgraph.map_id] at hmap

/-- Graph isomorphisms map `twoCore.verts` bijectively onto `twoCore.verts`. -/
theorem Iso.image_twoCore_verts {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    e '' G.twoCore.verts = G'.twoCore.verts := by
  rw [← e.map_twoCore]
  rfl

/-- Graph isomorphisms restrict to isomorphisms between `twoCore.coe` graphs. -/
@[expose] def Iso.twoCoreCoeIso {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    G.twoCore.coe ≃g G'.twoCore.coe where
  toFun v := ⟨e v.val, by rw [← e.image_twoCore_verts]; exact ⟨v.val, v.property, rfl⟩⟩
  invFun w := ⟨e.symm w.val, by rw [← e.symm.image_twoCore_verts]; exact ⟨w.val, w.property, rfl⟩⟩
  left_inv v := Subtype.ext (e.symm_apply_apply v.val)
  right_inv w := Subtype.ext (e.apply_symm_apply w.val)
  map_rel_iff' {u v} := by
    change G'.twoCore.Adj (e u.val) (e v.val) ↔ G.twoCore.Adj u.val v.val
    have hu' : e u.val ∈ G'.twoCore.verts := by
        rw [← e.image_twoCore_verts]; exact ⟨u.val, u.property, rfl⟩
    have hv' : e v.val ∈ G'.twoCore.verts := by
        rw [← e.image_twoCore_verts]; exact ⟨v.val, v.property, rfl⟩
    rw [G'.twoCore_adj_iff hu' hv', G.twoCore_adj_iff u.property v.property, e.map_adj_iff]

end BasicTwoCore

/-! ### 2. Iterated Degree-`0/1` Deletion Equivalence on Finite Graphs -/

section PruneLowDegree

variable {V : Type*}

/-- One step of low-degree pruning: retain only those vertices of `S` that have at least two
distinct neighbors inside `S`. -/
@[expose] def pruneLowDegreeStep (G : SimpleGraph V) (S : Set V) : Set V :=
  { v ∈ S | ∃ u₁ ∈ S, ∃ u₂ ∈ S, u₁ ≠ u₂ ∧ G.Adj v u₁ ∧ G.Adj v u₂ }

/-- Definitional unfolding of `SimpleGraph.pruneLowDegreeStep`. -/
theorem pruneLowDegreeStep_def (G : SimpleGraph V) (S : Set V) :
    G.pruneLowDegreeStep S =
      { v ∈ S | ∃ u₁ ∈ S, ∃ u₂ ∈ S, u₁ ≠ u₂ ∧ G.Adj v u₁ ∧ G.Adj v u₂ } := rfl

@[grind =]
theorem mem_pruneLowDegreeStep_iff {G : SimpleGraph V} {S : Set V} {v : V} :
    v ∈ G.pruneLowDegreeStep S ↔
      v ∈ S ∧ ∃ u₁ ∈ S, ∃ u₂ ∈ S, u₁ ≠ u₂ ∧ G.Adj v u₁ ∧ G.Adj v u₂ := Iff.rfl

/-- On a finite graph, `G.pruneLowDegreeStep S` consists precisely of the vertices of `S` whose
degree in the induced subgraph `G.induce S` is at least `2`. -/
theorem pruneLowDegreeStep_eq_setOf_two_le_degree {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (S : Set V) [DecidablePred (· ∈ S)] :
    G.pruneLowDegreeStep S = { v : V | ∃ hv : v ∈ S, 2 ≤ (G.induce S).degree ⟨v, hv⟩ } := by
  ext v
  simp only [mem_pruneLowDegreeStep_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hv, u₁, hu₁, u₂, hu₂, hne, ha₁, ha₂⟩
    exact ⟨hv, two_le_degree_of_adj_ne (F := G.induce S) (u₁ := ⟨u₁, hu₁⟩) (u₂ := ⟨u₂, hu₂⟩)
      (fun heq ↦ hne (congrArg Subtype.val heq)) ha₁ ha₂⟩
  · rintro ⟨hv, hdeg⟩
    obtain ⟨u₁, u₂, hne, ha₁, ha₂⟩ := exists_adj_ne_of_two_le_degree hdeg
    exact ⟨hv, u₁.val, u₁.property, u₂.val, u₂.property, fun heq ↦ hne (Subtype.ext heq), ha₁, ha₂⟩

/-- `G.pruneLowDegreeStep S` is a subset of `S`. -/
theorem pruneLowDegreeStep_subset (G : SimpleGraph V) (S : Set V) :
    G.pruneLowDegreeStep S ⊆ S := fun _ h ↦ h.1

/-- `G.pruneLowDegreeStep` is monotone with respect to set inclusion. -/
theorem pruneLowDegreeStep_mono (G : SimpleGraph V) : Monotone G.pruneLowDegreeStep := by
  rintro S T hST v ⟨hvS, u₁, hu₁, u₂, hu₂, hne, ha₁, ha₂⟩
  exact ⟨hST hvS, u₁, hST hu₁, u₂, hST hu₂, hne, ha₁, ha₂⟩

/-- The induced subgraph on `S` satisfies `G.HasMinDegreeTwo` if and only if `S` is a
post-fixed point of `G.pruneLowDegreeStep`. -/
theorem hasMinDegreeTwo_induce_top_iff {G : SimpleGraph V} {S : Set V} :
    G.HasMinDegreeTwo ((⊤ : G.Subgraph).induce S) ↔ S ⊆ G.pruneLowDegreeStep S := by
  constructor
  · intro h v hv
    obtain ⟨u₁, hu₁, u₂, hu₂, hne, ha₁, ha₂⟩ := h v hv
    exact ⟨hv, u₁, hu₁, u₂, hu₂, hne, ha₁.2.2, ha₂.2.2⟩
  · intro h v hv
    obtain ⟨_, u₁, hu₁, u₂, hu₂, hne, ha₁, ha₂⟩ := h hv
    exact ⟨u₁, hu₁, u₂, hu₂, hne, ⟨hv, hu₁, ha₁⟩, ⟨hv, hu₂, ha₂⟩⟩

/-- `G.twoCore.verts` is a fixed point of `G.pruneLowDegreeStep`. -/
@[simp]
theorem pruneLowDegreeStep_twoCore_verts (G : SimpleGraph V) :
    G.pruneLowDegreeStep G.twoCore.verts = G.twoCore.verts := by
  apply Set.Subset.antisymm (G.pruneLowDegreeStep_subset _)
  rw [← hasMinDegreeTwo_induce_top_iff, G.twoCore_isInduced.induce_top_verts]
  exact G.hasMinDegreeTwo_twoCore

/-- Every iterate `(G.pruneLowDegreeStep)^[k] Set.univ` contains `G.twoCore.verts`. -/
theorem twoCore_verts_subset_iterate_pruneLowDegreeStep (G : SimpleGraph V) (k : ℕ) :
    G.twoCore.verts ⊆ (G.pruneLowDegreeStep)^[k] Set.univ := by
  induction k with
  | zero => exact Set.subset_univ _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact G.pruneLowDegreeStep_twoCore_verts.symm.subset.trans (G.pruneLowDegreeStep_mono ih)

private theorem iterate_pruneLowDegreeStep_eq_of_fixed {G : SimpleGraph V} {S : Set V}
    (hS : G.pruneLowDegreeStep S = S) : ∀ m : ℕ, (G.pruneLowDegreeStep)^[m] S = S
  | 0 => rfl
  | m + 1 => by rw [Function.iterate_succ_apply', iterate_pruneLowDegreeStep_eq_of_fixed hS m, hS]

/-- On a finite vertex type, iterating `G.pruneLowDegreeStep` from `Set.univ` for any `k ≥ |V|`
steps stabilizes at `G.twoCore.verts`. -/
theorem iterate_pruneLowDegreeStep_univ_eq_twoCore_verts_of_le (G : SimpleGraph V) [Finite V]
    {k : ℕ} (hk : Nat.card V ≤ k) :
    (G.pruneLowDegreeStep)^[k] Set.univ = G.twoCore.verts := by
  apply Set.Subset.antisymm _ (G.twoCore_verts_subset_iterate_pruneLowDegreeStep k)
  let seq : ℕ → Set V := fun i ↦ (G.pruneLowDegreeStep)^[i] Set.univ
  have hstep : ∀ i : ℕ, seq (i + 1) ⊆ seq i := fun i ↦ by
    rw [show seq (i + 1) = G.pruneLowDegreeStep (seq i) from Function.iterate_succ_apply' _ i _]
    exact G.pruneLowDegreeStep_subset (seq i)
  have hstab : ∃ i ≤ k, G.pruneLowDegreeStep (seq i) = seq i := by
    by_contra! hnostab
    have hstrict : ∀ m ≤ k, (seq m).ncard + m ≤ Nat.card V := by
      intro m
      induction m with
      | zero => intro _; rw [Nat.add_zero]; exact le_of_eq (Set.ncard_univ V)
      | succ m ih =>
        intro hm
        have hm' : m ≤ k := Nat.le_of_succ_le hm
        have hneq : seq (m + 1) ≠ seq m := by
          rw [show seq (m + 1) = G.pruneLowDegreeStep (seq m) from
            Function.iterate_succ_apply' _ m _]
          exact hnostab m hm'
        have hlt : (seq (m + 1)).ncard < (seq m).ncard :=
          Set.ncard_lt_ncard (lt_of_le_of_ne (hstep m) hneq)
        have hprev := ih hm'
        omega
    have hzero : (seq k).ncard = 0 := by have := hstrict k le_rfl; omega
    have hempty : seq k = ∅ := by
      by_contra hne_seq
      have hpos : 0 < (seq k).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr (Set.ne_empty_iff_nonempty.mp hne_seq)
      omega
    exact hnostab k le_rfl (hempty ▸ Set.subset_empty_iff.mp (G.pruneLowDegreeStep_subset ∅))
  obtain ⟨i, hik, hfix⟩ := hstab
  have heq : seq k = seq i := by
    have hadd : (k - i) + i = k := Nat.sub_add_cancel hik
    have hiter : seq k = (G.pruneLowDegreeStep)^[k - i] (seq i) := by
      dsimp [seq]
      rw [← Function.iterate_add_apply, hadd]
    rw [hiter, iterate_pruneLowDegreeStep_eq_of_fixed hfix (k - i)]
  have hpost : seq k ⊆ G.pruneLowDegreeStep (seq k) := by rw [heq, hfix]
  exact (le_twoCore_of_hasMinDegreeTwo (hasMinDegreeTwo_induce_top_iff.mpr hpost)).1

/-- On a finite graph, iterating `G.pruneLowDegreeStep` `Nat.card V` times from `Set.univ`
recovers `G.twoCore.verts`. -/
theorem iterate_pruneLowDegreeStep_univ_eq_twoCore_verts (G : SimpleGraph V) [Finite V] :
    (G.pruneLowDegreeStep)^[Nat.card V] Set.univ = G.twoCore.verts :=
  G.iterate_pruneLowDegreeStep_univ_eq_twoCore_verts_of_le le_rfl

/-- `Fintype.card` version of `iterate_pruneLowDegreeStep_univ_eq_twoCore_verts`. -/
theorem iterate_card_pruneLowDegreeStep_univ_eq_twoCore_verts (G : SimpleGraph V) [Fintype V] :
    (G.pruneLowDegreeStep)^[Fintype.card V] Set.univ = G.twoCore.verts := by
  rw [← Nat.card_eq_fintype_card]
  exact G.iterate_pruneLowDegreeStep_univ_eq_twoCore_verts

end PruneLowDegree

/-! ### 3. Cycles, Forest Characterization, and Connectedness -/

section CyclesForestConnected

variable {V : Type*}

/-- The traced subgraph `c.toSubgraph` of any simple cycle `c` has minimum degree at least `2`. -/
theorem Walk.IsCycle.hasMinDegreeTwo_toSubgraph {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) : G.HasMinDegreeTwo c.toSubgraph := by
  classical
  intro v hv
  have hv_supp : v ∈ c.support := c.mem_verts_toSubgraph.mp hv
  let c' := c.rotate v hv_supp
  have hc' : c'.IsCycle := hc.rotate hv_supp
  have hsub_eq : c'.toSubgraph = c.toSubgraph := c.toSubgraph_rotate hv_supp
  have ha₁ : c.toSubgraph.Adj v c'.snd := hsub_eq ▸ c'.toSubgraph_adj_snd hc'.not_nil
  have ha₂ : c.toSubgraph.Adj v c'.penultimate :=
    hsub_eq ▸ (c'.toSubgraph_adj_penultimate hc'.not_nil).symm
  exact ⟨c'.snd, ha₁.snd_mem, c'.penultimate, ha₂.snd_mem, hc'.snd_ne_penultimate, ha₁, ha₂⟩

/-- Every simple cycle's traced subgraph is contained in `G.twoCore`. -/
theorem Walk.IsCycle.toSubgraph_le_twoCore {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) : c.toSubgraph ≤ G.twoCore :=
  le_twoCore_of_hasMinDegreeTwo hc.hasMinDegreeTwo_toSubgraph

/-- Every vertex on a simple cycle of `G` belongs to `G.twoCore.verts`. -/
theorem Walk.IsCycle.mem_twoCore_verts {G : SimpleGraph V} {u v : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hv : v ∈ c.support) : v ∈ G.twoCore.verts :=
  hc.toSubgraph_le_twoCore.1 (c.mem_verts_toSubgraph.mpr hv)

/-- Every edge on a simple cycle of `G` belongs to `G.twoCore.edgeSet`. -/
theorem Walk.IsCycle.edges_subset_twoCore {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) {e : Sym2 V} (he : e ∈ c.edges) : e ∈ G.twoCore.edgeSet :=
  Subgraph.edgeSet_mono hc.toSubgraph_le_twoCore (c.mem_edges_toSubgraph.mpr he)

/-- Set-inclusion form of `Walk.IsCycle.edges_subset_twoCore`. -/
theorem Walk.IsCycle.edgeSet_subset_twoCore {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) : c.edgeSet ⊆ G.twoCore.edgeSet :=
  c.edgeSet_toSubgraph ▸ Subgraph.edgeSet_mono hc.toSubgraph_le_twoCore

/-- If `G.twoCore = ⊥`, then `G` is acyclic (valid without finiteness assumptions). -/
theorem isAcyclic_of_twoCore_eq_bot {G : SimpleGraph V} (hbot : G.twoCore = ⊥) : G.IsAcyclic := by
  intro u c hc
  have hu : u ∈ G.twoCore.verts := hc.mem_twoCore_verts c.start_mem_support
  rw [hbot] at hu
  exact hu

/-- On a finite graph, `G.twoCore = ⊥` if and only if `G` is acyclic. -/
theorem twoCore_eq_bot_iff_isAcyclic {G : SimpleGraph V} [Finite V] :
    G.twoCore = ⊥ ↔ G.IsAcyclic := by
  refine ⟨isAcyclic_of_twoCore_eq_bot, fun hAcyc ↦ ?_⟩
  classical
  cases nonempty_fintype V
  by_contra hne
  have : Nonempty G.twoCore.verts := (twoCore_ne_bot_iff_verts_nonempty.mp hne).to_subtype
  obtain ⟨v, hv⟩ := (hAcyc.subgraph G.twoCore).exists_degree_le_one
  have hge := two_le_degree_twoCore_coe v
  rw [← ncard_neighborSet] at hv hge
  omega

/-- On a finite graph, `G.twoCore.verts = ∅` if and only if `G` is acyclic. -/
theorem twoCore_verts_eq_empty_iff_isAcyclic {G : SimpleGraph V} [Finite V] :
    G.twoCore.verts = ∅ ↔ G.IsAcyclic :=
  twoCore_eq_bot_iff_verts_eq_empty.symm.trans twoCore_eq_bot_iff_isAcyclic

/-- On a finite graph, `G.twoCore.verts` is nonempty if and only if `G` is not acyclic. -/
theorem twoCore_verts_nonempty_iff_not_isAcyclic {G : SimpleGraph V} [Finite V] :
    G.twoCore.verts.Nonempty ↔ ¬ G.IsAcyclic :=
  twoCore_ne_bot_iff_verts_nonempty.symm.trans twoCore_eq_bot_iff_isAcyclic.not

private theorem isPath_internal_two_neighbors {G : SimpleGraph V} {x y v : V} {p : G.Walk x y}
    (hp : p.IsPath) (hv : v ∈ p.support) (hvx : v ≠ x) (hvy : v ≠ y) :
    ∃ u₁ ∈ p.toSubgraph.verts, ∃ u₂ ∈ p.toSubgraph.verts,
      u₁ ≠ u₂ ∧ p.toSubgraph.Adj v u₁ ∧ p.toSubgraph.Adj v u₂ := by
  obtain ⟨p₀, p₁, _, _, rfl⟩ := hp.mem_support_iff_exists_append.mp hv
  have hp₀_not_nil : ¬ p₀.Nil := fun hnil ↦ by cases hnil; exact hvx rfl
  have hp₁_not_nil : ¬ p₁.Nil := fun hnil ↦ by cases hnil; exact hvy rfl
  have ha₁_p₀ : p₀.toSubgraph.Adj v p₀.penultimate :=
    (p₀.toSubgraph_adj_penultimate hp₀_not_nil).symm
  have ha₂_p₁ : p₁.toSubgraph.Adj v p₁.snd := p₁.toSubgraph_adj_snd hp₁_not_nil
  have ha₁ : (p₀.append p₁).toSubgraph.Adj v p₀.penultimate := by
    rw [Walk.toSubgraph_append]; exact Or.inl ha₁_p₀
  have ha₂ : (p₀.append p₁).toSubgraph.Adj v p₁.snd := by
    rw [Walk.toSubgraph_append]; exact Or.inr ha₂_p₁
  have hnodup : (p₀.support ++ p₁.support.tail).Nodup :=
    Walk.support_append p₀ p₁ ▸ hp.support_nodup
  have hmem₁ : p₀.penultimate ∈ p₀.support := p₀.mem_verts_toSubgraph.mp ha₁_p₀.snd_mem
  have hmem₂ : p₁.snd ∈ p₁.support.tail := by
    cases p₁ with
    | nil => exact (hp₁_not_nil Walk.Nil.nil).elim
    | cons h q =>
      rw [Walk.support_cons, List.tail_cons, Walk.snd_cons]
      exact q.start_mem_support
  exact ⟨p₀.penultimate, ha₁.snd_mem, p₁.snd, ha₂.snd_mem,
    fun heq ↦ List.disjoint_of_nodup_append hnodup hmem₁ (heq ▸ hmem₂), ha₁, ha₂⟩

/-- Every simple path in `G` whose endpoints both belong to `G.twoCore.verts` has its entire traced
subgraph contained in `G.twoCore`. -/
theorem Walk.IsPath.toSubgraph_le_twoCore {G : SimpleGraph V} {x y : V} {p : G.Walk x y}
    (hp : p.IsPath) (hx : x ∈ G.twoCore.verts) (hy : y ∈ G.twoCore.verts) :
    p.toSubgraph ≤ G.twoCore := by
  have hH : G.HasMinDegreeTwo (G.twoCore ⊔ p.toSubgraph) := by
    intro v hv
    have hvK_or : v ∈ G.twoCore.verts ∨ (v ∈ p.support ∧ v ≠ x ∧ v ≠ y) := by
      rcases hv with hvC | hvP
      · exact Or.inl hvC
      · by_cases hvx : v = x
        · exact Or.inl (hvx ▸ hx)
        · by_cases hvy : v = y
          · exact Or.inl (hvy ▸ hy)
          · exact Or.inr ⟨p.mem_verts_toSubgraph.mp hvP, hvx, hvy⟩
    rcases hvK_or with hvK | ⟨hvP, hvx, hvy⟩
    · obtain ⟨u₁, hu₁, u₂, hu₂, hne, ha₁, ha₂⟩ := G.hasMinDegreeTwo_twoCore v hvK
      exact ⟨u₁, Or.inl hu₁, u₂, Or.inl hu₂, hne, Or.inl ha₁, Or.inl ha₂⟩
    · obtain ⟨u₁, hu₁, u₂, hu₂, hne, ha₁, ha₂⟩ := isPath_internal_two_neighbors hp hvP hvx hvy
      exact ⟨u₁, Or.inr hu₁, u₂, Or.inr hu₂, hne, Or.inr ha₁, Or.inr ha₂⟩
  exact le_sup_right.trans (le_twoCore_of_hasMinDegreeTwo hH)

/-- Every vertex on a simple path between two vertices of `G.twoCore` lies in `G.twoCore.verts`. -/
theorem Walk.IsPath.mem_twoCore_verts {G : SimpleGraph V} {x y v : V} {p : G.Walk x y}
    (hp : p.IsPath) (hx : x ∈ G.twoCore.verts) (hy : y ∈ G.twoCore.verts) (hv : v ∈ p.support) :
    v ∈ G.twoCore.verts :=
  (hp.toSubgraph_le_twoCore hx hy).1 (p.mem_verts_toSubgraph.mpr hv)

/-- Every edge on a simple path between two vertices of `G.twoCore` lies in `G.twoCore.edgeSet`. -/
theorem Walk.IsPath.edges_subset_twoCore {G : SimpleGraph V} {x y : V} {p : G.Walk x y}
    (hp : p.IsPath) (hx : x ∈ G.twoCore.verts) (hy : y ∈ G.twoCore.verts)
    {e : Sym2 V} (he : e ∈ p.edges) : e ∈ G.twoCore.edgeSet :=
  Subgraph.edgeSet_mono (hp.toSubgraph_le_twoCore hx hy) (p.mem_edges_toSubgraph.mpr he)

/-- If `G` is connected and `G.twoCore.verts` is nonempty, then `G.twoCore.coe` is connected. -/
theorem Connected.twoCore_coe_connected {G : SimpleGraph V} (hG : G.Connected)
    (hne : G.twoCore.verts.Nonempty) : G.twoCore.coe.Connected := by
  classical
  have : Nonempty G.twoCore.verts := hne.to_subtype
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨p, hp⟩ := (hG x y).exists_isPath
  exact ⟨p.mapToSubgraph.map (Subgraph.inclusion (hp.toSubgraph_le_twoCore hx hy))⟩

/-- If `G` is connected and `G.twoCore.verts` is nonempty, then `G.twoCore` is a connected
subgraph. -/
theorem Connected.twoCore_connected {G : SimpleGraph V} (hG : G.Connected)
    (hne : G.twoCore.verts.Nonempty) : G.twoCore.Connected :=
  ⟨hG.twoCore_coe_connected hne⟩

end CyclesForestConnected

/-! ### 4. Hanging-Tree Decomposition Outside `G.twoCore` -/

section HangingTreeDecomposition

variable {V : Type*}

/-- Every edge of `G` outside `G.twoCore.edgeSet` is a bridge of `G`. -/
theorem isBridge_of_notMem_twoCore_edgeSet {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) (he' : e ∉ G.twoCore.edgeSet) : G.IsBridge e :=
  (isBridge_iff_forall_cycle_notMem he).mpr fun _ _ hc hmem ↦ he' (hc.edges_subset_twoCore hmem)

/-- Set-difference form of `isBridge_of_notMem_twoCore_edgeSet`. -/
theorem isBridge_of_mem_edgeSet_sdiff_twoCore {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet \ G.twoCore.edgeSet) : G.IsBridge e :=
  isBridge_of_notMem_twoCore_edgeSet he.1 he.2

/-- The subgraph of `G` induced on `G.twoCore.vertsᶜ` is acyclic. -/
theorem isAcyclic_induce_compl_twoCore_verts (G : SimpleGraph V) :
    (G.induce G.twoCore.vertsᶜ).IsAcyclic := by
  intro v c hc
  let emb : G.induce G.twoCore.vertsᶜ ↪g G := Embedding.induce (G := G) G.twoCore.vertsᶜ
  exact v.property ((hc.map emb.injective).mem_twoCore_verts
    (Walk.start_mem_support (c.map emb.toHom)))

private def componentComplToSimpleGraphIso {G : SimpleGraph V} {K : Set V}
    (C : G.ComponentCompl K) : C.toSimpleGraph ≃g G.induce (C : Set V) where
  toFun x := ⟨x.val.val, x.val.property, x.property⟩
  invFun y := ⟨⟨y.val, C.notMem_of_mem y.property⟩, y.property.choose_spec⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Every connected component `C : G.ComponentCompl G.twoCore.verts` of `G - V(G.twoCore)` induces
a tree `G.induce (C : Set V)`. -/
theorem isTree_induce_componentCompl_twoCore {G : SimpleGraph V}
    (C : G.ComponentCompl G.twoCore.verts) : (G.induce (C : Set V)).IsTree :=
  (componentComplToSimpleGraphIso C).isTree_iff.mp
    ((G.isAcyclic_induce_compl_twoCore_verts).isTree_connectedComponent C)

/-- In a connected graph `G` with nonempty `2`-core, every connected component
`C : G.ComponentCompl G.twoCore.verts` of `G - V(G.twoCore)` is joined to `G.twoCore.verts` by a
unique boundary edge `p : V × V` with `p.1 ∈ G.twoCore.verts`, `p.2 ∈ (C : Set V)`, and
`G.Adj p.1 p.2`. -/
theorem existsUnique_adj_twoCore_of_componentCompl {G : SimpleGraph V}
    (hG : G.Connected) (hne : G.twoCore.verts.Nonempty)
    (C : G.ComponentCompl G.twoCore.verts) :
    ∃! p : V × V, p.1 ∈ G.twoCore.verts ∧ p.2 ∈ (C : Set V) ∧ G.Adj p.1 p.2 := by
  classical
  obtain ⟨⟨u₂, x₂⟩, hu₂, hx₂, hadj_ck⟩ := C.exists_adj_boundary_pair hG.preconnected hne
  dsimp only at hu₂ hx₂ hadj_ck
  refine ⟨(x₂, u₂), ⟨hx₂, hu₂, hadj_ck.symm⟩, ?_⟩
  rintro ⟨x₁, u₁⟩ ⟨hx₁, hu₁, hadj₁⟩
  dsimp only at hx₁ hu₁ hadj₁
  by_contra hne_pair
  have hadj₂ : G.Adj x₂ u₂ := hadj_ck.symm
  obtain ⟨p, hp, hp_mem_C⟩ : ∃ p : G.Walk u₁ u₂, p.IsPath ∧ ∀ z ∈ p.support, z ∈ (C : Set V) := by
    obtain ⟨q, hq⟩ := ((isTree_induce_componentCompl_twoCore C).connected
      ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩).exists_isPath
    let embC : G.induce (C : Set V) ↪g G := Embedding.induce (G := G) (C : Set V)
    refine ⟨q.map embC.toHom, hq.map embC.injective, ?_⟩
    suffices ∀ {a b : (C : Set V)} (r : (G.induce (C : Set V)).Walk a b) (z : V),
        z ∈ (r.map embC.toHom).support → z ∈ (C : Set V) from this q
    intro a b r
    induction r with
    | @nil a =>
      intro z hz
      rw [Walk.map_nil, Walk.support_nil, List.mem_singleton] at hz
      exact hz ▸ a.property
    | @cons a b d hab r ih =>
      intro z hz
      rw [Walk.map_cons, Walk.support_cons, List.mem_cons] at hz
      exact hz.elim (fun hza ↦ hza ▸ a.property) (ih z)
  let H : G.Subgraph :=
    G.twoCore ⊔ (G.subgraphOfAdj hadj₁ ⊔ (p.toSubgraph ⊔ G.subgraphOfAdj hadj₂))
  have hle_e₁ : G.subgraphOfAdj hadj₁ ≤ H := le_sup_left.trans le_sup_right
  have hle_p : p.toSubgraph ≤ H := le_sup_left.trans (le_sup_right.trans le_sup_right)
  have hle_e₂ : G.subgraphOfAdj hadj₂ ≤ H := le_sup_right.trans (le_sup_right.trans le_sup_right)
  have hH_min : G.HasMinDegreeTwo H := by
    intro v hv
    have hv_cases : v ∈ G.twoCore.verts ∨ v ∈ p.support := by
      simp only [H, Subgraph.verts_sup, subgraphOfAdj_verts, Walk.verts_toSubgraph,
        Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hv
      rcases hv with hvK | ((rfl | rfl) | (hvP | (rfl | rfl)))
      · exact Or.inl hvK
      · exact Or.inl hx₁
      · exact Or.inr p.start_mem_support
      · exact Or.inr hvP
      · exact Or.inl hx₂
      · exact Or.inr p.end_mem_support
    rcases hv_cases with hvK | hvP
    · obtain ⟨w₁, hw₁, w₂, hw₂, hne_w, ha₁, ha₂⟩ := G.hasMinDegreeTwo_twoCore v hvK
      exact ⟨w₁, Or.inl hw₁, w₂, Or.inl hw₂, hne_w, Or.inl ha₁, Or.inl ha₂⟩
    · rcases eq_or_ne u₁ u₂ with rfl | hu_eq
      · have hp_nil : p = .nil := Walk.eq_nil_iff_nil.mpr (Walk.isPath_iff_nil.mp hp)
        have hv_eq : v = u₁ := by rw [hp_nil] at hvP; exact List.mem_singleton.mp hvP
        rw [hv_eq]
        have ha₁ : H.Adj u₁ x₁ := hle_e₁.2 (subgraphOfAdj_adj_self hadj₁).symm
        have ha₂ : H.Adj u₁ x₂ := hle_e₂.2 (subgraphOfAdj_adj_self hadj₂).symm
        exact ⟨x₁, ha₁.snd_mem, x₂, ha₂.snd_mem, fun hxeq ↦ hne_pair (Prod.ext hxeq rfl), ha₁, ha₂⟩
      · have hp_not_nil : ¬ p.Nil := fun hnil ↦ by cases hnil; exact hu_eq rfl
        rcases eq_or_ne v u₁ with rfl | hv₁
        · have ha₁ : H.Adj v x₁ := hle_e₁.2 (subgraphOfAdj_adj_self hadj₁).symm
          have ha₂_p : p.toSubgraph.Adj v p.snd := p.toSubgraph_adj_snd hp_not_nil
          have hsnd_C := hp_mem_C p.snd (p.mem_verts_toSubgraph.mp ha₂_p.snd_mem)
          exact ⟨x₁, ha₁.snd_mem, p.snd, hle_p.1 ha₂_p.snd_mem,
            fun heq ↦ C.notMem_of_mem hsnd_C (heq ▸ hx₁), ha₁, hle_p.2 ha₂_p⟩
        · rcases eq_or_ne v u₂ with rfl | hv₂
          · have ha₁ : H.Adj v x₂ := hle_e₂.2 (subgraphOfAdj_adj_self hadj₂).symm
            have ha₂_p : p.toSubgraph.Adj v p.penultimate :=
              (p.toSubgraph_adj_penultimate hp_not_nil).symm
            have hpen_C := hp_mem_C p.penultimate (p.mem_verts_toSubgraph.mp ha₂_p.snd_mem)
            exact ⟨x₂, ha₁.snd_mem, p.penultimate, hle_p.1 ha₂_p.snd_mem,
              fun heq ↦ C.notMem_of_mem hpen_C (heq ▸ hx₂), ha₁, hle_p.2 ha₂_p⟩
          · obtain ⟨w₁, hw₁, w₂, hw₂, hne_w, ha₁, ha₂⟩ :=
              isPath_internal_two_neighbors hp hvP hv₁ hv₂
            exact ⟨w₁, hle_p.1 hw₁, w₂, hle_p.1 hw₂, hne_w, hle_p.2 ha₁, hle_p.2 ha₂⟩
  exact C.notMem_of_mem hu₁ ((le_twoCore_of_hasMinDegreeTwo hH_min).1
    (hle_p.1 p.start_mem_verts_toSubgraph))

/-- The unique boundary pair `(x, u)` with `x ∈ G.twoCore.verts`, `u ∈ (C : Set V)`, and
`G.Adj x u` for a complement component `C : G.ComponentCompl G.twoCore.verts`. -/
noncomputable def ComponentCompl.twoCoreBoundaryPair {G : SimpleGraph V}
    (hG : G.Connected) (hne : G.twoCore.verts.Nonempty)
    (C : G.ComponentCompl G.twoCore.verts) : V × V :=
  (existsUnique_adj_twoCore_of_componentCompl hG hne C).choose

/-- The unique attachment root in `G.twoCore.verts` of a complement component
`C : G.ComponentCompl G.twoCore.verts`. -/
@[expose] noncomputable def ComponentCompl.twoCoreRoot {G : SimpleGraph V}
    (hG : G.Connected) (hne : G.twoCore.verts.Nonempty)
    (C : G.ComponentCompl G.twoCore.verts) : V :=
  (C.twoCoreBoundaryPair hG hne).1

/-- Definitional unfolding of `ComponentCompl.twoCoreRoot`. -/
theorem ComponentCompl.twoCoreRoot_def {G : SimpleGraph V}
    (hG : G.Connected) (hne : G.twoCore.verts.Nonempty)
    (C : G.ComponentCompl G.twoCore.verts) :
    C.twoCoreRoot hG hne = (C.twoCoreBoundaryPair hG hne).1 := rfl

/-- The unique entry vertex inside `(C : Set V)` adjacent to `G.twoCore.verts`. -/
@[expose] noncomputable def ComponentCompl.twoCoreEntry {G : SimpleGraph V}
    (hG : G.Connected) (hne : G.twoCore.verts.Nonempty)
    (C : G.ComponentCompl G.twoCore.verts) : V :=
  (C.twoCoreBoundaryPair hG hne).2

/-- Definitional unfolding of `ComponentCompl.twoCoreEntry`. -/
theorem ComponentCompl.twoCoreEntry_def {G : SimpleGraph V}
    (hG : G.Connected) (hne : G.twoCore.verts.Nonempty)
    (C : G.ComponentCompl G.twoCore.verts) :
    C.twoCoreEntry hG hne = (C.twoCoreBoundaryPair hG hne).2 := rfl

/-- `C.twoCoreRoot hG hne` belongs to `G.twoCore.verts`. -/
theorem ComponentCompl.twoCoreRoot_mem {G : SimpleGraph V}
    (hG : G.Connected) (hne : G.twoCore.verts.Nonempty)
    (C : G.ComponentCompl G.twoCore.verts) :
    C.twoCoreRoot hG hne ∈ G.twoCore.verts :=
  (existsUnique_adj_twoCore_of_componentCompl hG hne C).choose_spec.1.1

/-- `C.twoCoreEntry hG hne` belongs to `(C : Set V)`. -/
theorem ComponentCompl.twoCoreEntry_mem {G : SimpleGraph V}
    (hG : G.Connected) (hne : G.twoCore.verts.Nonempty)
    (C : G.ComponentCompl G.twoCore.verts) :
    C.twoCoreEntry hG hne ∈ (C : Set V) :=
  (existsUnique_adj_twoCore_of_componentCompl hG hne C).choose_spec.1.2.1

/-- `C.twoCoreRoot hG hne` and `C.twoCoreEntry hG hne` are adjacent in `G`. -/
theorem ComponentCompl.adj_twoCoreRoot_twoCoreEntry {G : SimpleGraph V}
    (hG : G.Connected) (hne : G.twoCore.verts.Nonempty)
    (C : G.ComponentCompl G.twoCore.verts) :
    G.Adj (C.twoCoreRoot hG hne) (C.twoCoreEntry hG hne) :=
  (existsUnique_adj_twoCore_of_componentCompl hG hne C).choose_spec.1.2.2

/-- Any boundary edge `(x, u)` between `G.twoCore.verts` and `C` must equal
`(C.twoCoreRoot hG hne, C.twoCoreEntry hG hne)`. -/
theorem ComponentCompl.eq_twoCoreRoot_and_eq_twoCoreEntry_of_adj {G : SimpleGraph V}
    (hG : G.Connected) (hne : G.twoCore.verts.Nonempty)
    {C : G.ComponentCompl G.twoCore.verts} {x u : V}
    (hx : x ∈ G.twoCore.verts) (hu : u ∈ (C : Set V)) (hxu : G.Adj x u) :
    x = C.twoCoreRoot hG hne ∧ u = C.twoCoreEntry hG hne :=
  Prod.mk.inj ((existsUnique_adj_twoCore_of_componentCompl hG hne C).choose_spec.2
    (x, u) ⟨hx, hu, hxu⟩)

/-- Every neighbor in `G` of any vertex `v ∈ (C : Set V)` lies in `insert x (C : Set V)`, where
`x ∈ G.twoCore.verts` is attached to `C`. -/
theorem adj_mem_insert_componentCompl_twoCore {G : SimpleGraph V}
    (hG : G.Connected) {C : G.ComponentCompl G.twoCore.verts} {x u v w : V}
    (hx : x ∈ G.twoCore.verts) (hu : u ∈ (C : Set V)) (hxu : G.Adj x u)
    (hv : v ∈ (C : Set V)) (hvw : G.Adj v w) :
    w ∈ insert x (C : Set V) := by
  by_cases hwK : w ∈ G.twoCore.verts
  · have hne : G.twoCore.verts.Nonempty := ⟨x, hx⟩
    have hx_root := (C.eq_twoCoreRoot_and_eq_twoCoreEntry_of_adj hG hne hx hu hxu).1
    have hw_root := (C.eq_twoCoreRoot_and_eq_twoCoreEntry_of_adj hG hne hwK hv hvw.symm).1
    exact Set.mem_insert_iff.mpr (Or.inl (hw_root.trans hx_root.symm))
  · exact Set.mem_insert_of_mem x (ComponentCompl.mem_of_adj v w hv hwK hvw)

/-- Rooted version of `adj_mem_insert_componentCompl_twoCore` using `C.twoCoreRoot hG hne`. -/
theorem ComponentCompl.adj_mem_insert_twoCoreRoot {G : SimpleGraph V}
    (hG : G.Connected) (hne : G.twoCore.verts.Nonempty)
    (C : G.ComponentCompl G.twoCore.verts) {v w : V}
    (hv : v ∈ (C : Set V)) (hvw : G.Adj v w) :
    w ∈ insert (C.twoCoreRoot hG hne) (C : Set V) :=
  adj_mem_insert_componentCompl_twoCore hG (C.twoCoreRoot_mem hG hne)
    (C.twoCoreEntry_mem hG hne) (C.adj_twoCoreRoot_twoCoreEntry hG hne) hv hvw

/-- For an attachment vertex `x` adjacent to `u ∈ (C : Set V)` of a complement component `C`,
the induced subgraph `G.induce (insert x (C : Set V))` is a tree. -/
theorem isTree_induce_insert_componentCompl_twoCore {G : SimpleGraph V}
    {C : G.ComponentCompl G.twoCore.verts} {x u : V}
    (hu : u ∈ (C : Set V)) (hxu : G.Adj x u) :
    (G.induce (insert x (C : Set V))).IsTree := by
  have htreeC := isTree_induce_componentCompl_twoCore C
  let emb : G.induce (C : Set V) →g G.induce (insert x (C : Set V)) :=
    G.induceHom Hom.id (Set.subset_insert x (C : Set V))
  let x' : (insert x (C : Set V) : Set V) := ⟨x, Set.mem_insert x _⟩
  let u' : (insert x (C : Set V) : Set V) := ⟨u, Set.mem_insert_of_mem x hu⟩
  have hreach_x : ∀ z : (insert x (C : Set V) : Set V),
      (G.induce (insert x (C : Set V))).Reachable x' z := by
    rintro ⟨z, rfl | hzC⟩
    · exact Reachable.refl x'
    · exact (Adj.reachable (show (G.induce (insert x (C : Set V))).Adj x' u' from hxu)).trans
        ((htreeC.connected ⟨u, hu⟩ ⟨z, hzC⟩).map emb)
  have hConn : (G.induce (insert x (C : Set V))).Connected := by
    have : Nonempty (insert x (C : Set V) : Set V) := ⟨x'⟩
    exact ⟨fun a b ↦ (hreach_x a).symm.trans (hreach_x b)⟩
  refine ⟨hConn, fun z c hc ↦ ?_⟩
  let embG : G.induce (insert x (C : Set V)) ↪g G :=
    Embedding.induce (G := G) (insert x (C : Set V))
  have hcG : (c.map embG.toHom).IsCycle := hc.map embG.injective
  have heq_x : ∀ w : (insert x (C : Set V) : Set V), w ∈ c.support → w = x' := fun w hw ↦ by
    have hwK : w.val ∈ G.twoCore.verts :=
      hcG.mem_twoCore_verts (by rw [Walk.support_map]; exact List.mem_map_of_mem hw)
    rcases w.property with hwx | hwC
    · exact Subtype.ext hwx
    · exact (C.notMem_of_mem hwC hwK).elim
  exact (c.adj_snd hc.not_nil).ne
    ((heq_x z c.start_mem_support).trans (heq_x c.snd (c.getVert_mem_support 1)).symm)

/-- Rooted version of `isTree_induce_insert_componentCompl_twoCore` using `C.twoCoreRoot hG hne`. -/
theorem ComponentCompl.isTree_induce_insert_twoCoreRoot {G : SimpleGraph V}
    (hG : G.Connected) (hne : G.twoCore.verts.Nonempty)
    (C : G.ComponentCompl G.twoCore.verts) :
    (G.induce (insert (C.twoCoreRoot hG hne) (C : Set V))).IsTree :=
  isTree_induce_insert_componentCompl_twoCore
    (C.twoCoreEntry_mem hG hne) (C.adj_twoCoreRoot_twoCoreEntry hG hne)

/-- For `x ∈ G.twoCore.verts` and `u ∈ G.neighborSet x \ G.twoCore.verts`, `(x, u)` is the unique
boundary edge between `G.twoCore.verts` and `G.componentComplMk hu.2`, so `x` is the unique
attachment vertex of `G.componentComplMk hu.2` in `G.twoCore.verts`. -/
theorem existsUnique_adj_twoCore_componentComplMk {G : SimpleGraph V}
    (hG : G.Connected) {x u : V} (hx : x ∈ G.twoCore.verts)
    (hu : u ∈ G.neighborSet x \ G.twoCore.verts) :
    (∀ y ∈ G.twoCore.verts, ∀ v ∈ (G.componentComplMk hu.2 : Set V),
      G.Adj y v ↔ y = x ∧ v = u) ∧
    ∃! y : V, y ∈ G.twoCore.verts ∧ ∃ v ∈ (G.componentComplMk hu.2 : Set V), G.Adj y v := by
  have hne : G.twoCore.verts.Nonempty := ⟨x, hx⟩
  let C := G.componentComplMk hu.2
  have huC : u ∈ (C : Set V) := G.componentComplMk_mem hu.2
  have hiff : ∀ y ∈ G.twoCore.verts, ∀ v ∈ (C : Set V), G.Adj y v ↔ y = x ∧ v = u := by
    intro y hy v hv
    refine ⟨fun hyv ↦ ?_, fun ⟨hyx, hvu⟩ ↦ hyx ▸ hvu ▸ hu.1⟩
    have hx_eq := C.eq_twoCoreRoot_and_eq_twoCoreEntry_of_adj hG hne hx huC hu.1
    have hy_eq := C.eq_twoCoreRoot_and_eq_twoCoreEntry_of_adj hG hne hy hv hyv
    exact ⟨hy_eq.1.trans hx_eq.1.symm, hy_eq.2.trans hx_eq.2.symm⟩
  exact ⟨hiff, x, ⟨hx, u, huC, hu.1⟩, fun y ⟨hy, v, hv, hyv⟩ ↦ ((hiff y hy v hv).mp hyv).1⟩

/-- For `x ∈ G.twoCore.verts` and `u ∉ G.twoCore.verts` with `G.Adj x u`, the root of
`G.componentComplMk hu` is `x` and its entry vertex is `u`. -/
theorem twoCoreRoot_and_entry_componentComplMk_of_adj {G : SimpleGraph V}
    (hG : G.Connected) (hne : G.twoCore.verts.Nonempty)
    {x u : V} (hx : x ∈ G.twoCore.verts) (hu : u ∉ G.twoCore.verts) (hxu : G.Adj x u) :
    (G.componentComplMk hu).twoCoreRoot hG hne = x ∧
      (G.componentComplMk hu).twoCoreEntry hG hne = u := by
  have h := (G.componentComplMk hu).eq_twoCoreRoot_and_eq_twoCoreEntry_of_adj hG hne
    hx (G.componentComplMk_mem hu) hxu
  exact ⟨h.1.symm, h.2.symm⟩

/-- Distinct non-core neighbors `u₁, u₂ ∈ G.neighborSet x \ G.twoCore.verts` of
`x ∈ G.twoCore.verts` determine distinct (hence disjoint) complement components of
`G - V(G.twoCore)`. -/
theorem componentComplMk_injOn_neighborSet_sdiff_twoCore {G : SimpleGraph V}
    (hG : G.Connected) {x u₁ u₂ : V} (hx : x ∈ G.twoCore.verts)
    (hu₁ : u₁ ∈ G.neighborSet x \ G.twoCore.verts)
    (hu₂ : u₂ ∈ G.neighborSet x \ G.twoCore.verts)
    (heq : G.componentComplMk hu₁.2 = G.componentComplMk hu₂.2) : u₁ = u₂ := by
  have hne : G.twoCore.verts.Nonempty := ⟨x, hx⟩
  have h₁ := (twoCoreRoot_and_entry_componentComplMk_of_adj hG hne hx hu₁.2 hu₁.1).2
  have h₂ := (twoCoreRoot_and_entry_componentComplMk_of_adj hG hne hx hu₂.2 hu₂.1).2
  exact (heq ▸ h₁).symm.trans h₂

end HangingTreeDecomposition

/-! ### 5. Unicyclic 2-Core Identification -/

section UnicyclicTwoCore

variable {V : Type*}

/-- The traced subgraph `c.toSubgraph.coe` of any simple cycle `c : G.Walk u u` is isomorphic to
`cycleGraph c.length`. -/
@[expose] noncomputable def Walk.IsCycle.toSubgraphCoeIsoCycleGraph {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) : c.toSubgraph.coe ≃g cycleGraph c.length := by
  have h3 : 3 ≤ c.length := hc.three_le_length
  let f : Fin c.length → c.toSubgraph.verts := fun i ↦
    ⟨c.getVert i.val, c.mem_verts_toSubgraph.mpr (c.getVert_mem_support i.val)⟩
  have hf_inj : Function.Injective f := fun i j hij ↦
    Fin.ext (hc.getVert_injOn' i.isLt j.isLt (congrArg Subtype.val hij))
  have hf_surj : Function.Surjective f := by
    rintro ⟨w, hw⟩
    obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp (c.mem_verts_toSubgraph.mp hw)
    rcases eq_or_lt_of_le hk with rfl | hlt
    · refine ⟨⟨0, by omega⟩, Subtype.ext ?_⟩
      change c.getVert 0 = c.getVert c.length
      rw [Walk.getVert_zero, c.getVert_length]
    · exact ⟨⟨k, hlt⟩, rfl⟩
  let eqv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  refine { toEquiv := eqv.symm, map_rel_iff' := ?_ }
  intro a b
  obtain ⟨i, rfl⟩ := eqv.surjective a
  obtain ⟨j, rfl⟩ := eqv.surjective b
  simp only [Equiv.symm_apply_apply]
  change (cycleGraph c.length).Adj i j ↔ c.toSubgraph.Adj (c.getVert i.val) (c.getVert j.val)
  have key : ∀ {p q : Fin c.length}, (q - p).val = 1 →
      c.toSubgraph.Adj (c.getVert p.val) (c.getVert q.val) := by
    intro p q hpq
    rcases Nat.lt_or_ge q.val p.val with hqp | hpq_le
    · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hqp)] at hpq
      rw [show p.val = c.length - 1 by omega, show q.val = 0 by omega, Walk.getVert_zero]
      exact c.toSubgraph_adj_penultimate hc.not_nil
    · rw [Fin.sub_val_of_le (Fin.le_def.mpr hpq_le)] at hpq
      rw [show q.val = p.val + 1 by omega]
      exact c.toSubgraph_adj_getVert p.isLt
  refine ⟨fun hadj ↦ (cycleGraph_adj'.mp hadj).elim (fun h ↦ (key h).symm) key, fun hadj ↦ ?_⟩
  obtain ⟨k, hsym, hk⟩ := (c.toSubgraph_adj_iff).mp hadj
  let k' : Fin c.length := ⟨k, hk⟩
  let k_next : Fin c.length := ⟨(k + 1) % c.length, Nat.mod_lt _ (by omega)⟩
  have hget_next : c.getVert (k + 1) = c.getVert k_next.val := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hkeq | hklt
    · have hkeq' : k + 1 = c.length := hkeq
      dsimp [k_next]; rw [hkeq', Nat.mod_self, Walk.getVert_zero, c.getVert_length]
    · dsimp [k_next]; rw [Nat.mod_eq_of_lt hklt]
  rw [hget_next] at hsym
  have hstep : (k_next - k').val = 1 := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hkeq | hklt
    · have hkeq' : k + 1 = c.length := hkeq
      have hk_val : k'.val = c.length - 1 := by dsimp [k']; omega
      have hkn_val : k_next.val = 0 := by dsimp [k_next]; rw [hkeq', Nat.mod_self]
      rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega : k_next.val < k'.val)), hk_val, hkn_val]
      omega
    · have hkn_val : k_next.val = k + 1 := Nat.mod_eq_of_lt hklt
      rw [Fin.sub_val_of_le (Fin.le_def.mpr (by dsimp [k']; omega)), hkn_val]
      dsimp [k']; omega
  rw [cycleGraph_adj']
  rcases Sym2.eq_iff.mp hsym with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have hfk₁ : f k' = f i := Subtype.ext h₁
    have hfk₂ : f k_next = f j := Subtype.ext h₂
    exact Or.inr (hf_inj hfk₁ ▸ hf_inj hfk₂ ▸ hstep)
  · have hfk₁ : f k' = f j := Subtype.ext h₁
    have hfk₂ : f k_next = f i := Subtype.ext h₂
    exact Or.inl (hf_inj hfk₁ ▸ hf_inj hfk₂ ▸ hstep)

private theorem twoCore_eq_top_of_verts_eq_univ {G : SimpleGraph V}
    (huniv : G.twoCore.verts = Set.univ) : G.twoCore = ⊤ :=
  Subgraph.ext huniv (funext₂ fun u v ↦ propext ⟨fun h ↦ h.adj_sub,
    fun h ↦ G.twoCore_isInduced (huniv ▸ Set.mem_univ u) (huniv ▸ Set.mem_univ v) h⟩)

/-- Every vertex of `cycleGraph (n + 3)` lies in `(cycleGraph (n + 3)).twoCore`, so
`(cycleGraph (n + 3)).twoCore = ⊤`. -/
theorem twoCore_cycleGraph_add_three (n : ℕ) : (cycleGraph (n + 3)).twoCore = ⊤ := by
  rw [twoCore_eq_top_iff]
  intro v _
  obtain ⟨u₁, u₂, hne, ha₁, ha₂⟩ := exists_adj_ne_of_two_le_degree
    (le_of_eq (cycleGraph_degree_three_le (n := n) (v := v)).symm)
  exact ⟨u₁, Set.mem_univ u₁, u₂, Set.mem_univ u₂, hne, ha₁, ha₂⟩

/-- The vertex set of `(cycleGraph (n + 3)).twoCore` is `Set.univ`. -/
@[simp]
theorem twoCore_verts_cycleGraph_add_three (n : ℕ) :
    (cycleGraph (n + 3)).twoCore.verts = Set.univ := by
  rw [twoCore_cycleGraph_add_three, Subgraph.verts_top]

section FiniteUnicyclic

variable [Fintype V]

/-- Every finite unicyclic graph has nonempty `2`-core vertex set. -/
theorem IsUnicyclic.twoCore_verts_nonempty {G : SimpleGraph V} [DecidableRel G.Adj]
    (hu : G.IsUnicyclic) : G.twoCore.verts.Nonempty :=
  twoCore_verts_nonempty_iff_not_isAcyclic.mpr hu.not_isAcyclic

/-- In a finite unicyclic graph `G`, `G.twoCore` equals the traced subgraph `c.toSubgraph` of its
unique simple cycle `c`. -/
theorem IsUnicyclic.twoCore_eq_toSubgraph_of_isCycle {G : SimpleGraph V} [DecidableRel G.Adj]
    (hu : G.IsUnicyclic) {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    G.twoCore = c.toSubgraph := by
  classical
  apply le_antisymm _ hc.toSubgraph_le_twoCore
  let K := G.twoCore.coe
  have hneW : Nonempty G.twoCore.verts := hu.twoCore_verts_nonempty.to_subtype
  have hdeg_ge : ∀ w : G.twoCore.verts, 2 ≤ (K.neighborSet w).ncard := fun w ↦ by
    have h := two_le_degree_twoCore_coe w
    rwa [← ncard_neighborSet] at h
  have hnil_edges : c.edges ≠ [] := Walk.edges_eq_nil.not.mpr hc.not_nil
  obtain ⟨e₀, he₀_mem⟩ := List.exists_mem_of_ne_nil c.edges hnil_edges
  obtain ⟨a, b, rfl⟩ := Sym2.exists.mp ⟨e₀, rfl⟩
  have hab_core : G.twoCore.Adj a b := hc.edges_subset_twoCore he₀_mem
  let e₀' : Sym2 G.twoCore.verts := s(⟨a, hab_core.fst_mem⟩, ⟨b, hab_core.snd_mem⟩)
  have he₀'_K : e₀' ∈ K.edgeSet := hab_core
  have htree_del : (G.deleteEdges {s(a, b)}).IsTree :=
    hu.deleteEdge_isTree_of_mem ((SimpleCycle.mem_edges_ofWalk_iff c hc s(a, b)).mpr he₀_mem)
  let delHom : K.deleteEdges {e₀'} →g G.deleteEdges {s(a, b)} :=
    { toFun := Subtype.val
      map_rel' := fun {x y} hxy ↦ by
        rw [deleteEdges_adj] at hxy ⊢
        refine ⟨G.twoCore.adj_sub hxy.1, fun heq ↦ hxy.2 ?_⟩
        rw [Set.mem_singleton_iff] at heq ⊢
        exact (Sym2.eq_iff.mp heq).elim
          (fun ⟨hx, hy⟩ ↦ Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext hx, Subtype.ext hy⟩))
          (fun ⟨hx, hy⟩ ↦ Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext hx, Subtype.ext hy⟩)) }
  have hacyc_Kdel : (K.deleteEdges {e₀'}).IsAcyclic :=
    htree_del.isAcyclic.comap delHom Subtype.val_injective
  have hcard_Kdel : (K.deleteEdges {e₀'}).edgeFinset.card + 1 ≤ Fintype.card G.twoCore.verts := by
    have hncard := hacyc_Kdel.ncard_edgeSet_add_one_le_card
    rwa [← (K.deleteEdges {e₀'}).coe_edgeFinset, Set.ncard_coe_finset,
      Nat.card_eq_fintype_card] at hncard
  have hedge_del : (K.deleteEdges {e₀'}).edgeFinset.card + 1 = K.edgeFinset.card := by
    have hsub : ({e₀'} : Finset (Sym2 G.twoCore.verts)) ⊆ K.edgeFinset :=
      Finset.singleton_subset_iff.mpr (K.mem_edgeFinset.mpr he₀'_K)
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_singleton] at hcard
    have hset : (K.deleteEdges {e₀'}).edgeFinset = K.edgeFinset \ {e₀'} := by
      ext x; rw [mem_edgeFinset, Finset.mem_sdiff, mem_edgeFinset, Finset.mem_singleton,
        edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
    rwa [hset]
  have hsum_deg : ∑ w : G.twoCore.verts, (K.neighborSet w).ncard ≤ ∑ _w : G.twoCore.verts, 2 := by
    have hhand := K.sum_degrees_eq_twice_card_edges
    simp_rw [← ncard_neighborSet] at hhand
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    omega
  have hdeg_eq_two : ∀ w : G.twoCore.verts, (K.neighborSet w).ncard = 2 := fun w ↦ by
    have hsum_eq : (∑ _x : G.twoCore.verts, 2) = ∑ x : G.twoCore.verts, (K.neighborSet x).ncard :=
      le_antisymm (Finset.sum_le_sum fun x _ ↦ hdeg_ge x) hsum_deg
    have heq := (Finset.sum_eq_sum_iff_of_le (fun x _ ↦ hdeg_ge x)).mp hsum_eq w (Finset.mem_univ w)
    exact heq.symm
  have hclosed_adj : ∀ v ∈ c.toSubgraph.verts, ∀ w : V,
      G.twoCore.Adj v w → c.toSubgraph.Adj v w := by
    intro v hv w hvw
    have hvK : v ∈ G.twoCore.verts := hc.toSubgraph_le_twoCore.1 hv
    obtain ⟨u₁, hu₁, u₂, hu₂, hne_u, ha₁, ha₂⟩ := hc.hasMinDegreeTwo_toSubgraph v hv
    let u₁' : G.twoCore.verts := ⟨u₁, hc.toSubgraph_le_twoCore.1 hu₁⟩
    let u₂' : G.twoCore.verts := ⟨u₂, hc.toSubgraph_le_twoCore.1 hu₂⟩
    have hne_u' : u₁' ≠ u₂' := fun heq ↦ hne_u (congrArg Subtype.val heq)
    have hpair_eq : ({u₁', u₂'} : Finset G.twoCore.verts) = K.neighborFinset ⟨v, hvK⟩ := by
      refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]
        exact hz.elim (fun h ↦ h ▸ hc.toSubgraph_le_twoCore.2 ha₁)
          (fun h ↦ h ▸ hc.toSubgraph_le_twoCore.2 ha₂)
      · rw [card_neighborFinset_eq_degree, ← ncard_neighborSet, hdeg_eq_two ⟨v, hvK⟩,
          Finset.card_pair hne_u']
    have hw_mem : (⟨w, hvw.snd_mem⟩ : G.twoCore.verts) ∈ ({u₁', u₂'} : Finset _) := by
      rw [hpair_eq, mem_neighborFinset]; exact hvw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
    rcases hw_mem with hw₁ | hw₂
    · have hw₁' : w = u₁ := congrArg Subtype.val hw₁
      rw [hw₁']
      exact ha₁
    · have hw₂' : w = u₂ := congrArg Subtype.val hw₂
      rw [hw₂']
      exact ha₂
  have hconnK : K.Connected := hu.1.twoCore_coe_connected hu.twoCore_verts_nonempty
  have hu_mem_c : u ∈ c.toSubgraph.verts := c.start_mem_verts_toSubgraph
  have hverts_sub : G.twoCore.verts ⊆ c.toSubgraph.verts := by
    intro z hzK
    obtain ⟨q⟩ := hconnK ⟨u, hc.toSubgraph_le_twoCore.1 hu_mem_c⟩ ⟨z, hzK⟩
    suffices ∀ {x y : G.twoCore.verts}, K.Walk x y →
        x.val ∈ c.toSubgraph.verts → y.val ∈ c.toSubgraph.verts from this q hu_mem_c
    intro x y r
    induction r with
    | nil => exact id
    | @cons x m _ hxm _ ih => exact fun hx_c ↦ ih (hclosed_adj x.val hx_c m.val hxm).snd_mem
  exact ⟨hverts_sub, fun x y hxy ↦ hclosed_adj x (hverts_sub hxy.fst_mem) y hxy⟩

/-- For any simple cycle `γ : SimpleCycle G` of a finite unicyclic graph `G`, `G.twoCore.coe` is
isomorphic to `cycleGraph γ.length`. -/
theorem IsUnicyclic.twoCore_iso_cycleGraph_of_simpleCycle {G : SimpleGraph V}
    [DecidableRel G.Adj] (hu : G.IsUnicyclic) (γ : SimpleCycle G) :
    Nonempty (G.twoCore.coe ≃g cycleGraph γ.length) := by
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rw [SimpleCycle.length_ofWalk, hu.twoCore_eq_toSubgraph_of_isCycle hc]
  exact ⟨hc.toSubgraphCoeIsoCycleGraph⟩

/-- The `2`-core of any finite unicyclic graph is isomorphic to `cycleGraph n` for some `n ≥ 3`
(specifically, `n` equals the length of the unique `SimpleCycle` of `G`). -/
theorem IsUnicyclic.exists_twoCore_iso_cycleGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    (hu : G.IsUnicyclic) : ∃ n ≥ 3, Nonempty (G.twoCore.coe ≃g cycleGraph n) := by
  obtain ⟨γ, -, -⟩ := hu.existsUnique_simpleCycle
  exact ⟨γ.length, γ.three_le_length, hu.twoCore_iso_cycleGraph_of_simpleCycle γ⟩

/-- For a finite unicyclic graph `G`, `G.twoCore.verts = Set.univ` if and only if `G` is
isomorphic to `cycleGraph (Fintype.card V)`. -/
theorem IsUnicyclic.twoCore_verts_eq_univ_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hu : G.IsUnicyclic) :
    G.twoCore.verts = Set.univ ↔ Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  constructor
  · intro huniv
    have htop := twoCore_eq_top_of_verts_eq_univ huniv
    obtain ⟨n, _, ⟨e₀⟩⟩ := hu.exists_twoCore_iso_cycleGraph
    have e₁ : G ≃g cycleGraph n :=
      Subgraph.topIso.symm.trans
        ((htop ▸ Iso.refl : (⊤ : G.Subgraph).coe ≃g G.twoCore.coe).trans e₀)
    have hcard : Fintype.card V = n := by
      have hc := Fintype.card_congr e₁.toEquiv; rwa [Fintype.card_fin] at hc
    exact ⟨hcard ▸ e₁⟩
  · rintro ⟨e⟩
    have h3 : 3 ≤ Fintype.card V := three_le_card_of_not_isAcyclic hu.not_isAcyclic
    have hadd : (Fintype.card V - 3) + 3 = Fintype.card V := by omega
    have hverts_cyc : (cycleGraph (Fintype.card V)).twoCore.verts = Set.univ := by
      rw [← hadd, twoCore_verts_cycleGraph_add_three]
    have himg := e.symm.image_twoCore_verts
    rw [hverts_cyc, Set.image_univ, Set.range_eq_univ.mpr e.symm.surjective] at himg
    exact himg.symm

/-- If `hu : G.IsUnicyclic` and `G.twoCore.coe ≃g cycleGraph n`, then `G.twoCore.verts = Set.univ`
if and only if `Nonempty (G ≃g cycleGraph n)`. -/
theorem IsUnicyclic.twoCore_verts_eq_univ_iff_of_iso_cycleGraph {G : SimpleGraph V}
    [DecidableRel G.Adj] (hu : G.IsUnicyclic) {n : ℕ}
    (hiso : Nonempty (G.twoCore.coe ≃g cycleGraph n)) :
    G.twoCore.verts = Set.univ ↔ Nonempty (G ≃g cycleGraph n) := by
  obtain ⟨e₀⟩ := hiso
  constructor
  · intro huniv
    have htop := twoCore_eq_top_of_verts_eq_univ huniv
    exact ⟨Subgraph.topIso.symm.trans
      ((htop ▸ Iso.refl : (⊤ : G.Subgraph).coe ≃g G.twoCore.coe).trans e₀)⟩
  · rintro ⟨e⟩
    have hcard : n = Fintype.card V := by
      have hc := (Fintype.card_congr e.toEquiv).symm; rwa [Fintype.card_fin] at hc
    exact hu.twoCore_verts_eq_univ_iff.mpr ⟨hcard ▸ e⟩

end FiniteUnicyclic

end UnicyclicTwoCore

/-! ### 6. Pendant Attachment Invariance and Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Attaching arbitrary pendant vertices to any base graph `B` drops all attached pendants from the
`2`-core: `((B.attachPendants count).twoCore).verts = Sum.inl '' B.twoCore.verts`. -/
theorem twoCore_verts_attachPendants {W : Type*} (B : SimpleGraph W) (count : W → ℕ) :
    ((B.attachPendants count).twoCore).verts = Sum.inl '' B.twoCore.verts := by
  let G := B.attachPendants count
  let inlHom : B →g G := ⟨Sum.inl, fun h ↦ h⟩
  apply Set.Subset.antisymm
  · intro x hx
    have hnot_inr : ∀ p : Σ w : W, Fin (count w), Sum.inr p ∉ G.twoCore.verts := by
      intro p hp
      obtain ⟨u₁, _, u₂, _, hne, ha₁, ha₂⟩ := G.hasMinDegreeTwo_twoCore (Sum.inr p) hp
      have hg₁ : G.Adj (Sum.inr p) u₁ := ha₁.adj_sub
      have hg₂ : G.Adj (Sum.inr p) u₂ := ha₂.adj_sub
      rcases u₁ with w₁ | _
      · rcases u₂ with w₂ | _
        · have hw₁ : w₁ = p.1 := hg₁
          have hw₂ : w₂ = p.1 := hg₂
          exact hne (congrArg Sum.inl (hw₁.trans hw₂.symm))
        · exact hg₂
      · exact hg₁
    rcases x with w | p
    · have hpull : B.HasMinDegreeTwo (G.twoCore.comap inlHom) := by
        intro v hv
        obtain ⟨u₁, hu₁, u₂, hu₂, hne, ha₁, ha₂⟩ := G.hasMinDegreeTwo_twoCore (Sum.inl v) hv
        rcases u₁ with w₁ | p₁
        · rcases u₂ with w₂ | p₂
          · exact ⟨w₁, hu₁, w₂, hu₂, fun heq ↦ hne (congrArg Sum.inl heq),
              ⟨ha₁.adj_sub, ha₁⟩, ⟨ha₂.adj_sub, ha₂⟩⟩
          · exact (hnot_inr p₂ hu₂).elim
        · exact (hnot_inr p₁ hu₁).elim
      exact ⟨w, (le_twoCore_of_hasMinDegreeTwo hpull).1 hx, rfl⟩
    · exact (hnot_inr p hx).elim
  · rintro _ ⟨w, hw, rfl⟩
    exact (le_twoCore_of_hasMinDegreeTwo
      (B.hasMinDegreeTwo_twoCore.map (f := inlHom) Sum.inl_injective)).1 ⟨w, hw, rfl⟩

/-- The `2`-core of any finite path graph `pathGraph n` is `⊥`. -/
@[simp]
theorem twoCore_pathGraph (n : ℕ) : (pathGraph n).twoCore = ⊥ := by
  cases n with
  | zero => exact twoCore_eq_bot_iff_verts_eq_empty.mpr (Set.eq_empty_of_isEmpty _)
  | succ m => exact twoCore_eq_bot_iff_isAcyclic.mpr (isTree_pathGraph_add_one m).isAcyclic

/-- Concrete tree witness: the `2`-core of `pathGraph 3` is `⊥`. -/
theorem twoCore_pathGraph_three : (pathGraph 3).twoCore = ⊥ :=
  twoCore_pathGraph 3

/-- Concrete tadpole witness: attaching one pendant leaf to vertex `0` of `cycleGraph 3` produces a
unicyclic graph whose `2`-core vertex set is `Set.range Sum.inl` (dropping the attached leaf). -/
theorem twoCore_verts_tadpole :
    (((cycleGraph 3).attachPendants (fun i ↦ if i = 0 then 1 else 0)).twoCore).verts =
      Set.range Sum.inl := by
  rw [twoCore_verts_attachPendants, twoCore_verts_cycleGraph_add_three 0, Set.image_univ]

end Witnesses

end SimpleGraph
