/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import PaperLib.Combinatorics.Graph.CycleMatroid
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Positivity

/-!
# Kirchhoff's Matrix--Tree Theorem and Spanning-Tree Negative Correlation

Spanning-tree edge sets, deletion--contraction bijections, weighted multigraph Laplacians,
Kirchhoff's weighted matrix--tree theorem, Kirchhoff's resistance--probability identity, Rayleigh's
negative-correlation equivalence for uniform spanning trees, and unconditional negative correlation
of distinct edges in uniform spanning trees of finite connected multigraphs (`Graph α β`).

## Main declarations

- `Graph.spanningTreeSets`, `Graph.spanningTreeCount`, `Graph.spanningTreeProb`,
  `Graph.spanningTreeJointProb`: spanning-tree sets, counts, and uniform edge-inclusion
  probabilities on `Graph α β`.
- `Graph.contractProj_mem_vertexSet`, `Graph.contractEdges_connected_iff`,
  `Graph.spanningTreeSets_deleteEdges_singleton`,
  `Graph.spanningTreeSets_deleteEdges_of_isLoopAt`,
  `Graph.spanningTreeSets_contractEdges_of_isLoopAt`,
  `Graph.mem_spanningTreeSets_contractEdges_singleton_iff`,
  `Graph.spanningTreeCount_eq_delete_add_contract`, `Graph.spanningTreeProb_eq_div_contract`:
  contraction projections, deletion--contraction bijections, and counting recurrences.
- `Graph.weightedLaplacian`, `Graph.reducedLaplacian`,
  `Graph.det_reducedLaplacian_eq_finsum_finprod`, `Graph.det_reducedLaplacian_one`:
  weighted and unweighted Kirchhoff matrix--tree theorem over any commutative ring.
- `Graph.resistorNetwork`, `Graph.effectiveResistance`,
  `Graph.effectiveResistance_eq_spanningTreeProb`, `Graph.effectiveResistance_le_deleteEdges`,
  `Graph.effectiveResistance_contractEdges_le`:
  multigraph resistor networks, Kirchhoff's resistance--probability identity, and deletion /
  contraction Rayleigh monotonicity.
- `Graph.spanningTree_negative_correlation_iff`, `Graph.spanningTree_negative_correlation`:
  Rayleigh's negative-correlation equivalence and negative correlation of edges in uniform spanning
  trees.
- `Graph.exists_nontrivial_spanningTreeSets_and_not`,
  `Graph.spanningTree_strict_negative_correlation_banana`:
  nontrivial positive, negative, and strict-separation witnesses on the 2-edge digon.

## References

* Nathan Albin, Joan Lind, Anna Melikyan, Pietro Poggi-Corradini, *Minimizing the determinant of
  the graph Laplacian*, arXiv:2404.06363 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Matroid Matrix
open scoped Graph Matroid

universe u v

namespace Graph

/-! ### 1. Spanning Trees, Deletion--Contraction, and Spanning-Tree Probabilities -/

section SpanningTrees

variable {α : Type u} {β : Type v} {G : Graph α β} {T S : Set β} {e f : β}

/-- The contraction projection maps every vertex of `G` into `V(G.contractEdges C)`. -/
theorem contractProj_mem_vertexSet {C : Set β} {x : α} (hx : x ∈ V(G)) :
    G.contractProj C x ∈ V(G.contractEdges C) := by
  rw [vertexSet_contractEdges]; exact mem_image_of_mem _ hx

private lemma finite_edgeSet_deleteEdges (G : Graph α β) [Finite E(G)] (C : Set β) :
    Finite E(G.deleteEdges C) := by
  rw [edgeSet_deleteEdges]; exact (Set.toFinite E(G)).sdiff.to_subtype

private lemma finite_edgeSet_contractEdges (G : Graph α β) [Finite E(G)] (C : Set β) :
    Finite E(G.contractEdges C) := by
  rw [edgeSet_contractEdges]; exact (Set.toFinite E(G)).sdiff.to_subtype

private lemma finite_vertexSet_contractEdges (G : Graph α β) [Finite V(G)] (C : Set β) :
    Finite V(G.contractEdges C) := by
  rw [vertexSet_contractEdges]; exact ((Set.toFinite V(G)).image _).to_subtype

/-- The set of spanning-tree edge subsets `T ⊆ E(G)` of a multigraph `G`. -/
def spanningTreeSets (G : Graph α β) : Set (Set β) :=
  {T : Set β | T ⊆ E(G) ∧ (G.restrict T).IsSpanningTree G}

@[simp, grind =]
theorem mem_spanningTreeSets_iff :
    T ∈ G.spanningTreeSets ↔ T ⊆ E(G) ∧ (G.restrict T).IsSpanningTree G := Iff.rfl

/-- A disconnected multigraph has no spanning trees. -/
theorem spanningTreeSets_eq_empty_of_not_connected (h : ¬ G.Connected) :
    G.spanningTreeSets = ∅ :=
  eq_empty_of_forall_notMem fun _ hT ↦ h hT.2.connected

/-- On a connected multigraph `G`, spanning-tree edge sets coincide with bases of `G.cycleMatroid`.
-/
theorem Connected.mem_spanningTreeSets_iff_isBase (hG : G.Connected) :
    T ∈ G.spanningTreeSets ↔ G.cycleMatroid.IsBase T :=
  hG.cycleMatroid_isBase_iff.symm

/-- When `E(G)` is finite, `G.spanningTreeSets` is finite. -/
theorem finite_spanningTreeSets (G : Graph α β) [Finite E(G)] : G.spanningTreeSets.Finite :=
  (Set.toFinite E(G)).powerset.subset fun _ hT ↦ hT.1

/-- On a finite multigraph, `T` is a spanning-tree edge set iff `T ⊆ E(G)`, `G.restrict T` is
connected, and `T.ncard + 1 = V(G).ncard`. -/
theorem mem_spanningTreeSets_iff_connected_and_ncard [Finite V(G)] [Finite E(G)] :
    T ∈ G.spanningTreeSets ↔
      T ⊆ E(G) ∧ (G.restrict T).Connected ∧ T.ncard + 1 = V(G).ncard := by
  refine ⟨fun ⟨hTE, hST⟩ ↦ ?_, fun ⟨hTE, hconn, hcard⟩ ↦ ?_⟩
  · have hEq : E(G.restrict T) = T := by rw [edgeSet_restrict, inter_eq_right.mpr hTE]
    have : Finite V(G.restrict T) := by simpa using ‹Finite V(G)›
    have hV := hST.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
    rw [vertexSet_restrict, hEq] at hV; exact ⟨hTE, hST.isTree.connected, hV.symm⟩
  · have hEq : E(G.restrict T) = T := by rw [edgeSet_restrict, inter_eq_right.mpr hTE]
    have : Finite V(G.restrict T) := by simpa using ‹Finite V(G)›
    have : Finite E(G.restrict T) := by rw [hEq]; exact ((Set.toFinite E(G)).subset hTE).to_subtype
    exact ⟨hTE, (isSpanningTree_def _ _).mpr ⟨G.restrict_isSpanningSubgraph T,
      isTree_iff_connected_and_ncard_vertexSet_eq.mpr
        ⟨hconn, by rw [vertexSet_restrict, hEq, hcard]⟩⟩⟩

/-- `N(G)`, the number of spanning trees of a multigraph `G`. -/
noncomputable def spanningTreeCount (G : Graph α β) : ℕ := G.spanningTreeSets.ncard

theorem spanningTreeCount_def (G : Graph α β) : G.spanningTreeCount = G.spanningTreeSets.ncard :=
  rfl

private lemma edgeSet_mem_spanningTreeSets_of_isSpanningTree {H : Graph α β}
    (hH : H.IsSpanningTree G) : E(H) ∈ G.spanningTreeSets := by
  refine ⟨hH.le.edgeSet_mono, ?_⟩
  have hEq : G.restrict E(H) = H := Graph.ext (by simp [hH.vertexSet_eq]) fun a x y ↦ by
    rw [restrict_isLink, hH.le.isLink_iff', and_comm]
  rwa [hEq]

/-- Every finite connected multigraph has at least one spanning tree. -/
theorem Connected.spanningTreeCount_pos [Finite E(G)] (hG : G.Connected) :
    0 < G.spanningTreeCount := by
  obtain ⟨H, hH⟩ := hG.exists_isSpanningTree
  exact (Set.ncard_pos G.finite_spanningTreeSets).mpr
    ⟨E(H), edgeSet_mem_spanningTreeSets_of_isSpanningTree hH⟩

/-- `ℙ_G(e ∈ T)`, the marginal probability that a uniform spanning tree of `G` contains `e`. -/
noncomputable def spanningTreeProb (G : Graph α β) (e : β) : ℝ :=
  ({T ∈ G.spanningTreeSets | e ∈ T}.ncard : ℝ) / (G.spanningTreeCount : ℝ)

theorem spanningTreeProb_def (G : Graph α β) (e : β) :
    G.spanningTreeProb e =
      ({T ∈ G.spanningTreeSets | e ∈ T}.ncard : ℝ) / (G.spanningTreeCount : ℝ) := rfl

/-- Marginal spanning-tree inclusion probabilities are nonnegative. -/
theorem spanningTreeProb_nonneg (G : Graph α β) (e : β) : 0 ≤ G.spanningTreeProb e := by
  rw [spanningTreeProb_def]; positivity

/-- Marginal spanning-tree inclusion probabilities are at most `1`. -/
theorem spanningTreeProb_le_one (G : Graph α β) [Finite E(G)] (e : β) :
    G.spanningTreeProb e ≤ 1 := by
  rw [spanningTreeProb_def]
  rcases eq_or_ne G.spanningTreeCount 0 with h0 | hne
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne))]
    exact_mod_cast Set.ncard_le_ncard (s := {T ∈ G.spanningTreeSets | e ∈ T})
      (fun _ h ↦ h.1) G.finite_spanningTreeSets

/-- `ℙ_G(e, f ∈ T)`, the joint probability that a uniform spanning tree of `G` contains both `e`
and `f`. -/
noncomputable def spanningTreeJointProb (G : Graph α β) (e f : β) : ℝ :=
  ({T ∈ G.spanningTreeSets | e ∈ T ∧ f ∈ T}.ncard : ℝ) / (G.spanningTreeCount : ℝ)

theorem spanningTreeJointProb_def (G : Graph α β) (e f : β) :
    G.spanningTreeJointProb e f =
      ({T ∈ G.spanningTreeSets | e ∈ T ∧ f ∈ T}.ncard : ℝ) / (G.spanningTreeCount : ℝ) := rfl

/-- Joint spanning-tree inclusion probability is symmetric in `e` and `f`. -/
theorem spanningTreeJointProb_symm (G : Graph α β) (e f : β) :
    G.spanningTreeJointProb e f = G.spanningTreeJointProb f e := by
  simp only [spanningTreeJointProb_def, and_comm]

/-- Reachability in `G.contractEdges C` corresponds exactly to reachability in `G`. -/
theorem contractEdges_reachable_iff (G : Graph α β) (C : Set β) {x y : α} (hx : x ∈ V(G)) :
    (G.contractEdges C).Reachable (G.contractProj C x) (G.contractProj C y) ↔ G.Reachable x y := by
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
  · obtain ⟨-, ⟨q⟩⟩ := reachable_def.mp hr; clear hr
    have hlift : ∀ {u v} (w : (G.contractEdges C).Walk u v) {a b : α},
        a ∈ V(G) → G.contractProj C a = u → G.contractProj C b = v → G.Reachable a b := fun w ↦ by
      induction w with
      | nil => intro a b ha hau hbv; exact ((G.contractProj_eq_iff_reachable_restrict ha).mp
          (hau.trans hbv.symm)).mono restrict_le
      | @cons u m v a ha _ ih =>
        intro x₀ y₀ hx₀ hx₀u hy₀v
        obtain ⟨x₁, y₁, hx₁y₁, -, hx₁u, hy₁m⟩ := (G.contractEdges_isLink C a u m).mp ha
        exact (((G.contractProj_eq_iff_reachable_restrict hx₀).mp
          (hx₀u.trans hx₁u.symm)).mono restrict_le).trans
          (hx₁y₁.reachable.trans (ih hx₁y₁.right_mem hy₁m hy₀v))
    exact hlift q hx rfl rfl
  · obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr; clear hr
    induction p with
    | nil => exact Reachable.refl (contractProj_mem_vertexSet hx)
    | @cons a b _ c hc _ ih =>
      by_cases hcC : c ∈ C
      · rw [(G.contractProj_eq_iff_reachable_restrict hc.left_mem).mpr
          (IsLink.reachable (e := c) ⟨hcC, hc⟩)]; exact ih hc.right_mem
      · exact (IsLink.reachable (e := c)
          ((G.contractEdges_isLink C c _ _).mpr ⟨a, b, hc, hcC, rfl, rfl⟩)).trans (ih hc.right_mem)

/-- Contracting any edge set `C` preserves connectedness in both directions. -/
@[simp, grind =]
theorem contractEdges_connected_iff (G : Graph α β) (C : Set β) :
    (G.contractEdges C).Connected ↔ G.Connected := by
  simp only [connected_iff_forall_reachable, vertexSet_contractEdges, image_nonempty]
  refine ⟨fun ⟨hne, hr⟩ ↦ ⟨hne, fun x y hx hy ↦ (G.contractEdges_reachable_iff C hx).mp
      (hr (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))⟩,
    fun ⟨hne, hr⟩ ↦ ⟨hne, fun u v hu hv ↦ ?_⟩⟩
  obtain ⟨x, hx, rfl⟩ := hu; obtain ⟨y, hy, rfl⟩ := hv
  exact (G.contractEdges_reachable_iff C hx).mpr (hr hx hy)

/-- No spanning tree of `G` contains a loop edge. -/
theorem notMem_of_isLoopAt_of_mem_spanningTreeSets {x : α} (hloop : G.IsLoopAt f x)
    (hT : T ∈ G.spanningTreeSets) : f ∉ T := fun hfT ↦
  hT.2.isTree.loopless.not_isLoopAt f x ⟨hfT, hloop⟩

private lemma deleteEdges_restrict_eq (G : Graph α β) {T : Set β} (hfT : f ∉ T) :
    (G.deleteEdges {f}).restrict T = G.restrict T := by
  refine Graph.ext (by simp) fun a x y ↦ ?_
  simp only [restrict_isLink, deleteEdges_isLink, mem_singleton_iff]
  exact ⟨fun ⟨ha, hab, _⟩ ↦ ⟨ha, hab⟩, fun ⟨ha, hab⟩ ↦ ⟨ha, hab, fun h ↦ hfT (h ▸ ha)⟩⟩

/-- Deletion bijection: the spanning trees of `G - f` are the spanning trees of `G` avoiding `f`.
-/
theorem spanningTreeSets_deleteEdges_singleton (G : Graph α β) (f : β) :
    (G.deleteEdges {f}).spanningTreeSets = {T ∈ G.spanningTreeSets | f ∉ T} := by
  ext T
  simp only [mem_spanningTreeSets_iff, edgeSet_deleteEdges, subset_sdiff, disjoint_singleton_right,
    mem_ofPred_eq]
  refine ⟨fun ⟨⟨hTE, hfT⟩, hST⟩ ↦ ?_, fun ⟨⟨hTE, hST⟩, hfT⟩ ↦ ?_⟩
  · rw [deleteEdges_restrict_eq G hfT] at hST
    exact ⟨⟨hTE, (isSpanningTree_def _ _).mpr ⟨G.restrict_isSpanningSubgraph T, hST.isTree⟩⟩, hfT⟩
  · refine ⟨⟨hTE, hfT⟩, (isSpanningTree_def _ _).mpr
      ⟨(G.deleteEdges {f}).restrict_isSpanningSubgraph T, ?_⟩⟩
    rw [deleteEdges_restrict_eq G hfT]; exact hST.isTree

/-- Deleting a loop edge leaves the spanning-tree set unchanged. -/
theorem spanningTreeSets_deleteEdges_of_isLoopAt {x : α} (hloop : G.IsLoopAt f x) :
    (G.deleteEdges {f}).spanningTreeSets = G.spanningTreeSets := by
  rw [spanningTreeSets_deleteEdges_singleton]
  exact Set.ext fun T ↦ ⟨fun h ↦ h.1, fun hT ↦
    ⟨hT, notMem_of_isLoopAt_of_mem_spanningTreeSets hloop hT⟩⟩

/-- Contracting a loop edge leaves the spanning-tree set unchanged. -/
theorem spanningTreeSets_contractEdges_of_isLoopAt {x : α} (hloop : G.IsLoopAt f x) :
    (G.contractEdges {f}).spanningTreeSets = G.spanningTreeSets := by
  by_cases hG : G.Connected
  · have hcon : (G.contractEdges {f}).Connected := (G.contractEdges_connected_iff {f}).mpr hG
    have hdel : (G.deleteEdges {f}).Connected := by
      obtain ⟨H, hH⟩ := hG.exists_isSpanningTree
      exact (spanningTreeSets_deleteEdges_of_isLoopAt hloop ▸
        edgeSet_mem_spanningTreeSets_of_isSpanningTree hH :
        E(H) ∈ (G.deleteEdges {f}).spanningTreeSets).2.connected
    have hfloop : G.cycleMatroid.IsLoop f := cycleMatroid_isLoop_iff_exists_isLoopAt.mpr ⟨x, hloop⟩
    ext T
    rw [hcon.mem_spanningTreeSets_iff_isBase, cycleMatroid_contractEdges,
      Matroid.contract_eq_delete_of_subset_loops (singleton_subset_iff.mpr hfloop),
      ← cycleMatroid_deleteEdges, ← hdel.mem_spanningTreeSets_iff_isBase,
      spanningTreeSets_deleteEdges_of_isLoopAt hloop]
  · rw [spanningTreeSets_eq_empty_of_not_connected (by rwa [contractEdges_connected_iff]),
      spanningTreeSets_eq_empty_of_not_connected hG]

/-- A loop edge has spanning-tree inclusion probability `0`. -/
theorem spanningTreeProb_of_isLoopAt {x : α} (hloop : G.IsLoopAt f x) :
    G.spanningTreeProb f = 0 := by
  rw [spanningTreeProb_def, show {T ∈ G.spanningTreeSets | f ∈ T} = ∅ from
    eq_empty_of_forall_notMem fun _ ⟨hT, hfT⟩ ↦
      notMem_of_isLoopAt_of_mem_spanningTreeSets hloop hT hfT,
    Set.ncard_empty, Nat.cast_zero, zero_div]

/-- Contraction bijection: for a non-loop edge `f ∈ E(G)`, `S` is a spanning tree of `G / {f}` iff
`f ∉ S` and `insert f S` is a spanning tree of `G`. -/
theorem mem_spanningTreeSets_contractEdges_singleton_iff (hf : f ∈ E(G))
    (hnloop : ∀ x, ¬ G.IsLoopAt f x) :
    S ∈ (G.contractEdges {f}).spanningTreeSets ↔ f ∉ S ∧ insert f S ∈ G.spanningTreeSets := by
  by_cases hG : G.Connected
  · have hcon : (G.contractEdges {f}).Connected := (G.contractEdges_connected_iff {f}).mpr hG
    have hfnonloop : G.cycleMatroid.IsNonloop f :=
      Matroid.isNonloop_of_not_isLoop (by rwa [cycleMatroid_ground]) fun h ↦ by
        obtain ⟨x, hx⟩ := cycleMatroid_isLoop_iff_exists_isLoopAt.mp h; exact hnloop x hx
    rw [hcon.mem_spanningTreeSets_iff_isBase, hG.mem_spanningTreeSets_iff_isBase,
      cycleMatroid_contractEdges, hfnonloop.indep.contract_isBase_iff, disjoint_singleton_right,
      union_singleton, and_comm]
  · rw [spanningTreeSets_eq_empty_of_not_connected (by rwa [contractEdges_connected_iff]),
      spanningTreeSets_eq_empty_of_not_connected hG]; simp

private lemma image_insert_spanningTreeSets_contractEdges (hf : f ∈ E(G))
    (hnloop : ∀ x, ¬ G.IsLoopAt f x) :
    insert f '' (G.contractEdges {f}).spanningTreeSets = {T ∈ G.spanningTreeSets | f ∈ T} ∧
      (G.contractEdges {f}).spanningTreeSets.InjOn (insert f) := by
  refine ⟨?_, fun S₁ hS₁ S₂ hS₂ heq ↦ ?_⟩
  · ext T
    simp only [mem_image, mem_spanningTreeSets_contractEdges_singleton_iff hf hnloop, mem_ofPred_eq]
    refine ⟨fun ⟨S, ⟨_, hT⟩, h⟩ ↦ ⟨h ▸ hT, h ▸ mem_insert f S⟩, fun ⟨hT, hfT⟩ ↦
      ⟨T \ {f}, ⟨by simp, by rwa [insert_sdiff_singleton, insert_eq_of_mem hfT]⟩,
        by rw [insert_sdiff_singleton, insert_eq_of_mem hfT]⟩⟩
  · have h1 := ((mem_spanningTreeSets_contractEdges_singleton_iff hf hnloop).mp hS₁).1
    have h2 := ((mem_spanningTreeSets_contractEdges_singleton_iff hf hnloop).mp hS₂).1
    simpa [insert_sdiff_self_of_notMem h1, insert_sdiff_self_of_notMem h2] using
      congrArg (· \ {f}) heq

/-- For a non-loop edge `f ∈ E(G)`, `N(G / {f})` equals the number of spanning trees of `G`
containing `f`. -/
theorem spanningTreeCount_contractEdges_singleton (hf : f ∈ E(G))
    (hnloop : ∀ x, ¬ G.IsLoopAt f x) :
    (G.contractEdges {f}).spanningTreeCount = {T ∈ G.spanningTreeSets | f ∈ T}.ncard := by
  obtain ⟨himg, hinj⟩ := image_insert_spanningTreeSets_contractEdges hf hnloop
  rw [spanningTreeCount_def, ← himg, hinj.ncard_image]

/-- For distinct edges `e ≠ f` with `f ∈ E(G)` a non-loop, the spanning trees of `G / {f}`
containing `e` are in bijection with the spanning trees of `G` containing both `e` and `f`. -/
theorem ncard_spanningTreeSets_contractEdges_mem (hf : f ∈ E(G)) (hef : e ≠ f)
    (hnloop : ∀ x, ¬ G.IsLoopAt f x) :
    {S ∈ (G.contractEdges {f}).spanningTreeSets | e ∈ S}.ncard =
      {T ∈ G.spanningTreeSets | e ∈ T ∧ f ∈ T}.ncard := by
  obtain ⟨-, hinj⟩ := image_insert_spanningTreeSets_contractEdges hf hnloop
  have himg : insert f '' {S ∈ (G.contractEdges {f}).spanningTreeSets | e ∈ S} =
      {T ∈ G.spanningTreeSets | e ∈ T ∧ f ∈ T} := by
    ext T
    simp only [mem_image, mem_ofPred_eq,
      mem_spanningTreeSets_contractEdges_singleton_iff hf hnloop]
    refine ⟨?_, ?_⟩
    · rintro ⟨S, ⟨⟨_, hT⟩, heS⟩, rfl⟩
      exact ⟨hT, mem_insert_of_mem f heS, mem_insert f S⟩
    · rintro ⟨hT, heT, hfT⟩
      exact ⟨T \ {f}, ⟨⟨by simp, by rwa [insert_sdiff_singleton, insert_eq_of_mem hfT]⟩,
        ⟨heT, hef⟩⟩, by rw [insert_sdiff_singleton, insert_eq_of_mem hfT]⟩
  have hsub : {S ∈ (G.contractEdges {f}).spanningTreeSets | e ∈ S} ⊆
      (G.contractEdges {f}).spanningTreeSets := fun _ h ↦ h.1
  rw [← himg, (hinj.mono hsub).ncard_image]

/-- **Deletion--contraction recurrence for spanning-tree counts.** For any non-loop edge `f ∈ E(G)`,
`N(G) = N(G - f) + N(G / f)`. -/
theorem spanningTreeCount_eq_delete_add_contract [Finite E(G)] (hf : f ∈ E(G))
    (hnloop : ∀ x, ¬ G.IsLoopAt f x) :
    G.spanningTreeCount =
      (G.deleteEdges {f}).spanningTreeCount + (G.contractEdges {f}).spanningTreeCount := by
  rw [spanningTreeCount_def, spanningTreeCount_def, spanningTreeSets_deleteEdges_singleton,
    spanningTreeCount_contractEdges_singleton hf hnloop]
  have hdisj : Disjoint {T ∈ G.spanningTreeSets | f ∉ T} {T ∈ G.spanningTreeSets | f ∈ T} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
  have hunion : {T ∈ G.spanningTreeSets | f ∉ T} ∪ {T ∈ G.spanningTreeSets | f ∈ T} =
      G.spanningTreeSets := by ext T; simp only [mem_union, mem_ofPred_eq]; tauto
  rw [← Set.ncard_union_eq hdisj (G.finite_spanningTreeSets.subset fun _ h ↦ h.1)
    (G.finite_spanningTreeSets.subset fun _ h ↦ h.1), hunion]

/-- For a non-loop edge `f ∈ E(G)`, `ℙ_G(f ∈ T) = N(G / {f}) / N(G)`. -/
theorem spanningTreeProb_eq_div_contract (hf : f ∈ E(G)) (hnloop : ∀ x, ¬ G.IsLoopAt f x) :
    G.spanningTreeProb f =
      ((G.contractEdges {f}).spanningTreeCount : ℝ) / (G.spanningTreeCount : ℝ) := by
  rw [spanningTreeProb_def, spanningTreeCount_contractEdges_singleton hf hnloop]

end SpanningTrees

/-! ### 2. Weighted Multigraph Laplacian and Kirchhoff's Matrix--Tree Theorem -/

section MatrixTree

variable {R : Type*} [CommRing R]

private def deleteEdgesVertEquiv {α : Type u} {β : Type v} (G : Graph α β) (f : β) :
    V(G) ≃ V(G.deleteEdges {f}) :=
  ⟨fun x ↦ ⟨x.val, by simp⟩, fun x ↦ ⟨x.val, by simpa using x.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private def deleteEdgesSubEquiv {α : Type u} {β : Type v} (G : Graph α β) (f : β) (v₀ : V(G)) :
    {x : V(G) // x ≠ v₀} ≃ {x : V(G.deleteEdges {f}) // x ≠ deleteEdgesVertEquiv G f v₀} :=
  ⟨fun x ↦ ⟨deleteEdgesVertEquiv G f x.val, fun h ↦ x.property
      ((deleteEdgesVertEquiv G f).injective h)⟩,
   fun x ↦ ⟨(deleteEdgesVertEquiv G f).symm x.val,
     fun h ↦ x.property ((deleteEdgesVertEquiv G f).symm.injective (by rw [h]; rfl))⟩,
   fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma det_updateRow_single_self {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n R) (v : n) :
    (A.updateRow v (Pi.single v 1)).det =
      (A.submatrix (Subtype.val : {x : n // x ≠ v} → n) Subtype.val).det := by
  let m := Fintype.card {x : n // x ≠ v}
  let e' : Fin m ≃ {x : n // x ≠ v} := (Fintype.equivFin {x : n // x ≠ v}).symm
  let e : Fin (m + 1) ≃ n :=
    ⟨Fin.cases v fun i ↦ (e' i).val, fun x ↦ if hx : x = v then 0 else (e'.symm ⟨x, hx⟩).succ,
     fun i ↦ Fin.cases (by simp) (fun j ↦ by simp [(e' j).property]) i,
     fun x ↦ by by_cases hx : x = v <;> simp [hx]⟩
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) R := (A.updateRow v (Pi.single v 1)).submatrix e e
  rw [← Matrix.det_submatrix_equiv_self e (A.updateRow v (Pi.single v 1))]
  change B.det = _
  rw [Matrix.det_succ_row_zero B]
  have h0 : ∀ j : Fin (m + 1), j ≠ 0 → B 0 j = 0 := fun j hj ↦ by
    have hne : e j ≠ v := fun h ↦ hj (e.injective (h.trans rfl))
    simp [B, show e 0 = v from rfl, hne]
  rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [h0 j hj]) (by simp),
    show B 0 0 = 1 by simp [B, e],
    show B.submatrix Fin.succ (Fin.succAbove 0) =
      (A.submatrix (Subtype.val : {x : n // x ≠ v} → n) Subtype.val).submatrix e' e' from
      Matrix.ext fun i j ↦ by simp [B, e, updateRow_ne (e' i).property],
    Matrix.det_submatrix_equiv_self e']; simp

private lemma det_add_smul_single_self {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n R) (v : n) (c : R) :
    (A + c • Matrix.single v v (1 : R)).det =
      A.det + c * (A.submatrix (Subtype.val : {x : n // x ≠ v} → n) Subtype.val).det := by
  rw [show A + c • Matrix.single v v (1 : R) = A.updateRow v (A v + c • Pi.single v 1) from
    Matrix.ext fun i j ↦ by
      by_cases hi : i = v
      · subst hi; by_cases hj : j = i
        · subst hj; simp [Matrix.single]
        · simp [Matrix.single, hj, Ne.symm hj]
      · simp [Matrix.single, hi, Ne.symm hi],
    Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul,
    det_updateRow_single_self]

private lemma det_one_add_single_ne {n : Type*} [Fintype n] [DecidableEq n]
    {u w : n} (huw : u ≠ w) :
    ((1 : Matrix n n R) + Matrix.single u w (1 : R)).det = 1 := by
  rw [show (1 : Matrix n n R) + Matrix.single u w (1 : R) =
      (1 : Matrix n n R).updateRow u ((1 : Matrix n n R) u + (1 : Matrix n n R) w) from
    Matrix.ext fun i j ↦ by
      by_cases hi : i = u
      · subst hi; by_cases hj : j = w <;> simp [Matrix.single, Matrix.one_apply, hj, eq_comm]
      · simp [Matrix.single, hi, Ne.symm hi],
    Matrix.det_updateRow_add_self (1 : Matrix n n R) huw, Matrix.det_one]

/-- The weighted Laplacian matrix `L_G(c)` of a multigraph `G` indexed by `V(G)`:
diagonal `(x, x)` sums `c e` over non-loop edges `e` at `x`, and off-diagonal `(x, y)` is
`-∑ c e` over edges `e` linking `x` and `y`. -/
noncomputable def weightedLaplacian {α : Type u} {β : Type v} (G : Graph α β) (c : β → R) :
    Matrix V(G) V(G) R :=
  fun x y ↦
    @ite R (x = y) (Classical.propDecidable _)
      (∑ᶠ e ∈ E(G), @ite R (G.IsNonloopAt e x.val) (Classical.propDecidable _) (c e) 0)
      (-(∑ᶠ e ∈ E(G), @ite R (G.IsLink e x.val y.val) (Classical.propDecidable _) (c e) 0))

@[simp, grind =]
theorem weightedLaplacian_apply_self {α : Type u} {β : Type v} (G : Graph α β) (c : β → R)
    (x : V(G)) :
    G.weightedLaplacian c x x =
      ∑ᶠ e ∈ E(G), @ite R (G.IsNonloopAt e x.val) (Classical.propDecidable _) (c e) 0 := by
  simp [weightedLaplacian]

theorem weightedLaplacian_apply_of_ne {α : Type u} {β : Type v} (G : Graph α β) (c : β → R)
    {x y : V(G)} (hxy : x ≠ y) :
    G.weightedLaplacian c x y =
      -(∑ᶠ e ∈ E(G), @ite R (G.IsLink e x.val y.val) (Classical.propDecidable _) (c e) 0) := by
  simp [weightedLaplacian, hxy]

/-- The weighted Laplacian matrix is symmetric. -/
theorem weightedLaplacian_symm {α : Type u} {β : Type v} (G : Graph α β) (c : β → R)
    (x y : V(G)) : G.weightedLaplacian c x y = G.weightedLaplacian c y x := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · classical
    rw [weightedLaplacian_apply_of_ne G c hxy, weightedLaplacian_apply_of_ne G c (Ne.symm hxy)]
    exact congrArg Neg.neg (finsum_congr fun _ ↦ finsum_congr fun _ ↦
      if_congr ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩ rfl rfl)

/-- The reduced Laplacian matrix `L_{G, v₀}(c)` obtained from `L_G(c)` by deleting row `v₀` and
column `v₀`. -/
noncomputable def reducedLaplacian {α : Type u} {β : Type v} (G : Graph α β) (c : β → R)
    (v₀ : V(G)) : Matrix {x : V(G) // x ≠ v₀} {x : V(G) // x ≠ v₀} R :=
  (G.weightedLaplacian c).submatrix Subtype.val Subtype.val

theorem reducedLaplacian_def {α : Type u} {β : Type v} (G : Graph α β) (c : β → R) (v₀ : V(G)) :
    G.reducedLaplacian c v₀ = (G.weightedLaplacian c).submatrix Subtype.val Subtype.val := rfl

@[simp, grind =]
theorem reducedLaplacian_apply {α : Type u} {β : Type v} (G : Graph α β) (c : β → R) (v₀ : V(G))
    (x y : {x : V(G) // x ≠ v₀}) :
    G.reducedLaplacian c v₀ x y = G.weightedLaplacian c x.val y.val := rfl

private noncomputable def edgeIncVec {α : Type u} (a b : α) (z : α) : R :=
  @ite R (z = a) (Classical.propDecidable _) 1 0 - @ite R (z = b) (Classical.propDecidable _) 1 0

private lemma edgeLaplacian_entry_eq {α : Type u} {β : Type v} (G : Graph α β) {e : β}
    {a b : α} (hab : G.IsLink e a b) (c : β → R) (x y : V(G)) :
    @ite R (x = y) (Classical.propDecidable _)
      (@ite R (G.IsNonloopAt e x.val) (Classical.propDecidable _) (c e) 0)
      (-(@ite R (G.IsLink e x.val y.val) (Classical.propDecidable _) (c e) 0)) =
      c e * (edgeIncVec (R := R) a b x.val * edgeIncVec (R := R) a b y.val) := by
  classical
  have hnl : ∀ z : α, G.IsNonloopAt e z ↔ (a ≠ b ∧ (z = a ∨ z = b)) := fun z ↦
    ⟨fun ⟨w, hwz, hzw⟩ ↦ by
        rcases hab.eq_and_eq_or_eq_and_eq hzw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hwz.symm, Or.inl rfl⟩
        · exact ⟨hwz, Or.inr rfl⟩,
      fun ⟨hneq, h⟩ ↦ h.elim (fun hz ↦ hz ▸ ⟨b, hneq.symm, hab⟩)
        (fun hz ↦ hz ▸ ⟨a, hneq, hab.symm⟩)⟩
  have hlk : ∀ z w : α, G.IsLink e z w ↔ (z = a ∧ w = b) ∨ (z = b ∧ w = a) := fun z w ↦
    ⟨fun hzw ↦ by rcases hab.eq_and_eq_or_eq_and_eq hzw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp,
      fun h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hab; exact hab.symm]⟩
  by_cases hxy : x = y
  · subst hxy; simp only [↓reduceIte, hnl, edgeIncVec]
    by_cases hneq : a = b
    · subst hneq; simp
    · by_cases hxa : x.val = a <;> by_cases hxb : x.val = b <;> simp [hneq, Ne.symm hneq, hxa, hxb]
  · have hxy' : x.val ≠ y.val := fun h ↦ hxy (Subtype.ext h)
    simp only [hxy, ↓reduceIte, hlk, edgeIncVec]
    by_cases hxa : x.val = a <;> by_cases hxb : x.val = b <;>
      by_cases hya : y.val = a <;> by_cases hyb : y.val = b <;> simp_all

private lemma weightedLaplacian_eq_finsum_edge {α : Type u} {β : Type v} (G : Graph α β)
    [Finite E(G)] (c : β → R) (x y : V(G)) :
    G.weightedLaplacian c x y =
      ∑ᶠ e ∈ E(G), @ite R (x = y) (Classical.propDecidable _)
        (@ite R (G.IsNonloopAt e x.val) (Classical.propDecidable _) (c e) 0)
        (-(@ite R (G.IsLink e x.val y.val) (Classical.propDecidable _) (c e) 0)) := by
  by_cases hxy : x = y
  · subst hxy; simp [weightedLaplacian_apply_self]
  · rw [weightedLaplacian_apply_of_ne G c hxy]
    have hfin : E(G).Finite := Set.toFinite E(G)
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [hxy]

private lemma weightedLaplacian_deleteEdges_singleton {α : Type u} {β : Type v} (G : Graph α β)
    [Finite E(G)] (c : β → R) {f : β} {u w : α} (hf : G.IsLink f u w) (x y : V(G)) :
    G.weightedLaplacian c x y =
      (G.deleteEdges {f}).weightedLaplacian c (deleteEdgesVertEquiv G f x)
          (deleteEdgesVertEquiv G f y) +
        c f * (edgeIncVec (R := R) u w x.val * edgeIncVec (R := R) u w y.val) := by
  classical
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have := G.finite_edgeSet_deleteEdges {f}
  rw [weightedLaplacian_eq_finsum_edge G c x y,
    weightedLaplacian_eq_finsum_edge (G.deleteEdges {f}) c, edgeSet_deleteEdges]
  conv_lhs => rw [show E(G) = insert f (E(G) \ {f}) by
    rw [insert_sdiff_singleton, insert_eq_of_mem hf.edge_mem]]
  rw [finsum_mem_insert _ (by simp) hEfin.sdiff, add_comm]
  congr 1
  · refine finsum_congr fun e ↦ finsum_congr fun he ↦ ?_
    have hnl : (G.deleteEdges {f}).IsNonloopAt e x.val ↔ G.IsNonloopAt e x.val := by
      simp [IsNonloopAt, deleteEdges_isLink, he.2]
    have hlk : (G.deleteEdges {f}).IsLink e x.val y.val ↔ G.IsLink e x.val y.val := by
      simp [deleteEdges_isLink, he.2]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte]; exact if_congr hnl.symm rfl rfl
    · have hne : deleteEdgesVertEquiv G f x ≠ deleteEdgesVertEquiv G f y :=
        fun h ↦ hxy ((deleteEdgesVertEquiv G f).injective h)
      simp only [hxy, hne, ↓reduceIte]; exact congrArg Neg.neg (if_congr hlk.symm rfl rfl)
  · exact edgeLaplacian_entry_eq G hf c x y

private lemma contractProj_singleton_eq_iff {α : Type u} {β : Type v} (G : Graph α β)
    {f : β} {u w : α} (hf : G.IsLink f u w) {x y : α} (hx : x ∈ V(G)) :
    G.contractProj {f} x = G.contractProj {f} y ↔
      x = y ∨ (x = u ∧ y = w) ∨ (x = w ∧ y = u) := by
  rw [G.contractProj_eq_iff_reachable_restrict hx]
  refine ⟨fun hr ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr; clear hr hx
    induction p with
    | nil => exact Or.inl rfl
    | @cons a b _ e he _ ih =>
      obtain ⟨rfl, hab⟩ := he
      rcases hf.eq_and_eq_or_eq_and_eq hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases ih with rfl | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> simp_all
  · rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Reachable.refl hx
    · exact IsLink.reachable (e := f) ⟨rfl, hf⟩
    · exact IsLink.reachable (e := f) ⟨rfl, hf.symm⟩

private lemma det_submatrix_reducedLaplacian_eq_contract {α : Type u} {β : Type v}
    [DecidableEq α] (G : Graph α β) [Fintype V(G)] [Finite E(G)] (c : β → R)
    {f : β} [Fintype V(G.contractEdges {f})] [DecidableEq (Quotient (G.contractSetoid {f}))]
    {u v₀ : α} (hf : G.IsLink f u v₀) (huv : u ≠ v₀) :
    let v₀' : V(G) := ⟨v₀, hf.right_mem⟩
    let u' : {x : V(G) // x ≠ v₀'} := ⟨⟨u, hf.left_mem⟩, fun h ↦ huv (congrArg Subtype.val h)⟩
    let v₀c : V(G.contractEdges {f}) :=
      ⟨G.contractProj {f} v₀, contractProj_mem_vertexSet hf.right_mem⟩
    (((G.deleteEdges {f}).reducedLaplacian c (deleteEdgesVertEquiv G f v₀')).submatrix
        (fun x : {y : {x : V(G) // x ≠ v₀'} // y ≠ u'} ↦ deleteEdgesSubEquiv G f v₀' x.val)
        (fun x : {y : {x : V(G) // x ≠ v₀'} // y ≠ u'} ↦ deleteEdgesSubEquiv G f v₀' x.val)).det =
      ((G.contractEdges {f}).reducedLaplacian c v₀c).det := by
  classical
  intro v₀' u' v₀c
  let I := {y : {x : V(G) // x ≠ v₀'} // y ≠ u'}
  let J := {z : V(G.contractEdges {f}) // z ≠ v₀c}
  have hproj_iff : ∀ (x : I) (p : α),
      (G.contractProj {f} x.val.val.val = G.contractProj {f} p) ↔ x.val.val.val = p := fun x p ↦ by
    rw [contractProj_singleton_eq_iff G hf x.val.val.property]
    exact ⟨fun h ↦ h.elim id (fun h ↦ h.elim
      (fun h ↦ (x.property (Subtype.ext (Subtype.ext h.1))).elim)
      (fun h ↦ (x.val.property (Subtype.ext h.1)).elim)), Or.inl⟩
  let eV : I ≃ J := Equiv.ofBijective
    (fun x ↦ ⟨⟨G.contractProj {f} x.val.val.val, contractProj_mem_vertexSet x.val.val.property⟩,
      fun h ↦ x.val.property (Subtype.ext ((hproj_iff x v₀).mp (congrArg Subtype.val h)))⟩)
    ⟨fun x y hxy ↦ Subtype.ext (Subtype.ext (Subtype.ext
        ((hproj_iff x y.val.val.val).mp (congrArg (fun z : J ↦ z.val.val) hxy)))),
     fun z ↦ by
      obtain ⟨a, haV, haz⟩ :=
          (by simpa using z.val.property : ∃ a ∈ V(G), G.contractProj {f} a = z.val.val)
      exact ⟨⟨⟨⟨a, haV⟩, fun h ↦ z.property (Subtype.ext (haz.symm.trans (by
          rw [show a = v₀ from congrArg Subtype.val h])))⟩,
        fun h ↦ z.property (Subtype.ext (haz.symm.trans (by
          rw [show a = u from congrArg (fun t : {x : V(G) // x ≠ v₀'} ↦ t.val.val) h]
          exact (contractProj_singleton_eq_iff G hf hf.left_mem).mpr
            (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩, Subtype.ext (Subtype.ext haz)⟩⟩
  rw [← Matrix.det_submatrix_equiv_self eV ((G.contractEdges {f}).reducedLaplacian c v₀c)]
  congr 1; ext x y
  have := G.finite_edgeSet_deleteEdges {f}; have := G.finite_edgeSet_contractEdges {f}
  simp only [submatrix_apply, reducedLaplacian_apply]
  rw [weightedLaplacian_eq_finsum_edge (G.deleteEdges {f}) c,
    weightedLaplacian_eq_finsum_edge (G.contractEdges {f}) c,
    edgeSet_deleteEdges, edgeSet_contractEdges]
  refine finsum_congr fun e ↦ finsum_congr fun he ↦ ?_
  obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet he.1
  have hab_con : (G.contractEdges {f}).IsLink e (G.contractProj {f} a) (G.contractProj {f} b) :=
    (G.contractEdges_isLink {f} e _ _).mpr ⟨a, b, hab, he.2, rfl, rfl⟩
  rw [edgeLaplacian_entry_eq (G.deleteEdges {f}) ⟨hab, he.2⟩ c,
    edgeLaplacian_entry_eq (G.contractEdges {f}) hab_con c]
  have hinc : ∀ t : I, edgeIncVec (R := R) (G.contractProj {f} a) (G.contractProj {f} b)
      (eV t).val.val = edgeIncVec (R := R) a b t.val.val.val := fun t ↦ by
    change edgeIncVec (R := R) (G.contractProj {f} a) (G.contractProj {f} b)
      (G.contractProj {f} t.val.val.val) = _
    simp only [edgeIncVec]; congr 1 <;> simp [hproj_iff]
  rw [hinc x, hinc y]; rfl

private lemma det_submatrix_shear_eq_contract {α : Type u} {β : Type v}
    [DecidableEq α] (G : Graph α β) [Fintype V(G)] [Finite E(G)] (c : β → R) (v₀ : V(G))
    {f : β} [Fintype V(G.contractEdges {f})] [DecidableEq (Quotient (G.contractSetoid {f}))]
    {u w : α} (hf : G.IsLink f u w) (huw : u ≠ w) {u' w' : {x : V(G) // x ≠ v₀}}
    (hu' : u'.val.val = u) (hw' : w'.val.val =
        w) (P : Matrix {x : V(G) // x ≠ v₀} {x : V(G) // x ≠ v₀} R)
    (hP : ∀ g x, (P *ᵥ g) x = if x = u' then g u' + g w' else g x) :
    ((P * ((G.deleteEdges {f}).reducedLaplacian c (deleteEdgesVertEquiv G f v₀)).submatrix
        (deleteEdgesSubEquiv G f v₀) (deleteEdgesSubEquiv G f v₀) * Pᵀ).submatrix
        (Subtype.val : {x : {x : V(G) // x ≠ v₀} // x ≠ w'} → _) Subtype.val).det =
      ((G.contractEdges {f}).reducedLaplacian c
        ⟨G.contractProj {f} v₀.val, contractProj_mem_vertexSet v₀.property⟩).det := by
  classical
  have hEdiff : (E(G) \ {f}).Finite := (Set.toFinite E(G)).sdiff
  have := G.finite_edgeSet_deleteEdges {f}; have := G.finite_edgeSet_contractEdges {f}
  let V' := {x : V(G) // x ≠ v₀}
  let M : Matrix V' V' R := ((G.deleteEdges {f}).reducedLaplacian c
    (deleteEdgesVertEquiv G f v₀)).submatrix (deleteEdgesSubEquiv G f v₀)
    (deleteEdgesSubEquiv G f v₀)
  have huv : u ≠ v₀.val := fun h ↦ u'.property (Subtype.ext (hu'.trans h))
  have hwv : w ≠ v₀.val := fun h ↦ w'.property (Subtype.ext (hw'.trans h))
  have huw' : u' ≠ w' :=
      fun h ↦ huw ((hu'.symm.trans (congrArg (fun t : V' ↦ t.val.val) h)).trans hw')
  let I := {x : V' // x ≠ w'}
  let v₀c : V(G.contractEdges {f}) :=
      ⟨G.contractProj {f} v₀.val, contractProj_mem_vertexSet v₀.property⟩
  let J := {z : V(G.contractEdges {f}) // z ≠ v₀c}
  have hproj_ne : ∀ x : I, G.contractProj {f} x.val.val.val ≠ G.contractProj {f} v₀.val :=
      fun x h ↦ by
    rcases (contractProj_singleton_eq_iff G hf x.val.val.property).mp h with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
    · exact x.val.property (Subtype.ext h1)
    · exact hwv h2.symm
    · exact huv h2.symm
  let eV : I ≃ J := Equiv.ofBijective
    (fun x ↦ ⟨⟨G.contractProj {f} x.val.val.val, contractProj_mem_vertexSet x.val.val.property⟩,
      fun h ↦ hproj_ne x (congrArg Subtype.val h)⟩)
    ⟨fun x y hxy ↦ by
      rcases (contractProj_singleton_eq_iff G hf x.val.val.property).mp
        (congrArg (fun z : J ↦ z.val.val) hxy) with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Subtype.ext (Subtype.ext (Subtype.ext h1))
      · exact (y.property (Subtype.ext (Subtype.ext (h2.trans hw'.symm)))).elim
      · exact (x.property (Subtype.ext (Subtype.ext (h1.trans hw'.symm)))).elim,
     fun z ↦ by
      obtain ⟨a, haV, haz⟩ :=
          (by simpa using z.val.property : ∃ a ∈ V(G), G.contractProj {f} a = z.val.val)
      by_cases haw : a = w
      · subst haw
        exact ⟨⟨u', huw'⟩, Subtype.ext (Subtype.ext (by
          change G.contractProj {f} u'.val.val = _; rw [hu']
          exact ((contractProj_singleton_eq_iff G hf hf.left_mem).mpr
            (Or.inr (Or.inl ⟨rfl, rfl⟩))).trans haz))⟩
      · exact ⟨⟨⟨⟨a, haV⟩, fun h ↦ z.property (Subtype.ext
            (haz.symm.trans (congrArg (fun t : V(G) ↦ G.contractProj {f} t.val) h)))⟩,
          fun h ↦ haw ((congrArg (fun t : V' ↦ t.val.val) h).trans hw')⟩,
          Subtype.ext (Subtype.ext haz)⟩⟩
  rw [← Matrix.det_submatrix_equiv_self eV ((G.contractEdges {f}).reducedLaplacian c v₀c)]
  congr 1; ext x y; simp only [submatrix_apply, reducedLaplacian_apply]
  let ev : hEdiff.toFinset → V' → R := fun e t ↦
    let ex := G.exists_isLink_of_mem_edgeSet (hEdiff.mem_toFinset.mp e.property).1
    edgeIncVec (R := R) ex.choose ex.choose_spec.choose t.val.val
  have hM_sum : M = ∑ e ∈ hEdiff.toFinset.attach, c e.val • Matrix.vecMulVec (ev e) (ev e) := by
    ext p q
    simp only [M, submatrix_apply, reducedLaplacian_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    rw [weightedLaplacian_eq_finsum_edge (G.deleteEdges {f}) c, edgeSet_deleteEdges,
      finsum_mem_eq_finite_toFinset_sum _ hEdiff, ← Finset.sum_attach hEdiff.toFinset]
    refine Finset.sum_congr rfl fun e _ ↦ edgeLaplacian_entry_eq (G.deleteEdges {f})
      ⟨(G.exists_isLink_of_mem_edgeSet
          (hEdiff.mem_toFinset.mp e.property).1).choose_spec.choose_spec,
        (hEdiff.mem_toFinset.mp e.property).2⟩ c _ _
  change (P * M * Pᵀ) x.val y.val = _
  rw [hM_sum, Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply,
    weightedLaplacian_eq_finsum_edge (G.contractEdges {f}) c, edgeSet_contractEdges,
    finsum_mem_eq_finite_toFinset_sum _ hEdiff, ← Finset.sum_attach hEdiff.toFinset]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have he := hEdiff.mem_toFinset.mp e.property
  let a := (G.exists_isLink_of_mem_edgeSet he.1).choose
  let b := (G.exists_isLink_of_mem_edgeSet he.1).choose_spec.choose
  have hab_con : (G.contractEdges {f}).IsLink e.val (G.contractProj {f} a) (G.contractProj {f} b) :=
    (G.contractEdges_isLink {f} e.val _ _).mpr
      ⟨a, b, (G.exists_isLink_of_mem_edgeSet he.1).choose_spec.choose_spec, he.2, rfl, rfl⟩
  rw [edgeLaplacian_entry_eq (G.contractEdges {f}) hab_con c, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  have hev : ∀ t : V', ev e t = edgeIncVec (R := R) a b t.val.val := fun _ ↦ rfl
  have hPvec : ∀ t : I, (P *ᵥ ev e) t.val =
      edgeIncVec (R := R) (G.contractProj {f} a) (G.contractProj {f} b) (eV t).val.val := by
    intro t; rw [hP]
    change (if t.val = u' then _ else _) = edgeIncVec (R := R) (G.contractProj {f} a)
      (G.contractProj {f} b) (G.contractProj {f} t.val.val.val)
    by_cases htu : t.val = u'
    · have hsum_ind : ∀ p : α, (@ite R (u = p) (Classical.propDecidable _) 1 0) +
          (@ite R (w = p) (Classical.propDecidable _) 1 0) =
          @ite R (G.contractProj {f} u = G.contractProj {f} p) (Classical.propDecidable _) 1 0 :=
        fun p ↦ by
          have hcp := contractProj_singleton_eq_iff G hf hf.left_mem (y := p)
          by_cases hup : p = u
          · subst hup; simp [huw.symm]
          · by_cases hwp : p = w
            · subst hwp; simp [huw, hcp.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))]
            · have hne : G.contractProj {f} u ≠ G.contractProj {f} p := fun h ↦ by
                rcases hcp.mp h with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
                · exact hup h1.symm
                · exact hwp h2
                · exact huw h1
              simp [Ne.symm hup, Ne.symm hwp, hne]
      simp only [htu, ↓reduceIte, hev, hu', hw']
      simp only [edgeIncVec]; rw [← hsum_ind a, ← hsum_ind b]; ring
    · have hpa : ∀ p : α, (G.contractProj {f} t.val.val.val = G.contractProj {f} p) ↔
        t.val.val.val = p :=
        fun p ↦ by
          rw [contractProj_singleton_eq_iff G hf t.val.val.property]
          exact ⟨fun h ↦ h.elim id (fun h ↦ h.elim
            (fun h ↦ (htu (Subtype.ext (Subtype.ext (h.1.trans hu'.symm)))).elim)
            (fun h ↦ (t.property (Subtype.ext (Subtype.ext (h.1.trans hw'.symm)))).elim)), Or.inl⟩
      simp only [htu, ↓reduceIte, hev, edgeIncVec]; congr 1 <;> simp [hpa]
  rw [hPvec x, hPvec y]

private lemma det_reducedLaplacian_delete_add_contract {α : Type u} {β : Type v}
    [DecidableEq α] (G : Graph α β) [Fintype V(G)] [Finite E(G)] (c : β → R) (v₀ : V(G))
    {f : β} [Fintype V(G.deleteEdges {f})] [Fintype V(G.contractEdges {f})]
    [DecidableEq (Quotient (G.contractSetoid {f}))] {u w : α} (hf : G.IsLink f u w) (huw : u ≠ w) :
    (G.reducedLaplacian c v₀).det =
      ((G.deleteEdges {f}).reducedLaplacian c (deleteEdgesVertEquiv G f v₀)).det +
        c f * ((G.contractEdges {f}).reducedLaplacian c
          ⟨G.contractProj {f} v₀.val, contractProj_mem_vertexSet v₀.property⟩).det := by
  classical
  let V' := {x : V(G) // x ≠ v₀}
  let v₀d : V(G.deleteEdges {f}) := deleteEdgesVertEquiv G f v₀
  let eDel := deleteEdgesSubEquiv G f v₀
  let M : Matrix V' V' R := ((G.deleteEdges {f}).reducedLaplacian c v₀d).submatrix eDel eDel
  have hMdet : M.det = ((G.deleteEdges {f}).reducedLaplacian c v₀d).det :=
    Matrix.det_submatrix_equiv_self eDel _
  have hcaseA : ∀ {p q : α}, G.IsLink f p q → p ≠ q → q = v₀.val →
      (G.reducedLaplacian c v₀).det = M.det +
        c f * ((G.contractEdges {f}).reducedLaplacian c
          ⟨G.contractProj {f} v₀.val, contractProj_mem_vertexSet v₀.property⟩).det := by
    intro p q hfq hpq hqv; subst hqv
    let p' : V' := ⟨⟨p, hfq.left_mem⟩, fun h ↦ hpq (congrArg Subtype.val h)⟩
    have hG_eq : G.reducedLaplacian c v₀ = M + c f • Matrix.single p' p' (1 : R) := by
      ext x y
      change G.weightedLaplacian c x.val y.val = (G.deleteEdges {f}).weightedLaplacian c
        (deleteEdgesVertEquiv G f x.val) (deleteEdgesVertEquiv G f y.val) +
        c f * Matrix.single p' p' (1 : R) x y
      rw [weightedLaplacian_deleteEdges_singleton G c hfq x.val y.val]; congr 1
      have hne_v : ∀ z : V', z.val.val ≠ v₀.val := fun z h ↦ z.property (Subtype.ext h)
      have hne_p : ∀ z : V', z ≠ p' → z.val.val ≠ p := fun z hz h ↦ hz (Subtype.ext (Subtype.ext h))
      by_cases hx : x = p' <;> by_cases hy : y = p'
      · subst hx hy; simp [edgeIncVec, Matrix.single, p', hne_v p']
      · subst hx; simp [edgeIncVec, Matrix.single, p', hne_v p', hne_v y, hne_p y hy, Ne.symm hy]
      · subst hy; simp [edgeIncVec, Matrix.single, p', hne_v x, hne_v p', hne_p x hx, Ne.symm hx]
      · simp [edgeIncVec, Matrix.single, hne_v x, hne_v y, hne_p x hx, hne_p y hy, Ne.symm hx]
    rw [hG_eq, det_add_smul_single_self M p' (c f)]
    congr 2; exact det_submatrix_reducedLaplacian_eq_contract G c hfq hpq
  by_cases hwv : w = v₀.val
  · rw [← hMdet]; exact hcaseA hf huw hwv
  · by_cases huv : u = v₀.val
    · rw [← hMdet]; exact hcaseA hf.symm huw.symm huv
    · let u' : V' := ⟨⟨u, hf.left_mem⟩, fun h ↦ huv (congrArg Subtype.val h)⟩
      let w' : V' := ⟨⟨w, hf.right_mem⟩, fun h ↦ hwv (congrArg Subtype.val h)⟩
      have huw' : u' ≠ w' := fun h ↦ huw (congrArg (fun t : V' ↦ t.val.val) h)
      let P : Matrix V' V' R := 1 + Matrix.single u' w' (1 : R)
      have hPdet : P.det = 1 := det_one_add_single_ne huw'
      have hP_mulVec : ∀ g x, (P *ᵥ g) x = if x = u' then g u' + g w' else g x := fun g x ↦ by
        rw [show P *ᵥ g = g + Matrix.single u' w' (1 : R) *ᵥ g by
          rw [Matrix.add_mulVec, Matrix.one_mulVec]]
        simp only [Pi.add_apply, mulVec, dotProduct, Matrix.single]
        by_cases hx : x = u' <;> simp [hx, eq_comm]
      have hG_add : G.reducedLaplacian c v₀ =
          M + c f • Matrix.vecMulVec (fun x : V' ↦ edgeIncVec (R := R) u w x.val.val)
            (fun y : V' ↦ edgeIncVec (R := R) u w y.val.val) := by
        ext x y; exact weightedLaplacian_deleteEdges_singleton G c hf x.val y.val
      have hPb : P *ᵥ (fun x : V' ↦ edgeIncVec (R := R) u w x.val.val) = -Pi.single w' (1 : R) := by
        ext x; rw [hP_mulVec]
        by_cases hxu : x = u'
        · subst hxu; simp [edgeIncVec, u', w', huw, huw.symm, huw']
        · by_cases hxw : x = w'
          · subst hxw; simp [edgeIncVec, w', huw.symm, hxu]
          · simp [edgeIncVec, hxu, hxw,
              show x.val.val ≠ u from fun h ↦ hxu (Subtype.ext (Subtype.ext h)),
              show x.val.val ≠ w from fun h ↦ hxw (Subtype.ext (Subtype.ext h))]
      have hconj : P * G.reducedLaplacian c v₀ * Pᵀ =
          P * M * Pᵀ + c f • Matrix.single w' w' (1 : R) := by
        rw [hG_add, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
        congr 2; rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose, hPb]
        ext x y; by_cases hx : x = w' <;> by_cases hy : y = w' <;>
          simp [Matrix.vecMulVec_apply, Matrix.single, hx, hy, eq_comm]
      have hdetP : ∀ A : Matrix V' V' R, (P * A * Pᵀ).det = A.det := fun A ↦ by
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hPdet, one_mul, mul_one]
      rw [← hdetP (G.reducedLaplacian c v₀), hconj,
        det_add_smul_single_self (P * M * Pᵀ) w' (c f), hdetP M, hMdet]
      congr 2; exact det_submatrix_shear_eq_contract G c v₀ hf huw rfl rfl P hP_mulVec

private lemma det_reducedLaplacian_eq_finsum_finprod_aux {β : Type v} (c : β → R) :
    ∀ (n : ℕ) {α : Type u} [DecidableEq α] (G : Graph α β) [Fintype V(G)] [Finite E(G)]
      (v₀ : V(G)), E(G).ncard = n →
      (G.reducedLaplacian c v₀).det = ∑ᶠ T ∈ G.spanningTreeSets, ∏ᶠ e ∈ T, c e := by
  intro n; induction n with
  | zero =>
    intro α _ G _ _ v₀ hcard
    have hEempty : E(G) = ∅ := (Set.ncard_eq_zero (Set.toFinite E(G))).mp hcard
    by_cases hsub : Subsingleton V(G)
    · have : IsEmpty {x : V(G) // x ≠ v₀} := ⟨fun x ↦ x.property (Subsingleton.elim x.val v₀)⟩
      rw [Matrix.det_isEmpty]
      have hGeq : G.restrict ∅ = Graph.noEdge {v₀.val} β :=
        Graph.ext (by
          rw [vertexSet_restrict, vertexSet_noEdge]; ext z; simp only [mem_singleton_iff]
          exact ⟨fun hz ↦ congrArg Subtype.val (Subsingleton.elim (⟨z, hz⟩ : V(G)) v₀),
            fun h ↦ h ▸ v₀.property⟩) fun _ _ _ ↦ by simp
      have hst : G.spanningTreeSets = {∅} := by
        ext T; simp only [mem_spanningTreeSets_iff, hEempty, subset_empty_iff, mem_singleton_iff]
        refine ⟨fun h ↦ h.1, fun h ↦ ?_⟩; subst h
        exact ⟨rfl, (isSpanningTree_def _ _).mpr
          ⟨G.restrict_isSpanningSubgraph ∅, hGeq ▸ isTree_noEdge_singleton v₀.val⟩⟩
      rw [hst, finsum_mem_singleton, finprod_mem_empty]
    · rw [not_subsingleton_iff_nontrivial] at hsub; obtain ⟨x, y, hxy⟩ := hsub.exists_pair_ne
      have : Nonempty {z : V(G) // z ≠ v₀} :=
        if hxv : x = v₀ then ⟨⟨y, fun h ↦ hxy (hxv.trans h.symm)⟩⟩ else ⟨⟨x, hxv⟩⟩
      have hzero : G.reducedLaplacian c v₀ = 0 := by
        ext a b; simp only [reducedLaplacian_apply, Matrix.zero_apply]
        rw [weightedLaplacian_eq_finsum_edge G c, hEempty, finsum_mem_empty]
      have hnotconn : ¬ G.Connected := fun hconn ↦ by
        obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (hconn.reachable x.property y.property)
        have hwalk : ∀ {a b : α}, G.Walk a b → a = b := fun w ↦ by
          cases w with | nil => rfl | cons a ha _ => exact (hEempty ▸ ha.edge_mem).elim
        exact hxy (Subtype.ext (hwalk p))
      rw [hzero, Matrix.det_zero, spanningTreeSets_eq_empty_of_not_connected hnotconn,
        finsum_mem_empty]
  | succ n ih =>
    intro α _ G _ _ v₀ hcard
    have hEfin : E(G).Finite := Set.toFinite E(G)
    obtain ⟨f, hfE⟩ := (Set.ncard_pos hEfin).mp (by omega : 0 < E(G).ncard)
    obtain ⟨u, w, hfuw⟩ := G.exists_isLink_of_mem_edgeSet hfE
    have := G.finite_edgeSet_deleteEdges {f}
    have hdelCard : E(G.deleteEdges {f}).ncard = n := by
      rw [edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem hfE]; omega
    have : Finite V(G.deleteEdges {f}) := by rw [vertexSet_deleteEdges]; exact ‹Fintype V(G)›.finite
    let _ : Fintype V(G.deleteEdges {f}) := Fintype.ofFinite _
    let v₀d : V(G.deleteEdges {f}) := deleteEdgesVertEquiv G f v₀
    by_cases huw : u = w
    · subst huw; let eDel := deleteEdgesSubEquiv G f v₀
      have hL_eq : G.reducedLaplacian c v₀ =
          ((G.deleteEdges {f}).reducedLaplacian c v₀d).submatrix eDel eDel := by
        ext x y; change G.weightedLaplacian c x.val y.val = _
        rw [weightedLaplacian_deleteEdges_singleton G c hfuw x.val y.val]; simp [edgeIncVec]; rfl
      rw [hL_eq, Matrix.det_submatrix_equiv_self eDel, ih (G.deleteEdges {f}) v₀d hdelCard,
        spanningTreeSets_deleteEdges_of_isLoopAt hfuw]
    · have hnloop : ∀ x, ¬ G.IsLoopAt f x := fun x hx ↦ by
        rcases hfuw.eq_and_eq_or_eq_and_eq hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huw rfl
      classical
      have := G.finite_vertexSet_contractEdges {f}; have := G.finite_edgeSet_contractEdges {f}
      let _ : Fintype V(G.contractEdges {f}) := Fintype.ofFinite _
      have hconCard : E(G.contractEdges {f}).ncard = n := by
        rw [edgeSet_contractEdges, Set.ncard_sdiff_singleton_of_mem hfE]; omega
      let v₀c : V(G.contractEdges {f}) :=
          ⟨G.contractProj {f} v₀.val, contractProj_mem_vertexSet v₀.property⟩
      rw [det_reducedLaplacian_delete_add_contract G c v₀ hfuw huw,
        ih (G.deleteEdges {f}) v₀d hdelCard, ih (G.contractEdges {f}) v₀c hconCard]
      have hdisj : Disjoint {T ∈ G.spanningTreeSets | f ∉ T} {T ∈ G.spanningTreeSets | f ∈ T} :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
      conv_rhs => rw [show G.spanningTreeSets = {T ∈ G.spanningTreeSets | f ∉ T} ∪
        {T ∈ G.spanningTreeSets | f ∈ T} by ext T; simp only [mem_union, mem_ofPred_eq]; tauto]
      rw [finsum_mem_union hdisj (G.finite_spanningTreeSets.subset fun _ h ↦ h.1)
        (G.finite_spanningTreeSets.subset fun _ h ↦ h.1), spanningTreeSets_deleteEdges_singleton]
      congr 1
      obtain ⟨himg, hinj⟩ := image_insert_spanningTreeSets_contractEdges hfE hnloop
      have hconFinST := (G.contractEdges {f}).finite_spanningTreeSets
      rw [← himg, finsum_mem_image hinj, finsum_mem_eq_finite_toFinset_sum _ hconFinST,
        finsum_mem_eq_finite_toFinset_sum _ hconFinST, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hS' := hconFinST.mem_toFinset.mp hS
      rw [finprod_mem_insert c
        ((mem_spanningTreeSets_contractEdges_singleton_iff hfE hnloop).mp hS').1
        ((Set.toFinite E(G.contractEdges {f})).subset hS'.1)]

/-- **Kirchhoff's weighted matrix--tree theorem.** For any finite multigraph `G`, any edge weights
`c : β → R` in a commutative ring `R`, and any root vertex `v₀ : V(G)`, the determinant of the
reduced Laplacian `L_{G, v₀}(c)` equals `∑_{T ∈ 𝓣(G)} ∏_{e ∈ T} c e`. -/
theorem det_reducedLaplacian_eq_finsum_finprod {α : Type u} {β : Type v} [DecidableEq α]
    (G : Graph α β) [Fintype V(G)] [Finite E(G)] (c : β → R) (v₀ : V(G)) :
    (G.reducedLaplacian c v₀).det = ∑ᶠ T ∈ G.spanningTreeSets, ∏ᶠ e ∈ T, c e :=
  det_reducedLaplacian_eq_finsum_finprod_aux c E(G).ncard G v₀ rfl

/-- **Kirchhoff's unweighted matrix--tree theorem.** For unit edge weights, every principal cofactor
of the multigraph Laplacian equals the number of spanning trees `N(G)`. -/
theorem det_reducedLaplacian_one {α : Type u} {β : Type v} [DecidableEq α]
    (G : Graph α β) [Fintype V(G)] [Finite E(G)] (v₀ : V(G)) :
    (G.reducedLaplacian (fun _ ↦ (1 : R)) v₀).det = (G.spanningTreeCount : R) := by
  rw [det_reducedLaplacian_eq_finsum_finprod]
  have hfin := G.finite_spanningTreeSets
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  simp only [finprod_mem_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [spanningTreeCount_def, Set.ncard_eq_toFinset_card G.spanningTreeSets hfin]

end MatrixTree

/-! ### 3. Multigraph Resistor Networks and Kirchhoff's Resistance--Probability Identity -/

section MultigraphElectrical

variable {α : Type u} {β : Type v}

/-- The resistor network on `V(G)` induced by a multigraph `G` with nonnegative edge conductances
`c : β → ℝ`, summing parallel conductances between each pair of distinct vertices. -/
noncomputable def resistorNetwork (G : Graph α β) (c : β → ℝ) (hc : ∀ e ∈ E(G), 0 ≤ c e) :
    ElectricalNetwork.ResistorNetwork V(G) where
  conductance x y :=
    @ite ℝ (x = y) (Classical.propDecidable _) 0
      (∑ᶠ e ∈ E(G), @ite ℝ (G.IsLink e x.val y.val) (Classical.propDecidable _) (c e) 0)
  conductance_nonneg x y := by
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [hxy, ↓reduceIte]
      exact finsum_nonneg fun e ↦ finsum_nonneg fun he ↦ by
        by_cases h : G.IsLink e x.val y.val <;> simp [h, hc e he]
  conductance_symm x y := by
    by_cases hxy : x = y
    · subst hxy; rfl
    · classical
      simp only [hxy, Ne.symm hxy, ↓reduceIte]
      exact finsum_congr fun _ ↦ finsum_congr fun _ ↦
        if_congr ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩ rfl rfl
  conductance_self x := by simp

@[simp, grind =]
theorem resistorNetwork_conductance_self (G : Graph α β) (c : β → ℝ) (hc : ∀ e ∈ E(G), 0 ≤ c e)
    (x : V(G)) : (G.resistorNetwork c hc).conductance x x = 0 := by simp [resistorNetwork]

theorem resistorNetwork_conductance_of_ne (G : Graph α β) (c : β → ℝ) (hc : ∀ e ∈ E(G), 0 ≤ c e)
    {x y : V(G)} (hxy : x ≠ y) :
    (G.resistorNetwork c hc).conductance x y =
      ∑ᶠ e ∈ E(G), @ite ℝ (G.IsLink e x.val y.val) (Classical.propDecidable _) (c e) 0 := by
  simp [resistorNetwork, hxy]

/-- Effective resistance between `u, v : V(G)` in a multigraph `G` with edge conductances `c`. -/
noncomputable def effectiveResistance (G : Graph α β) [Fintype V(G)] (c : β → ℝ)
    (hc : ∀ e ∈ E(G), 0 ≤ c e) (u v : V(G)) : ℝ :=
  (G.resistorNetwork c hc).effectiveResistance u v

theorem effectiveResistance_def (G : Graph α β) [Fintype V(G)] (c : β → ℝ)
    (hc : ∀ e ∈ E(G), 0 ≤ c e) (u v : V(G)) :
    G.effectiveResistance c hc u v = (G.resistorNetwork c hc).effectiveResistance u v := rfl

/-- When `E(G)` is finite and all edge conductances are strictly positive, the multigraph resistor
network is connected iff `G` is connected. -/
theorem resistorNetwork_connected_iff_of_pos (G : Graph α β) [Finite E(G)] (c : β → ℝ)
    (hcpos : ∀ e ∈ E(G), 0 < c e) :
    (G.resistorNetwork c fun e he ↦ (hcpos e he).le).Connected ↔ G.Connected := by
  have hc : ∀ e ∈ E(G), 0 ≤ c e := fun e he ↦ (hcpos e he).le
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hadj : ∀ x y : V(G), (G.resistorNetwork c hc).supportGraph.Adj x y ↔
      x ≠ y ∧ G.Adj x.val y.val := fun x y ↦ by
    rw [ElectricalNetwork.ResistorNetwork.supportGraph_adj]
    by_cases hxy : x = y
    · subst hxy; simp [resistorNetwork_conductance_self]
    · rw [resistorNetwork_conductance_of_ne G c hc hxy, finsum_mem_eq_finite_toFinset_sum _ hEfin]
      simp only [hxy, ne_eq, not_false_eq_true, true_and]
      refine ⟨fun hpos ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
      · by_contra hna
        have h0 : ∑ e ∈ hEfin.toFinset,
            @ite ℝ (G.IsLink e x.val y.val) (Classical.propDecidable _) (c e) 0 = 0 :=
          Finset.sum_eq_zero fun e _ ↦ by simp [show ¬ G.IsLink e x.val y.val from fun h ↦ hna ⟨e,
              h⟩]
        linarith
      · exact lt_of_lt_of_le (by simp [he, hcpos e he.edge_mem])
          (Finset.single_le_sum (fun a ha ↦ by
            by_cases h : G.IsLink a x.val y.val <;> simp [h, hc a (hEfin.mem_toFinset.mp ha)])
            (hEfin.mem_toFinset.mpr he.edge_mem))
  rw [ElectricalNetwork.ResistorNetwork.connected_iff, connected_iff_forall_reachable]
  refine ⟨fun hconn ↦ ⟨⟨hconn.nonempty.some.val, hconn.nonempty.some.property⟩, fun x y hx hy ↦ ?_⟩,
    fun ⟨⟨v₀, hv₀⟩, hr⟩ ↦ ?_⟩
  · have hwalk : ∀ {a b : V(G)}, (G.resistorNetwork c hc).supportGraph.Walk a b →
        G.Reachable a.val b.val := fun w ↦ by
      induction w with
      | @nil a => exact Reachable.refl a.property
      | @cons a b _ hab _ ih => obtain ⟨e, he⟩ := ((hadj a b).mp hab).2; exact he.reachable.trans ih
    obtain ⟨w⟩ := hconn.preconnected ⟨x, hx⟩ ⟨y, hy⟩; exact hwalk w
  · have : Nonempty V(G) := ⟨⟨v₀, hv₀⟩⟩
    refine SimpleGraph.Connected.mk fun x y ↦ ?_
    have hwalk : ∀ {a b : α}, G.Walk a b → (ha : a ∈ V(G)) → (hb : b ∈ V(G)) →
        (G.resistorNetwork c hc).supportGraph.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := fun w ↦ by
      induction w with
      | nil => exact fun _ _ ↦ SimpleGraph.Reachable.rfl
      | @cons a b _ e he _ ih =>
        intro ha hb; by_cases hab : a = b
        · subst hab; exact ih he.right_mem hb
        · exact ((hadj ⟨a, ha⟩ ⟨b, he.right_mem⟩).mpr
            ⟨fun h ↦ hab (congrArg Subtype.val h), ⟨e, he⟩⟩).reachable.trans (ih he.right_mem hb)
    obtain ⟨-, ⟨p⟩⟩ :=
        reachable_def.mp (hr x.property y.property); exact hwalk p x.property y.property

/-- The net-current operator of `G.resistorNetwork c hc` coincides with matrix multiplication by
`G.weightedLaplacian c`. -/
theorem resistorNetwork_netCurrent_eq_mulVec_weightedLaplacian (G : Graph α β)
    [Fintype V(G)] [Finite E(G)] (c : β → ℝ) (hc : ∀ e ∈ E(G), 0 ≤ c e) (φ : V(G) → ℝ)
    (x : V(G)) :
    (G.resistorNetwork c hc).netCurrent φ x = (G.weightedLaplacian c *ᵥ φ) x := by
  classical
  have hEfin : E(G).Finite := Set.toFinite E(G)
  rw [ElectricalNetwork.ResistorNetwork.netCurrent_apply, mulVec, dotProduct]
  have hdiag : G.weightedLaplacian c x x =
      ∑ y : V(G), (G.resistorNetwork c hc).conductance x y := by
    rw [weightedLaplacian_apply_self, finsum_mem_eq_finite_toFinset_sum _ hEfin,
      show ∑ y : V(G), (G.resistorNetwork c hc).conductance x y =
        ∑ e ∈ hEfin.toFinset, ∑ y : V(G), @ite ℝ (x = y) (Classical.propDecidable _) 0
            (@ite ℝ (G.IsLink e x.val y.val) (Classical.propDecidable _) (c e) 0) by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ ↦ by
          by_cases hxy : x = y
          · subst hxy; simp [resistorNetwork_conductance_self]
          · simp [resistorNetwork_conductance_of_ne G c hc hxy, hxy,
              finsum_mem_eq_finite_toFinset_sum _ hEfin]]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hnl : G.IsNonloopAt e x.val
    · obtain ⟨w, hwx, hxw⟩ := hnl
      have hxne : x ≠ ⟨w, hxw.right_mem⟩ := fun h ↦ hwx (congrArg Subtype.val h).symm
      have hsum : ∑ y : V(G), @ite ℝ (x = y) (Classical.propDecidable _) 0
          (@ite ℝ (G.IsLink e x.val y.val) (Classical.propDecidable _) (c e) 0) = c e := by
        rw [Finset.sum_eq_single (⟨w, hxw.right_mem⟩ : V(G)) (fun y _ hyw ↦ by
            split_ifs with hxy hlk
            · rfl
            · exact (hyw (Subtype.ext (hxw.right_unique hlk).symm)).elim
            · rfl) (by simp)]
        simp [hxne, hxw]
      rw [hsum]; simp [show G.IsNonloopAt e x.val from ⟨w, hwx, hxw⟩]
    · simp only [hnl, ↓reduceIte]; refine (Finset.sum_eq_zero fun y _ ↦ ?_).symm
      split_ifs with hxy hlk
      · rfl
      · exact (hnl ⟨y.val, fun h' ↦ hxy (Subtype.ext h'.symm), hlk⟩).elim
      · rfl
  have hsplit : ∑ y : V(G), G.weightedLaplacian c x y * φ y =
      G.weightedLaplacian c x x * φ x -
        ∑ y : V(G), (G.resistorNetwork c hc).conductance x y * φ y := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      ← Finset.add_sum_erase _ (fun y ↦ (G.resistorNetwork c hc).conductance x y * φ y)
        (Finset.mem_univ x), resistorNetwork_conductance_self, zero_mul, zero_add,
      show ∑ y ∈ Finset.univ.erase x, G.weightedLaplacian c x y * φ y =
        -(∑ y ∈ Finset.univ.erase x, (G.resistorNetwork c hc).conductance x y * φ y) by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
        rw [weightedLaplacian_apply_of_ne G c hxy, resistorNetwork_conductance_of_ne G c hc hxy]
        ring]
    ring
  rw [hsplit, hdiag, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private noncomputable def edgeQuad (G : Graph α β) [Fintype V(G)] (c : β → ℝ) (φ : V(G) → ℝ)
    (e : β) : ℝ :=
  ∑ x : V(G), ∑ y : V(G), φ x * (@ite ℝ (x = y) (Classical.propDecidable _)
    (@ite ℝ (G.IsNonloopAt e x.val) (Classical.propDecidable _) (c e) 0)
    (-(@ite ℝ (G.IsLink e x.val y.val) (Classical.propDecidable _) (c e) 0))) * φ y

private lemma dirichletEnergy_eq_sum_edgeQuad (G : Graph α β) [Fintype V(G)] [Finite E(G)]
    (c : β → ℝ) (hc : ∀ e ∈ E(G), 0 ≤ c e) (φ : V(G) → ℝ) :
    (G.resistorNetwork c hc).dirichletEnergy φ =
      ∑ e ∈ (Set.toFinite E(G)).toFinset, G.edgeQuad c φ e := by
  have hEfin : E(G).Finite := Set.toFinite E(G)
  rw [ElectricalNetwork.ResistorNetwork.dirichletEnergy_def,
    ElectricalNetwork.ResistorNetwork.dirichletForm_eq_sum_mul_netCurrent]
  simp_rw [G.resistorNetwork_netCurrent_eq_mulVec_weightedLaplacian c hc φ, mulVec, dotProduct,
    weightedLaplacian_eq_finsum_edge G c, finsum_mem_eq_finite_toFinset_sum _ hEfin,
    Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset V(G))) (t := hEfin.toFinset)]
  unfold edgeQuad
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma edgeQuad_eq_sq (G : Graph α β) [Fintype V(G)] (c : β → ℝ) (φ : V(G) → ℝ)
    {e : β} {a b : α} (hab : G.IsLink e a b) :
    G.edgeQuad c φ e = c e * (φ ⟨a, hab.left_mem⟩ - φ ⟨b, hab.right_mem⟩) ^ 2 := by
  classical
  have h1 : ∀ {z : α} (hz : z ∈ V(G)),
      ∑ x : V(G), φ x * (if x.val = z then (1 : ℝ) else 0) = φ ⟨z, hz⟩ := fun {z} hz ↦ by
    rw [Finset.sum_eq_single ⟨z, hz⟩ (fun y _ hy ↦ by
      have hne : y.val ≠ z := fun h ↦ hy (Subtype.ext h); simp [hne]) (by simp)]
    simp
  have hinc : ∑ x : V(G), φ x * edgeIncVec (R := ℝ) a b x.val =
      φ ⟨a, hab.left_mem⟩ - φ ⟨b, hab.right_mem⟩ := by
    simp_rw [edgeIncVec, mul_sub, Finset.sum_sub_distrib]
    rw [h1 hab.left_mem, h1 hab.right_mem]
  unfold edgeQuad; simp_rw [edgeLaplacian_entry_eq G hab c]
  calc ∑ x : V(G), ∑ y : V(G), φ x * (c e * (edgeIncVec a b x.val * edgeIncVec a b y.val)) * φ y
      = c e * (∑ x : V(G), φ x * edgeIncVec a b x.val) *
          (∑ y : V(G), φ y * edgeIncVec a b y.val) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    _ = c e * (φ ⟨a, hab.left_mem⟩ - φ ⟨b, hab.right_mem⟩) ^ 2 := by rw [hinc]; ring

/-- **Kirchhoff's resistance--probability identity.** In a finite connected multigraph `G` with
unit edge conductances, the effective resistance between the endpoints `u, v` of any non-loop edge
`e ∈ E(G)` equals `ℙ_G(e ∈ T)`. -/
theorem effectiveResistance_eq_spanningTreeProb (G : Graph α β) [Fintype V(G)] [Finite E(G)]
    (hG : G.Connected) {e : β} {u v : α} (he : G.IsLink e u v) (huv : u ≠ v) :
    G.effectiveResistance (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
        ⟨u, he.left_mem⟩ ⟨v, he.right_mem⟩ = G.spanningTreeProb e := by
  classical
  let c1 : β → ℝ := fun _ ↦ 1
  have hc1 : ∀ a ∈ E(G), 0 ≤ c1 a := fun _ _ ↦ zero_le_one
  let u' : V(G) := ⟨u, he.left_mem⟩; let v' : V(G) := ⟨v, he.right_mem⟩
  have huv' : u' ≠ v' := fun h ↦ huv (congrArg Subtype.val h)
  have hNconn := (G.resistorNetwork_connected_iff_of_pos c1 fun _ _ ↦ one_pos).mpr hG
  obtain ⟨φ, ⟨hφ, hφv⟩, -⟩ :=
    ElectricalNetwork.ResistorNetwork.existsUnique_isUnitPotential_grounded hNconn u' v'
  let M := G.reducedLaplacian c1 v'
  let φ' : {x : V(G) // x ≠ v'} → ℝ := fun x ↦ φ x.val
  let u'' : {x : V(G) // x ≠ v'} := ⟨u', huv'⟩
  have hMφ : M *ᵥ φ' = Pi.single u'' (1 : ℝ) := by
    ext x
    have hmul : (M *ᵥ φ') x = (G.weightedLaplacian c1 *ᵥ φ) x.val := by
      simp only [M, φ', mulVec, dotProduct, reducedLaplacian_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v'), hφv, mul_zero, zero_add]
      exact Finset.sum_nbij (fun y : {z : V(G) // z ≠ v'} ↦ y.val)
        (fun y _ ↦ Finset.mem_erase.mpr ⟨y.property, Finset.mem_univ y.val⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun z hz ↦ ⟨⟨z, (Finset.mem_erase.mp hz).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [hmul, ← G.resistorNetwork_netCurrent_eq_mulVec_weightedLaplacian c1 hc1 φ x.val, hφ x.val]
    by_cases hxu : x = u''
    · subst hxu; simp [u'', ElectricalNetwork.unitDemand_apply_left huv']
    · have hxu1 : x.val ≠ u' := fun h ↦ hxu (Subtype.ext h)
      rw [ElectricalNetwork.unitDemand_apply_of_ne hxu1 x.property]; simp [hxu]
  have hadj := congrArg (M.adjugate *ᵥ ·) hMφ
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
  have hu_eq := congrFun hadj u''
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one, col_apply, φ'] at hu_eq
  have := G.finite_vertexSet_contractEdges {e}; have := G.finite_edgeSet_contractEdges {e}
  let _ : Fintype V(G.contractEdges {e}) := Fintype.ofFinite _
  have hadj_uu : M.adjugate u'' u'' = ((G.contractEdges {e}).spanningTreeCount : ℝ) := by
    rw [Matrix.adjugate_apply, det_updateRow_single_self M u'']
    have hMsub : (M.submatrix Subtype.val Subtype.val :
        Matrix {y : {x : V(G) // x ≠ v'} // y ≠ u''}
          {y : {x : V(G) // x ≠ v'} // y ≠ u''} ℝ) =
        ((G.deleteEdges {e}).reducedLaplacian c1 (deleteEdgesVertEquiv G e v')).submatrix
          (fun x ↦ deleteEdgesSubEquiv G e v' x.val)
              (fun x ↦ deleteEdgesSubEquiv G e v' x.val) := by
      ext x y; change G.weightedLaplacian c1 x.val.val y.val.val = _
      rw [weightedLaplacian_deleteEdges_singleton G c1 he x.val.val y.val.val]
      simp [edgeIncVec, show x.val.val.val ≠ u from fun h ↦ x.property (Subtype.ext
          (Subtype.ext h)),
        show x.val.val.val ≠ v from fun h ↦ x.val.property (Subtype.ext h)]; rfl
    rw [hMsub, det_submatrix_reducedLaplacian_eq_contract G c1 he huv,
      (G.contractEdges {e}).det_reducedLaplacian_one]
  have hpos : (0 : ℝ) < (G.spanningTreeCount : ℝ) := Nat.cast_pos.mpr hG.spanningTreeCount_pos
  have hnloop : ∀ x, ¬ G.IsLoopAt e x := fun x hx ↦ by
    rcases he.eq_and_eq_or_eq_and_eq hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huv rfl
  rw [effectiveResistance_def,
    ElectricalNetwork.ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hφ, hφv, sub_zero,
    G.spanningTreeProb_eq_div_contract he.edge_mem hnloop]
  rw [G.det_reducedLaplacian_one v', hadj_uu] at hu_eq
  exact (eq_div_iff_mul_eq hpos.ne').mpr (by linarith)

/-- Deleting an edge increases (or preserves) effective resistance between any reachable pair. -/
theorem effectiveResistance_le_deleteEdges (G : Graph α β) [Fintype V(G)] [Finite E(G)]
    (f : β) [Fintype V(G.deleteEdges {f})] (hdel : (G.deleteEdges {f}).Connected) (u v : V(G)) :
    G.effectiveResistance (fun _ ↦ 1) (fun _ _ ↦ zero_le_one) u v ≤
      (G.deleteEdges {f}).effectiveResistance (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
        ⟨u.val, by simp⟩ ⟨v.val, by simp⟩ := by
  classical
  have hEfin : E(G).Finite := Set.toFinite E(G); have := G.finite_edgeSet_deleteEdges {f}
  let c1 : β → ℝ := fun _ ↦ 1
  let eV : V(G.deleteEdges {f}) ≃ V(G) := (deleteEdgesVertEquiv G f).symm
  let Nd := (G.deleteEdges {f}).resistorNetwork c1 fun _ _ ↦ zero_le_one
  rw [effectiveResistance_def, effectiveResistance_def,
    ← ElectricalNetwork.ResistorNetwork.effectiveResistance_map eV Nd ⟨u.val, by simp⟩ ⟨v.val, by
        simp⟩]
  have hle : ∀ x y : V(G),
      (Nd.map eV).conductance x y ≤ (G.resistorNetwork c1 fun _ _ ↦ zero_le_one).conductance x y :=
    fun x y ↦ by
      rw [ElectricalNetwork.ResistorNetwork.map_conductance]
      by_cases hxy : x = y
      · subst hxy; simp [Nd, resistorNetwork_conductance_self]
      · have hxy' : eV.symm x ≠ eV.symm y := fun h ↦ hxy (eV.symm.injective h)
        rw [resistorNetwork_conductance_of_ne (G.deleteEdges {f}) c1 _ hxy',
          resistorNetwork_conductance_of_ne G c1 _ hxy, edgeSet_deleteEdges,
          finsum_mem_eq_finite_toFinset_sum _ hEfin.sdiff,
          finsum_mem_eq_finite_toFinset_sum _ hEfin]
        refine (Finset.sum_congr rfl fun a ha ↦ ?_).le.trans
          (Finset.sum_le_sum_of_subset_of_nonneg
            (fun a ha ↦ hEfin.mem_toFinset.mpr (hEfin.sdiff.mem_toFinset.mp ha).1)
            (fun a _ _ ↦ by by_cases h : G.IsLink a x.val y.val <;> simp [h, c1]))
        have hiff : (G.deleteEdges {f}).IsLink a (eV.symm x).val (eV.symm y).val ↔
            G.IsLink a x.val y.val := by
          change (G.deleteEdges {f}).IsLink a x.val y.val ↔ G.IsLink a x.val y.val
          simp [deleteEdges_isLink, (hEfin.sdiff.mem_toFinset.mp ha).2]
        simp only [hiff]
  have hreach : (Nd.map eV).supportGraph.Reachable u v := by
    have hdconn := ((G.deleteEdges {f}).resistorNetwork_connected_iff_of_pos c1
      fun _ _ ↦ one_pos).mpr hdel
    have hwalk : ∀ {a b : V(G.deleteEdges {f})}, Nd.supportGraph.Walk a b →
        (Nd.map eV).supportGraph.Reachable (eV a) (eV b) := fun w ↦ by
      induction w with
      | nil => exact SimpleGraph.Reachable.rfl
      | @cons a b _ hab _ ih =>
        exact (show (Nd.map eV).supportGraph.Adj (eV a) (eV b) by
          simpa [ElectricalNetwork.ResistorNetwork.supportGraph_adj] using hab).reachable.trans ih
    obtain ⟨w⟩ := hdconn.preconnected (eV.symm u) (eV.symm v)
    simpa [eV.apply_symm_apply] using hwalk w
  exact ElectricalNetwork.ResistorNetwork.effectiveResistance_anti_of_le hle hreach

/-- Contracting an edge decreases (or preserves) effective resistance between vertices whose images
remain distinct. -/
theorem effectiveResistance_contractEdges_le (G : Graph α β) [Fintype V(G)] [Finite E(G)]
    (hG : G.Connected) (f : β) [Fintype V(G.contractEdges {f})] {u v : V(G)}
    (hne : G.contractProj {f} u.val ≠ G.contractProj {f} v.val) :
    (G.contractEdges {f}).effectiveResistance (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
        ⟨G.contractProj {f} u.val, contractProj_mem_vertexSet u.property⟩
        ⟨G.contractProj {f} v.val, contractProj_mem_vertexSet v.property⟩ ≤
      G.effectiveResistance (fun _ ↦ 1) (fun _ _ ↦ zero_le_one) u v := by
  classical
  have hEfin : E(G).Finite := Set.toFinite E(G); have := G.finite_edgeSet_contractEdges {f}
  let c1 : β → ℝ := fun _ ↦ 1
  let N := G.resistorNetwork c1 fun _ _ ↦ zero_le_one
  let Nc := (G.contractEdges {f}).resistorNetwork c1 fun _ _ ↦ zero_le_one
  let πV : V(G) → V(G.contractEdges {f}) :=
    fun x ↦ ⟨G.contractProj {f} x.val, contractProj_mem_vertexSet x.property⟩
  have hucvc : πV u ≠ πV v := fun h ↦ hne (congrArg Subtype.val h)
  have huv : u ≠ v := fun h ↦ hne (congrArg (fun t : V(G) ↦ G.contractProj {f} t.val) h)
  have hNconn : N.Connected := (G.resistorNetwork_connected_iff_of_pos c1 fun _ _ ↦ one_pos).mpr hG
  have hNcconn : Nc.Connected :=
    ((G.contractEdges {f}).resistorNetwork_connected_iff_of_pos c1 fun _ _ ↦ one_pos).mpr
      ((G.contractEdges_connected_iff {f}).mpr hG)
  have henergy : ∀ h : V(G.contractEdges {f}) → ℝ,
      N.dirichletEnergy (fun x ↦ h (πV x)) = Nc.dirichletEnergy h := fun h ↦ by
    rw [G.dirichletEnergy_eq_sum_edgeQuad c1,
      (G.contractEdges {f}).dirichletEnergy_eq_sum_edgeQuad c1,
      show (Set.toFinite E(G.contractEdges {f})).toFinset = hEfin.toFinset.erase f by
        ext e; simp [Finset.mem_erase, and_comm]]
    have hmatch : ∀ e ∈ E(G) \ {f},
        G.edgeQuad c1 (fun x ↦ h (πV x)) e = (G.contractEdges {f}).edgeQuad c1 h e := fun e he ↦ by
      obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet he.1
      rw [edgeQuad_eq_sq G c1 (fun x ↦ h (πV x)) hab,
        edgeQuad_eq_sq (G.contractEdges {f}) c1 h
          ((G.contractEdges_isLink {f} e _ _).mpr ⟨a, b, hab, he.2, rfl, rfl⟩)]
    by_cases hfE : f ∈ E(G)
    · rw [← Finset.add_sum_erase _ _ (hEfin.mem_toFinset.mpr hfE)]
      have hf0 : G.edgeQuad c1 (fun x ↦ h (πV x)) f = 0 := by
        obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet hfE
        rw [edgeQuad_eq_sq G c1 (fun x ↦ h (πV x)) hab]
        simp [πV, (G.contractProj_eq_iff_reachable_restrict hab.left_mem).mpr
          (IsLink.reachable (e := f) ⟨Set.mem_singleton f, hab⟩)]
      rw [hf0, zero_add]
      exact Finset.sum_congr rfl fun e he ↦
        hmatch e ⟨hEfin.mem_toFinset.mp (Finset.mem_erase.mp he).2, (Finset.mem_erase.mp he).1⟩
    · rw [Finset.erase_eq_of_notMem fun h ↦ hfE (hEfin.mem_toFinset.mp h)]
      exact Finset.sum_congr rfl fun e he ↦
        hmatch e ⟨hEfin.mem_toFinset.mp he, fun h ↦ hfE (h ▸ hEfin.mem_toFinset.mp he)⟩
  have hC_le : N.effectiveConductance u v ≤ Nc.effectiveConductance (πV u) (πV v) := by
    rw [ElectricalNetwork.ResistorNetwork.effectiveConductance_def,
      ElectricalNetwork.ResistorNetwork.effectiveConductance_def]
    refine le_csInf ⟨Nc.dirichletEnergy (fun x ↦ if x = πV u then 1 else 0),
        ⟨_, ⟨by simp, by simp [hucvc.symm]⟩, rfl⟩⟩ ?_
    rintro _ ⟨h, ⟨h1, h0⟩, rfl⟩; rw [← henergy h]
    exact csInf_le ⟨0, by rintro _ ⟨g, -, rfl⟩; exact N.dirichletEnergy_nonneg g⟩
      ⟨fun x ↦ h (πV x), ⟨h1, h0⟩, rfl⟩
  have hR1 := ElectricalNetwork.ResistorNetwork.effectiveResistance_pos_of_ne_of_reachable huv
    (hNconn.preconnected u v)
  have hR2 := ElectricalNetwork.ResistorNetwork.effectiveResistance_pos_of_ne_of_reachable hucvc
    (hNcconn.preconnected (πV u) (πV v))
  have hd1 := ElectricalNetwork.ResistorNetwork.effectiveResistance_mul_effectiveConductance
    huv (hNconn.preconnected u v)
  have hd2 := ElectricalNetwork.ResistorNetwork.effectiveResistance_mul_effectiveConductance
    hucvc (hNcconn.preconnected (πV u) (πV v))
  rw [effectiveResistance_def, effectiveResistance_def]
  have hprod := mul_le_mul_of_nonneg_left hC_le hR2.le
  rw [hd2, ← hd1] at hprod; exact le_of_mul_le_mul_right hprod (by nlinarith)

end MultigraphElectrical

/-! ### 4. Rayleigh's Negative-Correlation Equivalence and UST Negative Correlation -/

section NegativeCorrelation

variable {α : Type u} {β : Type v} {G : Graph α β} {e f : β}

private lemma spanningTreeJointProb_of_isLoopAt_left {x : α} (hloop : G.IsLoopAt e x) :
    G.spanningTreeJointProb e f = 0 := by
  rw [spanningTreeJointProb_def, show {T ∈ G.spanningTreeSets | e ∈ T ∧ f ∈ T} = ∅ from
    eq_empty_of_forall_notMem fun _ ⟨hT, heT, _⟩ ↦
      notMem_of_isLoopAt_of_mem_spanningTreeSets hloop hT heT,
    Set.ncard_empty, Nat.cast_zero, zero_div]

private lemma real_div_corr_iff {A B X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    A / (X + Y) ≤ ((A + B) / (X + Y)) * (X / (X + Y)) ↔
      A / X ≤ (A + B) / (X + Y) ∧ (A + B) / (X + Y) ≤ B / Y := by
  have hXY : 0 < X + Y := by linarith
  rw [div_mul_div_comm, div_le_div_iff₀ hXY (by positivity), div_le_div_iff₀ hX hXY,
    div_le_div_iff₀ hXY hY]
  exact ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, _⟩ ↦ by nlinarith⟩

/-- **Rayleigh's negative-correlation equivalence for uniform spanning trees** (Bollobás, *Modern
Graph Theory*, Ch. II): for a finite connected multigraph `G` and distinct edges `e ≠ f` such that
`G - f` is connected, `ℙ_G(e, f ∈ T) ≤ ℙ_G(e ∈ T) ℙ_G(f ∈ T)` holds if and only if
`ℙ_{G / f}(e ∈ T) ≤ ℙ_G(e ∈ T) ≤ ℙ_{G - f}(e ∈ T)`. -/
theorem spanningTree_negative_correlation_iff [Finite E(G)] (hG : G.Connected)
    (hf : f ∈ E(G)) (hef : e ≠ f) (hdel : (G.deleteEdges {f}).Connected) :
    G.spanningTreeJointProb e f ≤ G.spanningTreeProb e * G.spanningTreeProb f ↔
      (G.contractEdges {f}).spanningTreeProb e ≤ G.spanningTreeProb e ∧
        G.spanningTreeProb e ≤ (G.deleteEdges {f}).spanningTreeProb e := by
  by_cases hloop : ∃ x, G.IsLoopAt f x
  · obtain ⟨x, hx⟩ := hloop
    rw [spanningTreeJointProb_symm, spanningTreeJointProb_of_isLoopAt_left hx,
      spanningTreeProb_of_isLoopAt hx,
      show (G.deleteEdges {f}).spanningTreeProb e = G.spanningTreeProb e by
        simp only [spanningTreeProb_def, spanningTreeCount_def,
          spanningTreeSets_deleteEdges_of_isLoopAt hx],
      show (G.contractEdges {f}).spanningTreeProb e = G.spanningTreeProb e by
        simp only [spanningTreeProb_def, spanningTreeCount_def,
          spanningTreeSets_contractEdges_of_isLoopAt hx]]
    simp
  · push Not at hloop
    have := G.finite_edgeSet_deleteEdges {f}; have := G.finite_edgeSet_contractEdges {f}
    have hcon : (G.contractEdges {f}).Connected := (G.contractEdges_connected_iff {f}).mpr hG
    let A : ℝ := ({T ∈ G.spanningTreeSets | e ∈ T ∧ f ∈ T}.ncard : ℝ)
    let B : ℝ := ({T ∈ G.spanningTreeSets | e ∈ T ∧ f ∉ T}.ncard : ℝ)
    let X : ℝ := ({T ∈ G.spanningTreeSets | f ∈ T}.ncard : ℝ)
    let Y : ℝ := ({T ∈ G.spanningTreeSets | f ∉ T}.ncard : ℝ)
    have hX_eq : ((G.contractEdges {f}).spanningTreeCount : ℝ) = X := by
      dsimp only [X]; exact_mod_cast spanningTreeCount_contractEdges_singleton hf hloop
    have hY_eq : ((G.deleteEdges {f}).spanningTreeCount : ℝ) = Y := by
      rw [spanningTreeCount_def, spanningTreeSets_deleteEdges_singleton]
    have hXY : (G.spanningTreeCount : ℝ) = X + Y := by
      have hcast : (G.spanningTreeCount : ℝ) = Y + X := by
        rw [← hY_eq, ← hX_eq]; exact_mod_cast spanningTreeCount_eq_delete_add_contract hf hloop
      linarith
    have hAB : ({T ∈ G.spanningTreeSets | e ∈ T}.ncard : ℝ) = A + B := by
      have hdisj : Disjoint {T ∈ G.spanningTreeSets | e ∈ T ∧ f ∈ T}
          {T ∈ G.spanningTreeSets | e ∈ T ∧ f ∉ T} :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2.2 h1.2.2
      have hcard := Set.ncard_union_eq hdisj (G.finite_spanningTreeSets.subset fun _ h ↦ h.1)
        (G.finite_spanningTreeSets.subset fun _ h ↦ h.1)
      rw [show {T ∈ G.spanningTreeSets | e ∈ T ∧ f ∈ T} ∪
          {T ∈ G.spanningTreeSets | e ∈ T ∧ f ∉ T} = {T ∈ G.spanningTreeSets | e ∈ T} by
        ext T; simp only [mem_union, mem_ofPred_eq]; tauto] at hcard
      dsimp only [A, B]; exact_mod_cast hcard
    rw [show G.spanningTreeJointProb e f = A / (X + Y) by rw [spanningTreeJointProb_def, hXY],
      show G.spanningTreeProb e = (A + B) / (X + Y) by rw [spanningTreeProb_def, hAB, hXY],
      show G.spanningTreeProb f = X / (X + Y) by rw [spanningTreeProb_def, hXY],
      show (G.contractEdges {f}).spanningTreeProb e = A / X by
        rw [spanningTreeProb_def, hX_eq]; dsimp only [A]
        rw [← ncard_spanningTreeSets_contractEdges_mem hf hef hloop],
      show (G.deleteEdges {f}).spanningTreeProb e = B / Y by
        rw [spanningTreeProb_def, hY_eq,
          show {T ∈ (G.deleteEdges {f}).spanningTreeSets | e ∈ T} =
            {T ∈ G.spanningTreeSets | e ∈ T ∧ f ∉ T} by
              rw [spanningTreeSets_deleteEdges_singleton]
              ext T; simp only [mem_ofPred_eq]; tauto]]
    exact real_div_corr_iff (by rw [← hX_eq]; exact Nat.cast_pos.mpr hcon.spanningTreeCount_pos)
      (by rw [← hY_eq]; exact Nat.cast_pos.mpr hdel.spanningTreeCount_pos)

/-- **Negative correlation of edges in uniform spanning trees.** In any finite connected multigraph
`G`, distinct edges `e ≠ f` are negatively correlated under the uniform spanning-tree measure:
`ℙ_G(e, f ∈ T) ≤ ℙ_G(e ∈ T) ℙ_G(f ∈ T)`. -/
theorem spanningTree_negative_correlation [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    (he : e ∈ E(G)) (hf : f ∈ E(G)) (hef : e ≠ f) :
    G.spanningTreeJointProb e f ≤ G.spanningTreeProb e * G.spanningTreeProb f := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite _
  by_cases hdel : (G.deleteEdges {f}).Connected
  · by_cases heloop : ∃ x, G.IsLoopAt e x
    · obtain ⟨_, hx⟩ := heloop; rw [spanningTreeJointProb_of_isLoopAt_left hx]
      exact mul_nonneg (G.spanningTreeProb_nonneg e) (G.spanningTreeProb_nonneg f)
    · by_cases hfloop : ∃ x, G.IsLoopAt f x
      · obtain ⟨_, hx⟩ := hfloop
        rw [spanningTreeJointProb_symm, spanningTreeJointProb_of_isLoopAt_left hx]
        exact mul_nonneg (G.spanningTreeProb_nonneg e) (G.spanningTreeProb_nonneg f)
      · obtain ⟨u, v, heuv⟩ := G.exists_isLink_of_mem_edgeSet he
        have huv : u ≠ v := fun h ↦ heloop ⟨u, h ▸ heuv⟩
        have := G.finite_edgeSet_deleteEdges {f}; have := G.finite_edgeSet_contractEdges {f}
        have : Finite V(G.deleteEdges {f}) := by rw [vertexSet_deleteEdges]; exact ‹Finite V(G)›
        have := G.finite_vertexSet_contractEdges {f}
        let _ : Fintype V(G.deleteEdges {f}) := Fintype.ofFinite _
        let _ : Fintype V(G.contractEdges {f}) := Fintype.ofFinite _
        rw [spanningTree_negative_correlation_iff hG hf hef hdel]; refine ⟨?_, ?_⟩
        · by_cases hproj : G.contractProj {f} u = G.contractProj {f} v
          · rw [spanningTreeProb_of_isLoopAt (x := G.contractProj {f} u) (by
              rw [← isLink_self_iff, contractEdges_isLink]
              exact ⟨u, v, heuv, hef, rfl, hproj.symm⟩)]
            exact G.spanningTreeProb_nonneg e
          · rw [← (G.contractEdges {f}).effectiveResistance_eq_spanningTreeProb
                ((G.contractEdges_connected_iff {f}).mpr hG)
                ((G.contractEdges_isLink {f} e _ _).mpr ⟨u, v, heuv, hef, rfl, rfl⟩) hproj,
              ← G.effectiveResistance_eq_spanningTreeProb hG heuv huv]
            exact G.effectiveResistance_contractEdges_le hG f (u := ⟨u, heuv.left_mem⟩)
              (v := ⟨v, heuv.right_mem⟩) hproj
        · rw [← G.effectiveResistance_eq_spanningTreeProb hG heuv huv,
            ← (G.deleteEdges {f}).effectiveResistance_eq_spanningTreeProb hdel ⟨heuv, hef⟩ huv]
          exact G.effectiveResistance_le_deleteEdges f hdel ⟨u, heuv.left_mem⟩ ⟨v, heuv.right_mem⟩
  · have hall : ∀ T ∈ G.spanningTreeSets, f ∈ T := fun T hT ↦ Classical.byContradiction fun hnf ↦
      hdel ((spanningTreeSets_deleteEdges_singleton G f ▸ ⟨hT, hnf⟩ :
        T ∈ (G.deleteEdges {f}).spanningTreeSets).2.connected)
    rw [show G.spanningTreeJointProb e f = G.spanningTreeProb e by
        rw [spanningTreeJointProb_def, spanningTreeProb_def,
          show {T ∈ G.spanningTreeSets | e ∈ T ∧ f ∈ T} = {T ∈ G.spanningTreeSets | e ∈ T} from
            Set.ext fun _ ↦ ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, hall _ h.1⟩⟩],
      show G.spanningTreeProb f = 1 by
        rw [spanningTreeProb_def, show {T ∈ G.spanningTreeSets | f ∈ T} = G.spanningTreeSets from
          Set.ext fun _ ↦ ⟨fun h ↦ h.1, fun hT ↦ ⟨hT, hall _ hT⟩⟩, ← spanningTreeCount_def,
          div_self (Nat.cast_pos.mpr hG.spanningTreeCount_pos).ne'], mul_one]

end NegativeCorrelation

/-! ### 5. Nontrivial Witnesses on the Two-Edge Digon -/

section Witnesses

private lemma spanningTreeSets_banana_univ {α : Type*} {a b : α} (hab : a ≠ b) :
    (Graph.banana a b (Set.univ : Set Bool)).spanningTreeSets = {{false}, {true}} := by
  let G : Graph α Bool := Graph.banana a b Set.univ
  have hV : V(G) = {a, b} := by ext x; simp [G]
  have hVfin : Finite V(G) := by rw [hV]; exact ((Set.finite_singleton b).insert a).to_subtype
  have hVcard : V(G).ncard = 2 := by rw [hV, Set.ncard_pair hab]
  ext T; rw [G.mem_spanningTreeSets_iff_connected_and_ncard]
  simp only [mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨_, _, hcard⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨e, rfl⟩ := Set.ncard_eq_one.mp (by omega : T.ncard = 1)
    cases e <;> [exact Or.inl rfl; exact Or.inr rfl]
  · have htr : ∀ c : Bool, G.restrict {c} = Graph.banana a b {c} := fun c ↦ by ext <;> simp [G]
    rcases h with rfl | rfl <;> exact ⟨by simp [G],
      by rw [htr]; exact (isTree_banana_singleton hab _).connected,
      by rw [Set.ncard_singleton, hVcard]⟩

/-- Positive and negative nontrivial witnesses for `Graph.spanningTreeSets`: on the 2-edge digon
`Graph.banana false true univ`, `{false}` is a spanning tree while `∅` and `univ` are not. -/
theorem exists_nontrivial_spanningTreeSets_and_not :
    let G : Graph Bool Bool := Graph.banana false true Set.univ
    V(G).Nontrivial ∧ {false} ∈ G.spanningTreeSets ∧
      (∅ : Set Bool) ∉ G.spanningTreeSets ∧ Set.univ ∉ G.spanningTreeSets := by
  intro G; have hst := spanningTreeSets_banana_univ Bool.false_ne_true
  refine ⟨⟨false, by simp [G], true, by simp [G], Bool.false_ne_true⟩, by rw [hst]; simp, ?_, ?_⟩
  · rw [hst]; simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨(Set.singleton_nonempty false).ne_empty.symm,
      (Set.singleton_nonempty true).ne_empty.symm⟩
  · rw [hst]; simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun h ↦ by have := Set.ext_iff.mp h true; simp at this,
      fun h ↦ by have := Set.ext_iff.mp h false; simp at this⟩

/-- Strict negative-correlation and matrix--tree witness on the 2-edge digon `Graph.banana a b univ`
(`a ≠ b`): `N(G) = 2`, `det(L_{G, a}) = 2`, `R_eff(G, 1; a, b) = ℙ_G(false ∈ T) = 1/2`, and
`ℙ_G(false, true ∈ T) = 0 < (1/2) * (1/2)`. -/
theorem spanningTree_strict_negative_correlation_banana {α : Type*} [DecidableEq α]
    {a b : α} (hab : a ≠ b) [Fintype V(Graph.banana a b (Set.univ : Set Bool))] :
    let G : Graph α Bool := Graph.banana a b Set.univ
    G.spanningTreeCount = 2 ∧
      (G.reducedLaplacian (fun _ ↦ (1 : ℝ)) ⟨a, by simp [G]⟩).det = 2 ∧
      G.effectiveResistance (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
          ⟨a, by simp [G]⟩ ⟨b, by simp [G]⟩ = 1 / 2 ∧
      G.spanningTreeJointProb false true <
        G.spanningTreeProb false * G.spanningTreeProb true := by
  intro G; have hst := spanningTreeSets_banana_univ hab
  have hcnt : G.spanningTreeCount = 2 := by
    rw [spanningTreeCount_def, hst,
      Set.ncard_pair fun h ↦ by have := Set.ext_iff.mp h false; simp at this]
  have hprob : ∀ c : Bool, G.spanningTreeProb c = 1 / 2 := fun c ↦ by
    have hfilt : {T ∈ G.spanningTreeSets | c ∈ T} = {{c}} := by
      ext T; rw [hst]; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      cases c <;> constructor
      · rintro ⟨rfl | rfl, h⟩ <;> [rfl; simp at h]
      · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
      · rintro ⟨rfl | rfl, h⟩ <;> [simp at h; rfl]
      · rintro rfl; exact ⟨Or.inr rfl, rfl⟩
    rw [spanningTreeProb_def, hfilt, Set.ncard_singleton, hcnt]; norm_num
  have hboth : G.spanningTreeJointProb false true = 0 := by
    rw [spanningTreeJointProb_def, show {T ∈ G.spanningTreeSets | false ∈ T ∧ true ∈ T} = ∅ from by
      ext T; rw [hst]; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff,
        mem_empty_iff_false, iff_false]
      rintro ⟨rfl | rfl, h1, h2⟩ <;> simp at h1 h2, Set.ncard_empty, Nat.cast_zero, zero_div]
  have hconn : G.Connected :=
    componentCount_eq_one_iff.mp (componentCount_banana (univ_nonempty (α := Bool)))
  exact ⟨hcnt, by rw [G.det_reducedLaplacian_one, hcnt]; norm_num,
    by rw [G.effectiveResistance_eq_spanningTreeProb hconn (e := false) (by simp [G]) hab,
      hprob false],
    by rw [hboth, hprob false, hprob true]; norm_num⟩

end Witnesses

end Graph
