/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Optimization.Combinatorial.Greedy
public import Mathlib.Basic.Real.Basic

/-!
# Safe-Edge Scanning, Batched Acyclic Extension, and Kruskal's Multigraph Theorem

This module develops safe-edge characterizations, sequential left-to-right safe-edge scanning,
batched maximal acyclic extensions across compatible multigraphs, and Kruskal's greedy spanning
forest and spanning tree theorems on arbitrary multigraphs `G : Graph α β` (allowing self-loops,
parallel edges, and disconnected or infinite vertex sets):
* **Safe-edge scanning**: `Graph.IsForest.isForest_restrict_insert_iff`, loop/parallel rejection,
  and `Graph.scanSafeEdges` with `Graph.scanSafeEdges_append` and `Graph.maximal_scanSafeEdges`.
* **Batched maximal acyclic extension**: `Graph.Compatible.unionRestrict` constructs
  `G ∪ (H ↾ S) = (G ∪ H) ↾ (E(G) ∪ S)`, characterizing maximal extensions by reachability without
  finiteness and by equicardinality and maximum cardinality under `E(H).Finite` via
  `hGH.union.cycleMatroid ／ E(G)`.
* **Kruskal's greedy algorithm**: `Graph.kruskalChain` and `Graph.kruskalFinset` bridge to
  `greedyFinset` and `Matroid.greedyFinsetOn` on `G.cycleMatroid`, optimize ordered edge weights,
  and agree with scanning `List.ofFn (fun i ↦ (σ i).1)` via `Graph.scanSafeEdges`, accompanied by
  multigraph witnesses on `Fin 3` and `Fin 4`.

## Main declarations

* `Graph.IsForest.isForest_restrict_insert_iff`, `Graph.not_isForest_restrict_insert_of_isLoopAt`,
  `Graph.not_isForest_restrict_insert_of_reachable`, `Graph.scanSafeEdges`,
  `Graph.scanSafeEdges_append`, `Graph.isForest_restrict_scanSafeEdges`,
  `Graph.maximal_scanSafeEdges`, `Graph.Compatible.unionRestrict`,
  `Graph.Compatible.maximal_isForest_unionRestrict_iff_reachable_eq`,
  `Graph.Compatible.ncard_eq_rank_contract_of_maximal_isForest_unionRestrict`,
  `Graph.Compatible.ncard_eq_of_maximal_isForest_unionRestrict`,
  `Graph.Compatible.maximal_isForest_unionRestrict_iff_maxCard`,
  `Graph.Compatible.exists_maxCard_isForest_unionRestrict`.
* `Graph.kruskalChain`, `Graph.kruskalFinset`, `Graph.map_kruskalFinset_eq_greedyFinsetOn`,
  `Graph.isSpanningForest_restrict_kruskalFinset`,
  `Graph.Connected.isSpanningTree_restrict_kruskalFinset`,
  `Graph.sum_kruskalFinset_le_sum_of_isSpanningForest`,
  `Graph.Connected.sum_kruskalFinset_le_sum_of_isSpanningTree`,
  `Graph.scanSafeEdges_empty_ofFn_eq_image_kruskalFinset`,
  `Graph.kruskalLoopParallelGraph_kruskal_mst`,
  `Graph.kruskalFourCycleGraph_disconnected_step_and_mst`.

## References

* Yvain Bruned, Valentin Clarisse, *Kruskal-style algorithm for cubic Schrödinger equation
  molecule reduction*, arXiv:2603.23298 (2026) (source licensed under CC BY 4.0).
-/

public section

open Set Matroid
open scoped BigOperators Graph Matroid

universe u v

namespace Graph

/-! ### Safe-Edge Characterization and Sequential Safe-Edge Scanning -/

section SafeEdgeScan
variable {α : Type u} {β : Type v} {G : Graph α β} {B I : Set β} {e f : β} {u w x : α}

/-- Unconditional loop rejection: if `e` is a loop of `G` at `x`, `G.restrict (insert e B)` is
never a forest. -/
theorem not_isForest_restrict_insert_of_isLoopAt (hl : G.IsLoopAt e x) :
    ¬ (G.restrict (insert e B)).IsForest := fun hF ↦
  hF.loopless.not_isLoopAt e x (restrict_isLoopAt.mpr ⟨hl, mem_insert e B⟩)

/-- Unconditional reachability rejection: if `e ∉ B` links `u` and `w` in `G` and `u, w` are
already reachable in `G.restrict B`, then `G.restrict (insert e B)` is not a forest. -/
theorem not_isForest_restrict_insert_of_reachable (he : G.IsLink e u w) (heB : e ∉ B)
    (hr : (G.restrict B).Reachable u w) : ¬ (G.restrict (insert e B)).IsForest := by
  by_cases huw : u = w
  · subst huw; exact not_isForest_restrict_insert_of_isLoopAt he
  · intro hF; obtain ⟨p, hp⟩ := hr.symm.exists_isPath
    have hle : G.restrict B ≤ G.restrict (insert e B) := G.restrict_mono_right (subset_insert e B)
    have he_not : e ∉ (p.mapLe hle).edges := by
      rw [Walk.edges_mapLe_eq_edges]; exact fun hep ↦ heB (p.edges_subset_edgeSet hep).2
    have he' : (G.restrict (insert e B)).IsLink e u w := ⟨mem_insert e B, he⟩
    exact isForest_def.mp hF (Walk.cons e he' (p.mapLe hle))
      ((Walk.cons_isCycle_iff e he' (p.mapLe hle)).mpr ⟨hp.mapLe hle, he_not⟩)

/-- Unconditional parallel-edge rejection: if `e ≠ f` both link `u` and `w` in `G` with `f ∈ B`,
then `G.restrict (insert e B)` is not a forest. -/
theorem not_isForest_restrict_insert_of_parallel (he : G.IsLink e u w) (hf : G.IsLink f u w)
    (hfB : f ∈ B) (hef : e ≠ f) : ¬ (G.restrict (insert e B)).IsForest := fun hF ↦
  have he' : (G.restrict (insert e B)).IsLink e u w := ⟨mem_insert e B, he⟩
  have hf' : (G.restrict (insert e B)).IsLink f u w := ⟨mem_insert_of_mem e hfB, hf⟩
  hef (hF.eq_of_isLink hf' he')

/-- **Multigraph Safe-Edge Criterion**: if `G.restrict B` is a forest and `e ∉ B` links `u` and `w`
in `G`, `(G.restrict (insert e B)).IsForest ↔ u ≠ w ∧ ¬ (G.restrict B).Reachable u w`. -/
theorem IsForest.isForest_restrict_insert_iff (hBF : (G.restrict B).IsForest)
    (he : G.IsLink e u w) (heB : e ∉ B) :
    (G.restrict (insert e B)).IsForest ↔ u ≠ w ∧ ¬ (G.restrict B).Reachable u w :=
  ⟨fun hF ↦ ⟨fun h ↦ not_isForest_restrict_insert_of_isLoopAt (h ▸ he) hF,
      fun hr ↦ not_isForest_restrict_insert_of_reachable he heB hr hF⟩,
    fun ⟨_, hnr⟩ ↦ by_contra fun hnotF ↦
      hnr (hBF.reachable_restrict_of_not_isForest_insert he heB hnotF)⟩

/-- Simplified reachability form of `Graph.IsForest.isForest_restrict_insert_iff`. -/
theorem IsForest.isForest_restrict_insert_iff_not_reachable (hBF : (G.restrict B).IsForest)
    (he : G.IsLink e u w) (heB : e ∉ B) :
    (G.restrict (insert e B)).IsForest ↔ ¬ (G.restrict B).Reachable u w := by
  rw [hBF.isForest_restrict_insert_iff he heB]
  exact ⟨And.right, fun hnr ↦ ⟨fun h ↦ hnr (h ▸ Reachable.refl he.left_mem), hnr⟩⟩

/-- Sequential left-to-right safe-edge scan on `G` starting from `I : Set β`, adjoining each `e`
in `L` precisely when `e ∈ E(G)` and `G.restrict (insert e acc)` is a forest. -/
noncomputable def scanSafeEdges (G : Graph α β) (I : Set β) : List β → Set β
  | [] => I
  | e :: L => by
    classical
    exact G.scanSafeEdges
      (if e ∈ E(G) ∧ (G.restrict (insert e I)).IsForest then insert e I else I) L

/-- Scanning the empty candidate list returns `I`. -/
@[simp, grind =] theorem scanSafeEdges_nil (G : Graph α β) (I : Set β) :
    G.scanSafeEdges I [] = I := by rw [scanSafeEdges]

/-- Head recursion formula for `Graph.scanSafeEdges`. -/
@[simp] theorem scanSafeEdges_cons (G : Graph α β) (I : Set β) (e : β) (L : List β)
    [Decidable (e ∈ E(G) ∧ (G.restrict (insert e I)).IsForest)] :
    G.scanSafeEdges I (e :: L) = G.scanSafeEdges
      (if e ∈ E(G) ∧ (G.restrict (insert e I)).IsForest then insert e I else I) L := by
  rw [scanSafeEdges]; congr 2

/-- Concatenation associativity for `Graph.scanSafeEdges`. -/
@[simp, grind =] theorem scanSafeEdges_append (G : Graph α β) (I : Set β) (L₁ L₂ : List β) :
    G.scanSafeEdges I (L₁ ++ L₂) = G.scanSafeEdges (G.scanSafeEdges I L₁) L₂ := by
  induction L₁ generalizing I with
  | nil => simp
  | cons _ _ ih => classical simp only [List.cons_append, scanSafeEdges_cons, ih]

/-- `Graph.scanSafeEdges` always contains the initial edge set `I`. -/
theorem subset_scanSafeEdges (G : Graph α β) (I : Set β) (L : List β) :
    I ⊆ G.scanSafeEdges I L := by
  induction L generalizing I with
  | nil => simp
  | cons a L ih =>
    classical rw [scanSafeEdges_cons]
    by_cases h : a ∈ E(G) ∧ (G.restrict (insert a I)).IsForest
    · rw [ite_eq_left h]; exact (subset_insert a I).trans (ih _)
    · rw [ite_eq_right h]; exact ih I

/-- Every edge in `G.scanSafeEdges I L` belongs either to `I` or to `{e ∈ E(G) | e ∈ L}`. -/
theorem scanSafeEdges_subset (G : Graph α β) (I : Set β) (L : List β) :
    G.scanSafeEdges I L ⊆ I ∪ {e ∈ E(G) | e ∈ L} := by
  induction L generalizing I with
  | nil => simp
  | cons a L ih =>
    classical rw [scanSafeEdges_cons]
    by_cases h : a ∈ E(G) ∧ (G.restrict (insert a I)).IsForest
    · rw [ite_eq_left h]; refine (ih (insert a I)).trans fun y hy ↦ ?_
      rcases hy with (rfl | hyI) | ⟨hyE, hyL⟩
      · exact Or.inr ⟨h.1, List.mem_cons_self⟩
      · exact Or.inl hyI
      · exact Or.inr ⟨hyE, List.mem_cons_of_mem a hyL⟩
    · rw [ite_eq_right h]
      exact (ih I).trans (union_subset_union_right I fun _ hx ↦ ⟨hx.1, List.mem_cons_of_mem a hx.2⟩)

/-- If `G.restrict I` is a forest, then `G.restrict (G.scanSafeEdges I L)` is a forest. -/
theorem isForest_restrict_scanSafeEdges (hI : (G.restrict I).IsForest) (L : List β) :
    (G.restrict (G.scanSafeEdges I L)).IsForest := by
  induction L generalizing I with
  | nil => simpa using hI
  | cons a L ih =>
    classical rw [scanSafeEdges_cons]
    by_cases h : a ∈ E(G) ∧ (G.restrict (insert a I)).IsForest
    · rw [ite_eq_left h]; exact ih h.2
    · rw [ite_eq_right h]; exact ih hI

private theorem mem_scanSafeEdges_of_isForest_insert (hI : (G.restrict I).IsForest) {L : List β}
    {y : β} (hyL : y ∈ L) (hyE : y ∈ E(G))
    (hyF : (G.restrict (insert y (G.scanSafeEdges I L))).IsForest) :
    y ∈ G.scanSafeEdges I L := by
  induction L generalizing I with
  | nil => cases hyL
  | cons a L ih =>
    classical
    rcases List.mem_cons.mp hyL with rfl | hyL'
    · have haF : (G.restrict (insert y I)).IsForest :=
        hyF.anti (G.restrict_mono_right (insert_subset_insert (G.subset_scanSafeEdges I (y :: L))))
      rw [scanSafeEdges_cons, ite_eq_left ⟨hyE, haF⟩]
      exact G.subset_scanSafeEdges (insert y I) L (mem_insert y I)
    · rw [scanSafeEdges_cons] at hyF ⊢
      by_cases h : a ∈ E(G) ∧ (G.restrict (insert a I)).IsForest
      · rw [ite_eq_left h] at hyF ⊢; exact ih h.2 hyL' hyF
      · rw [ite_eq_right h] at hyF ⊢; exact ih hI hyL' hyF

/-- **Inclusion-Maximality of `scanSafeEdges`**: when `G.restrict I` is a forest,
`G.scanSafeEdges I L` is maximal among forest edge subsets in `I ∪ {e ∈ E(G) | e ∈ L}`. -/
theorem maximal_scanSafeEdges (hI : (G.restrict I).IsForest) (L : List β) :
    Maximal (fun B ↦ B ⊆ I ∪ {e ∈ E(G) | e ∈ L} ∧ (G.restrict B).IsForest)
      (G.scanSafeEdges I L) :=
  ⟨⟨G.scanSafeEdges_subset I L, isForest_restrict_scanSafeEdges hI L⟩,
    fun _ ⟨hBsub, hBF⟩ hSB _ hyB ↦ (hBsub hyB).elim (fun hyI ↦ G.subset_scanSafeEdges I L hyI)
      fun ⟨hyE, hyL⟩ ↦ mem_scanSafeEdges_of_isForest_insert hI hyL hyE
        (hBF.anti (G.restrict_mono_right (insert_subset hyB hSB)))⟩
end SafeEdgeScan
/-! ### Batched Maximal Acyclic Extension Across Compatible Multigraphs -/
section BatchedExtension
variable {α : Type u} {β : Type v} {G H : Graph α β}
namespace Compatible

/-- The compatible union `G ∪ (H ↾ S)` of `G` with `H.restrict S` for `hGH : G.Compatible H`. -/
def unionRestrict (hGH : G.Compatible H) (S : Set β) : Graph α β :=
  (hGH.anti_right (H.restrict_le (E₀ := S))).union

/-- Unfolding characterization of `Graph.Compatible.unionRestrict`. -/
theorem unionRestrict_def (hGH : G.Compatible H) (S : Set β) :
    hGH.unionRestrict S = (hGH.anti_right (H.restrict_le (E₀ := S))).union := by rw [unionRestrict]

/-- Vertex set of `hGH.unionRestrict S`. -/
@[simp, grind =] theorem vertexSet_unionRestrict (hGH : G.Compatible H) (S : Set β) :
    V(hGH.unionRestrict S) = V(G) ∪ V(H) := by simp [unionRestrict]

/-- Edge set of `hGH.unionRestrict S`. -/
@[simp, grind =] theorem edgeSet_unionRestrict (hGH : G.Compatible H) (S : Set β) :
    E(hGH.unionRestrict S) = E(G) ∪ (E(H) ∩ S) := by simp [unionRestrict]

private theorem edgeSet_unionRestrict_of_subset (hGH : G.Compatible H) {S : Set β} (hS : S ⊆ E(H)) :
    E(hGH.unionRestrict S) = E(G) ∪ S := by rw [edgeSet_unionRestrict, inter_eq_right.mpr hS]

/-- Link relation of `hGH.unionRestrict S`. -/
@[simp, grind =] theorem unionRestrict_isLink (hGH : G.Compatible H) (S : Set β) {e : β}
    {x y : α} :
    (hGH.unionRestrict S).IsLink e x y ↔ G.IsLink e x y ∨ (e ∈ S ∧ H.IsLink e x y) := by
  simp [unionRestrict]

/-- Exact commutation identity: `G ∪ (H ↾ S)` equals `(G ∪ H) ↾ (E(G) ∪ S)` for all `S : Set β`. -/
theorem unionRestrict_eq_union_restrict (hGH : G.Compatible H) (S : Set β) :
    hGH.unionRestrict S = hGH.union.restrict (E(G) ∪ S) := by
  refine Graph.ext (by simp) fun e x y ↦ ?_
  simp only [unionRestrict_isLink, restrict_isLink, mem_union, union_isLink]
  refine ⟨fun h ↦ h.elim (fun hG ↦ ⟨Or.inl hG.edge_mem, Or.inl hG⟩)
      fun ⟨heS, hH⟩ ↦ ⟨Or.inr heS, Or.inr hH⟩, ?_⟩
  rintro ⟨heG | heS, hG | hH⟩
  · exact Or.inl hG
  · exact Or.inl (hH.of_compatible hGH.symm heG)
  · exact Or.inl hG
  · exact Or.inr ⟨heS, hH⟩

/-- Restricting the right batch to `∅` yields `hGH.union.restrict E(G)`. -/
@[simp, grind =] theorem unionRestrict_empty (hGH : G.Compatible H) :
    hGH.unionRestrict ∅ = hGH.union.restrict E(G) := by
  rw [hGH.unionRestrict_eq_union_restrict, union_empty]

/-- Restricting the right batch to `E(H)` recovers the full compatible union `hGH.union`. -/
@[simp, grind =] theorem unionRestrict_self (hGH : G.Compatible H) :
    hGH.unionRestrict E(H) = hGH.union := by
  rw [hGH.unionRestrict_eq_union_restrict, ← hGH.edgeSet_union, restrict_self]

/-- `G` is always a subgraph of `hGH.unionRestrict S`. -/
@[simp] theorem le_unionRestrict_left (hGH : G.Compatible H) (S : Set β) :
    G ≤ hGH.unionRestrict S := (hGH.anti_right (H.restrict_le (E₀ := S))).left_le_union

private theorem unionRestrict_isSpanningSubgraph_union (hGH : G.Compatible H) (S : Set β) :
    hGH.unionRestrict S ≤s hGH.union :=
  hGH.unionRestrict_eq_union_restrict S ▸ hGH.union.restrict_isSpanningSubgraph (E(G) ∪ S)

/-- `hGH.unionRestrict S` is monotone with respect to `S`. -/
@[gcongr] theorem unionRestrict_mono (hGH : G.Compatible H) {S₁ S₂ : Set β} (hS : S₁ ⊆ S₂) :
    hGH.unionRestrict S₁ ≤ hGH.unionRestrict S₂ := by
  rw [hGH.unionRestrict_eq_union_restrict S₁, hGH.unionRestrict_eq_union_restrict S₂]
  exact hGH.union.restrict_mono_right (union_subset_union_right E(G) hS)

private theorem isForest_unionRestrict_empty (hGH : G.Compatible H) (hGF : G.IsForest) :
    (hGH.unionRestrict ∅).IsForest := by
  refine isForest_def.mpr fun u c hc ↦ ?_
  have hcG : ∀ e, e ∈ c.edges → e ∈ E(G) := fun e he ↦ by simpa using c.edges_subset_edgeSet he
  exact isForest_def.mp hGF (c.transfer (hGH.le_unionRestrict_left ∅) hcG)
    ((Walk.isCycle_transfer (hGH.le_unionRestrict_left ∅) c hcG).mpr hc)

private theorem indep_edgeSet_left_cycleMatroid_union (hGH : G.Compatible H) (hGF : G.IsForest) :
    hGH.union.cycleMatroid.Indep E(G) := by
  rw [cycleMatroid_indep_iff, hGH.edgeSet_union, ← hGH.unionRestrict_empty]
  exact ⟨subset_union_left, hGH.isForest_unionRestrict_empty hGF⟩

private theorem contract_cycleMatroid_indep_iff (hGH : G.Compatible H) (hGF : G.IsForest)
    (hdisj : Disjoint E(G) E(H)) {S : Set β} :
    (hGH.union.cycleMatroid ／ E(G)).Indep S ↔ S ⊆ E(H) ∧ (hGH.unionRestrict S).IsForest := by
  rw [(hGH.indep_edgeSet_left_cycleMatroid_union hGF).contract_indep_iff, cycleMatroid_indep_iff,
    hGH.edgeSet_union, Set.union_comm S E(G), ← hGH.unionRestrict_eq_union_restrict]
  exact ⟨fun ⟨hdj, hsub, hF⟩ ↦
      ⟨fun e heS ↦ (hsub (Or.inr heS)).resolve_left (disjoint_left.mp hdj heS), hF⟩,
    fun ⟨hSH, hF⟩ ↦ ⟨hdisj.symm.mono_left hSH, union_subset_union_right E(G) hSH, hF⟩⟩

private theorem contract_cycleMatroid_isBase_iff (hGH : G.Compatible H) (hGF : G.IsForest)
    (hdisj : Disjoint E(G) E(H)) {ΔE : Set β} :
    (hGH.union.cycleMatroid ／ E(G)).IsBase ΔE ↔
      Maximal (fun S ↦ S ⊆ E(H) ∧ (hGH.unionRestrict S).IsForest) ΔE := by
  have heq : (hGH.union.cycleMatroid ／ E(G)).Indep =
      fun S ↦ S ⊆ E(H) ∧ (hGH.unionRestrict S).IsForest :=
    funext fun _ ↦ propext (hGH.contract_cycleMatroid_indep_iff hGF hdisj)
  rw [isBase_iff_maximal_indep, heq]

/-- **Batched Safe Extension (Reachability Characterization)**: under `hGF : G.IsForest` and
`hdisj : Disjoint E(G) E(H)`, `ΔE` is maximal among `{S ⊆ E(H) | (hGH.unionRestrict S).IsForest}`
iff `ΔE ⊆ E(H)`, `(hGH.unionRestrict ΔE).IsForest`, and reachability matches `hGH.union`. -/
theorem maximal_isForest_unionRestrict_iff_reachable_eq (hGH : G.Compatible H) (hGF : G.IsForest)
    (hdisj : Disjoint E(G) E(H)) {ΔE : Set β} :
    Maximal (fun S ↦ S ⊆ E(H) ∧ (hGH.unionRestrict S).IsForest) ΔE ↔
      ΔE ⊆ E(H) ∧ (hGH.unionRestrict ΔE).IsForest ∧
        (hGH.unionRestrict ΔE).Reachable = hGH.union.Reachable := by
  rw [← hGH.contract_cycleMatroid_isBase_iff hGF hdisj,
    (hGH.indep_edgeSet_left_cycleMatroid_union hGF).contract_isBase_iff, cycleMatroid_isBase_iff,
    hGH.edgeSet_union, Set.union_comm ΔE E(G), ← hGH.unionRestrict_eq_union_restrict,
    isSpanningForest_def]
  exact ⟨fun ⟨⟨hsub, _, hF, hreach⟩, hdj⟩ ↦
      ⟨fun e he ↦ (hsub (Or.inr he)).resolve_left (disjoint_left.mp hdj he), hF,
        by ext x y; exact @hreach x y⟩,
    fun ⟨hsub, hF, hreach⟩ ↦
      ⟨⟨union_subset_union_right E(G) hsub, hGH.unionRestrict_isSpanningSubgraph_union ΔE,
        hF, fun x y ↦ by rw [hreach]⟩, hdisj.symm.mono_left hsub⟩⟩

/-- **Rank Formula for Maximal Safe Batch Extensions**: any maximal forest extension `ΔE ⊆ E(H)`
of `G` has `ncard` equal to the rank of the contracted cycle matroid
`hGH.union.cycleMatroid ／ E(G)`. -/
theorem ncard_eq_rank_contract_of_maximal_isForest_unionRestrict (hGH : G.Compatible H)
    (hGF : G.IsForest) (hdisj : Disjoint E(G) E(H)) {ΔE : Set β}
    (hmax : Maximal (fun S ↦ S ⊆ E(H) ∧ (hGH.unionRestrict S).IsForest) ΔE) :
    ΔE.ncard = (hGH.union.cycleMatroid ／ E(G)).rank :=
  ((hGH.contract_cycleMatroid_isBase_iff hGF hdisj).mpr hmax).ncard_eq_rank

/-- **Equicardinality of Maximal Safe Batch Extensions**: under `E(H).Finite` (even for infinite
`G`), any two maximal forest extensions `ΔE₁, ΔE₂` of `G` inside `E(H)` have equal `ncard`. -/
theorem ncard_eq_of_maximal_isForest_unionRestrict (hGH : G.Compatible H) (hGF : G.IsForest)
    (hdisj : Disjoint E(G) E(H)) (hHfin : E(H).Finite) {ΔE₁ ΔE₂ : Set β}
    (h₁ : Maximal (fun S ↦ S ⊆ E(H) ∧ (hGH.unionRestrict S).IsForest) ΔE₁)
    (h₂ : Maximal (fun S ↦ S ⊆ E(H) ∧ (hGH.unionRestrict S).IsForest) ΔE₂) :
    ΔE₁.ncard = ΔE₂.ncard := by
  have _ : ΔE₁.Finite := hHfin.subset h₁.prop.1
  exact (hGH.ncard_eq_rank_contract_of_maximal_isForest_unionRestrict hGF hdisj h₁).trans
    (hGH.ncard_eq_rank_contract_of_maximal_isForest_unionRestrict hGF hdisj h₂).symm

/-- **Batched Safe Extension (Maximum-Cardinality Characterization)**: under `E(H).Finite`,
inclusion-maximality of `ΔE ⊆ E(H)` is equivalent to achieving maximum `ncard`. -/
theorem maximal_isForest_unionRestrict_iff_maxCard (hGH : G.Compatible H) (hGF : G.IsForest)
    (hdisj : Disjoint E(G) E(H)) (hHfin : E(H).Finite) {ΔE : Set β} :
    Maximal (fun S ↦ S ⊆ E(H) ∧ (hGH.unionRestrict S).IsForest) ΔE ↔
      ΔE ⊆ E(H) ∧ (hGH.unionRestrict ΔE).IsForest ∧
        ∀ S ⊆ E(H), (hGH.unionRestrict S).IsForest → S.ncard ≤ ΔE.ncard := by
  let N := hGH.union.cycleMatroid ／ E(G)
  have : Matroid.Finite N := ⟨by
    rw [contract_ground, cycleMatroid_ground, hGH.edgeSet_union]
    exact hHfin.subset fun _ ⟨heGH, heG⟩ ↦ heGH.resolve_left heG⟩
  rw [← hGH.contract_cycleMatroid_isBase_iff hGF hdisj]
  refine ⟨fun hB ↦ ?_, fun ⟨hΔEH, hF, hmaxCard⟩ ↦ ?_⟩
  · obtain ⟨hΔEH, hF⟩ := (hGH.contract_cycleMatroid_indep_iff hGF hdisj).mp hB.indep
    refine ⟨hΔEH, hF, fun S hSH hSF ↦ ?_⟩
    have hSI : N.Indep S := (hGH.contract_cycleMatroid_indep_iff hGF hdisj).mpr ⟨hSH, hSF⟩
    rw [← hSI.rk_eq_ncard, hB.ncard_eq_rank]; exact N.rk_le_rank S
  · obtain ⟨B, hB, hΔEB⟩ :=
      ((hGH.contract_cycleMatroid_indep_iff hGF hdisj).mpr ⟨hΔEH, hF⟩).exists_isBase_superset
    obtain ⟨hBH, hBF⟩ := (hGH.contract_cycleMatroid_indep_iff hGF hdisj).mp hB.indep
    exact eq_of_subset_of_ncard_le hΔEB (hmaxCard B hBH hBF) (hHfin.subset hBH) ▸ hB

/-- **Existence of Maximum-Cardinality Batched Safe Extension** under `E(H).Finite`. -/
theorem exists_maxCard_isForest_unionRestrict (hGH : G.Compatible H) (hGF : G.IsForest)
    (hdisj : Disjoint E(G) E(H)) (hHfin : E(H).Finite) :
    ∃ ΔE ⊆ E(H), (hGH.unionRestrict ΔE).IsForest ∧
      (hGH.unionRestrict ΔE).Reachable = hGH.union.Reachable ∧
      ∀ S ⊆ E(H), (hGH.unionRestrict S).IsForest → S.ncard ≤ ΔE.ncard := by
  obtain ⟨ΔE, hB⟩ := (hGH.union.cycleMatroid ／ E(G)).exists_isBase
  have hmax := (hGH.contract_cycleMatroid_isBase_iff hGF hdisj).mp hB
  obtain ⟨hΔEH, hF, hreach⟩ :=
    (hGH.maximal_isForest_unionRestrict_iff_reachable_eq hGF hdisj).mp hmax
  exact ⟨ΔE, hΔEH, hF, hreach,
    ((hGH.maximal_isForest_unionRestrict_iff_maxCard hGF hdisj hHfin).mp hmax).2.2⟩

/-- Component-merging identity for maximal batch extensions when `V(G)` and `V(H)` are finite. -/
theorem ncard_add_componentCount_union [Finite V(G)] [Finite V(H)] (hGH : G.Compatible H)
    (hGF : G.IsForest) (hdisj : Disjoint E(G) E(H)) {ΔE : Set β}
    (hmax : Maximal (fun S ↦ S ⊆ E(H) ∧ (hGH.unionRestrict S).IsForest) ΔE) :
    ΔE.ncard + hGH.union.componentCount = (hGH.unionRestrict ∅).componentCount := by
  obtain ⟨hΔEH, hF, hreach⟩ :=
    (hGH.maximal_isForest_unionRestrict_iff_reachable_eq hGF hdisj).mp hmax
  have hVU : (V(G) ∪ V(H)).Finite := (Set.toFinite V(G)).union (Set.toFinite V(H))
  have : Finite V(hGH.union) := by rw [hGH.vertexSet_union]; exact hVU.to_subtype
  have : Finite V(hGH.unionRestrict ∅) := by rw [hGH.vertexSet_unionRestrict]; exact hVU.to_subtype
  have hSF : (hGH.unionRestrict ΔE).IsSpanningForest hGH.union := (isSpanningForest_def _ _).mpr
    ⟨hGH.unionRestrict_isSpanningSubgraph_union ΔE, hF, fun _ _ ↦ by rw [hreach]⟩
  have hc0 :=
    (hGH.isForest_unionRestrict_empty hGF).ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
  have hc1 := hSF.ncard_edgeSet_add_componentCount
  rw [vertexSet_unionRestrict, edgeSet_unionRestrict, inter_empty, union_empty] at hc0
  rw [hGH.edgeSet_unionRestrict_of_subset hΔEH, hGH.vertexSet_union] at hc1
  have hΔE_fin : ΔE.Finite := hSF.finite_edgeSet.subset
    (hGH.edgeSet_unionRestrict_of_subset hΔEH ▸ subset_union_right)
  rw [ncard_union_eq (hdisj.mono_right hΔEH) hGF.finite_edgeSet hΔE_fin] at hc1; omega
end Compatible
end BatchedExtension

/-! ### Kruskal's Greedy Algorithm and Minimum-Weight Spanning Forest/Tree on Multigraphs -/

section Kruskal
variable {α : Type u} {β : Type v} {G : Graph α β} {n : ℕ}

/-- Kruskal's greedy edge-selection chain `(F_k^σ)_{0 ≤ k ≤ n}` on `G` along `σ : Fin n ≃ E(G)`. -/
noncomputable def kruskalChain (G : Graph α β) (σ : Fin n ≃ E(G)) : Fin (n + 1) → Finset E(G) := by
  classical
  exact Fin.induction ∅ fun i F ↦
    if (G.restrict (insert (σ i).val (Subtype.val '' (F : Set E(G))))).IsForest then
      insert (σ i) F else F

/-- Definitional recursion formula for `Graph.kruskalChain`. -/
theorem kruskalChain_def (G : Graph α β) [DecidableEq E(G)]
    [DecidablePred fun s : Set β ↦ (G.restrict s).IsForest]
    (σ : Fin n ≃ E(G)) (k : Fin (n + 1)) :
    G.kruskalChain σ k = Fin.induction ∅ (fun i F ↦
      if (G.restrict (insert (σ i).val (Subtype.val '' (F : Set E(G))))).IsForest then
        insert (σ i) F else F) k := by
  rw [kruskalChain]; congr 1; funext i F
  exact ite_congr rfl (fun _ ↦ by ext x; simp) fun _ ↦ rfl

/-- At step `0`, Kruskal's chain starts at `∅`. -/
@[simp, grind =] theorem kruskalChain_zero (G : Graph α β) (σ : Fin n ≃ E(G)) :
    G.kruskalChain σ 0 = ∅ := by classical rw [G.kruskalChain_def]; exact Fin.induction_zero _ _

/-- Stepwise `ite` recursion for `Graph.kruskalChain`. -/
theorem kruskalChain_succ (G : Graph α β) [DecidableEq E(G)]
    [DecidablePred fun s : Set β ↦ (G.restrict s).IsForest] (σ : Fin n ≃ E(G)) (i : Fin n) :
    G.kruskalChain σ i.succ =
      if (G.restrict (insert (σ i).val
          (Subtype.val '' (G.kruskalChain σ i.castSucc : Set E(G))))).IsForest then
        insert (σ i) (G.kruskalChain σ i.castSucc) else G.kruskalChain σ i.castSucc := by
  rw [G.kruskalChain_def, Fin.induction_succ, ← G.kruskalChain_def]

/-- When inserting `(σ i).1` preserves `IsForest`, `kruskalChain` inserts `σ i`. -/
theorem kruskalChain_succ_of_isForest [DecidableEq E(G)] {σ : Fin n ≃ E(G)} {i : Fin n}
    (h : (G.restrict (insert (σ i).val
      (Subtype.val '' (G.kruskalChain σ i.castSucc : Set E(G))))).IsForest) :
    G.kruskalChain σ i.succ = insert (σ i) (G.kruskalChain σ i.castSucc) := by
  classical rw [G.kruskalChain_succ, ite_eq_left h]

/-- When inserting `(σ i).1` creates a cycle or loop, `kruskalChain` skips `σ i`. -/
theorem kruskalChain_succ_of_not_isForest {σ : Fin n ≃ E(G)} {i : Fin n}
    (h : ¬ (G.restrict (insert (σ i).val
      (Subtype.val '' (G.kruskalChain σ i.castSucc : Set E(G))))).IsForest) :
    G.kruskalChain σ i.succ = G.kruskalChain σ i.castSucc := by
  classical rw [G.kruskalChain_succ, ite_eq_right h]

/-- Kruskal's greedy forest edge set `F^σ = F_n^σ` on `G` along `σ : Fin n ≃ E(G)`. -/
noncomputable def kruskalFinset (G : Graph α β) (σ : Fin n ≃ E(G)) : Finset E(G) :=
  G.kruskalChain σ (Fin.last n)

/-- Definitional formula for `Graph.kruskalFinset`. -/
theorem kruskalFinset_def (G : Graph α β) (σ : Fin n ≃ E(G)) :
    G.kruskalFinset σ = G.kruskalChain σ (Fin.last n) := by rw [kruskalFinset]

/-- Stagewise identification of `G.kruskalChain σ` with `greedyChain` on
`G.cycleMatroid.restrictSubtype E(G)`. -/
theorem kruskalChain_eq_greedyChain (G : Graph α β) (σ : Fin n ≃ E(G)) (k : Fin (n + 1)) :
    G.kruskalChain σ k = greedyChain {S : Finset E(G) |
      (G.cycleMatroid.restrictSubtype E(G)).Indep (S : Set E(G))} σ k := by
  classical
  let ℐ : Set (Finset E(G)) := {S | (G.cycleMatroid.restrictSubtype E(G)).Indep (S : Set E(G))}
  change G.kruskalChain σ k = greedyChain ℐ σ k
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    have himg : Subtype.val '' ((insert (σ i) (G.kruskalChain σ i.castSucc) : Finset E(G)) :
        Set E(G)) = insert (σ i).val (Subtype.val '' (G.kruskalChain σ i.castSucc : Set E(G))) := by
      rw [Finset.coe_insert, image_insert_eq]
    have hmem_iff : insert (σ i) (greedyChain ℐ σ i.castSucc) ∈ ℐ ↔
        (G.restrict (insert (σ i).val
          (Subtype.val '' (G.kruskalChain σ i.castSucc : Set E(G))))).IsForest := by
      rw [← ih, Set.mem_ofPred_eq, restrictSubtype_indep_iff, himg, cycleMatroid_indep_iff]
      exact and_iff_right (insert_subset (σ i).property (Subtype.coe_image_subset E(G) _))
    by_cases hF : (G.restrict (insert (σ i).val
        (Subtype.val '' (G.kruskalChain σ i.castSucc : Set E(G))))).IsForest
    · rw [G.kruskalChain_succ_of_isForest hF, greedyChain_succ_of_mem (hmem_iff.mpr hF), ih]
    · rw [G.kruskalChain_succ_of_not_isForest hF,
        greedyChain_succ_of_notMem (mt hmem_iff.mp hF), ih]

/-- Identification of `G.kruskalFinset σ` with `greedyFinset` on
`G.cycleMatroid.restrictSubtype E(G)`. -/
theorem kruskalFinset_eq_greedyFinset (G : Graph α β) (σ : Fin n ≃ E(G)) :
    G.kruskalFinset σ = greedyFinset {S : Finset E(G) |
      (G.cycleMatroid.restrictSubtype E(G)).Indep (S : Set E(G))} σ := by
  rw [kruskalFinset_def, greedyFinset_def, G.kruskalChain_eq_greedyChain]

/-- **Kruskal--Matroid Greedy Bridge**: under `[Fintype E(G)]`, mapping `G.kruskalFinset σ` into `β`
equals `G.cycleMatroid.greedyFinsetOn E(G).toFinset` along the induced enumeration. -/
theorem map_kruskalFinset_eq_greedyFinsetOn (G : Graph α β) [Fintype E(G)] (σ : Fin n ≃ E(G)) :
    (G.kruskalFinset σ).map (Function.Embedding.subtype _) =
      G.cycleMatroid.greedyFinsetOn E(G).toFinset
        (σ.trans (Equiv.subtypeEquivRight fun _ ↦ Set.mem_toFinset.symm)) := by
  classical
  let eEquiv : E(G) ≃ ↥E(G).toFinset := Equiv.subtypeEquivRight fun _ ↦ Set.mem_toFinset.symm
  let ℐ₁ : Set (Finset E(G)) := {S | (G.cycleMatroid.restrictSubtype E(G)).Indep (S : Set E(G))}
  let ℐ₂ : Set (Finset ↥E(G).toFinset) :=
    {S | (G.cycleMatroid.restrictSubtype (E(G).toFinset : Set β)).Indep (S : Set ↥E(G).toFinset)}
  have hstep : ∀ k : Fin (n + 1), (greedyChain ℐ₁ σ k).map (.subtype _) =
      (greedyChain ℐ₂ (σ.trans eEquiv) k).map (.subtype _) := fun k ↦ by
    induction k using Fin.induction with
    | zero => simp
    | succ i ih =>
      have hiff : (insert (σ i) (greedyChain ℐ₁ σ i.castSucc) ∈ ℐ₁) ↔
          (insert ((σ.trans eEquiv) i) (greedyChain ℐ₂ (σ.trans eEquiv) i.castSucc) ∈ ℐ₂) := by
        change (G.cycleMatroid.restrictSubtype E(G)).Indep _ ↔
          (G.cycleMatroid.restrictSubtype (E(G).toFinset : Set β)).Indep _
        simp_rw [restrictSubtype_indep_iff]
        have hS : Subtype.val '' ((insert (σ i) (greedyChain ℐ₁ σ i.castSucc) : Finset E(G)) :
            Set E(G)) = Subtype.val '' ((insert ((σ.trans eEquiv) i)
              (greedyChain ℐ₂ (σ.trans eEquiv) i.castSucc) : Finset ↥E(G).toFinset) :
              Set ↥(E(G).toFinset : Set β)) := by
          ext x; simpa [eEquiv] using or_congr_right (iff_of_eq (congrArg (x ∈ ·) ih))
        rw [hS]
      by_cases hm : insert (σ i) (greedyChain ℐ₁ σ i.castSucc) ∈ ℐ₁
      · rw [greedyChain_succ_of_mem hm, greedyChain_succ_of_mem (hiff.mp hm),
          Finset.map_insert, Finset.map_insert, ih]; rfl
      · rw [greedyChain_succ_of_notMem hm, greedyChain_succ_of_notMem (mt hiff.mpr hm), ih]
  rw [kruskalFinset_eq_greedyFinset, greedyFinsetOn_def, greedyFinset_def, greedyFinset_def]
  exact hstep (Fin.last n)

/-- Every stage `G.kruskalChain σ k` restricts `G` to a forest. -/
theorem isForest_restrict_kruskalChain (G : Graph α β) (σ : Fin n ≃ E(G)) (k : Fin (n + 1)) :
    (G.restrict (Subtype.val '' (G.kruskalChain σ k : Set E(G)))).IsForest := by
  rw [kruskalChain_eq_greedyChain]
  exact (cycleMatroid_indep_iff.mp (restrictSubtype_indep_iff.mp
    ((G.cycleMatroid.restrictSubtype E(G)).indep_greedyChain σ k))).2

/-- `σ i` does not belong to `G.kruskalChain σ i.castSucc`. -/
theorem notMem_kruskalChain_castSucc (G : Graph α β) (σ : Fin n ≃ E(G)) (i : Fin n) :
    σ i ∉ G.kruskalChain σ i.castSucc := by
  rw [kruskalChain_eq_greedyChain]
  exact fun h ↦ notMem_chainPrefix_castSucc σ i (greedyChain_subset_chainPrefix _ σ i.castSucc h)

private theorem coe_notMem_image_kruskalChain_castSucc (G : Graph α β) (σ : Fin n ≃ E(G))
    (i : Fin n) : (σ i).val ∉ Subtype.val '' (G.kruskalChain σ i.castSucc : Set E(G)) := by
  rintro ⟨x, hx, hval⟩
  exact G.notMem_kruskalChain_castSucc σ i (Subtype.ext hval ▸ Finset.mem_coe.mp hx)

/-- `σ i` belongs to `G.kruskalChain σ i.succ` iff inserting `(σ i).1` preserves `IsForest`. -/
@[simp] theorem mem_kruskalChain_succ_iff_isForest (G : Graph α β) (σ : Fin n ≃ E(G))
    (i : Fin n) : σ i ∈ G.kruskalChain σ i.succ ↔
      (G.restrict (insert (σ i).val
        (Subtype.val '' (G.kruskalChain σ i.castSucc : Set E(G))))).IsForest := by
  classical
  by_cases hF : (G.restrict (insert (σ i).val
      (Subtype.val '' (G.kruskalChain σ i.castSucc : Set E(G))))).IsForest
  · rw [G.kruskalChain_succ_of_isForest hF]; exact ⟨fun _ ↦ hF, fun _ ↦ Finset.mem_insert_self _ _⟩
  · rw [G.kruskalChain_succ_of_not_isForest hF]
    exact ⟨fun hm ↦ (G.notMem_kruskalChain_castSucc σ i hm).elim, fun h ↦ (hF h).elim⟩

/-- **Kruskal Safe-Edge Step Criterion**: for `(σ i).1` linking `u` and `w` in `G`, `σ i` belongs
to `G.kruskalChain σ i.succ` iff `u` and `w` are not mutually reachable in stage `i`. -/
theorem mem_kruskalChain_succ_iff_not_reachable (G : Graph α β) (σ : Fin n ≃ E(G)) (i : Fin n)
    {u w : α} (he : G.IsLink (σ i).val u w) :
    σ i ∈ G.kruskalChain σ i.succ ↔
      ¬ (G.restrict (Subtype.val '' (G.kruskalChain σ i.castSucc : Set E(G)))).Reachable u w := by
  rw [mem_kruskalChain_succ_iff_isForest,
    (G.isForest_restrict_kruskalChain σ i.castSucc).isForest_restrict_insert_iff_not_reachable
      he (G.coe_notMem_image_kruskalChain_castSucc σ i)]

/-- When `u` and `w` linked by `(σ i).1` are not reachable in stage `i`, Kruskal inserts `σ i`. -/
theorem kruskalChain_succ_of_not_reachable [DecidableEq E(G)] {σ : Fin n ≃ E(G)} {i : Fin n}
    {u w : α} (he : G.IsLink (σ i).val u w)
    (hnr : ¬ (G.restrict (Subtype.val '' (G.kruskalChain σ i.castSucc : Set E(G)))).Reachable u w) :
    G.kruskalChain σ i.succ = insert (σ i) (G.kruskalChain σ i.castSucc) :=
  G.kruskalChain_succ_of_isForest
    (((G.isForest_restrict_kruskalChain σ i.castSucc).isForest_restrict_insert_iff_not_reachable
      he (G.coe_notMem_image_kruskalChain_castSucc σ i)).mpr hnr)

/-- When `u` and `w` linked by `(σ i).1` are reachable in stage `i`, Kruskal skips `σ i`. -/
theorem kruskalChain_succ_of_reachable {σ : Fin n ≃ E(G)} {i : Fin n} {u w : α}
    (he : G.IsLink (σ i).val u w)
    (hr : (G.restrict (Subtype.val '' (G.kruskalChain σ i.castSucc : Set E(G)))).Reachable u w) :
    G.kruskalChain σ i.succ = G.kruskalChain σ i.castSucc :=
  G.kruskalChain_succ_of_not_isForest
    (not_isForest_restrict_insert_of_reachable he
      (G.coe_notMem_image_kruskalChain_castSucc σ i) hr)

/-- Kruskal unconditionally rejects any self-loop `(σ i).1`. -/
theorem kruskalChain_succ_of_isLoopAt {σ : Fin n ≃ E(G)} {i : Fin n} {x : α}
    (hl : G.IsLoopAt (σ i).val x) : G.kruskalChain σ i.succ = G.kruskalChain σ i.castSucc :=
  G.kruskalChain_succ_of_not_isForest (not_isForest_restrict_insert_of_isLoopAt hl)

/-- The edge set selected by `G.kruskalFinset σ` is a base of `G.cycleMatroid`. -/
theorem isBase_cycleMatroid_kruskalFinset (G : Graph α β) (σ : Fin n ≃ E(G)) :
    G.cycleMatroid.IsBase (Subtype.val '' (G.kruskalFinset σ : Set E(G))) := by
  rw [G.kruskalFinset_eq_greedyFinset]
  let S : Set β := Subtype.val '' (greedyFinset {A : Finset E(G) |
    (G.cycleMatroid.restrictSubtype E(G)).Indep (A : Set E(G))} σ : Set E(G))
  have hB : G.cycleMatroid.IsBasis' S E(G) := restrictSubtype_isBase_iff.mp
    ((G.cycleMatroid.restrictSubtype E(G)).isBase_greedyFinset σ)
  rwa [isBasis'_iff_isBasis_inter_ground, ← G.cycleMatroid_ground, inter_self,
    isBasis_ground_iff] at hB

/-- Restricting `G` to `G.kruskalFinset σ` produces a spanning forest of `G`. -/
theorem isSpanningForest_restrict_kruskalFinset (G : Graph α β) (σ : Fin n ≃ E(G)) :
    (G.restrict (Subtype.val '' (G.kruskalFinset σ : Set E(G)))).IsSpanningForest G :=
  (G.cycleMatroid_isBase_iff.mp (G.isBase_cycleMatroid_kruskalFinset σ)).2

/-- On a connected multigraph `G`, `G.kruskalFinset σ` produces a spanning tree of `G`. -/
theorem Connected.isSpanningTree_restrict_kruskalFinset (hG : G.Connected) (σ : Fin n ≃ E(G)) :
    (G.restrict (Subtype.val '' (G.kruskalFinset σ : Set E(G)))).IsSpanningTree G :=
  (hG.cycleMatroid_isBase_iff.mp (G.isBase_cycleMatroid_kruskalFinset σ)).2

section Optimality
variable {K : Type*} [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
private theorem isBase_restrictSubtype_of_isSpanningForest {B : Finset E(G)}
    (hB : (G.restrict (Subtype.val '' (B : Set E(G)))).IsSpanningForest G) :
    (G.cycleMatroid.restrictSubtype E(G)).IsBase (B : Set E(G)) := by
  let S : Set β := Subtype.val '' (B : Set E(G))
  have hBase : G.cycleMatroid.IsBase S :=
    G.cycleMatroid_isBase_iff.mpr ⟨Subtype.coe_image_subset E(G) _, hB⟩
  rw [restrictSubtype_isBase_iff]; change G.cycleMatroid.IsBasis' S E(G)
  rwa [isBasis'_iff_isBasis_inter_ground, ← G.cycleMatroid_ground, inter_self, isBasis_ground_iff]

/-- **Kruskal's Minimum-Weight Spanning Forest Theorem**: nondecreasing `w ∘ σ` minimizes
`∑ e ∈ B, w e.1` over all spanning-forest edge sets `B : Finset E(G)`. -/
theorem sum_kruskalFinset_le_sum_of_isSpanningForest {w : β → K} {σ : Fin n ≃ E(G)}
    (hwσ : Monotone (fun i : Fin n ↦ w (σ i).val)) {B : Finset E(G)}
    (hB : (G.restrict (Subtype.val '' (B : Set E(G)))).IsSpanningForest G) :
    ∑ e ∈ G.kruskalFinset σ, w e.val ≤ ∑ e ∈ B, w e.val :=
  G.kruskalFinset_eq_greedyFinset σ ▸
    (G.cycleMatroid.restrictSubtype E(G)).sum_greedyFinset_le_sum_of_isBase
      (c := fun e : E(G) ↦ w e.val) hwσ (isBase_restrictSubtype_of_isSpanningForest hB)

/-- **Kruskal's Minimum-Weight Spanning Tree Theorem** on a connected multigraph `G`. -/
theorem Connected.sum_kruskalFinset_le_sum_of_isSpanningTree (_hG : G.Connected) {w : β → K}
    {σ : Fin n ≃ E(G)} (hwσ : Monotone (fun i : Fin n ↦ w (σ i).val)) {T : Finset E(G)}
    (hT : (G.restrict (Subtype.val '' (T : Set E(G)))).IsSpanningTree G) :
    ∑ e ∈ G.kruskalFinset σ, w e.val ≤ ∑ e ∈ T, w e.val :=
  G.sum_kruskalFinset_le_sum_of_isSpanningForest hwσ hT.isSpanningForest

/-- **Kruskal's Maximum-Weight Spanning Forest Theorem** for nonincreasing `w ∘ σ`. -/
theorem sum_le_sum_kruskalFinset_of_isSpanningForest {w : β → K} {σ : Fin n ≃ E(G)}
    (hwσ : Antitone (fun i : Fin n ↦ w (σ i).val)) {B : Finset E(G)}
    (hB : (G.restrict (Subtype.val '' (B : Set E(G)))).IsSpanningForest G) :
    ∑ e ∈ B, w e.val ≤ ∑ e ∈ G.kruskalFinset σ, w e.val :=
  G.kruskalFinset_eq_greedyFinset σ ▸
    (G.cycleMatroid.restrictSubtype E(G)).sum_le_sum_greedyFinset_of_isBase
      (w := fun e : E(G) ↦ w e.val) hwσ (isBase_restrictSubtype_of_isSpanningForest hB)

/-- **Kruskal's Nonnegative-Weight Forest Optimality** for `0 ≤ w` on `E(G)` and nonincreasing
`w ∘ σ`. -/
theorem sum_le_sum_kruskalFinset_of_isForest {w : β → K} (hw : ∀ e ∈ E(G), 0 ≤ w e)
    {σ : Fin n ≃ E(G)} (hwσ : Antitone (fun i : Fin n ↦ w (σ i).val)) {A : Finset E(G)}
    (hA : (G.restrict (Subtype.val '' (A : Set E(G)))).IsForest) :
    ∑ e ∈ A, w e.val ≤ ∑ e ∈ G.kruskalFinset σ, w e.val :=
  G.kruskalFinset_eq_greedyFinset σ ▸
    (G.cycleMatroid.restrictSubtype E(G)).sum_le_sum_greedyFinset_of_indep
      (w := fun e : E(G) ↦ w e.val) (fun e ↦ hw e.val e.property) hwσ
      (restrictSubtype_indep_iff.mpr
        (cycleMatroid_indep_iff.mpr ⟨Subtype.coe_image_subset E(G) _, hA⟩))
end Optimality

/-- Stagewise equivalence between `Graph.scanSafeEdges` on the `k`-th prefix of
`List.ofFn (fun i : Fin n ↦ (σ i).1)` and `G.kruskalChain σ k`. -/
theorem scanSafeEdges_empty_take_ofFn_eq_image_kruskalChain (G : Graph α β) (σ : Fin n ≃ E(G))
    (k : Fin (n + 1)) :
    G.scanSafeEdges ∅ ((List.ofFn (fun i : Fin n ↦ (σ i).val)).take k.val) =
      Subtype.val '' (G.kruskalChain σ k : Set E(G)) := by
  classical
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    let L := List.ofFn (fun j : Fin n ↦ (σ j).val)
    have hi_len : i.val < L.length := by simp [L]
    have htake : L.take i.succ.val = L.take i.castSucc.val ++ [(σ i).val] := by
      rw [Fin.val_succ, List.take_add_one, List.getElem?_eq_getElem hi_len, Option.toList_some]
      simp [L, Fin.val_castSucc]
    change G.scanSafeEdges ∅ (L.take i.succ.val) = _
    rw [htake, G.scanSafeEdges_append, ih, scanSafeEdges_cons, scanSafeEdges_nil]
    by_cases hF : (G.restrict (insert (σ i).val
        (Subtype.val '' (G.kruskalChain σ i.castSucc : Set E(G))))).IsForest
    · rw [ite_eq_left ⟨(σ i).property, hF⟩, G.kruskalChain_succ_of_isForest hF, Finset.coe_insert,
        image_insert_eq]
    · rw [ite_eq_right (fun h ↦ hF h.2), G.kruskalChain_succ_of_not_isForest hF]

/-- **Sequential Safe-Edge Scan Equivalence**: scanning `List.ofFn (fun i : Fin n ↦ (σ i).1)` from
`∅` produces `Subtype.val '' ↑(G.kruskalFinset σ)`. -/
theorem scanSafeEdges_empty_ofFn_eq_image_kruskalFinset (G : Graph α β) (σ : Fin n ≃ E(G)) :
    G.scanSafeEdges ∅ (List.ofFn (fun i : Fin n ↦ (σ i).val)) =
      Subtype.val '' (G.kruskalFinset σ : Set E(G)) := by
  have h := G.scanSafeEdges_empty_take_ofFn_eq_image_kruskalChain σ (Fin.last n)
  rwa [Fin.val_last, List.take_of_length_le (by simp), ← kruskalFinset_def] at h
end Kruskal

/-! ### Concrete Multigraph Witnesses on `Fin 3` and `Fin 4` -/

section Witnesses
private theorem not_reachable_restrict_of_cut {α β : Type*} {G : Graph α β} {B : Set β}
    {S : Set α} {u v : α} (hu : u ∈ S) (hv : v ∉ S)
    (hcut : ∀ e ∈ B, ∀ x ∈ S, ∀ y, G.IsLink e x y → y ∈ S) :
    ¬ (G.restrict B).Reachable u v := fun hr ↦ by
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr
  have hmem : ∀ {a b : α}, (G.restrict B).Walk a b → a ∈ S → b ∈ S := fun w ha ↦ by
    induction w with
    | nil => exact ha
    | cons e he _ ih => exact ih (hcut e he.1 _ ha _ he.2)
  exact hv (hmem p hu)

private theorem isConnectedComponentOf_of_connected_of_isClosedSubgraph {α β : Type*}
    {K F : Graph α β} (hK : K.Connected) (hcl : K ≤c F) : K.IsConnectedComponentOf F :=
  isConnectedComponentOf_iff.mpr ⟨hcl, hK.nonempty,
    fun _ hLF hLne hLK ↦ hK.ext_of_isClosedSubgraph (hLF.anti_right hLK hcl.le) hLne⟩

/-- Canonical order-preserving enumeration `Fin m ≃ E(G)` when `E(G) = Set.univ`. -/
@[expose] def finUnivEdgeEquiv {α : Type*} {m : ℕ} (G : Graph α (Fin m)) (hE : E(G) = Set.univ) :
    Fin m ≃ E(G) := ⟨fun i ↦ ⟨i, hE ▸ mem_univ i⟩, fun e ↦ e.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Concrete `4`-edge multigraph on `Fin 3` with edge labels `Fin 4`: edge `0` is a self-loop at
`0`, edges `1` and `2` are parallel edges between `0` and `1`, and edge `3` links `1` and `2`. -/
@[expose, simps] def kruskalLoopParallelGraph : Graph (Fin 3) (Fin 4) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := match e with
    | 0 => x = 0 ∧ y = 0 | 1 | 2 => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
    | 3 => (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
  isLink_symm e _ := ⟨by fin_cases e <;> decide⟩
  eq_or_eq_of_isLink_of_isLink e := by fin_cases e <;> decide
  edge_mem_iff_exists_isLink e := by fin_cases e <;> decide
  left_mem_of_isLink _ _ _ _ := mem_univ _

/-- Monotone edge weights `(0, 2, 3, 4)` on `kruskalLoopParallelGraph`. -/
@[expose] def kruskalLoopParallelWeight : Fin 4 → ℝ | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 4

/-- **Multigraph Loop & Parallel-Edge Rejection Witness on `Fin 3`**: Kruskal rejects loop `0` and
heavier parallel edge `2`, finding the minimum spanning tree `{1, 3}` of weight `6 < 7`. -/
theorem kruskalLoopParallelGraph_kruskal_mst :
    let G := kruskalLoopParallelGraph; let σ : Fin 4 ≃ E(G) := finUnivEdgeEquiv G rfl
    let w := kruskalLoopParallelWeight; let T_sub : Finset E(G) := {σ 2, σ 3}
    G.Connected ∧ G.IsLoopAt 0 0 ∧ G.IsLink 1 0 1 ∧ G.IsLink 2 0 1 ∧
      Monotone (fun i : Fin 4 ↦ w (σ i).val) ∧
      G.kruskalChain σ 1 = ∅ ∧ G.kruskalChain σ 2 = {σ 1} ∧ G.kruskalChain σ 3 = {σ 1} ∧
      G.kruskalFinset σ = {σ 1, σ 3} ∧
      (G.restrict (Subtype.val '' (G.kruskalFinset σ : Set E(G)))).IsSpanningTree G ∧
      (G.restrict (Subtype.val '' (T_sub : Set E(G)))).IsSpanningTree G ∧
      ∑ e ∈ G.kruskalFinset σ, w e.val = 6 ∧ ∑ e ∈ T_sub, w e.val = 7 ∧
      ∀ T : Finset E(G), (G.restrict (Subtype.val '' (T : Set E(G)))).IsSpanningTree G →
        ∑ e ∈ G.kruskalFinset σ, w e.val ≤ ∑ e ∈ T, w e.val := by
  dsimp only
  let G := kruskalLoopParallelGraph; let σ : Fin 4 ≃ E(G) := finUnivEdgeEquiv G rfl
  let w := kruskalLoopParallelWeight; let T_sub : Finset E(G) := {σ 2, σ 3}
  have hloop0 : G.IsLoopAt 0 0 := by simp [G, ← isLink_self_iff]
  have hlink1 : G.IsLink 1 0 1 := by simp [G]
  have hlink2 : G.IsLink 2 0 1 := by simp [G]
  have hlink3 : G.IsLink 3 1 2 := by simp [G]
  have hmono : Monotone (fun i : Fin 4 ↦ w (σ i).val) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [w, kruskalLoopParallelWeight, σ, finUnivEdgeEquiv] <;>
      norm_num
  have hc1 : G.kruskalChain σ 1 = ∅ :=
    (G.kruskalChain_succ_of_isLoopAt (i := 0) hloop0).trans (G.kruskalChain_zero σ)
  have hnr1 : ¬ (G.restrict (Subtype.val '' (G.kruskalChain σ (1 : Fin 4).castSucc :
      Set E(G)))).Reachable 0 1 := by
    change ¬ (G.restrict (Subtype.val '' (G.kruskalChain σ 1 : Set E(G)))).Reachable 0 1
    rw [hc1, Finset.coe_empty, image_empty]
    exact not_reachable_restrict_of_cut (S := {0}) rfl (by decide) fun _ h ↦ h.elim
  have hc2 : G.kruskalChain σ 2 = {σ 1} := by
    simpa [hc1] using G.kruskalChain_succ_of_not_reachable (i := 1) hlink1 hnr1
  have hr2 : (G.restrict (Subtype.val '' (G.kruskalChain σ (2 : Fin 4).castSucc :
      Set E(G)))).Reachable 0 1 := by
    change (G.restrict (Subtype.val '' (G.kruskalChain σ 2 : Set E(G)))).Reachable 0 1
    rw [hc2]; exact IsLink.reachable (e := 1) ⟨by simp [σ, finUnivEdgeEquiv], hlink1⟩
  have hc3 : G.kruskalChain σ 3 = {σ 1} :=
    (G.kruskalChain_succ_of_reachable (i := 2) hlink2 hr2).trans hc2
  have hnr3 : ¬ (G.restrict (Subtype.val '' (G.kruskalChain σ (3 : Fin 4).castSucc :
      Set E(G)))).Reachable 1 2 := by
    change ¬ (G.restrict (Subtype.val '' (G.kruskalChain σ 3 : Set E(G)))).Reachable 1 2; rw [hc3]
    refine not_reachable_restrict_of_cut (S := {0, 1}) (by simp) (by decide) fun e he _ _ _ hxy ↦ ?_
    obtain rfl : e = 1 := by simpa [σ, finUnivEdgeEquiv] using he
    rcases hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  have hfin : G.kruskalFinset σ = {σ 1, σ 3} := by
    rw [kruskalFinset_def]
    have h := G.kruskalChain_succ_of_not_reachable (i := 3) hlink3 hnr3
    change G.kruskalChain σ (Fin.last 4) = insert (σ 3) (G.kruskalChain σ 3) at h
    rw [h, hc3]; ext x; simp [or_comm]
  have hST_sub : (G.restrict (Subtype.val '' (T_sub : Set E(G)))).IsSpanningTree G := by
    rw [isSpanningTree_def]; refine ⟨G.restrict_isSpanningSubgraph _,
      isTree_iff_connected_and_ncard_vertexSet_eq.mpr ⟨?_, ?_⟩⟩
    · refine connected_iff_forall_reachable.mpr ⟨⟨0, trivial⟩, fun x y _ _ ↦ ?_⟩
      have h2' : (G.restrict (Subtype.val '' (T_sub : Set E(G)))).IsLink 2 0 1 :=
        ⟨by simp [T_sub, σ, finUnivEdgeEquiv], hlink2⟩
      have h3' : (G.restrict (Subtype.val '' (T_sub : Set E(G)))).IsLink 3 1 2 :=
        ⟨by simp [T_sub, σ, finUnivEdgeEquiv], hlink3⟩
      have hr0 : ∀ z : Fin 3, (G.restrict (Subtype.val '' (T_sub : Set E(G)))).Reachable 0 z :=
        fun z ↦ by fin_cases z; exacts [Reachable.refl trivial, h2'.reachable,
          h2'.reachable.trans h3'.reachable]
      exact (hr0 x).symm.trans (hr0 y)
    · have hV : V(G.restrict (Subtype.val '' (T_sub : Set E(G)))).ncard = 3 := by
        rw [vertexSet_restrict]; change (Set.univ : Set (Fin 3)).ncard = 3; simp
      have hE : E(G.restrict (Subtype.val '' (T_sub : Set E(G)))).ncard = 2 := by
        rw [edgeSet_restrict, inter_eq_right.mpr (Subtype.coe_image_subset E(G) _),
          ncard_image_of_injective _ Subtype.val_injective, ncard_coe_finset]
        exact Finset.card_pair (show σ 2 ≠ σ 3 by decide)
      omega
  have hsum_opt : ∑ e ∈ G.kruskalFinset σ, w e.val = 6 := by
    rw [hfin, Finset.sum_pair (show σ 1 ≠ σ 3 by decide)]
    simp [w, kruskalLoopParallelWeight, σ, finUnivEdgeEquiv]; norm_num
  have hsum_sub : ∑ e ∈ T_sub, w e.val = 7 := by
    rw [Finset.sum_pair (show σ 2 ≠ σ 3 by decide)]
    simp [w, kruskalLoopParallelWeight, σ, finUnivEdgeEquiv]; norm_num
  exact ⟨hST_sub.connected, hloop0, hlink1, hlink2, hmono, hc1, hc2, hc3, hfin,
    hST_sub.connected.isSpanningTree_restrict_kruskalFinset σ, hST_sub, hsum_opt, hsum_sub,
    fun _ hT ↦ hST_sub.connected.sum_kruskalFinset_le_sum_of_isSpanningTree hmono hT⟩

/-- Concrete `4`-cycle multigraph on `Fin 4`: edges `0, 1, 2, 3` link `0-1`, `2-3`, `1-2`, `0-3`. -/
@[expose, simps] def kruskalFourCycleGraph : Graph (Fin 4) (Fin 4) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := match e with
    | 0 => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) | 1 => (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)
    | 2 => (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) | 3 => (x = 0 ∧ y = 3) ∨ (x = 3 ∧ y = 0)
  isLink_symm e _ := ⟨by fin_cases e <;> decide⟩
  eq_or_eq_of_isLink_of_isLink e := by fin_cases e <;> decide
  edge_mem_iff_exists_isLink e := by fin_cases e <;> decide
  left_mem_of_isLink _ _ _ _ := mem_univ _

/-- Monotone edge weights `(1, 2, 3, 4)` on `kruskalFourCycleGraph`. -/
@[expose] def kruskalFourCycleWeight (e : Fin 4) : ℝ := (e.val + 1 : ℝ)

private theorem banana_isConnectedComponentOf_restrict {G : Graph (Fin 4) (Fin 4)} {B : Set (Fin 4)}
    (hV : V(G) = Set.univ) {u v e₀ : Fin 4} (huv : u ≠ v) (he₀ : e₀ ∈ B) (hlink : G.IsLink e₀ u v)
    (hcl : ∀ f ∈ B, f ≠ e₀ → ∀ y, ¬ G.IsLink f u y ∧ ¬ G.IsLink f v y) :
    (Graph.banana u v ({e₀} : Set (Fin 4))).IsConnectedComponentOf (G.restrict B) := by
  refine isConnectedComponentOf_of_connected_of_isClosedSubgraph
    (isTree_banana_singleton huv e₀).connected
    (IsClosedSubgraph.mk' ⟨hV ▸ subset_univ _, fun e x y hxy ↦ ?_⟩ fun e x ⟨y, heB, hxyG⟩ hx ↦ ?_)
  · rw [banana_isLink, mem_singleton_iff] at hxy
    rcases hxy with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> [exact ⟨he₀, hlink⟩; exact ⟨he₀, hlink.symm⟩]
  · by_cases hfe : e = e₀
    · simp [hfe]
    · rw [vertexSet_banana, mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> [exact ((hcl e heB hfe y).1 hxyG).elim;
        exact ((hcl e heB hfe y).2 hxyG).elim]

/-- **Disconnected Intermediate-Step Witness on `Fin 4`**: at step `2`, `kruskalChain` forms `2`
non-singleton connected components `{0, 1}` and `{2, 3}` before merging into an MST at step `3`. -/
theorem kruskalFourCycleGraph_disconnected_step_and_mst :
    let G := kruskalFourCycleGraph; let σ : Fin 4 ≃ E(G) := finUnivEdgeEquiv G rfl
    let w := kruskalFourCycleWeight
    let F₂ := G.restrict (Subtype.val '' (G.kruskalChain σ 2 : Set E(G)))
    let F₃ := G.restrict (Subtype.val '' (G.kruskalChain σ 3 : Set E(G)))
    Monotone (fun i : Fin 4 ↦ w (σ i).val) ∧ G.kruskalChain σ 2 = {σ 0, σ 1} ∧
      ¬ F₂.Connected ∧ F₂.componentCount = 2 ∧
      (Graph.banana (0 : Fin 4) 1 ({0} : Set (Fin 4))).IsConnectedComponentOf F₂ ∧
      (Graph.banana (2 : Fin 4) 3 ({1} : Set (Fin 4))).IsConnectedComponentOf F₂ ∧
      F₃.IsSpanningTree G ∧ G.kruskalFinset σ = {σ 0, σ 1, σ 2} ∧
      ∑ e ∈ G.kruskalFinset σ, w e.val = 6 ∧
      ∀ T : Finset E(G), (G.restrict (Subtype.val '' (T : Set E(G)))).IsSpanningTree G →
        ∑ e ∈ G.kruskalFinset σ, w e.val ≤ ∑ e ∈ T, w e.val := by
  dsimp only
  let G := kruskalFourCycleGraph; let σ : Fin 4 ≃ E(G) := finUnivEdgeEquiv G rfl
  let w := kruskalFourCycleWeight
  have hlink0 : G.IsLink 0 0 1 := by simp [G]
  have hlink1 : G.IsLink 1 2 3 := by simp [G]
  have hlink2 : G.IsLink 2 1 2 := by simp [G]
  have hlink3 : G.IsLink 3 0 3 := by simp [G]
  have hmono : Monotone (fun i : Fin 4 ↦ w (σ i).val) := fun i j hij ↦ by
    dsimp only [w, kruskalFourCycleWeight, σ, finUnivEdgeEquiv]
    gcongr; exact Fin.le_iff_val_le_val.mp hij
  have hnr0 : ¬ (G.restrict (Subtype.val '' (G.kruskalChain σ (0 : Fin 4).castSucc :
      Set E(G)))).Reachable 0 1 := by
    change ¬ (G.restrict (Subtype.val '' (G.kruskalChain σ 0 : Set E(G)))).Reachable 0 1
    rw [G.kruskalChain_zero σ, Finset.coe_empty, image_empty]
    exact not_reachable_restrict_of_cut (S := {0}) rfl (by decide) fun _ h ↦ h.elim
  have hc1 : G.kruskalChain σ 1 = {σ 0} := by
    simpa [G.kruskalChain_zero σ] using G.kruskalChain_succ_of_not_reachable (i := 0) hlink0 hnr0
  have hnr1 : ¬ (G.restrict (Subtype.val '' (G.kruskalChain σ (1 : Fin 4).castSucc :
      Set E(G)))).Reachable 2 3 := by
    change ¬ (G.restrict (Subtype.val '' (G.kruskalChain σ 1 : Set E(G)))).Reachable 2 3; rw [hc1]
    refine not_reachable_restrict_of_cut (S := {2}) rfl (by decide) fun e he _ hx _ hxy ↦ ?_
    obtain rfl : e = 0 := by simpa [σ, finUnivEdgeEquiv] using he
    subst hx; simp [G] at hxy
  have hc2 : G.kruskalChain σ 2 = {σ 0, σ 1} := by
    have h := G.kruskalChain_succ_of_not_reachable (i := 1) hlink1 hnr1
    change G.kruskalChain σ 2 = insert (σ 1) (G.kruskalChain σ 1) at h
    rw [h, hc1]; ext x; simp [or_comm]
  let F₂ := G.restrict (Subtype.val '' (G.kruskalChain σ 2 : Set E(G)))
  have hF₂_img : Subtype.val '' (G.kruskalChain σ 2 : Set E(G)) = ({0, 1} : Set (Fin 4)) := by
    rw [hc2]; ext e; simp [σ, finUnivEdgeEquiv]
  have hF₂_comp : F₂.componentCount = 2 := by
    have hident : V(F₂).ncard = E(F₂).ncard + F₂.componentCount :=
      (G.isForest_restrict_kruskalChain σ 2).ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
    have hV : V(F₂).ncard = 4 := by change (Set.univ : Set (Fin 4)).ncard = 4; simp
    have hE : E(F₂).ncard = 2 := by
      change (Set.univ ∩ Subtype.val '' (G.kruskalChain σ 2 : Set E(G))).ncard = 2
      rw [hF₂_img, univ_inter, ncard_pair (by decide)]
    omega
  have hF₂_nconn : ¬ F₂.Connected := fun hc ↦ by have := componentCount_eq_one_iff.mpr hc; omega
  have hC₁ : (Graph.banana (0 : Fin 4) 1 ({0} : Set (Fin 4))).IsConnectedComponentOf F₂ :=
    banana_isConnectedComponentOf_restrict rfl (by decide) (by rw [hF₂_img]; simp) hlink0
      fun f hf hne _ ↦ by
        rw [hF₂_img, mem_insert_iff, mem_singleton_iff] at hf
        obtain rfl : f = 1 := hf.resolve_left hne; simp [G]
  have hC₂ : (Graph.banana (2 : Fin 4) 3 ({1} : Set (Fin 4))).IsConnectedComponentOf F₂ :=
    banana_isConnectedComponentOf_restrict rfl (by decide) (by rw [hF₂_img]; simp) hlink1
      fun f hf hne _ ↦ by
        rw [hF₂_img, mem_insert_iff, mem_singleton_iff] at hf
        obtain rfl : f = 0 := hf.resolve_right hne; simp [G]
  have hnr2 : ¬ F₂.Reachable 1 2 := fun hr ↦ by
    have h2mem := hC₁.isClosedSubgraph.mem_vertexSet_of_reachable (by simp : (1 : Fin 4) ∈ _) hr
    simp at h2mem
  have hc3 : G.kruskalChain σ 3 = {σ 0, σ 1, σ 2} := by
    have h := G.kruskalChain_succ_of_not_reachable (i := 2) hlink2 hnr2
    change G.kruskalChain σ 3 = insert (σ 2) (G.kruskalChain σ 2) at h
    rw [h, hc2]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  let F₃ := G.restrict (Subtype.val '' (G.kruskalChain σ 3 : Set E(G)))
  have hF₃_ST : F₃.IsSpanningTree G := by
    rw [isSpanningTree_def]; refine ⟨G.restrict_isSpanningSubgraph _,
      isTree_iff_isForest_and_ncard_vertexSet_eq.mpr ⟨G.isForest_restrict_kruskalChain σ 3, ?_⟩⟩
    have hV : V(F₃).ncard = 4 := by change (Set.univ : Set (Fin 4)).ncard = 4; simp
    have hE : E(F₃).ncard = 3 := by
      rw [edgeSet_restrict, inter_eq_right.mpr (Subtype.coe_image_subset E(G) _),
        ncard_image_of_injective _ Subtype.val_injective, ncard_coe_finset, hc3]; decide
    omega
  have hr3 : F₃.Reachable 0 3 := hF₃_ST.isTree.connected.reachable trivial trivial
  have hfin : G.kruskalFinset σ = {σ 0, σ 1, σ 2} :=
    (G.kruskalChain_succ_of_reachable (i := 3) hlink3 hr3).trans hc3
  have hsum : ∑ e ∈ G.kruskalFinset σ, w e.val = 6 := by
    rw [hfin, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp [w, kruskalFourCycleWeight, σ, finUnivEdgeEquiv]; norm_num
  exact ⟨hmono, hc2, hF₂_nconn, hF₂_comp, hC₁, hC₂, hF₃_ST, hfin, hsum,
    fun _ hT ↦ hF₃_ST.connected.sum_kruskalFinset_le_sum_of_isSpanningTree hmono hT⟩
end Witnesses
end Graph
