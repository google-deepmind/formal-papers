/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.InducedMap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import Mathlib.Tactic.TypeStar

/-!
# Isolating the vertices outside a set

An induced subgraph on a set `W` has a new vertex type. This file keeps the vertex type instead and
removes every edge with an end outside `W`. The result is `(G.induce W).spanningCoe`. The file shows
that holes, antiholes, paths and anticonnected sets inside `W` are the same in this graph and in
`G`, and that an isolated vertex lies on no hole and no antihole. So this graph is Berge if `G` is.

## Main results

* `isBerge_spanningCoe_induce`: the restriction of a Berge graph is Berge
* `isPathFrom_iff_of_subset`, `isAntipathFrom_iff_of_subset`: paths and antipaths
* `anticonnectedSet_spanningCoe_induce`: anticonnected sets

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

variable {G : SimpleGraph V} {W X : Set V} {x y : V} {c q : List V}

/-- Two vertices are adjacent in `(G.induce W).spanningCoe` exactly when they are adjacent in `G`
and both lie in `W`. -/
theorem spanningCoe_induce_adj :
    (G.induce W).spanningCoe.Adj x y ↔ G.Adj x y ∧ x ∈ W ∧ y ∈ W := by
  rw [SimpleGraph.map_adj]
  exact ⟨fun ⟨⟨_, ha⟩, ⟨_, hb⟩, h, hx, hy⟩ => hx ▸ hy ▸ ⟨h, ha, hb⟩,
    fun ⟨h, hx, hy⟩ => ⟨⟨x, hx⟩, ⟨y, hy⟩, h, rfl, rfl⟩⟩

/-- Inside `W`, the restriction has exactly the edges of `G`. -/
private theorem adj_of_mem (hx : x ∈ W) (hy : y ∈ W) :
    (G.induce W).spanningCoe.Adj x y ↔ G.Adj x y := by
  simp [hx, hy]

/-- Inside `W`, the complement of the restriction has exactly the non-edges of `G`. -/
private theorem compl_adj_of_mem (hx : x ∈ W) (hy : y ∈ W) :
    (G.induce W).spanningCoeᶜ.Adj x y ↔ Gᶜ.Adj x y := by
  rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj, adj_of_mem hx hy]

/-- A vertex outside `W` is isolated. -/
private theorem not_adj_of_notMem (hx : x ∉ W) : ¬ (G.induce W).spanningCoe.Adj x y :=
  fun h => hx (spanningCoe_induce_adj.mp h).2.1

/-! ### Every hole, and every antihole, stays inside `W` -/

/-- A vertex with no neighbours is not on any hole. -/
theorem IsHoleList.notMem_of_isolated {U : Type*} {K : SimpleGraph U} {l : List U}
    (hl : IsHoleList K l) {z : U} (hz : ∀ u, ¬ K.Adj z u) : z ∉ l := by
  intro hzl
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hzl
  exact hz _ ((hl.adj_iff hi (Nat.mod_lt (i + 1) (by omega))).mpr (Or.inl rfl))

/-- A vertex with no neighbours is not on any hole of the complement, since in the complement it is
adjacent to every other vertex. -/
theorem IsHoleList.notMem_of_isolated_compl {U : Type*} {K : SimpleGraph U} {l : List U}
    (hl : IsHoleList Kᶜ l) {z : U} (hz : ∀ u, ¬ K.Adj z u) : z ∉ l := by
  intro hzl
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hzl
  have h4 := hl.four_le_length
  -- the vertex two steps further, or two steps back, is not adjacent to `l[i]` on the hole
  obtain ⟨j, hj, hij⟩ : ∃ j, ∃ _ : j < l.length, j = i + 2 ∨ i = j + 2 := by
    by_cases h : i + 2 < l.length
    exacts [⟨i + 2, h, Or.inl rfl⟩, ⟨i - 2, by omega, by omega⟩]
  have := (hl.adj_getElem_iff hi hj).mp ⟨mt hl.nodup.getElem_inj_iff.mp (by omega), hz _⟩
  omega

/-- A hole of `(G.induce W).spanningCoe` has all its vertices in `W`, since a vertex outside `W` has
no neighbours in this graph. -/
private theorem mem_of_mem_hole (hc : IsHoleList (G.induce W).spanningCoe c) : ∀ z ∈ c, z ∈ W :=
  fun _ hz => by_contra fun hzW =>
    hc.notMem_of_isolated (fun _ => not_adj_of_notMem hzW) hz

/-- An antihole of `(G.induce W).spanningCoe` has all its vertices in `W`, since a vertex outside
`W` is adjacent to every other vertex in the complement. -/
private theorem mem_of_mem_compl_hole (hc : IsHoleList (G.induce W).spanningCoeᶜ c) :
    ∀ z ∈ c, z ∈ W := fun _ hz => by_contra fun hzW =>
  hc.notMem_of_isolated_compl (fun _ => not_adj_of_notMem hzW) hz

/-! ### Transfer of holes, antiholes, paths and Berge-ness -/

/-- A hole of the restriction is a hole of `G`. -/
private theorem isHoleList_of_restrict (hc : IsHoleList (G.induce W).spanningCoe c) :
    IsHoleList G c :=
  have hmem := mem_of_mem_hole hc
  (isHoleList_congr fun x hx y hy => adj_of_mem (hmem x hx) (hmem y hy)).mp hc

/-- An antihole of the restriction is an antihole of `G`. -/
private theorem isHoleList_compl_of_restrict (hc : IsHoleList (G.induce W).spanningCoeᶜ c) :
    IsHoleList Gᶜ c :=
  have hmem := mem_of_mem_compl_hole hc
  (isHoleList_congr fun x hx y hy => compl_adj_of_mem (hmem x hx) (hmem y hy)).mp hc

/-- The restriction of a Berge graph is Berge. -/
theorem isBerge_spanningCoe_induce (hG : IsBerge G) : IsBerge (G.induce W).spanningCoe :=
  .of_forall_isHoleList (fun _ hc => hG.even_of_isHoleList (isHoleList_of_restrict hc))
    fun _ hc => hG.even_of_isHoleList_compl (isHoleList_compl_of_restrict hc)

/-- A path of the restriction with at least two vertices lies inside `W`. -/
theorem IsPathList.mem_of_restrict (hq : IsPathList (G.induce W).spanningCoe q)
    (hlen : 2 ≤ q.length) : ∀ z ∈ q, z ∈ W := by
  intro z hz
  obtain ⟨w, -, hw⟩ := hq.exists_adj_mem hlen hz
  exact (spanningCoe_induce_adj.mp hw).2.1

/-- A list inside `W` is a path of the restriction exactly when it is a path of `G`. -/
private theorem isPathList_iff_of_subset (h : ∀ z ∈ q, z ∈ W) :
    IsPathList (G.induce W).spanningCoe q ↔ IsPathList G q :=
  isPathList_congr fun x hx y hy => adj_of_mem (h x hx) (h y hy)

/-- A list inside `W` is a path from `u` to `v` in the restriction exactly when it is one in `G`. -/
theorem isPathFrom_iff_of_subset (h : ∀ z ∈ q, z ∈ W) {u v : V} :
    IsPathFrom (G.induce W).spanningCoe q u v ↔ IsPathFrom G q u v := by
  rw [isPathFrom_iff, isPathFrom_iff, isPathList_iff_of_subset h]

/-- A list inside `W` is an antipath of the restriction exactly when it is one of `G`. -/
private theorem isPathList_compl_iff_of_subset (h : ∀ z ∈ q, z ∈ W) :
    IsPathList (G.induce W).spanningCoeᶜ q ↔ IsPathList Gᶜ q :=
  isPathList_congr fun x hx y hy => compl_adj_of_mem (h x hx) (h y hy)

/-- A list inside `W` is an antipath from `u` to `v` in the restriction exactly when it is one in
`G`. -/
theorem isAntipathFrom_iff_of_subset (h : ∀ z ∈ q, z ∈ W) {u v : V} :
    IsAntipathFrom (G.induce W).spanningCoe q u v ↔ IsAntipathFrom G q u v := by
  rw [IsAntipathFrom, IsAntipathFrom, isPathFrom_iff, isPathFrom_iff,
    isPathList_compl_iff_of_subset h]

/-- For `X ⊆ W`, the set `X` is anticonnected in `(G.induce W).spanningCoe` exactly when it is
anticonnected in `G`. -/
theorem anticonnectedSet_spanningCoe_induce (hXW : X ⊆ W) :
    AnticonnectedSet (G.induce W).spanningCoe X ↔ AnticonnectedSet G X :=
  connectedSet_congr fun _ hx _ hy => compl_adj_of_mem (hXW hx) (hXW hy)

end PaperLib.PerfectGraph
