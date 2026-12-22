/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Network.ApproxMinCut
public import PaperLib.Combinatorics.Network.EdmondsArborescence

import Mathlib.Tactic.FinCases

/-!
# Rooted Edge Connectivity, List-Indexed Multigraphs, and Bidirected Duality

This module defines global rooted edge connectivity `rootedEdgeConnectivity` on finite nontrivial
arrow families, connects it to Edmonds' Disjoint Arborescences Theorem via `cutInDegree`, packages
explicit ordered arc lists on `Fin n` as parallel- and loop-preserving arrow families (`ListArcIdx`,
`listArcFinset`), and establishes the bidirected cut identity and rooted-global minimum-cut duality
for undirected multigraph edge lists. All declarations are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Combinatorics.Network.rootedEdgeConnectivity`: minimum `cutInDegree E X` over all
  nonempty `r`-avoiding vertex subsets `X`.
* `PaperLib.Combinatorics.Network.ListArcIdx`, `PaperLib.Combinatorics.Network.listArcEmb`,
  `PaperLib.Combinatorics.Network.listArcFinset`: list-indexed arrow family and canonical arrow
  finset preserving parallel arcs and self-loops.
* `PaperLib.Combinatorics.Network.bidirectEdges`,
  `PaperLib.Combinatorics.Network.undirectedListCutSize`: bidirected arc-list expansion and
  undirected cut-size function on `Fin n`.

## Main results

* `PaperLib.Combinatorics.Network.nonempty_filter_nonempty_and_notMem`,
  `PaperLib.Combinatorics.Network.rootedEdgeConnectivity_le_cutInDegree`,
  `PaperLib.Combinatorics.Network.exists_cutInDegree_eq_rootedEdgeConnectivity`,
  `PaperLib.Combinatorics.Network.rootedEdgeConnectivity_le_card`: basic bounds and attainment for
  rooted edge connectivity.
* `le_rootedEdgeConnectivity_iff_exists_disjoint_isRootedArborescence`:
  Edmonds' Disjoint Arborescences Theorem in rooted-connectivity form.
* `PaperLib.Combinatorics.Network.card_listArcFinset`,
  `PaperLib.Combinatorics.Network.mem_listArcFinset`,
  `PaperLib.Combinatorics.Network.cutInDegree_listArcFinset`: cardinality, membership, and cut
  in-degree formula for list-indexed arrow finsets.
* `PaperLib.Combinatorics.Network.cutInDegree_bidirectEdges_eq_undirectedListCutSize`,
  `PaperLib.Combinatorics.Network.rootedEdgeConnectivity_bidirectEdges_eq_globalMinimumValue`:
  bidirected cut identity and rooted-global connectivity duality.

## References

* J. Edmonds, *Edge-disjoint branchings*, in *Combinatorial Algorithms* (R. Rustin, ed.),
  Algorithmics Press, New York, 1973, pp. 91–96.
* L. Lovász, *On two minimax theorems in graph*, *J. Combin. Theory Ser. B* **21** (1976),
  no. 2, 96–103. DOI: `10.1016/0095-8956(76)90049-6`.
* B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*, 5th ed.,
  Algorithms and Combinatorics, Vol. 21, Springer, Berlin, 2012.
  DOI: `10.1007/978-3-642-24488-9`.
-/

public section

namespace PaperLib.Combinatorics.Network

open Finset Function TauCeti TauCeti.ArrowSubgraph

/-! ### 1. Rooted Edge Connectivity and Edmonds' Disjoint Arborescences Theorem -/

section RootedEdgeConnectivity

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/-- Nonemptiness of the family of nonempty `r`-avoiding subsets on a nontrivial finite `V`. -/
theorem nonempty_filter_nonempty_and_notMem (r : V) :
    (((Finset.univ : Finset (Finset V)).filter fun X ↦ X.Nonempty ∧ r ∉ X)).Nonempty :=
  let ⟨v, hv⟩ := exists_ne r
  ⟨Finset.univ.erase r, mem_filter.mpr
    ⟨mem_univ _, ⟨v, mem_erase.mpr ⟨hv, mem_univ v⟩⟩, notMem_erase r _⟩⟩

/-- The rooted edge connectivity `λ_E(r)` of `E` from root `r`: the minimum of `cutInDegree E X`
over all nonempty subsets `X : Finset V` with `r ∉ X`. -/
@[expose] def rootedEdgeConnectivity (E : Finset (Σ u v, Q u v)) (r : V) : ℕ :=
  ((Finset.univ : Finset (Finset V)).filter fun X ↦ X.Nonempty ∧ r ∉ X).inf'
    (nonempty_filter_nonempty_and_notMem r) (cutInDegree E)

/-- `rootedEdgeConnectivity E r` bounds `cutInDegree E X` below for nonempty `r`-avoiding `X`. -/
theorem rootedEdgeConnectivity_le_cutInDegree (E : Finset (Σ u v, Q u v)) {r : V} {X : Finset V}
    (hX : X.Nonempty) (hr : r ∉ X) : rootedEdgeConnectivity E r ≤ cutInDegree E X :=
  inf'_le (cutInDegree E) (mem_filter.mpr ⟨mem_univ X, hX, hr⟩)

/-- Some nonempty subset `X` avoiding `r` attains `cutInDegree E X = rootedEdgeConnectivity E r`. -/
theorem exists_cutInDegree_eq_rootedEdgeConnectivity (E : Finset (Σ u v, Q u v)) (r : V) :
    ∃ X : Finset V, X.Nonempty ∧ r ∉ X ∧ cutInDegree E X = rootedEdgeConnectivity E r := by
  obtain ⟨X, hX, hEq⟩ :=
    exists_mem_eq_inf' (nonempty_filter_nonempty_and_notMem (V := V) r) (cutInDegree E)
  obtain ⟨_, hne, hr⟩ := mem_filter.mp hX
  exact ⟨X, hne, hr, hEq.symm⟩

/-- `rootedEdgeConnectivity E r` never exceeds the total arrow count `E.card`. -/
theorem rootedEdgeConnectivity_le_card (E : Finset (Σ u v, Q u v)) (r : V) :
    rootedEdgeConnectivity E r ≤ E.card := by
  obtain ⟨v, hv⟩ := exists_ne r
  exact (rootedEdgeConnectivity_le_cutInDegree E ⟨v, mem_erase.mpr ⟨hv, mem_univ v⟩⟩
    (notMem_erase r _)).trans (card_le_card (cutInArcs_subset E _))

/-- **Edmonds' Disjoint Arborescences Theorem in rooted-connectivity form.** `k ≤ λ_E(r)` iff `E`
contains `k` pairwise arrow-disjoint spanning arborescences rooted at `r`. -/
theorem le_rootedEdgeConnectivity_iff_exists_disjoint_isRootedArborescence
    (E : Finset (Σ u v, Q u v)) (r : V) (k : ℕ) :
    k ≤ rootedEdgeConnectivity E r ↔
      ∃ B : Fin k → Finset (Σ u v, Q u v),
        (∀ i, B i ⊆ E) ∧ (∀ i, IsRootedArborescence r (B i)) ∧ Pairwise (Disjoint on B) := by
  rw [exists_disjoint_isRootedArborescence_iff_forall_le_cutInDegree]
  dsimp only [rootedEdgeConnectivity]
  rw [le_inf'_iff]
  exact ⟨fun h X hX hr ↦ h X (mem_filter.mpr ⟨mem_univ X, hX, hr⟩),
    fun h X hX ↦ let ⟨_, hne, hr⟩ := mem_filter.mp hX; h X hne hr⟩

end RootedEdgeConnectivity

/-! ### 2. List-Indexed Directed Multigraph Arrow Families -/

section ListIndexedMultigraph

/-- Arrow-index family for an ordered arc list `arcs` on `Fin n`, retaining parallel/loop indices.
-/
abbrev ListArcIdx (n : ℕ) (arcs : List (Fin n × Fin n)) (u v : Fin n) : Type :=
  { j : Fin arcs.length // arcs[j] = (u, v) }

/-- Canonical embedding sending each list position `j : Fin arcs.length` to its indexed arrow. -/
@[expose] def listArcEmb (n : ℕ) (arcs : List (Fin n × Fin n)) :
    Fin arcs.length ↪ Σ u v, ListArcIdx n arcs u v where
  toFun j := ⟨(arcs[j]).1, (arcs[j]).2, ⟨j, Prod.mk.eta⟩⟩
  inj' _ _ h := congrArg (fun a : Σ u v, ListArcIdx n arcs u v ↦ a.2.2.val) h

/-- First endpoint (tail) projection of `listArcEmb`. -/
@[simp] theorem listArcEmb_apply_fst (n : ℕ) (arcs : List (Fin n × Fin n)) (j : Fin arcs.length) :
    (listArcEmb n arcs j).1 = (arcs[j]).1 := rfl

/-- Second endpoint (head) projection of `listArcEmb`. -/
@[simp] theorem listArcEmb_apply_snd (n : ℕ) (arcs : List (Fin n × Fin n)) (j : Fin arcs.length) :
    (listArcEmb n arcs j).2.1 = (arcs[j]).2 := rfl

/-- Index projection of `listArcEmb`. -/
@[simp] theorem listArcEmb_apply_idx (n : ℕ) (arcs : List (Fin n × Fin n)) (j : Fin arcs.length) :
    (listArcEmb n arcs j).2.2.val = j := rfl

/-- The finite set of all `arcs.length` list-indexed arrows of `arcs`. -/
@[expose] def listArcFinset (n : ℕ) (arcs : List (Fin n × Fin n)) :
    Finset (Σ u v, ListArcIdx n arcs u v) :=
  (Finset.univ : Finset (Fin arcs.length)).map (listArcEmb n arcs)

/-- `listArcFinset n arcs` has cardinality `arcs.length`. -/
@[simp, grind =] theorem card_listArcFinset (n : ℕ) (arcs : List (Fin n × Fin n)) :
    (listArcFinset n arcs).card = arcs.length := by
  simp [listArcFinset]

/-- Every inhabitant of `Σ u v, ListArcIdx n arcs u v` belongs to `listArcFinset n arcs`. -/
@[simp] theorem mem_listArcFinset (n : ℕ) (arcs : List (Fin n × Fin n))
    (a : Σ u v, ListArcIdx n arcs u v) : a ∈ listArcFinset n arcs := by
  rcases a with ⟨u, v, ⟨j, hj⟩⟩
  rw [listArcFinset, mem_map]
  refine ⟨j, mem_univ j, ?_⟩
  have hu := congrArg Prod.fst hj
  have hv := congrArg Prod.snd hj
  cases hu
  cases hv
  rfl

private theorem card_filter_fin_getElem_eq_length_filter {α : Type*} (p : α → Bool) :
    ∀ l : List α,
      ((Finset.univ : Finset (Fin l.length)).filter fun j ↦ p l[j.val] = true).card =
        (l.filter p).length
  | [] => by simp
  | x :: xs => by
    have ih := card_filter_fin_getElem_eq_length_filter p xs
    rw [Fin.univ_succ, filter_cons]
    cases hx : p x <;> split_ifs with h0
    · exact absurd h0 (by simp [hx])
    · rw [filter_map, card_map]
      simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte, ← ih]
      exact congrArg card (filter_congr fun _ _ ↦ Iff.rfl)
    · rw [card_cons, filter_map, card_map]
      simp only [List.filter_cons, hx, ↓reduceIte, List.length_cons, ← ih]
      exact congrArg (· + 1) (congrArg card (filter_congr fun _ _ ↦ Iff.rfl))
    · exact absurd (by simp [hx]) h0

/-- Cut in-degree of `listArcFinset n arcs` on `S` equals the filtered arc-list length. -/
theorem cutInDegree_listArcFinset (n : ℕ) (arcs : List (Fin n × Fin n)) (S : Finset (Fin n)) :
    cutInDegree (listArcFinset n arcs) S =
      (arcs.filter fun e ↦ decide (e.1 ∉ S ∧ e.2 ∈ S)).length := by
  rw [cutInDegree_def, cutInArcs_def]
  dsimp only [listArcFinset]
  rw [filter_map, card_map,
    ← card_filter_fin_getElem_eq_length_filter
      (fun e : Fin n × Fin n ↦ decide (e.1 ∉ S ∧ e.2 ∈ S)) arcs]
  congr 1

end ListIndexedMultigraph

/-! ### 3. Undirected Multigraph Bidirection and Global Minimum Cut Duality -/

section BidirectedDuality

/-- Bidirect an undirected multigraph edge list `edges` on `Fin n` into opposing arc pairs. -/
@[expose] def bidirectEdges (n : ℕ) (edges : List (Fin n × Fin n)) : List (Fin n × Fin n) :=
  edges.flatMap fun e ↦ [(e.1, e.2), (e.2, e.1)]

/-- `bidirectEdges n edges` has length `2 * edges.length`. -/
@[simp, grind =] theorem length_bidirectEdges (n : ℕ) (edges : List (Fin n × Fin n)) :
    (bidirectEdges n edges).length = 2 * edges.length := by
  induction edges with
  | nil => rfl
  | cons _ es ih =>
    simp only [bidirectEdges, List.flatMap_cons, List.cons_append, List.nil_append,
      List.length_cons] at ih ⊢
    omega

/-- Undirected multigraph cut size of `S` for an edge list `edges` on `Fin n`. -/
@[expose] def undirectedListCutSize (n : ℕ) (edges : List (Fin n × Fin n))
    (S : Finset (Fin n)) : ℕ :=
  (edges.filter fun e ↦ decide ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))).length

/-- `undirectedListCutSize` is symmetric under vertex-set complementation. -/
@[simp] theorem undirectedListCutSize_compl (n : ℕ) (edges : List (Fin n × Fin n))
    (S : Finset (Fin n)) : undirectedListCutSize n edges Sᶜ = undirectedListCutSize n edges S := by
  dsimp only [undirectedListCutSize]
  congr 2
  funext e
  simp only [mem_compl, not_not, decide_eq_decide]
  tauto

/-- **Bidirected cut identity.** Directed cut in-degree of `bidirectEdges n edges` into `S` equals
`undirectedListCutSize n edges S`. -/
theorem cutInDegree_bidirectEdges_eq_undirectedListCutSize (n : ℕ) (edges : List (Fin n × Fin n))
    (S : Finset (Fin n)) :
    cutInDegree (listArcFinset n (bidirectEdges n edges)) S = undirectedListCutSize n edges S := by
  rw [cutInDegree_listArcFinset]
  dsimp only [undirectedListCutSize, bidirectEdges]
  induction edges with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨u, v⟩
    rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append,
      List.filter_cons, List.filter_cons, List.filter_cons]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
      simp only [hu, hv, not_true_eq_false, not_false_eq_true, and_self, and_false, false_and,
        or_false, false_or, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, ih]

/-- **Rooted--global connectivity duality.** For `2 ≤ n` and any root `r : Fin n`, the rooted edge
connectivity of `bidirectEdges n edges` from `r` equals the undirected global minimum cut value. -/
theorem rootedEdgeConnectivity_bidirectEdges_eq_globalMinimumValue {n : ℕ} (hn : 2 ≤ n)
    (edges : List (Fin n × Fin n)) (r : Fin n) :
    (have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn;
      rootedEdgeConnectivity (listArcFinset n (bidirectEdges n edges)) r =
        globalMinimumValue (undirectedListCutSize n edges)) := by
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS⟩ := exists_isGlobalMinimum (undirectedListCutSize n edges)
    obtain ⟨hScut, hSval⟩ :=
      (isGlobalMinimum_iff_value_eq (undirectedListCutSize n edges)).mp hS
    by_cases hr : r ∈ S
    · refine (rootedEdgeConnectivity_le_cutInDegree _ hScut.compl.1 (by simp [hr])).trans_eq ?_
      rw [cutInDegree_bidirectEdges_eq_undirectedListCutSize, undirectedListCutSize_compl, hSval]
    · refine (rootedEdgeConnectivity_le_cutInDegree _ hScut.1 hr).trans_eq ?_
      rw [cutInDegree_bidirectEdges_eq_undirectedListCutSize, hSval]
  · obtain ⟨X, hXne, hrX, hXeq⟩ :=
      exists_cutInDegree_eq_rootedEdgeConnectivity (listArcFinset n (bidirectEdges n edges)) r
    refine (globalMinimumValue_le (undirectedListCutSize n edges) ⟨hXne, r, hrX⟩).trans_eq ?_
    rw [← cutInDegree_bidirectEdges_eq_undirectedListCutSize, hXeq]

end BidirectedDuality

/-! ### 4. Concrete Boundary Witnesses -/

section Examples

/- Positive witness: for the bidirected triangle `K_3` on `Fin 3`, every root has
`rootedEdgeConnectivity = 2` and `globalMinimumValue = 2`. -/
example (r : Fin 3) :
    rootedEdgeConnectivity (listArcFinset 3 (bidirectEdges 3 [(0, 1), (1, 2), (2, 0)])) r = 2 ∧
      globalMinimumValue (undirectedListCutSize 3 [(0, 1), (1, 2), (2, 0)]) = 2 := by
  have hconn :
      rootedEdgeConnectivity
        (listArcFinset 3 (bidirectEdges 3 [(0, 1), (1, 2), (2, 0)])) r = 2 := by
    fin_cases r <;> decide
  exact ⟨hconn,
    (rootedEdgeConnectivity_bidirectEdges_eq_globalMinimumValue (by decide : 2 ≤ 3)
      [(0, 1), (1, 2), (2, 0)] r).symm.trans hconn⟩

/- Degenerate witness: on `Fin 4` with a directed 3-cycle on `{0, 1, 2}` and isolated vertex `3`,
`rootedEdgeConnectivity` from root `0` equals `0`. -/
example :
    rootedEdgeConnectivity (listArcFinset 4 [(0, 1), (1, 2), (2, 0)]) (0 : Fin 4) = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine (rootedEdgeConnectivity_le_cutInDegree _
    (X := ({3} : Finset (Fin 4))) (singleton_nonempty 3) (by decide)).trans_eq ?_
  rw [cutInDegree_listArcFinset]
  decide

end Examples

end PaperLib.Combinatorics.Network

end
