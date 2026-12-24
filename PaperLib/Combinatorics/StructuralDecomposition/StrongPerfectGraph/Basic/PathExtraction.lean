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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar

/-!
# Extracting a path from a connected set

A path in this development is an induced path. Connectivity only gives a walk, so finding a path
between two vertices of a connected set takes a short argument: take a shortest walk inside the set.
This file proves that a connected set contains a path between any two of its vertices, and that an
anticonnected set contains an antipath. It is used in many proofs.

## Main results

* `exists_isPathFrom_of_connected`: a path in a connected set
* `exists_isAntipathFrom_of_anticonnected`: an antipath in an anticonnected set
* `exists_antipath_through`: an antipath with interior in a given set
* `exists_antipath_interior_in`: the case where the ends lie outside the set

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### Chains -/

/-- A chain from `u` to `v` inside `S`: a list of vertices of `S` beginning at `u`,
ending at `v`, whose consecutive entries are adjacent. Unlike a path it may repeat
vertices and may have chords. -/
private structure IsChainFrom (G : SimpleGraph V) (S : Set V) (p : List V) (u v : V) : Prop where
  head?_eq : p.head? = some u
  getLast?_eq : p.getLast? = some v
  mem_S : ∀ z ∈ p, z ∈ S
  isChain : List.IsChain G.Adj p

private theorem chain_length_pos {S : Set V} {p : List V} {u v : V}
    (h : IsChainFrom G S p u v) : 0 < p.length := by
  rcases p with _ | ⟨a, l⟩
  · have := h.head?_eq
    simp at this
  · simp

private theorem chain_getElem_last {S : Set V} {p : List V} {u v : V}
    (h : IsChainFrom G S p u v) : p[p.length - 1]'(by have := chain_length_pos h; omega) = v := by
  have h2 := h.getLast?_eq
  rw [List.getLast?_eq_getElem?,
    List.getElem?_eq_getElem (by have := chain_length_pos h; omega)] at h2
  exact Option.some_inj.mp h2

/-- The support list of a walk of `G|S` is a chain of `G` inside `S`. -/
private theorem exists_chain_of_connected {S : Set V} (hS : ConnectedSet G S) {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) : ∃ p : List V, IsChainFrom G S p u v := by
  obtain ⟨w⟩ := hS ⟨u, hu⟩ ⟨v, hv⟩
  have hh : w.support.head? = some (⟨u, hu⟩ : ↥S) := by
    rw [List.head?_eq_some_head w.support_ne_nil]
    congr 1
    exact w.head_support
  have hl : w.support.getLast? = some (⟨v, hv⟩ : ↥S) := by
    rw [List.getLast?_eq_some_getLast w.support_ne_nil]
    congr 1
    exact w.getLast_support
  refine ⟨w.support.map Subtype.val, ?_, ?_, ?_, ?_⟩
  · rw [List.head?_map, hh]; rfl
  · rw [List.getLast?_map, hl]; rfl
  · intro z hz
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hz
    exact a.property
  · exact (List.isChain_map _).2 w.isChain_adj_support

/-- Truncating a chain at a position that already carries the last vertex. -/
private theorem chain_take {S : Set V} {p : List V} {u v : V} (h : IsChainFrom G S p u v)
    {i : ℕ} (hi : i < p.length) (hiv : (p[i]'hi) = v) :
    IsChainFrom G S (p.take (i + 1)) u v ∧ (p.take (i + 1)).length = i + 1 := by
  refine ⟨⟨?_, ?_, ?_, h.isChain.take _⟩, by rw [List.length_take]; omega⟩
  · rw [List.head?_take, ite_eq_right (by omega)]
    exact h.head?_eq
  · rw [List.getLast?_take, ite_eq_right (by omega)]
    simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem hi, hiv, Option.some_or]
  · exact fun z hz => h.mem_S z (List.take_subset _ _ hz)

/-- Splicing a chain: if positions `i` and `k` with `i + 1 < k` carry adjacent vertices,
the block strictly between them can be cut out, giving a strictly shorter chain. -/
private theorem chain_splice {S : Set V} {p : List V} {u v : V} (h : IsChainFrom G S p u v)
    {i k : ℕ} (hik : i + 1 < k) (hk : k < p.length)
    (hadj : G.Adj (p[i]'(by omega)) (p[k]'hk)) :
    IsChainFrom G S (p.take (i + 1) ++ p.drop k) u v ∧
      (p.take (i + 1) ++ p.drop k).length < p.length := by
  have hip : i < p.length := by omega
  have hqlen : (p.take (i + 1) ++ p.drop k).length = (i + 1) + (p.length - k) := by
    rw [List.length_append, List.length_take, List.length_drop]
    omega
  refine ⟨⟨?_, ?_, ?_, ?_⟩, by omega⟩
  · rw [List.head?_append, List.head?_take, ite_eq_right (by omega), h.head?_eq]
    rfl
  · rw [List.getLast?_append, List.getLast?_drop, ite_eq_right (by omega), h.getLast?_eq]
    rfl
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact h.mem_S z (List.take_subset _ _ hz)
    · exact h.mem_S z (List.drop_subset _ _ hz)
  · refine List.IsChain.append (h.isChain.take _) (h.isChain.drop _) ?_
    intro x hx y hy
    rw [List.getLast?_take, ite_eq_right (by omega)] at hx
    simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem hip, Option.some_or,
      Option.mem_some_iff] at hx
    rw [List.head?_drop, List.getElem?_eq_getElem hk, Option.mem_some_iff] at hy
    rw [← hx, ← hy]
    exact hadj

/-! ### The extraction theorem -/

/-- If `S` is connected and `u, v ∈ S`, then there is a path from `u` to `v` with all vertices in
`S`. -/
theorem exists_isPathFrom_of_connected {S : Set V} (hS : ConnectedSet G S) {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) :
    ∃ p : List V, IsPathFrom G p u v ∧ ∀ z ∈ p, z ∈ S := by
  classical
  have hex : ∃ n : ℕ, ∃ p : List V, IsChainFrom G S p u v ∧ p.length = n := by
    obtain ⟨p, hp⟩ := exists_chain_of_connected hS hu hv
    exact ⟨p.length, p, hp, rfl⟩
  obtain ⟨p, hp, hplen⟩ := Nat.find_spec hex
  have hmin : ∀ q : List V, IsChainFrom G S q u v → p.length ≤ q.length := by
    intro q hq
    rw [hplen]
    exact Nat.find_min' hex ⟨q, hq, rfl⟩
  have hpos : 0 < p.length := chain_length_pos hp
  have hlastv : p[p.length - 1]'(by omega) = v := chain_getElem_last hp
  -- no chord: positions at distance `≥ 2` carry nonadjacent vertices
  have hchord : ∀ (i j : ℕ) (hi : i < p.length) (hj : j < p.length), i + 1 < j →
      ¬ G.Adj (p[i]'hi) (p[j]'hj) := by
    intro i j hi hj hij hadj
    obtain ⟨hsp, hlt⟩ := chain_splice hp hij hj hadj
    exact absurd (hmin _ hsp) (by omega)
  -- no repetition
  have hnodup : p.Nodup := by
    refine List.pairwise_iff_getElem.mpr ?_
    intro i j hi hj hij heq
    by_cases hjl : j + 1 = p.length
    · have hiv : (p[i]'hi) = v := by
        rw [heq]
        have hjj : j = p.length - 1 := by omega
        subst hjj
        exact hlastv
      obtain ⟨hct, hctlen⟩ := chain_take hp hi hiv
      have := hmin _ hct
      omega
    · have hj1 : j + 1 < p.length := by omega
      have hadj : G.Adj (p[i]'hi) (p[j + 1]'hj1) := by
        rw [heq]
        exact hp.isChain.getElem j hj1
      obtain ⟨hsp, hlt⟩ := chain_splice hp (by omega : i + 1 < j + 1) hj1 hadj
      exact absurd (hmin _ hsp) (by omega)
  refine ⟨p, ⟨⟨?_, hnodup, ?_⟩, hp.head?_eq, hp.getLast?_eq⟩, hp.mem_S⟩
  · intro hnil
    rw [hnil] at hpos
    simp at hpos
  · intro i j hi hj
    constructor
    · intro hadj
      by_contra hcon
      push Not at hcon
      obtain ⟨h1, h2⟩ := hcon
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact hchord i j hi hj (by omega) hadj
      · subst heq
        exact G.irrefl hadj
      · exact hchord j i hj hi (by omega) hadj.symm
    · rintro (rfl | rfl)
      · exact hp.isChain.getElem i hj
      · exact (hp.isChain.getElem j hi).symm

/-! ### The `Gᶜ` forms -/

/-- **Extraction of an antipath.**  The `Gᶜ` instance of `exists_isPathFrom_of_connected`:
an anticonnected set contains an antipath between any two of its vertices. -/
theorem exists_isAntipathFrom_of_anticonnected {S : Set V} (hS : AnticonnectedSet G S) {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) :
    ∃ p : List V, IsAntipathFrom G p u v ∧ ∀ z ∈ p, z ∈ S :=
  exists_isPathFrom_of_connected (G := Gᶜ) hS hu hv

/-- If `X ∪ {u} ∪ {v}` is connected, then there is a path from `u` to `v` with interior in `X`. -/
private theorem exists_path_interior_in_of_connectedSet_union {G : SimpleGraph V} {X : Set V}
    {u v : V} (h : ConnectedSet G ((X ∪ {u}) ∪ {v})) :
    ∃ q : List V, IsPathFrom G q u v ∧ ∀ z ∈ interior q, z ∈ X := by
  obtain ⟨q, hq, hqmem⟩ := exists_isPathFrom_of_connected h (Or.inl (Or.inr rfl)) (Or.inr rfl)
  refine ⟨q, hq, fun z hz => ?_⟩
  obtain ⟨hzq, hzu, hzv⟩ := (mem_interior_iff_of_pathFrom hq).mp hz
  rcases hqmem z hzq with (h | h) | h
  · exact h
  · exact absurd h hzu
  · exact absurd h hzv

/-- If `X` is anticonnected and `u` and `v` each have a nonneighbour in `X`, then there is an
antipath from `u` to `v` with interior in `X`. Here `u` and `v` may lie in `X`. -/
theorem exists_antipath_through {X : Set V} (hX : AnticonnectedSet G X) {u v : V}
    (hu : ∃ x ∈ X, ¬ G.Adj u x) (hv : ∃ x ∈ X, ¬ G.Adj v x) :
    ∃ q : List V, IsAntipathFrom G q u v ∧ ∀ z ∈ interior q, z ∈ X := by
  obtain ⟨a, haX, hua⟩ := hu
  obtain ⟨b, hbX, hvb⟩ := hv
  exact exists_path_interior_in_of_connectedSet_union (G := Gᶜ)
    (anticonnectedSet_union_singleton (anticonnectedSet_union_singleton hX fun h => hua (h a haX))
      fun h => hvb (h b (Or.inl hbX)))

/-- If `X` is anticonnected and `u, v ∉ X` each have a nonneighbour in `X`, then there is an
antipath from `u` to `v` with interior in `X`. -/
theorem exists_antipath_interior_in {X : Set V} (hX : AnticonnectedSet G X) {u v : V}
    (huX : u ∉ X) (hvX : v ∉ X)
    (hu : ∃ x ∈ X, ¬ G.Adj u x) (hv : ∃ x ∈ X, ¬ G.Adj v x) :
    ∃ q : List V, IsAntipathFrom G q u v ∧ ∀ z ∈ interior q, z ∈ X := by
  obtain ⟨a, haX, hua⟩ := hu
  obtain ⟨b, hbX, hvb⟩ := hv
  have h1 : ConnectedSet Gᶜ (X ∪ {u}) :=
    connectedSet_union_singleton hX
      ⟨a, haX, ⟨fun h => huX (h ▸ haX), hua⟩⟩
  have h2 : ConnectedSet Gᶜ ((X ∪ {u}) ∪ {v}) :=
    connectedSet_union_singleton h1
      ⟨b, Or.inl hbX, ⟨fun h => hvX (h ▸ hbX), hvb⟩⟩
  exact exists_path_interior_in_of_connectedSet_union h2

/-! ### The converse bookkeeping: the vertex set of a path is connected -/

/-- A path's consecutive entries are adjacent. -/
theorem isChain_of_isPathList {p : List V} (h : IsPathList G p) : List.IsChain G.Adj p := by
  refine List.isChain_iff_getElem.mpr ?_
  intro i hi
  exact (h.adj_iff (i := i) (j := i + 1) (by omega) hi).mpr (Or.inl rfl)

/-- The vertex set of any list with adjacent consecutive entries is connected. -/
theorem connectedSet_setOf_mem_of_isChain {p : List V} (h : List.IsChain G.Adj p) :
    ConnectedSet G {z : V | z ∈ p} := by
  intro a b
  obtain ⟨i, hi, hia⟩ := List.getElem_of_mem a.property
  obtain ⟨j, hj, hjb⟩ := List.getElem_of_mem b.property
  have hpos : 0 < p.length := by omega
  have key : ∀ (k : ℕ) (hk : k < p.length),
      (G.induce {z : V | z ∈ p}).Reachable
        ⟨p[0]'hpos, List.getElem_mem hpos⟩ ⟨p[k]'hk, List.getElem_mem hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; exact SimpleGraph.Reachable.refl _
    | succ m ih =>
        intro hk
        have hm : m < p.length := by omega
        exact (ih hm).trans (SimpleGraph.Adj.reachable (h.getElem m hk))
  have ha : a = ⟨p[i]'hi, List.getElem_mem hi⟩ := Subtype.ext hia.symm
  have hb : b = ⟨p[j]'hj, List.getElem_mem hj⟩ := Subtype.ext hjb.symm
  rw [ha, hb]
  exact (key i hi).symm.trans (key j hj)

/-- The vertex set of a path is connected. -/
theorem connectedSet_setOf_mem_of_isPathList {p : List V} (h : IsPathList G p) :
    ConnectedSet G {z : V | z ∈ p} :=
  connectedSet_setOf_mem_of_isChain (isChain_of_isPathList h)

/-- The vertex set of an antipath is anticonnected. -/
theorem anticonnectedSet_setOf_mem_of_isAntipathList {p : List V} (h : IsAntipathList G p) :
    AnticonnectedSet G {z : V | z ∈ p} :=
  connectedSet_setOf_mem_of_isPathList (G := Gᶜ) h

/-- The interior of a path is a connected set of vertices. -/
theorem connectedSet_interior {V : Type*} {G : SimpleGraph V} {p : List V}
    (hp : IsPathList G p) : ConnectedSet G {x : V | x ∈ interior p} := by
  by_cases h3 : 3 ≤ p.length
  · exact
        connectedSet_setOf_mem_of_isPathList
      (isPathFrom_interior hp h3).1
  · have hnil : interior p = [] := by
      have hl := length_interior p
      exact List.eq_nil_of_length_eq_zero (by omega)
    intro a b
    rw [hnil] at a
    exact absurd a.property (by simp)

/-- A vertex anticomplete to a connected set containing two distinct vertices lies outside it. -/
theorem notMem_of_connected_anticomplete_pair {V : Type*} {G : SimpleGraph V}
    {A : Set V} {a b v : V} (hAconn : ConnectedSet G A)
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (hvanti : VertexAnticomplete G v A) : v ∉ A := by
  classical
  intro hvA
  obtain ⟨c, hc, hcv⟩ : ∃ c ∈ A, c ≠ v :=
    if hva : v = a then ⟨b, hb, by simpa [hva] using hab.symm⟩
    else ⟨a, ha, fun h => hva h.symm⟩
  obtain ⟨L, hL, hLmem⟩ := exists_isPathFrom_of_connected hAconn hvA hc
  have hLpos : 0 < L.length := path_length_pos hL.1
  have hL2 : 2 ≤ L.length := by
    by_contra hlt
    obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp (by omega : L.length = 1)
    exact hcv ((Option.some_injective _ hL.2.2).symm.trans (Option.some_injective _ hL.2.1))
  have hadj := path_adj_succ hL.1 (i := 0) (by omega)
  rw [getElem_zero_of_head? hL.2.1 hLpos] at hadj
  exact hvanti _ (hLmem _ (List.getElem_mem (by omega))) hadj

end PaperLib.PerfectGraph
