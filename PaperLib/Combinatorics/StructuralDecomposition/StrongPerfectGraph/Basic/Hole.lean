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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Indices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.TypeStar

/-!
# Basic facts about holes as lists

A hole is stored as the list of its vertices in cyclic order. This file records the facts read off
that encoding: two vertices are adjacent exactly when their positions are cyclically consecutive,
reversing or rotating the list gives the same hole, and a proper part of a hole is a path.

## Main results

* `IsHoleList.adj_getElem_iff`: which vertices of a hole are adjacent
* `IsHoleList.reverse`: reversal gives a hole
* `IsHoleList.rotate`: rotation gives a hole
* `IsHoleList.isPathList_of_infix`: a proper part of a hole is a path
* `IsHoleList.no_triangle`, `IsHoleList.no_four_cycle`: a hole has no triangle, and no four-cycle if
  it has length at least five
* `IsBerge.even_of_isHoleList`, `IsBerge.even_of_isHoleList_compl`: the holes and the antiholes of
  a Berge graph are even
* `IsBerge.of_forall_isHoleList`: a graph is Berge if all its holes and antiholes are even

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### Adjacency along a hole -/

/-- Two vertices of a hole are adjacent exactly when they are consecutive in the list, or when they
are its first and its last vertex. -/
theorem IsHoleList.adj_getElem_iff {c : List V} (h : IsHoleList G c) {i j : ℕ} (hi : i < c.length)
    (hj : j < c.length) :
    G.Adj c[i] c[j] ↔
      j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j = c.length - 1) ∨ (j = 0 ∧ i = c.length - 1) := by
  have h4 := h.four_le_length
  rw [h.adj_iff hi hj, succ_mod_eq hi, succ_mod_eq hj]
  split_ifs <;> omega

/-- Consecutive vertices of a hole are adjacent. -/
theorem IsHoleList.adj_succ {c : List V} (h : IsHoleList G c) {i : ℕ} (hi : i + 1 < c.length) :
    G.Adj (c[i]'(Nat.lt_of_succ_lt hi)) c[i + 1] :=
  (h.adj_getElem_iff _ hi).mpr (Or.inl rfl)

/-- A list of at least four distinct vertices is a hole if, for all positions `i < j`, its `i`-th
and `j`-th vertices are adjacent exactly when they are consecutive or the first and the last one. -/
theorem isHoleList_of_lt {c : List V} (h4 : 4 ≤ c.length) (hnd : c.Nodup)
    (hadj : ∀ (i j : ℕ) (hj : j < c.length) (hij : i < j),
      G.Adj (c[i]'(hij.trans hj)) c[j] ↔ j = i + 1 ∨ (i = 0 ∧ j = c.length - 1)) :
    IsHoleList G c := by
  refine ⟨h4, hnd, fun i j hi hj => ?_⟩
  rw [succ_mod_eq hi, succ_mod_eq hj]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [hadj i j hj h]
    split_ifs <;> omega
  · refine iff_of_false G.irrefl ?_
    split_ifs <;> omega
  · rw [G.adj_comm, hadj j i hi h]
    split_ifs <;> omega

/-! ### The two symmetries of a cyclic order -/

/-- Reversing the vertex list of a hole gives a hole. -/
theorem IsHoleList.reverse {c : List V} (h : IsHoleList G c) : IsHoleList G c.reverse := by
  refine isHoleList_of_lt (by simpa using h.four_le_length) (List.nodup_reverse.mpr h.nodup)
    fun i j hj hij => ?_
  rw [List.length_reverse] at hj
  simp only [List.getElem_reverse, List.length_reverse]
  rw [h.adj_getElem_iff (by omega) (by omega)]
  omega

/-- Rotating the vertex list of a hole gives a hole. So the numbering of a hole may start at any
vertex. -/
theorem IsHoleList.rotate {c : List V} (h : IsHoleList G c) (k : ℕ) :
    IsHoleList G (c.rotate k) := by
  obtain ⟨h4, hnd, hadj⟩ := h
  refine ⟨by simpa using h4, List.nodup_rotate.mpr hnd, ?_⟩
  intro i j hi hj
  have hi' : i < c.length := by simpa using hi
  have hj' : j < c.length := by simpa using hj
  have hpos : 0 < c.length := by omega
  have hA : ((j + k) % c.length = (i + k + 1) % c.length) ↔ (j = (i + 1) % c.length) := by
    rw [← Nat.ModEq, Nat.add_right_comm, Nat.ModEq.add_iff_right rfl, Nat.ModEq,
      Nat.mod_eq_of_lt hj']
  have hB : ((i + k) % c.length = (j + k + 1) % c.length) ↔ (i = (j + 1) % c.length) := by
    rw [← Nat.ModEq, Nat.add_right_comm, Nat.ModEq.add_iff_right rfl, Nat.ModEq,
      Nat.mod_eq_of_lt hi']
  simp only [List.getElem_rotate, List.length_rotate]
  rw [hadj (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos)]
  simp only [Nat.mod_add_mod]
  rw [hA, hB]

/-- Exchanging two parts of the vertex list of a hole gives a hole. -/
theorem IsHoleList.append_comm {l l' : List V} (h : IsHoleList G (l ++ l')) :
    IsHoleList G (l' ++ l) := by
  simpa [List.rotate_append_length_eq] using h.rotate l.length

/-- Three vertices of a hole are never pairwise adjacent. -/
theorem IsHoleList.no_triangle {C : List V} (hC : IsHoleList G C) {x y z : V} (hx : x ∈ C)
    (hy : y ∈ C) (hz : z ∈ C) (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) : False := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
  have h4 := hC.four_le_length
  have := (hC.adj_getElem_iff hi hj).mp hxy
  have := (hC.adj_getElem_iff hj hk).mp hyz
  have := (hC.adj_getElem_iff hi hk).mp hxz
  omega

/-- A hole of length at least five contains no four-cycle. -/
theorem IsHoleList.no_four_cycle {C : List V} (hC : IsHoleList G C) (hlen : 5 ≤ C.length)
    {a b c d : V} (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C) (hac : a ≠ c) (hbd : b ≠ d)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d a) : False := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hd
  have d1 : i ≠ k := fun e => hac (hC.nodup.getElem_inj_iff.mpr e)
  have d2 : j ≠ l := fun e => hbd (hC.nodup.getElem_inj_iff.mpr e)
  have c1 := (hC.adj_getElem_iff hi hj).mp h1
  have c2 := (hC.adj_getElem_iff hj hk).mp h2
  have c3 := (hC.adj_getElem_iff hk hl).mp h3
  have c4 := (hC.adj_getElem_iff hl hi).mp h4
  omega

/-! ### Parts of a hole are paths -/

/-- A nonempty contiguous part of a hole that is not the whole list is a path. -/
theorem IsHoleList.isPathList_of_infix {c l : List V} (hc : IsHoleList G c) (hl : l <:+: c)
    (hne : l ≠ []) (hlt : l.length < c.length) : IsPathList G l := by
  obtain ⟨s, t, rfl⟩ := hl
  refine isPathList_of_lt hne (hc.nodup.sublist (List.IsInfix.sublist ⟨s, t, rfl⟩))
    fun i j hj hij => ?_
  have h := hc.adj_getElem_iff (i := s.length + i) (j := s.length + j)
    (by grind)
      (by grind)
  simp only [List.length_append] at h hlt
  simp only [List.append_assoc, List.getElem_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem_append_left hj,
    List.getElem_append_left (hij.trans hj)] at h
  rw [h]
  omega

end PaperLib.PerfectGraph

/-! ### Berge graphs and holes given as lists -/

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- For `n ≥ 4`, `G` has a hole with `n` vertices, given as a list, if and only if the cycle on
`n` vertices is an induced subgraph of `G`. The list `c` gives the embedding `i ↦ c[i]`, and an
embedding `f` gives the list `[f 0, …, f (n - 1)]`. -/
private theorem exists_isHoleList_iff_isIndContained (G : SimpleGraph V) {n : ℕ} (hn : 4 ≤ n) :
    (∃ c : List V, IsHoleList G c ∧ c.length = n) ↔ (cycleGraph n).IsIndContained G := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨⟨⟨fun i => c[i], hc.nodup.injective_get⟩, fun {i j} => ?_⟩⟩
    rw [TauCeti.cycleGraph_adj_iff_val (by omega)]
    exact (hc.adj_getElem_iff i.isLt j.isLt).trans (by omega)
  · rintro ⟨f⟩
    refine ⟨List.ofFn f, isHoleList_of_lt (by simpa using hn) (List.nodup_ofFn.2 f.injective)
      fun i j hj hij => ?_, by simp⟩
    simp only [List.length_ofFn] at hj ⊢
    simp only [List.getElem_ofFn]
    rw [f.map_adj_iff, TauCeti.cycleGraph_adj_iff_val (by omega)]
    simp only
    omega

/-- A graph has no odd hole if and only if every hole of it, given as a list, has even length.
A hole has at least four vertices, so a hole of odd length has at least five. -/
private theorem not_hasOddHole_iff_forall_isHoleList :
    ¬ HasOddHole G ↔ ∀ c : List V, IsHoleList G c → Even c.length := by
  constructor
  · intro h c hc
    by_contra heven
    have hodd := Nat.not_even_iff_odd.mp heven
    have h4 := hc.four_le_length
    have h5 : 5 ≤ c.length := by
      obtain ⟨k, hk⟩ := hodd
      omega
    exact h ⟨c.length, hodd, h5, (exists_isHoleList_iff_isIndContained G h4).mp ⟨c, hc, rfl⟩⟩
  · rintro h ⟨n, hodd, hn5, hind⟩
    obtain ⟨c, hc, rfl⟩ := (exists_isHoleList_iff_isIndContained G (by omega)).mpr hind
    exact Nat.not_even_iff_odd.mpr hodd (h c hc)

/-- Every hole of a Berge graph has even length. -/
theorem IsBerge.even_of_isHoleList (hG : IsBerge G) {c : List V} (hc : IsHoleList G c) :
    Even c.length :=
  not_hasOddHole_iff_forall_isHoleList.mp hG.1 c hc

/-- Every antihole of a Berge graph, that is, every hole of its complement, has even length. -/
theorem IsBerge.even_of_isHoleList_compl (hG : IsBerge G) {c : List V}
    (hc : IsHoleList Gᶜ c) : Even c.length :=
  not_hasOddHole_iff_forall_isHoleList.mp hG.2 c hc

/-- A graph is Berge if every hole of the graph and every hole of its complement have even
length. -/
theorem IsBerge.of_forall_isHoleList (h : ∀ c : List V, IsHoleList G c → Even c.length)
    (hc : ∀ c : List V, IsHoleList Gᶜ c → Even c.length) : IsBerge G :=
  ⟨not_hasOddHole_iff_forall_isHoleList.mpr h, not_hasOddHole_iff_forall_isHoleList.mpr hc⟩

end PaperLib.SimpleGraph
