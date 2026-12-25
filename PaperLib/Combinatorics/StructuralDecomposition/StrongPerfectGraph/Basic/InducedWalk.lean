/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.Grid.InfinitePath
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.TypeStar

/-!
# Paths as walks

Paths are stored as lists of vertices, with `IsPathList` and `IsPathFrom`. This makes it easy to
cut, join and reverse them and to count the vertices between two positions. This file shows that
these lists are the vertex lists of the walks `p` with `p.IsInducedPath`.

## Main results

* `IsPathList.isChain`: consecutive entries of a path are adjacent
* `isPathFrom_iff_exists_isInducedPath`: paths from `u` to `v` are the vertex lists of induced
  paths from `u` to `v`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open _root_.SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {u v : V}

/-- Consecutive entries of a path are adjacent. -/
theorem IsPathList.isChain {p : List V} (h : IsPathList G p) : p.IsChain G.Adj :=
  List.isChain_iff_getElem.mpr fun _ hi => (h.adj_iff (Nat.lt_of_succ_lt hi) hi).mpr (Or.inl rfl)

/-- The vertices of a walk, listed in order, form a path in the sense of `IsPathList` exactly when
the walk is an induced path. -/
private theorem isPathList_support_iff {p : G.Walk u v} :
    IsPathList G p.support ↔ p.IsInducedPath := by
  rw [Walk.isInducedPath_iff, Walk.isPath_def]
  have hl := p.length_support
  constructor
  · refine fun h => ⟨h.nodup, fun a ha b hb hab => p.mk_mem_edges_iff_exists.mpr ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    simp only [Walk.support_getElem_eq_getVert]
    rcases (h.adj_iff hi hj).mp hab with rfl | rfl
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨j, by omega, Sym2.eq_swap⟩
  · refine fun ⟨hnd, h⟩ => ⟨p.support_ne_nil, hnd, fun i j hi hj => ⟨fun hij => ?_, ?_⟩⟩
    · obtain ⟨k, hk, hkij⟩ := p.mk_mem_edges_iff_exists.mp
        (h _ (List.getElem_mem hi) _ (List.getElem_mem hj) hij)
      rw [← p.support_getElem_eq_getVert (by omega), ← p.support_getElem_eq_getVert (by omega),
        Sym2.eq_iff, hnd.getElem_inj_iff, hnd.getElem_inj_iff, hnd.getElem_inj_iff,
        hnd.getElem_inj_iff] at hkij
      omega
    · rintro (rfl | rfl)
      · exact p.isChain_adj_support.getElem i hj
      · exact (p.isChain_adj_support.getElem j hi).symm

/-- A list is a path from `u` to `v` in the sense of `IsPathFrom` exactly when it lists the vertices
of an induced path from `u` to `v` in order. -/
theorem isPathFrom_iff_exists_isInducedPath {l : List V} :
    IsPathFrom G l u v ↔ ∃ p : G.Walk u v, p.IsInducedPath ∧ p.support = l := by
  constructor
  · rintro ⟨h, hu, hv⟩
    obtain rfl : l.head h.ne_nil = u := (List.head_eq_iff_head?_eq_some h.ne_nil).mpr hu
    obtain rfl : l.getLast h.ne_nil = v := (List.getLast_eq_iff_getLast?_eq_some h.ne_nil).mpr hv
    refine ⟨.ofSupport l h.ne_nil h.isChain, isPathList_support_iff.mp ?_,
      Walk.support_ofSupport _ _⟩
    rwa [Walk.support_ofSupport]
  · rintro ⟨p, hp, rfl⟩
    refine ⟨isPathList_support_iff.mpr hp, ?_, ?_⟩
    · rw [List.head?_eq_some_head p.support_ne_nil, p.head_support]
    · rw [List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support]

end PaperLib.PerfectGraph
