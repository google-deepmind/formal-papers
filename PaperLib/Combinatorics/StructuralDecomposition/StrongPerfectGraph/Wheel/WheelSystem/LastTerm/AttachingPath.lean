/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.LastTerm.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.CrossingPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAppend
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathPrefix
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.LastTerm.CenterPath
import Mathlib.Tactic.TypeStar

/-!
# Attaching paths

In the last-term theorem, the term `d` has a neighbour in `B` and none in `A`. So there is a path
from a neighbour `f` of `d` to a vertex `l` with a neighbour in `A` such that all its vertices are
in `B \ A`, no vertex but `f` is adjacent to `d`, and no vertex but `l` has a neighbour in `A`. We
call it an attaching path. This file proves that such paths exist inside every connected set between
`A` and `B` that contains a neighbour of `d`. It also shows that a path that leaves `d` through `A`
and the attaching path has to run along the attaching path first.

## Main definitions

* `IsAttachingPath`: attaching paths
* `HubHasNeighbours`: every member of the hub sees the path

## Main results

* `LastTermSetup.exists_isAttachingPath_subset`: attaching paths exist
* `IsAttachingPath.cons_isPrefix`: a path leaving `d` starts along the attaching path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {Y X A B : Set V} {z c d f l : V} {p : List V}

/-- The path `p` from `f` to `l` is an attaching path for `d`. Its vertices are in `B` and not in
`A`, the vertex `f` is the only one adjacent to `d`, and `l` is the only one with a neighbour in
`A`. -/
structure IsAttachingPath (G : SimpleGraph V) (A B : Set V) (d : V) (p : List V) (f l : V) :
    Prop where
  /-- The list `p` is a path from `f` to `l`. -/
  isPathFrom : IsPathFrom G p f l
  /-- The vertices are in `B`. -/
  mem : ∀ v ∈ p, v ∈ B
  /-- The vertices are not in `A`. -/
  notMem : ∀ v ∈ p, v ∉ A
  /-- The vertex `f` is the only neighbour of `d`. -/
  adj_iff : ∀ v ∈ p, (G.Adj d v ↔ v = f)
  /-- The vertex `l` is the only one with a neighbour in `A`. -/
  exists_adj_iff : ∀ v ∈ p, ((∃ a ∈ A, G.Adj v a) ↔ v = l)

/-- A path `d-f-a` gives an attaching path with one vertex. -/
example {a : V} (hdf : G.Adj d f) (hfa : G.Adj f a) :
    IsAttachingPath G {a} {a, f} d [f] f f where
  isPathFrom := ⟨isPathList_singleton G f, rfl, rfl⟩
  mem := by simp
  notMem := by simp [hfa.ne]
  adj_iff := by simp [hdf]
  exists_adj_iff := by simp [hfa]

/-- Every member of `Y` is adjacent to `d` or has a neighbour in `A` or on `p`. If this holds, we
say that every member of `Y` sees the path `p`. -/
@[expose] def HubHasNeighbours (G : SimpleGraph V) (Y A : Set V) (d : V) (p : List V) : Prop :=
  ∀ y ∈ Y, G.Adj y d ∨ ∃ a ∈ A ∪ {v | v ∈ p}, G.Adj y a

/-- In the path graph `0-1-2-3`, the vertex `1` is adjacent to `0`, and `3` is adjacent to the only
vertex of the path `[2]`. -/
example : HubHasNeighbours (SimpleGraph.pathGraph 4) {1, 3} ∅ 0 [2] := by
  simp [HubHasNeighbours, SimpleGraph.pathGraph_adj]

namespace IsAttachingPath

/-- The first vertex is on the path. -/
theorem first_mem (hp : IsAttachingPath G A B d p f l) : f ∈ p :=
  hp.isPathFrom.ends_mem.1

/-- The last vertex is on the path. -/
theorem last_mem (hp : IsAttachingPath G A B d p f l) : l ∈ p :=
  hp.isPathFrom.ends_mem.2

/-- The first vertex is adjacent to `d`. -/
theorem adj_first (hp : IsAttachingPath G A B d p f l) : G.Adj d f :=
  (hp.adj_iff f hp.first_mem).mpr rfl

/-- The last vertex has a neighbour in `A`. -/
theorem exists_adj_last (hp : IsAttachingPath G A B d p f l) : ∃ a ∈ A, G.Adj l a :=
  (hp.exists_adj_iff l hp.last_mem).mpr rfl

/-- The last vertex is `X`-complete. -/
theorem vertexComplete_last (hp : IsAttachingPath G A B d p f l)
    (h : LastTermSetup G Y X A B z c d) : VertexComplete G l X :=
  h.vertexComplete_of_adj l (hp.mem l hp.last_mem) (hp.notMem l hp.last_mem) hp.exists_adj_last

/-- The vertices `d, f, …, l` form a path. -/
theorem isPathFrom_cons (hp : IsAttachingPath G A B d p f l) (h : LastTermSetup G Y X A B z c d) :
    IsPathFrom G (d :: p) d l :=
  h.isPathFrom_cons h.adj_last hp.isPathFrom hp.mem hp.adj_iff

/-- The vertices `z, d, f, …, l` form a path. -/
theorem isPathFrom_cons_cons (hp : IsAttachingPath G A B d p f l)
    (h : LastTermSetup G Y X A B z c d) : IsPathFrom G (z :: d :: p) z l :=
  h.isPathFrom_cons_cons h.adj_last hp.isPathFrom hp.mem hp.adj_iff

/-- None of the vertices `z, d, f, …, l` is in `A`, and `l` is the only one with a neighbour in `A`.
-/
theorem notMem_and_eq_last_of_adj (hp : IsAttachingPath G A B d p f l)
    (h : LastTermSetup G Y X A B z c d) {v : V} (hv : v ∈ z :: d :: p) :
    v ∉ A ∧ ∀ a ∈ A, G.Adj v a → v = l := by
  rcases (by simpa using hv : v = z ∨ v = d ∨ v ∈ p) with rfl | rfl | hv
  · exact ⟨fun hz => h.center_notMem (h.subset hz),
      fun a ha hza => (h.not_adj a (h.subset ha) hza).elim⟩
  · exact ⟨fun hd => h.last_notMem (h.subset hd), fun a ha hda => (h.not_adj_last a ha hda).elim⟩
  · exact ⟨hp.notMem v hv, fun a ha hva => (hp.exists_adj_iff v hv).mp ⟨a, ha, hva⟩⟩

/-- The set `A` and the attaching path are contained in `B`. -/
theorem union_subset (hp : IsAttachingPath G A B d p f l) (h : LastTermSetup G Y X A B z c d) :
    A ∪ {v | v ∈ p} ⊆ B := Set.union_subset h.subset hp.mem

/-- The set `A` together with the attaching path is connected. -/
theorem connectedSet (hp : IsAttachingPath G A B d p f l)
    (h : LastTermSetup G Y X A B z c d) : ConnectedSet G (A ∪ {v | v ∈ p}) :=
  have ⟨a, ha, hla⟩ := hp.exists_adj_last
  h.connectedSet_left.union hp.isPathFrom.isPathList.connectedSet_setOf_mem
    (Or.inr ⟨a, ha, l, hp.last_mem, hla.symm⟩)

/-- The set `A` and the vertices of the attaching path other than `f` are contained in `B`. -/
theorem union_sdiff_subset (hp : IsAttachingPath G A B d p f l)
    (h : LastTermSetup G Y X A B z c d) : A ∪ ({v | v ∈ p} \ {f}) ⊆ B :=
  (Set.union_subset_union_right A Set.sdiff_subset).trans (hp.union_subset h)

/-- The vertex `d` has no neighbour in `A` and no neighbour on the attaching path except `f`. -/
theorem not_adj_of_mem_union_sdiff (hp : IsAttachingPath G A B d p f l)
    (h : LastTermSetup G Y X A B z c d) {v : V} (hv : v ∈ A ∪ ({v | v ∈ p} \ {f})) :
    ¬ G.Adj d v := fun hdv =>
  hv.elim (fun hv => h.not_adj_last v hv hdv) fun hv => hv.2 ((hp.adj_iff v hv.1).mp hdv)

/-- The set `A` together with the vertices of the attaching path other than `f` is connected. -/
theorem connectedSet_union_sdiff (hp : IsAttachingPath G A B d p f l)
    (h : LastTermSetup G Y X A B z c d) : ConnectedSet G (A ∪ ({v | v ∈ p} \ {f})) := by
  refine h.connectedSet_left.union_of_adj hp.isPathFrom.connectedSet_sdiff_first ?_
  rintro ⟨v, hv, hvf⟩
  obtain ⟨a, ha, hla⟩ := hp.exists_adj_last
  refine ⟨a, ha, l, ⟨hp.last_mem, ?_⟩, hla.symm⟩
  rintro rfl
  exact hvf (by simpa [hp.isPathFrom.eq_singleton_of_self] using hv)

/-- The first vertex of the attaching path has a neighbour in `A` or on the path. -/
theorem exists_adj_union_sdiff (hp : IsAttachingPath G A B d p f l) :
    ∃ v ∈ A ∪ ({v | v ∈ p} \ {f}), G.Adj f v := by
  by_cases hfl : f = l
  · obtain ⟨a, ha, hla⟩ := hp.exists_adj_last
    exact ⟨a, Or.inl ha, hfl ▸ hla⟩
  · obtain ⟨v, hv, hfv⟩ := hp.isPathFrom.isPathList.exists_adj_mem
      (hp.isPathFrom.two_le_length_of_ends_ne hfl) hp.first_mem
    exact ⟨v, Or.inr ⟨hv, hfv.ne'⟩, hfv⟩

/-- Let `L` be a path from `d` to `w ≠ d`, and let `q` be an initial part of the attaching path from
`f` to `r`. Suppose `w` is not on `q`, except possibly as its last vertex. Suppose each vertex of
`L` other than `d` is in `A` or on `p`, or is adjacent to no vertex of `d-q` other than `r`. Then
`L` starts with `d` and `q`. -/
theorem cons_isPrefix (hp : IsAttachingPath G A B d p f l) (h : LastTermSetup G Y X A B z c d)
    {q : List V} {r : V} (hqp : q <+: p) (hq : IsPathFrom G q f r) {L : List V} {w : V}
    (hL : IsPathFrom G L d w) (hwd : w ≠ d) (hw : w ∈ q → w = r)
    (hLA : ∀ v ∈ L, v ≠ d → v ∈ A ∨ v ∈ p ∨ ∀ u ∈ d :: q, u ≠ r → ¬ G.Adj v u) :
    d :: q <+: L := by
  have hdq := h.isPathFrom_cons h.adj_last hq (fun v hv => hp.mem v (hqp.subset hv))
    fun v hv => hp.adj_iff v (hqp.subset hv)
  refine hdq.isPrefix_of_adj_mem hL (fun hm => hw ((List.mem_cons.mp hm).resolve_left hwd))
    fun x hx t ht htr htx => ?_
  by_contra hxq
  rcases hLA x hx fun hxd => hxq (hxd ▸ List.mem_cons_self) with hxA | hxp | hno
  · -- Only the last vertex of the attaching path has a neighbour in `A`.
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h.not_adj_last x hxA htx
    obtain rfl := (hp.exists_adj_iff t (hqp.subset ht)).mp ⟨x, hxA, htx⟩
    obtain rfl := hp.isPathFrom.eq_of_isPrefix_of_mem hqp ht
    exact htr (Option.some_injective _ (hp.isPathFrom.getLast?_eq.symm.trans hq.getLast?_eq))
  · -- On the path `d-f-⋯-l`, only `r` has a neighbour after `r`.
    obtain ⟨N, rfl⟩ := hqp
    have hxN := (List.mem_append.mp hxp).resolve_left fun hx => hxq (List.mem_cons_of_mem d hx)
    obtain ⟨n, N, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hxN)
    have hdp : IsPathFrom G ((d :: q) ++ n :: N) d l := hp.isPathFrom_cons h
    exact htr ((hdp.isPathList.adj_iff_of_append hdq hdp.of_append_cons.2 ht hxN).mp htx).1
  · exact hno t ht htr htx.symm

end IsAttachingPath

/-! ## Existence -/

/-- Let `D` be a connected set with `A ⊆ D ⊆ B` that contains a neighbour of `d`. Then there is an
attaching path inside `D`. It is given by a path from `d` through `D` to the first vertex that is in
`A` or has a neighbour there. -/
theorem LastTermSetup.exists_isAttachingPath_subset (h : LastTermSetup G Y X A B z c d) {D : Set V}
    (hD : ConnectedSet G D) (hDB : D ⊆ B) (hAD : A ⊆ D) (hd : ∃ a ∈ D, G.Adj d a) :
    ∃ p f l, IsAttachingPath G A B d p f l ∧ ∀ v ∈ p, v ∈ D := by
  obtain ⟨a, ha, -⟩ := h.exists_adj_term c (Or.inr rfl)
  obtain ⟨l, -, P, hP, hP0, hPD, hPA⟩ := hD.exists_path_to_first_target
    (B := {v | v ∈ A ∨ ∃ a ∈ A, G.Adj v a}) hd ⟨a, hAD ha, Or.inl ha⟩
    fun hdA => hdA.elim (fun h' => h.last_notMem (h.subset h')) fun ⟨a, ha, h'⟩ =>
      h.not_adj_last a ha h'
  obtain ⟨p, rfl⟩ := List.head?_eq_some_iff.mp hP.head?_eq
  obtain ⟨f, hp, hdp, hadj⟩ := hP.exists_of_cons (by rintro rfl; simp [pathLength] at hP0)
  have hpD : ∀ v ∈ p, v ∈ D := fun v hv =>
    hPD v (List.mem_cons_of_mem _ hv) (ne_of_mem_of_not_mem hv hdp)
  have hpA : ∀ v ∈ p, v ∉ A := fun v hv hvA => by
    obtain ⟨w, hw, hvw⟩ := hP.isPathList.exists_adj_mem
      (by rw [pathLength] at hP0; omega) (List.mem_cons_of_mem d hv)
    have h1 := (hPA v (List.mem_cons_of_mem _ hv)).mp (Or.inl hvA)
    have h2 := (hPA w hw).mp (Or.inr ⟨v, hvA, hvw.symm⟩)
    exact hvw.ne (h1.trans h2.symm)
  exact ⟨p, f, l, ⟨hp, fun v hv => hDB (hpD v hv), hpA, hadj, fun v hv =>
    ⟨fun h' => (hPA v (List.mem_cons_of_mem _ hv)).mp (Or.inr h'), fun h' =>
      ((hPA v (List.mem_cons_of_mem _ hv)).mpr h').resolve_left (hpA v hv)⟩⟩, hpD⟩

end PaperLib.PerfectGraph
