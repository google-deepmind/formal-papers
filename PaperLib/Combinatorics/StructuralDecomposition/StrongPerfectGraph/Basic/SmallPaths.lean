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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import Mathlib.Tactic.TypeStar

/-!
# Paths and holes with few vertices

This file describes the paths with three, four and five vertices and the holes with four, five and
six vertices by their edges and nonedges. Five vertices with the five edges of a cycle and no other
edges form an odd hole, so a Berge graph has no such vertices.

## Main results

* `isPathList_of_two_edges`, `isPathList_four_iff`, `isPathList_five`: paths with three, four and
  five vertices
* `IsPathFrom.exists_eq_triple_of_length_two`, `IsPathFrom.exists_eq_four_of_odd_pathLength`: the
  vertices of a short path
* `isHoleList_four`: a hole of length four
* `false_of_induced_five_cycle`: a Berge graph has no hole of length five
* `IsHoleList.adj_of_six`: the edges and nonedges of a hole of length six

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {p : List V}

/-! ### Paths with three vertices -/

/-- Two edges `ab` and `bc` whose outer ends `a` and `c` are distinct and nonadjacent form a path.
-/
theorem isPathList_of_two_edges {a b c : V} (hac : a ≠ c) (hab : G.Adj a b) (hbc : G.Adj b c)
    (hnac : ¬ G.Adj a c) : IsPathList G [a, b, c] := by
  simp [isPathList_cons_cons_iff, isPathList_singleton, hac, hab, hbc, hnac]

/-- A path of length `2` consists of its ends and one vertex adjacent to both. -/
theorem IsPathFrom.exists_eq_triple_of_length_two {u v : V} (h : IsPathFrom G p u v)
    (hlen : pathLength p = 2) : ∃ x, p = [u, x, v] ∧ G.Adj u x ∧ G.Adj x v := by
  have h3 : p.length = 3 := by rw [pathLength] at hlen; omega
  obtain ⟨a, x, b, rfl⟩ := List.length_eq_three.mp h3
  obtain rfl : a = u := by simpa using h.head?_eq
  obtain rfl : b = v := by simpa using h.getLast?_eq
  exact ⟨x, rfl, by simpa using h.isPathList.adj_succ (i := 0) (by simp),
    by simpa using h.isPathList.adj_succ (i := 1) (by simp)⟩

/-! ### Paths with four vertices -/

/-- The list `a, b, c, d` is an induced path exactly when consecutive vertices are adjacent, and
no two others are. -/
theorem isPathList_four_iff {a b c d : V} :
    IsPathList G [a, b, c, d] ↔ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ ¬ G.Adj a c ∧ ¬ G.Adj a d ∧
      ¬ G.Adj b d := by
  simp only [isPathList_cons_cons_iff, isPathList_singleton, List.forall_mem_cons,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨by tauto, fun ⟨h1, h2, h3, n1, n2, n3⟩ => ⟨h1, ⟨⟨?_, n1⟩, ?_, n2⟩, h2, ⟨?_, n3⟩, h3⟩⟩
  exacts [fun h => n2 (h ▸ h3), fun h => n1 (h ▸ h3.symm), fun h => n2 (h ▸ h1)]

/-- If `a-b-c-d` is an induced path of `G`, then `b-d-a-c` is an induced path of `Ḡ`. -/
theorem IsPathList.compl_four {a b c d : V} (h : IsPathList G [a, b, c, d]) :
    IsPathList Gᶜ [b, d, a, c] := by
  obtain ⟨hab, hbc, hcd, hac, had, hbd⟩ := isPathList_four_iff.mp h
  have hnd := h.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨-, hac', had'⟩, ⟨-, hbd'⟩, -⟩ := hnd
  exact isPathList_four_iff.mpr ⟨⟨hbd', hbd⟩, ⟨Ne.symm had', fun h => had h.symm⟩, ⟨hac', hac⟩,
    fun h => h.2 hab.symm, fun h => h.2 hbc, fun h => h.2 hcd.symm⟩

/-- An odd path of length less than five with nonadjacent ends has two interior vertices. -/
theorem IsPathFrom.exists_eq_four_of_odd_pathLength {a b : V} (hp : IsPathFrom G p a b)
    (hodd : Odd (pathLength p)) (h5 : pathLength p < 5) (hnadj : ¬ G.Adj a b) :
    ∃ x y, p = [a, x, y, b] := by
  have h2 := hp.two_le_pathLength_of_odd_of_not_adj hodd hnadj
  have hlen := hp.isPathList.length_eq_pathLength_add_one
  obtain ⟨c, x, y, d, rfl⟩ := List.length_eq_four.mp (show p.length = 4 by
    obtain ⟨k, hk⟩ := hodd; omega)
  obtain rfl : c = a := by simpa using hp.head?_eq
  obtain rfl : d = b := by simpa using hp.getLast?_eq
  exact ⟨x, y, rfl⟩

/-- If a path has just the two internal vertices `c` and `d`, in this order, then `c` and `d` are
adjacent. -/
theorem IsPathList.adj_of_interior_eq_pair {c d : V} (hp : IsPathList G p)
    (h : interior p = [c, d]) : G.Adj c d := by
  have hlen := congrArg List.length h
  simp only [length_interior, List.length_cons, List.length_nil] at hlen
  have hI := hp.isPathFrom_interior (by omega)
  rw [h] at hI
  exact hI.isPathList.adj_succ (i := 0) (by simp)

/-- An odd path from `a` to `b` with nonadjacent ends, whose internal vertices are all `c` or `d`,
is `a-c-d-b` or `a-d-c-b`. -/
theorem IsPathFrom.eq_four_of_interior_subset_pair {a b c d : V} (hp : IsPathFrom G p a b)
    (hodd : Odd (pathLength p)) (hnadj : ¬ G.Adj a b) (h : ∀ w ∈ interior p, w = c ∨ w = d) :
    p = [a, c, d, b] ∨ p = [a, d, c, b] := by
  have hle : (interior p).length ≤ [c, d].length :=
    ((interior_nodup hp.nodup).subperm fun w hw => by simpa using h w hw).length_le
  rw [length_interior] at hle
  obtain ⟨x, y, rfl⟩ := hp.exists_eq_four_of_odd_pathLength hodd (by
    simp only [List.length_cons, List.length_nil] at hle
    rw [pathLength]
    omega) hnadj
  have hxy : x ≠ y := hp.isPathList.ne_of_ne_index (i := 1) (j := 2) (by simp) (by simp)
    (by decide)
  rcases h x (by simp [interior]) with rfl | rfl <;> rcases h y (by simp [interior]) with rfl | rfl
  exacts [absurd rfl hxy, Or.inl rfl, Or.inr rfl, absurd rfl hxy]

/-! ### Paths with five vertices -/

/-- A five-element list with exactly its four consecutive edges is an induced path. -/
theorem isPathList_five {a b c d e : V} (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d)
    (h4 : G.Adj d e) (n1 : ¬ G.Adj a c) (n2 : ¬ G.Adj a d) (n3 : ¬ G.Adj a e) (n4 : ¬ G.Adj b d)
    (n5 : ¬ G.Adj b e) (n6 : ¬ G.Adj c e) : IsPathList G [a, b, c, d, e] := by
  have hac : a ≠ c := fun h => n2 (h ▸ h3)
  have had : a ≠ d := fun h => n3 (h ▸ h4)
  have hae : a ≠ e := fun h => n2 (h ▸ h4.symm)
  have hbd : b ≠ d := fun h => n5 (h ▸ h4)
  have hbe : b ≠ e := fun h => n3 (h ▸ h1)
  have hce : c ≠ e := fun h => n5 (h ▸ h2)
  simp [isPathList_cons_cons_iff, isPathList_singleton, *]

/-! ### Holes -/

/-- Four distinct vertices `x, y, z, w` with the edges `xy, yz, zw, wx` and the nonedges `xz, yw`
form a hole. -/
theorem isHoleList_four {x y z w : V} (e1 : G.Adj x y) (e2 : G.Adj y z) (e3 : G.Adj z w)
    (e4 : G.Adj w x) (hxz : x ≠ z) (hyw : y ≠ w) (n1 : ¬ G.Adj x z) (n2 : ¬ G.Adj y w) :
    IsHoleList G [x, y, z, w] :=
  IsPathFrom.isHoleList_cons ⟨isPathList_of_two_edges hyw e2 e3 n2, rfl, rfl⟩ (by simp) e1
    e4.symm (by simp [e1.ne, hxz, e4.ne']) (by simpa [interior] using n1)

/-- Five vertices with the five edges `xy, yz, zw, wt, tx` and no other edges would form an odd
hole, so they cannot exist in a Berge graph. The five vertices are distinct because the edges and
nonedges tell any two of them apart. -/
theorem false_of_induced_five_cycle (hB : IsBerge G) {x y z w t : V} (e1 : G.Adj x y)
    (e2 : G.Adj y z) (e3 : G.Adj z w) (e4 : G.Adj w t) (e5 : G.Adj t x) (n1 : ¬ G.Adj x z)
    (n2 : ¬ G.Adj x w) (n3 : ¬ G.Adj y w) (n4 : ¬ G.Adj y t) (n5 : ¬ G.Adj z t) : False := by
  have hxz : x ≠ z := fun h => n2 (h ▸ e3)
  have hxw : x ≠ w := fun h => n1 (h ▸ e3.symm)
  have hC : IsHoleList G [x, y, z, w, t] := IsPathFrom.isHoleList_cons
    ⟨isPathList_four_iff.mpr ⟨e2, e3, e4, n3, n4, n5⟩, rfl, rfl⟩ (by simp) e1 e5.symm
    (by simp [e1.ne, hxz, hxw, e5.ne']) (by simp [interior, n1, n2])
  exact (by decide : ¬ Even 5) (hB.even_of_isHoleList hC)

/-- The edges and nonedges of a hole of length six. -/
theorem IsHoleList.adj_of_six {u c d v e f : V} (h : IsHoleList G [u, c, d, v, e, f]) :
    (G.Adj u c ∧ G.Adj c d ∧ G.Adj d v ∧ G.Adj v e ∧ G.Adj e f ∧ G.Adj f u) ∧ (Gᶜ.Adj u d ∧
      Gᶜ.Adj u v ∧ Gᶜ.Adj u e ∧ Gᶜ.Adj c v ∧ Gᶜ.Adj c e ∧ Gᶜ.Adj c f ∧ Gᶜ.Adj d e ∧ Gᶜ.Adj d f ∧
      Gᶜ.Adj v f) := by
  have hadj : ∀ i : Fin 6, G.Adj ([u, c, d, v, e, f][i]) ([u, c, d, v, e, f][i + 1]) :=
    fun i => (h.adj_iff i.isLt _).mpr (Or.inl rfl)
  have hco : ∀ i j : Fin 6, i ≠ j ∧ j.val ≠ (i.val + 1) % 6 ∧ i.val ≠ (j.val + 1) % 6 →
      Gᶜ.Adj ([u, c, d, v, e, f][i]) ([u, c, d, v, e, f][j]) := fun i j hij =>
    ⟨mt h.nodup.getElem_inj_iff.mp (Fin.val_ne_of_ne hij.1),
      fun hadj => ((h.adj_iff i.isLt j.isLt).mp hadj).elim hij.2.1 hij.2.2⟩
  exact ⟨⟨hadj 0, hadj 1, hadj 2, hadj 3, hadj 4, hadj 5⟩, hco 0 2 (by decide),
    hco 0 3 (by decide), hco 0 4 (by decide), hco 1 3 (by decide), hco 1 4 (by decide),
    hco 1 5 (by decide), hco 2 4 (by decide), hco 2 5 (by decide), hco 3 5 (by decide)⟩

end PaperLib.PerfectGraph
