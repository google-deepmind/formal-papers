/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteVertexNeighbour
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.TypeStar

/-!
# A long path and a long antipath in a knot

Let `(P₁, P₂, Q₁, Q₂)` be a knot in a Berge graph. This file proves the two steps used to show that
all four parts of a knot are odd, and that both paths or both antipaths have length one. First, a
path whose two ends have adjacent private neighbours off the path closes into a hole, so it has odd
length. Applied in the complement, the same fact handles antipaths. Second, suppose `P₁` and `Q₁`
both have length more than one, and let `Y` be the interior of `Q₁`. The ends of `P₁` and `P₂` are
all `Y`-complete. Since `a₂` has no neighbour inside `P₁`, the result that complete vertices see the
interior of an odd path gives a `Y`-complete vertex `v` inside `P₁`. But `a₁-x₁-y₁-b₁` is an odd
path whose ends are `Y`-complete and whose internal vertices are not, and `v` has no neighbour in
its interior, against the same result.

## Main results

* `odd_of_two_attachments`: a path closed by two private neighbours is odd
* `no_long_path_and_antipath`: a long path and a long antipath cannot occur together

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- In a Berge graph, let `p` be a path from `u` to `v` of length at least one, and let `s, t` be
adjacent vertices off `p`. If the only neighbour of `s` on `p` is `u` and the only neighbour of `t`
on `p` is `v`, then `p` has odd length, since `t-s-u-p-v-t` is a hole. -/
theorem odd_of_two_attachments {G : SimpleGraph V} (hG : IsBerge G)
    {p : List V} {u v s t : V} (hp : IsPathFrom G p u v) (hlen : 1 ≤ pathLength p)
    (hs : s ∉ p) (ht : t ∉ p) (hst : G.Adj s t)
    (hsp : ∀ z ∈ p, (G.Adj s z ↔ z = u)) (htp : ∀ z ∈ p, (G.Adj t z ↔ z = v)) :
    Odd (pathLength p) := by
  have hu : u ∈ p := (isPathFrom_ends_mem hp).1
  have hv : v ∈ p := (isPathFrom_ends_mem hp).2
  have huv : u ≠ v := isPathFrom_ends_ne hp hlen
  have hsu : G.Adj s u := (hsp u hu).mpr rfl
  have htv : G.Adj t v := (htp v hv).mpr rfl
  have hsv : ¬ G.Adj s v := fun h => huv ((hsp v hv).mp h).symm
  have htu : ¬ G.Adj t u := fun h => huv ((htp u hu).mp h)
  have hsint : ∀ z ∈ interior p, ¬ G.Adj s z := by
    intro z hz hadj
    obtain ⟨hzp, hzu, hzv⟩ := (mem_interior_iff_of_pathFrom hp).mp hz
    exact hzu ((hsp z hzp).mp hadj)
  have htint : ∀ z ∈ interior p, ¬ G.Adj t z := by
    intro z hz hadj
    obtain ⟨hzp, hzu, hzv⟩ := (mem_interior_iff_of_pathFrom hp).mp hz
    exact hzv ((htp z hzp).mp hadj)
  have hhole := isHoleList_of_path_add_two_vertices hp hlen hsu htv hst hs ht
    hsv htu hsint htint
  have heven := hG.even_of_isHoleList hhole
  rw [holeLength_cons_cons s t (path_ne_nil hp.1)] at heven
  obtain ⟨k, hk⟩ := heven
  exact ⟨k - 2, by omega⟩

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- If `c` is `Y`-complete with no neighbour inside an odd path `P` whose ends are `Y`-complete,
then some internal vertex of `P` is `Y`-complete. -/
private theorem exists_interior_complete_of_odd_path [Finite V] {G : SimpleGraph V}
    (hG : IsBerge G) {Y : Set V} (hYconn : AnticonnectedSet G Y)
    {P : List V} {a b c : V} (hP : IsPathFrom G P a b) (hPodd : Odd (pathLength P))
    (hP3 : 3 ≤ pathLength P) (hPY : ∀ w ∈ P, w ∉ Y)
    (ha : VertexComplete G a Y) (hb : VertexComplete G b Y)
    (hc : VertexComplete G c Y) (hcP : ∀ w ∈ interior P, ¬ G.Adj c w) :
    ∃ w ∈ interior P, VertexComplete G w Y := by
  have := Fintype.ofFinite V
  classical
  have hPlen : P.length = pathLength P + 1 := length_eq_pathLength_add_one hP.1
  by_contra hcon
  push Not at hcon
  have hnoedge : ¬ ∃ u ∈ P, ∃ w ∈ P, EdgeComplete G Y u w := by
    rintro ⟨u, hu, w, hw, hadj, hcu, hcw⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
    have hcons := (path_adj_iff hP.1 hi hj).mp hadj
    have hmid : (1 ≤ i ∧ i + 2 ≤ P.length) ∨ (1 ≤ j ∧ j + 2 ≤ P.length) := by omega
    rcases hmid with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hcon _ (getElem_mem_interior hP.1 hi h1 h2) hcu
    · exact hcon _ (getElem_mem_interior hP.1 hj h1 h2) hcw
  obtain ⟨w, hw, hadj⟩ := exists_interior_adj_of_vertexComplete G hG
    Y hYconn P a b hP hPY hPodd ha hb hnoedge c hc
  exact hcP w hw hadj

omit [DecidableEq V] [Fintype V] in
/-- A `Y`-complete vertex `v` nonadjacent to `x` and `y` contradicts the four-vertex path
`a-x-y-b` when `a, b` are `Y`-complete and `x, y` are not. -/
private theorem false_of_four_vertex_path_complete [Finite V] {G : SimpleGraph V}
    (hG : IsBerge G) {Y : Set V} (hYconn : AnticonnectedSet G Y)
    {a b x y v : V} (ha : VertexComplete G a Y) (hb : VertexComplete G b Y)
    (hv : VertexComplete G v Y) (hxnc : ¬ VertexComplete G x Y) (hync : ¬ VertexComplete G y Y)
    (hanY : a ∉ Y) (hbnY : b ∉ Y) (hxnY : x ∉ Y) (hynY : y ∉ Y)
    (hab : a ≠ b) (hxyne : x ≠ y) (hanx : a ≠ x) (hany : a ≠ y) (hbnx : b ≠ x) (hbny : b ≠ y)
    (hax : G.Adj a x) (hxy : G.Adj x y) (hby : G.Adj b y)
    (hay : ¬ G.Adj a y) (hxb : ¬ G.Adj x b) (hnab : ¬ G.Adj a b)
    (hvx : ¬ G.Adj v x) (hvy : ¬ G.Adj v y) : False := by
  have := Fintype.ofFinite V
  classical
  have hax' : G.Adj x a := hax.symm
  have hxy' : G.Adj y x := hxy.symm
  have hby' : G.Adj y b := hby.symm
  have hay' : ¬ G.Adj y a := fun h => hay h.symm
  have hxb' : ¬ G.Adj b x := fun h => hxb h.symm
  have hnab' : ¬ G.Adj b a := fun h => hnab h.symm
  have hlist : IsPathList G [a, x, y, b] := by
    refine ⟨by simp, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        or_false, not_or]
      exact ⟨⟨hanx, hany, hab⟩, ⟨hxyne, hbnx.symm⟩, hbny.symm, not_false, trivial⟩
    · intro i j hi hj
      simp only [List.length_cons, List.length_nil] at hi hj
      interval_cases i <;> interval_cases j <;>
        simp [hax, hax', hxy, hxy', hby, hby', hay, hay', hxb, hxb', hnab, hnab',
          SimpleGraph.irrefl]
  have hmemY : ∀ w ∈ [a, x, y, b], w ∉ Y := by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [hanY, hxnY, hynY, hbnY]
  have hnoedge : ¬ ∃ u ∈ [a, x, y, b], ∃ w ∈ [a, x, y, b], EdgeComplete G Y u w := by
    rintro ⟨u, hu, w, hw, hadj, hcu, hcw⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hw
    have hu' : u = a ∨ u = b := by
      rcases hu with rfl | rfl | rfl | rfl
      exacts [Or.inl rfl, absurd hcu hxnc, absurd hcu hync, Or.inr rfl]
    have hw' : w = a ∨ w = b := by
      rcases hw with rfl | rfl | rfl | rfl
      exacts [Or.inl rfl, absurd hcw hxnc, absurd hcw hync, Or.inr rfl]
    rcases hu' with rfl | rfl <;> rcases hw' with rfl | rfl
    exacts [G.irrefl hadj, hnab hadj, hnab' hadj, G.irrefl hadj]
  obtain ⟨w, hw, hadj⟩ := exists_interior_adj_of_vertexComplete G hG Y hYconn [a, x, y, b] a b
    ⟨hlist, rfl, rfl⟩ hmemY ⟨1, by simp [pathLength]⟩ ha hb hnoedge v hv
  have hwxy : w = x ∨ w = y := by simpa [interior] using hw
  rcases hwxy with rfl | rfl
  exacts [hvx hadj, hvy hadj]

omit [DecidableEq V] [Fintype V] in
/-- In a Berge graph, let `P` be a path from `a` to `b` of odd length at least three, and let `Q` be
an antipath from `x` to `y` of length at least three, disjoint from `P`. Suppose `a`, `b` and a
vertex `c` with no neighbour inside `P` are all complete to the interior of `Q`. Suppose also that
`a` is adjacent to `x` but not to `y`, that `b` is adjacent to `y` but not to `x`, and that no
internal vertex of `P` is adjacent to `x` or `y`. Then we get a contradiction. -/
theorem no_long_path_and_antipath [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {P Q : List V} {a b x y c : V}
    (hP : IsPathFrom G P a b) (hPodd : Odd (pathLength P)) (hP3 : 3 ≤ pathLength P)
    (hQ : IsPathFrom Gᶜ Q x y) (hQ3 : 3 ≤ pathLength Q)
    (hPQ : ∀ w ∈ P, w ∉ Q)
    (ha : VertexComplete G a {z : V | z ∈ interior Q})
    (hb : VertexComplete G b {z : V | z ∈ interior Q})
    (hc : VertexComplete G c {z : V | z ∈ interior Q})
    (hcP : ∀ w ∈ interior P, ¬ G.Adj c w)
    (hax : G.Adj a x) (hby : G.Adj b y)
    (hay : ¬ G.Adj a y) (hxb : ¬ G.Adj x b)
    (hPx : ∀ w ∈ interior P, ¬ G.Adj w x)
    (hPy : ∀ w ∈ interior P, ¬ G.Adj w y) :
    False := by
  classical
  have := Fintype.ofFinite V
  have hQlen : Q.length = pathLength Q + 1 := length_eq_pathLength_add_one hQ.1
  have hxQ : x ∈ Q := (isPathFrom_ends_mem hQ).1
  have hyQ : y ∈ Q := (isPathFrom_ends_mem hQ).2
  have hQ0 : Q[0]'(by omega) = x := getElem_zero_of_head? hQ.2.1 (by omega)
  have hQl : Q[Q.length - 1]'(by omega) = y := getElem_last_of_getLast? hQ.2.2 (by omega)
  have hxney : x ≠ y := isPathFrom_ends_ne hQ (by omega)
  have hxy : G.Adj x y := by
    by_contra h
    have hne : ¬ Gᶜ.Adj (Q[0]'(by omega)) (Q[Q.length - 1]'(by omega)) :=
      path_ends_not_adj hQ.1 (by omega)
    rw [hQ0, hQl] at hne
    exact hne ((SimpleGraph.compl_adj G x y).mpr ⟨hxney, h⟩)
  have hxnc : ¬ VertexComplete G x {z : V | z ∈ interior Q} := fun hcx => by
    have hc1 : Gᶜ.Adj (Q[0]'(by omega)) (Q[1]'(by omega)) :=
      (path_adj_iff hQ.1 (by omega) (by omega)).mpr (Or.inl rfl)
    rw [hQ0] at hc1
    exact ((SimpleGraph.compl_adj G _ _).mp hc1).2
      (hcx _ (getElem_mem_interior hQ.1 (by omega) le_rfl (by omega)))
  have hync : ¬ VertexComplete G y {z : V | z ∈ interior Q} := fun hcy => by
    have hc1 : Gᶜ.Adj (Q[Q.length - 1]'(by omega)) (Q[Q.length - 2]'(by omega)) :=
      (path_adj_iff hQ.1 (by omega) (by omega)).mpr (Or.inr (by omega))
    rw [hQl] at hc1
    exact ((SimpleGraph.compl_adj G _ _).mp hc1).2
      (hcy _ (getElem_mem_interior hQ.1 (by omega) (by omega) (by omega)))
  have hPlen : P.length = pathLength P + 1 := length_eq_pathLength_add_one hP.1
  have haP : a ∈ P := (isPathFrom_ends_mem hP).1
  have hbP : b ∈ P := (isPathFrom_ends_mem hP).2
  have hnab : ¬ G.Adj a b := by
    have h := path_ends_not_adj hP.1 (by omega : 3 ≤ P.length)
    rwa [getElem_zero_of_head? hP.2.1 (by omega),
      getElem_last_of_getLast? hP.2.2 (by omega)] at h
  have hPY : ∀ w ∈ P, w ∉ ({z : V | z ∈ interior Q} : Set V) := fun w hw hwY =>
    hPQ w hw (interior_subset hwY)
  have hYconn : AnticonnectedSet G ({z : V | z ∈ interior Q} : Set V) :=
    connectedSet_interior hQ
  obtain ⟨v, hvint, hvY⟩ :=
    exists_interior_complete_of_odd_path hG hYconn hP hPodd hP3 hPY ha hb hc hcP
  exact false_of_four_vertex_path_complete hG hYconn ha hb hvY hxnc hync
    (hPY _ haP) (hPY _ hbP)
    (fun h => ((mem_interior_iff_of_pathFrom hQ).mp h).2.1 rfl)
    (fun h => ((mem_interior_iff_of_pathFrom hQ).mp h).2.2 rfl)
    (isPathFrom_ends_ne hP (by omega)) hxney
    (fun h => hPQ a haP (h ▸ hxQ)) (fun h => hPQ a haP (h ▸ hyQ))
    (fun h => hPQ b hbP (h ▸ hxQ)) (fun h => hPQ b hbP (h ▸ hyQ))
    hax hxy hby hay hxb hnab (hPx v hvint) (hPy v hvint)

end PaperLib.PerfectGraph
