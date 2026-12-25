/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleCatching
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.HoleMinusVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Sets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.ReflectionAntihole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.AntipathAcrossHole
import Mathlib.Tactic.TypeStar

/-!
# A long hole and a long antihole share at most two vertices

Let `G` be in `F₆`, let `C` be a hole of length more than four, and let `D` be an antihole of length
more than four. This file shows that `C` and `D` have at most two common vertices.

Suppose first that `a`, `b` and `z` are common vertices such that `ab` is an edge. If `z` is
adjacent to neither `a` nor `b`, then deleting `z` from `D` leaves an antipath from `a` to `b` of
even length at least four, and `z` is complete to its interior. The result on antipaths between
consecutive vertices of a hole forbids this. So `z` is adjacent to `a` or `b`. The complement of `G`
is also in `F₆`, and the same result in the complement shows that `z` is adjacent to both. This is a
triangle in `C`. So any two of three common vertices are nonadjacent, and by the same argument in
the complement they are also adjacent, a contradiction.

## Main results

* `ncard_hole_inter_antihole_le_two`: at most two common vertices
* `length_antihole_le_four_of_three_shared`: the same for an antihole of any length
* `false_of_antihole_meets_hole`: the same for an antihole made of two antipaths
* `not_isReflectionOfTriangle_of_hole`: no reflection of a triangle with three vertices on a hole

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 15.7)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₆`, let `C` be a hole and `D` an antihole, both of length more than four, and
let `a`, `b` and `z` be common vertices. If `a` and `b` are adjacent, then `z` is adjacent to one of
them. -/
private theorem adj_or_adj_of_mem [Finite V] {G : SimpleGraph V} (hG : InF6 G) {C D : List V}
    (hC : IsHoleList G C) (hCl : 4 < C.length) (hD : IsHoleList Gᶜ D) (hDl : 4 < D.length)
    {a b z : V} (haC : a ∈ C) (hbC : b ∈ C) (hzC : z ∈ C) (haD : a ∈ D) (hbD : b ∈ D) (hzD : z ∈ D)
    (hza : z ≠ a) (hzb : z ≠ b) (hab : G.Adj a b) : G.Adj z a ∨ G.Adj z b := by
  by_contra! hn
  have hCeven := hG.isBerge.even_of_isHoleList hC
  have hDeven := hG.isBerge.even_of_isHoleList_compl hD
  obtain ⟨Q, hQ, hQlen, hQD, hQz⟩ :=
    hD.exists_path_minus_vertex_of_ne hzD haD hbD hab.ne ⟨hza, hn.1⟩ ⟨hzb, hn.2⟩
  rw [Nat.even_iff] at hCeven hDeven
  have hzQ : VertexComplete G z {x | x ∈ interior Q} := fun x hx => by
    obtain ⟨hxQ, hxa, hxb⟩ := hQ.mem_interior_iff.mp hx
    exact by_contra fun hzx => ((hQz x hxQ).mp ⟨((hQD x).mp hxQ).2.symm, hzx⟩).elim hxa hxb
  have hQeq := hQ.eq_cons_interior_append hab.ne
  have h := (unique_complete_vertex_of_antipath_across_hole hG hC (by omega) haC hbC hab
    (hQeq ▸ hQ) (by rw [← hQeq, pathLength]; omega)
    (by rw [← hQeq, pathLength, Nat.even_iff]; omega)).2 z hzC hza hzb
    (.inl fun x hx => hzQ x (List.mem_of_mem_dropLast hx))
  exact h.elim hn.1 hn.2

/-- Let `G` be in `F₆`. If a hole and an antihole, both of length more than four, have a common
vertex `z` other than the common vertices `a` and `b`, then `a` and `b` are nonadjacent. Otherwise
`z` is adjacent to one of them, and by the same result in the complement also to the other one. But
a hole has no triangle. -/
private theorem not_adj_of_mem [Finite V] {G : SimpleGraph V} (hG : InF6 G) {C D : List V}
    (hC : IsHoleList G C) (hCl : 4 < C.length) (hD : IsHoleList Gᶜ D) (hDl : 4 < D.length)
    {a b z : V} (ha : a ∈ C ∧ a ∈ D) (hb : b ∈ C ∧ b ∈ D) (hz : z ∈ C ∧ z ∈ D)
    (hza : z ≠ a) (hzb : z ≠ b) : ¬ G.Adj a b := by
  intro hab
  have key : ∀ {x y w}, x ∈ C ∧ x ∈ D → y ∈ C ∧ y ∈ D → w ∈ C ∧ w ∈ D → w ≠ x → w ≠ y →
      Gᶜ.Adj x y → Gᶜ.Adj w x ∨ Gᶜ.Adj w y := fun hx hy hw =>
    adj_or_adj_of_mem hG.compl hD hDl (by rwa [compl_compl]) hCl hx.2 hy.2 hw.2 hx.1 hy.1 hw.1
  have hz' : G.Adj z a ∧ G.Adj z b := by
    rcases adj_or_adj_of_mem hG hC hCl hD hDl ha.1 hb.1 hz.1 ha.2 hb.2 hz.2 hza hzb hab with h | h
    · refine ⟨h, by_contra fun hn => ?_⟩
      exact (key hz hb ha hza.symm hab.ne ⟨hzb, hn⟩).elim (fun hc => hc.2 h.symm) fun hc => hc.2 hab
    · refine ⟨by_contra fun hn => ?_, h⟩
      exact (key hz ha hb hzb.symm hab.ne' ⟨hza, hn⟩).elim (fun hc => hc.2 h.symm)
        fun hc => hc.2 hab.symm
  exact hC.no_triangle hz.1 ha.1 hb.1 hz'.1 hab hz'.2

/-- In a graph in `F₆`, a hole of length more than four and an antihole of length more than four
have at most two common vertices. This is statement 15.7 of Chudnovsky, Robertson, Seymour and
Thomas (2006). -/
theorem ncard_hole_inter_antihole_le_two [Finite V] {G : SimpleGraph V} (hG : InF6 G)
    {C D : List V} (hC : IsHoleList G C) (hCl : 4 < C.length) (hD : IsAntiholeList G D)
    (hDl : 4 < D.length) : ({w | w ∈ C} ∩ {w | w ∈ D}).ncard ≤ 2 := by
  by_contra! hcon
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := (Set.two_lt_ncard_iff (Set.toFinite _)).mp hcon
  exact not_adj_of_mem hG.compl hD hDl (by rwa [compl_compl]) hCl hx.symm hy.symm hz.symm hxz.symm
    hyz.symm ⟨hxy, not_adj_of_mem hG hC hCl hD hDl hx hy hz hxz.symm hyz.symm⟩

/-- Let `G` be in `F₆`. If a hole of length more than four and an antihole share three distinct
vertices, then the antihole has length at most four. -/
theorem length_antihole_le_four_of_three_shared [Finite V] {G : SimpleGraph V} (hG : InF6 G)
    {C D : List V} (hC : IsHoleList G C) (hCl : 4 < C.length) (hD : IsAntiholeList G D) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : a ∈ C ∧ a ∈ D) (hb : b ∈ C ∧ b ∈ D)
    (hc : c ∈ C ∧ c ∈ D) : D.length ≤ 4 := by
  by_contra! hDl
  exact (ncard_hole_inter_antihole_le_two hG hC hCl hD hDl).not_gt
    ((Set.two_lt_ncard_iff (Set.toFinite _)).mpr ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩)

/-- Let `G` be in `F₆`, and let `u` and `v` be adjacent. Let `Q` and `R` be antipaths from `u` to
`v`, where the interior of `Q` lies in `W` and the internal vertices of `R` are `W`-complete. If `R`
has at least four vertices, then `Q` and the interior of `R` form an antihole of length more than
four. So three vertices of it cannot lie on a hole of length more than four. -/
theorem false_of_antihole_meets_hole [Finite V] {G : SimpleGraph V} (hG : InF6 G) {W : Set V}
    {u v a b c : V} {Q R C : List V} (huv : G.Adj u v) (hQ : IsAntipathFrom G Q u v)
    (hQW : ∀ w ∈ interior Q, w ∈ W) (hR : IsAntipathFrom G R u v) (hR4 : 4 ≤ R.length)
    (hRW : ∀ w ∈ interior R, VertexComplete G w W) (hC : IsHoleList G C) (hC4 : 4 < C.length)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : a ∈ C ∧ (a ∈ Q ∨ a ∈ interior R))
    (hb : b ∈ C ∧ (b ∈ Q ∨ b ∈ interior R)) (hc : c ∈ C ∧ (c ∈ Q ∨ c ∈ interior R)) : False := by
  obtain ⟨hD, hDlen⟩ := isAntiholeList_of_two_antipaths (X := {w | VertexComplete G w W})
    (fun _ hw _ ha => hw _ ha) huv hQ hQW hR hRW
  have hmem : ∀ {w}, w ∈ C ∧ (w ∈ Q ∨ w ∈ interior R) → w ∈ C ∧ w ∈ Q ++ (interior R).reverse :=
    fun h => h.imp_right fun h => List.mem_append.mpr (h.imp_right List.mem_reverse.mpr)
  have hQ3 := hQ.three_le_length_of_adj huv
  have hle := length_antihole_le_four_of_three_shared hG hC hC4 hD hab hac hbc (hmem ha) (hmem hb)
    (hmem hc)
  rw [hDlen, pathLength, pathLength] at hle
  omega

/-- Let `G` be in `F₆`, and let `C` be a hole of length more than four that contains `a`, `b`, and
one of `u`, `v`. Then `{u, v, w}` is not a reflection of the triangle `{a, b, c}` that matches `a`,
`b` with `u`, `v`. A reflection would give an antihole of length six that shares three vertices with
`C`. -/
theorem not_isReflectionOfTriangle_of_hole [Finite V] {G : SimpleGraph V} (hG : InF6 G)
    {C : List V} (hC : IsHoleList G C) (hCl : 4 < C.length) {a b c u v w : V}
    (haC : a ∈ C) (hbC : b ∈ C) (huv : u ∈ C ∨ v ∈ C) :
    ¬ IsReflectionOfTriangle G a b c u v w := by
  intro h
  obtain ⟨m, hmC, hmR, hmD⟩ :
      ∃ m ∈ C, m ∈ ({u, v, w} : Set V) ∧ m ∈ [a, v, c, u, b, w] := by
    rcases huv with hu | hv
    · exact ⟨u, hu, by simp, by simp⟩
    · exact ⟨v, hv, by simp, by simp⟩
  have hne : ∀ y ∈ ({a, b, c} : Set V), y ≠ m := fun y hy he =>
    Set.disjoint_left.mp h.disjoint hy (he ▸ hmR)
  have hle := length_antihole_le_four_of_three_shared hG hC hCl h.isAntiholeList
    (ne_of_ncard_triple_eq_three h.isTriangle.1).1 (hne a (by simp)) (hne b (by simp))
    ⟨haC, by simp⟩ ⟨hbC, by simp⟩ ⟨hmC, hmD⟩
  simp at hle

end PaperLib.PerfectGraph
