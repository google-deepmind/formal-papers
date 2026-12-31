/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/

module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.HoleWithAntipath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import Mathlib.Tactic.TypeStar

/-!
# Vertices of a hole complete to an antipath

Let `G` be Berge, let `C` be a hole of length at least six, and let `uv` be an edge of `C`. Let
`u-q-v` be an antipath of even length at least four, and suppose that some vertex `z` is complete to
this antipath and has no neighbour among the other vertices of `C`. This file shows that at most one
vertex of `C` other than `u` and `v` is complete to `q` without one of its ends, and that such a
vertex is adjacent to `u` or `v`.

## Main results

* `unique_complete_vertex_of_antipath_on_hole`: at most one such vertex, and it is adjacent to an
  end of the antipath

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 3.3)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V}

/-- With the vertex `z`, the path `P` contains no complete pair `x`, `y`. The path `z-v-A-x` is odd
and its ends are complete to `q`, so `y` has a neighbour among `v` and the vertices of `A`. This is
false, since `y` comes after `x` on `P`. -/
private theorem false_of_completePair [Finite V] {P q : List V} {u v a b r s z : V}
    (h : HoleWithAntipath G P u v a b q r s) (hzu : G.Adj z u) (hzv : G.Adj z v)
    (hzP : ∀ w ∈ P, ¬ G.Adj z w) (hzq : VertexComplete G z {w | w ∈ q}) {A B D : List V} {x y : V}
    (hp : CompletePair G P q r s A x B y D) : False := by
  obtain ⟨haA, hyA⟩ := hp.mem_and_notMem h.isPathFrom
  obtain ⟨rfl, hodd, hx, hy, hA, -⟩ := hp
  have hR := h.isPathFrom_left
  have hsub : ∀ w ∈ A ++ [x], w ∈ A ++ x :: (B ++ y :: D) := fun w hw => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at hw ⊢
    tauto
  have hzR : z ∉ A ++ x :: (B ++ y :: D) := fun hz => h.compl_adj_ends.1
    (((h.right_adj_iff z hz).mp hzv.symm).symm.trans ((h.left_adj_iff z hz).mp hzu.symm))
  have hR' : IsPathFrom G (z :: ((v :: A) ++ [x])) z x := by
    refine hR.cons hzv (fun hz => ?_) fun w hw hwv =>
      hzP w (hsub w ((List.mem_cons.mp hw).resolve_left hwv))
    rcases List.mem_cons.mp hz with rfl | hz
    exacts [G.irrefl hzv, hzR (hsub z hz)]
  obtain ⟨w, hw, hyw⟩ := exists_interior_adj_of_odd_path h.isBerge hR'
    (by rw [pathLength_cons_append_singleton]; simpa using hodd.add_one.add_one)
    (by rw [pathLength_cons_append_singleton]; simp)
    h.isAntipathFrom.isAntipathList.anticonnectedSet_setOf_mem (by
      rw [interior_cons_append_singleton]
      rintro w hw hc
      rcases List.mem_cons.mp hw with rfl | hw
      exacts [h.right_compl_adj.2 (hc s h.isAntipathFrom.ends_mem.2),
        hA w hw (hc.mono Set.sdiff_subset)]) hzq hx hy
  rw [interior_cons_append_singleton] at hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact hyA (by simp [(h.right_adj_iff y (by simp)).mp hyw.symm, haA])
  · refine not_adj_interior_of_mem (Or.inr h.isHoleList) hR.isPathList (fun w hw => ?_)
      (x := y) (by simp) ?_ (by rwa [interior_cons_append_singleton]) hyw
    · exact List.mem_cons_of_mem _ (List.mem_cons.mpr ((List.mem_cons.mp hw).imp_right (hsub w)))
    · rw [List.mem_cons, not_or]
      exact ⟨fun he => h.right_notMem (he ▸ by simp), hyA⟩

/-- Let `G` be Berge, let `C` be a hole of length at least six, and let `uv` be an edge of `C`. Let
`u-q-v` be an antipath of even length at least four, and let `z` be complete to its vertices and
nonadjacent to the vertices of `C` other than `u` and `v`. Then at most one vertex of `C` other than
`u` and `v` is complete to `q` without its last vertex or to `q` without its first vertex, and such
a vertex is adjacent to `u` or `v`. This is statement 3.3 of Chudnovsky, Robertson, Seymour and
Thomas (2006). -/
theorem unique_complete_vertex_of_antipath_on_hole [Finite V] (hG : IsBerge G) {C : List V}
    (hC : IsHoleList G C) (h6 : 6 ≤ C.length) {u v : V} (hu : u ∈ C) (hv : v ∈ C)
    (huv : G.Adj u v) {q : List V} (hQ : IsAntipathFrom G (u :: (q ++ [v])) u v)
    (h4 : 4 ≤ pathLength (u :: (q ++ [v]))) (heven : Even (pathLength (u :: (q ++ [v])))) {z : V}
    (hzQ : VertexComplete G z {w | w ∈ u :: (q ++ [v])})
    (hzC : ∀ w ∈ C, w ≠ u → w ≠ v → ¬ G.Adj z w) :
    {w | w ∈ C ∧ w ≠ u ∧ w ≠ v ∧ CompleteToEither G q w}.Subsingleton ∧
      ∀ w ∈ C, w ≠ u → w ≠ v → CompleteToEither G q w → G.Adj w u ∨ G.Adj w v := by
  obtain ⟨P, a, b, r, s, h, hP, hq⟩ := exists_holeWithAntipath hG hC h6 hu hv huv hQ h4 heven
  have hzP : ∀ w ∈ P, ¬ G.Adj z w := fun w hw =>
    have hw := (hP w).mp hw
    hzC w hw.1 hw.2.1 hw.2.2
  have hzq : VertexComplete G z {w | w ∈ q} := fun w hw => hzQ w (by simp [show w ∈ q from hw])
  have hzu := hzQ u (by simp)
  have hzv := hzQ v (by simp)
  have h' : EvenHoleWithAntipath G P u v a b q r s :=
    { h with
      notMem := fun w hw hwq => hzP w hw (hzq w hwq)
      odd_length := fun Z hZ hZa x I y hI hne hx hy hIP hxZ hyZ hno => by
        by_contra hodd
        have hI' : IsPathFrom G (x :: (I ++ [y])) x y :=
          ⟨hI, rfl, List.getLast?_concat (l := x :: I)⟩
        have hpos := List.length_pos_iff.mpr hne
        obtain ⟨w, hw, hzw⟩ := exists_interior_adj_of_odd_path hG hI'
          (by rw [pathLength_cons_append_singleton]; exact (Nat.not_odd_iff_even.mp hodd).add_one)
          (by rw [pathLength_cons_append_singleton]; omega) hZa
          (by rwa [interior_cons_append_singleton]) hxZ hyZ (hzq.mono hZ)
        exact hzP w (hIP w (by rwa [interior_cons_append_singleton] at hw)) hzw }
  simpa only [hP, hq, and_assoc, and_imp] using h'.subsingleton_of_no_completePair
    (fun A x B y D => false_of_completePair h hzu hzv hzP hzq)
    fun A x B y D =>
      false_of_completePair h.reverse hzv hzu (by simpa using hzP) (by simpa using hzq)

end PaperLib.PerfectGraph
