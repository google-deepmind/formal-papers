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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.TypeStar

/-!
# Reordering a path of length three

If `u-x-y-v` is a path, then `x-v-u-y` is an antipath. So a path pair is also an antipath pair.

## Main results

* `antipath_of_path_three`: the reordered antipath

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- **Reordering a path of length `3` into an antipath of length `3`.**  If `p = u-x-y-v` is a
path of `G` then `x-v-u-y` is an antipath of `G`, its ends `x, y` being the interior of `p` and
its interior being the two ends `v, u` of `p`. -/
theorem antipath_of_path_three {G : SimpleGraph V} {p : List V} {u v : V}
    (hp : IsPathFrom G p u v) (h3 : pathLength p = 3) :
    ∃ x y : V, G.Adj x y ∧ x ∈ interior p ∧ y ∈ interior p ∧
      IsAntipathFrom G [x, v, u, y] x y := by
  have hl : IsPathList G p := hp.isPathList
  have hlen : p.length = 4 := by
    have h := length_eq_pathLength_add_one hl
    omega
  obtain ⟨a, b, c, d, rfl⟩ := length_eq_four hlen
  have ha : a = u := by simpa using hp.head?_eq
  have hd : d = v := by simpa using hp.getLast?_eq
  -- the three edges of the path
  have e01 : G.Adj a b := by
    have h := (path_adj_iff hl (i := 0) (j := 1)
      (by simp) (by simp)).mpr (Or.inl rfl)
    simpa using h
  have e12 : G.Adj b c := by
    have h := (path_adj_iff hl (i := 1) (j := 2)
      (by simp) (by simp)).mpr (Or.inl rfl)
    simpa using h
  have e23 : G.Adj c d := by
    have h := (path_adj_iff hl (i := 2) (j := 3)
      (by simp) (by simp)).mpr (Or.inl rfl)
    simpa using h
  -- the three non-edges of the path
  have n02 : ¬ G.Adj a c := by
    intro h
    have h' := (path_adj_iff hl (i := 0) (j := 2)
      (by simp) (by simp)).mp (by simpa using h)
    omega
  have n03 : ¬ G.Adj a d := by
    intro h
    have h' := (path_adj_iff hl (i := 0) (j := 3)
      (by simp) (by simp)).mp (by simpa using h)
    omega
  have n13 : ¬ G.Adj b d := by
    intro h
    have h' := (path_adj_iff hl (i := 1) (j := 3)
      (by simp) (by simp)).mp (by simpa using h)
    omega
  have hnd : ([a, b, c, d] : List V).Nodup := hl.nodup
  have hnd' : ([b, d, a, c] : List V).Nodup := by
    have hperm : ([a, b, c, d] : List V).Perm [b, d, a, c] := by
      trans [b, a, c, d]
      · exact List.Perm.swap _ _ _
      · exact List.Perm.cons _ ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans
          (List.Perm.swap _ _ _))
    exact hperm.nodup_iff.mp hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    or_false, not_or] at hnd
  -- `x-v-u-y` = `b-d-a-c` is a path of `Ḡ`
  have hpath : IsPathList Gᶜ [b, d, a, c] := by
    refine isPathList_four hnd' ?_ ?_ ?_ ?_ ?_ ?_
    · exact (SimpleGraph.compl_adj G b d).mpr ⟨hnd.2.1.2, n13⟩
    · exact (SimpleGraph.compl_adj G d a).mpr ⟨fun h => hnd.1.2.2 h.symm, fun h => n03 h.symm⟩
    · exact (SimpleGraph.compl_adj G a c).mpr ⟨hnd.1.2.1, n02⟩
    · exact fun h => ((SimpleGraph.compl_adj G b a).mp h).2 e01.symm
    · exact fun h => ((SimpleGraph.compl_adj G b c).mp h).2 e12
    · exact fun h => ((SimpleGraph.compl_adj G d c).mp h).2 e23.symm
  refine ⟨b, c, e12, by simp [interior], by simp [interior], ?_⟩
  rw [← ha, ← hd]
  exact ⟨hpath, by simp, by simp⟩

end PaperLib.PerfectGraph
