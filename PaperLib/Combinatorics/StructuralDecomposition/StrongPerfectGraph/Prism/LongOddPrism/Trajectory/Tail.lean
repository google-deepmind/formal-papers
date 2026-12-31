/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Trajectory.Birth
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Positions
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.StarAntipath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import Mathlib.Tactic.TypeStar

/-!
# The tail of a trajectory

Let `a` be a left-star and let `a :: w` be its trajectory along a right-sequence. The list `w` is
the tail of the trajectory. Its vertices are complete to `B`, and all but the last one are complete
to `A`. This file states the conclusion of statement 13.1, shows that `w` has odd length, and finds
the antipath in the second outcome of the statement.

## Main definitions

* `TrajectoryConclusion`: the conclusion of statement 13.1

## Main results

* `IsTrajectoryPath.odd_length`: the tail of the trajectory of a left-star has odd length
* `exists_even_antipath_prefix`: the antipath of the second outcome

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 13.1)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {x w : List V} {a b z : V} {i : ℕ}

/-- The tail `w` has odd length, and either `b` is the only vertex of `R` complete to `w`, or `R`
has length one and `a :: (w.take m ++ [b])` is an antipath for some even `m` with `1 ≤ m <
w.length`. -/
@[expose] def TrajectoryConclusion (G : SimpleGraph V) (a : V) (R : List V) (b : V)
    (w : List V) : Prop :=
  Odd w.length ∧
    ((∀ r ∈ R, (VertexComplete G r {u : V | u ∈ w} ↔ r = b)) ∨
      (pathLength R = 1 ∧
        ∃ m : ℕ, Even m ∧ 1 ≤ m ∧ m < w.length ∧
          IsAntipathList G (a :: (w.take m ++ [b]))))

namespace IsTrajectoryPath

/-- Every vertex of the tail of a trajectory along a right-sequence is complete to `B`. -/
theorem complete_right {P : V → Prop} (h : IsTrajectoryPath G P x a w z i)
    (hx : IsRightSequence G A C B x) {y : V} (hy : y ∈ w) : VertexComplete G y B :=
  hx.complete y (List.mem_of_mem_take (h.mem_take y hy))

/-- Every vertex of the tail of a trajectory except the last one is complete to `A ∪ B`. -/
theorem complete (h : IsTrajectoryPath G (VertexComplete G · A) x a w z i)
    (hx : IsRightSequence G A C B x) {y : V} (hy : y ∈ w) (hyz : y ≠ z) :
    VertexComplete G y (A ∪ B) :=
  vertexComplete_union.mpr ⟨h.prop y hy hyz, h.complete_right hx hy⟩

/-- An interior vertex of the trajectory is a vertex of the tail other than the last one. -/
theorem mem_of_mem_interior {P : V → Prop} (h : IsTrajectoryPath G P x a w z i) {y : V}
    (hy : y ∈ interior (a :: w)) : y ∈ w ∧ y ≠ z := by
  obtain ⟨hy, hya, hyz⟩ := h.isAntipathFrom.mem_interior_iff.mp hy
  exact ⟨(List.mem_cons.mp hy).resolve_left hya, hyz⟩

/-- Every interior vertex of the trajectory is complete to `A ∪ B`. -/
theorem complete_of_mem_interior (h : IsTrajectoryPath G (VertexComplete G · A) x a w z i)
    (hx : IsRightSequence G A C B x) : ∀ y ∈ interior (a :: w), VertexComplete G y (A ∪ B) :=
  fun _ hy => h.complete hx (h.mem_of_mem_interior hy).1 (h.mem_of_mem_interior hy).2

/-- The tail of a trajectory is an anticonnected set. -/
theorem anticonnectedSet {P : V → Prop} (h : IsTrajectoryPath G P x a w z i) :
    AnticonnectedSet G {y | y ∈ w} :=
  IsAntipathList.anticonnectedSet_setOf_mem <| h.isAntipathFrom.isPathList.tail <|
    Nat.succ_le_succ (List.length_pos_of_mem h.last_mem)

/-- The first vertex of a trajectory is not complete to the tail. -/
theorem not_vertexComplete {P : V → Prop} (h : IsTrajectoryPath G P x a w z i) :
    ¬ VertexComplete G a {y | y ∈ w} := by
  have hw := List.length_pos_of_mem h.last_mem
  have hadj := h.isAntipathFrom.adj_second (Nat.succ_le_succ hw)
  exact fun hc => hadj.2 (hc _ (List.getElem_mem hw))

/-- The tail of the trajectory of a left-star has odd length. -/
theorem odd_length (h : IsTrajectoryPath G (VertexComplete G · A) x a w z i) (hG : IsBerge G)
    (hS : StepConnected G A C B) (hx : IsRightSequence G A C B x) (ha : IsLeftStar G A C B a) :
    Odd w.length := by
  obtain ⟨s, hs, hzs⟩ := not_vertexComplete_iff.mp h.not_prop
  obtain ⟨t, ht, hst⟩ := hS.exists_not_adj_right hs
  have hint := h.complete_of_mem_interior hx
  exact pathLength_cons a w ▸ ha.odd_pathLength_of_antipath hG h.isAntipathFrom hs ht hst
    (fun h' => hzs h'.symm) (h.complete_right hx h.last_mem t ht).symm
    (fun y hy => (hint y hy s (Or.inl hs)).symm) fun y hy => (hint y hy t (Or.inr ht)).symm

end IsTrajectoryPath

/-- Let `a` be a left-star adjacent to the right-star `b`, and let `a :: w` be an antipath. Suppose
`w` is complete to two nonadjacent vertices `s ∈ A` and `t ∈ B`, and `b` misses some vertex of `w`.
Then the antipath up to the first such vertex, followed by `b`, is an antipath, and this vertex has
an even position in `w`. -/
theorem exists_even_antipath_prefix (hG : IsBerge G) (ha : IsLeftStar G A C B a)
    (hb : IsRightStar G A C B b) (hab : G.Adj a b) (hw : IsAntipathFrom G (a :: w) a z)
    {s t : V} (hs : s ∈ A) (ht : t ∈ B) (hst : ¬ G.Adj s t)
    (hsw : ∀ y ∈ w, G.Adj s y) (htw : ∀ y ∈ w, G.Adj t y) (hmiss : ∃ y ∈ w, ¬ G.Adj b y) :
    ∃ m : ℕ, Even m ∧ 1 ≤ m ∧ m ≤ w.length ∧ IsAntipathList G (a :: (w.take m ++ [b])) := by
  have hbw : b ∉ w := fun h => hb.anticomplete s (Or.inl hs) (hsw b h).symm
  obtain ⟨y, hy, hby⟩ := hmiss
  obtain ⟨m, hmin⟩ := exists_isLeast_positions (p := fun y => ¬ G.Adj b y)
    ⟨y, List.mem_cons_of_mem a hy, hby⟩
  have hm := lt_length_of_mem_positions hmin.1
  obtain ⟨hpre, hiff⟩ := hw.take_of_isLeast hmin
  rw [List.take_succ_cons] at hpre hiff
  have hbm : b ≠ (a :: w)[m] := fun h => (List.mem_cons.mp (h ▸ List.getElem_mem hm)).elim
    hab.ne' hbw
  have hQ : IsAntipathFrom G (a :: (w.take m ++ [b])) a b := IsAntipathFrom.concat hpre hbm hiff
  have hint : interior (a :: (w.take m ++ [b])) = w.take m := interior_cons_append_singleton a b _
  have hodd := ha.odd_pathLength_of_antipath hG hQ hs ht hst
    (fun h => hb.anticomplete s (Or.inl hs) h.symm) (hb.complete t ht).symm
    (fun y hy => hsw y (List.mem_of_mem_take (hint ▸ hy)))
    fun y hy => htw y (List.mem_of_mem_take (hint ▸ hy))
  have hmw : m ≤ w.length := Nat.lt_succ_iff.mp hm
  rw [pathLength_cons_append_singleton, List.length_take, min_eq_left hmw] at hodd
  refine ⟨m, by simpa [Nat.odd_add_one] using hodd, Nat.pos_of_ne_zero fun h0 => ?_, hmw,
    hQ.isPathList⟩
  subst h0
  exact (hiff a List.mem_cons_self).mpr rfl hab.symm

/-! ### Examples -/

/-- In the path `0-1-2-3`, the tail `[1]` has odd length, and `2` is the only vertex of the edge
`3-2` that is complete to it. -/
example : TrajectoryConclusion (SimpleGraph.pathGraph 4) 3 [3, 2] 2 [1] := by
  refine ⟨by decide, Or.inl ?_⟩
  unfold VertexComplete
  decide

end PaperLib.PerfectGraph
