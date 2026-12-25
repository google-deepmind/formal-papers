/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Trajectory.Tail
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Trajectory.TerminalMiss
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.CrossedPairExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.StarAntipath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import Mathlib.Tactic.TypeStar

/-!
# Trajectories with more than one vertex after the first

Let `a-R-b` be an optimal banister for a right-sequence, and let `a :: w` be the trajectory of `a`.
This file proves statement 13.1 when `w` has more than one vertex and its last vertex `z` is a
right-star. No vertex of `R` other than `b` is complete to `w`, by the facts about antipaths between
stars. If `b` is not complete to `w`, then `R` is one edge, and `b` misses a vertex of `w` other
than `z`. This gives the second outcome.

## Main results

* `trajectoryConclusion_of_one_lt_length`: statement 13.1 in this case

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 13.1)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Finite V] {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ a b z : V}
  {R₀ x R w : List V} {i : ℕ}

/-- Let `a-R-b` be a banister, and let `w` have more than one vertex and end in a right-star `z`.
Suppose that no vertex of `R` is complete to `w`. Then every vertex of `R` complete to `w` without
`z` misses `z`, so it sees `a`, because `w` has odd length. So no edge of `R` is complete to `w`
without `z`, and `R` has length one. -/
private theorem pathLength_eq_one (hG : IsBerge G)
    (heven : ¬ ∃ s t P, IsEvenPrism G s t P)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀) (hx : IsRightSequence G A C B x)
    (hR : IsBanister G A C B a R b) (h : IsTrajectoryPath G (VertexComplete G · A) x a w z i)
    (hz : IsRightStar G A C B z) (hw : 1 < w.length)
    (hRw : ∀ r ∈ R, ¬ VertexComplete G r {y | y ∈ w}) : pathLength R = 1 := by
  have hS := hK.stepConnected
  have haR := hR.first_mem
  have haz : G.Adj a z := by
    by_contra haz
    have := h.isAntipathFrom.adj_ends_iff.mp
      ((G.compl_adj a z).mpr ⟨fun he => hR.ends_ne hS.left_nonempty
        (hR.eq_right_of_vertexComplete hS.right_nonempty haR (he ▸ hz.complete)), haz⟩)
    rw [pathLength_cons] at this
    omega
  have hadj : ∀ u ∈ R, VertexComplete G u ({y | y ∈ w} \ {z}) → G.Adj a u := by
    intro u hu huw
    by_contra hau
    have huz : ¬ G.Adj u z := fun huz => hRw u hu fun y hy => by
      by_cases hyz : y = z
      · exact hyz ▸ huz
      · exact huw y ⟨hy, hyz⟩
    refine Nat.not_even_iff_odd.mpr (h.odd_length hG hS hx hR.isLeftStar) (pathLength_cons a w ▸
      even_pathLength_of_witness hG haz huw (fun h => hau h.symm) huz h.isAntipathFrom
        fun y hy => h.mem_of_mem_interior hy)
  have hw' := h.isAntipathFrom.tail (by rw [List.length_cons]; omega)
  rcases hK.exists_completeEdge_of_odd_banister hG hR
      (odd_rungs_and_odd_banister G hG heven A C B hS a b R hR).2 hw'.connectedSet_sdiff_last
      fun y hy => h.complete hx hy.1 hy.2 with ⟨u, hu, v, hv, huv⟩ | hc | hc | hc
  · exact (huv.1.ne (hR.isPathFrom.eq_of_adj_head hu (hadj u hu huv.2.1) hv
      (hadj v hv huv.2.2))).elim
  · exact (G.irrefl (hadj a haR hc)).elim
  · exact hR.isPathFrom.adj_ends_iff.mp (hadj b hR.last_mem hc)
  · exact hc

/-- Let `G` be Berge with no even prism, take a strongly maximal staircase, let `a-R-b` be
`b`-optimal, and let `a :: w` be the trajectory of `a`. If `w` has more than one vertex and its last
vertex is a right-star, then the conclusion of statement 13.1 holds. -/
theorem trajectoryConclusion_of_one_lt_length (hG : IsBerge G)
    (heven : ¬ ∃ s t P, IsEvenPrism G s t P)
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀) (hx : IsRightSequence G A C B x)
    (hopt : BOptimalBanister G A C B x a R b i)
    (h : IsTrajectoryPath G (VertexComplete G · A) x a w z i) (hz : IsRightStar G A C B z)
    (hw : 1 < w.length) : TrajectoryConclusion G a R b w := by
  have hS := hK.stepConnected
  have hR := hopt.isBanister
  have hodd := h.odd_length hG hS hx hR.isLeftStar
  refine ⟨hodd, ?_⟩
  have hother : ∀ r ∈ R, VertexComplete G r {y | y ∈ w} → r = b := by
    intro r hr hrw
    by_contra hrb
    exact hK.not_complete_of_star_antipath hG heven hR hz h.isAntipathFrom
      (by rwa [pathLength_cons]) (h.complete_of_mem_interior hx) hr hrb
      fun y hy hya => hrw y ((List.mem_cons.mp hy).resolve_left hya)
  by_cases hbc : VertexComplete G b {y | y ∈ w}
  · exact Or.inl fun r hr => ⟨hother r hr, fun h => h ▸ hbc⟩
  have hR1 := pathLength_eq_one hG heven hK.toMaximalStaircase hx hR h hz hw
    fun r hr hc => hbc (hother r hr hc ▸ hc)
  -- `b` misses a vertex of `w` other than `z`, so the antipath up to it can be closed by `b`
  obtain ⟨y, hy, hyz, hby⟩ : ∃ y ∈ w, y ≠ z ∧ ¬ G.Adj b y := by
    by_contra! hbw'
    refine false_of_misses_only_last hG heven hK hx hopt hR1 h hz hw hbw' fun hbz =>
      hbc fun y hy => ?_
    by_cases hyz : y = z
    · exact hyz ▸ hbz
    · exact hbw' y hy hyz
  have hwne := List.ne_nil_of_mem h.last_mem
  have hdrop := h.isAntipathFrom.dropLast (by rw [List.length_cons]; omega)
  have hmem : ∀ y, y ∈ w.dropLast ↔ y ∈ w ∧ y ≠ z := fun _ => mem_dropLast_iff_of_nodup
    (List.nodup_cons.mp h.isAntipathFrom.nodup).2
    (List.getLast?_cons_of_ne_nil hwne ▸ h.isAntipathFrom.getLast?_eq)
  rw [List.dropLast_cons_of_ne_nil hwne] at hdrop
  obtain ⟨s, hs⟩ := hS.left_nonempty
  obtain ⟨t, ht, hst⟩ := hS.exists_not_adj_right hs
  have hcomp : ∀ y ∈ w.dropLast, VertexComplete G y (A ∪ B) := fun y hy =>
    h.complete hx ((hmem y).mp hy).1 ((hmem y).mp hy).2
  obtain ⟨m, hm, hm1, hmw, hanti⟩ := exists_even_antipath_prefix hG hR.isLeftStar hR.isRightStar
    (hR.isPathFrom.adj_ends_iff.mpr hR1) hdrop hs ht hst
    (fun y hy => (hcomp y hy s (Or.inl hs)).symm) (fun y hy => (hcomp y hy t (Or.inr ht)).symm)
    ⟨y, (hmem y).mpr ⟨hy, hyz⟩, hby⟩
  rw [List.length_dropLast] at hmw
  rw [List.dropLast_eq_take, List.take_take, min_eq_left hmw] at hanti
  exact Or.inr ⟨hR1, m, hm, hm1, by omega, hanti⟩

end PaperLib.PerfectGraph
