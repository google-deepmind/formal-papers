/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Trajectory.Tail
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BreakerFree
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Trajectory.LastSeesLeft
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Trajectory.LongTail
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Trajectory.SingleTailVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.VertexClassification.ExactlyOneCase
import Mathlib.Tactic.TypeStar

/-!
# Optimal banisters and trajectories

Let `a-R-b` be an optimal banister for a right-sequence, and let `a :: w` be the trajectory of `a`.
This file proves statement 13.1. The list `w` has odd length, and either `b` is the only vertex of
`R` complete to `w`, or `R` has length one and an initial part of `a :: w` followed by `b` is an
antipath of odd length. The proof is by induction on the length of the right-sequence.

## Main results

* `trajectoryConclusion_of_isTrajectoryPath`: statement 13.1 for the antipath given by a trajectory
* `trajectoryConclusion_of_optimal_banister`: statement 13.1

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 13.1)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be Berge with no appearance of `K₄`, no even prism and no 1-breaker. Take a strongly
maximal staircase, a right-sequence `x` and a `b`-optimal banister `a-R-b`, and let `a :: w` be the
trajectory of `a`. Then the conclusion of statement 13.1 holds. The proof is by induction on the
length of `x`. The last vertex `z` of `w` has a neighbour in `A`, or it is a right-star. -/
theorem trajectoryConclusion_of_isTrajectoryPath [Finite V] {G : SimpleGraph V}
    (hG : OneBreakerFree G) {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀) {x : List V} (hx : IsRightSequence G A C B x)
    {a b z : V} {R w : List V} {i : ℕ} (hopt : BOptimalBanister G A C B x a R b i)
    (h : IsTrajectoryPath G (VertexComplete G · A) x a w z i) : TrajectoryConclusion G a R b w := by
  induction hn : x.length using Nat.strong_induction_on generalizing x a b z R w i with
  | _ n ih =>
    subst hn
    by_cases hzA : ∃ y ∈ A, G.Adj z y
    · exact trajectoryConclusion_of_last_adj_left hG.isBerge hG.not_isEvenPrism
        hK.toMaximalStaircase hx hopt.isBanister h
        (h.right_end_notMem hx hopt) hzA
    have hzB := h.complete_right hx h.last_mem
    have hz : IsRightStar G A C B z := by
      by_cases hzb : z = b₀
      · exact hzb ▸ hK.isBanister.isRightStar
      · exact (isRightStar_or_major_of_vertexComplete hG hK.toMaximalStaircase
          (hK.notMem_of_vertexComplete_right hzB hzb) hzB).resolve_right
          fun hmaj => hzA hmaj.exists_adj_left
    rcases (Nat.one_le_iff_ne_zero.mpr
      (List.length_pos_of_mem h.last_mem).ne').eq_or_lt' with hw | hw
    · exact trajectoryConclusion_of_length_one hG.isBerge hG.not_isEvenPrism hK.stepConnected hx
        hopt h hz hw
        fun n hn r Q j t y hQ ht => ih _ (by rw [List.length_take]; omega) (hx.take n) hQ ht rfl
    · exact trajectoryConclusion_of_one_lt_length hG.isBerge hG.not_isEvenPrism hK hx hopt h hz hw

/-- Suppose `G` is Berge with no appearance of `K₄`, no even prism and no 1-breaker. Let the
staircase be strongly maximal, let `x` be a right-sequence, let `a-R-b` be a `b`-optimal banister,
and let `a :: w` be the trajectory of `a`. Then `w` has odd length, and either `b` is the only
vertex of `R` complete to `w`, or `R` has length one and `a :: (w.take m ++ [b])` is an antipath for
some even `m` with `1 ≤ m < w.length`. This is statement 13.1 of Chudnovsky, Robertson, Seymour and
Thomas (2006), where the graph also has no 2-breaker. -/
theorem trajectoryConclusion_of_optimal_banister [Finite V] (G : SimpleGraph V)
    (hG : OneBreakerFree G) (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀) (x : List V) (hx : IsRightSequence G A C B x)
    (a b : V) (R : List V) (i : ℕ) (hopt : BOptimalBanister G A C B x a R b i) (w : List V)
    (htraj : IsTrajectory G (VertexComplete G · A) x (a :: w)) :
    Odd w.length ∧
      ((∀ r ∈ R, (VertexComplete G r {u : V | u ∈ w} ↔ r = b)) ∨
        (pathLength R = 1 ∧
          ∃ m : ℕ, Even m ∧ 1 ≤ m ∧ m < w.length ∧
            IsAntipathList G (a :: (w.take m ++ [b])))) := by
  have ha := hopt.isBanister.isLeftStar
  obtain ⟨z, h⟩ := htraj.isTrajectoryPath hx (fun _ h => h)
    (hx.leftStar_notMem hK.stepConnected.right_nonempty ha) ha.complete hopt.isBirth
  exact trajectoryConclusion_of_isTrajectoryPath hG hK hx hopt h

end PaperLib.PerfectGraph
