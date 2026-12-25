/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BreakerFree
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.RightSequence.FirstMiss
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.RightSequence.StarsAcrossBanister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Trajectory.Birth
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Trajectory.OptimalBanister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Trajectory.Tail
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.StarAntipath

/-!
# The trajectory of the earlier left end

Take a strongly maximal staircase with banister `a₀-R₀-b₀` and a right-sequence `x`. Let `r-b₀` be a
`b₀`-optimal banister of length one whose left end `r` is born before `a₀`. The trajectory of `r` is
an antipath through terms that see `a₀`, so its last vertex `z` is a right-star. This file shows
that `a₀` and `b₀` are complete to the trajectory. Then an odd path joins `r` to `z` through the
interior of `R₀`.

## Main results

* `BOptimalBanister.exists_odd_path`: an odd path joins `r` to a right-star `z` through the interior
  of `R₀`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 13.2)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ r : V} {R₀ R x : List V} {j : ℕ}

/-- Let `r-b₀` be a `b₀`-optimal banister of length one, and suppose that the terms up to the birth
of `r` see `a₀`. Then the trajectory of `r` ends in a right-star, and `b₀` is complete to it. The
vertex `r` is left-diagonal. So by statement 12.5 the first vertex of the trajectory that is not
left-diagonal is a right-star, and it is the last one. By statement 13.1 the vertex `b₀` sees the
last one as well. -/
private theorem BOptimalBanister.exists_star_trajectoryPath [Finite V] (hG : TwoBreakerFree G)
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀) (hx : IsRightSequence G A C B x)
    (hopt : BOptimalBanister G A C B x r R b₀ j) (hR : pathLength R = 1)
    (hxa : ∀ y ∈ x.take (j + 1), G.Adj y a₀) :
    ∃ (w : List V) (z : V), IsTrajectoryPath G (VertexComplete G · A) x r w z j ∧
      IsRightStar G A C B z ∧ VertexComplete G b₀ {y | y ∈ w} := by
  have hr := hopt.isBanister.isLeftStar
  have hrb : G.Adj r b₀ := hopt.isBanister.isPathFrom.adj_ends_iff.mpr hR
  obtain ⟨a, ha⟩ := hK.stepConnected.left_nonempty
  obtain ⟨b, hb⟩ := hK.stepConnected.right_nonempty
  obtain ⟨w, z, h, -, hz⟩ := (hK.leftDiagonal hr.complete hrb).exists_isTrajectoryPath hG hK hx
    (fun h => hr.anticomplete b (Or.inl hb) (h.complete b (Or.inl hb)))
    (hx.leftStar_notMem ⟨b, hb⟩ hr) hopt.isBirth hxa
  have hb₀ : ∀ y ∈ w, y ≠ z → G.Adj b₀ y := fun y hy hyz =>
    ((h.prop y hy hyz).complete b₀ (Or.inr rfl)).symm
  replace h : IsTrajectoryPath G (VertexComplete G · A) x r w z j := {
    isAntipathFrom := h.isAntipathFrom
    mem_take := h.mem_take
    last_mem := h.last_mem
    prop := fun y hy hyz a ha => (h.prop y hy hyz).complete a (Or.inl ha)
    not_prop := fun h => hz.anticomplete a (Or.inl ha) (h a ha) }
  refine ⟨w, z, h, hz, ?_⟩
  rcases (trajectoryConclusion_of_isTrajectoryPath hG.toOneBreakerFree hK hx hopt h).2 with
    h' | ⟨-, m, -, h1, hm, hanti⟩
  · exact (h' b₀ hopt.isBanister.last_mem).mpr rfl
  · -- the vertex before `b₀` on the antipath of the second outcome is not the last vertex of `w`
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hk : Gᶜ.Adj w[k] b₀ := by
      simpa [hm.le] using hanti.adj_succ (i := k + 1) (by
          simp only [List.length_cons, List.length_append, List.length_take, List.length_nil,
            zero_add, Order.lt_add_one_iff, add_le_add_iff_right, Order.add_one_le_iff, lt_min_iff,
            lt_add_iff_pos_right, Order.lt_one_iff, true_and]
          omega)
    have hkz : (r :: w)[k + 1]'(by
        simp only [List.length_cons, Order.lt_add_one_iff, Order.add_one_le_iff]
        omega) = z := by_contra fun hne =>
      hk.2 (hb₀ _ (List.getElem_mem _) hne).symm
    have := h.isAntipathFrom.nodup.getElem_inj_iff.mp
      (hkz.trans (getElem_last_of_getLast? h.isAntipathFrom.getLast?_eq (Nat.succ_pos _)).symm)
    rw [List.length_cons] at this
    omega

/-- Let `G` be Berge with no appearance of `K₄`, no even prism, no 1-breaker and no 2-breaker, and
take a strongly maximal staircase with banister `a₀-R₀-b₀` and a right-sequence `x`. Let `r-b₀` be a
`b₀`-optimal banister of length one, and suppose that the terms up to the birth of `r` see `a₀`.
Then some odd path goes from `r` through the interior of `R₀` to a right-star that is one of these
terms.

To see this, take the trajectory of `r`. It is an antipath from `r` to a right-star, and `b₀` is
complete to it. The vertex `a₀` sees `r`, since otherwise the trajectory and two edges of the
complement from a vertex of `A` through `b₀` to `a₀` form an antihole of odd length. -/
theorem BOptimalBanister.exists_odd_path [Finite V] (hG : TwoBreakerFree G)
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀) (hx : IsRightSequence G A C B x)
    (hopt : BOptimalBanister G A C B x r R b₀ j) (hR : pathLength R = 1)
    (hxa : ∀ y ∈ x.take (j + 1), G.Adj y a₀) :
    ∃ (z : V) (P : List V), z ∈ x.take (j + 1) ∧ IsRightStar G A C B z ∧ ¬ G.Adj r z ∧
      IsPathFrom G P r z ∧ Odd (pathLength P) ∧ ∀ y ∈ interior P, y ∈ interior R₀ := by
  obtain ⟨w, z, h, hz, hb₀⟩ := hopt.exists_star_trajectoryPath hG hK hx hR hxa
  have hr := hopt.isBanister.isLeftStar
  have hban := hK.isBanister
  have hrb : G.Adj r b₀ := hopt.isBanister.isPathFrom.adj_ends_iff.mpr hR
  have hint := h.complete_of_mem_interior hx
  have hodd := odd_pathLength_of_star_antipath hG.isBerge hK.stepConnected hr hz
    h.isAntipathFrom hint
  have ha₀w : ∀ y ∈ w, G.Adj a₀ y := fun y hy => (hxa y (h.mem_take y hy)).symm
  have hb₀T : VertexComplete G b₀ {y | y ∈ r :: w} := List.forall_mem_cons.mpr ⟨hrb.symm, hb₀⟩
  obtain ⟨a, ha⟩ := hK.stepConnected.left_nonempty
  -- the antipaths `r-w` and `a-b₀-a₀` show that `a₀` sees `r`
  have ha₀r : G.Adj a₀ r := by
    by_contra hn
    have hR₃ := hK.three_le_length
    have ha₀b₀ := hban.isPathFrom.not_adj_of_two_le_pathLength (by omega)
    have hab : ¬ G.Adj a b₀ := fun hadj => hban.isRightStar.anticomplete a (Or.inl ha) hadj.symm
    have hQ : IsAntipathFrom G [a, b₀, a₀] a a₀ := IsAntipathFrom.cons
      (isPathFrom_pair ⟨(hban.ends_ne ⟨a, ha⟩).symm, fun hadj => ha₀b₀ hadj.symm⟩)
      (fun he => hban.isRightStar.notMem (he ▸ Or.inl (Or.inl ha)))
      (by simp [hab, (hban.isLeftStar.complete a ha).symm, hban.ends_ne ⟨a, ha⟩])
    have heven' := even_add_pathLength_of_antipaths_missing_ends hG.isBerge (Y := {y | y ∈ r :: w})
      h.isAntipathFrom (fun _ hy => hy) hQ (List.forall_mem_singleton.mpr hb₀T)
      (fun y hy => ha₀w y ((List.mem_cons.mp hy.1).resolve_left hy.2))
      (fun y hy => (List.mem_cons.mp hy.1).elim (fun he => he ▸ (hr.complete a ha).symm)
        fun hyw => (h.prop y hyw hy.2 a ha).symm)
      hn (fun hadj => hz.anticomplete a (Or.inl ha) hadj.symm) (by simp)
    exact Nat.not_even_iff_odd.mpr hodd (by simpa [pathLength, Nat.even_add] using heven')
  obtain ⟨hrz, P, hP⟩ := hK.exists_odd_path_of_star_antipath hG.isBerge hG.not_isEvenPrism hr hz
    h.isAntipathFrom hint (List.forall_mem_cons.mpr ⟨ha₀r, ha₀w⟩) hb₀T
  exact ⟨z, P, h.mem_take z h.last_mem, hz, hrz, hP⟩

end PaperLib.PerfectGraph
