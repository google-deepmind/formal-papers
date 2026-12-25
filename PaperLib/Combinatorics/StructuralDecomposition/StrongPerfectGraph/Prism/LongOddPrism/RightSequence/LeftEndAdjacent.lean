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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.RightSequence.EarlierBanister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.RightSequence.FirstMiss
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.SeparatedBanisters
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Trajectory.Birth
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Trajectory.OptimalBanister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Trajectory.Tail
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour

/-!
# Right-sequences see the left end

For a strongly maximal staircase, every term of a right-sequence is adjacent to the left end `a₀` of
the banister. Suppose this fails for a shortest right-sequence `x`. Then a banister with a left end
born before `a₀` has length one, since otherwise it would give a staircase for which the statement
fails on a shorter right-sequence. So some `r-b₀` is a `b₀`-optimal banister, and an odd path goes
from `r` through the interior of `R₀` to a right-star `z` that is a term. The vertex `z` is itself
the right end of an optimal banister `r'-z` with `r'` born before `r`. The trajectory of `r'` leads
to a contradiction with statement 13.1.

## Main results

* `rightSequence_adj_left_end`: every term is adjacent to `a₀`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 13.2)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V}

/-- Let `r-z` be a nonadjacent pair of a left-star and a right-star. Let `r'-z` be a `z`-optimal
banister of length one with `r'` nonadjacent to `r`. Then `r` does not see all terms up to the birth
of `r'`. Otherwise `r` is complete to the tail `w` of the trajectory of `r'`. If `z` is complete to
`w` as well, then the path `z-r'-a-r` for some `a ∈ A` that misses a vertex of `w` contradicts the
theorem of Roussel and Rubio. If not, then by statement 13.1 the vertices `r'` and `z` are joined by
an antipath of odd length whose interior is in `w`, and `r` closes it to an odd antihole. -/
private theorem BOptimalBanister.false_of_nonadjacent [Finite V] (hG : OneBreakerFree G)
    {a₀ b₀ r r' z : V} {R₀ R' x : List V} {j : ℕ} (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (hx : IsRightSequence G A C B x) (hopt : BOptimalBanister G A C B x r' R' z j)
    (hR' : pathLength R' = 1) (hr : IsLeftStar G A C B r) (hrz : ¬ G.Adj r z) (hrr' : ¬ G.Adj r r')
    (hrx : ∀ y ∈ x.take (j + 1), G.Adj r y) : False := by
  have hban := hopt.isBanister
  have hz := hban.isRightStar
  have hr' := hban.isLeftStar
  have hS := hK.stepConnected
  have hr'z : G.Adj r' z := hban.isPathFrom.adj_ends_iff.mpr hR'
  obtain ⟨w, u, h⟩ := hx.exists_isTrajectoryPath (P := (VertexComplete G · A)) (fun _ h => h)
    (hx.leftStar_notMem hS.right_nonempty hr') hopt.isBirth
  have hrw : VertexComplete G r {y | y ∈ w} := fun y hy => hrx y (h.mem_take y hy)
  have hrz' : r ≠ z := by rintro rfl; exact hrr' hr'z.symm
  have hne : r ≠ r' := by rintro rfl; exact hrz hr'z
  obtain ⟨-, h' | ⟨-, m, hm, -, hmw, hanti⟩⟩ :=
    trajectoryConclusion_of_isTrajectoryPath hG hK hx hopt h
  · obtain ⟨hr'R, hzR⟩ := hban.isPathFrom.ends_mem
    obtain ⟨a, ha, hau⟩ := not_vertexComplete_iff.mp h.not_prop
    obtain ⟨b, hb, hab⟩ := hS.exists_not_adj_right ha
    have hza : ¬ G.Adj z a := hz.anticomplete a (Or.inl ha)
    have hP : IsPathFrom G [z, r', a, r] z r :=
        ⟨isPathList_four_iff.mpr ⟨hr'z.symm, hr'.complete a ha, (hr.complete a ha).symm, hza,
        fun h => hrz h.symm, fun h => hrr' h.symm⟩, rfl, rfl⟩
    obtain ⟨y, hy, hby⟩ := exists_interior_adj_of_odd_path hG.isBerge hP (by decide : Odd 3)
      (by decide : 2 ≤ 3) h.anticonnectedSet (List.forall_mem_cons.mpr
        ⟨fun hc => hr'z.ne ((h' r' hr'R).mp hc), List.forall_mem_singleton.mpr
          fun hc => hau (hc u h.last_mem).symm⟩)
      ((h' z hzR).mpr rfl) hrw (z := b) fun y hy => (h.complete_right hx hy b hb).symm
    rcases List.mem_pair.mp hy with rfl | rfl
    · exact hr'.anticomplete b (Or.inl hb) hby.symm
    · exact hab hby.symm
  · have := even_pathLength_of_witness hG.isBerge hr'z hrw hrr' hrz ⟨hanti, rfl,
      by rw [← List.cons_append, List.getLast?_concat]⟩ fun y hy => by
        rw [interior_cons_append_singleton] at hy
        exact List.mem_of_mem_take hy
    rw [pathLength_cons_append_singleton, List.length_take_of_le hmw.le] at this
    exact Nat.not_even_iff_odd.mpr hm.add_one this

/-- Suppose `G` is Berge with no appearance of `K₄`, no even prism, no 1-breaker and no 2-breaker.
For a strongly maximal staircase with banister `a₀-R₀-b₀`, every term of a right-sequence is
adjacent to `a₀`. This is statement 13.2 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem rightSequence_adj_left_end [Finite V] (hG : TwoBreakerFree G) {a₀ b₀ : V} {R₀ x : List V}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀) (hx : IsRightSequence G A C B x) :
    ∀ v ∈ x, G.Adj v a₀ := by
  induction hn : x.length using Nat.strong_induction_on generalizing a₀ b₀ R₀ x with
  | _ n ih =>
  subst hn
  by_contra hcon
  push Not at hcon
  obtain ⟨v, hv, hva⟩ := hcon
  obtain ⟨i, hi⟩ := exists_isBirth ⟨v, hv, fun h => hva h.symm⟩
  have hS := hK.stepConnected
  have hban := hK.isBanister
  -- a banister whose left end is born before `a₀` has length one
  have hone : ∀ {a b : V} {R : List V} {j : ℕ}, IsBanister G A C B a R b → IsBirth G x a j →
      j < i → pathLength R = 1 := fun {a b R j} hR hj hji => by
    by_contra h1
    obtain ⟨k, hk⟩ := (odd_rungs_and_odd_banister G hG.isBerge hG.not_isEvenPrism A C B hS a b
      R hR).2
    have hi := hi.lt_length
    exact hj.not_adj (ih _ (by grind) (a₀ := a) (R₀ := R) (b₀ := b)
      ⟨⟨⟨hS, hR, by omega⟩, hK.not_ssubset⟩, hK.nonempty_or_not_ssubset⟩ (hx.take (j + 1)) rfl x[j]
      (mem_take_succ_iff_exists_getElem.mpr ⟨j, hj.lt_length, le_rfl, rfl⟩)).symm
  obtain ⟨r, R, j, hopt, hji⟩ := hx.exists_earlier_banister hG hK hi
  obtain ⟨z, P, hzx, hz, hrz, hP, hPodd, hPint⟩ := hopt.exists_odd_path hG hK hx
    (hone hopt.isBanister hopt.isBirth hji) fun y hy =>
      (hi.adj_of_mem_take y (List.take_subset_take_left x (by omega) hy)).symm
  obtain ⟨n, r', R', j', hn, -, hj'n, hopt'⟩ := hx.exists_optimalBanister hzx fun y hy =>
    hz.anticomplete y (Or.inl hy)
  have hbirth := hopt'.isBirth.of_take
  have hsep := hopt.separated hS.left_nonempty hban hopt'.isBanister hbirth (by omega)
  refine hopt'.false_of_nonadjacent hG.toOneBreakerFree hK (hx.take n)
    (hone hopt'.isBanister hbirth (by omega)) hopt.isBanister.isLeftStar hrz (fun hrr' => ?_)
    fun y hy => ?_
  · -- `r'` sees the two ends of `P` and misses its interior
    have hr'z : G.Adj r' z := hopt'.isBanister.isPathFrom.adj_ends_iff.mpr
      (hone hopt'.isBanister hbirth (by omega))
    refine Nat.not_even_iff_odd.mpr hPodd (even_pathLength_of_common_neighbour hG.isBerge hP hrz
      hrr'.symm hr'z fun y hy h => ?_)
    obtain ⟨hyR, hya, -⟩ := hban.isPathFrom.mem_interior_iff.mp (hPint y hy)
    exact (hsep y hyR hya r' hopt'.isBanister.first_mem hr'z.ne).2 h.symm
  · rw [List.take_take] at hy
    exact hopt.isBirth.adj_of_mem_take y (List.take_subset_take_left x (by omega) hy)

end PaperLib.PerfectGraph
