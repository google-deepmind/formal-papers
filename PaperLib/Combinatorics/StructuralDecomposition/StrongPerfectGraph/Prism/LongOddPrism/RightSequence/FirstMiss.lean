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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BreakerFree
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.SeparatedBanisters
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Trajectory.OptimalBanister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Trajectory.Tail
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.DiagonalAntipath.StarEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.VertexClassification.ExactlyOneCase

/-!
# The first term of a right-sequence that misses the left end

Take a strongly maximal staircase with banister `a₀-R₀-b₀` and a right-sequence `x` with a term that
misses `a₀`. The first such term `v` is the birth of `a₀`. This file shows that `v` is a right-star.
Then it shows that some banister that ends in `b₀` has a left end that is born earlier than `a₀`.

The tool is the trajectory for the property of being left-diagonal. The terms that see `a₀` are
right-diagonal, so this trajectory is a diagonal antipath, and statement 12.5 says that its ends
are stars.

## Main results

* `LeftDiagonal.exists_isTrajectoryPath`: a trajectory through terms that see `a₀` joins two stars
* `IsRightSequence.exists_earlier_banister`: some banister ends in `b₀` and has a left end that is
  born before `a₀`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 13.2)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ v : V} {R₀ x : List V} {i : ℕ}

/-- Let `G` be Berge with no appearance of `K₄`, no even prism, no 1-breaker and no 2-breaker, and
take a strongly maximal staircase with banister `a₀-R₀-b₀` and a right-sequence `x`. Let `v` be a
left-diagonal vertex that is not right-diagonal and not a term of `x`. Suppose the terms up to the
birth `x[i]` of `v` see `a₀`. Take the trajectory of `v` for the property of being left-diagonal.
Then `v` is a left-star, and the last vertex of the trajectory is a right-star. -/
theorem LeftDiagonal.exists_isTrajectoryPath [Finite V] (hG : TwoBreakerFree G)
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀) (hx : IsRightSequence G A C B x)
    (hv : LeftDiagonal G A C B R₀ b₀ v) (hvr : ¬ RightDiagonal G A C B a₀ R₀ v) (hvx : v ∉ x)
    (hi : IsBirth G x v i) (hxa : ∀ y ∈ x.take (i + 1), G.Adj y a₀) :
    ∃ (w : List V) (z : V), IsTrajectoryPath G (LeftDiagonal G A C B R₀ b₀) x v w z i ∧
      IsLeftStar G A C B v ∧ IsRightStar G A C B z := by
  obtain ⟨w, z, h⟩ := hx.exists_isTrajectoryPath
    (P := LeftDiagonal G A C B R₀ b₀) (fun y hy a ha => hy.complete a (Or.inl ha)) hvx hi
  have hw : ∀ y ∈ w, RightDiagonal G A C B a₀ R₀ y := fun y hy =>
    hK.rightDiagonal (h.complete_right hx hy) (hxa y (h.mem_take y hy))
  refine ⟨w, z, h, stars_of_diagonal_antipath hG hK ⟨h.isAntipathFrom,
    fun y hy => ?_, ⟨hv, hvr⟩, hw z h.last_mem, h.not_prop⟩⟩
  obtain ⟨hyw, hyz⟩ := h.mem_of_mem_interior hy
  exact ⟨h.prop y hyw hyz, hw y hyw⟩

namespace IsRightSequence

/-- The first term `v` of a right-sequence that misses the left end `a₀` of a strongly maximal
staircase is a right-star. Otherwise `v` is major. It misses `a₀`, so it is left-diagonal, and the
trajectory of `v` shows that `v` is a left-star. But `v` is complete to `B`. -/
private theorem isRightStar_of_isBirth [Finite V] (hG : TwoBreakerFree G)
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀) (hx : IsRightSequence G A C B x)
    (hi : IsBirth G x a₀ i) (hv : x[i]? = some v) : IsRightStar G A C B v := by
  obtain ⟨hix, rfl⟩ := List.getElem?_eq_some_iff.mp hv
  have hB := hx.complete _ (List.getElem_mem hix)
  by_cases hb₀ : x[i] = b₀
  · exact hb₀ ▸ hK.isBanister.isRightStar
  refine (isRightStar_or_major_of_vertexComplete hG.toOneBreakerFree hK.toMaximalStaircase
    (hK.notMem_of_vertexComplete_right hB hb₀) hB).resolve_right fun hmaj => ?_
  have hnr : ¬ RightDiagonal G A C B a₀ R₀ x[i] := fun h =>
    hi.not_adj (h.complete a₀ (Or.inr rfl)).symm
  have hl := (hmaj.diagonal hG hK).resolve_right hnr
  obtain ⟨j, hj⟩ := exists_isBirth (hx.exists_not_adj i hix fun a ha => hl.complete a (Or.inl ha))
  obtain ⟨-, -, -, hstar, -⟩ := hl.exists_isTrajectoryPath hG hK (hx.take i) hnr
    (fun h => hi.not_adj (hi.adj_of_mem_take _ h)) hj
    fun y hy => (hi.adj_of_mem_take y (List.mem_of_mem_take hy)).symm
  obtain ⟨b, hb⟩ := hK.stepConnected.right_nonempty
  exact hstar.anticomplete b (Or.inl hb) (hB b hb)

/-- Let `G` be Berge with no appearance of `K₄`, no even prism, no 1-breaker and no 2-breaker, and
take a strongly maximal staircase with banister `a₀-R₀-b₀` and a right-sequence `x`. Let `a₀` be
born at the term `x[i]`. Then some `b₀`-optimal banister has a left end that is born before `x[i]`.

Otherwise `a₀-R₀-b₀` is `b₀`-optimal. By statement 13.1 the vertex `x[i]` sees exactly `b₀` on `R₀`.
It is a right-star, so it is the right end of a banister whose left end is born earlier. The two
banisters are separated, and they enlarge the staircase. -/
theorem exists_earlier_banister [Finite V] (hG : TwoBreakerFree G)
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀) (hx : IsRightSequence G A C B x)
    (hi : IsBirth G x a₀ i) :
    ∃ (r : V) (R : List V) (j : ℕ), BOptimalBanister G A C B x r R b₀ j ∧ j < i := by
  have hban := hK.isBanister
  obtain ⟨r, R, j, hopt⟩ := PerfectGraph.exists_optimalBanister
    ⟨a₀, R₀, hban, x[i]'hi.lt_length, List.getElem_mem hi.lt_length, hi.not_adj⟩
  refine ⟨r, R, j, hopt, (hopt.le_birth a₀ R₀ i hban hi).lt_of_ne ?_⟩
  rintro rfl
  obtain ⟨v, hv⟩ : ∃ v, x[j]? = some v := ⟨_, List.getElem?_eq_getElem hi.lt_length⟩
  have hstar := hx.isRightStar_of_isBirth hG hK hi hv
  have hopt₀ : BOptimalBanister G A C B x a₀ R₀ b₀ j := ⟨hban, hi, hopt.le_birth⟩
  obtain ⟨a, ha⟩ := hK.stepConnected.left_nonempty
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hv
  have hmem : x[j] ∈ x.take (j + 1) :=
    mem_take_succ_iff_exists_getElem.mpr ⟨j, hj, le_rfl, rfl⟩
  have h : IsTrajectoryPath G (VertexComplete G · A) x a₀ [x[j]] x[j] j := {
    isAntipathFrom := isPathFrom_pair ⟨fun h =>
      hx.leftStar_notMem hK.stepConnected.right_nonempty hban.isLeftStar
        (h ▸ List.getElem_mem hj), hi.not_adj⟩
    mem_take := by simpa using hmem
    last_mem := List.mem_singleton_self _
    prop := fun y hy hne => absurd (List.mem_singleton.mp hy) hne
    not_prop := fun h => hstar.anticomplete a (Or.inl ha) (h a ha) }
  have hsee : ∀ y ∈ R₀, (G.Adj y x[j] ↔ y = b₀) := by
    rcases (trajectoryConclusion_of_isTrajectoryPath hG.toOneBreakerFree hK hx hopt₀ h).2 with
      h' | ⟨-, m, -, h1, hm, -⟩
    · simpa [VertexComplete] using h'
    · rw [List.length_singleton] at hm; omega
  obtain ⟨n, r', Q, j', hn, -, hj', hopt'⟩ := hx.exists_optimalBanister hmem fun y hy =>
    hstar.anticomplete y (Or.inl hy)
  exact hK.false_of_separated hG.isBerge hG.not_isEvenPrism hopt'.isBanister (hopt₀.separated
    ⟨a, ha⟩ hban hopt'.isBanister hopt'.isBirth.of_take (by omega)) hsee

end IsRightSequence

end PaperLib.PerfectGraph
