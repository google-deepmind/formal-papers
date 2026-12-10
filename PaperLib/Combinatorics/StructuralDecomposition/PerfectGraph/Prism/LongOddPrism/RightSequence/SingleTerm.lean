/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.OptimalTrajectoryData
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.NoCompleteInterior
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.NoLeap
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.NoShortAntipath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.RightEndComplete
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.RightSequenceFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.OddPathLeap
import Mathlib.Tactic.TypeStar

/-!
# The trajectory has one term

Under the facts established so far, the trajectory of `r` has exactly one vertex after `r`. The
Roussel–Rubio lemma for the old banister gives three outcomes, and each is ruled out when the
trajectory is longer.

## Main results

* `trajectory_length_one`: the tail of the trajectory has one vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let the staircase `(A, C, B)` with banister `a₀-R₀-b₀` be strongly maximal, let `x` be a
right-sequence, and let `x[i]` be its first term not adjacent to `a₀`, with the data of
`OptimalTrajectoryData`. If `b₀` is complete to the tail, `a₀` sees `r`, and the last trajectory
vertex is a right star, then the tail has exactly one vertex. -/
theorem trajectory_length_one [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V),
      IsEvenPrism G s t R₁ R₂ R₃)
    {A C B : Set V} {a₀ b₀ : V} {R₀ x : List V} {i : ℕ}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (d : OptimalTrajectoryData G A C B a₀ b₀ R₀ x i)
    (hbW : VertexComplete G b₀ {z : V | z ∈ d.w})
    (hra : G.Adj a₀ d.r)
    (hlast : IsRightStar G A C B d.last) : d.w.length = 1 := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨⟨hStair, -⟩, -⟩ := id hK
  obtain ⟨hoptBan, -, -⟩ := d.optimal
  have hS : StepConnected G A C B := hStair.stepConnected
  have hban₀ : IsBanister G A C B a₀ R₀ b₀ := hStair.isBanister
  have hpf := hban₀.isPathFrom
  have hrb₀ : G.Adj d.r b₀ :=
    isPathFrom_ends_adj_of_length_one hoptBan.isPathFrom d.R_length_one
  have hrout : d.r ∉ staircaseVertices A C B R₀ :=
    leftStar_adj_rightEnd_outside hStair hoptBan.isLeftStar hra.ne' hrb₀
  let T : Set V := {z : V | z ∈ d.r :: d.w}
  have hTanti : AnticonnectedSet G T :=
    anticonnectedSet_setOf_mem_of_isAntipathList d.trajectory_antipath.1
  have hTout : ∀ z ∈ T, z ∉ staircaseVertices A C B R₀ := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hzw
    · exact hrout
    · exact bComplete_adj_left_not_mem_staircase hStair
        (d.w_B_complete z hzw) (d.a₀_complete_w z hzw).symm
  have hR₀T : ∀ z ∈ R₀, z ∉ T := fun z hzR hzT => hTout z hzT (Or.inl hzR)
  have ha₀T : VertexComplete G a₀ T := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hzw
    · exact hra
    · exact d.a₀_complete_w z hzw
  have hb₀T : VertexComplete G b₀ T := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hzw
    · exact hrb₀.symm
    · exact hbW z hzw
  have hRodd : Odd (pathLength R₀) :=
    (odd_rungs_and_odd_banister G hG heven A C B hS a₀ b₀ R₀ hban₀).2
  have ha₀b₀ : ¬ G.Adj a₀ b₀ := by
    have hlen : 3 ≤ R₀.length := by
      have := hStair.three_le_length
      rw [pathLength.eq_1] at this
      omega
    have hn := path_ends_not_adj hpf.1 hlen
    have h0 : R₀[0]'(by omega) = a₀ := getElem_zero_of_head? hpf.2.1 (by omega)
    have hl : R₀[R₀.length - 1]'(by omega) = b₀ := getElem_last_of_getLast? hpf.2.2 (by omega)
    rw [← h0, ← hl]
    exact hn
  have hcompleteEnds : ∀ z ∈ R₀, VertexComplete G z T → z = a₀ ∨ z = b₀ := by
    intro z hz hzT
    by_cases hza : z = a₀
    · exact Or.inl hza
    by_cases hzb : z = b₀
    · exact Or.inr hzb
    have hzint : z ∈ interior R₀ := (mem_interior_iff_of_pathFrom hpf).mpr ⟨hz, hza, hzb⟩
    exact absurd ⟨z, hzint, hzT⟩ (no_trajectory_complete_interior hG heven hK d hbW hra hlast)
  have hnoedge : ¬ ∃ u ∈ R₀, ∃ v ∈ R₀, EdgeComplete G T u v := by
    rintro ⟨u, hu, v, hv, huv, huT, hvT⟩
    rcases hcompleteEnds u hu huT with rfl | rfl <;>
      rcases hcompleteEnds v hv hvT with rfl | rfl
    · exact G.irrefl huv
    · exact ha₀b₀ huv
    · exact ha₀b₀ huv.symm
    · exact G.irrefl huv
  by_contra hne
  have hwlong : 1 < d.w.length := by
    obtain ⟨k, hk⟩ := d.w_odd
    omega
  rcases completeEdge_or_leap_or_short_antipath G hG T hTanti R₀ a₀ b₀
      hpf hR₀T hRodd ha₀T hb₀T with hedge | hleap | hshort
  · exact hnoedge hedge
  · obtain ⟨hR5, u, huT, v, hvT, huv⟩ := hleap
    exact no_leap_of_long_trajectory hG heven hK d hra hwlong hR5 huT hvT huv
  · obtain ⟨hR3, c, e, hinterior, q, hq, hqodd, hqinner⟩ := hshort
    exact no_short_antipath_of_long_trajectory hG heven hK d hbW hra hlast
      hwlong hR3 hinterior hq hqodd hqinner

end PaperLib.PerfectGraph
