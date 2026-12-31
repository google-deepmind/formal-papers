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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.CompleteStepVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.CrossedPairExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.LeapPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddPathLeap
import Mathlib.Tactic.TypeStar

/-!
# Trajectories whose last vertex has a neighbour in `A`

Let `a-R-b` be a banister and let `a :: w` be the trajectory of `a`. This file proves statement 13.1
when the last vertex of `w` has a neighbour in `A`. It also misses a vertex of `A`, so some step has
one vertex of each kind in `A`. The banister can be extended by a vertex of this step at each end,
and the theorem of Roussel and Rubio applies to the extended path.

## Main results

* `trajectoryConclusion_of_last_adj_left`: statement 13.1 in this case

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 13.1)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Let `G` be Berge with no even prism, take a maximal staircase, let `a-R-b` be a banister, and
let `a :: w` be the trajectory of `a` for a right-sequence. If `b` is not in `w` and the last vertex
`z` of `w` has a neighbour in `A`, then the conclusion of statement 13.1 holds. -/
theorem trajectoryConclusion_of_last_adj_left {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsBerge G)
    (heven : ¬ ∃ s t P, IsEvenPrism G s t P)
    {A C B : Set V} {a₀ b₀ a b z : V} {R₀ x R w : List V} {i : ℕ}
    (hK : MaximalStaircase G A C B a₀ R₀ b₀) (hx : IsRightSequence G A C B x)
    (hR : IsBanister G A C B a R b) (h : IsTrajectoryPath G (VertexComplete G · A) x a w z i)
    (hbw : b ∉ w) (hzA : ∃ y ∈ A, G.Adj z y) : TrajectoryConclusion G a R b w := by
  have hS := hK.stepConnected
  have hodd := h.odd_length hG hS hx hR.isLeftStar
  refine ⟨hodd, ?_⟩
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hza₁, hza₂⟩ :=
    hS.exists_step_left hzA (not_vertexComplete_iff.mp h.not_prop)
  have ha₁ := hstep.rung₁.left_mem
  have hb₂ := hstep.rung₂.right_mem
  have ha₁b₂ := hstep.not_adj_left_right hS.disjoint_left_right
  have ha₁w : VertexComplete G a₁ {y | y ∈ w} := fun y hy => by
    by_cases hyz : y = z
    · exact hyz ▸ hza₁.symm
    · exact (h.prop y hy hyz a₁ ha₁).symm
  have hBw : ∀ t ∈ B, VertexComplete G t {y | y ∈ w} := fun t ht y hy =>
    (h.complete_right hx hy t ht).symm
  -- no vertex of `R` other than `b` is complete to `w`, because `b₁` misses `a` and `a₂`
  have hother : ∀ r ∈ R, VertexComplete G r {y | y ∈ w} → r = b := by
    intro r hr hrw
    by_contra hrb
    have hb₁ := hstep.rung₁.right_mem
    exact (hR.adj_or_adj_of_vertexComplete hG hstep h.anticonnectedSet h.not_vertexComplete ha₁w
      (fun hc => hza₂ (hc z h.last_mem).symm) ⟨r, hr, hrb, hrw⟩
      ⟨b₂, hstep.rung₂.last_mem, hBw b₂ hb₂⟩ (hBw b₁ hb₁)).elim
      (fun h => hR.isLeftStar.anticomplete b₁ (Or.inl hb₁) h.symm)
      fun h => hstep.symm.not_adj_left_right hS.disjoint_left_right h.symm
  by_cases hbc : VertexComplete G b {y | y ∈ w}
  · exact Or.inl fun r hr => ⟨hother r hr, fun h => h ▸ hbc⟩
  have hRodd := (odd_rungs_and_odd_banister G hG heven A C B hS a b R hR).2
  by_cases hR1 : pathLength R = 1
  · obtain ⟨m, hm, hm1, hmw, hanti⟩ := exists_even_antipath_prefix hG hR.isLeftStar hR.isRightStar
      (hR.isPathFrom.adj_ends_iff.mpr hR1) h.isAntipathFrom ha₁ hb₂ ha₁b₂ ha₁w
      (hBw b₂ hb₂) (not_vertexComplete_iff.mp hbc)
    exact Or.inr ⟨hR1, m, hm, hm1,
      hmw.lt_of_ne fun h => Nat.not_even_iff_odd.mpr hodd (h ▸ hm), hanti⟩
  -- a leap for `a₁-R-b₂` consists of two vertices of `w` that could be added to the strip
  have hR3 : 3 ≤ pathLength R := by obtain ⟨k, hk⟩ := hRodd; omega
  obtain ⟨u, hu, v, hv, hleap⟩ := exists_leap_of_long_odd_path hG
    (hR.isPathFrom_cons_concat ha₁ hb₂ ha₁b₂) (odd_pathLength_cons_append_singleton a₁ b₂ hRodd)
    (by rw [pathLength_cons_append_singleton_of_ne_nil a₁ b₂ hR.isPathFrom.ne_nil]; omega)
    h.anticonnectedSet (by
      rw [interior_cons_append_singleton]
      exact fun r hr hrw => hbc (hother r hr hrw ▸ hrw)) ha₁w (hBw b₂ hb₂)
  obtain ⟨huR, hvR⟩ := hleap.adj_iff_of_cons_concat hR.isPathFrom
  obtain ⟨-, -, huv, huv', -⟩ := hleap
  obtain ⟨haR, hbR⟩ := hR.isPathFrom.ends_mem
  have hwR : ∀ y ∈ w, y ∉ R := fun y hy hyR =>
    hbw (hR.eq_right_of_vertexComplete hS.right_nonempty hyR (h.complete_right hx hy) ▸ hy)
  have hvz : v ≠ z := by
    rintro rfl
    have hav : ¬ G.Adj a v := fun h => hR.ends_ne hS.left_nonempty ((hvR a haR).mp h.symm)
    have hw1 : w.length = 1 := pathLength_cons a w ▸ h.isAntipathFrom.adj_ends_iff.mp
      ((G.compl_adj a v).mpr ⟨fun he => hwR v hv (he ▸ haR), hav⟩)
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hw1
    exact huv ((List.mem_singleton.mp hu).trans (List.mem_singleton.mp hv).symm)
  exact (hK.false_of_crossed_pair hR hR3 huv' (h.complete_right hx hu)
    (h.prop v hv hvz) ha₁ hb₂ (ha₁w u hu).symm (hBw b₂ hb₂ v hv).symm ha₁b₂
    ⟨hwR u hu, huR⟩ ⟨hwR v hv, hvR⟩).elim

end PaperLib.PerfectGraph
