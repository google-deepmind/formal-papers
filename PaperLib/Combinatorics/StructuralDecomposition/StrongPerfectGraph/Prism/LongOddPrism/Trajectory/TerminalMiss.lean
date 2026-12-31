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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Trajectory.Birth
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.SeparatedBanisters
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Trajectory.Tail
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.ComplementEnlargement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.StarAntipath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.LeapPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddPathLeap
import Mathlib.Tactic.TypeStar

/-!
# The right end cannot miss only the last vertex of the trajectory

Let the edge `ab` be an optimal banister for a right-sequence, and let `a :: w` be the trajectory of
`a`, where `w` has at least three vertices and ends in a right-star `z`. This file shows that `b`
misses some vertex of `w` other than `z` or sees `z`. Otherwise extend the trajectory by `b` and a
vertex of `B`. Some banister that ends in `z` is separated from `ab`. In the complement its vertices
contain a leap for the extended trajectory, and the leap enlarges the staircase in the complement.

## Main results

* `false_of_misses_only_last`: this is impossible in a strongly maximal staircase

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 13.1)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Finite V] {G : SimpleGraph V} {A C B : Set V} {a b r z : V}
  {x Q w : List V} {i : ℕ}

/-- Let `a` be a left-star with trajectory `a :: w`, where `w` has at least three vertices and ends
in `z`. Let `b` be a right-star that misses only `z` on the trajectory, and let `r-Q-z` be a
banister such that `b` sees no vertex of `Q` other than `z`. Let `a₂ ∈ A`, and let `b₁ ∈ B` be a
vertex that misses `a₂`. In the complement `b₁-a-w-b` is a path of odd length, and its leap
consists of two vertices of `Q` other than `z`, or of one such vertex and `a₂`. -/
private theorem exists_leap (hG : IsBerge G) (hS : StepConnected G A C B)
    (hx : IsRightSequence G A C B x) (ha : IsLeftStar G A C B a) (hb : IsRightStar G A C B b)
    (h : IsTrajectoryPath G (VertexComplete G · A) x a w z i) (hw : 1 < w.length) (hbT : b ∉ a :: w)
    (hbz : ∀ y ∈ a :: w, (¬ G.Adj b y ↔ y = z)) (hQ : IsBanister G A C B r Q z)
    (hbQ : ∀ q ∈ Q, q ≠ z → b ≠ q ∧ ¬ G.Adj b q) {a₂ : V} (ha₂ : a₂ ∈ A) :
    ∃ u ∈ Q, ∃ v, u ≠ z ∧ G.Adj u z ∧ (v ∈ Q ∧ v ≠ z ∨ v = a₂) ∧ G.Adj u v ∧
      u ∉ a :: w ∧ v ∉ a :: w ∧ (∀ y ∈ a :: w, (Gᶜ.Adj u y ↔ y = a)) ∧
      ∀ y ∈ a :: w, (Gᶜ.Adj v y ↔ y = z) := by
  have hz := hQ.isRightStar
  have hodd := h.odd_length hG hS hx ha
  have hw3 : 3 ≤ w.length := by obtain ⟨k, hk⟩ := hodd; omega
  have hzT : z ∈ a :: w := List.mem_cons_of_mem a h.last_mem
  have hrz := hQ.ends_ne ⟨a₂, ha₂⟩
  obtain ⟨b₁, hb₁, hab₁⟩ := hS.exists_not_adj_right ha₂
  -- `b₁-a-w-b` is an antipath of `G`
  have hU : IsAntipathFrom G (b₁ :: ((a :: w) ++ [b])) b₁ b := IsAntipathFrom.cons
    (h.isAntipathFrom.concat (fun h => hbT (h ▸ hzT)) hbz)
    (fun h => ha.notMem (h ▸ Or.inl (Or.inr hb₁))) fun y hy => by
      refine ⟨fun hb₁y => ?_, fun h => h ▸ fun h' => ha.anticomplete b₁ (Or.inl hb₁) h'.symm⟩
      rcases List.mem_append.mp hy with hy | hy
      · exact (List.mem_cons.mp hy).resolve_right fun hy =>
          hb₁y (h.complete_right hx hy b₁ hb₁).symm
      · exact (hb₁y (List.mem_singleton.mp hy ▸ (hb.complete b₁ hb₁).symm)).elim
  -- the set of vertices of `Q` other than `z`, together with `a₂`, is connected
  have hconn : ConnectedSet G _ := hQ.isPathFrom.connectedSet_sdiff_last.union_singleton ⟨r,
      ⟨hQ.first_mem, hrz⟩, (hQ.isLeftStar.complete a₂ ha₂).symm⟩
  -- so the complement has a leap `u`, `v` in this set
  obtain ⟨u, hu, v, hv, hleap⟩ := exists_leap_of_long_odd_path hG.compl hU
    (odd_pathLength_cons_append_singleton b₁ b (by rwa [pathLength_cons]))
    (by rw [pathLength_cons_append_singleton, List.length_cons]; omega)
    hconn.anticonnectedSet_compl (by
      rw [interior_cons_append_singleton]
      -- no interior vertex of the antipath misses the whole set
      intro y hy hc
      have hya₂ : ¬ G.Adj y a₂ := (hc a₂ (Or.inr rfl)).2
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hya₂ (ha.complete a₂ ha₂)
      by_cases hyz : y = z
      · subst hyz
        have hadj := hQ.isPathFrom.adj_penultimate (hQ.isPathFrom.two_le_length_of_ends_ne hrz)
        exact (hc _ (Or.inl ⟨List.getElem_mem _, hadj.ne'⟩)).2 hadj
      · exact hya₂ (h.prop y hy hyz a₂ ha₂))
    (by
      rintro y (⟨hy, hyz⟩ | rfl)
      · exact ⟨fun h => hQ.notMem y hy (h ▸ Or.inl (Or.inr hb₁)),
          fun h => hyz ((hQ.adj_right_iff hb₁ hy).mp h)⟩
      · exact ⟨(hS.disjoint_left_right.ne_of_mem ha₂ hb₁).symm, fun h => hab₁ h.symm⟩)
    (by
      rintro y (⟨hy, hyz⟩ | rfl)
      · exact hbQ y hy hyz
      · exact ⟨fun h => hb.notMem (h ▸ Or.inl (Or.inl ha₂)), hb.anticomplete y (Or.inl ha₂)⟩)
  obtain ⟨huU, hvU⟩ := hleap.notMem
  obtain ⟨huT, hvT⟩ := hleap.adj_iff_of_cons_concat h.isAntipathFrom
  obtain ⟨-, -, huv, huv', -⟩ := hleap
  have hTU : ∀ y ∈ a :: w, y ∈ b₁ :: ((a :: w) ++ [b]) := fun y hy =>
    List.mem_cons_of_mem b₁ (List.mem_append_left _ hy)
  -- the vertex `u` sees `z`, so it is on `Q`
  have huz : G.Adj u z := adj_of_not_compl_adj (fun h => huU (h ▸ hTU z hzT)) fun h' =>
    (List.nodup_cons.mp h.isAntipathFrom.nodup).1 ((huT z hzT).mp h' ▸ h.last_mem)
  obtain ⟨huQ, huz'⟩ := hu.resolve_right fun h =>
    hz.anticomplete a₂ (Or.inl ha₂) (Set.mem_singleton_iff.mp h ▸ huz.symm)
  exact ⟨u, huQ, v, huz', huz, hv, adj_of_not_compl_adj huv huv', fun h => huU (hTU u h),
    fun h => hvU (hTU v h), huT, hvT⟩

/-- Let `G` be Berge with no even prism, take a strongly maximal staircase, let `a-R-b` be a
`b`-optimal banister of length one, and let `a :: w` be the trajectory of `a`. If `w` has more than
one vertex and its last vertex `z` is a right-star, then `z` is not the only vertex of `w` that `b`
misses. -/
theorem false_of_misses_only_last (hG : IsBerge G)
    (heven : ¬ ∃ s t P, IsEvenPrism G s t P)
    {a₀ b₀ : V} {R₀ R : List V}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀) (hx : IsRightSequence G A C B x)
    (hopt : BOptimalBanister G A C B x a R b i) (hR1 : pathLength R = 1)
    (h : IsTrajectoryPath G (VertexComplete G · A) x a w z i) (hz : IsRightStar G A C B z)
    (hw : 1 < w.length) (hbw : ∀ y ∈ w, y ≠ z → G.Adj b y) (hbz : ¬ G.Adj b z) : False := by
  have hS := hK.stepConnected
  have hR := hopt.isBanister
  have ha := hR.isLeftStar
  have hb := hR.isRightStar
  have hint := h.complete_of_mem_interior hx
  have hT3 : 3 ≤ pathLength (a :: w) := by
    rw [pathLength_cons]; obtain ⟨k, hk⟩ := h.odd_length hG hS hx ha; omega
  obtain rfl := middle_empty_of_star_antipath hG heven hS hR ha hz h.isAntipathFrom (by omega) hint
  have hab := hR.isPathFrom.adj_ends_iff.mpr hR1
  have hbT : b ∉ a :: w := fun hm =>
    (List.mem_cons.mp hm).elim hab.ne' (h.right_end_notMem hx hopt)
  have hbT' : ∀ y ∈ a :: w, (¬ G.Adj b y ↔ y = z) := fun y hy =>
    ⟨fun hby => by_contra fun hyz => hby <| (List.mem_cons.mp hy).elim (fun h => h ▸ hab.symm)
      fun hy => hbw y hy hyz, fun h => h ▸ hbz⟩
  -- some banister `r-Q-z` is separated from `ab`
  obtain ⟨n, r, Q, j, hni, -, hjn, hoptQ⟩ := hx.exists_optimalBanister (h.mem_take z h.last_mem)
    fun y hy => hz.anticomplete y (Or.inl hy)
  have hQ := hoptQ.isBanister
  have hbQ := hopt.separated hS.left_nonempty hR hQ hoptQ.isBirth.of_take (hjn.trans_le hni) b
    hR.last_mem hab.ne'
  obtain ⟨a₂, ha₂⟩ := hS.left_nonempty
  obtain ⟨u, huQ, v, huz, huz', hv, huv, huT, hvT, hu, hv'⟩ :=
    exists_leap hG hS hx ha hb h hw hbT hbT' hQ hbQ ha₂
  by_cases hur : u = r
  · -- the left-star `r` and the right-star `b` enlarge the staircase in the complement
    subst hur
    exact hK.false_of_compl_pair (hS.compl_adjoin_stars hQ.isLeftStar hb
      fun h => (hbQ u huQ huz).2 h.symm) ha hz h.isAntipathFrom hT3 hint
      (fun h => hQ.isLeftStar.notMem (Or.inl (Or.inr h))) ⟨huT, hu⟩ ⟨hbT, fun y hy => by
        rw [SimpleGraph.compl_adj, hbT' y hy]
        exact and_iff_right_of_imp fun h h' => hbT (h' ▸ hy)⟩
  · -- otherwise `u` and `v` are interior vertices of `Q`
    have hu' := hQ.isPathFrom.mem_interior_iff.mpr ⟨huQ, hur, huz⟩
    obtain ⟨hvQ, hvz⟩ := hv.resolve_right fun h =>
      hQ.interior_anticomplete hu' (Or.inl (Or.inl ha₂)) (h ▸ huv)
    have hvr : v ≠ r := by
      rintro rfl
      have hQodd := (odd_rungs_and_odd_banister G hG heven A ∅ B hS v z Q hQ).2
      have h2 := hQ.isPathFrom.two_le_pathLength_of_odd_of_not_adj hQodd fun hvz' =>
        hQ.isPathFrom.isPathList.no_triangle hvQ huQ hQ.last_mem huv.symm huz' hvz'.symm
      refine hQ.isPathFrom.not_adj_both_ends ?_ huQ ⟨huv.symm, huz'.symm⟩
      rw [pathLength] at hQodd h2
      grind
    exact hK.false_of_banister_pair ha hz h.isAntipathFrom hT3 hint hQ hu'
      (hQ.isPathFrom.mem_interior_iff.mpr ⟨hvQ, hvr, hvz⟩) huv hu hv'

end PaperLib.PerfectGraph
