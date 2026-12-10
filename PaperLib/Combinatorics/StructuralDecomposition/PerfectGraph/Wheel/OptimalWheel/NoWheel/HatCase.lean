/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.NonadjacentEnds.NoReflection
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# No hat in the closing step

In the closing step of the no-wheel argument, a hat for the new hole would give a connected set that
catches a triangle, with no reflection of it and no vertex with two neighbours in it. This
contradicts the result on catching a triangle.

## Main results

* `false_of_hat_catching_triangle`: no hat

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₇` and let `C` be a hole of length at least six, with rim vertices `z`, `p` and
`s`. Let `B` be a connected set avoiding `z`, `p` and `Y`, containing `y` and `s`, such that `y` is
the only neighbour of `z` in `B`, `s` is the only neighbour of `p` in `B`, `zy` and `ps` are edges,
and every vertex of `Y` has a neighbour in `B`. Let `D` be a hole through `y` and `s`. Then no
vertex of `Y` is a hat for `D` at `zp`. -/
theorem false_of_hat_catching_triangle [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {C D : List V} (hC : IsHoleList G C) (hC6 : 6 ≤ C.length)
    {z p y s : V} {B Y : Set V}
    (hzC : z ∈ C) (hpC : p ∈ C) (hsC : s ∈ C)
    (hBconn : ConnectedSet G B)
    (hBdisj : ∀ w ∈ B, w ≠ z ∧ w ≠ p ∧ w ∉ Y)
    (hyB : y ∈ B) (hsB : s ∈ B) (hyD : y ∈ D) (hsD : s ∈ D)
    (hzy : G.Adj z y) (hps : G.Adj p s) (hys : y ≠ s)
    (hzuniq : ∀ w ∈ B, G.Adj z w → w = y)
    (hpunique : ∀ w ∈ B, G.Adj p w → w = s)
    (hYattach : ∀ h ∈ Y, ∃ w ∈ B, G.Adj h w)
    {h : V} (hhY : h ∈ Y) (hhat : IsHatForHole G D z p h) : False := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨-, -, -, hzp, hhz, hhp, hnoother⟩ := hhat
  have htri : IsTriangle G ({z,p,h} : Set V) := by
    refine ⟨?_, ?_⟩
    · rw [Set.ncard_insert_of_notMem (by simp [hzp.ne, hhz.ne']), Set.ncard_pair hhp.ne']
    · intro a ha b hb hab
      rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
      all_goals rw [ha, hb]
      all_goals first
        | exact hzp | exact hzp.symm | exact hhz | exact hhz.symm
        | exact hhp | exact hhp.symm | exact (hab (ha.trans hb.symm)).elim
  have hcatch : Catches G B ({z,p,h} : Set V) := by
    refine ⟨htri, hBconn, Set.disjoint_left.mpr ?_, ?_⟩
    · intro w hw hwt
      rcases hwt with he | he | he
      · exact (hBdisj w hw).1 he
      · exact (hBdisj w hw).2.1 he
      · exact (hBdisj w hw).2.2 (he ▸ hhY)
    · intro w hw
      rcases hw with he | he | he
      · exact he ▸ ⟨y, hyB, hzy⟩
      · exact he ▸ ⟨s, hsB, hps⟩
      · exact he ▸ hYattach h hhY
  have hnoR := not_exists_reflection_of_hole hG.1 hC
    (by rw [holeLength]; omega) hzC hpC hsC hzp.ne
    (hBdisj s hsB).1.symm hps.ne hpunique (y := h)
  have hcontact := adj_unique_neighbour_of_catches hG hcatch
    hzuniq hpunique hys hnoR
  rcases hcontact with hhy | hhs
  · exact hnoother y hyD (hBdisj y hyB).1 (hBdisj y hyB).2.1 hhy
  · exact hnoother s hsD (hBdisj s hsB).1 (hBdisj s hsB).2.1 hhs

end PaperLib.PerfectGraph
