/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.HoleAntiholeMeet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.CaughtTriangles
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.CenterHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.FinalContradictions
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.LastPathVertex
import Mathlib.Tactic.TypeStar

/-!
# The set `A` is not the interior of a path

In the setting of the proof of the height-two theorem, this file shows that `A` is not the set of
interior vertices of a path `P` from `x₀` to `x₁`.

Let `P = x₀-p-⋯-q-x₁` be such a path. If `x₂` is not adjacent to `x₁`, then it is adjacent to `q`.
If `x₂` is adjacent to `x₀`, this leads to an antihole that meets the hole `z-P` in three vertices.
So `x₂` is not adjacent to `x₀`, and by symmetry not to `x₁`. Then `x₂` is adjacent to both `p` and
`q`. This is ruled out by the two final contradictions, one for the case where `x₂` is
`Y \ {y}`-complete and one for the case where it is not.

## Main results

* `HeightTwoCounterexample.interior_ne`: the set `A` is not the interior of a path from `x₀` to `x₁`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {z x₀ x₁ x₂ y : V} {Y A : Set V} {P : List V}

/-- Assume the hypotheses of the height-two theorem. If `A` is the set of interior vertices of a
path between `x₀` and `x₁`, then `x₁` has only one neighbour in `A`. -/
private theorem HeightTwoHypothesis.exists_unique_neighbour_of_interior_eq
    (h : HeightTwoHypothesis G z x₀ x₁ x₂ Y A) (hP : IsPathFrom G P x₁ x₀)
    (hPA : {w | w ∈ interior P} = A) : ∃ q ∈ A, ∀ w ∈ A, (G.Adj x₁ w ↔ w = q) := by
  subst hPA
  obtain ⟨q, hq, h1q⟩ := h.exists_adj_x1
  exact ⟨q, hq, fun w hw => ⟨fun h1w => hP.eq_of_adj_head (interior_subset hw) h1w
    (interior_subset hq) h1q, fun hwq => hwq ▸ h1q⟩⟩

/-- In the setting of `HeightTwoCounterexample`, if `A` is the set of interior vertices of a path
`P` from `x₀` to `x₁`, then `x₂` is not adjacent to `x₀`. Otherwise `x₂` is adjacent to the last
internal vertex `q` of `P`, and `q` is not `Y`-complete. An antipath from `x₂` to `q` with interior
in `Y` and the antipath `x₂-x₁-x₀-q` form an antihole. It contains `x₀`, `x₁` and `q`, which also
lie on the hole `z-P`. -/
private theorem HeightTwoCounterexample.not_adj_x2_x0_of_interior_eq [Finite V]
    (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y) (hP : IsPathFrom G P x₀ x₁)
    (hPA : {w | w ∈ interior P} = A) : ¬ G.Adj x₂ x₀ := by
  intro h20
  have h21 := h.not_adj_x2_x1 h20
  obtain ⟨q, hqA, h1A⟩ := h.exists_unique_neighbour_of_interior_eq hP.reverse
    (by simpa only [mem_interior_reverse] using hPA)
  have h1q := (h1A q hqA).mpr rfl
  obtain ⟨h2q, hqY⟩ := h.adj_x2_and_not_complete_last hP hPA h21 h1A
  obtain ⟨Q, hQ, hQY⟩ := h.anticonnected.exists_antipath_interior_in h.not_complete_x2 hqY
  have h0q : Gᶜ.Adj x₀ q := ⟨(ne_of_mem_of_not_mem hqA h.x0_notMem).symm,
    fun h0q => h.not_adj_x1 q hqA h0q h1q⟩
  have hR : IsAntipathFrom G [x₂, x₁, x₀, q] x₂ q :=
    ⟨isPathList_four_iff.mpr ⟨⟨h.ne_x1_x2.symm, h21⟩,
      ⟨h.ne_x0_x1.symm, fun h10 => h.not_adj_x0_x1 h10.symm⟩, h0q, fun hc => hc.2 h20,
      fun hc => hc.2 h2q, fun hc => hc.2 h1q⟩, rfl, rfl⟩
  obtain ⟨hC, hC6⟩ := h.isHoleList_cons hP fun w hw => hPA.subset hw
  obtain ⟨h0P, h1P⟩ := hP.ends_mem
  refine false_of_antihole_meets_hole h.inF7.toInF6 h2q hQ hQY hR (by simp) (fun w hw => ?_) hC
    (by omega) h.ne_x0_x1 h0q.ne h1q.ne
    ⟨List.mem_cons_of_mem _ h0P, Or.inr (by simp [interior])⟩
    ⟨List.mem_cons_of_mem _ h1P, Or.inr (by simp [interior])⟩
    ⟨List.mem_cons_of_mem _ (interior_subset (hPA.superset hqA)), Or.inl hQ.ends_mem.2⟩
  rcases (by simpa [interior] using hw : w = x₁ ∨ w = x₀) with rfl | rfl
  exacts [h.complete_x1, h.complete_x0]

/-- In the setting of `HeightTwoCounterexample`, the set `A` is not the set of interior vertices of
a path from `x₀` to `x₁`. -/
theorem HeightTwoCounterexample.interior_ne [Finite V]
    (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y) (hP : IsPathFrom G P x₀ x₁) :
    {w | w ∈ interior P} ≠ A := by
  intro hPA
  -- The reversed path gives the same facts with `x₀` and `x₁` swapped.
  have hP' := hP.reverse
  have hPA' : {w | w ∈ interior P.reverse} = A := by simpa only [mem_interior_reverse] using hPA
  have h20 := h.not_adj_x2_x0_of_interior_eq hP hPA
  have h21 := h.swap.not_adj_x2_x0_of_interior_eq hP' hPA'
  obtain ⟨p, hpA, h0A⟩ := h.swap.exists_unique_neighbour_of_interior_eq hP hPA
  obtain ⟨q, hqA, h1A⟩ := h.exists_unique_neighbour_of_interior_eq hP' hPA'
  have h0p := (h0A p hpA).mpr rfl
  have h1q := (h1A q hqA).mpr rfl
  obtain ⟨h2p, hpY⟩ := h.swap.adj_x2_and_not_complete_last hP' hPA' h20 h0A
  obtain ⟨h2q, hqY⟩ := h.adj_x2_and_not_complete_last hP hPA h21 h1A
  have hyq := h.adj_hub_or_adj_last hP hPA h21 fun w hw => (h1A w hw).mp
  by_cases h2Y : VertexComplete G x₂ (Y \ {y})
  · exact h.not_adj_hub_of_complete_x2 hpA hqA h0p h1q h2p h2q h20 h21 h2Y hpY hqY
      (hyq.resolve_left (h.not_adj_of_complete_sdiff h2Y))
  · -- Now `p` and `q` are `Y \ {y}`-complete but not `Y`-complete, so `y` misses both.
    obtain ⟨-, hp0, -⟩ := h.swap.adj_x2_and_complete_last h2Y hP' hPA' h20 h0A
    obtain ⟨-, hq0, -⟩ := h.adj_x2_and_complete_last h2Y hP hPA h21 h1A
    have hyp' : ¬ G.Adj y p := fun hyp => hpY (hp0.of_diff_singleton hyp.symm)
    have hyq' : ¬ G.Adj y q := fun hyq => hqY (hq0.of_diff_singleton hyq.symm)
    exact (h.adj_hub_or_adj_hub_of_complete hpA hqA h0p h1q h2p h2q h20 h21 (hyq.resolve_right hyq')
      hp0 hq0).elim hyp' hyq'

end PaperLib.PerfectGraph
