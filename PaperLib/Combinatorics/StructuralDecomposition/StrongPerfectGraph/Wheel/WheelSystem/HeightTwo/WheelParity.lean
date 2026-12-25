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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.OppositeNeighbours
import Mathlib.Tactic.TypeStar

/-!
# The wheel parity step

Assume the hypotheses of the height-two theorem. Let `P` be a path from `x₀` to `x₁` with interior
in `A` such that `z-P` is the rim of a wheel with hub `Y`. Let `R` be a part of the interior of `P`
from the only neighbour `f` of `x₂` on `R` to the neighbour of `x₁`. This file shows that some
vertex of `R` is `Y`-complete. Otherwise `x₁z` is the only `Y`-complete edge of the rim path
`R-x₁-z`, so `f` and `z` have opposite wheel parity. This contradicts the result on rim neighbours
of opposite parity, applied to `x₂`.

## Main results

* `HeightTwoHypothesis.exists_complete_mem_of_isWheel`: the complete vertex of `R`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {z x₀ x₁ x₂ f p : V} {Y A : Set V}

/-- Assume the hypotheses of the height-two theorem, with `x₂` not adjacent to `x₁` and `z`
`Y`-complete. Let `P` be a path from `x₀` to `x₁` with interior in `A` such that `z-P` is the rim of
a wheel with hub `Y`. Let `R` be a path through internal vertices of `P` from the only neighbour of
`x₂` on `R` to the only neighbour of `x₁` on `R`. Then some vertex of `R` is `Y`-complete. -/
theorem HeightTwoHypothesis.exists_complete_mem_of_isWheel [Finite V]
    (h : HeightTwoHypothesis G z x₀ x₁ x₂ Y A) (h21 : ¬ G.Adj x₂ x₁) (hzY : VertexComplete G z Y)
    {P R : List V} (hP : IsPathFrom G P x₀ x₁) (hPA : ∀ w ∈ interior P, w ∈ A)
    (hW : IsWheel G (z :: P) Y) (hR : IsPathFrom G R f p) (hRP : ∀ w ∈ R, w ∈ interior P)
    (h2R : ∀ w ∈ R, (G.Adj x₂ w ↔ w = f)) (h1R : ∀ w ∈ R, (G.Adj x₁ w ↔ w = p)) :
    ∃ w ∈ R, VertexComplete G w Y := by
  by_contra! hno
  obtain ⟨hfR, hpR⟩ := hR.ends_mem
  have hzP : z ∉ P := (List.nodup_cons.mp hW.isHoleList.nodup).1
  have h1P := hP.ends_mem.2
  have hRA : ∀ w ∈ R, w ∈ A := fun w hw => hPA w (hRP w hw)
  have h1R' : x₁ ∉ R := fun h1 => h.x1_notMem (hRA x₁ h1)
  -- The path `R-x₁-z` of the rim has only one complete edge, namely `x₁z`. So `f` and `z` have
  -- opposite wheel parity.
  have hS : IsPathFrom G (R ++ [x₁]) f x₁ := hR.concat ((h1R p hpR).mpr rfl) h1R'
    fun w hw hwp h1w => hwp ((h1R w hw).mp h1w)
  have hQ : IsPathFrom G (R ++ [x₁] ++ [z]) f z := by
    refine hS.concat h.adj_x1 (fun hz => hzP ?_) fun w hw hw1 hzw => ?_
    · exact (List.mem_append.mp hz).elim (fun hz => interior_subset (hRP z hz)) fun hz =>
        List.mem_singleton.mp hz ▸ h1P
    · exact (List.mem_append.mp hw).elim (fun hw => h.not_adj_z w (hRA w hw) hzw) fun hw =>
        hw1 (List.mem_singleton.mp hw)
  have hQC : ∀ w ∈ R ++ [x₁] ++ [z], w ∈ z :: P := by
    simp only [List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨⟨fun w hw => List.mem_cons_of_mem _ (interior_subset (hRP w hw)),
      List.mem_cons_of_mem _ h1P⟩, List.mem_cons_self⟩
  have hopp : OppositeWheelParity G (z :: P) Y f z := by
    rw [hW.isHoleList.oppositeWheelParity_iff_odd (hW.even_ncard_listCompleteEdges h.inF7.isBerge)
      hQ hQC]
    have : listCompleteEdges G Y (R ++ [x₁] ++ [z]) = {s(x₁, z)} := by
      refine (listCompleteEdges_subset_singleton fun w hw hwY => ?_).antisymm
        (Set.singleton_subset_iff.mpr ⟨x₁, by simp, z, by simp, rfl, h.adj_x1.symm, h.complete_x1,
          hzY⟩)
      simpa [show w ∉ R from fun hw => hno w hw hwY] using hw
    rw [this, Set.ncard_singleton]
    exact odd_one
  -- The rim path `R-x₁-z` then has an edge complete to `Y ∪ {x₂}`. But on this path `x₂` is
  -- adjacent only to `f` and `z`, and these are not adjacent.
  have h2C : x₂ ∉ z :: P := fun h2 => by
    rcases (List.mem_cons.mp h2).imp_right (hP.mem_ends_or_mem_of_interior_subset hPA) with
      h2 | h2 | h2 | h2
    exacts [h.adj_x2.ne h2.symm, h.ne_x0_x2 h2.symm, h.ne_x1_x2 h2.symm, h.x2_notMem h2]
  refine no_completeEdge_of_not_adj (fun w hw hwY => ?_)
    (fun hfz => h.not_adj_z f (hRA f hfR) hfz.symm) (hW.exists_completeEdge_of_opposite
      h.inF7.toInF6 ⟨hopp, h2C, h.x2_notMem_hub, h.not_complete_x2, (h2R f hfR).mpr rfl,
        h.adj_x2.symm⟩ hQ hQC)
  have h2w : G.Adj x₂ w := (hwY x₂ (Or.inr rfl)).symm
  rcases (by simpa [or_assoc] using hw : w ∈ R ∨ w = x₁ ∨ w = z) with hw | rfl | hw
  exacts [Or.inl ((h2R w hw).mp h2w), (h21 h2w).elim, Or.inr hw]

end PaperLib.PerfectGraph
