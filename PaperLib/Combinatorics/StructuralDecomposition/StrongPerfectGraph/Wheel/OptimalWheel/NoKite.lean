/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.HeightDescent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Tactic.TypeStar

/-!
# An optimal wheel has no kite

A wheel `(C, Y)` is optimal when no wheel has a hub that strictly contains `Y`. A kite for it is a
vertex off the wheel, not `Y`-complete, with at least four rim neighbours, three of which are
consecutive and `Y`-complete. This file proves that in a graph of the class `F₈` with no balanced
skew partition, an optimal wheel has no kite.

## Main results

* `not_exists_kite_of_optimalWheel`: no kite

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 22.3)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel. Then
there is no kite for `(C, Y)`. This is statement 22.3 of Chudnovsky, Robertson, Seymour and Thomas
(2006). -/
theorem not_exists_kite_of_optimalWheel [Finite V] (G : SimpleGraph V) (hG : InF8 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (C : List V) (Y : Set V) (hopt : OptimalWheel G C Y) :
    ¬ ∃ v : V, IsKite G C Y v := by
  rintro ⟨y, hy⟩
  obtain ⟨x₀, z, x₁, hnb, hY⟩ := hy.exists_consecutive
  -- The kite has a neighbour on the rim outside `{z, x₀, x₁}`, so it cannot miss all of `A_r`.
  obtain ⟨x, r, -, -, hr, hhub, hanti⟩ := exists_wheelSystem_of_rimNeighbours hG hbsp hopt hnb
    hy.notMem_rim hy.notMem_hub hy.not_vertexComplete (by rwa [Set.insert_comm])
  obtain ⟨v, hv, hadj⟩ := exists_adj_rim_of_four_le hy.four_le_ncard z x₀ x₁
  exact hanti v (Or.inl (hhub.isWheelSystem.subset_wheelSystemA_of_one_le
    (hnb.isFrame_rim hopt.isHoleList (Nat.le_of_succ_le hopt.six_le_length)) hr hv)) hadj

end PaperLib.PerfectGraph
