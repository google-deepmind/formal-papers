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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.HeightDescent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoKite
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.TailNeighbour.SecondTailVertex
import Mathlib.Tactic.TypeStar

/-!
# No rim vertex has a tail

Let `(C, Y)` be a wheel and `z` a rim vertex with rim neighbours `x₀, x₁`, where `x₀, z, x₁` are
`Y`-complete and some other rim edge is `Y`-complete. A tail for `z` is a path from `z` to the rest
of the rim that avoids `x₀` and `x₁`, whose second vertex is adjacent to `x₀` and `x₁`, and whose
internal vertices are not in `Y` and not `Y`-complete. This file proves that no rim vertex of an
optimal wheel has a tail.

## Main results

* `not_isTail_of_optimalWheel`: no tail

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel. Then
no vertex of `C` has a tail. This is statement 22.5 of Chudnovsky, Robertson, Seymour and Thomas
(2006). -/
theorem not_isTail_of_optimalWheel [Finite V] {G : SimpleGraph V} (hG : InF8 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G) {C : List V} {Y : Set V} (hopt : OptimalWheel G C Y)
    (z x₀ x₁ : V) (T : List V) : ¬ IsTail G C Y z x₀ x₁ T := by
  intro hT
  obtain ⟨y, R, rfl, hy₀, hy₁⟩ := hT.exists_second
  obtain ⟨w, hw, hP⟩ := hT.exists_end
  have hnb := hT.isRimNeighbours
  have hzy : G.Adj z y := by simpa using hP.isPathList.adj_succ (i := 0) (by simp)
  have hyC : y ∉ C := fun hyC =>
    (hnb.eq_or_eq y hyC hzy).elim (hT.ne_of_mem y (by simp)).1 (hT.ne_of_mem y (by simp)).2
  obtain ⟨hyY, hync⟩ := hT.interior_notMem y (hP.mem_interior_iff.mpr
    ⟨by simp, hzy.ne', fun hyw => hyC (hyw ▸ hw.1)⟩)
  -- The rim neighbours of `z` start a wheel system whose hub is `Y` and the second vertex `y`.
  obtain ⟨x, r, rfl, rfl, -, hhub, hanti⟩ := exists_wheelSystem_of_rimNeighbours hG hbsp hopt hnb
    hyC hyY hync fun v hv =>
      ⟨by rcases hv with rfl | rfl | rfl; exacts [hzy.symm, hy₀, hy₁], hT.vertexComplete v hv⟩
  obtain ⟨a, ha, hadj⟩ := exists_adj_second_tail_vertex hG hopt
    (not_exists_kite_of_optimalWheel G hG hbsp C Y hopt) hT hhub
  exact hanti a ha hadj

end PaperLib.PerfectGraph
