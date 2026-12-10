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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleDiamond.Cube.MaximalCube
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleDiamond.Cube.NoMaximalCube
import Mathlib.Tactic.TypeStar

/-!
# Graphs with a double diamond decompose

Let `G` be in `F₅` and contain a double diamond as an induced subgraph. This file shows that `G` or
its complement admits a proper 2-join, or `G` admits a balanced skew partition. Suppose neither
happens. A double diamond contains a cube, so `G` has a maximal cube, and the result that a maximal
cube gives a decomposition yields a contradiction. This is one of the main steps of the proof of the
decomposition theorem for Berge graphs.

## Main results

* `proper2Join_or_balancedSkewPartition_of_doubleDiamond`: the decomposition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 14.3)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- If a graph `G` in `F₅` contains a double diamond as an induced subgraph, then `G` or its
complement admits a proper 2-join, or `G` admits a balanced skew partition. This is statement 14.3
of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem proper2Join_or_balancedSkewPartition_of_doubleDiamond [Finite V] (G : SimpleGraph V) (hG :
    InF5 G)
    (hdd : ∃ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : V, IsDoubleDiamond G a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄) :
    (AdmitsProper2Join G ∨ AdmitsProper2Join Gᶜ) ∨ AdmitsBalancedSkewPartition G := by
  have := Fintype.ofFinite V
  classical
  by_contra hcon
  -- Assume `G` and `Gᶜ` have no proper 2-join and `G` has no balanced skew partition.
  have h2G : ¬ AdmitsProper2Join G := fun h => hcon (Or.inl (Or.inl h))
  have h2Gc : ¬ AdmitsProper2Join Gᶜ := fun h => hcon (Or.inl (Or.inr h))
  have hno : ¬ AdmitsBalancedSkewPartition G := fun h => hcon (Or.inr h)
  -- The double diamond contains a cube, hence `G` has a maximal cube.
  obtain ⟨a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄, hdd'⟩ := hdd
  obtain ⟨A, B, C, D, hcube⟩ :=
    exists_maximalCube G ⟨_, _, _, _, isCube_of_doubleDiamond hdd'⟩
  exact false_of_maximalCube hG h2G h2Gc hno hcube

end PaperLib.PerfectGraph
