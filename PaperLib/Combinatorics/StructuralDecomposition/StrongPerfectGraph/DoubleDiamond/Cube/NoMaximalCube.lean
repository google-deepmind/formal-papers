/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.OutsideComponents
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.ComponentSides
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.MajorsCompleteCD
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.ProperTwoJoin
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Defs
import Mathlib.Tactic.TypeStar

/-!
# A maximal cube gives a decomposition

This file finishes the proof that a graph in `F₅` with no decomposition contains no double diamond.
Suppose `G` and `Gᶜ` have no proper 2-join, `G` has no balanced skew partition, and `(A, B, C, D)`
is a maximal cube. Then there are both minor and major vertices, since otherwise `Gᶜ` or `G` has a
proper 2-join.

If no anticomponent of the major vertices is complete to `A ∪ B`, then all major vertices are
complete to `C ∪ D`, and so no component of the minor vertices sees `C ∪ D`. This case was excluded
before. If some anticomponent is complete to `A ∪ B`, then no component of the minor vertices sees
`A ∪ B`. In the complement this is the first case.

## Main results

* `CubeSetup.false_of_maximalCube`: no maximal cube

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {A B C D : Set V} {v y : V}

/-- Suppose `(A, B, C, D)` is a maximal cube in a graph `G` in `F₅` that admits no balanced skew
partition. If there is a major vertex, then some anticomponent of the major vertices is complete to
`A ∪ B`. -/
private theorem exists_isCompleteBetween_AB (h : CubeSetup G A B C D)
    (hy : MajorForCube G A B C D y) :
    ∃ Y₁, IsMajorAnticomponent G A B C D Y₁ ∧ G.IsCompleteBetween (A ∪ B) Y₁ := by
  obtain ⟨Y₁, hY₁, -⟩ := hy.exists_isMajorAnticomponent_mem
  by_contra! hAB
  have hY₁CD := (hY₁.sides h).resolve_left (hAB Y₁ hY₁)
  refine h.false_of_majors_complete_cd hY₁ hY₁CD fun v hv x hx => ?_
  obtain ⟨F₁, hF₁, hxF₁⟩ := hx.exists_isMinorComponent_mem
  rcases hF₁.sides h with ⟨hCD, -⟩ | ⟨hAB, -⟩
  · exact hCD hv hxF₁
  · exact (h.not_side_CD hF₁ hAB hY₁ hY₁CD).elim

/-- Let `G` be in `F₅`, suppose `G` and `Gᶜ` have no proper 2-join, and suppose `G` has no
balanced skew partition. Then `G` has no maximal cube. -/
theorem CubeSetup.false_of_maximalCube (h : CubeSetup G A B C D) (h2G : ¬ AdmitsProper2Join G)
    (h2Gc : ¬ AdmitsProper2Join Gᶜ) : False := by
  have hK := h.toIsCube
  -- there are major and minor vertices
  obtain ⟨y, hy⟩ : ∃ y, MajorForCube G A B C D y := by
    by_contra! hno
    exact h2G (h.admitsProper2Join_of_no_major hno)
  obtain ⟨x, hx⟩ : ∃ x, MinorForCube G A B C D x := by
    by_contra! hno
    exact h2Gc (h.compl.admitsProper2Join_of_no_major fun v hv =>
      hno v (hK.majorForCube_compl_iff.mp hv))
  -- some anticomponent `Y₁` is complete to `A ∪ B`, and some component `F₁` does not see `C ∪ D`
  obtain ⟨Y₁, hY₁, hY₁AB⟩ := exists_isCompleteBetween_AB h hy
  obtain ⟨F₁, hF₁, hF₁CD⟩ := exists_isCompleteBetween_AB h.compl (hK.majorForCube_compl_iff.mpr hx)
  exact h.not_side_AB (hK.isMajorAnticomponent_compl_iff.mp hF₁)
    (fun v hv x hx => (hF₁CD hv.symm hx).2) hY₁ hY₁AB

end PaperLib.PerfectGraph
