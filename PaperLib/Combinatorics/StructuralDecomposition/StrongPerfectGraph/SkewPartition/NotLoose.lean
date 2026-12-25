/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Anticomponent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Complement
import Mathlib.Tactic.TypeStar

/-!
# Skew partitions that are not loose

Let `(A, B)` be a skew partition that is not loose. By definition, every vertex of `B` has a
neighbour in every component of `A`, and no vertex of `A` is complete to an anticomponent of `B`.
This file states these two facts, and shows that the complement of a loose skew partition is loose.

## Main results

* `IsLooseSkewPartition.of_compl`: loose skew partitions and complements
* `IsSkewPartition.exists_adj_of_not_loose`: every vertex of `B` sees every component of `A`
* `IsSkewPartition.not_vertexComplete_of_not_loose`: no vertex of `A` is complete to an
  anticomponent of `B`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A B : Set V}

/-- If `(B, A)` is a loose skew partition of `Gᶜ`, then `(A, B)` is a loose skew partition of `G`.
-/
theorem IsLooseSkewPartition.of_compl (h : IsLooseSkewPartition Gᶜ B A) :
    IsLooseSkewPartition G A B := by
  obtain ⟨hBA, hcase⟩ := h
  have hAB : IsSkewPartition G A B := isSkewPartition_compl.mp hBA
  refine ⟨hAB, hcase.symm.imp ?_ ?_⟩
  · rintro ⟨b, hb, A', hA', h⟩
    exact ⟨b, hb, A', isAnticomponent_compl.mp hA', fun a ha => (h a ha).2⟩
  · rintro ⟨a, ha, B', hB', h⟩
    refine ⟨a, ha, B', hB', fun b hb => by_contra fun hab => h b hb ⟨?_, hab⟩⟩
    rintro rfl
    exact Set.disjoint_left.mp hAB.isCompl.disjoint ha (hB'.subset hb)

/-- If `(A, B)` is a skew partition that is not loose, then every vertex of `B` has a neighbour in
every component of `A`. -/
theorem IsSkewPartition.exists_adj_of_not_loose (hAB : IsSkewPartition G A B)
    (hnl : ¬ IsLooseSkewPartition G A B) {b : V} (hb : b ∈ B) {A' : Set V}
    (hA' : IsComponent G A A') : ∃ a ∈ A', G.Adj b a := by
  by_contra! h
  exact hnl ⟨hAB, Or.inl ⟨b, hb, A', hA', h⟩⟩

/-- If `(A, B)` is a skew partition that is not loose, then no vertex of `A` is complete to an
anticomponent of `B`. -/
theorem IsSkewPartition.not_vertexComplete_of_not_loose (hAB : IsSkewPartition G A B)
    (hnl : ¬ IsLooseSkewPartition G A B) {a : V} (ha : a ∈ A) {B' : Set V}
    (hB' : IsAnticomponent G B B') : ¬ VertexComplete G a B' :=
  fun h => hnl ⟨hAB, Or.inr ⟨a, ha, B', hB', h⟩⟩

end PaperLib.PerfectGraph
