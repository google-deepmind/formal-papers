/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Rungs
import Mathlib.Tactic.TypeStar

/-!
# Separating an earlier banister from the original banister

If the half of an optimal banister at its right end were linked to the half of an earlier-born
banister at its left end, their union would contain a new banister to the optimal right end. This
contradicts optimality.

## Main results

* `base_halves_not_linked`: the two halves are not linked

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

theorem IsBanister.two_le_length
    {G : SimpleGraph V} {A C B : Set V} {a b : V} {R : List V}
    (hA : A.Nonempty) (hR : IsBanister G A C B a R b) : 2 ≤ R.length := by
  obtain ⟨a₁, ha₁⟩ := hA
  have hab : a ≠ b := by
    intro hab
    exact hR.isRightStar.anticomplete a₁ (Or.inl ha₁) (hab ▸ hR.isLeftStar.complete a₁ ha₁)
  have hpos : 0 < R.length := path_length_pos hR.isPathFrom.1
  by_contra hlt
  have hone : R.length = 1 := by omega
  obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp hone
  have hza : z = a := Option.some.inj hR.isPathFrom.2.1
  have hzb : z = b := Option.some.inj hR.isPathFrom.2.2
  exact hab (hza.symm.trans hzb)

/-- Let `a-E-b` be `b`-optimal, let `a₀-P-b` be a banister, and let `r-Q-v` be a banister whose left
end is born earlier than `a`. Then the tail of `P` and `Q` without its last vertex share no vertex
and have no edge between them. -/
theorem base_halves_not_linked
    {G : SimpleGraph V} {A C B : Set V} {x : List V}
    {a b a₀ r v u u' : V} {E P Q : List V}
    (hA : A.Nonempty)
    (hopt : BOptimalBanister G A C B x a E b)
    (hP : IsBanister G A C B a₀ P b)
    (hQ : IsBanister G A C B r Q v)
    (hbirthR : IsBirth G A C B x r u')
    (hbirthOpt : IsBirth G A C B x a u)
    (hearlier : Earlier x u' u) :
    ¬ ((({z : V | z ∈ P.tail} ∩ {z : V | z ∈ Q.dropLast}).Nonempty) ∨
      ∃ p ∈ P.tail, ∃ q ∈ Q.dropLast, G.Adj p q) := by
  intro hlink
  have hPlen : 2 ≤ P.length := IsBanister.two_le_length hA hP
  have hQlen : 2 ≤ Q.length := IsBanister.two_le_length hA hQ
  have hPconn : ConnectedSet G {z : V | z ∈ P.tail} :=
    connectedSet_setOf_mem_of_isPathList
      (isPathList_tail hP.isPathFrom.1 hPlen)
  have hQconn : ConnectedSet G {z : V | z ∈ Q.dropLast} :=
    connectedSet_setOf_mem_of_isPathList
      (isPathList_dropLast hQ.isPathFrom.1 hQlen)
  have hconn : ConnectedSet G
      ({z : V | z ∈ P.tail} ∪ {z : V | z ∈ Q.dropLast}) :=
    connectedSet_union hPconn hQconn hlink
  have hrQ : r ∈ Q.dropLast :=
    (mem_dropLast_iff_of_pathFrom hQ.isPathFrom).2
      ⟨List.mem_of_mem_head? hQ.isPathFrom.2.1, by
        intro hrv
        obtain ⟨a₁, ha₁⟩ := hA
        exact hQ.isRightStar.anticomplete a₁ (Or.inl ha₁)
          (hrv ▸ hQ.isLeftStar.complete a₁ ha₁)⟩
  have hbP : b ∈ P.tail :=
    (mem_tail_iff_of_pathFrom hP.isPathFrom).2
      ⟨List.mem_of_mem_getLast? hP.isPathFrom.2.2, by
        intro hba
        obtain ⟨a₁, ha₁⟩ := hA
        exact hP.isRightStar.anticomplete a₁ (Or.inl ha₁)
          (hba ▸ hP.isLeftStar.complete a₁ ha₁)⟩
  obtain ⟨T, hT, hTmem⟩ :=
    exists_isPathFrom_of_connected hconn (Or.inr hrQ) (Or.inl hbP)
  have hTban : IsBanister G A C B r T b := by
    refine ⟨hT, ?_, hQ.isLeftStar, hP.isRightStar, ?_⟩
    · intro z hz
      rcases hTmem z hz with hzP | hzQ
      · exact hP.notMem z (List.mem_of_mem_tail hzP)
      · exact hQ.notMem z (List.dropLast_subset Q hzQ)
    · intro z hz s hs
      have hzdata := (mem_interior_iff_of_pathFrom hT).1 hz
      rcases hTmem z hzdata.1 with hzP | hzQ
      · have hzP' :=
          (mem_tail_iff_of_pathFrom hP.isPathFrom).1 hzP
        exact hP.interior_anticomplete ((mem_interior_iff_of_pathFrom hP.isPathFrom).2
            ⟨hzP'.1, hzP'.2, hzdata.2.2⟩) hs
      · have hzQ' :=
          (mem_dropLast_iff_of_pathFrom hQ.isPathFrom).1 hzQ
        exact hQ.interior_anticomplete ((mem_interior_iff_of_pathFrom hQ.isPathFrom).2
            ⟨hzQ'.1, hzdata.2.1, hzQ'.2⟩) hs
  apply hopt.2.2
  exact ⟨r, T, hTban, hbirthR.2.1, u', u, hbirthR, hbirthOpt, hearlier⟩

end PaperLib.PerfectGraph
