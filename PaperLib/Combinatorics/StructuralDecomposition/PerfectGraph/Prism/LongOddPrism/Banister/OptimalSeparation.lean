/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.Rungs
import Mathlib.Tactic.TypeStar

/-!
# Separation from an optimal banister

If a banister whose left end was born earlier met an optimal banister, or had an edge to it, then
two half-banisters would form a connected set. An induced path through it would be a banister to the
old right end with an earlier left end, contradicting optimality. This file isolates that argument.

## Main results

* `optimal_halves_not_linked`: the halves are not linked
* `banisters_disjoint_of_halves_not_linked`: the banisters are disjoint

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem path_length_two_of_star_ends
    {G : SimpleGraph V} {A C B : Set V} {a b : V} {R : List V}
    (hA : A.Nonempty) (hR : IsBanister G A C B a R b) : 2 ≤ R.length := by
  obtain ⟨a₁, ha₁⟩ := hA
  have hab : a ≠ b := by
    intro hab
    have hadj : G.Adj a a₁ := hR.isLeftStar.complete a₁ ha₁
    have hnon : ¬ G.Adj b a₁ := hR.isRightStar.anticomplete a₁ (Or.inl ha₁)
    exact hnon (hab ▸ hadj)
  have hpos : 0 < R.length := path_length_pos hR.isPathFrom.1
  by_contra hlt
  have hone : R.length = 1 := by omega
  obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp hone
  have hza : z = a := Option.some.inj hR.isPathFrom.2.1
  have hzb : z = b := Option.some.inj hR.isPathFrom.2.2
  exact hab (hza.symm.trans hzb)

omit [DecidableEq V] [Fintype V] in
/-- If the two half-banisters were linked, extracting an induced path from the
earlier left-star to the optimal right-star would violate optimality. -/
theorem optimal_halves_not_linked
    {G : SimpleGraph V} {A C B : Set V} {x : List V}
    {a b r v u u' : V} {P Q : List V}
    (hA : A.Nonempty)
    (hopt : BOptimalBanister G A C B x a P b)
    (hQ : IsBanister G A C B r Q v)
    (hbirthR : IsBirth G A C B x r u')
    (hbirthP : IsBirth G A C B x a u)
    (hearlier : Earlier x u' u) :
    ¬ ((({z : V | z ∈ P.tail} ∩ {z : V | z ∈ Q.dropLast}).Nonempty) ∨
      ∃ p ∈ P.tail, ∃ q ∈ Q.dropLast, G.Adj p q) := by
  obtain ⟨hP, _, hoptMin⟩ := hopt
  intro hlink
  have hPlen : 2 ≤ P.length := path_length_two_of_star_ends hA hP
  have hQlen : 2 ≤ Q.length := path_length_two_of_star_ends hA hQ
  have hPconn : ConnectedSet G {z : V | z ∈ P.tail} :=
    connectedSet_setOf_mem_of_isPathList (isPathList_tail hP.isPathFrom.1 hPlen)
  have hQconn : ConnectedSet G {z : V | z ∈ Q.dropLast} :=
    connectedSet_setOf_mem_of_isPathList (isPathList_dropLast hQ.isPathFrom.1 hQlen)
  have hconn : ConnectedSet G ({z : V | z ∈ P.tail} ∪ {z : V | z ∈ Q.dropLast}) :=
    connectedSet_union hPconn hQconn hlink
  have hrQ : r ∈ Q.dropLast :=
    (mem_dropLast_iff_of_pathFrom hQ.isPathFrom).2
      ⟨mem_of_head?_eq_some hQ.isPathFrom.2.1, by
        intro hrv
        obtain ⟨a₁, ha₁⟩ := hA
        exact hQ.isRightStar.anticomplete a₁ (Or.inl ha₁)
          (hrv ▸ hQ.isLeftStar.complete a₁ ha₁)⟩
  have hbP : b ∈ P.tail :=
    (mem_tail_iff_of_pathFrom hP.isPathFrom).2
      ⟨mem_of_getLast?_eq_some hP.isPathFrom.2.2, by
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
      · have hzP' := (mem_tail_iff_of_pathFrom hP.isPathFrom).1 hzP
        exact hP.interior_anticomplete ((mem_interior_iff_of_pathFrom hP.isPathFrom).2
            ⟨hzP'.1, hzP'.2, hzdata.2.2⟩) hs
      · have hzQ' := (mem_dropLast_iff_of_pathFrom hQ.isPathFrom).1 hzQ
        exact hQ.interior_anticomplete ((mem_interior_iff_of_pathFrom hQ.isPathFrom).2
            ⟨hzQ'.1, hzdata.2.1, hzQ'.2⟩) hs
  exact hoptMin ⟨r, T, hTban, hbirthR.2.1, u', u, hbirthR, hbirthP, hearlier⟩

omit [DecidableEq V] [Fintype V] in
/-- The no-link conclusion also rules out a common vertex of the two full
banister paths. If the common vertex were an excluded end of one half, the
first or last edge of that path would itself be a forbidden link. -/
theorem banisters_disjoint_of_halves_not_linked
    {G : SimpleGraph V} {A C B : Set V} {a b r v : V} {P Q : List V}
    (hA : A.Nonempty)
    (hP : IsBanister G A C B a P b)
    (hQ : IsBanister G A C B r Q v)
    (hnolink : ¬ ((({z : V | z ∈ P.tail} ∩ {z : V | z ∈ Q.dropLast}).Nonempty) ∨
      ∃ p ∈ P.tail, ∃ q ∈ Q.dropLast, G.Adj p q)) :
    ∀ z ∈ P, z ∉ Q := by
  have hPlen : 2 ≤ P.length := path_length_two_of_star_ends hA hP
  have hQlen : 2 ≤ Q.length := path_length_two_of_star_ends hA hQ
  have hav : a ≠ v := by
    obtain ⟨a₁, ha₁⟩ := hA
    intro hav
    exact hQ.isRightStar.anticomplete a₁ (Or.inl ha₁)
      (hav ▸ hP.isLeftStar.complete a₁ ha₁)
  intro z hzP hzQ
  by_cases hza : z = a
  · have haQdrop : a ∈ Q.dropLast :=
      (mem_dropLast_iff_of_pathFrom hQ.isPathFrom).2 ⟨hza ▸ hzQ, hav⟩
    let p : V := P[1]
    have hpP : p ∈ P := List.getElem_mem (by omega)
    have hzero : P[0]'(by omega) = a := getElem_zero_of_head? hP.isPathFrom.2.1 (by omega)
    have hpne : p ≠ a := fun hpa =>
      path_ne_of_ne_index hP.isPathFrom.1 (i := 1) (j := 0)
        (by omega) (by omega) (by omega) (hpa.trans hzero.symm)
    have hpTail : p ∈ P.tail := (mem_tail_iff_of_pathFrom hP.isPathFrom).2 ⟨hpP, hpne⟩
    have hpa : G.Adj p a := by
      have h := path_adj_succ hP.isPathFrom.1 (i := 0) (by omega)
      rw [hzero] at h
      exact h.symm
    exact hnolink (Or.inr ⟨p, hpTail, a, haQdrop, hpa⟩)
  · have hzTail : z ∈ P.tail :=
      (mem_tail_iff_of_pathFrom hP.isPathFrom).2 ⟨hzP, hza⟩
    by_cases hzv : z = v
    · let q : V := Q[Q.length - 2]
      have hqQ : q ∈ Q := List.getElem_mem (by omega)
      have hlast : Q[Q.length - 1]'(by omega) = v :=
        getElem_last_of_getLast? hQ.isPathFrom.2.2 (by omega)
      have hqne : q ≠ v := fun hqv =>
        path_ne_of_ne_index hQ.isPathFrom.1
          (i := Q.length - 2) (j := Q.length - 1) (by omega) (by omega) (by omega)
          (hqv.trans hlast.symm)
      have hqDrop : q ∈ Q.dropLast :=
        (mem_dropLast_iff_of_pathFrom hQ.isPathFrom).2 ⟨hqQ, hqne⟩
      have hvq : G.Adj v q := by
        have h := path_adj_succ hQ.isPathFrom.1 (i := Q.length - 2) (by omega)
        have hs : Q.length - 2 + 1 = Q.length - 1 := by omega
        have hlast' : Q[Q.length - 2 + 1]'(by omega) = v := by
          simpa only [hs] using hlast
        rw [hlast'] at h
        exact h.symm
      exact hnolink (Or.inr ⟨z, hzTail, q, hqDrop, hzv ▸ hvq⟩)
    · have hzDrop : z ∈ Q.dropLast :=
        (mem_dropLast_iff_of_pathFrom hQ.isPathFrom).2 ⟨hzQ, hzv⟩
      exact hnolink (Or.inl ⟨z, hzTail, hzDrop⟩)

omit [Fintype V] [DecidableEq V] in
/-- The edge half of the separation, in the convenient pointwise form used by
the parity arguments. -/
theorem halves_anticomplete_of_not_linked
    {G : SimpleGraph V} {P Q : List V}
    (hnolink : ¬ ((({z : V | z ∈ P.tail} ∩ {z : V | z ∈ Q.dropLast}).Nonempty) ∨
      ∃ p ∈ P.tail, ∃ q ∈ Q.dropLast, G.Adj p q)) :
    ∀ p ∈ P.tail, ∀ q ∈ Q.dropLast, ¬ G.Adj p q := by
  intro p hp q hq hpq
  exact hnolink (Or.inr ⟨p, hp, q, hq, hpq⟩)

end PaperLib.PerfectGraph
