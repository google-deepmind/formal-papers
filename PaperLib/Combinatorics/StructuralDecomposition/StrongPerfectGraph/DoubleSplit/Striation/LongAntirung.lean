/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.EndPatterns
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.FromTwist
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.OddLengths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.StriationComplement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Strips
import Mathlib.Tactic.TypeStar

/-!
# A long antirung makes every rung a single edge

In a striation of a Berge graph, every strip and every antistrip lie in a common twist, and a twist
gives a knot. By the result on the lengths in a knot, if one antirung is longer than one edge, then
every rung is a single edge. As a consequence, a vertex of the middle set of an antistrip is
adjacent to every vertex of every strip, and then no strip has a middle vertex.

## Main results

* `IsStriation.exists_twist_with_fixed_strip`: a twist through a given strip
* `all_rungs_one_of_long_antirung`: a long antirung makes every rung short
* `middle_vertex_complete_strip`: middle vertices of antistrips see every strip
* `middle_eq_empty_of_middle_vertex`: strips and antistrips do not both have middle vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V ι κ : Type*} {G : SimpleGraph V} {S : ι → StripTriple V} {T : κ → StripTriple V}
  {i : ι} {j : κ} {P Q : List V} {z : V}

/-- In a striation, for every two distinct strips `Sᵢ` and `Sᵢ'` and every antistrip `Tⱼ` there is
an antistrip `Tⱼ'` with `j ≠ j'` such that `(Sᵢ, Sᵢ', Tⱼ, Tⱼ')` is a twist. -/
private theorem exists_twist_with_fixed_antistrip (hL : IsStriation G S T) {i i' : ι}
    (hii' : i ≠ i') (j : κ) : ∃ j', j ≠ j' ∧ IsTwist G (S i) (S i') (T j) (T j') := by
  -- the strips agree on some antistrip `T c` and disagree on some antistrip `T d`
  obtain ⟨c, d, hcd, hc, hd⟩ : ∃ c d, c ≠ d ∧ AgreeOn G (S i) (S i') (T c) ∧
      DisagreeOn G (S i) (S i') (T d) := by
    obtain ⟨c, d, hcd, h | h⟩ := hL.exists_isTwist_of_strips hii'
    exacts [⟨c, d, hcd, h⟩, ⟨d, c, hcd.symm, h⟩]
  have hj : AgreeOn G (S i) (S i') (T j) ∨ DisagreeOn G (S i) (S i') (T j) := by
    rcases hL.parallel_or_coParallel i j with h | h <;>
      rcases hL.parallel_or_coParallel i' j with h' | h' <;> simp [AgreeOn, DisagreeOn, h, h']
  -- so one of `c` and `d` goes with `j`
  rcases hj with hj | hj
  · by_cases hjd : j = d
    · exact ⟨c, hjd ▸ hcd.symm, Or.inr ⟨hc, hjd ▸ hd⟩⟩
    · exact ⟨d, hjd, Or.inl ⟨hj, hd⟩⟩
  · by_cases hjc : j = c
    · exact ⟨d, hjc ▸ hcd, Or.inl ⟨hjc ▸ hc, hd⟩⟩
    · exact ⟨c, hjc, Or.inr ⟨hc, hj⟩⟩

/-- In a striation `(S, T)`, for every strip `Sᵢ` and every two distinct antistrips `Tⱼ` and `Tⱼ'`,
there is a strip `Sᵢ'` with `i ≠ i'` such that `(Sᵢ, Sᵢ', Tⱼ, Tⱼ')` is a twist. -/
theorem IsStriation.exists_twist_with_fixed_strip (hL : IsStriation G S T) (i : ι) {j j' : κ}
    (hjj' : j ≠ j') : ∃ i', i ≠ i' ∧ IsTwist G (S i) (S i') (T j) (T j') :=
  have hd := hL.disjoint_strip_antistrip
  have ⟨k, hik, htw⟩ := exists_twist_with_fixed_antistrip hL.compl hjj' i
  ⟨k, hik, (isTwist_compl (hd i j) (hd i j') (hd k j) (hd k j')).mp htw⟩

/-- Let `G` be Berge with a striation. If some antirung does not have length one, then every rung of
every strip has length one. -/
theorem all_rungs_one_of_long_antirung [Finite V] (hG : IsBerge G) (hL : IsStriation G S T)
    (hQ : IsSRung Gᶜ (T j) Q) (hQlong : pathLength Q ≠ 1) (hP : IsSRung G (S i) P) :
    pathLength P = 1 := by
  obtain ⟨i', hii'⟩ := hL.exists_ne_strip i
  obtain ⟨j', hjj', htw⟩ := exists_twist_with_fixed_antistrip hL hii' j
  obtain ⟨P', hP'⟩ := (hL.isStrip i').exists_isSRung
  obtain ⟨Q', hQ'⟩ := (hL.isAntistrip j').exists_isSRung
  obtain ⟨k, hkP, hkQ⟩ := hL.exists_knot_of_twist (i := ![i, i']) (j := ![j, j']) hii' hjj' htw
    (P := ![P, P']) (Q := ![Q, Q']) (Fin.forall_fin_two.mpr ⟨hP, hP'⟩)
    (Fin.forall_fin_two.mpr ⟨hQ, hQ'⟩)
  rcases (k.odd_and_short hG).2.2 with h | h
  · simpa [hkP] using h 0
  · exact absurd (by simpa [hkQ] using h 0) hQlong

/-- Let `G` be Berge with a striation. If some antistrip has a middle vertex, then every rung of
every strip has length one. -/
private theorem rungs_one_of_middle_vertex [Finite V] (hG : IsBerge G) (hL : IsStriation G S T)
    (hz : z ∈ (T j).middle) (hP : IsSRung G (S i) P) : pathLength P = 1 :=
  have hT := hL.isAntistrip j
  have ⟨_, hQ, hzQ⟩ := hT.exists_isSRung_mem ((T j).middle_subset hz)
  all_rungs_one_of_long_antirung hG hL hQ (hT.pathLength_ne_one_of_mem_middle hQ hzQ hz) hP

/-- Let `G` be Berge with a striation. If some antistrip has a middle vertex, then no strip has
one. -/
theorem middle_eq_empty_of_middle_vertex [Finite V] (hG : IsBerge G) (hL : IsStriation G S T)
    (hz : z ∈ (T j).middle) (i : ι) : (S i).middle = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hv =>
    have ⟨_, hP, hvP⟩ := (hL.isStrip i).exists_isSRung_mem ((S i).middle_subset hv)
    (hL.isStrip i).pathLength_ne_one_of_mem_middle hP hvP hv
      (rungs_one_of_middle_vertex hG hL hz hP)

/-- Let `G` be Berge with a striation. A vertex of the middle set of an antistrip is adjacent to
every vertex of every strip, since every rung is a single edge. -/
theorem middle_vertex_complete_strip [Finite V] (hG : IsBerge G) (hL : IsStriation G S T) (i : ι)
    (j : κ) (hz : z ∈ (T j).middle) : ∀ v ∈ (S i).vertices, G.Adj z v := by
  intro v hv
  obtain ⟨P, hP, hvP⟩ := (hL.isStrip i).exists_isSRung_mem hv
  obtain ⟨a, b, hab, ha, hb⟩ := hP.exists_ends
  obtain ⟨haz, hbz⟩ :=
    (adj_pattern_of_parallel_or_coParallel (hL.parallel_or_coParallel i j) ha hb).1 z hz
  rw [hab.eq_pair_of_length_one (rungs_one_of_middle_vertex hG hL hz hP), List.mem_pair] at hvP
  rcases hvP with rfl | rfl
  exacts [haz.symm, hbz.symm]

end PaperLib.PerfectGraph
