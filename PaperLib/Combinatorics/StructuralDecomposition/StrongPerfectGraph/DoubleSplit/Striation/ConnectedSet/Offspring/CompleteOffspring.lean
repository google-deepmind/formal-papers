/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.ConnectedSet.Offspring.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.ConnectedSet.Offspring.AntirungEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.ConnectedSet.Offspring.AntirungSurgery
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Strips
import Mathlib.Tactic.TypeStar

/-!
# The two offspring of an antistrip are complete

Let `R` be an odd path from `r` to `s` off a striation of a Berge graph, with no neighbours on the
strips, whose ends share the antistrips. Let `T = (X, Z, Y)` be an antistrip. This file shows that
the offspring of `T` belonging to the neighbours of `r` is complete to the one belonging to the
neighbours of `s`. A nonedge between them can be moved, by surgery on antirungs, to a nonedge `pq`
with both ends in `X` or both in `Y`. Such `p` and `q` have a common neighbour `d` on any strip, and
then `d-p-r-R-s-q-d` is an odd hole.

## Main results

* `IsPathOffStrips.offspring_complete`: the offspring are complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Let the strip `S` be parallel or co-parallel to the antistrip `T`. Two vertices that both lie in
the first set of `T`, or both lie in its last set, have a common neighbour in `S`. One end set of
`S` is complete to the first and middle sets of `T`, and the other is complete to the middle and
last sets. -/
private theorem exists_strip_common_neighbour_of_same_end {V : Type*} {G : SimpleGraph V}
    {S T : StripTriple V} (hS : IsStrip G S)
    (hpc : ParallelStripAntistrip G S T ∨ CoParallel G S T)
    {p q : V} (hpos : (p ∈ T.left ∧ q ∈ T.left) ∨ (p ∈ T.right ∧ q ∈ T.right)) :
    ∃ d ∈ S.vertices, G.Adj d p ∧ G.Adj d q := by
  obtain ⟨a, ha⟩ := hS.left_nonempty
  obtain ⟨b, hb⟩ := hS.right_nonempty
  have hA := S.left_subset ha
  have hB := S.right_subset hb
  rcases hpos with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> rcases hpc with h | h
  · exact ⟨a, hA, h.complete_left ha (Or.inl hp), h.complete_left ha (Or.inl hq)⟩
  · exact ⟨b, hB, h.complete_right hb (Or.inl hp), h.complete_right hb (Or.inl hq)⟩
  · exact ⟨b, hB, h.complete_right hb (Or.inl hp), h.complete_right hb (Or.inl hq)⟩
  · exact ⟨a, hA, h.complete_left ha (Or.inl hp), h.complete_left ha (Or.inl hq)⟩

variable {V ι κ : Type*} {G : SimpleGraph V} {S : ι → StripTriple V}
  {T : κ → StripTriple V} {R : List V} {r s : V}
  {j : κ}

/-- A vertex of the offspring of `T j` for the neighbours of `r` lies on an antirung from `a` to
`b`, where `r` is adjacent to `a` and not to `b`, and `s` is adjacent to `b` and not to `a`. -/
private theorem exists_antirung_of_mem_offspring (hG : IsBerge G) (hL : IsStriation G S T)
    (hR : IsPathOffStrips G S T R r s) {u : V}
    (hu : u ∈ offspringVertices G (T j) {z : V | G.Adj r z}) :
    ∃ Q a b, IsSRung Gᶜ (T j) Q ∧ u ∈ Q ∧ IsPathFrom Gᶜ Q a b ∧ a ∈ (T j).left ∧ b ∈ (T j).right ∧
      G.Adj r a ∧ ¬ G.Adj s a ∧ G.Adj s b ∧ ¬ G.Adj r b := by
  obtain ⟨Q, a, b, hQ, hab, huQ, hra⟩ := hu
  obtain ⟨ha, hb⟩ := hQ.ends_mem hab
  have hsa : ¬ G.Adj s a := fun h => hR.not_adj_both j a (Or.inl ha) ⟨hra, h⟩
  obtain ⟨-, hsb⟩ := (hR.adj_ends_of_antirung hG hL hQ hab).resolve_right fun h => hsa h.1
  exact ⟨Q, a, b, hQ, huQ, hab, ha, hb, hra, hsa, hsb,
    fun h => hR.not_adj_both j b (Or.inr hb) ⟨h, hsb⟩⟩

/-- Let `p` and `q` both lie in the first set of an antistrip, or both in its last set. If `p` is
adjacent to `r` and not to `s`, and `q` is adjacent to `s` and not to `r`, then `p` and `q` are
adjacent. -/
private theorem adj_of_same_end (hG : IsBerge G) (hL : IsStriation G S T)
    (hR : IsPathOffStrips G S T R r s) {p q : V} (hp : p ∈ (T j).vertices)
    (hq : q ∈ (T j).vertices) (hrp : G.Adj r p) (hsp : ¬ G.Adj s p) (hsq : G.Adj s q)
    (hrq : ¬ G.Adj r q)
    (hpos : (p ∈ (T j).left ∧ q ∈ (T j).left) ∨ (p ∈ (T j).right ∧ q ∈ (T j).right)) :
    G.Adj p q := by
  by_contra hpq
  have ⟨i, _⟩ := hL.nontrivial_strips
  obtain ⟨d, hd, hdp, hdq⟩ := exists_strip_common_neighbour_of_same_end (hL.isStrip i)
    (hL.parallel_or_coParallel i j) hpos
  have hnot : ∀ v ∈ (T j).vertices, v ∉ R := fun v hv hvR =>
    hR.notMem v hvR (antistrip_subset_striationVertices S T j hv)
  obtain ⟨v, hv, hdv⟩ := exists_adj_of_odd_pathLength_of_two_attachments hG hR.isPathFrom hR.odd hpq
    (hR.isPathFrom.adj_iff_eq_first hrp.symm (fun h => hsp h.symm)
      fun v hv h => hR.not_adj_interior v hv j p hp h.symm)
    (hR.isPathFrom.adj_iff_eq_last (fun h => hrq h.symm) hsq.symm
      fun v hv h => hR.not_adj_interior v hv j q hq h.symm) hdp hdq
  exact hR.not_adj_strip v hv i d hd hdv.symm

/-- Let `G` be Berge with a striation, and let `R` be a path from `r` to `s` off the strips that
shares the antistrips. Then for every antistrip, its offspring for the neighbours of `r` is complete
to its offspring for the neighbours of `s`. -/
theorem IsPathOffStrips.offspring_complete (hG : IsBerge G) (hL : IsStriation G S T)
    (hR : IsPathOffStrips G S T R r s) (j : κ) :
    G.IsCompleteBetween (offspring G (T j) {z : V | G.Adj r z}).vertices
      (offspring G (T j) {z : V | G.Adj s z}).vertices := by
  rw [vertices_offspring, vertices_offspring]
  intro u hu v hv
  by_contra huv
  have hT := hL.isAntistrip j
  have huT := offspringVertices_subset _ _ hu
  have hvT := offspringVertices_subset _ _ hv
  obtain ⟨Q, a, b, hQ, huQ, hab, ha, hb, hra, hsa, hsb, hrb⟩ :=
    exists_antirung_of_mem_offspring hG hL hR hu
  obtain ⟨Q', a', b', hQ', hvQ', hab', ha', hb', hsa', hra', hrb', hsb'⟩ :=
    exists_antirung_of_mem_offspring hG hL hR.reverse hv
  -- an antirung through the nonedge `uv` would have both ends adjacent to one of `r` and `s`
  by_cases h₁ : u ≠ b ∧ v ≠ a'
  · obtain ⟨P, hP, hPab⟩ := hT.exists_antirung_of_not_adj ha hb'
      (hQ.reachableIn_first hab huQ h₁.1) (hQ'.reachableIn_last hab' hvQ' h₁.2) huv
    rcases hR.adj_ends_of_antirung hG hL hP hPab with h | h
    · exact hsb' h.2
    · exact hsa h.1
  by_cases h₂ : u ≠ a ∧ v ≠ b'
  · obtain ⟨P, hP, hPab⟩ := hT.exists_antirung_of_not_adj ha' hb
      (hQ'.reachableIn_first hab' hvQ' h₂.2) (hQ.reachableIn_last hab huQ h₂.1)
      fun h => huv h.symm
    rcases hR.adj_ends_of_antirung hG hL hP hPab with h | h
    · exact hra' h.1
    · exact hrb h.2
  -- otherwise `u` and `v` are both first ends or both last ends
  by_cases hua : u = a
  · have hva : v = a' := by
      by_contra hva
      exact h₁ ⟨fun hub => hT.ends_ne_of_isSRung hQ hab (hua.symm.trans hub), hva⟩
    rw [hua] at huv huT
    rw [hva] at huv hvT
    exact huv (adj_of_same_end hG hL hR huT hvT hra hsa hsa' hra' (Or.inl ⟨ha, ha'⟩))
  · have hvb : v = b' := by
      by_contra hvb
      exact h₂ ⟨hua, hvb⟩
    have hub : u = b := by
      by_contra hub
      exact h₁ ⟨hub, fun hva => hT.ends_ne_of_isSRung hQ' hab' (hva.symm.trans hvb)⟩
    rw [hub] at huv huT
    rw [hvb] at huv hvT
    exact huv (adj_of_same_end hG hL hR hvT huT hrb' hsb' hsb hrb (Or.inr ⟨hb', hb⟩)).symm

end PaperLib.PerfectGraph
