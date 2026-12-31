/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.DegenerateAppearances.Reduction
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.DegenerateAppearances.StriationPartition
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.DegenerateAppearances.AttachedComponent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.DegenerateAppearances.NonneighbourInStrips
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.DegenerateAppearances.TwoJoinFromStrip
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.LongAntirung
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Strips
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.TwoVertexStrips
import Mathlib.Tactic.TypeStar

/-!
# The outcome of a maximal striation

Let `(S, T)` be a maximal striation, and let the other vertices be partitioned into the set `M` of
vertices with local neighbours and the set `N` of vertices that resolve the striation. This file
shows that `DoubleSplitOutcome` holds. If some vertex of `N` has a nonneighbour on a strip, then `G`
admits a balanced skew partition. So we may assume that `N` is complete to the strips and, by taking
complements, that `M` has no neighbours on the antistrips. If `M` and `N` are both nonempty, a
component of `M` and an anticomponent of `N` give a balanced skew partition. If only `M` is
nonempty, a component of `M` with no attachments or a middle vertex of an antistrip gives a balanced
skew partition, and otherwise one strip with the components attached to it is one side of a proper
2-join. If both sets are empty, there is a proper 2-join in `G` or its complement, unless every
strip and antistrip has two vertices, and then `G` is a double split graph.

## Main results

* `MaximalStriationPartition.outcome`: the four outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {m n : ℕ} {S : Fin m → StripTriple V}
  {T : Fin n → StripTriple V} {M N : Set V}

/-- Suppose every vertex off the striation is local and has no neighbour in an antistrip, and no
antistrip has a middle vertex. If some strip does not have exactly two vertices, or some vertex lies
off the striation, then `DoubleSplitOutcome` holds. -/
private theorem outcome_of_no_middle_vertices (h : MaximalStriationPartition G S T M ∅)
    (hM : ∀ f ∈ M, ∀ w ∈ ⋃ j, (T j).vertices, ¬ G.Adj f w)
    (hmid : ∀ j, (T j).middle = ∅)
    (hi : (∃ i, (S i).vertices.ncard ≠ 2) ∨ M.Nonempty) : DoubleSplitOutcome G := by
  by_cases hun : ∃ F, IsComponent G M F ∧ F.Nonempty ∧
      attachments G F (striationVertices S T) = ∅
  · obtain ⟨F, hF, hFne, hatt⟩ := hun
    exact Or.inr (Or.inl (h.balancedSkewPartition_of_unattached hF hFne hatt))
  have hMeq : (striationVertices S T)ᶜ = M := by rw [← h.union_eq, Set.union_empty]
  have hatt : ∀ F, IsComponent G M F → F.Nonempty →
      (attachments G F (striationVertices S T)).Nonempty ∧
        ∃ k, attachments G F (striationVertices S T) ⊆ (S k).vertices := fun F hF hFne =>
    ⟨Set.ne_empty_iff_nonempty.mp fun he => hun ⟨F, hF, hFne, he⟩,
      h.attachments_subset_strip hM hF⟩
  obtain ⟨i, hi⟩ : ∃ i, 2 < (S i).vertices.ncard ∨ ∃ F, IsComponent G M F ∧ F.Nonempty ∧
      attachments G F (striationVertices S T) ⊆ (S i).vertices := by
    rcases hi with ⟨i, hi⟩ | ⟨v, hv⟩
    · exact ⟨i, Or.inl (((h.toIsStriation.isStrip i).two_le_ncard).lt_of_ne hi.symm)⟩
    · obtain ⟨F, hF, hvF⟩ := exists_isComponent_mem G M hv
      obtain ⟨i, hi⟩ := h.attachments_subset_strip hM hF
      exact ⟨i, Or.inr ⟨F, hF, ⟨v, hvF⟩, hi⟩⟩
  exact Or.inr (Or.inr (Or.inl (Or.inl (h.toIsStriation.admitsProper2Join_of_strip
    (by rwa [hMeq]) hmid (by rwa [hMeq])))))

/-- Suppose every vertex off the striation is local and has no neighbour in an antistrip, and there
is such a vertex. Then `DoubleSplitOutcome` holds. -/
private theorem outcome_of_no_resolving_vertices (h : MaximalStriationPartition G S T M ∅)
    (hM : ∀ f ∈ M, ∀ w ∈ ⋃ j, (T j).vertices, ¬ G.Adj f w) (hMne : M.Nonempty) :
    DoubleSplitOutcome G := by
  by_cases hmid : ∀ j, (T j).middle = ∅
  · exact outcome_of_no_middle_vertices h hM hmid (Or.inr hMne)
  · push Not at hmid
    obtain ⟨j, z, hz⟩ := hmid
    exact Or.inr (Or.inl (h.balancedSkewPartition_of_middle_vertex hM hMne hz))

/-- If every vertex lies in the striation, then `DoubleSplitOutcome` holds. -/
private theorem outcome_of_no_outside_vertices (h : MaximalStriationPartition G S T ∅ ∅) :
    DoubleSplitOutcome G := by
  have hL := h.toIsStriation
  -- if no strip has a middle vertex, then the 2-join lies in the complement
  have hcompl : (∀ i, (S i).middle = ∅) → (∃ j, (T j).vertices.ncard ≠ 2) →
      DoubleSplitOutcome G := fun hmid hj => DoubleSplitOutcome.of_compl
    (outcome_of_no_middle_vertices h.compl (fun _ hf => hf.elim) hmid (Or.inl hj))
  have hpair : ∀ {H : SimpleGraph V} {R : StripTriple V}, IsStrip H R →
      R.vertices.ncard = 2 → R.middle = ∅ := by
    rintro H R hR hcard
    obtain ⟨a, b, rfl⟩ := hR.exists_eq_of_ncard_eq_two hcard
    rfl
  by_cases hmid : ∀ j, (T j).middle = ∅
  · by_cases hS : ∀ i, (S i).vertices.ncard = 2
    · by_cases hT : ∀ j, (T j).vertices.ncard = 2
      · refine Or.inl (hL.isDoubleSplitGraph_of_two_vertices ?_ hS hT)
        rw [← compl_compl (striationVertices S T), ← h.union_eq, Set.union_empty, Set.compl_empty]
      · push Not at hT
        exact hcompl (fun i => hpair (hL.isStrip i) (hS i)) hT
    · push Not at hS
      exact outcome_of_no_middle_vertices h (fun _ hf => hf.elim) hmid (Or.inl hS)
  · push Not at hmid
    obtain ⟨j, z, hz⟩ := hmid
    exact hcompl (middle_eq_empty_of_middle_vertex h.isBerge hL hz) ⟨j, fun hcard =>
      (hpair (hL.isAntistrip j) hcard).subset hz⟩

/-- Let `(S, T)` be a maximal striation, and let the other vertices be partitioned into the set `M`
of vertices with local neighbours and the set `N` of vertices that resolve the striation, as in
`MaximalStriationPartition`. Then `DoubleSplitOutcome` holds. -/
theorem MaximalStriationPartition.outcome (h : MaximalStriationPartition G S T M N) :
    DoubleSplitOutcome G := by
  by_cases hN : ∀ f ∈ N, ∀ u ∈ ⋃ i, (S i).vertices, G.Adj f u
  swap
  · push Not at hN
    obtain ⟨f, hf, u, hu, hfu⟩ := hN
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
    exact Or.inr (Or.inl (h.balancedSkewPartition_of_nonneighbour hf hi hfu))
  by_cases hM : ∀ f ∈ M, ∀ w ∈ ⋃ j, (T j).vertices, ¬ G.Adj f w
  swap
  · push Not at hM
    obtain ⟨f, hf, w, hw, hfw⟩ := hM
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hw
    exact Or.inr (Or.inl (admitsBalancedSkewPartition_compl.mp
      (h.compl.balancedSkewPartition_of_nonneighbour hf hj fun hfw' => hfw'.2 hfw)))
  rcases M.eq_empty_or_nonempty with rfl | hMne <;> rcases N.eq_empty_or_nonempty with rfl | hNne
  · exact outcome_of_no_outside_vertices h
  · exact DoubleSplitOutcome.of_compl (outcome_of_no_resolving_vertices h.compl
      (fun f hf u hu hfu => hfu.2 (hN f hf u hu)) hNne)
  · exact outcome_of_no_resolving_vertices h hM hMne
  · exact Or.inr (Or.inl (h.balancedSkewPartition_of_both_kinds hM hN hMne hNne))

end PaperLib.PerfectGraph
