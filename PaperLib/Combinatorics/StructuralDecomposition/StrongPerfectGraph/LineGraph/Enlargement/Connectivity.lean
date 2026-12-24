/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchFreeSide
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchVerticesReachable
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar

/-!
# The enlarged skeleton is 3-connected

Let `B` be a cyclically 3-connected graph whose vertices are branch-vertices except possibly `a` and
`b`, which lie on no common branch. This file shows that adding the edge `ab` gives a 3-connected
graph. This is the new skeleton of the enlargement.

## Main results

* `isKConnected_sup_edge_of_no_common_branch`: the new skeleton is 3-connected

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `B` be cyclically 3-connected, and let `a ≠ b` lie on no common branch, where every other
vertex of `B` is a branch-vertex. Then `B` with the edge `ab` added is 3-connected. Deleting at most
two vertices leaves the branch-vertices connected, and a remaining component would lie inside one
branch together with `a` and `b`. -/
theorem isKConnected_sup_edge_of_no_common_branch {W : Type*} [Finite W] (B : SimpleGraph W)
    (hc : CyclicallyThreeConnected B) (a b : W) (hab : a ≠ b)
    (hcover : ∀ v, v ∈ branchVertices B ∨ v = a ∨ v = b)
    (hnb : ¬ ∃ q, IsBranch B q ∧ a ∈ q ∧ b ∈ q) :
    IsKConnected (B ⊔ SimpleGraph.edge a b) 3 := by
  classical
  let C := B ⊔ SimpleGraph.edge a b
  have cedge : C.Adj a b := Or.inr (by simp [SimpleGraph.edge_adj, hab])
  have hcard : 3 < Nat.card W := by
    obtain ⟨n, J, hJ, ι, _, hi, _⟩ := hc
    exact lt_of_lt_of_le hJ.lt_card (Nat.card_le_card_of_injective ι hi)
  refine isKConnected_iff_of_finite.mpr ⟨hcard, ?_⟩
  intro S hS
  obtain ⟨z, hzb, hz⟩ : ∃ z ∈ branchVertices B, z ∈ Sᶜ := by
    obtain ⟨n, J, hJ, ι, T, hi, ht, hl, _, hd, hn, _, _⟩ := hc
    have hr := range_subset_branchVertices hi ht hl hd hn
      (three_le_degree_of_three_connected J hJ)
    by_contra hh
    have hs : Set.range ι ⊆ S := by
      intro z hz
      by_contra hnot
      exact hh ⟨z, hr hz, hnot⟩
    have hcard := Set.ncard_le_ncard hs (Set.toFinite _)
    rw [Set.ncard_range_of_injective hi, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hcard
    have hn : 3 < n := by simpa using hJ.lt_card
    omega
  have lift_reach : ∀ {x y}, ReachableIn B Sᶜ x y → ReachableIn C Sᶜ x y := by
    rintro x y ⟨hx, hy, ⟨w⟩⟩
    exact ⟨hx, hy, ⟨w.map (⟨id, fun {_ _} h => Or.inl h⟩ :
      (B.induce Sᶜ) →g (C.induce Sᶜ))⟩⟩
  have reaches : ∀ x ∈ Sᶜ, ReachableIn C Sᶜ x z := by
    intro x hx
    by_contra hn
    let E : Set W := {v | v ∈ Sᶜ ∧ ¬ ReachableIn C Sᶜ v z}
    have hclosedC : ∀ v ∈ E, ∀ w ∈ Sᶜ, C.Adj v w → w ∈ E := by
      intro v hv w hw hvw
      exact ⟨hw, fun h => hv.2 ((ReachableIn.of_adj hv.1 hw hvw).trans h)⟩
    have hclosedB : ∀ v ∈ E, ∀ w ∈ Sᶜ, B.Adj v w → w ∈ E := by
      intro v hv w hw hvw
      exact hclosedC v hv w hw (Or.inl hvw)
    have hnobranch : ∀ v ∈ E, v ∉ branchVertices B := by
      intro v hv hvb
      exact hv.2 (lift_reach (branch_reachableIn_compl_of_ncard_le_two
        hc S (by omega) hvb hzb hv.1 hz))
    have hxE : x ∈ E := ⟨hx, hn⟩
    have habES : a ∈ E ∪ S ∧ b ∈ E ∪ S := by
      rcases hcover x with hxb | hxa | hxb
      · exact (hnobranch x hxE hxb).elim
      · have haE : a ∈ E := hxa ▸ hxE
        refine ⟨Or.inl haE, ?_⟩
        by_cases hbS : b ∈ S
        · exact Or.inr hbS
        · exact Or.inl (hclosedC a haE b hbS cedge)
      · have hbE : b ∈ E := hxb ▸ hxE
        refine ⟨?_, Or.inl hbE⟩
        by_cases haS : a ∈ S
        · exact Or.inr haS
        · exact Or.inl (hclosedC b hbE a haS cedge.symm)
    obtain ⟨q, hq, hqs, _⟩ := branchless_side_contained B hc S E
      (by omega) ⟨x, hxE⟩ (fun _ h => h.1) hclosedB hnobranch
    exact hnb ⟨q, hq, hqs habES.1, hqs habES.2⟩
  have : Nonempty (↥Sᶜ) := ⟨⟨z, hz⟩⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨_, _, h⟩ := (reaches x x.property).trans (reaches y
      y.property).symm
  exact h

end PaperLib.PerfectGraph
