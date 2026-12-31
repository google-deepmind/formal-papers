/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.SimpleGraph.VertexCritical
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import Mathlib.Tactic.TypeStar

/-!
# A separation when there is no link

This file shows that if no connected set outside `Z` has neighbours in both `S` and `T`, then the
vertices outside `Z` split into two anticomplete sets, one containing `S` and the other `T`.

## Main results

* `exists_anticomplete_partition_of_no_link`: with no link, the rest splits into two anticomplete
  parts

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `S` and `T` be disjoint sets outside `Z`, and suppose no connected set outside `Z` has a
neighbour in `S` and a neighbour in `T`. Then the complement of `Z` is the union of two disjoint
anticomplete sets `L` and `M` with `S ⊆ L` and `T ⊆ M`. -/
theorem exists_anticomplete_partition_of_no_link (G : SimpleGraph V) (Z S T : Set V)
    (hSZ : ∀ x ∈ S, x ∉ Z) (hTZ : ∀ x ∈ T, x ∉ Z) (hST : Disjoint S T)
    (hno : ∀ F : Set V, ConnectedSet G F → (∀ x ∈ F, x ∉ Z) →
      (∃ s ∈ S, ∃ f ∈ F, G.Adj s f) → (∃ t ∈ T, ∃ f ∈ F, G.Adj t f) → False) :
    ∃ L M : Set V, L ∪ M = Zᶜ ∧ Disjoint L M ∧ G.IsAntiCompleteBetween L M ∧ S ⊆ L ∧ T ⊆ M := by
  -- `L` is the set of vertices that a connected set outside `Z` joins to a vertex of `S`
  let L : Set V := {x | ∃ C ⊆ Zᶜ, ConnectedSet G C ∧ x ∈ C ∧ (C ∩ S).Nonempty}
  have hLZ : L ⊆ Zᶜ := fun x ⟨_, hC, _, hx, _⟩ => hC hx
  refine ⟨L, Zᶜ \ L, Set.union_sdiff_cancel hLZ, Set.disjoint_sdiff_right, ?_,
    fun s hs => ⟨{s}, Set.singleton_subset_iff.mpr (hSZ s hs), connectedSet_singleton G s, rfl, s,
      rfl, hs⟩, fun t ht => ⟨hTZ t ht, ?_⟩⟩
  · rintro x ⟨C, hC, hconn, hx, hCS⟩ y ⟨hyZ, hyL⟩ hxy
    exact hyL ⟨C ∪ {y}, Set.union_subset hC (Set.singleton_subset_iff.mpr hyZ),
      hconn.union_singleton ⟨x, hx, hxy.symm⟩, Or.inr rfl,
      hCS.mono (Set.inter_subset_inter_left S Set.subset_union_left)⟩
  · -- a connected set that contains `s ∈ S` and `t` has neighbours of both
    rintro ⟨C, hC, hconn, htC, s, hsC, hsS⟩
    have hst : s ≠ t := fun h => Set.disjoint_left.mp hST hsS (h ▸ ht)
    exact hno C hconn hC ⟨s, hsS, hconn.exists_adj hsC htC hst⟩
      ⟨t, ht, hconn.exists_adj htC hsC hst.symm⟩

end PaperLib.PerfectGraph
