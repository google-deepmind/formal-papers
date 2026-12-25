/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import Mathlib.Tactic.TypeStar

/-!
# Non-cut vertices of a connected set

A connected set with at least two vertices has two vertices whose removal leaves it connected. More
generally, if a connected set `A` properly contains a connected set `F`, then some vertex of `A`
outside `F` can be removed. The same fact for anticonnected sets follows in the complement.

## Main results

* `ConnectedSet.exists_noncut_outside`: a non-cut vertex outside a connected subset
* `ConnectedSet.exists_two_noncut`: two non-cut vertices
* `AnticonnectedSet.exists_two_nonanticut`: the version for anticonnected sets

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Let `F ⊆ A` be connected sets with `F ≠ A`. Then some `f ∈ A \ F` leaves `A \ {f}` connected.
Take a maximal connected set `M` with `F ⊆ M ⊆ A` and `M ≠ A`. Some vertex `f` of `A` outside `M`
has a neighbour in `M`, or `M` is empty. In both cases adding `f` to `M` gives a connected set, so
it gives `A`. -/
theorem ConnectedSet.exists_noncut_outside [Finite V] {A F : Set V} (hA : ConnectedSet G A)
    (hF : ConnectedSet G F) (hFA : F ⊆ A) (hne : F ≠ A) :
    ∃ f ∈ A \ F, ConnectedSet G (A \ {f}) := by
  obtain ⟨M, ⟨hFM, hMA, hM, hMne⟩, hmax⟩ := Set.Finite.exists_maximal
    (Set.toFinite {M : Set V | F ⊆ M ∧ M ⊆ A ∧ ConnectedSet G M ∧ M ≠ A})
    ⟨F, Set.Subset.rfl, hFA, hF, hne⟩
  obtain ⟨f, hfA, hfM, hMf⟩ : ∃ f ∈ A, f ∉ M ∧ ConnectedSet G (M ∪ {f}) := by
    obtain ⟨w, hwA, hwM⟩ := Set.exists_of_ssubset (hMA.ssubset_of_ne hMne)
    rcases M.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
    · exact ⟨w, hwA, hwM, by simpa using connectedSet_singleton G w⟩
    · obtain ⟨m, -, hm, f, hfA, hfM, hadj⟩ :=
        (hA.reachableIn Set.Subset.rfl (hMA hr) hwA).exists_adj_of_mem_of_notMem hr hwM
      exact ⟨f, hfA, hfM, hM.union_singleton ⟨m, hm, hadj.symm⟩⟩
  have hMf : M ∪ {f} = A := by
    by_contra h
    have hsub : M ∪ {f} ⊆ M := hmax (y := M ∪ {f}) ⟨hFM.trans Set.subset_union_left,
      Set.union_subset hMA (Set.singleton_subset_iff.mpr hfA), hMf, h⟩ Set.subset_union_left
    exact hfM (hsub (Or.inr rfl))
  refine ⟨f, ⟨hfA, fun h => hfM (hFM h)⟩, ?_⟩
  rwa [← hMf, Set.union_sdiff_right, Set.sdiff_singleton_eq_self hfM]

/-- A connected set with more than one vertex has two distinct vertices whose removal leaves it
connected. The first is a vertex outside a one-vertex set, and the second is a vertex other than the
first. -/
theorem ConnectedSet.exists_two_noncut [Finite V] {S : Set V} (hS : ConnectedSet G S)
    (hns : ¬ S.Subsingleton) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
      ConnectedSet G (S \ {a}) ∧ ConnectedSet G (S \ {b}) := by
  have key : ∀ r ∈ S, ∃ f ∈ S \ {r}, ConnectedSet G (S \ {f}) := fun r hr =>
    hS.exists_noncut_outside (connectedSet_singleton G r) (Set.singleton_subset_iff.mpr hr)
      fun h => hns (h ▸ Set.subsingleton_singleton)
  obtain ⟨r, hr⟩ := (Set.not_subsingleton_iff.mp hns).nonempty
  obtain ⟨a, ha, hca⟩ := key r hr
  obtain ⟨b, hb, hcb⟩ := key a ha.1
  exact ⟨a, ha.1, b, hb.1, fun h => hb.2 h.symm, hca, hcb⟩

/-- An anticonnected set with more than one vertex has two distinct vertices whose removal leaves it
anticonnected. -/
theorem AnticonnectedSet.exists_two_nonanticut [Finite V] {S : Set V} (hS : AnticonnectedSet G S)
    (hns : ¬ S.Subsingleton) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
      AnticonnectedSet G (S \ {a}) ∧ AnticonnectedSet G (S \ {b}) :=
  hS.exists_two_noncut (G := Gᶜ) hns

end PaperLib.PerfectGraph
