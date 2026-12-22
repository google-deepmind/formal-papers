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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.MinimumImperfect.NoStarCutset
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.IsoInvariance
import Mathlib.Tactic.TypeStar

/-!
# Two vertices of `A` outside a component

Let `(A, B)` be a skew partition of a minimum imperfect graph and `P` a component of `A`. This file
shows that at least two vertices of `A` lie outside `P`. At least one does, because `A` is not
connected. If only one vertex `a` did, then `a` would have no neighbour in `P`, by the maximality of
`P`, so `a` would be adjacent in the complement to all of `A` but itself. Then `A` would be a star
cutset of the complement centred at `a`. The complement of a minimum imperfect graph is minimum
imperfect, and such a graph has no star cutset.

## Main results

* `exists_two_mem_sdiff`: two vertices outside the component

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* V. Chvátal, *Star-cutsets and perfect graphs*, J. Combin. Theory Ser. B 39 (1985) 189–199,
  doi:10.1016/0095-8956(85)90049-8
-/

public section

namespace PaperLib.PerfectGraph

/-- If `(A, B)` is a skew partition of a minimum imperfect graph `G` and `P` is a
component of `A`, then `A \ P` contains at least two distinct vertices. -/
theorem exists_two_mem_sdiff {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : MinimumImperfect G) {A B : Set V}
    (hskew : IsSkewPartition G A B) {P : Set V} (hP : IsComponent G A P) :
    ∃ a ∈ A \ P, ∃ b ∈ A \ P, a ≠ b := by
  classical
  obtain ⟨hABuniv, hABdisj, hAnotconn, hBnotanti⟩ := hskew
  obtain ⟨hPA, hPconn, hPmax⟩ := hP
  -- `A \ P` is nonempty since `A` is not connected.
  obtain ⟨a, ha⟩ : (A \ P).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro h
    rw [Set.sdiff_eq_empty] at h
    exact hAnotconn (Set.Subset.antisymm h hPA ▸ hPconn)
  refine ⟨a, ha, ?_⟩
  by_contra hno
  push Not at hno
  -- so `A \ P = {a}`
  have hsingle : ∀ b, b ∈ A \ P → b = a := fun b hb => (hno b hb).symm
  -- `a` has no neighbour in `P`, else `P ∪ {a}` would be a connected subset of `A`
  -- properly containing the component `P`
  have hnoadj : ∀ p ∈ P, ¬ G.Adj a p := by
    intro p hp hadj
    have hcon : ConnectedSet G (P ∪ {a}) :=
      connectedSet_union_singleton hPconn ⟨p, hp, hadj⟩
    have heq : P ∪ {a} = P :=
      hPmax (P ∪ {a}) Set.subset_union_left
        (Set.union_subset hPA (Set.singleton_subset_iff.mpr ha.1)) hcon
    exact ha.2 (heq ▸ Set.mem_union_right _ rfl)
  -- hence `a` is `Gᶜ`-adjacent to every other vertex of `A`
  have hstar : ∀ u ∈ A, u ≠ a → Gᶜ.Adj a u := by
    intro u huA hune
    have huP : u ∈ P := by
      by_contra hc
      exact hune (hsingle u ⟨huA, hc⟩)
    exact ⟨fun h => hune h.symm, hnoadj u huP⟩
  have hGc : MinimumImperfect Gᶜ :=
    minimumImperfect_compl hG
  have hskewc : IsSkewPartition Gᶜ B A :=
    isSkewPartition_compl.mpr ⟨hABuniv, hABdisj, hAnotconn, hBnotanti⟩
  exact not_admitsStarCutset_of_minimumImperfect Gᶜ hGc
    ⟨B, A, hskewc, a, ha.1, hstar⟩

end PaperLib.PerfectGraph
