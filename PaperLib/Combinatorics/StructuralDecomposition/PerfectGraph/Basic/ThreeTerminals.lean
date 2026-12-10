/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
import Mathlib.Tactic.TypeStar

/-!
# A minimal connected set meeting three sets

Let `F` be a smallest connected set meeting three pairwise disjoint sets `N₀, N₁, N₂`. This file
picks a vertex `vᵢ` of `F` in each `Nᵢ` and shows that `F` is the only connected subset of `F`
containing all three. It is used when a set catches a triangle.

## Main results

* `exists_witnesses_of_minimal_connected`: the three witnesses

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `F` meet each of `N 0, N 1, N 2`, with no vertex of `F` in two of them, and suppose no
connected subset of `F` meeting all three is smaller than `F`. Then there are distinct `v i ∈ F ∩ N
i` such that every connected subset of `F` containing all `v i` is `F`. -/
theorem exists_witnesses_of_minimal_connected
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (F : Set V) (N : Fin 3 → Set V)
    (hmeet : ∀ i : Fin 3, ∃ f ∈ F, f ∈ N i)
    (hsep : ∀ w ∈ F, ∀ i j : Fin 3, i ≠ j → ¬ (w ∈ N i ∧ w ∈ N j))
    (hmin : ∀ S : Set V, S ⊆ F → ConnectedSet G S →
      (∀ i : Fin 3, ∃ f ∈ S, f ∈ N i) → F.ncard ≤ S.ncard) :
    ∃ v : Fin 3 → V,
      (∀ i : Fin 3, v i ∈ F ∧ v i ∈ N i) ∧
      (∀ i j : Fin 3, i ≠ j → v i ≠ v j) ∧
      (∀ S : Set V, S ⊆ F → ConnectedSet G S →
        (∀ i : Fin 3, v i ∈ S) → S = F) := by
  have := Fintype.ofFinite V
  classical
  choose v hvF hvN using hmeet
  refine ⟨v, ?_, ?_, ?_⟩
  · intro i
    exact ⟨hvF i, hvN i⟩
  · intro i j hij hvij
    apply (hsep (v i) (hvF i) i j hij)
    refine ⟨hvN i, ?_⟩
    rw [hvij]
    exact hvN j
  · intro S hSF hconnected hvS
    apply Set.eq_of_subset_of_ncard_le hSF
    · apply hmin S hSF hconnected
      intro i
      exact ⟨v i, hvS i, hvN i⟩

end PaperLib.PerfectGraph
