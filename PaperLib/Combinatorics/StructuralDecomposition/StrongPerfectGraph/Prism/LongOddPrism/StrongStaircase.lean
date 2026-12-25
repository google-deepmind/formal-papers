/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.FromPrism

/-!
# A prism with a long path gives a strongly maximal staircase

Let `G` be a graph with a prism that has a path of length at least three. This file shows that `G`
or its complement has a strongly maximal staircase. The long path of the prism is the banister of a
staircase in `G`. Among all staircases in `G` and in its complement, take one whose strip has a
maximal vertex set.

## Main results

* `IsPrism.exists_stronglyMaximalStaircase`: the staircase

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- If `G` has a prism with a path of length at least three, then `G` or its complement has a
strongly maximal staircase. -/
theorem IsPrism.exists_stronglyMaximalStaircase {V : Type*} [Finite V] {G : SimpleGraph V}
    {a b : Fin 3 → V} {R : Fin 3 → List V} (h : IsPrism G a b R) {k : Fin 3}
    (hk : 3 ≤ pathLength (R k)) : ∃ H, (H = G ∨ H = Gᶜ) ∧
      ∃ (A C B : Set V) (a₀ : V) (R₀ : List V) (b₀ : V),
        StronglyMaximalStaircase H A C B a₀ R₀ b₀ := by
  obtain ⟨A₁, C₁, B₁, h₁⟩ := h.exists_isStaircase hk
  obtain ⟨S, ⟨H, hH, A, C, B, a₀, R₀, b₀, hK, rfl⟩, hmax⟩ := (Set.toFinite {S : Set V |
    ∃ H, (H = G ∨ H = Gᶜ) ∧ ∃ (A C B : Set V) (a₀ : V) (R₀ : List V) (b₀ : V),
      IsStaircase H A C B a₀ R₀ b₀ ∧ A ∪ B ∪ C = S}).exists_maximal
    ⟨_, G, Or.inl rfl, A₁, C₁, B₁, _, _, _, h₁, rfl⟩
  have hHc : Hᶜ = G ∨ Hᶜ = Gᶜ := hH.elim (fun h => Or.inr (h ▸ rfl))
    fun h => Or.inl (h ▸ compl_compl G)
  refine ⟨H, hH, A, C, B, a₀, R₀, b₀, ⟨hK, ?_⟩, Or.inr ?_⟩
  · intro A' C' B' a₀' R₀' b₀' hK' _ _ _ hlt
    exact hlt.not_subset (hmax ⟨H, hH, A', C', B', a₀', R₀', b₀', hK', rfl⟩ hlt.subset)
  · intro A' C' B' a₀' R₀' b₀' hK' hlt
    exact hlt.not_subset (hmax ⟨Hᶜ, hHc, A', C', B', a₀', R₀', b₀', hK', rfl⟩ hlt.subset)

end PaperLib.PerfectGraph
