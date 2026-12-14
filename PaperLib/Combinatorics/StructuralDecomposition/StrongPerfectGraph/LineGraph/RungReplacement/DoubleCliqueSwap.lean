/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.ReplacedAppearanceData
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominanceUnderCliqueSwap
import Mathlib.Tactic.TypeStar

/-!
# Replacing both end cliques

This file treats the rung replacement that changes both end cliques of the distinguished branch. It
shows that every vertex of `Y` is still dominant for the new cliques and that `Y` is still a maximal
anticonnected set of dominant vertices.

## Main results

* `dominance_and_maximality_of_double_swap`: dominance and maximality survive a change of both
  cliques

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- If a vertex `p` is complete to `N \ {r}` and has no neighbour in `T`, then `N \ {r}` lies in
`X`. A vertex of `N \ {r}` outside `X` would be in `T`. -/
theorem clique_remainder_subset_of_no_T {V : Type*} (G : SimpleGraph V)
    (N K Rset X X₁ T : Set V) (r p : V) (hNK : N ⊆ K)
    (hr : N ∩ Rset = {r}) (hX₁ : X₁ ⊆ X) (hT : T = (K \ Rset) \ X₁)
    (hp : ∀ x ∈ N \ {r}, G.Adj p x) (hpT : ∀ x ∈ T, ¬ G.Adj p x) :
    N \ {r} ⊆ X := by
  intro x hx
  by_contra hxX
  have hxR : x ∉ Rset := by
    intro hxR
    exact hx.2 (hr ▸ (show x ∈ N ∩ Rset from ⟨hx.1, hxR⟩))
  have hxT : x ∈ T := by
    rw [hT]
    exact ⟨⟨hNK hx.1, hxR⟩, fun h => hxX (hX₁ h)⟩
  exact hpT x hxT (hp x hx)

/-- The dominance and maximality part of the same-branch case, once both old clique
remainders are common neighbours of `Y`. -/
theorem dominance_and_maximality_of_double_swap {V U : Type*}
    [Finite V] [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (N₁ N₂ K Rset T F Y : Set V) (a : BranchAppearance G J)
    {r₁ r₂ p₁ p₂ : V} {P : List V}
    (d : IsSameBranchReplacement G N₁ N₂ K Rset T F a r₁ r₂ p₁ p₂ P)
    (hN₁K : N₁ ⊆ K) (hN₂K : N₂ ⊆ K)
    (hFK : ∀ x ∈ F, x ∉ K) (hFX : ∀ x ∈ F, ¬ VertexComplete G x Y)
    (hYmax : ∀ Y' : Set V, Y ⊆ Y' → AnticonnectedSet G Y' →
      (∀ y ∈ Y', IsDominantFor G N₁ N₂ y) → Y' = Y)
    (h₁ : ∀ x ∈ N₁ \ {r₁}, VertexComplete G x Y)
    (h₂ : ∀ x ∈ N₂ \ {r₂}, VertexComplete G x Y) :
    (∀ y ∈ Y, IsDominantFor G a.leftClique a.rightClique y) ∧
      (∀ Y' : Set V, Y ⊆ Y' → AnticonnectedSet G Y' →
        (∀ y ∈ Y', IsDominantFor G a.leftClique a.rightClique y) → Y' = Y) := by
  classical
  have hp₁F := d.mem_F p₁ (isPathFrom_ends_mem d.isPathFrom).1
  have hp₂F := d.mem_F p₂ (isPathFrom_ends_mem d.isPathFrom).2
  have hp₁N : p₁ ∈ a.leftClique := by rw [d.leftClique_eq]; exact Or.inr rfl
  have hp₂N : p₂ ∈ a.rightClique := by rw [d.rightClique_eq]; exact Or.inr rfl
  have hrem₁ : ∀ x ∈ a.leftClique \ {p₁}, VertexComplete G x Y := by
    rintro x ⟨hx, hxp⟩
    rw [d.leftClique_eq] at hx
    exact h₁ x (hx.resolve_right hxp)
  have hrem₂ : ∀ x ∈ a.rightClique \ {p₂}, VertexComplete G x Y := by
    rintro x ⟨hx, hxp⟩
    rw [d.rightClique_eq] at hx
    exact h₂ x (hx.resolve_right hxp)
  refine ⟨dominant_of_complete_remainders G a.leftClique a.rightClique Y
    p₁ p₂ hrem₁ hrem₂, ?_⟩
  intro Y' hYY' hY'anti hY'dom
  have hsmall := a.cliques_diff_complete_subsingleton hG hJ Y' hY'anti hY'dom
  have hc₁ := complete_remainder_of_missing_end G a.leftClique Y Y' p₁ hYY' hp₁N
    (hFX p₁ hp₁F) hsmall.1
  have hc₂ := complete_remainder_of_missing_end G a.rightClique Y Y' p₂ hYY' hp₂N
    (hFX p₂ hp₂F) hsmall.2
  apply hYmax Y' hYY' hY'anti
  apply dominant_of_complete_remainders G N₁ N₂ Y' r₁ r₂
  · intro x hx
    apply hc₁ x
    refine ⟨?_, ?_⟩
    · rw [d.leftClique_eq]
      exact Or.inl hx
    · intro hxp
      exact hFK p₁ hp₁F (hxp ▸ hN₁K hx.1)
  · intro x hx
    apply hc₂ x
    refine ⟨?_, ?_⟩
    · rw [d.rightClique_eq]
      exact Or.inl hx
    · intro hxp
      exact hFK p₂ hp₂F (hxp ▸ hN₂K hx.1)

end PaperLib.PerfectGraph
