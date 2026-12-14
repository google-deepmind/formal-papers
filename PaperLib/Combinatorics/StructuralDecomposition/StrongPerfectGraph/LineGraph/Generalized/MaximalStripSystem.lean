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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Overshadowed
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.MaximalEnlargement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.OvershadowedAppearance
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.LocalAttachments
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.EnlargementRungs
import Mathlib.Tactic.TypeStar

/-!
# A maximal strip system has local components

Start from the natural strip system of an appearance `L(H₀)` of `J` and enlarge it to a maximal
strip system `S`. Suppose `G` is Berge with no balanced skew partition and no nondegenerate
appearance of a `J`-enlargement, and the degenerate case is the exceptional one. This file shows two
things. If `J` is `K₄` or `K₃,₃`, then no appearance of `J` is overshadowed. Every component outside
`S` and its major vertices has local attachments. These follow from the results on overshadowed
appearances and on maximal strip systems.

## Main results

* `not_overshadowed_and_local_of_maximal`: both facts

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Let `G` be Berge with no balanced skew partition, and let `J` be 3-connected. Let `S₀` be the
natural strip system of an appearance `L(H₀)` of `J`, and let `S` be a maximal strip system
enlarging it. Suppose no `J`-enlargement has a nondegenerate appearance in `G`, and if `L(H₀)` is
degenerate then `H₀` and `J` are `K₃,₃` and no `J`-enlargement appears in `Gᶜ`. Let `Y` be the set
of major vertices for `S`. Then if `J` is `K₄` or `K₃,₃`, no appearance of `J` is overshadowed, and
every component of the complement of `S ∪ Y` has local attachments. -/
theorem not_overshadowed_and_local_of_maximal
    {V U : Type*} [Finite V] [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G)
    (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (n : ℕ) (H₀ : SimpleGraph (Fin n))
    (S₀ : U → U → Set V) (N₀ : U → Set V)
    (hS₀ : IsJStripSystem G J S₀ N₀)
    (hS₀nondeg : NondegenerateAppearance J H₀ → NondegenerateStripSystem G J S₀ N₀)
    (S : U → U → Set V) (N : U → Set V)
    (hSN : IsJStripSystem G J S N) (hmax : MaximalStripSystem G J S N)
    (henlarges : Enlarges J S₀ N₀ S N)
    (hnoBalanced : ¬ AdmitsBalancedSkewPartition G)
    (hnoEnlargement : ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧
      ∃ (n' : ℕ) (H' : SimpleGraph (Fin n')) (K' : Set V),
        IsAppearance G J' H' K' ∧ NondegenerateAppearance J' H')
    (hdegenerate : DegenerateAppearance J H₀ →
      Nonempty (H₀ ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧
      Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧
      ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧ Appears Gᶜ J') :
    let Y : Set V := {y : V | MajorForStripSystem G J S N y}
    let Z : Set V := (stripSystemVertices J S ∪ Y)ᶜ
    ((Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∨
        Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3))) →
      ∀ (m : ℕ) (H : SimpleGraph (Fin m)) (K : Set V)
        (φ : H.lineGraph ≃g G.induce K),
        IsAppearance G J H K → ¬ IsOvershadowedAppearance G H K φ) ∧
    ∀ F : Set V, IsComponent G Z F →
      LocalForStripSystem J S N (attachments G F (stripSystemVertices J S)) := by
  classical
  have hnoOver : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) (K : Set V)
      (φ : H.lineGraph ≃g G.induce K), IsAppearance G J H K →
      ¬ IsOvershadowedAppearance G H K φ := by
    intro m H K φ happ hover
    rcases enlargement_or_balancedSkewPartition_of_overshadowed G hG J hJ H K φ happ hover
        with h | h
    · exact hnoEnlargement h
    · exact hnoBalanced h
  -- If `L(H₀)` is nondegenerate then so is the strip system. When `J = K₄` the appearance
  -- `L(H₀)` is nondegenerate, because a degenerate one would force `J = K₃,₃`.
  have hnd : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateStripSystem G J S N := by
    intro hK4
    have hND₀ : NondegenerateAppearance J H₀ := by
      intro hdeg
      obtain ⟨-, hJ33, -⟩ := hdegenerate hdeg
      obtain ⟨e4⟩ := hK4
      obtain ⟨e33⟩ := hJ33
      have hcard : Fintype.card (Fin 4) = Fintype.card (Fin 3 ⊕ Fin 3) :=
        Fintype.card_congr (e4.symm.trans e33).toEquiv
      simp at hcard
    exact nondegenerateStripSystem_of_enlarges hJ hS₀ hSN henlarges
      (hS₀nondeg hND₀)
  intro Y Z
  refine ⟨fun _ m H K φ happ => hnoOver m H K φ happ, ?_⟩
  intro F hFcomp
  have hFZ : F ⊆ (stripSystemVertices J S ∪ Y)ᶜ := hFcomp.1
  refine localForStripSystem_attachments_of_no_major G hG J hJ S N hSN hmax hnoEnlargement ?_
      F ?_
    hFcomp.2.1 ?_
  · intro hK4
    refine ⟨hnd hK4, ?_⟩
    rintro ⟨m, H, K', φ, happ, hover⟩
    exact hnoOver m H K' φ happ hover
  · intro f hf
    exact fun hfV => hFZ hf (Or.inl hfV)
  · intro f hf hmaj
    exact hFZ hf (Or.inr hmaj)

end PaperLib.PerfectGraph
