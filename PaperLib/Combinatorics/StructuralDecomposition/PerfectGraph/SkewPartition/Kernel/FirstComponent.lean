/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.BalancedNonComplete
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.Loose
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.MixedParity
import Mathlib.Tactic.TypeStar

/-!
# Balance in the first component

Under the parity hypotheses of the kernel theorem and with no balanced skew partition, the pair
`(A₁, W)` is balanced.

## Main results

* `balanced_of_kernel_parity`: the pair is balanced

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
/-- Let `G` be Berge with no balanced skew partition, let `(A, B)` be a skew partition, `W ⊆ B`, and
`A₁` a component of `A`. Suppose nonadjacent vertices of `W` with neighbours in `A₁` are joined by
an even path with interior in `A`, and adjacent vertices of `A₁` with nonneighbours in `W` are
joined by an even antipath with interior in `B`. Then `(A₁, W)` is balanced. -/
theorem balanced_of_kernel_parity [Finite V] {G : SimpleGraph V} (hG : IsBerge G) {A B W A₁ : Set V}
    (hAB : IsSkewPartition G A B) (hWB : W ⊆ B) (hA₁ : IsComponent G A A₁)
    (hpath : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v →
      (∃ x ∈ A₁, G.Adj u x) → (∃ x ∈ A₁, G.Adj v x) →
      ∃ p : List V, IsPathFrom G p u v ∧ (∀ x ∈ interior p, x ∈ A) ∧
        Even (pathLength p))
    (hantipath : ∀ u ∈ A₁, ∀ v ∈ A₁, G.Adj u v →
      (∃ w ∈ W, ¬ G.Adj u w) → (∃ w ∈ W, ¬ G.Adj v w) →
      ∃ p : List V, IsAntipathFrom G p u v ∧ (∀ x ∈ interior p, x ∈ B) ∧
        Even (pathLength p))
    (hcon : ¬ AdmitsBalancedSkewPartition G) :
    Balanced G A₁ W := by
  have := Fintype.ofFinite V
  classical
  have hnl : ¬ IsLooseSkewPartition G A B := by
    intro hloose
    exact hcon (balancedSkewPartition_of_loose G hG ⟨A, B, hloose⟩)
  apply balanced_of_notComplete
  constructor
  · intro u v p hu hv huv hp hint hodd
    have hunbr : ∃ x ∈ A₁, G.Adj u x := by
      by_contra hn
      push Not at hn
      exact hnl ⟨hAB, Or.inl ⟨u, hWB hu, A₁, hA₁, hn⟩⟩
    have hvnbr : ∃ x ∈ A₁, G.Adj v x := by
      by_contra hn
      push Not at hn
      exact hnl ⟨hAB, Or.inl ⟨v, hWB hv, A₁, hA₁, hn⟩⟩
    obtain ⟨p', hp', hp'int, hp'even⟩ := hpath u hu v hv huv hunbr hvnbr
    exact hcon (isLoose_and_balanced_of_mixed_parity G hG A B hAB
      (Or.inl ⟨u, v, p, p', hWB hu, hWB hv, hp,
        (fun x hx => hA₁.1 (hint x hx).1), hodd, hp', hp'int, hp'even⟩)).2
  · intro u v p hu hv huv hp hint hodd
    have hunon : ∃ w ∈ W, ¬ G.Adj u w := by
      simp only [VertexComplete, not_forall] at hu
      obtain ⟨w, hw, hn⟩ := hu.2
      exact ⟨w, hw, hn⟩
    have hvnon : ∃ w ∈ W, ¬ G.Adj v w := by
      simp only [VertexComplete, not_forall] at hv
      obtain ⟨w, hw, hn⟩ := hv.2
      exact ⟨w, hw, hn⟩
    obtain ⟨p', hp', hp'int, hp'even⟩ :=
      hantipath u hu.1 v hv.1 huv hunon hvnon
    exact hcon (isLoose_and_balanced_of_mixed_parity G hG A B hAB
      (Or.inr ⟨u, v, p, p', hA₁.1 hu.1, hA₁.1 hv.1, hp,
        (fun x hx => hWB (hint x hx)), hodd, hp', hp'int, hp'even⟩)).2

end PaperLib.PerfectGraph
