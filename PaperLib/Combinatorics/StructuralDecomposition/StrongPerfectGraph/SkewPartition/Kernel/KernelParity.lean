/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Anticomponent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Kernel.AntipathPairCase
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Kernel.FirstComponent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Kernel.OtherComponents
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Kernel.PathPairCase
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Loose
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.PathPairs.ThreeOutcomes
import Mathlib.Tactic.TypeStar

/-!
# Kernels and even paths

Let `W` be a kernel of a skew partition `(A, B)` and `A₁` a component of `A`. If nonadjacent
vertices of `W` seeing `A₁` are joined by even paths through `A`, and adjacent vertices of `A₁`
missing part of `W` are joined by even antipaths through `B`, then the graph admits a balanced skew
partition.

## Main results

* `balancedSkewPartition_of_kernel_parity`: a balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 4.6)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
/-- Let `G` be Berge with a skew partition `(A, B)` and a kernel `W`, and let `A₁` be a component of
`A`. Suppose any two nonadjacent vertices of `W` with neighbours in `A₁` are joined by an even path
with interior in `A`, and any two adjacent vertices of `A₁` with nonneighbours in `W` are joined by
an even antipath with interior in `B`. Then `G` admits a balanced skew partition. This is statement
4.6 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem balancedSkewPartition_of_kernel_parity [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (A B W A₁ : Set V)
    (hAB : IsSkewPartition G A B)
    (hW : IsKernel G A B W)
    (hA₁ : IsComponent G A A₁)
    (hpath : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v →
      (∃ x ∈ A₁, G.Adj u x) → (∃ x ∈ A₁, G.Adj v x) →
      ∃ p : List V, IsPathFrom G p u v ∧ (∀ x ∈ interior p, x ∈ A) ∧
        Even (pathLength p))
    (hantipath : ∀ u ∈ A₁, ∀ v ∈ A₁, G.Adj u v →
      (∃ w ∈ W, ¬ G.Adj u w) → (∃ w ∈ W, ¬ G.Adj v w) →
      ∃ p : List V, IsAntipathFrom G p u v ∧ (∀ x ∈ interior p, x ∈ B) ∧
        Even (pathLength p)) :
    AdmitsBalancedSkewPartition G := by
  classical
  by_contra hcon
  obtain ⟨-, hWanti, hWB, A₀, hA₀, hnoWcomp⟩ := hW
  have hnl : ¬ IsLooseSkewPartition G A B := by
    intro hloose
    exact hcon (balancedSkewPartition_of_loose G hG ⟨A, B, hloose⟩)
  have hbal₁ : Balanced G A₁ W :=
    balanced_of_kernel_parity hG hAB hWB hA₁
      hpath hantipath hcon
  have hbal : ∀ A' : Set V, IsComponent G A A' → Balanced G A' W := by
    intro A' hA'
    exact balanced_other_component hG hAB hWB hnl
      hA₁ hA' hbal₁ hpath hcon
  have hAB' := hAB
  obtain ⟨_, _, hAnconn, hBnanti⟩ := hAB'
  have hAne : A.Nonempty := nonempty_of_not_connected hAnconn
  have hA₀ne : A₀.Nonempty :=
    nonempty_of_isComponent G hAne hA₀
  obtain ⟨a₀, ha₀⟩ := hA₀ne
  have hWne : W.Nonempty := by
    have hn := hnoWcomp a₀ ha₀
    simp only [VertexComplete, not_forall] at hn
    obtain ⟨w, hw, -⟩ := hn
    exact ⟨w, hw⟩
  obtain ⟨w₀, hw₀⟩ := hWne
  obtain ⟨B₁, hB₁, hw₀B₁⟩ :=
    exists_isComponent_mem Gᶜ B (hWB hw₀)
  have hWB₁ : W ⊆ B₁ := by
    have hconn : ConnectedSet Gᶜ (W ∪ B₁) :=
      connectedSet_union
        hWanti hB₁.2.1 (Or.inl ⟨w₀, hw₀, hw₀B₁⟩)
    have heq : W ∪ B₁ = B₁ :=
      hB₁.2.2 (W ∪ B₁) Set.subset_union_right
        (Set.union_subset hWB hB₁.1) hconn
    intro w hw
    exact heq ▸ Or.inl hw
  obtain ⟨b₂, hb₂B, hb₂B₁⟩ := sdiff_nonempty_of_isAnticomponent G hB₁ hBnanti
  obtain ⟨B₂, hB₂, hb₂B₂⟩ :=
    exists_isComponent_mem Gᶜ B hb₂B
  have hB₂ne : B₂ ≠ B₁ := fun heq => hb₂B₁ (heq ▸ hb₂B₂)
  rcases loose_or_balanced_or_pairs G hG A B hAB with
    (hloose | hbalanced) | hallpath | hallantipath
  · exact hcon (balancedSkewPartition_of_loose G hG ⟨A, B, hloose⟩)
  · exact hcon ⟨A, B, hbalanced⟩
  · exact false_of_pathPair_balanced hG hAB hWanti hWB₁
      hB₁ hB₂ hB₂ne hA₀ hnoWcomp (hbal A₀ hA₀)
      (hallpath A₀ B₂ hA₀ hB₂)
  · exact false_of_antipathPair_balanced hG hAB hWB
      hWanti hA₀ hnoWcomp (hbal A₀ hA₀) (hallantipath A₀ B₂ hA₀ hB₂) hcon

end PaperLib.PerfectGraph
