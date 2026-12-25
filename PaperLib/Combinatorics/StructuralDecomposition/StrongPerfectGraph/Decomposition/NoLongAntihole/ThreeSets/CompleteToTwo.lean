/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Indices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.MinimalConnector.Trichotomy
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.NoLongAntihole.ThreeSets.SpiderCase
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.NoLongAntihole.ThreeSets.ThroughPathCase
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.NoLongAntihole.ThreeSets.TriangleLegsCase
import Mathlib.Tactic.TypeStar

/-!
# A vertex complete to two of three complete sets

Let `G` be in `F₁₁`, and let `X₁, X₂, X₃` be anticonnected sets that are pairwise complete. Let `F`
be a connected set that contains an `Xᵢ`-complete vertex for each `i`. This file shows that some
vertex of `F` is complete to two of the three sets. Suppose not, and take a smallest connected
subset of `F` that still contains an `Xᵢ`-complete vertex for each `i`. By the result on minimal
connectors it is a spider, a triangle with legs, or a through-path, and the other files in this
folder rule out each shape.

## Main results

* `exists_vertex_complete_to_two_of_three`: a vertex complete to two of the sets

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 24.4)
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `G` be in `F₁₁`, and let `X 0, X 1, X 2` be anticonnected and pairwise complete. If a
connected set `F` contains an `X i`-complete vertex for each `i`, then some vertex of `F` is
complete to two of the three sets. This is statement 24.4 of Chudnovsky, Robertson, Seymour and
Thomas (2006). -/
theorem exists_vertex_complete_to_two_of_three {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : InF11 G) {X : Fin 3 → Set V} (hXa : ∀ i, AnticonnectedSet G (X i))
    (hXc : ∀ i j, i ≠ j → G.IsCompleteBetween (X i) (X j)) {F : Set V} (hF : ConnectedSet G F)
    (hFX : ∀ i, ∃ f ∈ F, VertexComplete G f (X i)) :
    ∃ f ∈ F, ∃ i j, i ≠ j ∧ VertexComplete G f (X i) ∧ VertexComplete G f (X j) := by
  by_contra! hno
  -- a vertex of `X i` is complete to the two other sets
  have hnotMem : ∀ f ∈ F, ∀ i, f ∉ X i := by
    intro f hf i hfi
    obtain ⟨j, k, hij, hik, hjk⟩ := fin3_exists_others i
    exact hno f hf j k hjk (fun _ h => hXc i j hij hfi h) fun _ h => hXc i k hik hfi h
  obtain ⟨S, ⟨hSF, hS, hSX⟩, hmin⟩ := exists_min_nat
    (fun S : Set V => S ⊆ F ∧ ConnectedSet G S ∧ ∀ i, ∃ f ∈ S, VertexComplete G f (X i))
    Set.ncard ⟨F, subset_rfl, hF, hFX⟩
  have hSno : ∀ f ∈ S, ∀ i j, i ≠ j → VertexComplete G f (X i) → ¬ VertexComplete G f (X j) :=
    fun f hf => hno f (hSF hf)
  rcases spider_or_triangleLegs_or_throughPath (N := fun i => {w | VertexComplete G w (X i)}) hS hSX
      (fun f hf i j hij h => hSno f hf i j hij h.1 h.2)
      (fun S' hS'S hS' hS'X => hmin S' ⟨hS'S.trans hSF, hS', hS'X⟩) with
    ⟨v, u, P, h⟩ | ⟨v, u, P, h⟩ | ⟨i, j, k, P, a, b, h⟩
  · exact false_of_spider hG hXa hXc h
  · exact false_of_triangleLegs hG hXa hXc (fun f hf => hnotMem f (hSF hf)) h
  · exact false_of_throughPath hG hXa hXc (fun f hf => hnotMem f (hSF hf)) hSno h

end PaperLib.PerfectGraph
