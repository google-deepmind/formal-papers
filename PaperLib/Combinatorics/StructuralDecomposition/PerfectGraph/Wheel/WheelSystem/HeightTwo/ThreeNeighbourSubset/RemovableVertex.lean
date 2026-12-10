/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.CommonFacts
import Mathlib.Tactic.TypeStar

/-!
# A removable vertex

Let `F` be a connected proper subset of `A` that contains neighbours of `x₀`, `x₁` and `x₂`. Choose
`f ∈ A \ F` such that `A \ {f}` is connected. Since `A` is a good set of minimum size, `A \ {f}` is
not good. This file records why. A good set here also asks `y` to have a neighbour, so the failure
may come from `y`.

## Main results

* `exists_removable_vertex_of_minimal`: the vertex `f`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `A` be a good set for `y` of minimum size, and let `F ⊆ A` be a connected proper subset that
contains neighbours of `x₀`, `x₁` and `x₂`. Then there is `f ∈ A \ F` with `A \ {f}` connected, such
that some `y₀ ∈ Y` nonadjacent to `x₂` has no neighbour in `A \ {f}`, or `y` has no neighbour in `A
\ {f}`. -/
theorem exists_removable_vertex_of_minimal [Finite V] (G : SimpleGraph V) (z : V) (A₀ : Set V) (x :
    ℕ → V)
    (Y : Set V) (y : V) (A : Set V) (hA : IsGoodSet G z A₀ x Y y A)
    (hAmin : ∀ B : Set V, IsGoodSet G z A₀ x Y y B → A.ncard ≤ B.ncard)
    (F : Set V) (hFA : F ⊆ A) (hFconn : ConnectedSet G F) (hFne : F ≠ A)
    (hF0 : ∃ a ∈ F, G.Adj (x 0) a) (hF1 : ∃ a ∈ F, G.Adj (x 1) a)
    (hF2 : ∃ a ∈ F, G.Adj (x 2) a) :
    ∃ f ∈ A \ F, ConnectedSet G (A \ {f}) ∧
      ((∃ y₀ ∈ Y, ¬ G.Adj y₀ (x 2) ∧ VertexAnticomplete G y₀ (A \ {f})) ∨
        VertexAnticomplete G y (A \ {f})) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨a₀, ha₀F, -⟩ := id hF0
  obtain ⟨f, hf, hconn⟩ :=
    exists_noncut_outside hA.2.1 hFconn hFA hFne ⟨a₀, ha₀F⟩
  refine ⟨f, hf, hconn, ?_⟩
  by_contra hcon
  push Not at hcon
  have hFsub : F ⊆ A \ {f} := fun w hw => ⟨hFA hw, fun he => hf.2 (he ▸ hw)⟩
  have hgood : IsGoodSet G z A₀ x Y y (A \ {f}) := by
    refine ⟨fun w hw => hA.1 hw.1, hconn, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨b, hb, hadj⟩ := hF0
      exact ⟨b, hFsub hb, hadj⟩
    · obtain ⟨b, hb, hadj⟩ := hF1
      exact ⟨b, hFsub hb, hadj⟩
    · obtain ⟨b, hb, hadj⟩ := hF2
      exact ⟨b, hFsub hb, hadj⟩
    · intro w hwY hw2
      by_contra hcc
      push Not at hcc
      exact hcon.1 w hwY hw2 hcc
    · by_contra hcc
      push Not at hcc
      exact hcon.2 hcc
  have hle := hAmin _ hgood
  have hss : A \ {f} ⊂ A := ⟨Set.sdiff_subset, fun hsub => (hsub hf.1).2 rfl⟩
  have hlt : (A \ {f}).ncard < A.ncard := Set.ncard_lt_ncard hss (Set.toFinite A)
  omega

end PaperLib.PerfectGraph
