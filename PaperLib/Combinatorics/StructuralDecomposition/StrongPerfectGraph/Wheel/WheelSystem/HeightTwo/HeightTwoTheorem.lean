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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.RimPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.UniqueNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Tactic.TypeStar

/-!
# The height-two theorem

This file proves the height-two theorem. Let `G` be in `F₇`, let `(z, A₀)` be a frame, and let
`x₀, x₁, x₂` be a wheel system. Let `Y` be an anticonnected set such that `x₀` and `x₁` are
`Y`-complete and `x₂` is not, and suppose every member of `Y` nonadjacent to `x₂` is adjacent to `z`
and has a neighbour in `A₁`. Then there is a wheel with hub `Y` through `x₀`, `x₁` and `z`.

The proof states the theorem for a connected set `A` in place of `A₁`. It takes sets `Y` and `A` for
which the theorem fails such that no smaller pair fails, and runs through the steps in the files of
this directory.

## Main results

* `exists_wheel_of_heightTwo`: the height-two theorem

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 19.2)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The height-two theorem for a connected set `A`. -/
private theorem HeightTwoHypothesis.conclusion [Finite V] {G : SimpleGraph V} {z x₀ x₁ x₂ : V}
    {Y A : Set V} (h : HeightTwoHypothesis G z x₀ x₁ x₂ Y A) :
    HeightTwoConclusion G z x₀ x₁ Y A := by
  by_contra hcon
  obtain ⟨⟨Y, A⟩, ⟨h, hcon⟩, hmin⟩ := (Set.toFinite {q : Set V × Set V |
    HeightTwoHypothesis G z x₀ x₁ x₂ q.1 q.2 ∧
      ¬ HeightTwoConclusion G z x₀ x₁ q.1 q.2}).exists_minimal ⟨(Y, A), h, hcon⟩
  have hY : ∀ Y₀ ⊂ Y, HeightTwoHypothesis G z x₀ x₁ x₂ Y₀ A → HeightTwoConclusion G z x₀ x₁ Y₀ A :=
    fun Y₀ hY₀ h₀ => by_contra fun hcon₀ =>
      hY₀.not_ge (hmin (y := (Y₀, A)) ⟨h₀, hcon₀⟩ ⟨hY₀.le, le_rfl⟩).1
  have hA : ∀ F ⊆ A, HeightTwoHypothesis G z x₀ x₁ x₂ Y F → F = A := fun F hF h₀ =>
    hF.antisymm (hmin (y := (Y, F)) ⟨h₀, fun hc => hcon (hc.mono hF)⟩ ⟨le_rfl, hF⟩).2
  obtain ⟨y, hyY, hzy, hyA, hYy⟩ := h.exists_hub_vertex hY
  have h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y := ⟨h, hcon, hY, hA, hyY, hzy, hyA, hYy⟩
  obtain ⟨f, p, hfp, hf, hp | hp⟩ := h.exists_unique_neighbours
  exacts [h.swap.false_of_unique_neighbours hf hp hfp, h.false_of_unique_neighbours hf hp hfp]

/-- Let `G` be in `F₇`, let `(z, A₀)` be a frame, and let `x₀, x₁, x₂` be a wheel system. Let `Y` be
an anticonnected set avoiding `z, x₀, x₁, x₂` such that `x₀` and `x₁` are `Y`-complete, `x₂` is not,
and every member of `Y` nonadjacent to `x₂` has a neighbour in `A₁` and is adjacent to `z`. Then `z`
is `Y`-complete, and there is a wheel with hub `Y` whose rim contains `x₀`, `x₁` and `z` and lies in
`{x₀, x₁, z} ∪ A₁`. This is statement 19.2 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem exists_wheel_of_heightTwo [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (z : V) (A₀ : Set V) (hframe : IsFrame G z A₀)
    (x : ℕ → V) (hws : IsWheelSystem G z A₀ x 2)
    (Y : Set V)
    (hYsub : ∀ y ∈ Y, y ≠ z ∧ y ≠ x 0 ∧ y ≠ x 1 ∧ y ≠ x 2)
    (hYanti : AnticonnectedSet G Y)
    (hx0 : VertexComplete G (x 0) Y) (hx1 : VertexComplete G (x 1) Y)
    (hx2 : ¬ VertexComplete G (x 2) Y)
    (hnb : ∀ y ∈ Y, ¬ G.Adj y (x 2) →
      (∃ a ∈ wheelSystemA G z A₀ x 1, G.Adj y a) ∧ G.Adj y z) :
    VertexComplete G z Y ∧
      ∃ C : List V, IsWheel G C Y ∧
        x 0 ∈ C ∧ x 1 ∈ C ∧ z ∈ C ∧
        {v : V | v ∈ C} ⊆ ({x 0, x 1, z} : Set V) ∪ wheelSystemA G z A₀ x 1 := by
  have h2 := hws.not_vertexComplete 2 one_le_two le_rfl
  have hA : ∀ a ∈ wheelSystemA G z A₀ x 1, ¬ VertexComplete G a (wheelSystemX x 1) := fun a ha =>
    wheelSystemA_no_complete ha
  simp only [show 2 - 1 = 1 from rfl, wheelSystemX_one, vertexComplete_pair, not_and] at h2 hA
  have h : HeightTwoHypothesis G z (x 0) (x 1) (x 2) Y (wheelSystemA G z A₀ x 1) :=
    { inF7 := hG
      adj_x0 := hws.adj 0 (Nat.zero_le 2)
      adj_x1 := hws.adj 1 one_le_two
      adj_x2 := hws.adj 2 le_rfl
      not_adj_x0_x1 := hws.not_adj_zero_one
      not_adj_x2_x1 := h2
      connectedSet := connectedSet_wheelSystemA hframe.nonempty
      not_adj_z := fun a ha => wheelSystemA_no_nbr ha
      not_adj_x1 := fun a ha h0a h1a => hA a ha h0a.symm h1a.symm
      exists_adj_x0 := hws.exists_nbr_wheelSystemA hframe (by omega) le_rfl (by omega)
      exists_adj_x1 := hws.exists_nbr_wheelSystemA hframe (by omega) le_rfl (by omega)
      exists_adj_x2 := hws.exists_nbr_wheelSystemA hframe le_rfl le_rfl le_rfl
      z_notMem_hub := fun hz => (hYsub z hz).1 rfl
      x2_notMem_hub := fun h2 =>
        have ⟨_, _, _, hne⟩ := hYsub _ h2
        hne rfl
      anticonnected := hYanti
      complete_x0 := hx0
      complete_x1 := hx1
      not_complete_x2 := hx2
      adj_z_of_not_adj := fun w hw h2w => (hnb w hw fun hw2 => h2w hw2.symm).2.symm
      exists_adj_of_not_adj := fun w hw h2w => (hnb w hw fun hw2 => h2w hw2.symm).1 }
  exact ⟨h.conclusion.complete_z, h.conclusion.exists_wheel⟩

end PaperLib.PerfectGraph
