/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.CaughtTriangles
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.InteriorPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.NonadjacentHubVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.SmallerSet
import Mathlib.Tactic.TypeStar

/-!
# No smaller set meets the three terms

In the setting of the proof of the height-two theorem, this file shows that the only connected
subset of `A` that contains neighbours of `x₀`, `x₁` and `x₂` is `A` itself. Otherwise `x₂` is not
adjacent to `y`, and `y` has only one neighbour `f` in `A`. Then `x₂` is adjacent to `f`. The result
on caught triangles gives a path `x₀-f₀-f-f₁-x₁` through `A`. Its interior has neighbours of `x₀`,
`x₁`, `x₂` and `y`, so it is `A`, and this is not possible.

## Main results

* `HeightTwoCounterexample.eq_of_connectedSet`: the subset is `A`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {z x₀ x₁ x₂ y f : V} {Y A : Set V}

namespace HeightTwoCounterexample

/-- In the setting of `HeightTwoCounterexample`, suppose `x₂` is not adjacent to `y`, and `f` is the
only neighbour of `y` in `A`. If `x₁` is not adjacent to `f`, then some vertex of `A` is adjacent to
both `x₁` and `f`. It is the vertex matched with `x₁` in a reflection of the triangle `{z, x₁, y}`,
and `f` is the vertex matched with `y`. -/
private theorem exists_adj_x1_adj_hub_neighbour (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y)
    (h2y : ¬ G.Adj x₂ y) (hf : ∀ a ∈ A, G.Adj y a → a = f) (h1f : ¬ G.Adj x₁ f) :
    ∃ a ∈ A, G.Adj x₁ a ∧ G.Adj f a := by
  rcases h.common_neighbour_or_reflection (h.not_adj_of_not_adj_hub h2y).2 h2y with
    ⟨a, ha, h1a, hya⟩ | ⟨v, hv, w, hw, hr⟩
  · exact (h1f (hf a ha hya ▸ h1a)).elim
  · exact ⟨v, hv, hr.adj₂, hf w hw hr.adj₃ ▸ hr.reflection_adj₂₃.symm⟩

/-- In the setting of `HeightTwoCounterexample`, suppose `x₂` is not adjacent to `y`, and `f` is the
only neighbour of `y` in `A`. Then there are `f₀, f₁ ∈ A` such that `x₀-f₀-f-f₁-x₁` is a path. The
vertices `f₀` and `f₁` come from `exists_adj_x1_adj_hub_neighbour`. The missing edges follow from
`HeightTwoHypothesis.not_adj`. -/
private theorem exists_five_path (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y)
    (h2y : ¬ G.Adj x₂ y) (hf : ∀ a ∈ A, G.Adj y a → a = f) :
    ∃ f₀ ∈ A, ∃ f₁ ∈ A, G.Adj x₀ f₀ ∧ G.Adj x₁ f₁ ∧ IsPathFrom G [x₀, f₀, f, f₁, x₁] x₀ x₁ := by
  have hfA := (mem_and_adj_iff_of_unique h.exists_adj_hub hf).1
  have h1f : ¬ G.Adj x₁ f := fun h1f => by
    obtain ⟨f₀, hf₀, h0f₀, hff₀⟩ := h.swap.exists_adj_x1_adj_hub_neighbour h2y hf fun h0f =>
      h.not_adj_x1 f hfA h0f h1f
    exact h.not_adj hf₀ hfA h0f₀ h1f hff₀.symm
  obtain ⟨f₁, hf₁, h1f₁, hff₁⟩ := h.exists_adj_x1_adj_hub_neighbour h2y hf h1f
  have h0f : ¬ G.Adj x₀ f := fun h0f => h.not_adj hfA hf₁ h0f h1f₁ hff₁
  obtain ⟨f₀, hf₀, h0f₀, hff₀⟩ := h.swap.exists_adj_x1_adj_hub_neighbour h2y hf h0f
  exact ⟨f₀, hf₀, f₁, hf₁, h0f₀, h1f₁, isPathList_five h0f₀ hff₀.symm hff₁ h1f₁.symm h0f
    (fun h0f₁ => h.not_adj_x1 f₁ hf₁ h0f₁ h1f₁) h.not_adj_x0_x1 (h.not_adj hf₀ hf₁ h0f₀ h1f₁)
    (fun hf₀1 => h.not_adj_x1 f₀ hf₀ h0f₀ hf₀1.symm) fun hf1 => h1f hf1.symm, rfl, rfl⟩

/-- In the setting of `HeightTwoCounterexample`, if `F ⊆ A` is connected and contains neighbours of
`x₀`, `x₁` and `x₂`, then `F = A`. -/
theorem eq_of_connectedSet (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y) {F : Set V}
    (hFA : F ⊆ A) (hF : ConnectedSet G F) (h0 : ∃ a ∈ F, G.Adj x₀ a) (h1 : ∃ a ∈ F, G.Adj x₁ a)
    (h2 : ∃ a ∈ F, G.Adj x₂ a) : F = A := by
  by_contra hne
  obtain ⟨h2y, f, ⟨hfA, -⟩, hf⟩ := h.exists_unique_hub_neighbour hFA hF hne h0 h1 h2
  obtain ⟨-, hyA⟩ := mem_and_adj_iff_of_unique h.exists_adj_hub hf
  obtain ⟨f₀, hf₀, f₁, hf₁, h0f₀, h1f₁, hP⟩ := h.exists_five_path h2y hf
  refine h.interior_ne hP (h.eq_of_connectedSet_of_adj_hub (fun w hw => ?_)
    hP.isPathList.connectedSet_interior ⟨f₀, by simp [interior], h0f₀⟩
    ⟨f₁, by simp [interior], h1f₁⟩
    ⟨f, by simp [interior], h.adj_x2_of_unique_hub_neighbour h2y hf⟩
    ⟨f, by simp [interior], (hyA f hfA).mpr rfl⟩)
  rcases (by simpa [interior] using hw : w = f₀ ∨ w = f ∨ w = f₁) with rfl | rfl | rfl
  exacts [hf₀, hfA, hf₁]

end HeightTwoCounterexample

end PaperLib.PerfectGraph
