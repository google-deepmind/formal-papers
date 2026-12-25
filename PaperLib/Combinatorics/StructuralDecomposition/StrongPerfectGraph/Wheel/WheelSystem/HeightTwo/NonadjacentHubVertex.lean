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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OneSidedStrip
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.CaughtTriangles
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.HubVertexMissesPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.InteriorPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.SmallerSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.ThirdTermHole
import Mathlib.Tactic.TypeStar

/-!
# When `x₂` misses `y`

In the setting of the proof of the height-two theorem, this file shows that if `x₂` is not adjacent
to `y`, then `x₂` is adjacent to neither `x₀` nor `x₁`.

By the symmetry between `x₀` and `x₁`, it is enough to rule out an edge `x₀x₂`. Two uses of the
result on caught triangles give a vertex `f` of `A` adjacent to `x₀` and `x₂`, and a vertex `g` of
`A` adjacent to `x₁` and `y`. A path in `A` between them is connected and has neighbours of `x₀`,
`x₁`, `x₂` and `y`, so its vertex set is `A`. Then `f` is the only neighbour of `x₂` in `A`, and `g`
is the only neighbour of `x₁` in `A`, but `y` has a neighbour in `A` other than `g`. If `z` is not
`Y`-complete, then `y` can have no such neighbour. If `z` is `Y`-complete, then `A` cannot be the
vertex set of such a path.

## Main results

* `HeightTwoCounterexample.not_adj_of_not_adj_hub`: `x₂` misses `x₀` and `x₁`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {z x₀ x₁ x₂ y f g : V} {Y A : Set V}
  {R : List V}

namespace HeightTwoCounterexample

/-- In the setting of `HeightTwoCounterexample`, suppose `x₂` is adjacent to `x₀` but not to `y`.
Then `A` is the vertex set of a path from a common neighbour of `x₀` and `x₂` to a common neighbour
of `x₁` and `y`. -/
private theorem exists_path_eq (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y)
    (h20 : G.Adj x₂ x₀) (h2y : ¬ G.Adj x₂ y) : ∃ (R : List V) (f g : V), IsPathFrom G R f g ∧
      {w | w ∈ R} = A ∧ (G.Adj x₀ f ∧ G.Adj x₂ f) ∧ G.Adj x₁ g ∧ G.Adj y g := by
  obtain ⟨f, hf, h0f, h2f⟩ := h.exists_common_neighbour_x0_x2 h20
  obtain ⟨g, hg, h1g, hyg⟩ := h.exists_common_neighbour_x1_hub h20 h2y
  obtain ⟨R, hR, hRA⟩ := h.connectedSet.exists_isPathFrom hf hg
  obtain ⟨hfR, hgR⟩ := hR.ends_mem
  exact ⟨R, f, g, hR, h.eq_of_connectedSet_of_adj_hub (fun w hw => hRA w hw)
    hR.isPathList.connectedSet_setOf_mem ⟨f, hfR, h0f⟩ ⟨g, hgR, h1g⟩ ⟨f, hfR, h2f⟩
    ⟨g, hgR, hyg⟩, ⟨h0f, h2f⟩, h1g, hyg⟩

/-- In the setting of `HeightTwoCounterexample`, suppose `x₂` is adjacent to `x₀` but not to `y`,
and `A` is the vertex set of a path from a common neighbour `f` of `x₀` and `x₂` to a common
neighbour `g` of `x₁` and `y`. Then `f` is the only neighbour of `x₂` in `A`, `g` is the only
neighbour of `x₁` in `A`, and `y` has a neighbour in `A` other than `g`. -/
private theorem unique_neighbours_of_path_eq (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y)
    (h20 : G.Adj x₂ x₀) (h2y : ¬ G.Adj x₂ y) (hR : IsPathFrom G R f g) (hRA : {w | w ∈ R} = A)
    (hf : G.Adj x₀ f ∧ G.Adj x₂ f) (hg : G.Adj x₁ g ∧ G.Adj y g) :
    (∀ a ∈ R, (G.Adj x₂ a ↔ a = f)) ∧ (∀ a ∈ R, (G.Adj x₁ a ↔ a = g)) ∧
      ∃ a ∈ R, a ≠ g ∧ G.Adj y a := by
  subst hRA
  obtain ⟨h0f, h2f⟩ := hf
  obtain ⟨h1g, hyg⟩ := hg
  obtain ⟨hfR, hgR⟩ := hR.ends_mem
  have h1f := h.not_adj_x1 f hfR h0f
  have hfg : f ≠ g := fun he => h1f (he ▸ h1g)
  -- By the choice of `A`, no end of `R` can be deleted.
  have h0R : ∀ a ∈ R, a ≠ f → G.Adj x₂ a → ∀ b ∈ R, G.Adj x₀ b → b = f := by
    intro a ha haf h2a b hb h0b
    by_contra hbf
    exact ((h.eq_of_connectedSet_of_adj_hub Set.sdiff_subset hR.connectedSet_sdiff_first
      ⟨b, ⟨hb, hbf⟩, h0b⟩ ⟨g, ⟨hgR, hfg.symm⟩, h1g⟩ ⟨a, ⟨ha, haf⟩, h2a⟩
      ⟨g, ⟨hgR, hfg.symm⟩, hyg⟩).superset hfR).2 rfl
  have h1R : ∀ a ∈ R, a ≠ g → G.Adj y a → ∀ b ∈ R, G.Adj x₁ b → b = g := by
    intro a ha hag hya b hb h1b
    by_contra hbg
    exact ((h.eq_of_connectedSet_of_adj_hub Set.sdiff_subset hR.connectedSet_sdiff_last
      ⟨f, ⟨hfR, hfg⟩, h0f⟩ ⟨b, ⟨hb, hbg⟩, h1b⟩ ⟨f, ⟨hfR, hfg⟩, h2f⟩
      ⟨a, ⟨ha, hag⟩, hya⟩).superset hgR).2 rfl
  -- If `y` sees only `g`, then `x₂` sees `g` too, so `x₀` sees only `f`. The one-sided strip lemma
  -- for the path `x₁-z-x₀-f` and the set `{x₂, y}` rules this out.
  obtain ⟨a, ha, hag, hya⟩ : ∃ a ∈ R, a ≠ g ∧ G.Adj y a := by
    by_contra! hcon
    have hyR : ∀ a ∈ R, G.Adj y a → a = g := fun a ha hya =>
      by_contra fun hag => hcon a ha hag hya
    have h2g := h.adj_x2_of_unique_hub_neighbour h2y hyR
    obtain ⟨w, rfl | rfl, hwA⟩ := exists_vertex_anticomplete_of_attached h.inF7 h.connectedSet
      (anticonnectedSet_pair h2y) h.adj_x1.symm h.adj_x0 (fun h10 => h.not_adj_x0_x1 h10.symm)
      h.exists_adj_x1 h.z_notMem h.not_adj_z hfR h0f (h0R g hgR hfg.symm h2g) h1f
      (by rintro v (rfl | rfl); exacts [h.adj_x2, h.hub_adj])
      (by rintro v (rfl | rfl); exacts [h20.symm, h.complete_x0 _ h.hub_mem])
      (fun hc => h.not_adj_x2_x1 h20 (hc x₂ (Or.inl rfl)).symm)
      fun hc => hfg (hyR f hfR (hc y (Or.inr rfl)).symm)
    exacts [hwA f hfR h2f, hwA g hgR hyg]
  have h1R' := h1R a ha hag hya
  refine ⟨fun b hb => ⟨fun h2b => ?_, fun hbf => hbf ▸ h2f⟩,
    fun b hb => ⟨h1R' b hb, fun hbg => hbg ▸ h1g⟩, a, ha, hag, hya⟩
  -- If `x₂` has another neighbour, then `A` is the interior of the path `x₀-R-x₁`.
  by_contra hbf
  have hP : IsPathFrom G (x₀ :: (R ++ [x₁])) x₀ x₁ :=
    hR.cons_concat h0f h1g h.not_adj_x0_x1 h.ne_x0_x1
      (fun w hw hwf h0w => hwf (h0R b hb hbf h2b w hw h0w)) fun w hw hwg h1w => hwg (h1R' w hw h1w)
  exact h.interior_ne hP (by rw [interior_cons_append_singleton])

/-- In the setting of `HeightTwoCounterexample`, if `x₂` is not adjacent to `y`, then it is not
adjacent to `x₀`. -/
private theorem not_adj_x2_x0_of_not_adj_hub (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y)
    (h2y : ¬ G.Adj x₂ y) : ¬ G.Adj x₂ x₀ := by
  intro h20
  have h21 := h.not_adj_x2_x1 h20
  obtain ⟨R, f, g, hR, hRA, hf, hg⟩ := h.exists_path_eq h20 h2y
  obtain ⟨h2R, h1R, a, ha, hag, hya⟩ := h.unique_neighbours_of_path_eq h20 h2y hR hRA hf hg
  have hRA' : ∀ w ∈ R, w ∈ A := fun w hw => hRA.subset hw
  by_cases hzY : VertexComplete G z Y
  · exact h.false_of_path h21 hzY hR hRA h2R h1R fun he =>
      h.not_adj_x1 f (hRA' f hR.ends_mem.1) hf.1 (he ▸ hg.1)
  · exact hag (h.eq_last_of_adj_hub hzY h21 hR hRA' h2R h1R ha hya)

/-- In the setting of `HeightTwoCounterexample`, if `x₂` is not adjacent to `y`, then `x₂` is
adjacent to neither `x₀` nor `x₁`. -/
theorem not_adj_of_not_adj_hub (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y)
    (h2y : ¬ G.Adj x₂ y) : ¬ G.Adj x₂ x₀ ∧ ¬ G.Adj x₂ x₁ :=
  ⟨h.not_adj_x2_x0_of_not_adj_hub h2y, h.swap.not_adj_x2_x0_of_not_adj_hub h2y⟩

end HeightTwoCounterexample

end PaperLib.PerfectGraph
