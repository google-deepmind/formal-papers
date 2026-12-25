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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.NonCutVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.RimPath
import Mathlib.Tactic.TypeStar

/-!
# Connected subsets of `A`

In the setting of the proof of the height-two theorem, let `F` be a connected proper subset of `A`
that contains neighbours of `x₀`, `x₁` and `x₂`. Choose `f ∈ A \ F` such that `A \ {f}` is
connected. By the choice of `A`, the hypotheses of the theorem fail for `A \ {f}`, so some member of
`Y` misses `x₂` and has `f` as its only neighbour in `A`. This file shows that this member is `y`.
It follows that the only connected subset of `A` that contains neighbours of `x₀`, `x₁`, `x₂` and
`y` is `A` itself.

## Main results

* `HeightTwoCounterexample.exists_unique_hub_neighbour`: `y` has only one neighbour in `A`
* `HeightTwoCounterexample.eq_of_connectedSet_of_adj_hub`: the subset is `A`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {z x₀ x₁ x₂ y : V} {Y A : Set V}

/-- In the setting of `HeightTwoCounterexample`, let `F` be a connected proper subset of `A` that
contains neighbours of `x₀`, `x₁` and `x₂`. Then `x₂` is not adjacent to `y`, and some `f ∈ A \ F`
is the only neighbour of `y` in `A`. A vertex `w ∈ Y \ {y}` that misses `x₂` has at least two
neighbours in `A`, because `A` contains two `Y \ {y}`-complete vertices. -/
theorem HeightTwoCounterexample.exists_unique_hub_neighbour [Finite V]
    (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y) {F : Set V} (hFA : F ⊆ A)
    (hF : ConnectedSet G F) (hne : F ≠ A) (h0 : ∃ a ∈ F, G.Adj x₀ a) (h1 : ∃ a ∈ F, G.Adj x₁ a)
    (h2 : ∃ a ∈ F, G.Adj x₂ a) :
    ¬ G.Adj x₂ y ∧ ∃ f ∈ A \ F, ∀ a ∈ A, G.Adj y a → a = f := by
  obtain ⟨f, hf, hAf⟩ := h.connectedSet.exists_noncut_outside hF hFA hne
  have hsub : ∀ {u : V}, (∃ a ∈ F, G.Adj u a) → ∃ a ∈ A \ {f}, G.Adj u a := fun ⟨a, ha, hadj⟩ =>
    ⟨a, ⟨hFA ha, fun he => hf.2 (Set.mem_of_eq_of_mem (Set.mem_singleton_iff.mp he).symm ha)⟩, hadj⟩
  obtain ⟨w, hwY, h2w, hw⟩ : ∃ w ∈ Y, ¬ G.Adj x₂ w ∧ ∀ a ∈ A, G.Adj w a → a = f := by
    by_contra! hcon
    refine (h.eq_of_subset (A \ {f}) Set.sdiff_subset { h.toHeightTwoHypothesis with
      connectedSet := hAf
      not_adj_z := fun a ha => h.not_adj_z a ha.1
      not_adj_x1 := fun a ha => h.not_adj_x1 a ha.1
      exists_adj_x0 := hsub h0
      exists_adj_x1 := hsub h1
      exists_adj_x2 := hsub h2
      exists_adj_of_not_adj := fun w hw h2w => ?_ }).superset hf.1 |>.2 rfl
    obtain ⟨a, ha, hwa, haf⟩ := hcon w hw h2w
    exact ⟨a, ⟨ha, haf⟩, hwa⟩
  obtain rfl | hwy := eq_or_ne w y
  · exact ⟨h2w, f, hf, hw⟩
  have hw' : w ∈ Y \ {y} := ⟨hwY, hwy⟩
  have h20 : ¬ VertexComplete G x₂ (Y \ {y}) := fun hc => h2w (hc w hw')
  obtain ⟨c, hc, d, hd, hcd, hcY, hdY⟩ := (h.conclusion (Set.sdiff_singleton_ssubset.mpr h.hub_mem)
    h.anticonnected_sdiff h20).exists_two_complete
      (h.of_subset_hub Set.sdiff_subset h.anticonnected_sdiff h20)
  exact (hcd ((hw c hc (hcY w hw').symm).trans (hw d hd (hdY w hw').symm).symm)).elim

/-- In the setting of `HeightTwoCounterexample`, if `F ⊆ A` is connected and contains neighbours of
`x₀`, `x₁`, `x₂` and `y`, then `F = A`. -/
theorem HeightTwoCounterexample.eq_of_connectedSet_of_adj_hub [Finite V]
    (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y) {F : Set V} (hFA : F ⊆ A)
    (hF : ConnectedSet G F) (h0 : ∃ a ∈ F, G.Adj x₀ a) (h1 : ∃ a ∈ F, G.Adj x₁ a)
    (h2 : ∃ a ∈ F, G.Adj x₂ a) (hy : ∃ a ∈ F, G.Adj y a) : F = A := by
  by_contra hne
  obtain ⟨a, ha, hya⟩ := hy
  obtain ⟨-, f, hf, hyf⟩ := h.exists_unique_hub_neighbour hFA hF hne h0 h1 h2
  exact hf.2 (hyf a (hFA ha) hya ▸ ha)

end PaperLib.PerfectGraph
