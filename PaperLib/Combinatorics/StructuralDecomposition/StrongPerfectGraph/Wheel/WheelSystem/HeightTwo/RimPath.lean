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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.HoleMinusVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.NonCutVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteEdgeParity
import Mathlib.Tactic.TypeStar

/-!
# Complete vertices of `A`

Assume the hypotheses and the conclusion of the height-two theorem for `Y` and `A`. This file shows
that `A` contains two different `Y`-complete vertices. The rim of the wheel is `z-P` for a path `P`
from `x₀` to `x₁` with interior in `A`. One of two disjoint `Y`-complete rim edges avoids `z`, so it
lies on `P`. The number of `Y`-complete edges of `P` is even, because `P` has even length and its
ends are `Y`-complete. So `P` has two such edges. They cannot join the same vertex of `A` to `x₀`
and to `x₁`.

The file also shows that some vertex `y ∈ Y` is adjacent to `z` and has a neighbour in `A`, and that
`Y \ {y}` is anticonnected, if the theorem holds for `A` and all proper subsets of `Y`.

## Main results

* `HeightTwoConclusion.exists_two_complete_edges`: the path `P`
* `HeightTwoConclusion.exists_two_complete`: two complete vertices of `A`
* `HeightTwoHypothesis.exists_hub_vertex`: a suitable vertex of `Y`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {z x₀ x₁ x₂ : V} {Y A : Set V}

/-- Assume the hypotheses and the conclusion of the height-two theorem for `Y` and `A`. Then there
is a path from `x₀` to `x₁` with interior in `A` that has at least two `Y`-complete edges. -/
theorem HeightTwoConclusion.exists_two_complete_edges [Finite V]
    (hc : HeightTwoConclusion G z x₀ x₁ Y A) (h : HeightTwoHypothesis G z x₀ x₁ x₂ Y A) :
    ∃ P : List V, IsPathFrom G P x₀ x₁ ∧ (∀ w ∈ interior P, w ∈ A) ∧
      2 ≤ (listCompleteEdges G Y P).ncard := by
  obtain ⟨C, hC, h0C, h1C, hzC, hCA⟩ := hc.exists_wheel
  obtain ⟨P, hP, -, hmem, -⟩ :=
    hC.isHoleList.exists_path_minus_vertex_of_ne hzC h0C h1C h.ne_x0_x1 h.adj_x0 h.adj_x1
  have hPA : ∀ w ∈ interior P, w ∈ A := fun w hw => by
    obtain ⟨hwP, hw0, hw1⟩ := hP.mem_interior_iff.mp hw
    obtain ⟨hwC, hwz⟩ := (hmem w).mp hwP
    exact (hCA hwC).resolve_left (by simp [hw0, hw1, hwz])
  have hBerge := h.inF7.isBerge
  have heven := even_ncard_listCompleteEdges_of_even hBerge h.anticonnected hP
    (even_pathLength_of_common_neighbour hBerge hP h.not_adj_x0_x1 h.adj_x0 h.adj_x1 fun w hw =>
      h.not_adj_z w (hPA w hw)) h.complete_x0 h.complete_x1
  have hne : (listCompleteEdges G Y P).Nonempty := by
    obtain ⟨u, hu, v, hv, huz, hvz, huv⟩ := hC.exists_edgeComplete_ne z
    exact ⟨_, u, (hmem u).mpr ⟨hu, huz⟩, v, (hmem v).mpr ⟨hv, hvz⟩, rfl, huv⟩
  obtain ⟨m, hm⟩ := heven
  have := (Set.ncard_pos (Set.toFinite _)).mpr hne
  exact ⟨P, hP, hPA, by omega⟩

/-- Assume the hypotheses and the conclusion of the height-two theorem for `Y` and `A`. Then `A`
contains two different `Y`-complete vertices. -/
theorem HeightTwoConclusion.exists_two_complete [Finite V]
    (hc : HeightTwoConclusion G z x₀ x₁ Y A) (h : HeightTwoHypothesis G z x₀ x₁ x₂ Y A) :
    ∃ c ∈ A, ∃ d ∈ A, c ≠ d ∧ VertexComplete G c Y ∧ VertexComplete G d Y := by
  obtain ⟨P, hP, hPA, hcard⟩ := hc.exists_two_complete_edges h
  by_contra! hno
  -- A complete edge of `P` joins a complete vertex of `A` to `x₀` or to `x₁`.
  have key : ∀ e ∈ listCompleteEdges G Y P, ∃ c ∈ A, VertexComplete G c Y ∧
      (e = s(c, x₀) ∧ G.Adj x₀ c ∨ e = s(c, x₁) ∧ G.Adj x₁ c) := by
    rintro e ⟨u, hu, v, hv, rfl, huv, huY, hvY⟩
    rcases hP.mem_ends_or_mem_of_interior_subset hPA hu with rfl | rfl | huA <;>
      rcases hP.mem_ends_or_mem_of_interior_subset hPA hv with rfl | rfl | hvA
    · exact (huv.ne rfl).elim
    · exact (h.not_adj_x0_x1 huv).elim
    · exact ⟨v, hvA, hvY, Or.inl ⟨Sym2.eq_swap, huv⟩⟩
    · exact (h.not_adj_x0_x1 huv.symm).elim
    · exact (huv.ne rfl).elim
    · exact ⟨v, hvA, hvY, Or.inr ⟨Sym2.eq_swap, huv⟩⟩
    · exact ⟨u, huA, huY, Or.inl ⟨rfl, huv.symm⟩⟩
    · exact ⟨u, huA, huY, Or.inr ⟨rfl, huv.symm⟩⟩
    · exact (hno u huA v hvA huv.ne huY hvY).elim
  obtain ⟨e, he, e', he', hne⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp hcard
  obtain ⟨c, hcA, hcY, hc⟩ := key e he
  obtain ⟨d, hdA, hdY, hd⟩ := key e' he'
  obtain rfl : c = d := by_contra fun hcd => hno c hcA d hdA hcd hcY hdY
  rcases hc with ⟨rfl, h₁⟩ | ⟨rfl, h₁⟩ <;> rcases hd with ⟨rfl, h₂⟩ | ⟨rfl, h₂⟩
  exacts [hne rfl, h.not_adj_x1 c hcA h₁ h₂, h.not_adj_x1 c hcA h₂ h₁, hne rfl]

/-- Assume the hypotheses of the height-two theorem for `Y` and `A`, and assume that the theorem
holds for `A` and all proper subsets of `Y`. Then some `y ∈ Y` is adjacent to `z` and has a
neighbour in `A`, and `Y \ {y}` is anticonnected. -/
theorem HeightTwoHypothesis.exists_hub_vertex [Finite V]
    (h : HeightTwoHypothesis G z x₀ x₁ x₂ Y A)
    (hsmall : ∀ Y₀ ⊂ Y, HeightTwoHypothesis G z x₀ x₁ x₂ Y₀ A →
      HeightTwoConclusion G z x₀ x₁ Y₀ A) :
    ∃ y ∈ Y, G.Adj z y ∧ (∃ a ∈ A, G.Adj y a) ∧ AnticonnectedSet G (Y \ {y}) := by
  -- By the hypotheses, a vertex nonadjacent to `x₂` has the first two properties.
  have key : ∀ y ∈ Y, ¬ G.Adj x₂ y → AnticonnectedSet G (Y \ {y}) →
      ∃ y ∈ Y, G.Adj z y ∧ (∃ a ∈ A, G.Adj y a) ∧ AnticonnectedSet G (Y \ {y}) :=
    fun y hy h2y hY => ⟨y, hy, h.adj_z_of_not_adj y hy h2y, h.exists_adj_of_not_adj y hy h2y, hY⟩
  obtain ⟨w, hwY, h2w⟩ := not_vertexComplete_iff.mp h.not_complete_x2
  by_cases hsub : Y.Subsingleton
  · have := (hsub.anti (Set.sdiff_subset (t := {w}))).coe_sort
    exact key w hwY h2w SimpleGraph.Preconnected.of_subsingleton
  -- Otherwise `Y \ {u}` and `Y \ {v}` are anticonnected for some distinct `u, v ∈ Y`.
  obtain ⟨u, hu, v, hv, huv, hYu, hYv⟩ := h.anticonnected.exists_two_nonanticut hsub
  by_cases h2u : G.Adj x₂ u
  swap
  · exact key u hu h2u hYu
  by_cases h2v : G.Adj x₂ v
  swap
  · exact key v hv h2v hYv
  -- Both are adjacent to `x₂`, so `x₂` is not `Y \ {v}`-complete. The theorem for `Y \ {v}` says
  -- that `z` and some vertex of `A` are `Y \ {v}`-complete, and `u` is in this set.
  have h' := h.of_subset_hub Set.sdiff_subset hYv fun hc =>
    h2w (hc w ⟨hwY, fun he => h2w (Set.mem_singleton_iff.mp he ▸ h2v)⟩)
  have hc := hsmall _ (Set.sdiff_singleton_ssubset.mpr hv) h'
  obtain ⟨a, ha, -, -, -, haY, -⟩ := hc.exists_two_complete h'
  exact ⟨u, hu, hc.complete_z u ⟨hu, huv⟩, ⟨a, ha, (haY u ⟨hu, huv⟩).symm⟩, hYu⟩

end PaperLib.PerfectGraph
