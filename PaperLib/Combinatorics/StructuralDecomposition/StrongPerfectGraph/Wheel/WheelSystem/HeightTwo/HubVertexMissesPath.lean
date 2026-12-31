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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.EvenPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.HoleAntiholeMeet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.ThirdTermHole
import Mathlib.Tactic.TypeStar

/-!
# The hub vertex misses the path

In the setting of the proof of the height-two theorem, suppose `z` is not `Y`-complete. Then `x₂` is
`Y \ {y}`-complete, and it is not adjacent to `y`. Let `R` be a path in `A` from the only neighbour
of `x₂` on `R` to the only neighbour of `x₁` on `R`. This file shows that no vertex of `R` before
its last one is adjacent to `y`. The first neighbour of `y` on `R` gives an even path from `x₂` to
`y`, and this path has length two by the result on even paths with complete ends. So `y` is adjacent
to the first vertex `f` of `R`. Then an antihole through `x₂`, `x₁` and `f` meets the hole
`z-x₂-R-x₁-z` in three vertices.

## Main results

* `HeightTwoCounterexample.eq_of_path_to_hub_vertex`: a path from the neighbour of `x₂` to the
  neighbour of `y` has one vertex
* `HeightTwoCounterexample.eq_last_of_adj_hub`: `y` misses the vertices of `R` before the last one

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {z x₀ x₁ x₂ y f g : V} {Y A : Set V}

namespace HeightTwoCounterexample

/-- In the setting of `HeightTwoCounterexample`, suppose `z` is not `Y`-complete. Then a path in `A`
from the only neighbour of `x₂` on it to the only neighbour of `y` on it has one vertex. The path
from `x₂` to `y` through it is even, because it closes to a hole with `z`. Its ends are the only
vertices on it that are complete to `(Y \ {y}) ∪ {z}` and to `{x₀, x₁}`, so it has length two. -/
theorem eq_of_path_to_hub_vertex (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y)
    (hzY : ¬ VertexComplete G z Y) {S : List V} (hS : IsPathFrom G S f g) (hSA : ∀ w ∈ S, w ∈ A)
    (h2S : ∀ w ∈ S, (G.Adj x₂ w ↔ w = f)) (hyS : ∀ w ∈ S, (G.Adj y w ↔ w = g)) : f = g := by
  have hz0 := h.not_complete_sdiff_z hzY
  have h20 := h.complete_or_complete.resolve_right hzY
  have h2y := h.not_adj_of_complete_sdiff h20
  obtain ⟨hfS, hgS⟩ := hS.ends_mem
  have hT : IsPathFrom G (x₂ :: (S ++ [y])) x₂ y :=
    hS.cons_concat ((h2S f hfS).mpr rfl) ((hyS g hgS).mpr rfl) h2y
      (ne_of_mem_of_not_mem h.hub_mem h.x2_notMem_hub).symm
      (fun w hw hwf h2w => hwf ((h2S w hw).mp h2w))
      fun w hw hwg hyw => hwg ((hyS w hw).mp hyw)
  have heven := even_pathLength_of_common_neighbour h.inF7.isBerge hT h2y h.adj_x2 h.hub_adj
    fun w hw => h.not_adj_z w (hSA w (by rwa [interior_cons_append_singleton] at hw))
  have hcompl : G.IsCompleteBetween (Y \ {y} ∪ {z}) {x₀, x₁} := by
    rintro w (hw | rfl) v hv
    exacts [h.complete_pair_of_mem hw.1 v hv, h.complete_pair_z v hv]
  by_contra hfg
  have h2 := hS.two_le_length_of_ends_ne hfg
  have hlen := pathLength_cons_append_singleton x₂ y S
  refine absurd (length_two_and_antipaths_of_even_path h.inF7.toInF5
    (h.anticonnected_sdiff.union_singleton hz0) h.anticonnectedSet_pair hcompl hT
    heven (by omega) (fun w hw => ?_) fun w hw => ?_).1 (by omega)
  · refine ⟨fun hc => ?_, fun hw => hw ▸ vertexComplete_union_singleton.mpr ⟨h20, h.adj_x2.symm⟩⟩
    obtain ⟨hw0, hwz⟩ := vertexComplete_union_singleton.mp hc
    rcases mem_cons_append_singleton.mp hw with hw | hw | rfl
    · exact hw
    · exact (h.not_adj_z w (hSA w hw) hwz.symm).elim
    · exact (h.anticonnected.not_vertexComplete_sdiff_singleton h.hub_mem
        (nonempty_of_not_vertexComplete hz0) hw0).elim
  · refine ⟨fun hc => ?_, fun hw => hw ▸ h.complete_pair_of_mem h.hub_mem⟩
    rcases mem_cons_append_singleton.mp hw with rfl | hw | hw
    exacts [(h.not_complete_pair_x2 hc).elim, (h.not_complete_pair (hSA w hw) hc).elim, hw]

/-- In the setting of `HeightTwoCounterexample`, suppose `z` is not `Y`-complete, and `x₂` is not
adjacent to `x₁`. Let `f ∈ A` be adjacent to `x₂` and not to `x₁`. If some hole of length more than
four contains `x₁`, `x₂` and `f`, then `y` is not adjacent to `f`. Otherwise `y-x₂-x₁-f` is an
antipath. If `f` is not `Y \ {y}`-complete, it closes to an antihole through `Y \ {y}`. If `f` is
`Y \ {y}`-complete, then `y-x₂-x₁-f-z` closes to such an antihole. -/
private theorem not_adj_hub_of_isHoleList (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y)
    (hzY : ¬ VertexComplete G z Y) (h21 : ¬ G.Adj x₂ x₁) {C : List V} (hC : IsHoleList G C)
    (hC4 : 4 < C.length) (h1C : x₁ ∈ C) (h2C : x₂ ∈ C) (hfC : f ∈ C) (hfA : f ∈ A)
    (h2f : G.Adj x₂ f) (h1f : ¬ G.Adj x₁ f) : ¬ G.Adj y f := by
  intro hyf
  have hz0 := h.not_complete_sdiff_z hzY
  have h20 := h.complete_or_complete.resolve_right hzY
  have h2y := h.not_adj_of_complete_sdiff h20
  have hy0 := h.anticonnected.not_vertexComplete_sdiff_singleton h.hub_mem
    (nonempty_of_not_vertexComplete hz0)
  have h10 : VertexComplete G x₁ (Y \ {y}) := h.complete_x1.mono Set.sdiff_subset
  have h1f' : x₁ ≠ f := (ne_of_mem_of_not_mem hfA h.x1_notMem).symm
  have hP : IsAntipathFrom G [y, x₂, x₁, f] y f :=
    ⟨isPathList_four_iff.mpr ⟨⟨ne_of_mem_of_not_mem h.hub_mem h.x2_notMem_hub,
      fun hy2 => h2y hy2.symm⟩, ⟨h.ne_x1_x2.symm, h21⟩, ⟨h1f', h1f⟩,
      fun hc => hc.2 (h.complete_x1 y h.hub_mem).symm, fun hc => hc.2 hyf, fun hc => hc.2 h2f⟩,
      rfl, rfl⟩
  by_cases hf0 : VertexComplete G f (Y \ {y})
  · have hR : IsAntipathFrom G ([y, x₂, x₁, f] ++ [z]) y z :=
      IsPathFrom.concat hP ⟨(ne_of_mem_of_not_mem hfA h.z_notMem).symm, h.not_adj_z f hfA⟩
        (by simp [h.hub_adj.ne, h.adj_x2.ne, h.adj_x1.ne,
          (ne_of_mem_of_not_mem hfA h.z_notMem).symm]) fun w hw hwf hc => by
          rcases (by simpa [hwf] using hw : w = y ∨ w = x₂ ∨ w = x₁) with rfl | rfl | rfl
          exacts [hc.2 h.hub_adj, hc.2 h.adj_x2, hc.2 h.adj_x1]
    obtain ⟨Q, hQ, hQY⟩ := h.anticonnected_sdiff.exists_antipath_interior_in hy0 hz0
    refine false_of_antihole_meets_hole h.inF7.toInF6 h.hub_adj.symm hQ hQY hR (by simp)
      (fun w hw => ?_) hC hC4 h.ne_x1_x2 h1f' h2f.ne ⟨h1C, Or.inr (by simp [interior])⟩
      ⟨h2C, Or.inr (by simp [interior])⟩ ⟨hfC, Or.inr (by simp [interior])⟩
    rcases (by simpa [interior] using hw : w = x₂ ∨ w = x₁ ∨ w = f) with rfl | rfl | rfl
    exacts [h20, h10, hf0]
  · obtain ⟨Q, hQ, hQY⟩ := h.anticonnected_sdiff.exists_antipath_interior_in hy0 hf0
    refine false_of_antihole_meets_hole h.inF7.toInF6 hyf hQ hQY hP (by simp) (fun w hw => ?_) hC
      hC4 h.ne_x1_x2 h1f' h2f.ne ⟨h1C, Or.inr (by simp [interior])⟩
      ⟨h2C, Or.inr (by simp [interior])⟩ ⟨hfC, Or.inl hQ.ends_mem.2⟩
    rcases (by simpa [interior] using hw : w = x₂ ∨ w = x₁) with rfl | rfl
    exacts [h20, h10]

/-- In the setting of `HeightTwoCounterexample`, suppose `z` is not `Y`-complete, and `x₂` is not
adjacent to `x₁`. Let `R` be a path in `A` from the only neighbour of `x₂` on `R` to the only
neighbour of `x₁` on `R`. Then `y` has no neighbour on `R` other than possibly the last vertex. -/
theorem eq_last_of_adj_hub (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y)
    (hzY : ¬ VertexComplete G z Y) (h21 : ¬ G.Adj x₂ x₁) {R : List V} (hR : IsPathFrom G R f g)
    (hRA : ∀ w ∈ R, w ∈ A) (h2R : ∀ w ∈ R, (G.Adj x₂ w ↔ w = f))
    (h1R : ∀ w ∈ R, (G.Adj x₁ w ↔ w = g)) {w : V} (hw : w ∈ R) (hyw : G.Adj y w) : w = g := by
  obtain ⟨S, b, hSR, hS, hyS⟩ := hR.exists_prefix_to_first (Q := G.Adj y) ⟨w, hw, hyw⟩
  obtain rfl := h.eq_of_path_to_hub_vertex hzY hS (fun v hv => hRA v (hSR.subset hv))
    (fun v hv => h2R v (hSR.subset hv)) hyS
  obtain ⟨hfR, hgR⟩ := hR.ends_mem
  have hyf := (hyS f hS.ends_mem.1).mpr rfl
  -- If `f ≠ g`, then `y` is not adjacent to `f`, because of the hole `x₁-z-x₂-R`.
  obtain rfl | hfg := eq_or_ne f g
  · rw [hR.eq_singleton_of_self] at hw
    exact List.mem_singleton.mp hw
  have hlen := hR.two_le_length_of_ends_ne hfg
  exact (h.not_adj_hub_of_isHoleList hzY h21 (h.isHoleList_through_x2 h21 hR hRA h2R h1R)
    (by simp only [List.length_cons]; omega) List.mem_cons_self (by simp) (by simp [hfR])
    (hRA f hfR) ((h2R f hfR).mpr rfl) (fun h1f => hfg ((h1R f hfR).mp h1f)) hyf).elim

end HeightTwoCounterexample

end PaperLib.PerfectGraph
