/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.MinimumImperfect.SplitOverComponents
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.CliqueNumber
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.NotColourable
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.SmallerPerfect

/-!
# Minimum imperfect graphs have no star cutset

Chvátal showed that a minimum imperfect graph admits no star cutset. Suppose `(A, B)` is a star
cutset with centre `v` in `B`. For a component `P` of `A`, the subgraph induced on `B ∪ P` is a
smaller Berge graph, so it is perfect. We colour it with `ω(G)` colours and split `P` into the
vertices with the colour of `v` and the other vertices. No other vertex of `B` has the colour of
`v`. Putting these splits together over all components of `A` gives a stable set that contains `v`,
and a rest with clique number less than `ω(G)`. A minimum imperfect graph has no such stable set.

## Main results

* `MinimumImperfect.not_admitsStarCutset`: no star cutset

## References

* V. Chvátal, *Star-cutsets and perfect graphs*, J. Combin. Theory Ser. B 39 (1985) 189–199,
  doi:10.1016/0095-8956(85)90049-8
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- A minimum imperfect graph admits no star cutset. This is a result of Chvátal. The cutset may be
a single vertex, so in particular the graph has no cut vertex. -/
theorem MinimumImperfect.not_admitsStarCutset [Finite V] {G : SimpleGraph V}
    (hG : MinimumImperfect G) : ¬ AdmitsStarCutset G := by
  rintro ⟨A, B, hcompl, hA, v, hv, hvB⟩
  -- a graph without edges has a colouring with one colour, so `G` has an edge
  have hω : 1 < G.cliqueNum := by
    by_contra hle
    have : Nonempty V := ⟨v⟩
    have hpos := G.cliqueNum_ne_zero_of_finite
    refine hG.not_colorable_cliqueNum (SimpleGraph.Colorable.mono (Nat.one_le_iff_ne_zero.mpr hpos)
      ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 1)) fun hadj => ?_⟩)
    exact absurd hadj.two_le_cliqueNum (by omega)
  refine hG.false_of_split_components hcompl (nonempty_of_not_connected hA)
    (Set.singleton_subset_iff.mpr hv) (Set.singleton_nonempty v) hω fun P hP => ?_
  have hproper : B ∪ P ≠ Set.univ := fun h => hA <| by
    have hAP : A ⊆ P := fun x hx =>
      (h ▸ Set.mem_univ x : x ∈ B ∪ P).resolve_left (Set.disjoint_left.mp hcompl.disjoint hx)
    exact hAP.antisymm hP.subset ▸ hP.connectedSet
  obtain ⟨c⟩ := (colorable_cliqueNum_of_isPerfect _ (hG.isPerfect_induce_of_ne_univ hproper)).mono
    (G.cliqueNum_induce_le _)
  let a := c ⟨v, Or.inl hv⟩
  refine ⟨{x ∈ P | ∀ hx : x ∈ B ∪ P, c ⟨x, hx⟩ = a}, Set.sep_subset _ _, ?_, ?_⟩
  · refine le_trans (cliqueNum_le_ncard_of_colouring c (T := {a}) ?_) (Set.ncard_singleton a).le
    rintro x (rfl | hx)
    exacts [⟨Or.inl hv, rfl⟩, ⟨Or.inr hx.1, hx.2 _⟩]
  · have hcard := (Set.ncard_add_ncard_compl {a}).trans (Nat.card_fin _)
    rw [Set.ncard_singleton] at hcard
    refine le_trans (cliqueNum_le_ncard_of_colouring c (T := {a}ᶜ) ?_) (by omega)
    rintro x (hx | hx)
    · exact ⟨Or.inl hx.1, (c.valid (v := ⟨v, _⟩) (w := ⟨x, _⟩) (hvB x hx.1 hx.2)).symm⟩
    · exact ⟨Or.inr hx.1, fun h => hx.2 ⟨hx.1, fun _ => h⟩⟩

end PaperLib.PerfectGraph
