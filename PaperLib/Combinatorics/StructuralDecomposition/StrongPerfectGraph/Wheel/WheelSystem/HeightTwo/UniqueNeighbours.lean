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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.CrossingPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.NonCutVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OneSidedStrip
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.CaughtTriangles
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.CenterHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.HubVertexMissesPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.InteriorPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.NonadjacentHubVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.RimPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.ThirdTermHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.ThreeNeighbourSubset
import Mathlib.Tactic.TypeStar

/-!
# Unique neighbours of the terms

In the setting of the proof of the height-two theorem, the only connected subset of `A` with
neighbours of `x₀`, `x₁` and `x₂` is `A` itself. A path `P` from `x₀` to `x₁` through `A` cannot use
all of `A`, so `x₂` has no neighbour inside `P`. Then `A` consists of the interior of `P` and a path
from `x₂` to it, so `x₂` has only one neighbour `f` in `A`. Some vertex `p ≠ f` can be deleted
without disconnecting `A`. The rest of `A` must miss one of the three terms, and this is not `x₂`.
So `p` is the only neighbour in `A` of `x₀` or of `x₁`.

By symmetry, let `p` be the only neighbour of `x₁`. The file shows that `x₂` is adjacent to neither
`x₀` nor `x₁`. A path in `A` from `f` to `p` then gives a contradiction, both if `z` is `Y`-complete
and if it is not. So there is no counterexample.

## Main results

* `HeightTwoCounterexample.exists_unique_neighbours`: `x₂` and one of `x₀` and `x₁` have only one
  neighbour in `A`
* `HeightTwoCounterexample.false_of_unique_neighbours`: the contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {z x₀ x₁ x₂ y f p : V} {Y A : Set V}

namespace HeightTwoCounterexample

/-- In the setting of `HeightTwoCounterexample`, the vertex `x₂` has only one neighbour in `A`. -/
private theorem exists_unique_x2_neighbour (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y) :
    ∃ f, ∀ a ∈ A, G.Adj x₂ a → a = f := by
  obtain ⟨P, hP, hPA⟩ := h.exists_path
  have hP3 := h.three_le_length hP
  have h0P := hP.exists_interior_adj_head hP3
  have h1P := hP.exists_interior_adj_last hP3
  have hPc := hP.isPathList.connectedSet_interior
  have h2P : ∀ w ∈ interior P, ¬ G.Adj x₂ w := fun w hw h2w =>
    h.interior_ne hP (h.eq_of_connectedSet hPA hPc h0P h1P ⟨w, hw, h2w⟩)
  -- Take a shortest path `R` from `x₂` through `A` to the interior of `P`.
  obtain ⟨p, ⟨hpA, hpP⟩, R, hR, hRlen, hRA, -⟩ := h.connectedSet.exists_path_to_first_target
    (B := {v | v ∈ interior P}) h.exists_adj_x2
    (h0P.imp fun a ha => ⟨hPA a ha.1, ha.1⟩)
    fun h2 => h.x2_notMem (hPA x₂ h2)
  obtain ⟨f, hfR, h2f⟩ : ∃ f ∈ R, G.Adj x₂ f :=
    ⟨_, List.getElem_mem _, hR.adj_second (by rw [pathLength] at hRlen; omega)⟩
  -- The interior of `P` and the rest of `R` together have neighbours of all three terms.
  have hAeq : {v | v ∈ interior P} ∪ ({v | v ∈ R} \ {x₂}) = A :=
    h.eq_of_connectedSet (fun v hv => hv.elim (hPA v) fun hv => hRA v hv.1 hv.2)
      (hPc.union hR.connectedSet_sdiff_first
        (Or.inl ⟨p, hpP, hR.ends_mem.2, ne_of_mem_of_not_mem hpA h.x2_notMem⟩))
      (h0P.imp fun _ ha => ⟨Or.inl ha.1, ha.2⟩) (h1P.imp fun _ ha => ⟨Or.inl ha.1, ha.2⟩)
      ⟨f, Or.inr ⟨hfR, h2f.ne'⟩, h2f⟩
  exact ⟨f, fun v hv h2v => (hAeq.superset hv).elim (fun hv => (h2P v hv h2v).elim) fun hv =>
    hR.eq_of_adj_head hv.1 h2v hfR h2f⟩

/-- In the setting of `HeightTwoCounterexample`, the vertex `x₂` has only one neighbour `f` in `A`,
and one of `x₀` and `x₁` has only one neighbour `p` in `A`, with `f ≠ p`. -/
theorem exists_unique_neighbours (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y) :
    ∃ f p : V, f ≠ p ∧ (∀ a ∈ A, G.Adj x₂ a → a = f) ∧
      ((∀ a ∈ A, G.Adj x₀ a → a = p) ∨ ∀ a ∈ A, G.Adj x₁ a → a = p) := by
  obtain ⟨f, hf⟩ := h.exists_unique_x2_neighbour
  -- No vertex of `A` sees both `x₀` and `x₁`, so `A` has two vertices, and hence two non-cut ones.
  obtain ⟨u, hu, v, hv, huv, hAu, hAv⟩ := h.connectedSet.exists_two_noncut fun hsub => by
    obtain ⟨a, ha, h0a⟩ := h.exists_adj_x0
    obtain ⟨b, hb, h1b⟩ := h.exists_adj_x1
    exact h.not_adj_x1 a ha h0a (hsub hb ha ▸ h1b)
  obtain ⟨p, hpA, hAp, hfp⟩ : ∃ p ∈ A, ConnectedSet G (A \ {p}) ∧ f ≠ p := by
    by_cases hfu : f = u
    · exact ⟨v, hv, hAv, fun hfv => huv (hfu.symm.trans hfv)⟩
    · exact ⟨u, hu, hAu, hfu⟩
  refine ⟨f, p, hfp, hf, ?_⟩
  -- Otherwise `A \ {p}` has neighbours of all three terms.
  by_contra! hcon
  obtain ⟨⟨a, ha, h0a, hap⟩, b, hb, h1b, hbp⟩ := hcon
  obtain ⟨hfA, h2A⟩ := mem_and_adj_iff_of_unique h.exists_adj_x2 hf
  exact ((h.eq_of_connectedSet Set.sdiff_subset hAp ⟨a, ⟨ha, hap⟩, h0a⟩ ⟨b, ⟨hb, hbp⟩, h1b⟩
    ⟨f, ⟨hfA, hfp⟩, (h2A f hfA).mpr rfl⟩).superset hpA).2 rfl

/-- In the setting of `HeightTwoCounterexample`, if `x₂` has only one neighbour `f` in `A`, then
`x₂` is not adjacent to `x₀`. Otherwise `f` is also adjacent to `x₀`, so `A` is the vertex set of a
path from `f` to a neighbour of `x₁`. -/
private theorem not_adj_x2_x0_of_unique_neighbour
    (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y) (hf : ∀ a ∈ A, G.Adj x₂ a → a = f) :
    ¬ G.Adj x₂ x₀ := by
  intro h20
  have h21 := h.not_adj_x2_x1 h20
  obtain ⟨hfA, h2A⟩ := mem_and_adj_iff_of_unique h.exists_adj_x2 hf
  obtain ⟨a, ha, h0a, h2a⟩ := h.exists_common_neighbour_x0_x2 h20
  have h0f : G.Adj x₀ f := hf a ha h2a ▸ h0a
  have h2y : G.Adj x₂ y := by_contra fun h2y => (h.not_adj_of_not_adj_hub h2y).1 h20
  -- Take a path `R` in `A` from `f` to the first neighbour `p` of `x₁` on it.
  obtain ⟨b, hb, h1b⟩ := h.exists_adj_x1
  obtain ⟨R₀, hR₀, hR₀A⟩ := h.connectedSet.exists_isPathFrom hfA hb
  obtain ⟨R, p, hsub, hR, h1R⟩ :=
    hR₀.exists_prefix_to_first (Q := G.Adj x₁) ⟨b, hR₀.ends_mem.2, h1b⟩
  have hRA : ∀ w ∈ R, w ∈ A := fun w hw => hR₀A w (hsub.subset hw)
  obtain ⟨hfR, hpR⟩ := hR.ends_mem
  have h1p := (h1R p hpR).mpr rfl
  exact h.false_of_path h21 (h.complete_z_of_adj h2y) hR
    (h.eq_of_connectedSet hRA hR.isPathList.connectedSet_setOf_mem ⟨f, hfR, h0f⟩
      ⟨p, hpR, h1p⟩ ⟨f, hfR, (h2A f hfA).mpr rfl⟩) (fun w hw => h2A w (hRA w hw)) h1R
    fun hfp => h.not_adj_x1 f hfA h0f (hfp ▸ h1p)

/-- In the setting of `HeightTwoCounterexample`, suppose `x₂` has only one neighbour `f` in `A`,
`x₁` has only one neighbour `p` in `A`, `f ≠ p`, and `x₁` and `x₂` are not adjacent. If `z` is
`Y`-complete, then `x₂` is `Y \ {y}`-complete. The one-sided strip lemma for the path `x₂-z-x₁-p`
gives some `w ∈ Y` that misses `A`. Since `y` has a neighbour in `A`, no vertex of `A` is
`Y \ {y}`-complete. If `x₂` is not `Y \ {y}`-complete, then `A` contains such a vertex. -/
private theorem complete_sdiff_x2_of_unique_neighbours
    (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y) (h21 : ¬ G.Adj x₂ x₁)
    (hzY : VertexComplete G z Y) (hf : ∀ a ∈ A, G.Adj x₂ a → a = f)
    (hp : ∀ a ∈ A, G.Adj x₁ a → a = p) (hfp : f ≠ p) : VertexComplete G x₂ (Y \ {y}) := by
  obtain ⟨hpA, h1A⟩ := mem_and_adj_iff_of_unique h.exists_adj_x1 hp
  obtain ⟨w, hwY, hwA⟩ := exists_vertex_anticomplete_of_attached h.inF7 h.connectedSet
    h.anticonnected h.adj_x2.symm h.adj_x1 h21 h.exists_adj_x2 h.z_notMem h.not_adj_z hpA
    ((h1A p hpA).mpr rfl) hp (fun h2p => hfp (hf p hpA h2p).symm) hzY h.complete_x1
    h.not_complete_x2 (h.not_complete_of_unique_neighbour hzY hp)
  have hwy : w ≠ y := by
    rintro rfl
    obtain ⟨a, ha, hwa⟩ := h.exists_adj_hub
    exact hwA a ha hwa
  by_contra h20
  obtain ⟨c, hcA, -, -, -, hcY, -⟩ := (h.conclusion (Set.sdiff_singleton_ssubset.mpr h.hub_mem)
    h.anticonnected_sdiff h20).exists_two_complete
      (h.of_subset_hub Set.sdiff_subset h.anticonnected_sdiff h20)
  exact hwA c hcA (hcY w ⟨hwY, hwy⟩).symm

/-- In the setting of `HeightTwoCounterexample`, it cannot be that `x₂` has only one neighbour `f`
in `A`, `x₁` has only one neighbour `p` in `A`, and `f ≠ p`. -/
theorem false_of_unique_neighbours (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y)
    (hf : ∀ a ∈ A, G.Adj x₂ a → a = f) (hp : ∀ a ∈ A, G.Adj x₁ a → a = p) (hfp : f ≠ p) :
    False := by
  have h21 := h.swap.not_adj_x2_x0_of_unique_neighbour hf
  have h20 : VertexComplete G x₂ (Y \ {y}) := h.complete_or_complete.elim id fun hzY =>
    h.complete_sdiff_x2_of_unique_neighbours h21 hzY hf hp hfp
  have hyp := h.adj_hub_of_unique_neighbours hf hp hfp h21 (h.not_adj_of_complete_sdiff h20)
  obtain ⟨hfA, h2A⟩ := mem_and_adj_iff_of_unique h.exists_adj_x2 hf
  obtain ⟨hpA, h1A⟩ := mem_and_adj_iff_of_unique h.exists_adj_x1 hp
  obtain ⟨R, hR, hRA⟩ := h.connectedSet.exists_isPathFrom hfA hpA
  have h2R : ∀ w ∈ R, (G.Adj x₂ w ↔ w = f) := fun w hw => h2A w (hRA w hw)
  have h1R : ∀ w ∈ R, (G.Adj x₁ w ↔ w = p) := fun w hw => h1A w (hRA w hw)
  by_cases hzY : VertexComplete G z Y
  · -- Some vertex of `Y` misses `x₂` and `R`. The only vertex of `Y` that misses `x₂` is `y`, but
    -- `y` sees `p`.
    obtain ⟨w, hwY, h2w, hwR⟩ := h.exists_hub_vertex_off_path h21 hR hRA h2R h1R hfp hzY
      (h.not_complete_of_unique_neighbour hzY hp)
    obtain rfl : w = y := by_contra fun hwy => h2w (h20 w ⟨hwY, hwy⟩)
    exact hwR p hR.ends_mem.2 hyp
  · -- The vertex `y` sees no vertex of `R` other than `p`, and this is impossible unless `f = p`.
    exact hfp (h.eq_of_path_to_hub_vertex hzY hR hRA h2R fun w hw =>
      ⟨h.eq_last_of_adj_hub hzY h21 hR hRA h2R h1R hw, fun hwp => hwp ▸ hyp⟩)

end HeightTwoCounterexample

end PaperLib.PerfectGraph
