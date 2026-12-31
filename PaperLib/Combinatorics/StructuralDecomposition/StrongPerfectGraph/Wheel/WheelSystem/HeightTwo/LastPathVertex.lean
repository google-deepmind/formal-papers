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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.CaughtTriangles
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.CenterHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.CompleteInteriorVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.HubVertexMissesPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.RimPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.ThirdTermHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.WheelParity
import Mathlib.Tactic.TypeStar

/-!
# The last vertex of the path

In the setting of the proof of the height-two theorem, let `P` be a path from `x₀` to `x₁` whose set
of interior vertices is `A`, and let `p` be the neighbour of `x₁` on `P`. Suppose `x₂` is not
adjacent to `x₁`. This file shows that `x₂` is adjacent to `p`, and that `p` is not `Y`-complete.

Let `R` be a path in `A` from a neighbour `f` of `x₂` to `p` with no other neighbour of `x₂`, and
suppose `f ≠ p`. If `z` is `Y`-complete, then some `w ∈ Y` misses `x₂` and all of `R`. Suppose first
that `x₂` is `Y \ {y}`-complete. Then `w = y`, but `y` is adjacent to `p`. If `z` is not
`Y`-complete, then `y` misses `R` before `p`, and this is not possible either. Now suppose `x₂` is
not `Y \ {y}`-complete. Then `z-P` is the rim of a wheel with hub `Y \ {y}`, and some vertex of `R`
is `Y \ {y}`-complete. So again `w = y`, but `y` is adjacent to `x₂` or to `p`.

## Main results

* `HeightTwoCounterexample.adj_x2_and_not_complete_last`: the vertex `x₂` is adjacent to `p`, and
  `p` is not `Y`-complete
* `HeightTwoCounterexample.adj_x2_and_complete_last`: if `x₂` is not `Y \ {y}`-complete, then `p` is
  `Y \ {y}`-complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {z x₀ x₁ x₂ y p : V} {Y A : Set V}
  {P : List V}

namespace HeightTwoCounterexample

/-- In the setting of `HeightTwoCounterexample`, suppose `x₂` is not `Y \ {y}`-complete. If `A` is
the set of interior vertices of a path `P` from `x₀` to `x₁`, then `z-P` is the rim of a wheel with
hub `Y \ {y}`. -/
private theorem isWheel_cons_of_interior_eq [Finite V]
    (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y) (h20 : ¬ VertexComplete G x₂ (Y \ {y}))
    (hP : IsPathFrom G P x₀ x₁) (hPA : {w | w ∈ interior P} = A) :
    IsWheel G (z :: P) (Y \ {y}) := by
  have h' := h.of_subset_hub Set.sdiff_subset h.anticonnected_sdiff h20
  have hc := h.conclusion (Set.sdiff_singleton_ssubset.mpr h.hub_mem) h.anticonnected_sdiff h20
  obtain ⟨P', hP', hP'A, hcard⟩ := hc.exists_two_complete_edges h'
  -- The path `P'` has a `Y \ {y}`-complete edge, and its vertices lie on `P`.
  obtain ⟨e, u, hu, v, hv, -, huv⟩ : (listCompleteEdges G (Y \ {y}) P').Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  have hsub : ∀ w ∈ P', w ∈ P := fun w hw => by
    rcases hP'.mem_ends_or_mem_of_interior_subset hP'A hw with rfl | rfl | hw
    exacts [hP.ends_mem.1, hP.ends_mem.2, interior_subset (hPA.superset hw)]
  exact h'.isWheel_cons hc.complete_z hP (fun w hw => hPA.subset hw)
    ⟨u, hsub u hu, v, hsub v hv, huv⟩

/-- In the setting of `HeightTwoCounterexample`, let `p ∈ A`. Then there is a path in `A` to `p`
from the only neighbour of `x₂` on it. -/
private theorem exists_path_from_neighbour (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y)
    (hpA : p ∈ A) : ∃ (R : List V) (f : V), IsPathFrom G R f p ∧ (∀ w ∈ R, w ∈ A) ∧
      ∀ w ∈ R, (G.Adj x₂ w ↔ w = f) := by
  obtain ⟨a, ha, h2a⟩ := h.exists_adj_x2
  obtain ⟨R₀, hR₀, hR₀A⟩ := h.connectedSet.exists_isPathFrom ha hpA
  obtain ⟨R, f, hsub, hR, h2R⟩ :=
    hR₀.exists_suffix_from_last (Q := G.Adj x₂) ⟨a, hR₀.ends_mem.1, h2a⟩
  exact ⟨R, f, hR, fun w hw => hR₀A w (hsub.subset hw), h2R⟩

/-- In the setting of `HeightTwoCounterexample`, suppose `x₂` is not `Y \ {y}`-complete and not
adjacent to `x₁`. Let `A` be the set of interior vertices of a path from `x₀` to `x₁`, and let `p`
be the only neighbour of `x₁` in `A`. Then `x₂` is adjacent to `p`, and `p` is `Y \ {y}`-complete
but not `Y`-complete. -/
theorem adj_x2_and_complete_last [Finite V] (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y)
    (h20 : ¬ VertexComplete G x₂ (Y \ {y})) (hP : IsPathFrom G P x₀ x₁)
    (hPA : {w | w ∈ interior P} = A) (h21 : ¬ G.Adj x₂ x₁) (h1A : ∀ w ∈ A, (G.Adj x₁ w ↔ w = p)) :
    G.Adj x₂ p ∧ VertexComplete G p (Y \ {y}) ∧ ¬ VertexComplete G p Y := by
  have hpA := (mem_and_adj_iff_of_unique h.exists_adj_x1 fun w hw => (h1A w hw).mp).1
  have hzY := h.complete_or_complete.resolve_left h20
  have hpY := h.not_complete_of_unique_neighbour hzY fun w hw => (h1A w hw).mp
  obtain ⟨R, f, hR, hRA, h2R⟩ := h.exists_path_from_neighbour hpA
  obtain ⟨hfR, hpR⟩ := hR.ends_mem
  have h1R : ∀ w ∈ R, (G.Adj x₁ w ↔ w = p) := fun w hw => h1A w (hRA w hw)
  obtain ⟨w, hwR, hwY⟩ := (h.of_subset_hub Set.sdiff_subset h.anticonnected_sdiff
    h20).exists_complete_mem_of_isWheel h21 (hzY.mono Set.sdiff_subset) hP
      (fun w hw => hPA.subset hw) (h.isWheel_cons_of_interior_eq h20 hP hPA) hR
      (fun w hw => hPA.superset (hRA w hw)) h2R h1R
  obtain rfl : f = p := by
    by_contra hfp
    obtain ⟨u, huY, h2u, huR⟩ :=
      h.exists_hub_vertex_off_path h21 hR hRA h2R h1R hfp hzY hpY
    obtain rfl : u = y := by_contra fun huy => huR w hwR (hwY u ⟨huY, huy⟩).symm
    exact (h.adj_hub_or_adj_last hP hPA h21 fun w hw => (h1A w hw).mp).elim h2u (huR p hpR)
  rw [hR.eq_singleton_of_self, List.mem_singleton] at hwR
  exact ⟨(h2R f hfR).mpr rfl, hwR ▸ hwY, hpY⟩

/-- In the setting of `HeightTwoCounterexample`, suppose `x₂` is not adjacent to `x₁`. Let `A` be
the set of interior vertices of a path from `x₀` to `x₁`, and let `p` be the only neighbour of `x₁`
in `A`. Then `x₂` is adjacent to `p`, and `p` is not `Y`-complete. -/
theorem adj_x2_and_not_complete_last [Finite V] (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y)
    (hP : IsPathFrom G P x₀ x₁) (hPA : {w | w ∈ interior P} = A) (h21 : ¬ G.Adj x₂ x₁)
    (h1A : ∀ w ∈ A, (G.Adj x₁ w ↔ w = p)) : G.Adj x₂ p ∧ ¬ VertexComplete G p Y := by
  have hpA := (mem_and_adj_iff_of_unique h.exists_adj_x1 fun w hw => (h1A w hw).mp).1
  by_cases h20 : VertexComplete G x₂ (Y \ {y})
  swap
  · obtain ⟨h2p, -, hpY⟩ := h.adj_x2_and_complete_last h20 hP hPA h21 h1A
    exact ⟨h2p, hpY⟩
  have hyp := (h.adj_hub_or_adj_last hP hPA h21 fun w hw => (h1A w hw).mp).resolve_left
    (h.not_adj_of_complete_sdiff h20)
  have hzp := fun hzY : VertexComplete G z Y =>
    h.not_complete_of_unique_neighbour hzY fun w hw => (h1A w hw).mp
  obtain ⟨R, f, hR, hRA, h2R⟩ := h.exists_path_from_neighbour hpA
  obtain ⟨hfR, hpR⟩ := hR.ends_mem
  have h1R : ∀ w ∈ R, (G.Adj x₁ w ↔ w = p) := fun w hw => h1A w (hRA w hw)
  obtain rfl : f = p := by
    by_cases hzY : VertexComplete G z Y
    · by_contra hfp
      obtain ⟨u, huY, h2u, huR⟩ :=
        h.exists_hub_vertex_off_path h21 hR hRA h2R h1R hfp hzY (hzp hzY)
      obtain rfl : u = y := by_contra fun huy => h2u (h20 u ⟨huY, huy⟩)
      exact huR p hpR hyp
    · exact h.eq_of_path_to_hub_vertex hzY hR hRA h2R fun w hw =>
        ⟨h.eq_last_of_adj_hub hzY h21 hR hRA h2R h1R hw, fun hwp => hwp ▸ hyp⟩
  have h2f := (h2R f hfR).mpr rfl
  exact ⟨h2f, fun hfY => hzp (h.complete_z_of_interior_complete hP (fun w hw => hPA.subset hw)
    (hPA.superset hpA) hfY h2f) hfY⟩

end HeightTwoCounterexample

end PaperLib.PerfectGraph
