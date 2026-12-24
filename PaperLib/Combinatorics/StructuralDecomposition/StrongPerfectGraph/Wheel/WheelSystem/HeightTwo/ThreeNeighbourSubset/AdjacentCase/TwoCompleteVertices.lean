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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.LocalWheel
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.CommonFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.RimPath
import Mathlib.Tactic.TypeStar

/-!
# Two complete vertices in the good set

The step that finds a wheel inside a good set works for any smaller anticonnected part `Y₀` of the
hub to which `x₂` is not complete. It only uses that `Y₀ ⊆ Y` is anticonnected and smaller than `Y`,
so that the induction applies. This file states it in that form and deduces that two vertices of the
good set are `Y₀`-complete.

## Main results

* `exists_two_complete_mem_goodSet`: two complete vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y`
satisfy the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub,
also inside induced subgraphs. Let `A` be a good set for some `y`, and let `Y₀ ⊆ Y` be anticonnected
with fewer vertices than `Y`, such that `x₂` is not `Y₀`-complete. Then `A` contains two distinct
`Y₀`-complete vertices. -/
theorem exists_two_complete_mem_goodSet [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (z : V) (A₀ : Set V) (hframe : IsFrame G z A₀)
    (x : ℕ → V) (hws : IsWheelSystem G z A₀ x 2)
    (Y : Set V) (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    (y : V) (A : Set V) (hA : IsGoodSet G z A₀ x Y y A)
    (Y₀ : Set V) (hY₀Y : Y₀ ⊆ Y) (hY0 : AnticonnectedSet G Y₀)
    (hx2 : ¬ VertexComplete G (x 2) Y₀)
    (hcard0 : Y₀.ncard < Y.ncard) :
    ∃ c ∈ A, ∃ d ∈ A, c ≠ d ∧ VertexComplete G c Y₀ ∧ VertexComplete G d Y₀ := by
  classical
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have ⟨hYsub, _, hYx0, hYx1, _, hYnb⟩ := hHyp
  have hx0Y0 : VertexComplete G (x 0) Y₀ := fun w hw => hYx0 w (hY₀Y hw)
  have hx1Y0 : VertexComplete G (x 1) Y₀ := fun w hw => hYx1 w (hY₀Y hw)
  have hHyp0 : HeightTwoHypothesis G z A₀ x Y₀ :=
    ⟨fun w hw => hYsub w (hY₀Y hw), hY0, hx0Y0, hx1Y0, hx2, fun w hw hn => hYnb w (hY₀Y hw) hn⟩
  have hcon0 : HeightTwoConclusion G z A₀ x Y₀ := ih.1 Y₀ hcard0 hHyp0
  obtain ⟨C, hC, h0C, h1C, hzC, hsub⟩ :=
    exists_local_wheel_of_induction G hG z A₀ hframe x hws Y hHyp ih.2 y A hA Y₀ hY₀Y hY0
      hx2 hcard0
  have hne : x 0 ≠ x 1 := by
    intro he
    have := hws.inj 0 (by omega) 1 (by omega) he
    omega
  obtain ⟨P, hP, hPint, hedges⟩ :=
    exists_path_of_wheel_through_vertex hBerge hC hzC h0C h1C hne
      (hws.adj 0 (by omega)) (hws.adj 1 (by omega)) hcon0.1 hx0Y0 hx1Y0
      hsub (fun v hv => wheelSystemA_no_nbr (hA.1 hv))
  obtain ⟨c, hcI, d, hdI, hcd, hcY, hdY⟩ :=
    exists_two_complete_interior hws hA.1 hP hPint hedges
  exact ⟨c, hPint c hcI, d, hPint d hdI, hcd, hcY, hdY⟩

end PaperLib.PerfectGraph
