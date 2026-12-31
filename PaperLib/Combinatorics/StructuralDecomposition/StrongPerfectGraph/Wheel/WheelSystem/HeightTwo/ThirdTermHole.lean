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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.HatOrLeap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OnlyTwoComplete
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.CenterHole
import Mathlib.Tactic.TypeStar

/-!
# The hole through the third term

Assume the hypotheses of the height-two theorem, and suppose `x₂` is not adjacent to `x₁`. Let `R`
be a path in `A` from the only neighbour of `x₂` on `R` to the only neighbour of `x₁` on `R`. Then
`z-x₂-R-x₁-z` is a hole.

Suppose also that `z` is `Y`-complete and that the last vertex of `R` is not. Then the only
`Y`-complete vertices of the hole are `x₁` and `z`, so `Y` contains a hat or a leap. A leap is not
possible, because no vertex of the hole other than `x₁` and `z` is `{x₀, x₁}`-complete. A hat is a
vertex of `Y` that misses `x₂` and `R`. So in the setting of the proof, `A` is not the vertex set of
`R`.

## Main results

* `HeightTwoHypothesis.isHoleList_through_x2`: the hole
* `HeightTwoHypothesis.exists_hub_vertex_off_path`: some vertex of `Y` misses `x₂` and `R`
* `HeightTwoCounterexample.false_of_path`: the vertex set of `R` is not `A`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {z x₀ x₁ x₂ y f p : V} {Y A : Set V} {R : List V}

/-- Assume the hypotheses of the height-two theorem, with `x₂` not adjacent to `x₁`. Let `R` be a
path in `A` from the only neighbour of `x₂` on `R` to the only neighbour of `x₁` on `R`. Then
`x₁-z-x₂-R` is a hole. -/
theorem HeightTwoHypothesis.isHoleList_through_x2 (h : HeightTwoHypothesis G z x₀ x₁ x₂ Y A)
    (h21 : ¬ G.Adj x₂ x₁) (hR : IsPathFrom G R f p) (hRA : ∀ w ∈ R, w ∈ A)
    (h2R : ∀ w ∈ R, (G.Adj x₂ w ↔ w = f)) (h1R : ∀ w ∈ R, (G.Adj x₁ w ↔ w = p)) :
    IsHoleList G (x₁ :: z :: x₂ :: R) := by
  have hS : IsPathFrom G (x₂ :: R) x₂ p :=
    hR.cons_of_seesOnly ⟨fun h2 => h.x2_notMem (hRA x₂ h2), h2R⟩
  refine hS.isHoleList_of_two_attachments ?_ h.adj_x1 ⟨?_, fun w hw => ?_⟩ ⟨?_, fun w hw => ?_⟩
  · have := hR.isPathList.length_pos
    rw [pathLength, List.length_cons]
    omega
  · exact fun hz => (List.mem_cons.mp hz).elim h.adj_x2.ne fun hz => h.z_notMem (hRA z hz)
  · refine ⟨fun hzw => (List.mem_cons.mp hw).resolve_right fun hw => h.not_adj_z w (hRA w hw) hzw,
      fun hw => hw ▸ h.adj_x2⟩
  · exact fun h1 => (List.mem_cons.mp h1).elim h.ne_x1_x2 fun h1 => h.x1_notMem (hRA x₁ h1)
  · rcases List.mem_cons.mp hw with rfl | hw
    · exact iff_of_false (fun h12 => h21 h12.symm) fun h2p =>
        h.x2_notMem (hRA w (h2p ▸ hR.ends_mem.2))
    · exact h1R w hw

/-- Assume the hypotheses of the height-two theorem, with `x₂` not adjacent to `x₁` and `z`
`Y`-complete. Let `R` be a path in `A` with different ends, from the only neighbour of `x₂` on `R`
to the only neighbour `p` of `x₁` on `R`. If `p` is not `Y`-complete, then some vertex of `Y` has no
neighbour in `R ∪ {x₂}`. -/
theorem HeightTwoHypothesis.exists_hub_vertex_off_path [Finite V]
    (h : HeightTwoHypothesis G z x₀ x₁ x₂ Y A) (h21 : ¬ G.Adj x₂ x₁) (hR : IsPathFrom G R f p)
    (hRA : ∀ w ∈ R, w ∈ A) (h2R : ∀ w ∈ R, (G.Adj x₂ w ↔ w = f))
    (h1R : ∀ w ∈ R, (G.Adj x₁ w ↔ w = p)) (hfp : f ≠ p) (hzY : VertexComplete G z Y)
    (hpY : ¬ VertexComplete G p Y) : ∃ w ∈ Y, ¬ G.Adj x₂ w ∧ ∀ a ∈ R, ¬ G.Adj w a := by
  have hBerge := h.inF7.isBerge
  have hD := h.isHoleList_through_x2 h21 hR hRA h2R h1R
  have hD6 : 6 ≤ (x₁ :: z :: x₂ :: R).length := by
    have h2 := hR.two_le_length_of_ends_ne hfp
    have heven := hBerge.even_of_isHoleList hD
    simp only [List.length_cons, Nat.even_iff] at heven ⊢
    omega
  have hDY : ∀ w ∈ x₁ :: z :: x₂ :: R, w ∉ Y := by
    simp only [List.forall_mem_cons]
    exact ⟨h.x1_notMem_hub, h.z_notMem_hub, h.x2_notMem_hub, fun w hw => h.notMem_hub (hRA w hw)⟩
  have h1D : x₁ ∈ x₁ :: z :: x₂ :: R := List.mem_cons_self
  have hzD : z ∈ x₁ :: z :: x₂ :: R := List.mem_cons_of_mem _ List.mem_cons_self
  have honly := only_two_complete hBerge h.inF7.not_isOddWheel hD hD6 h.anticonnected hDY
    h1D hzD h.adj_x1.symm h.complete_x1 hzY fun w hw hadj hwY => by
      rcases (by simpa using hw : w = x₁ ∨ w = z ∨ w = x₂ ∨ w ∈ R) with hw | hw | rfl | hw
      · exact Or.inl hw
      · exact Or.inr hw
      · exact (h.not_complete_x2 hwY).elim
      · exact (hadj.elim (fun h1 => hpY ((h1R w hw).mp h1.symm ▸ hwY)) fun hz =>
          h.not_adj_z w (hRA w hw) hz.symm).elim
  rcases hat_or_leap_of_complete_edge G hBerge Y h.anticonnected _ hD hDY (by omega) x₁ z h1D hzD
    h.adj_x1.symm h.complete_x1 hzY honly with ⟨w, hwY, hhat⟩ | ⟨a, haY, b, hbY, hleap⟩
  · exact ⟨w, hwY, fun h2w => hhat.not_adj x₂ (by simp) h.ne_x1_x2.symm h.adj_x2.ne' h2w.symm,
      fun a ha => hhat.not_adj a (by simp [ha]) (ne_of_mem_of_not_mem (hRA a ha) h.x1_notMem)
        (ne_of_mem_of_not_mem (hRA a ha) h.z_notMem)⟩
  · refine (not_isLeapForHole_of_complete h.inF7.toInF5 hD6 h.anticonnectedSet_pair
      (fun w hw hw1 hwz => ?_) (h.complete_pair_of_mem haY) (h.complete_pair_of_mem hbY)
      hleap).elim
    rcases (by simpa [hw1, hwz] using hw : w = x₂ ∨ w ∈ R) with rfl | hw
    exacts [h.not_complete_pair_x2, h.not_complete_pair (hRA w hw)]

/-- In the setting of `HeightTwoCounterexample`, suppose `x₂` is not adjacent to `x₁`, and `z` is
`Y`-complete. Then `A` is not the vertex set of a path with different ends from the only neighbour
of `x₂` in `A` to the only neighbour of `x₁` in `A`. By
`HeightTwoHypothesis.exists_hub_vertex_off_path` some vertex of `Y` would miss `x₂` and `A`, against
the hypotheses. -/
theorem HeightTwoCounterexample.false_of_path [Finite V]
    (h : HeightTwoCounterexample G z x₀ x₁ x₂ Y A y) (h21 : ¬ G.Adj x₂ x₁)
    (hzY : VertexComplete G z Y) (hR : IsPathFrom G R f p) (hRA : {w | w ∈ R} = A)
    (h2R : ∀ w ∈ R, (G.Adj x₂ w ↔ w = f)) (h1R : ∀ w ∈ R, (G.Adj x₁ w ↔ w = p)) (hfp : f ≠ p) :
    False := by
  subst hRA
  obtain ⟨w, hwY, h2w, hwR⟩ := h.exists_hub_vertex_off_path h21 hR (fun _ hw => hw) h2R h1R hfp hzY
    (h.not_complete_of_unique_neighbour hzY fun a ha => (h1R a ha).mp)
  obtain ⟨a, ha, hwa⟩ := h.exists_adj_of_not_adj w hwY h2w
  exact hwR a ha hwa

end PaperLib.PerfectGraph
