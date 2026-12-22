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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.CommonFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.CompleteRimVertices.RimHole
import Mathlib.Tactic.TypeStar

/-!
# The last vertex of the path

Suppose `x₀` is adjacent to `x₂` and `pₙ` is not `Y ∪ {x₂}`-complete. If `x₂` were adjacent to `pₙ`,
an antipath from `pₙ` through the hub could be completed by `x₂-x₁-x₀-pₙ` to an antihole of length
at least five. It would contain `x₀`, `x₁` and `pₙ`, which also lie on the hole `z-P`. This is
impossible.

## Main results

* `not_adj_third_term_last_of_adj_first`: `x₂` misses `pₙ`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system, and let `Y` satisfy the hypotheses of
the height-two theorem. Let `P = x₀-p₁-⋯-pₙ-x₁` be a path with interior in `A₁` and at least three
vertices, and suppose `x₀` is adjacent to `x₂`. If `pₙ` is not `Y ∪ {x₂}`-complete, then `x₂` is not
adjacent to `pₙ`. -/
theorem not_adj_third_term_last_of_adj_first [Finite V] {G : SimpleGraph V} (hG : InF7 G) {z : V}
    {A₀ : Set V}
    {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2) {Y : Set V}
    (hHyp : HeightTwoHypothesis G z A₀ x Y) {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ wheelSystemA G z A₀ x 1) (hPlen : 3 ≤ P.length)
    (h02 : G.Adj (x 0) (x 2))
    (hpn : ¬ VertexComplete G (P[P.length - 2]'(by omega)) (Y ∪ {x 2})) :
    ¬ G.Adj (x 2) (P[P.length - 2]'(by omega)) := by
  classical
  have ⟨hF6, _⟩ := hG
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hF6
  have ⟨hYsub, hYanti, hYx0, hYx1, hYx2, _⟩ := hHyp
  intro h2p
  obtain ⟨hC, hC6⟩ := isHoleList_rim_of_path hBerge hws hP hPint hPlen
  have hlen : 5 ≤ P.length := by
    simpa only [List.length_cons, Nat.succ_le_succ_iff] using hC6
  let p := P[P.length - 2]'(by omega)
  have hpint : p ∈ interior P :=
    getElem_mem_interior hP.1 (by omega) (by omega) (by omega)
  have hpmem := interior_subset hpint
  have hpends := (mem_interior_iff_of_pathFrom hP).mp hpint
  have hpY : p ∉ Y := not_mem_hub_of_mem_wheelSystemA hHyp (hPint p hpint)
  have h2Y : x 2 ∉ Y := fun h => (hYsub (x 2) h).2.2.2 rfl
  have hpc : ¬ VertexComplete G p Y := by
    intro hc
    apply hpn
    rintro a (ha | rfl)
    · exact hc a ha
    · exact h2p.symm
  have hpnon : ∃ a ∈ Y, ¬ G.Adj p a := by
    simpa only [VertexComplete, not_forall, exists_prop] using hpc
  have h2non : ∃ a ∈ Y, ¬ G.Adj (x 2) a := by
    simpa only [VertexComplete, not_forall, exists_prop] using hYx2
  obtain ⟨Q, hQ, hQint⟩ := exists_antipath_interior_in hYanti hpY h2Y hpnon h2non
  have h01 := x0_not_adj_x1 hws
  have hxne : ∀ i ≤ 2, ∀ j ≤ 2, i ≠ j → x i ≠ x j := by
    intro i hi j hj hne he
    exact hne (hws.inj i hi j hj he)
  have h21 : ¬ G.Adj (x 2) (x 1) := by
    intro he
    apply hws.not_vertexComplete 2 (by omega) (by omega)
    rw [show (2 : ℕ) - 1 = 1 from rfl, wheelSystemX_one]
    rintro a (rfl | rfl)
    · exact h02.symm
    · exact he
  have hp1 : G.Adj p (x 1) := by
    rw [← getElem_last_of_getLast? hP.2.2 (by omega)]
    exact (hP.1.adj_iff (by omega) (by omega)).mpr (Or.inl (by omega))
  have hp0 : ¬ G.Adj p (x 0) := by
    rw [← getElem_zero_of_head? hP.2.1 (by omega)]
    exact path_not_adj_of_gap hP.1 (by omega) (by omega) (by omega) (by omega)
  have hpair : IsPathFrom Gᶜ [x 1, x 0] (x 1) (x 0) :=
    ⟨isPathList_pair ⟨hxne 1 (by omega) 0 (by omega) (by omega),
      fun h => h01 h.symm⟩, rfl, rfl⟩
  have hR : IsAntipathFrom G [x 2, x 1, x 0, p] (x 2) p := by
    apply isPathFrom_cons_concat hpair
    · exact ⟨hxne 2 (by omega) 1 (by omega) (by omega), h21⟩
    · exact ⟨hpends.2.1, hp0⟩
    · exact fun h => h.2 h2p
    · exact h2p.ne
    · simp [hxne 2 (by omega) 1 (by omega) (by omega),
        hxne 2 (by omega) 0 (by omega) (by omega)]
    · simp [hpends.2.1, hpends.2.2]
    · intro a ha hne hcon
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with he | he
      · exact hne he
      · exact hcon.2 (by rw [he]; exact h02.symm)
    · intro a ha hne hcon
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with he | he
      · exact hcon.2 (by rw [he]; exact hp1)
      · exact hne he
  have hRi : interior [x 2, x 1, x 0, p] = [x 1, x 0] := rfl
  have hRc : ∀ a ∈ interior [x 2, x 1, x 0, p], VertexComplete G a Y := by
    rw [hRi]
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hYx1
    · exact hYx0
  apply false_of_antihole_meets_hole hF6 h2p.symm hQ hQint hR (by simp)
    hRc hC (by omega)
    (c₀ := x 0) (c₁ := x 1) (c₂ := p)
    (hxne 0 (by omega) 1 (by omega) (by omega)) hpends.2.1.symm hpends.2.2.symm
    (List.mem_cons_of_mem _ (List.mem_of_mem_head? hP.2.1))
    (List.mem_cons_of_mem _ (List.mem_of_mem_getLast? hP.2.2))
    (List.mem_cons_of_mem _ hpmem)
  · rw [hRi]; exact List.mem_append_right _ (by simp)
  · rw [hRi]; exact List.mem_append_right _ (by simp)
  · exact List.mem_append_left _ (List.mem_of_mem_head? hQ.2.1)

end PaperLib.PerfectGraph
