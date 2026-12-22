/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.BlockData
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.PenultimateVertex.AntipathNeighbour
import Mathlib.Tactic.TypeStar

/-!
# The second path vertex misses the first missed vertex

Applying the theorem on the penultimate vertex to the reversed path and to the reversed antipath
shows that `p₂` is not adjacent to the first vertex of `Y` missed by `p₁`.

## Main results

* `second_not_adj_missed`: `p₂` misses that vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
variable {G : SimpleGraph V} {z : V} {c : EvenEdgeCounterexample G z}

/-- Let `G` be in `F₇`, and let `c` be a counterexample to the odd edge count theorem, with path `P
= p₁-⋯-pₙ`, anticonnected sets `X`, `Y` and outside vertex `z`, such that `p₁` is the only
`X`-complete vertex of `P`. In the setting of `FirstMissBlocks`, `p₂` is not adjacent to the first
vertex of `Y` missed by `p₁`. -/
theorem second_not_adj_missed [Finite V] (hG : InF7 G) (s : FirstMissBlocks c)
    (hfirst : ∀ v ∈ c.core.p, (VertexComplete G v c.X ↔ v = c.core.p₁))
    (h1 : 1 < c.core.p.length) :
    ¬ G.Adj (c.core.p[1]'h1) (s.qY[s.t₀]'s.t₀_lt_length) := by
  classical
  have hs := s.one_lt_length_qX
  have ht := s.t₀_lt_length
  let xs : V := s.qX[s.qX.length - 1]'(by omega)
  let R : List V := xs :: (s.qY.take (s.t₀ + 1) ++ [c.core.p₁])
  have hdropX : s.qX.drop (s.qX.length - 1) = [xs] := by
    rw [List.drop_eq_getElem?_toList_append, List.getElem?_eq_getElem (by omega)]
    simp only [Option.toList_some]
    have hlen1 : s.qX.length - 1 + 1 = s.qX.length := by omega
    rw [hlen1, List.drop_length]
    rfl
  have hdrop : (FirstMissBlocks.antiPrefix s ++ [c.core.p₁]).drop (s.qX.length - 1) = R := by
    simp only [FirstMissBlocks.antiPrefix]
    rw [List.append_assoc, List.drop_append_of_le_length (by omega), hdropX]
    rfl
  have hRpath : IsPathList Gᶜ R := by
    rw [← hdrop]
    apply isPathList_drop (FirstMissBlocks.isAntipathFrom_antiPrefix_append s).isAntipathList
    simp only [FirstMissBlocks.antiPrefix, List.length_append, List.length_singleton,
      List.length_take]
    omega
  have hR : IsAntipathFrom G R xs c.core.p₁ := by
    refine ⟨hRpath, rfl, ?_⟩
    dsimp only [R]
    rw [List.getLast?_cons_of_ne_nil (by simp), List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  have hint : interior R = s.qY.take (s.t₀ + 1) := by simp [R, interior]
  have hQ := isPathFrom_reverse hR
  have hQint : ∀ v ∈ interior R.reverse, v ∈ c.Y := by
    intro v hv
    rw [interior_reverse, List.mem_reverse, hint] at hv
    exact (s.mem_qY_iff v).mp (List.take_subset _ _ hv)
  have hQhead : (interior R.reverse).head? = some (s.qY[s.t₀]'s.t₀_lt_length) := by
    rw [interior_reverse, List.head?_reverse, hint, List.getLast?_take]
    simp [List.getElem?_eq_getElem s.t₀_lt_length]
  let cs := swapCounterexample G z c hfirst
  have hlast1 : cs.core.p.dropLast.getLast? = some (c.core.p[1]'h1) := by
    dsimp only [cs, swapCounterexample]
    rw [List.dropLast_reverse, List.getLast?_reverse, ← List.drop_one,
      List.head?_drop, List.getElem?_eq_getElem h1]
  have hpnNotY : ¬ VertexComplete G c.core.p₁ c.Y := by
    intro hc
    have he := (c.core.vertexComplete_Y_iff c.core.p₁
      (List.mem_of_mem_head? c.core.isPathFrom.head?_eq)).mp hc
    exact (isPathFrom_ends_ne c.core.isPathFrom (Nat.le_of_lt c.core.one_lt_pathLength)) he
  exact not_adj_penultimate_first_interior G hG
    cs.core.p cs.core.p₁ (c.core.p[1]'h1) cs.core.pₙ cs.core.isPathFrom.isPathList
    cs.core.one_lt_pathLength cs.core.isPathFrom.head?_eq cs.core.isPathFrom.getLast?_eq hlast1
    cs.X cs.Y cs.core.notMem_X cs.core.notMem_Y cs.anticonnectedSet_Y cs.core.vertexComplete_p₁
    cs.core.vertexComplete_Y_iff z cs.z_notMem_union cs.core.z_notMem cs.vertexComplete_z
    cs.core.vertexAnticomplete_z xs (s.qY[s.t₀]'s.t₀_lt_length)
    ((s.mem_qX_iff xs).mp (List.getElem_mem (by omega))) R.reverse hQ hQint hQhead

end PaperLib.PerfectGraph
