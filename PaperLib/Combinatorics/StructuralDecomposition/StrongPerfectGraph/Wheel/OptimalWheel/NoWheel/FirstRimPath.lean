/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathToFirstTarget
import Mathlib.Tactic.TypeStar

/-!
# Cutting the path at the rim

Instead of choosing `T` of minimum length, it is enough to cut `T` at the first vertex after `z`
that lies on the rim. The cut path has interior outside the rim and inside the interior of `T`.

## Main results

* `exists_first_rim_path`: the cut path
* `exists_interior_adj_head`: the first vertex sees the interior

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `C` be a hole with rim vertex `z` whose rim neighbours are `x₀` and `x₁`. Let `T` be a path
from `z` to another rim vertex, avoiding `x₀` and `x₁`. Then there is a path `P` from `z` to a rim
vertex `b ≠ z` not adjacent to `z`, with at least three vertices, whose interior lies in the
interior of `T` and off the rim. -/
theorem exists_first_rim_path {G : SimpleGraph V} {C T : List V} {z w x₀ x₁ : V}
    (hnb : IsRimNeighbours G C z x₀ x₁)
    (hT : IsPathFrom G T z w) (hwC : w ∈ C) (hwz : w ≠ z)
    (havoid : ∀ v ∈ T, v ≠ x₀ ∧ v ≠ x₁) :
    ∃ P : List V, ∃ b : V, IsPathFrom G P z b ∧ 3 ≤ P.length ∧
      b ∈ C ∧ b ≠ z ∧ ¬ G.Adj z b ∧
      (∀ v ∈ interior P, v ∈ interior T) ∧
      (∀ v ∈ interior P, v ∉ C) := by
  classical
  have hzT := List.mem_of_mem_head? hT.2.1
  have hwT := List.mem_of_mem_getLast? hT.2.2
  have hpos := path_length_pos hT.1
  have htwo : 2 ≤ T.length := by
    by_contra hn
    have hlast := getElem_last_of_getLast? hT.2.2 hpos
    have hfirst := getElem_zero_of_head? hT.2.1 hpos
    have he : T.length - 1 = 0 := by omega
    exact hwz (hlast.symm.trans (((hT.1.nodup).getElem_inj_iff.mpr he).trans hfirst))
  have hza : ∃ a ∈ ({v : V | v ∈ T} : Set V), G.Adj z a := by
    refine ⟨T[1]'(by omega), List.getElem_mem _, ?_⟩
    have hadj := path_adj_succ hT.1 (i := 0) (by omega)
    rwa [getElem_zero_of_head? hT.2.1 hpos] at hadj
  obtain ⟨b, hb, P, hP, hPlen, hPT, hPB⟩ :=
    exists_path_to_first_target G
      {v : V | v ∈ T} ({v : V | v ∈ C} \ {z}) z
      (connectedSet_setOf_mem_of_isPathList hT.1) hza ⟨w, hwT, hwC, hwz⟩ (by simp)
  have hbC : b ∈ C := hb.2.1
  have hbz : b ≠ z := hb.2.2
  obtain ⟨-, -, -, -, -, hzonly⟩ := hnb
  have hnbz : ¬ G.Adj z b := by
    intro hadj
    exact (hzonly b hbC hadj).elim (havoid b hb.1).1 (havoid b hb.1).2
  have hthree : 3 ≤ P.length := by
    rw [pathLength.eq_1] at hPlen
    have hlen : 2 ≤ P.length := by omega
    by_contra hn
    exact hnbz (isPathFrom_ends_adj_of_length_one hP (by rw [pathLength.eq_1]; omega))
  refine ⟨P, b, hP, hthree, hbC, hbz, hnbz, ?_, ?_⟩
  · intro v hv
    obtain ⟨hvP, hvz, hvb⟩ := (mem_interior_iff_of_pathFrom hP).mp hv
    refine (mem_interior_iff_of_pathFrom hT).mpr ⟨hPT v hvP hvz, hvz, ?_⟩
    intro he
    exact hvb ((hPB v hvP).mp ⟨he ▸ hwC, hvz⟩)
  · intro v hv hvC
    obtain ⟨hvP, hvz, hvb⟩ := (mem_interior_iff_of_pathFrom hP).mp hv
    exact hvb ((hPB v hvP).mp ⟨hvC, hvz⟩)

/-- The first vertex of a path with at least three vertices has a neighbour in the interior of the
path. -/
theorem exists_interior_adj_head {G : SimpleGraph V} {P : List V} {a b : V}
    (hP : IsPathFrom G P a b) (hlen : 3 ≤ P.length) :
    ∃ f ∈ interior P, G.Adj a f := by
  refine ⟨P[1]'(by omega), getElem_mem_interior hP.1 (by omega)
    (by omega) (by omega), ?_⟩
  have hadj := path_adj_succ hP.1 (i := 0) (by omega)
  rwa [getElem_zero_of_head? hP.2.1 (by omega)] at hadj

end PaperLib.PerfectGraph
