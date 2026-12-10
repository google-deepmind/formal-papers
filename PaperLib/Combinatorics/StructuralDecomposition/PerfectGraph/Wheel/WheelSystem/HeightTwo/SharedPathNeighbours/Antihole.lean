/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.CommonFacts
import Mathlib.Tactic.TypeStar

/-!
# An antihole through the path

Both steps on shared path neighbours end with the same move. An antipath between a path vertex and
`y` with interior in `Y₀` is extended to an antihole. The antihole has length at least six and
shares three vertices with a long hole, which is impossible.

## Main results

* `false_of_antihole_extension`: the contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₆` and let `C` be a hole of length more than four. Let `Q` be an antipath from
`p` to `y` with interior in `W`, where `u` and `b` are `W`-complete. Suppose `p` is adjacent to `y`
and `u`, `y` is adjacent to `b`, and the pairs `yu`, `ub` and `pb` are nonadjacent. If `p`, `u` and
`b` lie on `C`, then we get a contradiction, since `Q` closed by `y-u-b-p` is an antihole that meets
`C` in three vertices. -/
theorem false_of_antihole_extension [Finite V] {G : SimpleGraph V} (hG : InF6 G)
    {W : Set V} {p y u b : V} {Q C : List V}
    (hQ : IsAntipathFrom G Q p y) (hQI : ∀ w ∈ interior Q, w ∈ W)
    (hpy : G.Adj p y) (hpu : G.Adj p u) (hyb : G.Adj y b)
    (hyu : ¬ G.Adj y u) (hub : ¬ G.Adj u b) (hpb : ¬ G.Adj p b)
    (hyune : y ≠ u) (hubne : u ≠ b) (hpbne : p ≠ b)
    (huW : VertexComplete G u W) (hbW : VertexComplete G b W)
    (hC : IsHoleList G C) (hClen : 4 < holeLength C)
    (hpC : p ∈ C) (huC : u ∈ C) (hbC : b ∈ C) : False := by
  classical
  have := Fintype.ofFinite V
  have hub' : Gᶜ.Adj u b := (SimpleGraph.compl_adj G u b).mpr ⟨hubne, hub⟩
  have hR : IsAntipathFrom G [y, u, b, p] y p := by
    apply isPathFrom_cons_concat
      (show IsPathFrom Gᶜ [u, b] u b from ⟨isPathList_pair hub', rfl, rfl⟩)
      ((SimpleGraph.compl_adj G y u).mpr ⟨hyune, hyu⟩)
      ((SimpleGraph.compl_adj G p b).mpr ⟨hpbne, hpb⟩)
      (fun h => ((SimpleGraph.compl_adj G y p).mp h).2 hpy.symm) hpy.ne.symm
    · simp [hyune, hyb.ne]
    · simp [hpu.ne, hpbne]
    · intro v hv hvu hcon
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with hv | hv
      · exact hvu hv
      · rw [hv] at hcon
        exact ((SimpleGraph.compl_adj G y b).mp hcon).2 hyb
    · intro v hv hvb hcon
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with hv | hv
      · rw [hv] at hcon
        exact ((SimpleGraph.compl_adj G p u).mp hcon).2 hpu
      · exact hvb hv
  apply false_of_antihole_meets_hole hG hpy hQ hQI hR (by simp)
    (by
      intro w hw
      simp only [interior, List.tail_cons, List.dropLast_cons_cons,
        List.dropLast_singleton, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact huW
      · exact hbW)
    hC hClen hpu.ne hpbne hubne hpC huC hbC
  · exact List.mem_append_left _ (mem_of_head?_eq_some hQ.2.1)
  · simp [interior]
  · simp [interior]

end PaperLib.PerfectGraph
