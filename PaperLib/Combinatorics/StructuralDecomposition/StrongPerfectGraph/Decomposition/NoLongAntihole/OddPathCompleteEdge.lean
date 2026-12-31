/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import Mathlib.Tactic.TypeStar

/-!
# Odd paths between complete vertices have a complete edge

Let `G` be in `F₁₁`, let `X` be anticonnected, and let `P` be a path of odd length whose ends are
`X`-complete. This file shows that some edge of `P` is `X`-complete. This strengthens the result on
odd paths with complete ends, which also allows `P` to have length three. In that case write `P` as
`u-c-d-v`. An odd antipath joins `c` and `d` with interior in `X`, and together with `u` and `v` it
closes into an antihole of length more than four. This is impossible in `F₁₁`.

## Main results

* `exists_edgeComplete_of_odd_path`: some edge is complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 24.2)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Let `G` be in `F₁₁`, let `X` be anticonnected, and let `P` be a path of odd length whose ends
are `X`-complete. Then some edge of `P` is `X`-complete. This is statement 24.2 of Chudnovsky,
Robertson, Seymour and Thomas (2006). -/
theorem exists_edgeComplete_of_odd_path [Finite V] (hG : InF11 G) {P : List V} {u v : V}
    (hP : IsPathFrom G P u v) (hodd : Odd (pathLength P)) {X : Set V} (hX : AnticonnectedSet G X)
    (hu : VertexComplete G u X) (hv : VertexComplete G v X) :
    ∃ a ∈ P, ∃ b ∈ P, EdgeComplete G X a b := by
  refine (complete_edge_or_short_of_odd_path hG.toInF5 hP hodd hX hu hv).resolve_right ?_
  rintro ⟨c, d, rfl, Q, hQ, -, hQX⟩
  obtain ⟨huc, hcd, hdv, hud, huv, hcv⟩ := isPathList_four_iff.mp hP.isPathList
  have hQ3 := hQ.three_le_length_of_adj hcd
  have h4 := hG.length_eq_four <| hQ.isAntiholeList_of_two_witnesses hQX hv hu
    (fun h => huv h.symm) (fun h => hcv h.symm) hdv.symm hud huc
  simp only [List.length_cons] at h4
  omega

end PaperLib.PerfectGraph
