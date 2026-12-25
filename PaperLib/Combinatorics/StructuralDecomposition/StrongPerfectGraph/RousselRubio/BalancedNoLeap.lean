/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.HoleLeap
import Mathlib.Tactic.TypeStar

/-!
# A balanced pair admits no leap for an even hole

Let `C` be an even hole and `B` a set such that `(V(C), B)` is balanced. This file shows that no two
vertices of `B` form a leap for `C`. A leap would give an odd path between two vertices of `B` with
interior in `C`, and the two ends would be nonadjacent, which balance forbids.

## Main results

* `not_leap_of_balanced`: no leap

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- If `(V(C), B)` is balanced, `C` is a hole of even length and `a, b ∈ B`, then `a, b` is not a
leap for `C` at any edge `uv` of `C`. -/
theorem not_leap_of_balanced {G : SimpleGraph V}
    {c : List V} (heven : Even c.length) {B : Set V}
    (hbal : IsBalanced G {w : V | w ∈ c} B)
    {u v a b : V} (ha : a ∈ B) (hb : b ∈ B)
    (hleap : IsLeapForHole G c u v a b) : False := by
  obtain ⟨M, hP, hlen, hmem⟩ := hleap.exists_path
  refine hbal.1 a b _ ha hb hleap.not_adj hP (fun x hx => ?_) ?_
  · rw [interior_cons_append_singleton] at hx
    exact ((hmem x).mp hx).1
  · rw [Nat.even_iff] at heven
    rw [pathLength_cons_append_singleton, Nat.odd_iff]
    omega

end PaperLib.PerfectGraph
