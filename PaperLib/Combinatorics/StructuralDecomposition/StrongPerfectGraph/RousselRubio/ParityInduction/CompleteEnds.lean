/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import Mathlib.Tactic.TypeStar

/-!
# Paths whose ends are complete to a set

The parity form of the Roussel–Rubio lemma counts the `T`-complete edges of a path whose two ends
are `T`-complete. This file defines the paths of this kind.

## Main definitions

* `IsPathWithCompleteEnds`: a path whose two ends are `T`-complete

## Main results

* `IsPathWithCompleteEnds.mono`: the set `T` can be replaced by a subset

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

/-- The list `P` is a path from `r` to `s`, and `r` and `s` are `T`-complete. -/
structure IsPathWithCompleteEnds {V : Type*} (G : SimpleGraph V) (T : Set V) (P : List V)
    (r s : V) : Prop extends IsPathFrom G P r s where
  /-- The first vertex is `T`-complete. -/
  complete_first : VertexComplete G r T
  /-- The last vertex is `T`-complete. -/
  complete_last : VertexComplete G s T

namespace IsPathWithCompleteEnds

variable {V : Type*} {G : SimpleGraph V} {S T : Set V} {P : List V} {r s : V}

/-- The set `T` can be replaced by a subset. -/
theorem mono (h : IsPathWithCompleteEnds G T P r s) (hS : S ⊆ T) :
    IsPathWithCompleteEnds G S P r s :=
  ⟨h.toIsPathFrom, h.complete_first.mono hS, h.complete_last.mono hS⟩

/-- The vertex at position `0` is `T`-complete. -/
theorem complete_getElem_zero (h : IsPathWithCompleteEnds G T P r s) :
    VertexComplete G (P[0]'(h.isPathList.length_pos)) T :=
  h.getElem_zero.symm ▸ h.complete_first

/-- The vertex at position `P.length - 1` is `T`-complete. -/
theorem complete_getElem_last (h : IsPathWithCompleteEnds G T P r s) :
    VertexComplete G (P[P.length - 1]'(Nat.sub_one_lt_of_lt h.isPathList.length_pos)) T :=
  h.getElem_last.symm ▸ h.complete_last

end IsPathWithCompleteEnds

/-- In the cycle of length five, the ends of the path `0-1-2-3` are adjacent to `4`. -/
example : IsPathWithCompleteEnds (SimpleGraph.cycleGraph 5) {4} [0, 1, 2, 3] 0 3 :=
  ⟨IsPathFrom.cons_of_seesOnly (IsPathFrom.cons_of_seesOnly
    (isPathFrom_pair (by decide)) ⟨by decide, by decide⟩) ⟨by decide, by decide⟩,
    vertexComplete_singleton.mpr (by decide), vertexComplete_singleton.mpr (by decide)⟩

end PaperLib.PerfectGraph
