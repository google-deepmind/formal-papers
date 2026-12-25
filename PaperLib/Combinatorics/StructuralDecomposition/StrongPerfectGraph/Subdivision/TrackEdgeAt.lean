/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Tactic.TypeStar

/-!
# The edges of a track by position

The edges of a track are the pairs of consecutive entries. This file names the edge at a given
position. Different positions give different edges, so a track has as many edges as its length, and
two edges meet exactly when their positions are consecutive.

## Main definitions

* `trackEdgeAt`: the edge at a given position

## Main results

* `ncard_trackEdges`: a track has as many edges as its length
* `lineGraph_trackEdgeAt_adj_iff`: two edges of a track meet exactly when they are consecutive

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*}

/-- The edge of the list `q` between the entries at positions `i` and `i + 1`. -/
@[expose] def trackEdgeAt (q : List W) (i : Fin (q.length - 1)) : Sym2 W :=
  s(q[i.val]'(by have := i.isLt; omega), q[i.val + 1]'(by have := i.isLt; omega))

/-- In a list without repeated entries, different positions give different edges. -/
theorem trackEdgeAt_injective (q : List W) (hnd : q.Nodup) :
    Function.Injective (trackEdgeAt q) := by
  intro i j hij
  rcases Sym2.eq_iff.mp hij with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact Fin.val_injective (hnd.getElem_inj_iff.mp h1)
  · have h1' := hnd.getElem_inj_iff.mp h1
    have h2' := hnd.getElem_inj_iff.mp h2
    exact Fin.val_injective (by omega)

/-- The edges of a list are the edges at its positions. -/
theorem trackEdges_eq_range (q : List W) :
    trackEdges q = Set.range (trackEdgeAt q) := by
  ext e
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, by omega⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.val, by have := i.isLt; omega, rfl⟩

/-- A list without repeated entries has as many edges as its length. -/
theorem ncard_trackEdges (q : List W) (hnd : q.Nodup) :
    (trackEdges q).ncard = pathLength q := by
  rw [trackEdges_eq_range, Set.ncard_range_of_injective (trackEdgeAt_injective q hnd),
    Nat.card_fin, pathLength]

/-- No edge of a list without repeated entries is a loop. -/
theorem trackEdges_disjoint_diag (q : List W) (hnd : q.Nodup) :
    Disjoint (trackEdges q) (@Sym2.diagSet W) := by
  rw [Set.disjoint_left]
  intro e he hdiag
  obtain ⟨i, hi, rfl⟩ := he
  rw [Sym2.mem_diagSet, Sym2.mk_isDiag_iff] at hdiag
  exact (by omega : i ≠ i + 1) (hnd.getElem_inj_iff.mp hdiag)

/-- Two edges of a list without repeated entries are adjacent in the line graph exactly when their
positions are consecutive. -/
theorem lineGraph_trackEdgeAt_adj_iff (D : SimpleGraph W) (q : List W)
    (hnd : q.Nodup) (hedge : ∀ i : Fin (q.length - 1), trackEdgeAt q i ∈ D.edgeSet)
    (i j : Fin (q.length - 1)) :
    D.lineGraph.Adj ⟨trackEdgeAt q i, hedge i⟩ ⟨trackEdgeAt q j, hedge j⟩ ↔
      (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  rw [SimpleGraph.lineGraph_adj_iff_exists, ne_eq, Subtype.mk.injEq,
    (trackEdgeAt_injective q hnd).eq_iff, Fin.ext_iff]
  simp only [trackEdgeAt, Sym2.mem_iff, or_and_right, exists_or, exists_eq_left,
    hnd.getElem_inj_iff]
  omega

end PaperLib.PerfectGraph
