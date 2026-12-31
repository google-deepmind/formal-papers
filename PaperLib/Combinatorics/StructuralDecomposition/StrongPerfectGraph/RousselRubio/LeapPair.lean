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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddPathLeap
import Mathlib.Tactic.TypeStar

/-!
# Two vertices that form a leap

A leap `a, b` for a path `P` from `u` to `v` is a pair of nonadjacent vertices where `a` sees the
ends of `P` and the second vertex, while `b` sees the ends and the vertex before the last one. So on
the interior of `P` the vertex `a` has the same neighbours as `u`, and `b` has the same neighbours
as `v`. This file states leaps in this way. It then looks at the theorem of Roussel and Rubio for a
set of two vertices in a Berge graph. The two vertices always form a leap, also when `P` has length
three.

## Main results

* `IsLeapForPath.adj_iff_adj_ends`: the neighbours of a leap on the interior of the path
* `leap_of_pair`: two nonadjacent vertices that see both ends of an odd path of length at least two,
  and that have no common neighbour in its interior, form a leap

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {P : List V} {a b u v x y : V}

/-- Let `a, b` be a leap for a path `P` from `u` to `v`. Then on the interior of `P` the vertex `a`
has the same neighbours as `u`, and `b` has the same neighbours as `v`. -/
theorem IsLeapForPath.adj_iff_adj_ends (h : IsLeapForPath G P a b) (hP : IsPathFrom G P u v)
    {w : V} (hw : w ∈ interior P) : (G.Adj a w ↔ G.Adj u w) ∧ (G.Adj b w ↔ G.Adj v w) := by
  obtain ⟨-, -, -, -, ha, hb⟩ := h
  obtain ⟨i, hi, hi1, hi2, rfl⟩ := mem_interior_iff_exists_getElem.mp hw
  have hu := hP.adj_iff (i := 0) (by omega) hi
  have hv := hP.adj_iff (i := P.length - 1) (by omega) hi
  rw [hP.getElem_zero] at hu
  rw [hP.getElem_last] at hv
  rw [ha, hb, hu, hv]
  omega

/-- Let `G` be Berge, and let `P` be an odd path of length at least two from `u` to `v`. Let `x` and
`y` be nonadjacent vertices that are both adjacent to `u` and to `v`, and suppose no internal vertex
of `P` is adjacent to both. Then `x, y` or `y, x` is a leap: on the interior of `P` one of the two
vertices has the same neighbours as `u`, and the other one has the same neighbours as `v`. -/
theorem leap_of_pair [Finite V] (hG : IsBerge G) (hP : IsPathFrom G P u v)
    (hodd : Odd (pathLength P)) (h2 : 2 ≤ pathLength P) (hxy : Gᶜ.Adj x y)
    (hu : G.Adj u x ∧ G.Adj u y) (hv : G.Adj v x ∧ G.Adj v y)
    (hint : ∀ w ∈ interior P, G.Adj x w → ¬ G.Adj y w) :
    (∀ w ∈ interior P, (G.Adj x w ↔ G.Adj u w) ∧ (G.Adj y w ↔ G.Adj v w)) ∨
      ∀ w ∈ interior P, (G.Adj y w ↔ G.Adj u w) ∧ (G.Adj x w ↔ G.Adj v w) := by
  rcases leap_or_short_antipath_of_odd_path hG hP hodd h2 (X := {x, y})
    (anticonnectedSet_pair hxy.2)
    (fun w hw hc => hint w hw (vertexComplete_pair.mp hc).1.symm (vertexComplete_pair.mp hc).2.symm)
    (vertexComplete_pair.mpr hu) (vertexComplete_pair.mpr hv) with
    ⟨-, a, ha, b, hb, hab⟩ | ⟨h3, c, d, hcd, q, hq, hqodd, hqX⟩
  · have hne := hab.ne
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [(hne rfl).elim, Or.inl fun w hw => hab.adj_iff_adj_ends hP hw,
      Or.inr fun w hw => hab.adj_iff_adj_ends hP hw, (hne rfl).elim]
  · have hPl := hP.eq_cons_interior_append (hP.ends_ne (by omega))
    rw [hcd] at hPl hint ⊢
    obtain ⟨huc, hcd', hdv, hud, -, hcv⟩ := isPathList_four_iff.mp (hPl ▸ hP.isPathList)
    have h3q := hq.three_le_length_of_adj hcd'
    have hql := hq.eq_cons_interior_append hcd'.ne
    have hle := ((interior_nodup hq.nodup).subperm (l₂ := [x, y])
      fun w hw => by simpa using hqX w hw).length_le
    obtain ⟨s, t, hst⟩ := List.length_eq_two.mp (show (interior q).length = 2 by
      rw [length_interior] at hle ⊢
      rw [pathLength, Nat.odd_iff] at hqodd
      simp only [List.length_cons, List.length_nil] at hle
      omega)
    rw [hst] at hql hqX
    have hnd : [c, s, t, d].Nodup := hql ▸ hq.nodup
    obtain ⟨hcs, hst', htd, hct, -, hsd⟩ := isPathList_four_iff.mp (hql ▸ hq.isPathList)
    have hs := hqX s (by simp)
    have ht := hqX t (by simp)
    simp only [SimpleGraph.compl_adj, not_and, not_not, List.nodup_cons, List.mem_cons] at *
    grind [SimpleGraph.adj_comm]

end PaperLib.PerfectGraph
