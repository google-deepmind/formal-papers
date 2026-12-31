/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.LeapPath
import Mathlib.Tactic.TypeStar

/-!
# A leap gives a long prism

A leap for a path `P` is a pair of nonadjacent vertices `a, b` where `a` sees exactly the first,
second and last vertices of `P`, and `b` sees exactly the first, second to last and last. This file
shows that a path of length at least four together with a leap for it induces a long prism.

## Main results

* `IsLeapForPath.exists_isLongPrism`: the long prism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- If `a, b` is a leap for a path `p` of length at least four, then `G` contains a long prism. Its
paths are the edge from `a` to the last vertex of `p`, the edge from the first vertex of `p` to `b`,
and the interior of `p`. -/
theorem IsLeapForPath.exists_isLongPrism {G : SimpleGraph V} {p : List V} {a b : V}
    (hleap : IsLeapForPath G p a b) (hlen : 4 ≤ pathLength p) :
    ∃ α β Q, IsLongPrism G α β Q := by
  have hp := hleap.isPathList
  have hn := hp.length_eq_pathLength_add_one
  -- write `p` as `s-m-t`, where the path `m` goes from `u` to `v`
  obtain ⟨s, t, m, u, v, rfl, hm⟩ : ∃ (s t : V) (m : List V) (u v : V),
      p = s :: (m ++ [t]) ∧ IsPathFrom G m u v :=
    ⟨_, _, _, _, _, hp.isPathFrom.eq_cons_interior_append
      (hp.isPathFrom.ends_ne (by omega)),
      hp.isPathFrom_interior (by omega)⟩
  have hst : IsPathFrom G (s :: (m ++ [t])) s t := ⟨hp, rfl, List.getLast?_concat (l := s :: m)⟩
  have hs := hst.adj_head_iff_of_cons_concat hm.head?_eq
  have ht := hst.adj_last_iff_of_cons_concat hm.getLast?_eq
  obtain ⟨ha, hb⟩ := hleap.adj_iff_of_cons_concat hm
  obtain ⟨hap, hbp⟩ := hleap.notMem
  obtain ⟨-, -, hab, hnab, hA, hB⟩ := hleap
  have has : G.Adj a s := by simpa using hA 0
  have hbs : G.Adj b s := by simpa using hB 0
  have hat : G.Adj a t := by simpa using hA (m.length + 1)
  have hbt : G.Adj b t := by simpa using hB (m.length + 1)
  obtain ⟨hu, hv⟩ := hm.ends_mem
  have hnst : ¬ G.Adj s t := hst.not_adj_of_two_le_pathLength (by omega)
  have hne : s ≠ t := hst.ends_ne (by omega)
  have hnd := hp.nodup
  simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_singleton, not_or]
    at hnd
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or] at hap hbp
  simp only [List.length_cons, List.length_append, List.length_nil] at hn
  have hml : 2 ≤ pathLength m := by rw [pathLength.eq_1]; omega
  refine ⟨_, _, _, isPrism_of_paths hat.ne hbs.ne' (hm.ends_ne (by omega))
    (isPathFrom_pair hat) (isPathFrom_pair hbs.symm) hm ?_ ?_ ?_, 2, hml⟩ <;> unfold JoinedAtEnds
  · simp [has, hbt.symm, hnab, mt G.adj_symm hnst, hat.ne, hat.ne', hbs.ne, hbs.ne']
  · simp +contextual [ha, ht, hat.ne, hat.ne']
  · simp +contextual [hs, hb, hbs.ne, hbs.ne']

end PaperLib.PerfectGraph
