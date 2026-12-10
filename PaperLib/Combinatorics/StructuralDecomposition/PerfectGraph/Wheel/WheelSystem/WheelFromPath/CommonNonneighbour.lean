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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.AntipathAcrossPath
import Mathlib.Tactic.TypeStar

/-!
# A common nonneighbour in `X`

Let `p` be a path with at least five vertices whose ends are complete to an anticonnected set `X`.
If two consecutive internal vertices are not `X`-complete, this file finds a vertex of `X` adjacent
to neither.

## Main results

* `exists_common_nonneighbour`: the common nonneighbour

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₆`, let `X` be anticonnected, and let `p` be a path off `X` with at least five
vertices whose ends are `X`-complete. If `pᵢ` and `pᵢ₊₁` are internal vertices that are not
`X`-complete, then some vertex of `X` is adjacent to neither of them. -/
theorem exists_common_nonneighbour [Finite V] {G : SimpleGraph V} (hG : InF6 G)
    {X : Set V} (hX : AnticonnectedSet G X) {p : List V}
    (hp : IsPathList G p) (hlen : 5 ≤ p.length)
    (hpX : ∀ v ∈ p, v ∉ X)
    (hfirst : VertexComplete G p[0] X)
    (hlast : VertexComplete G p[p.length - 1] X)
    {i : ℕ} (hi : 1 ≤ i) (hiend : i + 2 < p.length)
    (hiX : ¬ VertexComplete G p[i] X)
    (hi1X : ¬ VertexComplete G p[i + 1] X) :
    ∃ x ∈ X, ¬ G.Adj x p[i] ∧ ¬ G.Adj x p[i + 1] := by
  have := Fintype.ofFinite V
  classical
  have hni : ∃ x ∈ X, ¬ G.Adj p[i] x := by
    simpa only [VertexComplete, not_forall, exists_prop] using hiX
  have hni1 : ∃ x ∈ X, ¬ G.Adj p[i + 1] x := by
    simpa only [VertexComplete, not_forall, exists_prop] using hi1X
  obtain ⟨q, hq, hqX⟩ := exists_antipath_interior_in hX
    (hpX _ (List.getElem_mem _)) (hpX _ (List.getElem_mem _)) hni hni1
  have hq' : IsPathFrom Gᶜ q p[i] p[i + 1] := hq
  have hqpos := path_length_pos hq'.1
  have hq0 := getElem_zero_of_head? hq'.2.1 hqpos
  have hqlast := getElem_last_of_getLast? hq'.2.2 hqpos
  have hq3 : 3 ≤ q.length := by
    by_contra h
    have hn : q.length = 1 ∨ q.length = 2 := by omega
    rcases hn with hn | hn
    · have he : p[i] = p[i + 1] := by
        rw [← hq0, ← hqlast]
        simp only [hn, Nat.sub_self]
      exact (path_ne_of_ne_index hp (by omega) (by omega) (by omega)) he
    · have hqadj := path_adj_succ hq'.1 (show 0 + 1 < q.length by omega)
      have hlast1 : q[1]'(by omega) = p[i + 1] := by simpa only [hn] using hqlast
      rw [hq0, hlast1] at hqadj
      exact hqadj.2 (path_adj_succ hp (by omega))
  have hqle : q.length ≤ 3 := by
    by_contra h
    have h154 := even_and_eq_four_of_antipath_across_path G hG p p.length hp rfl
      (i + 1) (by omega) (by omega) q (q.length - 2) (by omega) (by omega)
      (by simpa only [Nat.add_sub_cancel] using hq)
      (fun v hv => ⟨hfirst v (hqX v hv), hlast v (hqX v hv)⟩)
    omega
  obtain ⟨a, x, b, hqeq⟩ := length_eq_three (show q.length = 3 by omega)
  subst q
  have ha : a = p[i] := by simpa using hq'.2.1
  have hb : b = p[i + 1] := by simpa using hq'.2.2
  have hxX : x ∈ X := hqX x (by simp [interior])
  have hax := path_adj_succ hq'.1 (show 0 + 1 < [a, x, b].length by simp)
  have hxb := path_adj_succ hq'.1 (show 1 + 1 < [a, x, b].length by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hax hxb
  refine ⟨x, hxX, ?_, ?_⟩
  · rw [← ha]
    exact fun h => hax.2 h.symm
  · rw [← hb]
    exact hxb.2

end PaperLib.PerfectGraph
