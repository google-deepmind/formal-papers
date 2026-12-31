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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.LeapPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddPathLeap
import Mathlib.Tactic.TypeStar

/-!
# The Roussel–Rubio lemma for a balanced pair

Let `(S, X)` be a balanced pair in a Berge graph with `X` anticonnected, and let `P` be an odd path
with interior in `S` whose ends are `X`-complete. In the Roussel–Rubio lemma, a leap in `X` gives an
odd path between nonadjacent vertices of `X` with interior in `S`, and the case of length three
gives an odd antipath between adjacent vertices of `S` with interior in `X`. A balanced pair has
neither, so some edge of `P` is `X`-complete.

## Main results

* `exists_completeEdge_of_balanced`: an `X`-complete edge of `P`
* `exists_vertexComplete_interior_of_balanced`: an `X`-complete internal vertex of `P`, if `P` has
  length at least two

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- If `(S, X)` is balanced and `p` is an odd path whose interior lies in `S`, then no two vertices
`a, b ∈ X` form a leap for `p`. -/
private theorem not_leap_of_balanced_path {G : SimpleGraph V} {p : List V} {S X : Set V}
    (hbal : IsBalanced G S X)
    (hint : ∀ w ∈ interior p, w ∈ S)
    (hodd : Odd (pathLength p))
    {a b : V} (ha : a ∈ X) (hb : b ∈ X)
    (hleap : IsLeapForPath G p a b) : False := by
  refine hbal.1 a b _ ha hb hleap.not_adj hleap.isPathFrom (fun x hx => hint x ?_) ?_
  · rwa [interior_cons_append_singleton] at hx
  · rwa [hleap.pathLength_eq]

/-- Let `G` be Berge, let `(S, X)` be balanced, and let `X` be anticonnected. Then every path of odd
length with interior in `S` whose ends are `X`-complete has an `X`-complete edge. -/
theorem exists_completeEdge_of_balanced [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {S X : Set V} (hbal : IsBalanced G S X) (hX : AnticonnectedSet G X) {p : List V} {a b : V}
    (hp : IsPathFrom G p a b) (hodd : Odd (pathLength p)) (hint : ∀ w ∈ interior p, w ∈ S)
    (ha : VertexComplete G a X) (hb : VertexComplete G b X) :
    ∃ u ∈ p, ∃ v ∈ p, EdgeComplete G X u v := by
  rcases completeEdge_or_leap_or_short_antipath G hG X hX p a b hp hodd ha hb with
    h | ⟨-, x, hx, y, hy, hleap⟩ | ⟨-, c, d, hcd, q, hq, hqodd, hqint⟩
  · exact h
  · exact (not_leap_of_balanced_path hbal hint hodd hx hy hleap).elim
  · exact (hbal.2 c d q (hint c (by simp [hcd])) (hint d (by simp [hcd]))
      (hp.isPathList.adj_of_interior_eq_pair hcd) hq hqint hqodd).elim

/-- Let `G` be Berge, let `(S, X)` be balanced, and let `X` be anticonnected. Then every path of odd
length at least three with interior in `S` whose ends are `X`-complete has an `X`-complete internal
vertex. -/
theorem exists_vertexComplete_interior_of_balanced [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {S X : Set V} (hbal : IsBalanced G S X) (hX : AnticonnectedSet G X) {p : List V} {a b : V}
    (hp : IsPathFrom G p a b) (hodd : Odd (pathLength p)) (h2 : 2 ≤ pathLength p)
    (hint : ∀ w ∈ interior p, w ∈ S) (ha : VertexComplete G a X) (hb : VertexComplete G b X) :
    ∃ w ∈ interior p, VertexComplete G w X := by
  by_contra! h
  exact hp.no_completeEdge_of_interior (hp.not_adj_of_two_le_pathLength h2) h
    (exists_completeEdge_of_balanced hG hbal hX hp hodd hint ha hb)

end PaperLib.PerfectGraph
