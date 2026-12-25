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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathCompleteEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.ParityForm
import Mathlib.Tactic.TypeStar

/-!
# The Roussel–Rubio lemma

Let `X` be an anticonnected set in a Berge graph and let `P` be an odd path whose ends are
`X`-complete. Then some edge of `P` is `X`-complete, or `P` has length at least five and `X`
contains a leap for `P`, or `P` has length three and its two internal vertices are joined by an odd
antipath through `X`.

## Main results

* `completeEdge_or_leap_or_short_antipath`: the Roussel–Rubio lemma
* `leap_or_short_antipath_of_odd_path`: the case where no internal vertex of `P` is `X`-complete
* `exists_leap_of_long_odd_path`: in that case, a leap if `P` has length at least five

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 2.1)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Let `G` be Berge, let `X` be anticonnected, and let `P` be a path of odd length from `p₁` to
`pₙ`, such that `p₁` and `pₙ` are `X`-complete. Then some edge of `P` is `X`-complete, or `P` has
length at least five and some `a, b ∈ X` form a leap for `P`, or `P` has length three with internal
vertices `c, d` joined by an odd antipath whose interior lies in `X`. This is statement 2.1 of
Chudnovsky, Robertson, Seymour and Thomas (2006). It is due to Roussel and Rubio. The path `P`
is not assumed to avoid `X`, since this follows from the other hypotheses. -/
theorem completeEdge_or_leap_or_short_antipath [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (X : Set V) (hX : AnticonnectedSet G X) (p : List V) (p₁ pn : V) (hp : IsPathFrom G p p₁ pn)
    (hodd : Odd (pathLength p)) (hp₁ : VertexComplete G p₁ X) (hpn : VertexComplete G pn X) :
    (∃ u ∈ p, ∃ v ∈ p, EdgeComplete G X u v) ∨ HasLongLeap G X p ∨ HasShortAntipath G X p := by
  refine (completeEdge_parity_or_leap_or_antipath hG hX hp hp₁ hpn).imp (fun hpar => ?_)
    fun h => h.imp_left And.right
  rw [Nat.odd_iff.mp hodd] at hpar
  obtain ⟨i, hi⟩ : (edgeCompleteIndices G X p).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  exact ⟨_, List.getElem_mem _, _, List.getElem_mem _, hi.2⟩

/-- Let `G` be Berge, let `X` be anticonnected, and let `p` be a path of odd length at least three
from `a` to `b`. Suppose `a` and `b` are `X`-complete, and no internal vertex of `p` is
`X`-complete. Then `p` has length at least five and `X` contains a leap for `p`, or `p` has length
three and its internal vertices are joined by an odd antipath with interior in `X`. -/
theorem leap_or_short_antipath_of_odd_path [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {p : List V} {a b : V} (hp : IsPathFrom G p a b) (hodd : Odd (pathLength p))
    (h2 : 2 ≤ pathLength p) {X : Set V} (hX : AnticonnectedSet G X)
    (hpX : ∀ w ∈ interior p, ¬ VertexComplete G w X)
    (ha : VertexComplete G a X) (hb : VertexComplete G b X) :
    HasLongLeap G X p ∨ HasShortAntipath G X p :=
  (completeEdge_or_leap_or_short_antipath G hG X hX p a b hp hodd ha hb).resolve_left
    (hp.no_completeEdge_of_interior (hp.not_adj_of_two_le_pathLength h2) hpX)

/-- Let `G` be Berge, let `X` be anticonnected, and let `p` be a path of odd length at least five
from `a` to `b`. If `a` and `b` are `X`-complete, and no internal vertex of `p` is `X`-complete,
then `X` contains a leap for `p`. -/
theorem exists_leap_of_long_odd_path [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {p : List V} {a b : V} (hp : IsPathFrom G p a b) (hodd : Odd (pathLength p))
    (h5 : 5 ≤ pathLength p) {X : Set V} (hX : AnticonnectedSet G X)
    (hpX : ∀ w ∈ interior p, ¬ VertexComplete G w X)
    (ha : VertexComplete G a X) (hb : VertexComplete G b X) :
    ∃ x ∈ X, ∃ y ∈ X, IsLeapForPath G p x y :=
  ((leap_or_short_antipath_of_odd_path hG hp hodd (by omega) hX hpX ha hb).resolve_right
    fun h => by have := h.pathLength_eq; omega).2

end PaperLib.PerfectGraph
