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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.BalancedOfVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompletePair.PathsOrAntipaths
import Mathlib.Tactic.TypeStar

/-!
# Parity of paths for two sets complete to each other

Let `X` and `Y` be anticonnected sets that are complete to each other. This file has two facts about
the parity of a path that are used many times for pseudowheels.

In the first one, the ends of an odd path are `X`-complete and its internal vertices are not. In the
class `F₅` the path has length three, and an odd antipath through `X` joins its two internal
vertices. If these are not `Y`-complete either, then an antipath through `Y` joins them too, and it
is odd as well, because the two antipaths form an antihole. So no vertex that is complete to `X` or
to `Y` misses both internal vertices.

In the second one, one end of a path is the only `X`-complete vertex and the other end is the only
`Y`-complete vertex. If some `X`-complete vertex and some `Y`-complete vertex have no neighbours on
the path, apart from the end that is complete to the same set, then the path is odd.

## Main results

* `length_three_of_odd_path_of_complete_pair`: an odd path with `X`-complete ends
* `odd_pathLength_of_complete_pair`: a path with an `X`-complete and a `Y`-complete end

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Finite V] {G : SimpleGraph V} {X Y : Set V} {p : List V} {a b : V}

/-- Let `G` be in `F₅`, and let `X` and `Y` be anticonnected and complete to each other. Let `p` be
an odd path of length at least two whose ends are `X`-complete and whose internal vertices are
neither `X`-complete nor `Y`-complete. Then `p` has length three, and every vertex that is
`X`-complete or `Y`-complete is adjacent to an internal vertex of `p`. -/
theorem length_three_of_odd_path_of_complete_pair (hG : InF5 G) (hX : AnticonnectedSet G X)
    (hY : AnticonnectedSet G Y) (hXY : G.IsCompleteBetween X Y) (hp : IsPathFrom G p a b)
    (hodd : Odd (pathLength p)) (h2 : 2 ≤ pathLength p) (ha : VertexComplete G a X)
    (hb : VertexComplete G b X)
    (hint : ∀ w ∈ interior p, ¬ VertexComplete G w X ∧ ¬ VertexComplete G w Y) :
    pathLength p = 3 ∧
      ∀ z, VertexComplete G z X ∨ VertexComplete G z Y → ∃ w ∈ interior p, G.Adj z w := by
  obtain ⟨c, d, rfl, Q, hQ, hQodd, hQX⟩ :=
    exists_odd_antipath_of_odd_path hG hp hodd h2 hX (fun w hw => (hint w hw).1) ha hb
  have hcd : G.Adj c d := hp.isPathList.adj_of_interior_eq_pair rfl
  obtain ⟨hcX, hcY⟩ := hint c (by simp [interior])
  obtain ⟨hdX, hdY⟩ := hint d (by simp [interior])
  refine ⟨rfl, fun z hz => ?_⟩
  by_contra! hno
  have hzcd : ¬ G.Adj z c ∧ ¬ G.Adj z d := ⟨hno c (by simp [interior]), hno d (by simp [interior])⟩
  rcases hz with hz | hz
  · exact Nat.not_even_iff_odd.mpr hQodd (even_pathLength_of_witness hG.isBerge hcd hz hzcd.1
      hzcd.2 hQ hQX)
  · obtain ⟨R, hR, hRY⟩ := hY.exists_antipath_interior_in hcY hdY
    have hsum := even_add_pathLength_of_two_antipaths hG.isBerge hXY hcd hR hRY hQ hQX
    have hReven := even_pathLength_of_witness hG.isBerge hcd hz hzcd.1 hzcd.2 hR hRY
    exact Nat.not_even_iff_odd.mpr hQodd ((Nat.even_add.mp hsum).mp hReven)

/-- Let `G` be Berge, and let `X` and `Y` be anticonnected and complete to each other. Let `p` be a
path from `a` to `b ≠ a` whose only `X`-complete vertex is `a` and whose only `Y`-complete vertex is
`b`. Suppose some `X`-complete vertex is not adjacent to any vertex of `p` except possibly `a`, and
some `Y`-complete vertex is not adjacent to any vertex of `p` except possibly `b`. Then `p` has odd
length. -/
theorem odd_pathLength_of_complete_pair (hG : IsBerge G) (hX : AnticonnectedSet G X)
    (hY : AnticonnectedSet G Y) (hXY : G.IsCompleteBetween X Y) (hp : IsPathFrom G p a b)
    (hab : a ≠ b) (hpX : ∀ u ∈ p, VertexComplete G u X ↔ u = a)
    (hpY : ∀ u ∈ p, VertexComplete G u Y ↔ u = b) {w z : V} (hw : VertexComplete G w X)
    (hwp : ∀ u ∈ p, u ≠ a → ¬ G.Adj w u) (hz : VertexComplete G z Y)
    (hzp : ∀ u ∈ p, u ≠ b → ¬ G.Adj z u) : Odd (pathLength p) := by
  by_contra heven
  rcases (paths_or_antipaths_of_complete_pair hG hX hY hXY hp (Nat.not_odd_iff_even.mp heven)
    (hp.one_le_pathLength_of_ends_ne hab) hpX hpY).2 with h | h
  · exact h (balanced_of_complete_anticomplete_vertex G hG _ X w
      hw fun u hu => hwp u hu.1 hu.2)
  · exact h (balanced_of_complete_anticomplete_vertex G hG _ Y z
      hz fun u hu => hzp u hu.1 hu.2)

end PaperLib.PerfectGraph
