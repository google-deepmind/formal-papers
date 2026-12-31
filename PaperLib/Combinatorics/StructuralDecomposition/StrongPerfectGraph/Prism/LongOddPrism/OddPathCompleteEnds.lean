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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.HoleLeap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.LeapPrism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddPathLeap
import Mathlib.Tactic.TypeStar

/-!
# Odd paths with complete ends

For graphs in the class `F₅`, the Roussel–Rubio lemma has a stronger form. If an odd path has both
ends complete to an anticonnected set `X`, then some edge of the path is complete to `X`, or the
path has length three with an odd antipath through `X` joining its internal vertices. So
an odd path of length at least five has an `X`-complete internal vertex. The two vertices of a leap
for a hole are the ends of such a path, and this rules out some leaps.

## Main results

* `complete_edge_or_short_of_odd_path`: a complete edge or the short case
* `exists_odd_antipath_of_odd_path`: the short case when no internal vertex is `X`-complete
* `even_pathLength_of_complete_ends`: the length is even when it is at least four and no internal
  vertex is `X`-complete
* `exists_vertexComplete_interior_of_odd_path`: a complete internal vertex when the length is at
  least five
* `not_isLeapForHole_of_complete`: no leap for a hole with `X`-complete vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 13.6)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₅`, let `p` be an induced path of odd length from `a` to `b`, and let `X` be an
anticonnected set such that `a` and `b` are `X`-complete. Then some edge of `p` is `X`-complete, or
`p` has just four vertices `a-c-d-b`, and there is an antipath of odd length from `c` to `d` with
interior in `X`. This is statement 13.6 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem complete_edge_or_short_of_odd_path [Finite V] {G : SimpleGraph V} (hG : InF5 G)
    {p : List V} {a b : V} (hp : IsPathFrom G p a b) (hodd : Odd (pathLength p)) {X : Set V}
    (hX : AnticonnectedSet G X) (ha : VertexComplete G a X) (hb : VertexComplete G b X) :
    (∃ u ∈ p, ∃ v ∈ p, EdgeComplete G X u v) ∨
    ∃ c d : V, p = [a, c, d, b] ∧ ∃ q : List V, IsAntipathFrom G q c d ∧ Odd (pathLength q) ∧
      ∀ u ∈ interior q, u ∈ X := by
  rcases completeEdge_or_leap_or_short_antipath G hG.isBerge X hX p a b hp hodd ha hb with
    h1 | ⟨h5, _, -, _, -, hleap⟩ | ⟨h3, c, d, hcd, hq⟩
  · exact Or.inl h1
  · exact (hG.not_isLongPrism (hleap.exists_isLongPrism (by omega))).elim
  · exact Or.inr ⟨c, d, (hp.eq_cons_interior_append
      (hp.ends_ne (by omega))).trans (by simp [hcd]), hq⟩

/-- Let `G` be in `F₅`, let `p` be an induced path of odd length at least three from `a` to `b`, and
let `X` be anticonnected. Suppose `a` and `b` are `X`-complete, and no internal vertex of `p` is
`X`-complete. Then `p` has just four vertices `a-c-d-b`, and there is an antipath of odd length from
`c` to `d` with interior in `X`. -/
theorem exists_odd_antipath_of_odd_path [Finite V] {G : SimpleGraph V} (hG : InF5 G)
    {p : List V} {a b : V} (hp : IsPathFrom G p a b) (hodd : Odd (pathLength p))
    (h2 : 2 ≤ pathLength p) {X : Set V} (hX : AnticonnectedSet G X)
    (hpX : ∀ w ∈ interior p, ¬ VertexComplete G w X)
    (ha : VertexComplete G a X) (hb : VertexComplete G b X) :
    ∃ c d : V, p = [a, c, d, b] ∧ ∃ q : List V, IsAntipathFrom G q c d ∧ Odd (pathLength q) ∧
      ∀ u ∈ interior q, u ∈ X :=
  (complete_edge_or_short_of_odd_path hG hp hodd hX ha hb).resolve_left
    (hp.no_completeEdge_of_interior (hp.not_adj_of_two_le_pathLength h2) hpX)

/-- Let `G` be in `F₅`, let `p` be an induced path of length at least four from `a` to `b`, and let
`X` be anticonnected. Suppose `a` and `b` are `X`-complete, and no internal vertex of `p` is
`X`-complete. Then `p` has even length. -/
theorem even_pathLength_of_complete_ends [Finite V] {G : SimpleGraph V} (hG : InF5 G)
    {p : List V} {a b : V} (hp : IsPathFrom G p a b) (h4 : 4 ≤ pathLength p) {X : Set V}
    (hX : AnticonnectedSet G X) (hpX : ∀ w ∈ interior p, ¬ VertexComplete G w X)
    (ha : VertexComplete G a X) (hb : VertexComplete G b X) : Even (pathLength p) := by
  by_contra hodd
  obtain ⟨c, d, hcd, -⟩ := exists_odd_antipath_of_odd_path hG hp (Nat.not_even_iff_odd.mp hodd)
    (by omega) hX hpX ha hb
  simp [hcd, pathLength] at h4

/-- Let `G` be in `F₅`, let `p` be an induced path of odd length at least five from `a` to `b`, and
let `X` be an anticonnected set. If `a` and `b` are `X`-complete, then some internal vertex of `p`
is `X`-complete. -/
theorem exists_vertexComplete_interior_of_odd_path [Finite V] {G : SimpleGraph V} (hG : InF5 G)
    {p : List V} {a b : V} (hp : IsPathFrom G p a b) (hodd : Odd (pathLength p))
    (h5 : 5 ≤ pathLength p) {X : Set V} (hX : AnticonnectedSet G X)
    (ha : VertexComplete G a X) (hb : VertexComplete G b X) :
    ∃ w ∈ interior p, VertexComplete G w X := by
  by_contra! hno
  exact Nat.not_even_iff_odd.mpr hodd
    (even_pathLength_of_complete_ends hG hp (by omega) hX hno ha hb)

/-- Let `G` be in `F₅`, let `X` be anticonnected, and let `D` be a hole of length at least six with
an edge `uv`, such that no other vertex of `D` is `X`-complete. Then no two `X`-complete vertices
form a leap for `D` at this edge. -/
theorem not_isLeapForHole_of_complete [Finite V] {G : SimpleGraph V} (hG : InF5 G) {D : List V}
    (hD6 : 6 ≤ D.length) {X : Set V} (hX : AnticonnectedSet G X) {u v a b : V}
    (hDX : ∀ w ∈ D, w ≠ u → w ≠ v → ¬ VertexComplete G w X)
    (ha : VertexComplete G a X) (hb : VertexComplete G b X) :
    ¬ (IsLeapForHole G D u v a b ∨ IsLeapForHole G D v u a b) := by
  have key : ∀ {s t : V}, (∀ w ∈ D, w ≠ s → w ≠ t → ¬ VertexComplete G w X) →
      ¬ IsLeapForHole G D s t a b := by
    intro s t hst hleap
    obtain ⟨M, hM, hlen, hmem⟩ := hleap.exists_path
    have hMlen : pathLength (a :: (M ++ [b])) = M.length + 1 := pathLength_cons_append_singleton ..
    have hodd : Odd (pathLength (a :: (M ++ [b]))) := by
      have heven := hG.isBerge.even_of_isHoleList hleap.isHoleList
      rw [Nat.even_iff] at heven
      rw [hMlen, Nat.odd_iff]
      omega
    obtain ⟨w, hw, hwX⟩ := exists_vertexComplete_interior_of_odd_path hG hM hodd (by omega) hX ha hb
    rw [interior_cons_append_singleton] at hw
    obtain ⟨hwD, hws, hwt⟩ := (hmem w).mp hw
    exact hst w hwD hws hwt hwX
  exact fun h => h.elim (key hDX) (key fun w hw hwv hwu => hDX w hw hwu hwv)

end PaperLib.PerfectGraph
