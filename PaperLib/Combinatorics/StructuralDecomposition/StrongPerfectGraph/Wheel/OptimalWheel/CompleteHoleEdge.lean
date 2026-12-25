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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.HatOrLeap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleReflection
import Mathlib.Tactic.TypeStar

/-!
# A hole with one complete edge

Let `H` be a hole of length at least six, and let `X` be an anticonnected set such that exactly two
vertices `u, v` of `H` are `X`-complete, and they are adjacent. By the theorem of Roussel and Rubio
for holes, `X` contains a hat or a leap for `H` at the edge `uv`. This file gives a condition under
which both are impossible. It is used twice in the study of optimal wheels.

## Main results

* `false_of_complete_hole_edge`: conditions that exclude a hat and a leap

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `G` be in `F₇`, and let `X` and `X'` be anticonnected sets that are complete to each other.
There is no hole `H` of length at least six off `X` with the following properties. The adjacent
vertices `u` and `v` of `H` are `X`-complete, and no other vertex of `H` is complete to `X` or to
`X'`. In some connected set `B` that contains neither `u` nor `v`, the vertex `u` has a unique
neighbour `u'`, the vertex `v` has a unique neighbour `v'`, and every vertex of `X` has a neighbour.
The vertices `u'` and `v'` are distinct nonadjacent vertices of `H` other than `u` and `v`.

Indeed, a leap in `X` would be `X'`-complete, which is impossible in `F₅`. If `h` in `X` is a hat,
then `B` catches the triangle `u, v, h`. But `u'` and `v'` are not adjacent to `h` or to each other,
so no vertex of `B` has two neighbours in the triangle, and `B` contains no reflection of it. -/
theorem false_of_complete_hole_edge {V : Type*} [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {H : List V} (hH : IsHoleList G H) (h6 : 6 ≤ H.length) {X X' : Set V}
    (hX : AnticonnectedSet G X) (hX' : AnticonnectedSet G X') (hXX' : G.IsCompleteBetween X X')
    (hHX : ∀ w ∈ H, w ∉ X) {u v u' v' : V} (hu : u ∈ H) (hv : v ∈ H) (huv : G.Adj u v)
    (huX : VertexComplete G u X) (hvX : VertexComplete G v X)
    (hother : ∀ w ∈ H, w ≠ u → w ≠ v → ¬ VertexComplete G w X ∧ ¬ VertexComplete G w X')
    {B : Set V} (hB : ConnectedSet G B) (hXB : ∀ x ∈ X, ∃ b ∈ B, G.Adj x b)
    (huB : ∀ b ∈ B, G.Adj u b ↔ b = u') (hvB : ∀ b ∈ B, G.Adj v b ↔ b = v')
    (hu' : u' ∈ B ∧ u' ∈ H ∧ u' ≠ v) (hv' : v' ∈ B ∧ v' ∈ H ∧ v' ≠ u)
    (hne : u' ≠ v') (hnadj : ¬ G.Adj u' v') : False := by
  have huu' := (huB u' hu'.1).mpr rfl
  have hvv' := (hvB v' hv'.1).mpr rfl
  rcases hat_or_leap_of_complete_edge G hG.isBerge X hX H hH hHX (by omega) u v hu hv huv huX hvX
    (fun w hw hwX => by by_contra! h; exact (hother w hw h.1 h.2).1 hwX) with
    ⟨x, hxX, -, -, -, -, hxu, hxv, hxH⟩ | ⟨a, ha, b, hb, hleap⟩
  · have hxu' : ¬ G.Adj x u' := hxH u' hu'.2.1 huu'.ne' hu'.2.2
    have hxv' : ¬ G.Adj x v' := hxH v' hv'.2.1 hv'.2.2 hvv'.ne'
    have hcatch : Catches G B {u, v, x} := by
      refine ⟨isTriangle_of_adj huv hxu.symm hxv.symm, hB, Set.disjoint_right.mpr ?_, ?_⟩
      · rintro w (rfl | rfl | rfl) hwB
        · exact hv'.2.2 ((hvB w hwB).mp huv.symm).symm
        · exact hu'.2.2 ((huB w hwB).mp huv).symm
        · exact hHX u' hu'.2.1 ((huB w hwB).mp hxu.symm ▸ hxX)
      · rintro w (rfl | rfl | rfl)
        exacts [⟨u', hu'.1, huu'⟩, ⟨v', hv'.1, hvv'⟩, hXB w hxX]
    rcases reflection_or_two_neighbours_of_catches hG hcatch with
      ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, href⟩ | ⟨b, hb, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact hnadj ((huB b₁ hb₁).mp href.adj₁ ▸ (hvB b₂ hb₂).mp href.adj₂ ▸ href.reflection_adj₁₂)
    · exact hne (((huB b hb).mp h1).symm.trans ((hvB b hb).mp h2))
    · exact hxu' ((huB b hb).mp h1 ▸ h2)
    · exact hxv' ((hvB b hb).mp h1 ▸ h2)
  · exact not_isLeapForHole_of_complete hG.toInF5 h6 hX' (fun w hw hwu hwv =>
      (hother w hw hwu hwv).2) (hXX' ha) (hXX' hb) hleap

end PaperLib.PerfectGraph
