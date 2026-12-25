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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompletePair.PathsOrAntipaths
import Mathlib.Tactic.TypeStar

/-!
# Even paths with complete ends

For graphs in the class `F₅`, let `X` and `Y` be disjoint nonempty anticonnected sets complete to
each other, and let an even path have its first vertex as the only `X`-complete vertex and its last
vertex as the only `Y`-complete vertex. Then the path has length two, and there are two antipaths
through `X` and `Y`, exactly one of which is odd.

## Main results

* `length_two_and_antipaths_of_even_path`: the path has length two with two antipaths
* `length_two_of_even_antipath`: the first part of this for antipaths

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 13.7)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {X Y : Set V} {p : List V} {p₁ pn : V}

/-- Let `G` be in `F₅`, let `Y` be anticonnected and complete to `X`, and let `p` be a path of even
length at least four from `p₁` to `pn`. Suppose `p₁` is `X`-complete and `pn` is the only
`Y`-complete vertex of `p`. Then for `x₁` and `x₂` in `X`, replacing `p₁` by `x₁` and adding `x₂` at
the end does not give a path. Such a path would have odd length and ends complete to `Y ∪ {p₁}`, so
`pn` would be adjacent to `p₁`. -/
private theorem not_isPathList_cons_tail_concat (hG : InF5 G) (hYa : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y) (hp : IsPathFrom G p p₁ pn) (heven : Even (pathLength p))
    (h4 : 4 ≤ pathLength p) (hp₁X : VertexComplete G p₁ X)
    (hYuniq : ∀ u ∈ p, (VertexComplete G u Y ↔ u = pn)) {x₁ x₂ : V} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) :
    ¬ IsPathList G (x₁ :: (p.tail ++ [x₂])) := by
  intro hP
  have hlen := hp.isPathList.length_eq_pathLength_add_one
  have hlen' : pathLength (x₁ :: (p.tail ++ [x₂])) = p.length := by
    rw [pathLength_cons_append_singleton, List.length_tail]; omega
  have hp₁Y : ¬ VertexComplete G p₁ Y := fun h =>
    hp.ends_ne (by omega) ((hYuniq p₁ hp.ends_mem.1).mp h)
  have hcx : ∀ x ∈ X, VertexComplete G x (Y ∪ {p₁}) := fun x hx =>
    vertexComplete_union_singleton.mpr ⟨fun y hy => hcompl hx hy, (hp₁X x hx).symm⟩
  obtain ⟨w, hw, hwY⟩ := exists_vertexComplete_interior_of_odd_path hG
    ⟨hP, rfl, List.getLast?_concat (l := x₁ :: p.tail)⟩ (by rw [hlen', hlen]; exact heven.add_one)
    (by omega) (hYa.union_singleton hp₁Y) (hcx x₁ hx₁) (hcx x₂ hx₂)
  rw [interior_cons_append_singleton] at hw
  obtain ⟨hwY, hwp₁⟩ := vertexComplete_union_singleton.mp hwY
  exact hp.not_adj_of_two_le_pathLength (by omega)
    ((hYuniq w (List.mem_of_mem_tail hw)).mp hwY ▸ hwp₁).symm

/-- Let `G` be in `F₅`, let `X, Y` be anticonnected sets complete to each other,
and let `p` be an induced path of even positive length whose only `X`-complete vertex is its first
vertex `p₁` and whose only `Y`-complete vertex is its last vertex `pn`. Then `p = [p₁, c, pn]`,
there is an antipath from `c` to `pn` with interior in `X` and an antipath from `p₁` to `c` with
interior in `Y`, and exactly one of them has odd length. This is statement 13.7 of Chudnovsky,
Robertson, Seymour and Thomas (2006). -/
theorem length_two_and_antipaths_of_even_path (hG : InF5 G) (hXa : AnticonnectedSet G X)
    (hYa : AnticonnectedSet G Y) (hcompl : G.IsCompleteBetween X Y) (hp : IsPathFrom G p p₁ pn)
    (heven : Even (pathLength p)) (hpos : 0 < pathLength p)
    (hXuniq : ∀ u ∈ p, (VertexComplete G u X ↔ u = p₁))
    (hYuniq : ∀ u ∈ p, (VertexComplete G u Y ↔ u = pn)) :
    pathLength p = 2 ∧ ∃ c : V, p = [p₁, c, pn] ∧
      ∃ Q R : List V,
        (IsAntipathFrom G Q c pn ∧ ∀ u ∈ interior Q, u ∈ X) ∧
        (IsAntipathFrom G R p₁ c ∧ ∀ u ∈ interior R, u ∈ Y) ∧
        Xor (Odd (pathLength Q)) (Odd (pathLength R)) := by
  obtain ⟨hp₁, hpn⟩ := hp.ends_mem
  -- The first two of the three outcomes of statement 2.9 are the same after reversing the path.
  rcases (paths_or_antipaths_of_complete_pair hG.isBerge hXa hYa hcompl hp heven hpos hXuniq
      hYuniq).1 with
    ⟨h4, x₁, hx₁, x₂, hx₂, -, hP⟩ | ⟨h4, y₁, hy₁, y₂, hy₂, -, hP⟩ | h
  · exact (not_isPathList_cons_tail_concat hG hYa hcompl hp heven h4 ((hXuniq p₁ hp₁).mpr rfl)
      hYuniq hx₁ hx₂ hP).elim
  · refine (not_isPathList_cons_tail_concat hG hXa hcompl.symm hp.reverse
      (by rwa [pathLength_reverse]) (by rwa [pathLength_reverse]) ((hYuniq pn hpn).mpr rfl)
      (fun u hu => hXuniq u (List.mem_reverse.mp hu)) hy₂ hy₁ ?_).elim
    simpa using hP.reverse
  · exact h

/-- Let `A` and `B` be disjoint connected sets of a graph in `F₅` with no edge between them. Let `Q`
be an antipath of even length from `u` to `v ≠ u`. Suppose `u` is not in `A` and has no neighbour in
`A`, but it has a neighbour in `B`. Suppose `v` is not in `B` and has no neighbour in `B`, but it
has a neighbour in `A`. If every internal vertex of `Q` has a neighbour in both sets, then `Q` has
length two. This is the result on even paths with complete ends in the complement. -/
theorem length_two_of_even_antipath {A B : Set V} {Q : List V} {u v : V} (hG : InF5 G)
    (hA : ConnectedSet G A) (hB : ConnectedSet G B) (hAB : Gᶜ.IsCompleteBetween A B)
    (hQ : IsAntipathFrom G Q u v) (heven : Even (pathLength Q)) (huv : u ≠ v)
    (huA : VertexComplete Gᶜ u A) (hvB : VertexComplete Gᶜ v B) (huB : ∃ b ∈ B, G.Adj u b)
    (hvA : ∃ a ∈ A, G.Adj v a)
    (hint : ∀ w ∈ interior Q, (∃ a ∈ A, G.Adj w a) ∧ ∃ b ∈ B, G.Adj w b) : pathLength Q = 2 := by
  have hno : ∀ {w : V} {S : Set V}, (∃ s ∈ S, G.Adj w s) → ¬ VertexComplete Gᶜ w S :=
    fun ⟨s, hs, hws⟩ h => (h s hs).2 hws
  refine (length_two_and_antipaths_of_even_path hG.compl hA.anticonnectedSet_compl
    hB.anticonnectedSet_compl hAB hQ heven
    (Nat.sub_pos_of_lt (hQ.isPathFrom.two_le_length_of_ends_ne huv))
    (fun w hw => ⟨fun hwA => ?_, fun h => h ▸ huA⟩) fun w hw => ⟨fun hwB => ?_, fun h => h ▸ hvB⟩).1
  · rcases hQ.isPathFrom.eq_or_eq_or_mem_interior hw with rfl | rfl | hw
    exacts [rfl, (hno hvA hwA).elim, (hno (hint w hw).1 hwA).elim]
  · rcases hQ.isPathFrom.eq_or_eq_or_mem_interior hw with rfl | rfl | hw
    exacts [(hno huB hwB).elim, rfl, (hno (hint w hw).2 hwB).elim]

end PaperLib.PerfectGraph
