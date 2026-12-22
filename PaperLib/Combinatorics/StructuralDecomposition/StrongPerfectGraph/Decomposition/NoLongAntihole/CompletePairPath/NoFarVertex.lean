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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.NoLongAntihole.CompletePairPath.CompleteNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.NoLongAntihole.CompletePairPath.MaximalSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.NoLongAntihole.CompletePairPath.MaximalityNonadjacent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.NoLongAntihole.CompletePairPath.NoNeighbourCase
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.NoLongAntihole.CompletePairPath.PathToStart
import Mathlib.Tactic.TypeStar

/-!
# No vertex complete to a pair and far from a path

Let `G` be in `F₁₁` with no balanced skew partition, and let `X, Y` be disjoint, anticonnected and
complete to each other. Let `p₁-⋯-pₙ` with `n ≥ 2` be a path avoiding `X ∪ Y` whose only
`X`-complete vertex is `p₁` and whose only `Y`-complete vertex is `pₙ`. This file shows that no
vertex `z` outside `X ∪ Y` and off the path is complete to `X ∪ Y` and nonadjacent to `p₁` and `pₙ`.
Suppose `z` exists. Replace `X` by a maximal set with the same properties. The result on complete
pairs gives a path `Q` from `z` to `p₁` whose internal vertices are not `X`-complete, and the result
on three complete sets gives a `Y`-complete neighbour `f` of `z` on `Q` or on the path. If `z` has a
neighbour on the path, then `Q` runs along it, so `f = pₙ`, which is false. Otherwise `f` is the
second vertex of `Q`, the maximality of `X` shows that `f` is not adjacent to `p₁`, and the result
on complete vertices next to the start of a path gives a contradiction.

## Main results

* `not_exists_complete_vertex_missing_path_ends`: no such vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 24.5)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
/-- Handles the branch where `z` has no neighbour on `p`, showing the `Y`-complete neighbour `f`
equals `q` and deriving a contradiction via `false_of_yComplete_first_edge`. -/
private theorem false_of_no_adj_path [Finite V] {G : SimpleGraph V} (hG : InF11 G)
    {S Y : Set V} (hS : AnticonnectedSet G S) (hYne : Y.Nonempty) (hSY : Disjoint S Y)
    (hScomp : G.IsCompleteBetween S Y) {p Q : List V} {p₁ z q f : V}
    (hpSY : ∀ w ∈ p, w ∉ S ∪ Y) (hp₁mem : p₁ ∈ p)
    (hSuniq : ∀ w ∈ p, VertexComplete G w S ↔ w = p₁)
    (hzS : z ∉ S) (hzY : z ∉ Y) (hzScomp : VertexComplete G z (S ∪ Y))
    (hSmax : ∀ S' : Set V, S ⊆ S' → AnticonnectedSet G S' → Disjoint S' Y →
      G.IsCompleteBetween S' Y → (∀ w ∈ p, w ∉ S' ∪ Y) →
      (∀ w ∈ p, VertexComplete G w S' ↔ w = p₁) → z ∉ S' →
      VertexComplete G z (S' ∪ Y) → S' = S)
    (hzp₁ : ¬ G.Adj z p₁) (hQ : IsPathFrom G Q z p₁) (hsnd : Q.tail.head? = some q)
    (hQlen : 3 ≤ Q.length) (hzq : G.Adj z q) (hqS : q ∉ S) (hqnotcomp : ¬ VertexComplete G q S)
    (hQint : ∀ v ∈ interior Q, v ∉ S ∧ ¬ VertexComplete G v S)
    (hfF : (f ∈ Q ∧ f ≠ z) ∨ f ∈ p) (hfY : VertexComplete G f Y) (hfz : G.Adj f z)
    (hznone : ∀ w ∈ p, ¬ G.Adj z w) : False := by
  have hfq : f = q := by
    rcases hfF with ⟨hfQmem, _⟩ | hfp
    · obtain ⟨i, hi, hif⟩ := List.mem_iff_getElem.mp hfQmem
      have hQpos : 0 < Q.length := path_length_pos hQ.isPathList
      have hQ0 : Q[0]'hQpos = z := getElem_zero_of_head? hQ.head?_eq hQpos
      have hQ1 : Q[1]'(by omega) = q := by
        have h := hsnd
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [List.length_tail]; omega)] at h
        have h' : Q.tail[0]'(by rw [List.length_tail]; omega) = q := Option.some_inj.mp h
        rw [← h']; simp [List.getElem_tail]
      have hi1 : i = 1 := by
        rcases (hQ.isPathList.adj_iff hi hQpos).mp (by rw [hif, hQ0]; exact hfz) with h | h <;>
          omega
      subst i; exact hif.symm.trans (by simpa using hQ1)
    · exact False.elim (hznone f hfp hfz.symm)
  have hqY : VertexComplete G q Y := hfq ▸ hfY
  have hqp₁ : ¬ G.Adj q p₁ :=
    not_adj_of_maximal_admissible G S Y p p₁ z q hS hSY hScomp hpSY hp₁mem
      hSuniq hzS hzScomp hSmax hznone hzq hqS hqnotcomp hqY
  have hQoutside : ∀ w ∈ Q, w ∉ S := fun w hwQ => by
    by_cases hwz : w = z
    · simpa [hwz] using hzS
    by_cases hwp₁ : w = p₁
    · subst w; exact fun h => hpSY p₁ hp₁mem (Or.inl h)
    · exact (hQint w ((mem_interior_iff_of_pathFrom hQ).mpr ⟨hwQ, hwz, hwp₁⟩)).1
  exact false_of_yComplete_first_edge G hG S Y hS hYne hSY hScomp Q z p₁ q hQ hsnd hQoutside
    (fun s hs => hzScomp s (Or.inl hs)) ((hSuniq p₁ hp₁mem).mpr rfl) (fun w hw => (hQint w hw).2)
    hzY (fun h => hpSY p₁ hp₁mem (Or.inr h)) (fun y hy => hzScomp y (Or.inr hy)) hqY hzp₁ hqp₁

/-- Let `G` be in `F₁₁` with no balanced skew partition, and let `X, Y` be disjoint, anticonnected
and complete to each other. Let `p₁-⋯-pₙ` with `n ≥ 2` be a path avoiding `X ∪ Y`, whose only
`X`-complete vertex is `p₁` and whose only `Y`-complete vertex is `pₙ`. Then no vertex outside `X ∪
Y` and off the path is complete to `X ∪ Y` and nonadjacent to both `p₁` and `pₙ`. This is statement
24.5 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem not_exists_complete_vertex_missing_path_ends [Finite V] (G : SimpleGraph V) (hG : InF11 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (X Y : Set V) (hXY : Disjoint X Y)
    (hX : AnticonnectedSet G X) (hY : AnticonnectedSet G Y)
    (hcomp : G.IsCompleteBetween X Y)
    (p : List V) (p₁ pₙ : V)
    (hp : IsPathList G p) (hpXY : ∀ w ∈ p, w ∉ X ∪ Y) (hn : 2 ≤ p.length)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pₙ)
    (hXuniq : ∀ w ∈ p, (VertexComplete G w X ↔ w = p₁))
    (hYuniq : ∀ w ∈ p, (VertexComplete G w Y ↔ w = pₙ)) :
    ¬ ∃ z : V, z ∉ X ∧ z ∉ Y ∧ z ∉ p ∧ VertexComplete G z (X ∪ Y) ∧
        ¬ G.Adj z p₁ ∧ ¬ G.Adj z pₙ := by
  classical
  rintro ⟨z, hzX, hzY, hzp, hzcomp, hzp₁, hzpₙ⟩
  have hp₁mem : p₁ ∈ p := List.mem_of_mem_head? hhead
  have hpₙmem : pₙ ∈ p := List.mem_of_mem_getLast? hlast
  have hpos : 0 < p.length := by omega
  have hp₁pₙ : p₁ ≠ pₙ := fun heq =>
    path_ne_of_ne_index hp hpos (show p.length - 1 < p.length by omega) (by omega)
      (by rw [getElem_zero_of_head? hhead hpos, getElem_last_of_getLast? hlast hpos, heq])
  have hYne : Y.Nonempty := by
    by_contra hne
    exact hp₁pₙ ((hYuniq p₁ hp₁mem).mp fun y hy => (hne ⟨y, hy⟩).elim)
  obtain ⟨S, hS, hSY, hScomp, hpSY, hSuniq, hzS, hzScomp, hSmax⟩ :=
    exists_maximal_admissible_set G X Y p p₁ z hX hXY hcomp hpXY hXuniq hzX hzcomp
  have hSne : S.Nonempty := by
    by_contra hne
    exact hp₁pₙ ((hSuniq pₙ hpₙmem).mp fun s hs => (hne ⟨s, hs⟩).elim).symm
  obtain ⟨Q, q, hQ, hsnd, hQlen, hqint, hzq, hqS, hqnotcomp, hQint, hQcontain⟩ :=
    exists_path_from_complete_vertex_to_head G hG.inF10.inF9.inF8.inF7.inF6 hbsp S hSne p p₁ pₙ z
      hp hn (fun w hw hwS => hpSY w hw (Or.inl hwS)) hhead hlast hSuniq hzp
      (fun s hs => hzScomp s (Or.inl hs)) hzp₁
  obtain ⟨f, hfF, hfY, hfz⟩ := exists_yComplete_neighbour G hG S Y hSY hSne hYne hS hY hScomp
    p p₁ pₙ hp hn hhead hlast hpSY hSuniq hYuniq z hzS hzY hzp hzScomp hzp₁ Q q
    hQ hqint hzq hQint
  by_cases hsees : ∃ w ∈ p, G.Adj z w
  · have hfpmem : f ∈ p := by
      rcases hfF with ⟨hfQmem, hfne⟩ | hfp
      · exact (hQcontain hsees f hfQmem).resolve_left hfne
      · exact hfp
    exact hzpₙ ((hYuniq f hfpmem).mp hfY ▸ hfz.symm)
  · exact false_of_no_adj_path hG hS hYne hSY hScomp hpSY hp₁mem hSuniq hzS hzY hzScomp hSmax
      hzp₁ hQ hsnd hQlen hzq hqS hqnotcomp hQint hfF hfY hfz (fun w hw hadj => hsees ⟨w, hw, hadj⟩)

end PaperLib.PerfectGraph
