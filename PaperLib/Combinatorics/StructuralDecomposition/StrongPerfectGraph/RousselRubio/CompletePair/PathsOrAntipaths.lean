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
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompletePair.OddAntiholeCase
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompletePair.OddHoleCase
import Mathlib.Tactic.TypeStar

/-!
# Paths between two complete sets

Let `X` and `Y` be disjoint nonempty anticonnected sets complete to each other, and let `P` be an
even path whose first vertex is its only `X`-complete vertex and whose last vertex is its only
`Y`-complete vertex. Then two nonadjacent vertices of `X` or of `Y` extend part of `P` to a path, or
`P` has length two and there are two antipaths through `X` and `Y`, exactly one of them odd. In each
case one of two pairs is not balanced.

## Main results

* `paths_or_antipaths_of_complete_pair`: the three outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 2.9)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
/-- Let `G` be Berge, let `X` and `Y` be disjoint anticonnected sets complete to each other,
 and let `P = p₁-⋯-pₙ` be a path off `X ∪ Y` of even length, such that `p₁` is the only
`X`-complete vertex of `P` and `pₙ` is the only `Y`-complete vertex of `P`. Then one of the
following holds. `P` has length at least four and there are nonadjacent `x₁, x₂ ∈ X` such that
`x₁-p₂-⋯-pₙ-x₂` is a path. Or `P` has length at least four and there are nonadjacent `y₁, y₂ ∈ Y`
such that `y₁-p₁-⋯-pₙ₋₁-y₂` is a path. Or `P = p₁-c-pₙ` and there are an antipath from `c` to `pₙ`
with interior in `X` and an antipath from `p₁` to `c` with interior in `Y`, exactly one of which is
odd. Moreover `(V(P) \ {p₁}, X)` or `(V(P) \ {pₙ}, Y)` is not balanced. This is statement 2.9 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem paths_or_antipaths_of_complete_pair [Finite V] (G : SimpleGraph V) (hG : IsBerge G) (X Y :
    Set V)
    (hXY : Disjoint X Y)
    (hXa : AnticonnectedSet G X) (hYa : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y)
    (p : List V) (p₁ pn : V) (hp : IsPathList G p) (hpXY : ∀ w ∈ p, w ∉ X ∪ Y)
    (heven : Even (pathLength p)) (hpos : 0 < pathLength p)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pn)
    (hXuniq : ∀ w ∈ p, (VertexComplete G w X ↔ w = p₁))
    (hYuniq : ∀ w ∈ p, (VertexComplete G w Y ↔ w = pn)) :
    ((4 ≤ pathLength p ∧ ∃ x₁ ∈ X, ∃ x₂ ∈ X, ¬ G.Adj x₁ x₂ ∧
        IsPathList G (x₁ :: (p.tail ++ [x₂]))) ∨
      (4 ≤ pathLength p ∧ ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, ¬ G.Adj y₁ y₂ ∧
        IsPathList G (y₁ :: (p.dropLast ++ [y₂]))) ∨
      (pathLength p = 2 ∧ ∃ c : V, p = [p₁, c, pn] ∧
        ∃ Q R : List V,
          (IsAntipathFrom G Q c pn ∧ ∀ w ∈ interior Q, w ∈ X) ∧
          (IsAntipathFrom G R p₁ c ∧ ∀ w ∈ interior R, w ∈ Y) ∧
          Xor (Odd (pathLength Q)) (Odd (pathLength R)))) ∧
    (¬ Balanced G ({w : V | w ∈ p} \ {p₁}) X ∨
      ¬ Balanced G ({w : V | w ∈ p} \ {pn}) Y) := by
  classical
  have hpX : ∀ w ∈ p, w ∉ X := fun w hw hc => hpXY w hw (Or.inl hc)
  have hplen : p.length = pathLength p + 1 := length_eq_pathLength_add_one hp
  -- `Odd (holeLength [a,b,c,d,e])`, used for the `C₅` reindexing below.
  have hodd5 : ∀ a b c d e : V ⊕ Unit, Odd (holeLength [a, b, c, d, e]) := by
    intro a b c d e
    exact ⟨2, rfl⟩
  have hfirst :
      ((4 ≤ pathLength p ∧ ∃ x₁ ∈ X, ∃ x₂ ∈ X, ¬ G.Adj x₁ x₂ ∧
          IsPathList G (x₁ :: (p.tail ++ [x₂]))) ∨
        (4 ≤ pathLength p ∧ ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, ¬ G.Adj y₁ y₂ ∧
          IsPathList G (y₁ :: (p.dropLast ++ [y₂]))) ∨
        (pathLength p = 2 ∧ ∃ c : V, p = [p₁, c, pn] ∧
          ∃ Q R : List V,
            (IsAntipathFrom G Q c pn ∧ ∀ w ∈ interior Q, w ∈ X) ∧
            (IsAntipathFrom G R p₁ c ∧ ∀ w ∈ interior R, w ∈ Y) ∧
            Xor (Odd (pathLength Q)) (Odd (pathLength R)))) := by
    rcases Nat.lt_or_ge (pathLength p) 4 with hlt4 | h4
    · -- `P` is even, positive and shorter than four, so it has length two
      have h2 : pathLength p = 2 := by
        obtain ⟨k, hk⟩ := heven
        omega
      exact Or.inr (Or.inr ⟨h2, antipaths_of_length_two hG hXY hXa hYa hcompl hp hpXY hhead hlast
        hXuniq hYuniq h2⟩)
    · -- `P` has length at least four
      have hn5 : 5 ≤ p.length := by omega
      by_cases hB : IsBerge (completePairAuxGraph G p X pn)
      · -- the auxiliary graph is Berge
        exact Or.inl ⟨h4, exists_path_of_auxGraph_berge hXa hp hpX hn5 hhead hlast hXuniq
            heven hB⟩
      · -- the auxiliary graph is not Berge
        have hB' : ¬ ((∀ c : List (V ⊕ Unit), IsHoleList (completePairAuxGraph G p X pn) c →
              Even (holeLength c)) ∧
            (∀ c : List (V ⊕ Unit), IsHoleList (completePairAuxGraph G p X pn)ᶜ c →
              Even (holeLength c))) :=
          fun h => hB (PaperLib.SimpleGraph.isBerge_iff_forall_isHoleList.mpr h)
        rcases not_and_or.mp hB' with hno | hno
        · -- `G₀` has an odd hole `C`
          obtain ⟨C, hCimp⟩ := not_forall.mp hno
          rw [Classical.not_imp] at hCimp
          obtain ⟨hC, hCne⟩ := hCimp
          have hCodd : Odd (holeLength C) := Nat.not_even_iff_odd.mp hCne
          have hC4 : 4 ≤ holeLength C := hC.four_le_length
          obtain ⟨k, hk⟩ := hCodd
          rcases (by omega : holeLength C = 5 ∨ 7 ≤ holeLength C) with h5 | h7
          · -- an odd hole of length five is also an odd antihole
            exact absurd (false_of_odd_antihole_auxGraph hG hXY hXa hYa hcompl hp hpXY h4
              hhead hlast hXuniq hYuniq
              (isHoleList_compl_of_length_five hC h5)
              (hodd5 _ _ _ _ _)) (fun h => h)
          · -- an odd hole of length at least seven
            exact Or.inr (Or.inl ⟨h4, exists_path_of_odd_hole_auxGraph hG hXY hXa hYa hcompl hp hpXY
              heven h4 hhead hlast hXuniq hYuniq hC ⟨k, hk⟩ h7⟩)
        · -- an odd antihole `D`
          obtain ⟨D, hDimp⟩ := not_forall.mp hno
          rw [Classical.not_imp] at hDimp
          obtain ⟨hD, hDne⟩ := hDimp
          exact absurd (false_of_odd_antihole_auxGraph hG hXY hXa hYa hcompl hp hpXY h4
            hhead hlast hXuniq hYuniq hD (Nat.not_even_iff_odd.mp hDne)) (fun h => h)
  exact ⟨hfirst, not_balanced_of_cases hp hhead hlast heven hpos hfirst⟩

end PaperLib.PerfectGraph
