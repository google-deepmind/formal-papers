/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.NonadjacentEnds.NoReflection
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.NonadjacentEnds.SeparatedNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.NonadjacentEnds.ShorterHole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.NonadjacentEnds.WheelParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.ParityTools
import Mathlib.Tactic.TypeStar

/-!
# The last neighbour of `x₂`

Let `pᵢ` be the last neighbour of `x₂` in the interior of `P`. This file handles the parity steps
around `pᵢ`. When `x₂` is not `Y₀`-complete, `i = n`, `pₙ` is `Y₀`-complete and `y` is adjacent to
`x₂`. When `x₂` is `Y₀`-complete, `y` is adjacent to `pᵢ`.

## Main results

* `last_neighbour_eq_last_of_wheel_case`: the case where `x₂` is not `Y₀`-complete
* `adj_last_neighbour_of_complete_case`: the case where `x₂` is `Y₀`-complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Deduces that `i = P.length - 2`, `P[i]` is `Y \ {y}`-complete, and `y` is adjacent to `x 2`
from the contact disjunction `G.Adj y (x 2) ∨ G.Adj y (P[P.length - 2])`. -/
private theorem noncomplete_short_cut_of_contact [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {y : V} (hyY : y ∈ Y)
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPI : ∀ w ∈ interior P, w ∈ wheelSystemA G z A₀ x 1)
    (hP5 : 5 ≤ P.length) (hW : IsWheel G (z :: P) (Y \ {y}))
    (hx2nc : ¬ VertexComplete G (x 2) (Y \ {y}))
    (hx20 : ¬ G.Adj (x 2) (x 0))
    (hzY : VertexComplete G z Y)
    (hno : ∀ k (hk : k + 1 < P.length), ¬ EdgeComplete G Y (P[k]'(by omega)) (P[k+1]'hk))
    {i : ℕ} (hi : 0 < i) (hin : i + 1 < P.length)
    (hxI : G.Adj (x 2) (P[i]'(by omega)))
    (hlast : ∀ k (hk : k < P.length), i ≤ k → (G.Adj (x 2) (P[k]'hk) ↔ k = i))
    (hycontact : G.Adj y (x 2) ∨ G.Adj y (P[P.length - 2]'(by omega))) :
    i = P.length - 2 ∧ VertexComplete G (P[i]'(by omega)) (Y \ {y}) ∧ G.Adj y (x 2) := by
  classical
  have := Fintype.ofFinite V
  have ⟨_, _, _, hYx1, _, _⟩ := hHyp
  obtain ⟨k, hk, hik, hkc⟩ := exists_complete_after_last_neighbour hG hws hHyp
    hP hPI hP5 hW hx2nc hzY hi hin hxI hlast
  have hiend : i = P.length - 2 := last_neighbour_eq_last_of_complete hG hws hHyp hyY hP hPI
    hP5 hx20 hzY hno hi hin hxI hlast hycontact hk hik hkc
  have hkc' : VertexComplete G (P[P.length - 2]'(by omega)) (Y \ {y}) := by
    rw [getElem_idx_congr (l := P) (by omega : P.length - 2 = k) (by omega) (by omega)]
    exact hkc
  have hpi : VertexComplete G (P[i]'(by omega)) (Y \ {y}) := by
    rw [getElem_idx_congr (l := P) hiend (by omega) (by omega)]
    exact hkc'
  refine ⟨hiend, hpi, ?_⟩
  rcases hycontact with h | h
  · exact h
  · exfalso
    refine hno (P.length - 2) (by omega) ⟨path_adj_succ hP.1 (by omega), ?_, ?_⟩
    · intro w hw
      by_cases hwy : w = y
      · subst hwy; exact h.symm
      · exact hkc' w ⟨hw, hwy⟩
    · rw [getElem_idx_congr (l := P)
        (by omega : P.length - 2 + 1 = P.length - 1) (by omega) (by omega),
        getElem_last_of_getLast? hP.2.2 (by omega)]
      exact hYx1

omit [DecidableEq V] [Fintype V] in
/-- In the setting of the height-two theorem, let `y ∈ Y`, and let `P = x₀-p₁-⋯-pₙ-x₁` be a path
with interior in `A₁` and at least five vertices. Suppose `z-P` is the rim of a wheel with hub `Y₀`,
`x₂` is not `Y₀`-complete and is adjacent to neither `x₀` nor `x₁`, `z` is `Y`-complete, `P` has no
`Y`-complete edge, and `y` has a neighbour in the interior of `P`. Let `pᵢ` be the last neighbour of
`x₂` on `P`. Then `pᵢ = pₙ`, `pₙ` is `Y₀`-complete, and `y` is adjacent to `x₂`. -/
theorem last_neighbour_eq_last_of_wheel_case [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {y : V} (hyY : y ∈ Y)
    (hyz : G.Adj y z) {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPI : ∀ w ∈ interior P, w ∈ wheelSystemA G z A₀ x 1)
    (hP5 : 5 ≤ P.length) (hW : IsWheel G (z :: P) (Y \ {y}))
    (hx2nc : ¬ VertexComplete G (x 2) (Y \ {y}))
    (hx20 : ¬ G.Adj (x 2) (x 0)) (hx21 : ¬ G.Adj (x 2) (x 1))
    (hzY : VertexComplete G z Y)
    (hno : ∀ k (hk : k + 1 < P.length), ¬ EdgeComplete G Y (P[k]'(by omega)) (P[k+1]'hk))
    (hyI : ∃ w ∈ interior P, G.Adj y w)
    {i : ℕ} (hi : 0 < i) (hin : i + 1 < P.length)
    (hxI : G.Adj (x 2) (P[i]'(by omega)))
    (hlast : ∀ k (hk : k < P.length), i ≤ k → (G.Adj (x 2) (P[k]'hk) ↔ k = i)) :
    i = P.length - 2 ∧ VertexComplete G (P[i]'(by omega)) (Y \ {y}) ∧ G.Adj y (x 2) := by
  classical
  have := Fintype.ofFinite V
  have hycontact := adj_third_term_or_last hG hws hHyp hyY hyz hP hP5 hPI hx21
    ⟨⟨_, getElem_mem_interior hP.1 (by omega) hi hin, hxI⟩, hyI⟩
  exact noncomplete_short_cut_of_contact hG hws hHyp hyY hP hPI hP5 hW hx2nc
    hx20 hzY hno hi hin hxI hlast hycontact

omit [DecidableEq V] [Fintype V] in
/-- In the setting of the height-two theorem, let `y ∈ Y`, and let `P = x₀-p₁-⋯-pₙ-x₁` be a path
with interior in `A₁` and at least five vertices. Suppose `x₂` is `Y₀`-complete and adjacent to none
of `y`, `x₀` and `x₁`, and `y` has a neighbour in the interior of `P`. Assume the conclusions of the
step on complete rim vertices. Let `pᵢ` be the last neighbour of `x₂` on `P`. Then `y` is adjacent
to `pᵢ`. -/
theorem adj_last_neighbour_of_complete_case [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {y : V} (hyY : y ∈ Y)
    (hyz : G.Adj y z) (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPI : ∀ w ∈ interior P, w ∈ wheelSystemA G z A₀ x 1)
    (hP5 : 5 ≤ P.length)
    (hx2c : VertexComplete G (x 2) (Y \ {y})) (hx2y : ¬ G.Adj (x 2) y)
    (hx20 : ¬ G.Adj (x 2) (x 0)) (hx21 : ¬ G.Adj (x 2) (x 1))
    (hno : VertexComplete G z Y → ∀ k (hk : k + 1 < P.length),
      ¬ EdgeComplete G Y (P[k]'(by omega)) (P[k+1]'hk))
    (hyI : ∃ w ∈ interior P, G.Adj y w)
    {i : ℕ} (hi : 0 < i) (hin : i + 1 < P.length)
    (hxI : G.Adj (x 2) (P[i]'(by omega)))
    (hlast : ∀ k (hk : k < P.length), i ≤ k → (G.Adj (x 2) (P[k]'hk) ↔ k = i)) :
    G.Adj y (P[i]'(by omega)) := by
  have := Fintype.ofFinite V
  classical
  have hlastY : G.Adj y (P[P.length - 2]'(by omega)) := by
    rcases adj_third_term_or_last hG hws hHyp hyY hyz hP hP5 hPI hx21
      ⟨⟨_, getElem_mem_interior hP.1 (by omega) hi hin, hxI⟩, hyI⟩ with h | h
    · exact (hx2y h.symm).elim
    · exact h
  have hex : ∃ j : ℕ, ∃ hj : j + 1 < P.length, i ≤ j ∧ G.Adj y (P[j]'(by omega)) :=
    ⟨P.length - 2, by omega, by omega, hlastY⟩
  obtain ⟨hj, hij, hyj⟩ := Nat.find_spec hex
  by_cases hji : Nat.find hex = i
  · simpa only [hji] using hyj
  · have hmin : ∀ k (hk : k < P.length), i ≤ k → k < Nat.find hex → ¬ G.Adj y (P[k]'hk) := by
      intro k hk hik hkj hyk
      exact Nat.find_min hex hkj ⟨by omega, hik, hyk⟩
    exact (false_of_separated_neighbour hG hws hHyp hyY hyz hY0 hP hPI hP5 hx2c hx2y
      hx20 hx21 hno hyI hi hin hxI hlast hj (by omega) hyj hmin).elim

end PaperLib.PerfectGraph
