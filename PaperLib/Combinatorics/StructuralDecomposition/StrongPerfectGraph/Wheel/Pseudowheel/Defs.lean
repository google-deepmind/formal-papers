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
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar

/-!
# Pseudowheels

A pseudowheel is a triple `(X, Y, P)`, where `X` and `Y` are disjoint, nonempty, anticonnected and
complete to each other, and `P` is a path with at least five vertices avoiding `X ∪ Y`. The
`X`-complete vertices of `P` are exactly its ends `p₁` and `pₙ`. The end `p₁` and at least one other
vertex of `P` are `Y`-complete, while the second vertex and the last vertex are not. A pseudowheel
is optimal if no pseudowheel has fewer `Y`-complete vertices on its path and `Y` cannot be enlarged.
This file defines pseudowheels and optimal pseudowheels.

Many facts only use the clauses that do not mention `Y`-complete vertices. These clauses form the
structure `IsCompleteEndsPath`, which `IsPseudowheel` extends.

## Main definitions

* `IsCompleteEndsPath`: paths off `X ∪ Y` whose `X`-complete vertices are exactly the two ends
* `IsPseudowheel`: pseudowheels
* `OptimalPseudowheel`: optimal pseudowheels

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The sets `X` and `Y` are disjoint, nonempty, anticonnected and complete to each other, and `P`
is a path from `p₁` to `pₙ` with at least five vertices, none of them in `X ∪ Y`. A vertex of `P` is
`X`-complete exactly when it is `p₁` or `pₙ`. -/
structure IsCompleteEndsPath (G : SimpleGraph V) (X Y : Set V) (P : List V) (p₁ pₙ : V) :
    Prop where
  /-- The sets `X` and `Y` are disjoint. -/
  disjoint : Disjoint X Y
  /-- The set `X` is nonempty. -/
  left_nonempty : X.Nonempty
  /-- The set `Y` is nonempty. -/
  right_nonempty : Y.Nonempty
  /-- The set `X` is anticonnected. -/
  left_anticonnected : AnticonnectedSet G X
  /-- The set `Y` is anticonnected. -/
  right_anticonnected : AnticonnectedSet G Y
  /-- The sets `X` and `Y` are complete to each other. -/
  isCompleteBetween : G.IsCompleteBetween X Y
  /-- The list `P` is a path from `p₁` to `pₙ`. -/
  isPathFrom : IsPathFrom G P p₁ pₙ
  /-- The path has at least five vertices. -/
  five_le_length : 5 ≤ P.length
  /-- No vertex of `P` is in `X` or `Y`. -/
  notMem : ∀ v ∈ P, v ∉ X ∧ v ∉ Y
  /-- The `X`-complete vertices of `P` are its ends. -/
  vertexComplete_left_iff : ∀ v ∈ P, VertexComplete G v X ↔ v = p₁ ∨ v = pₙ

/-- The triple `(X, Y, P)` is a pseudowheel, where `P` is a path from `p₁` to `pₙ`. The sets `X` and
`Y` are disjoint, nonempty, anticonnected and complete to each other. The path `P` has at least five
vertices, and no vertex in `X ∪ Y`. A vertex of `P` is `X`-complete exactly when it is `p₁` or `pₙ`.
The vertex `p₁` and some other vertex of `P` are `Y`-complete, but the second vertex of `P` and `pₙ`
are not. -/
structure IsPseudowheel (G : SimpleGraph V) (X Y : Set V) (P : List V) (p₁ pₙ : V) : Prop
    extends IsCompleteEndsPath G X Y P p₁ pₙ where
  /-- The first vertex is `Y`-complete. -/
  vertexComplete_first : VertexComplete G p₁ Y
  /-- Some other vertex of `P` is `Y`-complete. -/
  exists_vertexComplete_ne_first : ∃ v ∈ P, v ≠ p₁ ∧ VertexComplete G v Y
  /-- The second vertex is not `Y`-complete. -/
  not_vertexComplete_second : ¬ VertexComplete G (P[1]'(by omega)) Y
  /-- The last vertex is not `Y`-complete. -/
  not_vertexComplete_last : ¬ VertexComplete G pₙ Y

/-- The pseudowheel `(X, Y, P)` is optimal: no pseudowheel `(X', Y', P')` has fewer `Y'`-complete
vertices on `P'` than `P` has `Y`-complete vertices, and no pseudowheel `(X, Y', P)` has `Y`
strictly inside `Y'`. -/
structure OptimalPseudowheel (G : SimpleGraph V) (X Y : Set V) (P : List V) (p₁ pₙ : V) : Prop
    extends IsPseudowheel G X Y P p₁ pₙ where
  /-- No pseudowheel has fewer complete vertices on its path. -/
  le_ncard : ∀ (X' Y' : Set V) (P' : List V) (q₁ qₙ : V), IsPseudowheel G X' Y' P' q₁ qₙ →
    {v : V | v ∈ P ∧ VertexComplete G v Y}.ncard ≤ {v : V | v ∈ P' ∧ VertexComplete G v Y'}.ncard
  /-- The set `Y` cannot be enlarged. -/
  not_ssubset : ∀ Y' : Set V, IsPseudowheel G X Y' P p₁ pₙ → ¬ Y ⊂ Y'

/-! ### Examples -/

section Examples

/-- The graph used in the pseudowheel witness below: the path `0-1-2-3-4`, the vertex `5` adjacent
to `0` and `4`, and the vertex `6` adjacent to `0`, `2` and `5`. -/
private def pseudowheelWitness : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈
    [(0, 1), (1, 2), (2, 3), (3, 4), (5, 0), (5, 4), (6, 0), (6, 2), (5, 6)]

private instance : DecidableRel pseudowheelWitness.Adj := fun x y => by
  unfold pseudowheelWitness; infer_instance

private theorem isPseudowheel_pseudowheelWitness :
    IsPseudowheel pseudowheelWitness {5} {6} [0, 1, 2, 3, 4] 0 4 where
  left_anticonnected a b := by rw [Subsingleton.elim a b]
  right_anticonnected a b := by rw [Subsingleton.elim a b]
  isCompleteBetween a ha b hb := by
    rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]; decide
  isPathFrom := by
    refine ⟨⟨by simp, by decide, fun i j hi hj => ?_⟩, rfl, rfl⟩
    simp only [List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> decide +revert
  five_le_length := by decide
  notMem := by decide
  vertexComplete_left_iff := by
    simp only [VertexComplete, Set.mem_singleton_iff, forall_eq]
    decide
  disjoint := Set.disjoint_singleton.2 (by decide)
  left_nonempty := Set.singleton_nonempty 5
  right_nonempty := Set.singleton_nonempty 6
  vertexComplete_first := by
    simp only [VertexComplete, Set.mem_singleton_iff, forall_eq]
    decide
  exists_vertexComplete_ne_first := by
    simp only [VertexComplete, Set.mem_singleton_iff, forall_eq]
    decide
  not_vertexComplete_second := by
    simp only [VertexComplete, Set.mem_singleton_iff, forall_eq]
    decide
  not_vertexComplete_last := by
    simp only [VertexComplete, Set.mem_singleton_iff, forall_eq]
    decide

/-- The ends of the path `0-1-2-3-4` are its only vertices complete to `X = {5}`. -/
example : IsCompleteEndsPath pseudowheelWitness {5} {6} [0, 1, 2, 3, 4] 0 4 :=
  isPseudowheel_pseudowheelWitness.toIsCompleteEndsPath

/-- A pseudowheel with `X = {5}`, `Y = {6}` and the path `0-1-2-3-4`: the ends of the path are the
vertices complete to `X`, and `0` and `2` are complete to `Y`. -/
example : IsPseudowheel pseudowheelWitness {5} {6} [0, 1, 2, 3, 4] 0 4 :=
  isPseudowheel_pseudowheelWitness

/-- The pseudowheel above is optimal. The path has only two vertices complete to `Y`, and each
pseudowheel has at least two. The set `Y` cannot be enlarged, because every other vertex is in `X`
or on the path. -/
example : OptimalPseudowheel pseudowheelWitness {5} {6} [0, 1, 2, 3, 4] 0 4 where
  toIsPseudowheel := isPseudowheel_pseudowheelWitness
  le_ncard X Y P q₁ qₙ h := by
    obtain ⟨v, hv, hne, hvY⟩ := h.exists_vertexComplete_ne_first
    have h2 : {v | v ∈ [0, 1, 2, 3, 4] ∧ VertexComplete pseudowheelWitness v {6}} = {0, 2} := by
      ext v
      simp only [VertexComplete, Set.mem_singleton_iff, forall_eq]
      revert v
      decide
    rw [h2, Set.ncard_pair (by decide), ← Set.ncard_pair hne]
    exact Set.ncard_le_ncard (Set.pair_subset ⟨hv, hvY⟩
      ⟨List.mem_of_head? h.isPathFrom.head?_eq, h.vertexComplete_first⟩)
  not_ssubset Y h hY := by
    obtain ⟨y, hy, hy6⟩ := Set.exists_of_ssubset hY
    have hyP := fun hyP => (h.notMem y hyP).2 hy
    have hyX := Set.disjoint_singleton_left.mp h.disjoint
    have hy5 : y ≠ 5 := fun h5 => hyX (h5 ▸ hy)
    clear hy hyX h hY
    revert y
    decide

end Examples

end PaperLib.PerfectGraph
