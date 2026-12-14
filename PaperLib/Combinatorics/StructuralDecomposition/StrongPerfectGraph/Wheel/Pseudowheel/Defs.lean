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

## Main definitions

* `IsPseudowheel`: pseudowheels
* `OptimalPseudowheel`: optimal pseudowheels

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The triple `(X, Y, P)` is a pseudowheel. The sets `X` and `Y` are disjoint, nonempty,
anticonnected and complete to each other. The path `P` from `p₁` to `pₙ` has at least five vertices,
second vertex `p₂`, and no vertex in `X ∪ Y`. A vertex of `P` is `X`-complete exactly when it is
`p₁` or `pₙ`. The vertex `p₁` and some other vertex of `P` are `Y`-complete, but `p₂` and `pₙ` are
not. -/
@[expose] def IsPseudowheel (G : SimpleGraph V) (X Y : Set V) (P : List V) : Prop :=
  (Disjoint X Y ∧ X.Nonempty ∧ Y.Nonempty ∧
      AnticonnectedSet G X ∧ AnticonnectedSet G Y ∧
      G.IsCompleteBetween X Y) ∧
  ∃ p₁ p₂ pₙ : V,
    (IsPathFrom G P p₁ pₙ ∧ P.tail.head? = some p₂ ∧
        (∀ v ∈ P, v ∉ X ∧ v ∉ Y) ∧ 5 ≤ P.length) ∧
    (∀ v ∈ P, VertexComplete G v X ↔ (v = p₁ ∨ v = pₙ)) ∧
    (VertexComplete G p₁ Y ∧
        (∃ v ∈ P, v ≠ p₁ ∧ VertexComplete G v Y) ∧
        ¬ VertexComplete G p₂ Y ∧ ¬ VertexComplete G pₙ Y)

/-- The pseudowheel `(X, Y, P)` is optimal: no pseudowheel `(X', Y', P')` has fewer `Y'`-complete
vertices on `P'` than `P` has `Y`-complete vertices, and no pseudowheel `(X, Y', P)` has `Y`
strictly inside `Y'`. -/
@[expose] def OptimalPseudowheel (G : SimpleGraph V) (X Y : Set V) (P : List V) : Prop :=
  IsPseudowheel G X Y P ∧
  (¬ ∃ (X' Y' : Set V) (P' : List V),
      IsPseudowheel G X' Y' P' ∧
      {v : V | v ∈ P' ∧ VertexComplete G v Y'}.ncard <
        {v : V | v ∈ P ∧ VertexComplete G v Y}.ncard) ∧
  (¬ ∃ Y' : Set V, IsPseudowheel G X Y' P ∧ Y ⊂ Y')

/-! ### Examples -/

section Examples

/-- The graph used in the pseudowheel witness below: the path `0-1-2-3-4`, the vertex `5` adjacent
to `0` and `4`, and the vertex `6` adjacent to `0`, `2` and `5`. -/
private def pseudowheelWitness : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈
    [(0, 1), (1, 2), (2, 3), (3, 4), (5, 0), (5, 4), (6, 0), (6, 2), (5, 6)]

private instance : DecidableRel pseudowheelWitness.Adj := fun x y => by
  unfold pseudowheelWitness; infer_instance

/-- A pseudowheel with `X = {5}`, `Y = {6}` and the path `0-1-2-3-4`: the ends of the path are the
vertices complete to `X`, and `0` and `2` are complete to `Y`. -/
example : IsPseudowheel pseudowheelWitness {5} {6} [0, 1, 2, 3, 4] := by
  refine ⟨⟨Set.disjoint_singleton.2 (by decide), Set.singleton_nonempty 5,
    Set.singleton_nonempty 6, fun a b => ?_, fun a b => ?_, fun a ha b hb => ?_⟩, 0, 1, 4,
    ⟨⟨⟨by simp, by decide, fun i j hi hj => ?_⟩, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, ?_⟩
  · rw [Subsingleton.elim a b]
  · rw [Subsingleton.elim a b]
  · rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]; decide
  · simp only [List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> decide +revert
  · simp only [VertexComplete, Set.mem_singleton_iff, forall_eq]
    decide
  · simp only [VertexComplete, Set.mem_singleton_iff, forall_eq]
    decide

end Examples

end PaperLib.PerfectGraph
