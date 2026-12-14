/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Defs
import Mathlib.Tactic.TypeStar

/-!
# Building a pseudowheel

A pseudowheel `(X, Y, P)` has many clauses. In the class `F₈` there are no pseudowheels, so when all
clauses but one have been checked, the last one must fail. This file gives a constructor that takes
the clauses in order, and the consequence that `p₁` is then the only `Y`-complete vertex of `P`.

## Main results

* `isPseudowheel_mk`: the constructor
* `unique_vertexComplete_of_no_pseudowheel`: the consequence

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {X Y : Set V} {P : List V} {p₁ p₂ pₙ : V}

/-- Build a pseudowheel from its clauses: `X` and `Y` are disjoint, nonempty, anticonnected and
complete to each other, `P` is a path from `p₁` to `pₙ` with second vertex `p₂` and at least five
vertices off `X ∪ Y`, the `X`-complete vertices of `P` are exactly its ends, `p₁` is `Y`-complete,
and the remaining clauses on `Y`-complete vertices hold. -/
theorem isPseudowheel_mk
    (hdisj : Disjoint X Y) (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hXanti : AnticonnectedSet G X) (hYanti : AnticonnectedSet G Y)
    (hXY : G.IsCompleteBetween X Y)
    (hpath : IsPathFrom G P p₁ pₙ) (hp₂ : P.tail.head? = some p₂)
    (hout : ∀ v ∈ P, v ∉ X ∧ v ∉ Y) (hlen : 5 ≤ P.length)
    (hXcomplete : ∀ v ∈ P, VertexComplete G v X ↔ (v = p₁ ∨ v = pₙ))
    (hp₁Y : VertexComplete G p₁ Y)
    (hsecond : ∃ v ∈ P, v ≠ p₁ ∧ VertexComplete G v Y)
    (hp₂Y : ¬ VertexComplete G p₂ Y) (hpₙY : ¬ VertexComplete G pₙ Y) :
    IsPseudowheel G X Y P :=
  ⟨⟨hdisj, hXne, hYne, hXanti, hYanti, hXY⟩,
   p₁, p₂, pₙ, ⟨hpath, hp₂, hout, hlen⟩, hXcomplete, hp₁Y, hsecond, hp₂Y, hpₙY⟩

/-- In a graph with no pseudowheel, no vertex of `P` other than `p₁` is `Y`-complete. -/
private theorem not_vertexComplete_of_no_pseudowheel
    (hno : ¬ ∃ (X' Y' : Set V) (P' : List V), IsPseudowheel G X' Y' P')
    (hdisj : Disjoint X Y) (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hXanti : AnticonnectedSet G X) (hYanti : AnticonnectedSet G Y)
    (hXY : G.IsCompleteBetween X Y)
    (hpath : IsPathFrom G P p₁ pₙ) (hp₂ : P.tail.head? = some p₂)
    (hout : ∀ v ∈ P, v ∉ X ∧ v ∉ Y) (hlen : 5 ≤ P.length)
    (hXcomplete : ∀ v ∈ P, VertexComplete G v X ↔ (v = p₁ ∨ v = pₙ))
    (hp₁Y : VertexComplete G p₁ Y)
    (hp₂Y : ¬ VertexComplete G p₂ Y) (hpₙY : ¬ VertexComplete G pₙ Y) :
    ∀ v ∈ P, v ≠ p₁ → ¬ VertexComplete G v Y := by
  intro v hv hvp₁ hvY
  exact hno ⟨X, Y, P, isPseudowheel_mk hdisj hXne hYne hXanti hYanti hXY hpath hp₂ hout hlen
    hXcomplete hp₁Y ⟨v, hv, hvp₁, hvY⟩ hp₂Y hpₙY⟩

/-- If `G` has no pseudowheel and `(X, Y, P)` satisfies every clause of a pseudowheel except the one
on `Y`-complete vertices, then `p₁` is the only `Y`-complete vertex of `P`. -/
theorem unique_vertexComplete_of_no_pseudowheel
    (hno : ¬ ∃ (X' Y' : Set V) (P' : List V), IsPseudowheel G X' Y' P')
    (hdisj : Disjoint X Y) (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hXanti : AnticonnectedSet G X) (hYanti : AnticonnectedSet G Y)
    (hXY : G.IsCompleteBetween X Y)
    (hpath : IsPathFrom G P p₁ pₙ) (hp₂ : P.tail.head? = some p₂)
    (hout : ∀ v ∈ P, v ∉ X ∧ v ∉ Y) (hlen : 5 ≤ P.length)
    (hXcomplete : ∀ v ∈ P, VertexComplete G v X ↔ (v = p₁ ∨ v = pₙ))
    (hp₁mem : p₁ ∈ P) (hp₁Y : VertexComplete G p₁ Y)
    (hp₂Y : ¬ VertexComplete G p₂ Y) (hpₙY : ¬ VertexComplete G pₙ Y) :
    ∀ v ∈ P, (VertexComplete G v Y ↔ v = p₁) := by
  intro v hv
  constructor
  · intro hvY
    by_contra hne
    exact not_vertexComplete_of_no_pseudowheel hno hdisj hXne hYne hXanti hYanti hXY hpath hp₂
      hout hlen hXcomplete hp₁Y hp₂Y hpₙY v hv hne hvY
  · rintro rfl
    exact hp₁Y

end PaperLib.PerfectGraph
