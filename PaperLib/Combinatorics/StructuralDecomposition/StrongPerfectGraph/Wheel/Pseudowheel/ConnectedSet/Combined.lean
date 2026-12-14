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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.ConnectedSet.FinalHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.ConnectedSet.NoLateAttachment
import Mathlib.Tactic.TypeStar

/-!
# Connected sets have covering subpaths

Let `G` be in `F₇`, and let `(X, Y, P)` be an optimal pseudowheel, where `P` runs from `p₁` to `pₙ`.
This file combines the steps on a smallest counterexample and proves that every connected set off `X
∪ Y` and `P`, with no `Y`-complete vertex, has a covering subpath.

## Main results

* `setHasCoveringSubpath_of_optimalPseudowheel`: the combined result

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₇`, and let `(X, Y, P)` be an optimal pseudowheel, where `P` runs from `p₁` to
`pₙ`. Let `F` be a connected set off `X ∪ Y` and `P` with no `Y`-complete vertex. Then there is a
subpath of `P` that contains all attachments of `F` in `P`, has no `Y`-complete internal vertex,
and, if some vertex of `F` is `X`-complete, either consists of `p₁` alone or contains `pₙ`. -/
theorem setHasCoveringSubpath_of_optimalPseudowheel [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X
    Y : Set V) (P : List V)
    (p₁ pₙ : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (F : Set V) (hF : ∀ f ∈ F, f ∉ X ∪ Y ∧ f ∉ P)
    (hFconn : ConnectedSet G F)
    (hFY : ∀ f ∈ F, ¬ VertexComplete G f Y) :
    ∃ q : List V, IsPathList G q ∧ q <:+: P ∧
      (∀ w ∈ attachments G F {w : V | w ∈ P}, w ∈ q) ∧
      (∀ w ∈ interior q, ¬ VertexComplete G w Y) ∧
      ((∃ f ∈ F, VertexComplete G f X) → ({w : V | w ∈ q} = {p₁} ∨ pₙ ∈ q)) := by
  by_contra hcon
  obtain ⟨F₀, hmin⟩ :=
    exists_isMinimalUncoveredSet G X Y P p₁ pₙ F ⟨hF, hFconn, hFY⟩ hcon
  have hnoLate := no_attachment_before_complete G hG X Y P p₁ pₙ hopt hhead hlast F₀ hmin
  exact false_of_minimal_bad_set G hG X Y P p₁ pₙ hopt hhead hlast F₀ hmin hnoLate

end PaperLib.PerfectGraph
