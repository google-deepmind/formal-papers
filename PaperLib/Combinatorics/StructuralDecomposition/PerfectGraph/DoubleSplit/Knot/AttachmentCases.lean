/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.OddLengths
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.ShortAntipaths.SaturatingVertex
import Mathlib.Tactic.TypeStar

/-!
# Reducing attachments to a knot to two cases

Let `(P₁, P₂, Q₁, Q₂)` be a knot in a Berge graph, with vertex set `K`, and let `F` be a set outside
`K`. The attachment theorem for knots gives four possible outcomes for `F`. By the result on knots
in Berge graphs, both paths or both antipaths have length one. This file reduces the theorem to
these two cases. When `Q₁` and `Q₂` have length one, a vertex of `F` whose neighbours miss at most
one vertex of each of the triangles `{x₁, x₂, a₁}`, `{x₁, y₂, a₂}`, `{y₁, y₂, b₁}` and `{y₁, x₂,
b₂}` either resolves the knot or cannot exist. So that case may also assume that no such vertex
exists.

## Main results

* `knot_attachment_outcomes_of_cases`: the reduction to two cases

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Let `F` be a set outside the vertex set `K` of a knot in a Berge graph. Suppose
`KnotAttachmentOutcome` holds for `F` in two cases. The first is when `Q₁` and `Q₂` have length one
and no vertex of `F` has neighbours in all but at most one vertex of each of the triangles `{x₁, x₂,
a₁}`, `{x₁, y₂, a₂}`, `{y₁, y₂, b₁}` and `{y₁, x₂, b₂}`. The second is when `P₁` and `P₂` have
length one but `Q₁` and `Q₂` do not both have length one. Then `KnotAttachmentOutcome` holds for
`F`. -/
theorem knot_attachment_outcomes_of_cases [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (P₁ P₂ Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (F : Set V) (hFsub : F ⊆ Kᶜ)
    (hcase1 : pathLength Q₁ = 1 → pathLength Q₂ = 1 →
      (∀ f ∈ F, ¬ ((({x₁, x₂, a₁} : Set V) \ G.neighborSet f).Subsingleton ∧
        (({x₁, y₂, a₂} : Set V) \ G.neighborSet f).Subsingleton ∧
        (({y₁, y₂, b₁} : Set V) \ G.neighborSet f).Subsingleton ∧
        (({y₁, x₂, b₂} : Set V) \ G.neighborSet f).Subsingleton)) →
      ((∃ f ∈ F, ResolvesKnot G P₁ P₂ Q₁ Q₂ (G.neighborSet f ∩ K)) ∨
       (∃ (a : V) (P P' : List V),
         ((a, P, P') = (a₁, P₁, P₂) ∨ (a, P, P') = (b₁, P₁, P₂) ∨
           (a, P, P') = (a₂, P₂, P₁) ∨ (a, P, P') = (b₂, P₂, P₁)) ∧
         ∃ (R : List V) (r₁ r₂ : V),
           IsPathFrom G R r₁ r₂ ∧ (∀ v ∈ R, v ∈ F) ∧
           (∀ w ∈ ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
             (G.Adj r₁ w ↔ G.Adj a w)) ∧
           G.IsAntiCompleteBetween ({v : V | v ∈ R} \ {r₁})
             ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂}) ∧
           (∃ w ∈ ({v : V | v ∈ P} \ {a} : Set V), G.Adj r₂ w) ∧
           G.IsAntiCompleteBetween ({v : V | v ∈ R} \ {r₂}) ({v : V | v ∈ P} \ {a})) ∨
       (∃ (a b : V) (P P' : List V),
         ((a, b, P, P') = (a₁, b₁, P₁, P₂) ∨ (a, b, P, P') = (b₁, a₁, P₁, P₂) ∨
           (a, b, P, P') = (a₂, b₂, P₂, P₁) ∨ (a, b, P, P') = (b₂, a₂, P₂, P₁)) ∧
         ∃ (R : List V) (r₁ r₂ : V),
           IsPathFrom G R r₁ r₂ ∧ (∀ v ∈ R, v ∈ F) ∧ Odd (pathLength R) ∧
           (∀ w ∈ ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
             (G.Adj r₁ w ↔ G.Adj a w)) ∧
           (∀ w ∈ ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
             (G.Adj r₂ w ↔ G.Adj b w)) ∧
           G.IsAntiCompleteBetween {v : V | v ∈ interior R}
             ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂}) ∧
           (∀ u ∈ R, ∀ w ∈ P, G.Adj u w → ((u = r₁ ∧ w = a) ∨ (u = r₂ ∧ w = b)))) ∨
       (∃ (x y : V) (Q' : List V),
         ((x, y, Q') = (x₁, y₁, Q₂) ∨ (x, y, Q') = (y₁, x₁, Q₂) ∨
           (x, y, Q') = (x₂, y₂, Q₁) ∨ (x, y, Q') = (y₂, x₂, Q₁)) ∧
         ∃ f ∈ F,
           (∀ w ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q'} : Set V),
             (G.Adj f w ↔ G.Adj x w)) ∧
           (∃ w, (w ∈ Q₁ ∨ w ∈ Q₂) ∧ w ∉ Q' ∧ w ≠ x ∧ ¬ G.Adj f w))))
    -- the case where the paths have length one and the antipaths do not both have length one
    (hcase2 : pathLength P₁ = 1 → pathLength P₂ = 1 →
      ¬ (pathLength Q₁ = 1 ∧ pathLength Q₂ = 1) →
      ((∃ f ∈ F, ResolvesKnot G P₁ P₂ Q₁ Q₂ (G.neighborSet f ∩ K)) ∨
       (∃ (a : V) (P P' : List V),
         ((a, P, P') = (a₁, P₁, P₂) ∨ (a, P, P') = (b₁, P₁, P₂) ∨
           (a, P, P') = (a₂, P₂, P₁) ∨ (a, P, P') = (b₂, P₂, P₁)) ∧
         ∃ (R : List V) (r₁ r₂ : V),
           IsPathFrom G R r₁ r₂ ∧ (∀ v ∈ R, v ∈ F) ∧
           (∀ w ∈ ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
             (G.Adj r₁ w ↔ G.Adj a w)) ∧
           G.IsAntiCompleteBetween ({v : V | v ∈ R} \ {r₁})
             ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂}) ∧
           (∃ w ∈ ({v : V | v ∈ P} \ {a} : Set V), G.Adj r₂ w) ∧
           G.IsAntiCompleteBetween ({v : V | v ∈ R} \ {r₂}) ({v : V | v ∈ P} \ {a})) ∨
       (∃ (a b : V) (P P' : List V),
         ((a, b, P, P') = (a₁, b₁, P₁, P₂) ∨ (a, b, P, P') = (b₁, a₁, P₁, P₂) ∨
           (a, b, P, P') = (a₂, b₂, P₂, P₁) ∨ (a, b, P, P') = (b₂, a₂, P₂, P₁)) ∧
         ∃ (R : List V) (r₁ r₂ : V),
           IsPathFrom G R r₁ r₂ ∧ (∀ v ∈ R, v ∈ F) ∧ Odd (pathLength R) ∧
           (∀ w ∈ ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
             (G.Adj r₁ w ↔ G.Adj a w)) ∧
           (∀ w ∈ ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
             (G.Adj r₂ w ↔ G.Adj b w)) ∧
           G.IsAntiCompleteBetween {v : V | v ∈ interior R}
             ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂}) ∧
           (∀ u ∈ R, ∀ w ∈ P, G.Adj u w → ((u = r₁ ∧ w = a) ∨ (u = r₂ ∧ w = b)))) ∨
       (∃ (x y : V) (Q' : List V),
         ((x, y, Q') = (x₁, y₁, Q₂) ∨ (x, y, Q') = (y₁, x₁, Q₂) ∨
           (x, y, Q') = (x₂, y₂, Q₁) ∨ (x, y, Q') = (y₂, x₂, Q₁)) ∧
         ∃ f ∈ F,
           (∀ w ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q'} : Set V),
             (G.Adj f w ↔ G.Adj x w)) ∧
           (∃ w, (w ∈ Q₁ ∨ w ∈ Q₂) ∧ w ∉ Q' ∧ w ≠ x ∧ ¬ G.Adj f w)))) :
    (∃ f ∈ F, ResolvesKnot G P₁ P₂ Q₁ Q₂ (G.neighborSet f ∩ K)) ∨
    (∃ (a : V) (P P' : List V),
      ((a, P, P') = (a₁, P₁, P₂) ∨ (a, P, P') = (b₁, P₁, P₂) ∨
        (a, P, P') = (a₂, P₂, P₁) ∨ (a, P, P') = (b₂, P₂, P₁)) ∧
      ∃ (R : List V) (r₁ r₂ : V),
        IsPathFrom G R r₁ r₂ ∧ (∀ v ∈ R, v ∈ F) ∧
        (∀ w ∈ ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
          (G.Adj r₁ w ↔ G.Adj a w)) ∧
        G.IsAntiCompleteBetween ({v : V | v ∈ R} \ {r₁})
          ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂}) ∧
        (∃ w ∈ ({v : V | v ∈ P} \ {a} : Set V), G.Adj r₂ w) ∧
        G.IsAntiCompleteBetween ({v : V | v ∈ R} \ {r₂}) ({v : V | v ∈ P} \ {a})) ∨
    (∃ (a b : V) (P P' : List V),
      ((a, b, P, P') = (a₁, b₁, P₁, P₂) ∨ (a, b, P, P') = (b₁, a₁, P₁, P₂) ∨
        (a, b, P, P') = (a₂, b₂, P₂, P₁) ∨ (a, b, P, P') = (b₂, a₂, P₂, P₁)) ∧
      ∃ (R : List V) (r₁ r₂ : V),
        IsPathFrom G R r₁ r₂ ∧ (∀ v ∈ R, v ∈ F) ∧ Odd (pathLength R) ∧
        (∀ w ∈ ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
          (G.Adj r₁ w ↔ G.Adj a w)) ∧
        (∀ w ∈ ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
          (G.Adj r₂ w ↔ G.Adj b w)) ∧
        G.IsAntiCompleteBetween {v : V | v ∈ interior R}
          ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂}) ∧
        (∀ u ∈ R, ∀ w ∈ P, G.Adj u w → ((u = r₁ ∧ w = a) ∨ (u = r₂ ∧ w = b)))) ∨
    (∃ (x y : V) (Q' : List V),
      ((x, y, Q') = (x₁, y₁, Q₂) ∨ (x, y, Q') = (y₁, x₁, Q₂) ∨
        (x, y, Q') = (x₂, y₂, Q₁) ∨ (x, y, Q') = (y₂, x₂, Q₁)) ∧
      ∃ f ∈ F,
        (∀ w ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q'} : Set V),
          (G.Adj f w ↔ G.Adj x w)) ∧
        (∃ w, (w ∈ Q₁ ∨ w ∈ Q₂) ∧ w ∉ Q' ∧ w ≠ x ∧ ¬ G.Adj f w)) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨⟨hoP₁, hoP₂, -, -⟩, hdich⟩ :=
    odd_and_short_of_isKnot G hG P₁ P₂ Q₁ Q₂ hknot
  by_cases hQ : pathLength Q₁ = 1 ∧ pathLength Q₂ = 1
  · rcases resolves_or_no_saturating_vertex G hG P₁ P₂ Q₁ Q₂
        a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hP₁ hP₂ hQ₁ hQ₂ hQ.1 hQ.2 hoP₁ hoP₂ K hK F hFsub with
      h | h
    · exact Or.inl h
    · exact hcase1 hQ.1 hQ.2 h
  · have hP : pathLength P₁ = 1 ∧ pathLength P₂ = 1 := by
      rcases hdich with h | h
      · exact h
      · exact absurd h hQ
    exact hcase2 hP.1 hP.2 hQ

end PaperLib.PerfectGraph
