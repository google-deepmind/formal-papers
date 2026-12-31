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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.CompletePair
import Mathlib.Tactic.TypeStar

/-!
# Basic facts about pseudowheels

Let `P` be a path with complete ends for the sets `X` and `Y`. The `X`-complete vertices of `P` are
at the first and at the last position. In the class `F₅` the path has even length, because an odd
path of length at least five with `X`-complete ends has another `X`-complete vertex.

A pseudowheel is such a path with four more clauses. If the clauses hold except that no second
vertex is known to be `Y`-complete, and there is no pseudowheel, then `p₁` is the only `Y`-complete
vertex of `P`.

The first vertex `p₁` of a pseudowheel is complete to both sets. So a path without neighbours of
`p₁` is odd if only its first vertex is `X`-complete and only its last vertex is `Y`-complete.

## Main results

* `IsCompleteEndsPath.vertexComplete_left_getElem_iff`: the positions of the `X`-complete vertices
* `IsCompleteEndsPath.even_pathLength`: the path has even length
* `IsCompleteEndsPath.vertexComplete_right_iff`: the consequence of having no pseudowheel
* `IsPseudowheel.odd_pathLength`: the parity of a path without neighbours of `p₁`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {X Y : Set V} {P : List V} {p₁ pₙ : V}

namespace IsCompleteEndsPath

/-- The list `P` is a path. -/
theorem isPathList (h : IsCompleteEndsPath G X Y P p₁ pₙ) : IsPathList G P :=
  h.isPathFrom.isPathList

/-- The first vertex `p₁` is on `P`. -/
theorem first_mem (h : IsCompleteEndsPath G X Y P p₁ pₙ) : p₁ ∈ P :=
  h.isPathFrom.ends_mem.1

/-- The last vertex `pₙ` is on `P`. -/
theorem last_mem (h : IsCompleteEndsPath G X Y P p₁ pₙ) : pₙ ∈ P :=
  h.isPathFrom.ends_mem.2

/-- The first vertex `p₁` is `X`-complete. -/
theorem vertexComplete_left_first (h : IsCompleteEndsPath G X Y P p₁ pₙ) :
    VertexComplete G p₁ X :=
  (h.vertexComplete_left_iff p₁ h.first_mem).mpr (Or.inl rfl)

/-- The last vertex `pₙ` is `X`-complete. -/
theorem vertexComplete_left_last (h : IsCompleteEndsPath G X Y P p₁ pₙ) :
    VertexComplete G pₙ X :=
  (h.vertexComplete_left_iff pₙ h.last_mem).mpr (Or.inr rfl)

/-- The `X`-complete vertices of a path with complete ends are at the first and last position. -/
theorem vertexComplete_left_getElem_iff (h : IsCompleteEndsPath G X Y P p₁ pₙ) {t : ℕ}
    (ht : t < P.length) : VertexComplete G P[t] X ↔ t = 0 ∨ t = P.length - 1 := by
  rw [h.vertexComplete_left_iff _ (List.getElem_mem ht), h.isPathFrom.getElem_eq_first_iff,
    h.isPathFrom.getElem_eq_last_iff]

/-- After its first vertex, a path with complete ends has only one `X`-complete vertex, its last
one. -/
theorem vertexComplete_left_iff_of_mem_drop (h : IsCompleteEndsPath G X Y P p₁ pₙ) {b : ℕ}
    (hb : 0 < b) {u : V} (hu : u ∈ P.drop b) : VertexComplete G u X ↔ u = pₙ := by
  obtain ⟨t, ht, hbt, rfl⟩ := mem_drop_iff_exists_le_getElem.mp hu
  rw [h.vertexComplete_left_getElem_iff, h.isPathFrom.getElem_eq_last_iff]
  omega

/-- The internal vertices of a path with complete ends are not `X`-complete. -/
theorem not_vertexComplete_left_interior (h : IsCompleteEndsPath G X Y P p₁ pₙ) :
    ∀ v ∈ interior P, ¬ VertexComplete G v X :=
  h.isPathFrom.not_vertexComplete_interior_of_only_ends fun v hv =>
    (h.vertexComplete_left_iff v hv).mp

/-- The reverse of a path with complete ends is a path with complete ends. -/
theorem reverse (h : IsCompleteEndsPath G X Y P p₁ pₙ) :
    IsCompleteEndsPath G X Y P.reverse pₙ p₁ where
  __ := h
  isPathFrom := h.isPathFrom.reverse
  five_le_length := by simpa using h.five_le_length
  notMem v hv := h.notMem v (List.mem_reverse.mp hv)
  vertexComplete_left_iff v hv := by
    rw [h.vertexComplete_left_iff v (List.mem_reverse.mp hv), or_comm]

/-- In `F₅`, a path with complete ends has even length. -/
theorem even_pathLength [Finite V] (h : IsCompleteEndsPath G X Y P p₁ pₙ) (hG : InF5 G) :
    Even (pathLength P) :=
  even_pathLength_of_complete_ends hG h.isPathFrom
    (by have := h.five_le_length; simp only [pathLength]; omega) h.left_anticonnected
    h.not_vertexComplete_left_interior h.vertexComplete_left_first h.vertexComplete_left_last

/-- Let `P` be a path with complete ends for `X` and `Y` that does not form a pseudowheel. If `p₁`
is `Y`-complete but the second vertex and the last vertex are not, then `p₁` is the only
`Y`-complete vertex of `P`. -/
theorem vertexComplete_right_iff (h : IsCompleteEndsPath G X Y P p₁ pₙ)
    (hno : ¬ IsPseudowheel G X Y P p₁ pₙ) (h1 : VertexComplete G p₁ Y)
    (h2 : ¬ VertexComplete G (P[1]'(by have := h.five_le_length; omega)) Y)
    (hn : ¬ VertexComplete G pₙ Y) : ∀ v ∈ P, VertexComplete G v Y ↔ v = p₁ := by
  refine fun v hv => ⟨fun hvY => ?_, fun he => he ▸ h1⟩
  by_contra hne
  exact hno { h with
    vertexComplete_first := h1
    exists_vertexComplete_ne_first := ⟨v, hv, hne, hvY⟩
    not_vertexComplete_second := h2
    not_vertexComplete_last := hn }

end IsCompleteEndsPath

/-- Every `Y`-complete vertex of the path of a pseudowheel is the first vertex, or it is after the
second and before the last vertex. -/
theorem IsPseudowheel.eq_zero_or_of_vertexComplete (h : IsPseudowheel G X Y P p₁ pₙ) {t : ℕ}
    (ht : t < P.length) (hY : VertexComplete G P[t] Y) : t = 0 ∨ 2 ≤ t ∧ t + 1 < P.length := by
  have h1 : t ≠ 1 := fun he => by subst he; exact h.not_vertexComplete_second hY
  have hn : t ≠ P.length - 1 := fun he => by
    subst he
    exact h.not_vertexComplete_last (h.isPathFrom.getElem_last ▸ hY)
  omega

/-- Let `(X, Y, P)` be a pseudowheel in a Berge graph. Then a path without neighbours of `p₁` whose
only `X`-complete vertex is its first vertex and whose only `Y`-complete vertex is its last vertex
has odd length. This uses that `p₁` is complete to `X` and to `Y`. -/
theorem IsPseudowheel.odd_pathLength [Finite V] (h : IsPseudowheel G X Y P p₁ pₙ) (hG : IsBerge G)
    {q : List V} {a b : V} (hq : IsPathFrom G q a b) (hab : a ≠ b)
    (hqX : ∀ u ∈ q, VertexComplete G u X ↔ u = a) (hqY : ∀ u ∈ q, VertexComplete G u Y ↔ u = b)
    (hq₁ : ∀ u ∈ q, ¬ G.Adj p₁ u) : Odd (pathLength q) :=
  odd_pathLength_of_complete_pair hG h.left_anticonnected h.right_anticonnected h.isCompleteBetween
    hq hab hqX hqY h.vertexComplete_left_first (fun u hu _ => hq₁ u hu) h.vertexComplete_first
    fun u hu _ => hq₁ u hu

end PaperLib.PerfectGraph
