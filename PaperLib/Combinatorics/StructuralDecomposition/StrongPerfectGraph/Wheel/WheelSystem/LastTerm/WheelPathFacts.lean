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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import Mathlib.Tactic.TypeStar

/-!
# Paths for the wheel result

This file packages the common hypotheses of the result on paths with complete ends. A path with
these hypotheses has even length. If its first vertex and another vertex are `Y`-complete but its
second vertex is not, its last vertex is `Y`-complete, since there is no pseudowheel. An internal
maximal run of `Y`-complete vertices of odd length gives one of the patterns that the result needs.

## Main definitions

* `WheelPathHypotheses`: the common hypotheses
* `OddRun`: an odd run of complete vertices

## Main results

* `WheelPathHypotheses.even`: such a path is even
* `alternatives_of_oddRun`: an odd run gives a pattern

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The common hypotheses of the result on paths with complete ends: `X` and `Y` are disjoint,
nonempty, anticonnected and complete to each other, and `P` is a path from `a` to `b` off `X ∪ Y` of
length at least four whose only `X`-complete vertices are `a` and `b`. -/
structure WheelPathHypotheses (G : SimpleGraph V) (X Y : Set V) (P : List V) (a b : V) : Prop where
  /-- `X` and `Y` are disjoint. -/
  disjoint : Disjoint X Y
  /-- `X` is nonempty. -/
  nonempty_X : X.Nonempty
  /-- `Y` is nonempty. -/
  nonempty_Y : Y.Nonempty
  /-- `X` is anticonnected. -/
  anticonnectedSet_X : AnticonnectedSet G X
  /-- `Y` is anticonnected. -/
  anticonnectedSet_Y : AnticonnectedSet G Y
  /-- `X` is complete to `Y`. -/
  isCompleteBetween : G.IsCompleteBetween X Y
  /-- `P` is a path from `a` to `b`. -/
  isPathFrom : IsPathFrom G P a b
  /-- `P` avoids `X ∪ Y`. -/
  notMem : ∀ v ∈ P, v ∉ X ∧ v ∉ Y
  /-- `P` has length at least four. -/
  four_le_pathLength : 4 ≤ pathLength P
  /-- The only `X`-complete vertices of `P` are its ends. -/
  vertexComplete_iff : ∀ v ∈ P, VertexComplete G v X ↔ (v = a ∨ v = b)

/-- In `F₅`, a path with the common hypotheses has even length, by the result on odd paths with
complete ends. -/
theorem WheelPathHypotheses.even [Finite V] {G : SimpleGraph V} {X Y : Set V} {P : List V} {a b : V}
    (h : WheelPathHypotheses G X Y P a b) (hG : InF5 G) : Even (pathLength P) := by
  classical
  apply Nat.not_odd_iff_even.mp
  intro hodd
  have hlen : 5 ≤ P.length := by have := h.four_le_pathLength; simp only [pathLength] at this; omega
  have hna : ¬ G.Adj a b := by
    have hh := path_ends_not_adj h.isPathFrom.1 (by omega)
    have hfirst := getElem_zero_of_head? h.isPathFrom.2.1 (by omega)
    have hlast := getElem_last_of_getLast? h.isPathFrom.2.2 (by omega)
    simpa only [hfirst, hlast] using hh
  rcases complete_edge_or_short_of_odd_path G hG P a b h.isPathFrom hodd X
      (fun v hv hvP => (h.notMem v hvP).1 hv) h.anticonnectedSet_X
      ((h.vertexComplete_iff a (List.mem_of_mem_head? h.isPathFrom.2.1)).mpr (Or.inl rfl))
      ((h.vertexComplete_iff b (List.mem_of_mem_getLast? h.isPathFrom.2.2)).mpr (Or.inr rfl)) with
    ⟨u, hu, v, hv, huv, huX, hvX⟩ | hshort
  · rcases (h.vertexComplete_iff u hu).mp huX with rfl | rfl <;>
      rcases (h.vertexComplete_iff v hv).mp hvX with he | he
    · exact G.irrefl (he ▸ huv)
    · exact hna (he ▸ huv)
    · exact hna (he ▸ huv.symm)
    · exact G.irrefl (he ▸ huv)
  · have := h.four_le_pathLength
    omega

/-- Suppose there is no pseudowheel with hub `Y`. If a path with the common hypotheses has `a`
`Y`-complete, its second vertex not `Y`-complete, and some other vertex `Y`-complete, then `b` is
`Y`-complete. Otherwise the path would give a pseudowheel. -/
theorem WheelPathHypotheses.last_complete {G : SimpleGraph V} {X Y : Set V} {P : List V}
    {a u b : V} (h : WheelPathHypotheses G X Y P a b)
    (hno : ¬ ∃ (X : Set V) (P : List V), IsPseudowheel G X Y P)
    (hsecond : P.tail.head? = some u) (ha : VertexComplete G a Y)
    (hu : ¬ VertexComplete G u Y)
    (hother : ∃ v ∈ P, v ≠ a ∧ VertexComplete G v Y) : VertexComplete G b Y := by
  by_contra hb
  apply hno
  refine ⟨X, P, ⟨h.disjoint, h.nonempty_X, h.nonempty_Y, h.anticonnectedSet_X,
      h.anticonnectedSet_Y, h.isCompleteBetween⟩,
    a, u, b, ⟨h.isPathFrom, hsecond, h.notMem, ?_⟩, h.vertexComplete_iff, ha, hother, hu, hb⟩
  have := h.four_le_pathLength
  simp only [pathLength] at this
  omega

/-- The path `P` has an internal maximal run of `Y`-complete vertices, from position `l ≥ 1` to
position `r` with `r + 1 < |P|`, such that `r - l` is odd. -/
@[expose] def OddRun (G : SimpleGraph V) (Y : Set V) (P : List V) : Prop :=
  ∃ l r : ℕ, ∃ (_hl : 1 ≤ l) (_hlr : l < r) (_hr : r + 1 < P.length),
    Odd (r - l) ∧
    (∀ j (hj : j < P.length), l ≤ j → j ≤ r → VertexComplete G P[j] Y) ∧
    ¬ VertexComplete G P[l - 1] Y ∧ ¬ VertexComplete G P[r + 1] Y

/-- An internal maximal run of `Y`-complete vertices with odd length gives either four consecutive
`Y`-complete vertices or two adjacent `Y`-complete vertices whose other neighbours on the path are
not `Y`-complete. -/
theorem alternatives_of_oddRun {G : SimpleGraph V} {Y : Set V} {P : List V}
    (h : OddRun G Y P) :
    (∃ (j : ℕ) (_h1 : 1 ≤ j) (_h2 : j ≤ P.length - 3),
      VertexComplete G P[j - 1] Y ∧ VertexComplete G P[j] Y ∧
        VertexComplete G P[j + 1] Y ∧ VertexComplete G P[j + 2] Y) ∨
    (∃ (j : ℕ) (_h1 : 1 ≤ j) (_h2 : j ≤ P.length - 3),
      VertexComplete G P[j] Y ∧ VertexComplete G P[j + 1] Y ∧
        ¬ VertexComplete G P[j - 1] Y ∧ ¬ VertexComplete G P[j + 2] Y) := by
  obtain ⟨l, r, hl, hlr, hr, hodd, hc, hleft, hright⟩ := h
  by_cases he : r = l + 1
  · subst r
    exact Or.inr ⟨l, hl, by omega, hc l (by omega) le_rfl (by omega),
      hc (l + 1) (by omega) (by omega) le_rfl, hleft, hright⟩
  · have hthree : l + 3 ≤ r := by
      obtain ⟨d, hd⟩ := hodd
      omega
    refine Or.inl ⟨l + 1, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · exact hc _ (by omega) (by omega) (by omega)
    · exact hc _ (by omega) (by omega) (by omega)
    · exact hc _ (by omega) (by omega) (by omega)
    · exact hc _ (by omega) (by omega) (by omega)

end PaperLib.PerfectGraph
