/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
public import Mathlib.Data.Fin.VecNotation
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.RungReplacement.RungReplacementMajorNeighbours
import Mathlib.Tactic.TypeStar

/-!
# Rung replacement in a prism

This file states the rung replacement theorem. If the first path of a prism with even paths is
replaced by another path to the same bottom vertex, a vertex with two neighbours in each old
triangle still has two neighbours in the new top triangle.

## Main results

* `two_le_neighbours_of_rung_replacement`: a major vertex keeps two neighbours after a rung
  replacement

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 7.4)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge and let paths `P₁, P₂, P₃` of even length at least two form a prism with
triangles `A = {a₁, a₂, a₃}` and `B = {b₁, b₂, b₃}`. Let `P₁'` be a path from `a₁'` to `b₁` such
that `P₁', P₂, P₃` also form a prism. If `y` has at least two neighbours in `A` and in `B`, then it
has at least two neighbours in `{a₁', a₂, a₃}`. -/
theorem two_le_neighbours_of_rung_replacement [Finite V] (G : SimpleGraph V) (hG : IsBerge G) (a b
    : Fin 3 → V)
    (P₁ P₂ P₃ : List V)
    (hprism : FormPrism G a b P₁ P₂ P₃)
    (heven₂ : Even (pathLength P₂))
    (heven₃ : Even (pathLength P₃))
    (hlen₂ : 2 ≤ pathLength P₂) (hlen₃ : 2 ≤ pathLength P₃)
    (a₁' : V) (P₁' : List V)
    (hprism' : FormPrism G ![a₁', a 1, a 2] b P₁' P₂ P₃)
    (y : V) (hy : MajorForPrism G a b y) :
    2 ≤ (({a₁', a 1, a 2} : Set V) ∩ G.neighborSet y).ncard := by
  classical
  have := Fintype.ofFinite V
  exact replacement_neighbors
    (R := ![P₁, P₂, P₃]) hG hprism heven₂ heven₃ hlen₂ hlen₃ hprism' hy

end PaperLib.PerfectGraph
