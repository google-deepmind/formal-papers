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
import Mathlib.Tactic.TypeStar

/-!
# Three shapes of a minimal connector

Let `F` be a set of vertices and `N 0, N 1, N 2` three sets. This file defines three shapes that `F`
can have. In a spider, each `N i` meets `F` in one vertex `v i`, and three paths from the vertices
`v i` to a common centre `u` meet only at `u` and have no edges between them elsewhere. In a
triangle with legs, each `N i` meets `F` in one vertex `v i`, and three disjoint paths from the
vertices `v i` to vertices `u i` have no edges between them except the edges of the triangle on the
`u i`. In a through-path, two of the sets meet `F` in single vertices, which are joined by a path in
`F` that contains a vertex of the third set.

## Main definitions

* `Spider`: three paths to a common centre
* `TriangleLegs`: three paths hanging from a triangle
* `ThroughPath`: a path between two terminals through the third set

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The set `F` is a spider with centre `u`. Each `N i` meets `F` only in `v i`, the centre `u`
differs from every `v i`, and each `P i` is a path in `F` from `v i` to `u`. Two vertices of
different paths that are both different from `u` are distinct and nonadjacent. -/
@[expose] def Spider (G : SimpleGraph V) (F : Set V) (N : Fin 3 → Set V)
    (v : Fin 3 → V) (u : V) (P : Fin 3 → List V) : Prop :=
  (∀ i : Fin 3, v i ∈ N i) ∧
  (∀ i : Fin 3, ∀ w ∈ F, w ∈ N i → w = v i) ∧
  (∀ i : Fin 3, u ≠ v i) ∧
  (∀ i : Fin 3, IsPathFrom G (P i) (v i) u) ∧
  (∀ i : Fin 3, ∀ w ∈ P i, w ∈ F) ∧
  (∀ i j : Fin 3, i ≠ j → ∀ a ∈ P i, ∀ b ∈ P j, a ≠ u → b ≠ u → a ≠ b ∧ ¬ G.Adj a b)

/-- The set `F` is a triangle with legs. Each `N i` meets `F` only in `v i`, and each `P i` is a
path in `F` from `v i` to `u i`, possibly with one vertex. Different paths are disjoint, and the
only edge between `P i` and `P j` is `u i u j`, which is present. -/
@[expose] def TriangleLegs (G : SimpleGraph V) (F : Set V) (N : Fin 3 → Set V)
    (v u : Fin 3 → V) (P : Fin 3 → List V) : Prop :=
  (∀ i : Fin 3, v i ∈ N i) ∧
  (∀ i : Fin 3, ∀ w ∈ F, w ∈ N i → w = v i) ∧
  (∀ i : Fin 3, IsPathFrom G (P i) (v i) (u i)) ∧
  (∀ i : Fin 3, ∀ w ∈ P i, w ∈ F) ∧
  (∀ i j : Fin 3, i ≠ j → ∀ a ∈ P i, ∀ b ∈ P j, a ≠ b) ∧
  (∀ i j : Fin 3, i ≠ j → ∀ a ∈ P i, ∀ b ∈ P j, (G.Adj a b ↔ (a = u i ∧ b = u j)))

/-- The set `F` is a through-path for the distinct indices `i, j, k`. The path `P` lies in `F` and
runs from `a` to `b`, where `a` is the only vertex of `F` in `N i` and `b` is the only vertex of `F`
in `N j`. Some vertex of `P` lies in `N k`. -/
@[expose] def ThroughPath (G : SimpleGraph V) (F : Set V) (N : Fin 3 → Set V)
    (i j k : Fin 3) (P : List V) (a b : V) : Prop :=
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
  IsPathFrom G P a b ∧
  (∀ w ∈ P, w ∈ F) ∧
  a ∈ N i ∧ b ∈ N j ∧
  (∀ w ∈ F, w ∈ N i → w = a) ∧
  (∀ w ∈ F, w ∈ N j → w = b) ∧
  (∃ w ∈ P, w ∈ N k)

end PaperLib.PerfectGraph
