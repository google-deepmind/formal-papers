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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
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

* `IsSpider`: three paths to a common centre
* `IsTriangleLegs`: three paths hanging from a triangle
* `IsThroughPath`: a path between two terminals through the third set

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The set `F` is a spider with centre `u`: three paths in `F` run from vertices `v i ∈ N i` to
`u`, and apart from `u` they are disjoint with no edges between them. -/
structure IsSpider (G : SimpleGraph V) (F : Set V) (N : Fin 3 → Set V)
    (v : Fin 3 → V) (u : V) (P : Fin 3 → List V) : Prop where
  /-- The vertex `v i` lies in `N i`. -/
  mem : ∀ i, v i ∈ N i
  /-- The vertex `v i` is the only vertex of `F` in `N i`. -/
  eq_of_mem : ∀ i, ∀ w ∈ F, w ∈ N i → w = v i
  /-- The centre is different from the three ends `v i`. -/
  centre_ne : ∀ i, u ≠ v i
  /-- The leg `P i` is a path from `v i` to the centre. -/
  isPathFrom : ∀ i, IsPathFrom G (P i) (v i) u
  /-- The legs lie in `F`. -/
  subset : ∀ i, ∀ w ∈ P i, w ∈ F
  /-- Two vertices of different legs that are both different from `u` are distinct and nonadjacent.
  -/
  ne_and_not_adj : ∀ i j, i ≠ j → ∀ a ∈ P i, ∀ b ∈ P j, a ≠ u → b ≠ u → a ≠ b ∧ ¬ G.Adj a b

/-- The set `F` is a triangle with legs: three disjoint paths in `F` run from vertices `v i ∈ N i`
to the vertices `u i` of a triangle, and the edges of the triangle are the only edges between them.
A leg may have only one vertex. -/
structure IsTriangleLegs (G : SimpleGraph V) (F : Set V) (N : Fin 3 → Set V)
    (v u : Fin 3 → V) (P : Fin 3 → List V) : Prop where
  /-- The vertex `v i` lies in `N i`. -/
  mem : ∀ i, v i ∈ N i
  /-- The vertex `v i` is the only vertex of `F` in `N i`. -/
  eq_of_mem : ∀ i, ∀ w ∈ F, w ∈ N i → w = v i
  /-- The leg `P i` is a path from `v i` to the triangle vertex `u i`. -/
  isPathFrom : ∀ i, IsPathFrom G (P i) (v i) (u i)
  /-- The legs lie in `F`. -/
  subset : ∀ i, ∀ w ∈ P i, w ∈ F
  /-- Different legs are disjoint. -/
  ne : ∀ i j, i ≠ j → ∀ a ∈ P i, ∀ b ∈ P j, a ≠ b
  /-- The only edge between the legs `P i` and `P j` is the triangle edge `u i u j`. -/
  adj_iff : ∀ i j, i ≠ j → ∀ a ∈ P i, ∀ b ∈ P j, (G.Adj a b ↔ a = u i ∧ b = u j)

/-- The set `F` is a through-path for the distinct indices `i, j, k`: a path `P` in `F` joins the
only vertex `a` of `F` in `N i` to the only vertex `b` of `F` in `N j`, and `P` meets `N k`. -/
structure IsThroughPath (G : SimpleGraph V) (F : Set V) (N : Fin 3 → Set V)
    (i j k : Fin 3) (P : List V) (a b : V) : Prop where
  /-- The indices `i` and `j` of the ends are different. -/
  ends_ne : i ≠ j
  /-- The index `i` of the first end is different from `k`. -/
  first_ne : i ≠ k
  /-- The index `j` of the last end is different from `k`. -/
  last_ne : j ≠ k
  /-- The list `P` is a path from `a` to `b`. -/
  isPathFrom : IsPathFrom G P a b
  /-- The path lies in `F`. -/
  subset : ∀ w ∈ P, w ∈ F
  /-- The first vertex lies in `N i`. -/
  first_mem : a ∈ N i
  /-- The last vertex lies in `N j`. -/
  last_mem : b ∈ N j
  /-- The first vertex is the only vertex of `F` in `N i`. -/
  eq_first : ∀ w ∈ F, w ∈ N i → w = a
  /-- The last vertex is the only vertex of `F` in `N j`. -/
  eq_last : ∀ w ∈ F, w ∈ N j → w = b
  /-- Some vertex of the path lies in `N k`. -/
  exists_mem : ∃ w ∈ P, w ∈ N k

/-! ### Examples -/

/-- The star with leaves `1, 2, 3` is a spider for the three one-vertex sets of its leaves. -/
example : IsSpider (SimpleGraph.starGraph (0 : Fin 4)) Set.univ (fun i => {i.succ}) Fin.succ 0
    fun i => [i.succ, 0] where
  mem _ := rfl
  eq_of_mem _ _ _ h := h
  centre_ne i := (Fin.succ_ne_zero i).symm
  isPathFrom i := isPathFrom_pair (by simp)
  subset _ _ _ := Set.mem_univ _
  ne_and_not_adj i j hij a ha b hb ha0 hb0 := by
    obtain rfl : a = i.succ := by simpa [ha0] using ha
    obtain rfl : b = j.succ := by simpa [hb0] using hb
    simp [hij]

/-- A triangle is a triangle with legs that have one vertex each. -/
example : IsTriangleLegs (⊤ : SimpleGraph (Fin 3)) Set.univ (fun i => {i}) id id
    fun i => [i] where
  mem _ := rfl
  eq_of_mem _ _ _ h := h
  isPathFrom i := isPathFrom_singleton _ i
  subset _ _ _ := Set.mem_univ _
  ne i j hij a ha b hb := by simp_all
  adj_iff i j hij a ha b hb := by simp_all

/-- One edge is a through-path if the third set contains one of its ends. -/
example : IsThroughPath (⊤ : SimpleGraph (Fin 2)) Set.univ ![{0}, {1}, {0}] 0 1 2 [0, 1] 0 1 where
  ends_ne := by decide
  first_ne := by decide
  last_ne := by decide
  isPathFrom := isPathFrom_pair (by decide)
  subset _ _ := Set.mem_univ _
  first_mem := rfl
  last_mem := rfl
  eq_first _ _ h := h
  eq_last _ _ h := h
  exists_mem := ⟨0, by simp, rfl⟩

end PaperLib.PerfectGraph
