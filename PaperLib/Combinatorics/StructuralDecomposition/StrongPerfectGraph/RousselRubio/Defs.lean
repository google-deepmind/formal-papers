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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Sets
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.TypeStar

/-!
# Leaps, hats and linking onto a triangle

Let `P` be a path `p₁-⋯-pₙ` of length at least two. A leap for `P` is a pair of nonadjacent vertices
`a, b` such that the neighbours of `a` in `P` are `p₁, p₂, pₙ` and the neighbours of `b` in `P` are
`p₁, pₙ₋₁, pₙ`. For a hole `C` with an edge `uv`, a leap at `uv` is a leap for the path left after
deleting that edge, and a hat at `uv` is a vertex whose only neighbours in `C` are `u` and `v`. A
vertex is linked onto a triangle by three disjoint paths that each end at a vertex of the triangle,
have no edges between them except the triangle edges, and each contain a neighbour of the vertex.
For a set, each path contains a vertex complete to the set. This file defines these notions.

## Main definitions

* `IsLeapForPath`: leaps for a path
* `HasLongLeap`: a set contains a leap for a path of length at least five
* `HasShortAntipath`: an odd antipath between the two interior vertices of a path of length three
* `IsTriangle`: triangles
* `IsTriangleLinkage`: three paths that lead out of a triangle
* `VertexCanBeLinkedOntoTriangle`: a vertex can be linked onto a triangle
* `SetLinkedOntoTriangle`: three paths that link a set onto a triangle
* `IsLeapForHole`: leaps for a hole at an edge
* `IsHatForHole`: hats for a hole at an edge

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The pair `a, b` is a leap for the path `p` of length at least two: `a` and `b` are distinct and
nonadjacent, the neighbours of `a` in `p` are exactly its first, second and last vertices, and the
neighbours of `b` in `p` are exactly its first, second-to-last and last vertices. -/
structure IsLeapForPath (G : SimpleGraph V) (p : List V) (a b : V) : Prop where
  /-- The list `p` is a path. -/
  isPathList : IsPathList G p
  /-- The path has length at least two. -/
  two_le_pathLength : 2 ≤ pathLength p
  /-- The vertices `a` and `b` are distinct. -/
  ne : a ≠ b
  /-- The vertices `a` and `b` are nonadjacent. -/
  not_adj : ¬ G.Adj a b
  /-- The neighbours of `a` in `p` are the first, the second and the last vertex. -/
  left_adj_iff (i : ℕ) (hi : i < p.length) : G.Adj a p[i] ↔ i = 0 ∨ i = 1 ∨ i = p.length - 1
  /-- The neighbours of `b` in `p` are the first, the second-to-last and the last vertex. -/
  right_adj_iff (i : ℕ) (hi : i < p.length) :
    G.Adj b p[i] ↔ i = 0 ∨ i = p.length - 2 ∨ i = p.length - 1

/-- The path `p` has length at least five, and `X` contains a leap for `p`. -/
@[expose] def HasLongLeap (G : SimpleGraph V) (X : Set V) (p : List V) : Prop :=
  5 ≤ pathLength p ∧ ∃ a ∈ X, ∃ b ∈ X, IsLeapForPath G p a b

/-- The path `p` has length three, and its two interior vertices are joined by an odd antipath with
interior in `X`. -/
structure HasShortAntipath (G : SimpleGraph V) (X : Set V) (p : List V) : Prop where
  /-- The path has length three. -/
  pathLength_eq : pathLength p = 3
  /-- An odd antipath with interior in `X` joins the two interior vertices. -/
  exists_antipath : ∃ c d : V, interior p = [c, d] ∧
    ∃ q : List V, IsAntipathFrom G q c d ∧ Odd (pathLength q) ∧ ∀ w ∈ interior q, w ∈ X

/-- An odd antipath with interior in `X` has its interior in every larger set. -/
theorem HasShortAntipath.mono {G : SimpleGraph V} {X Y : Set V} {p : List V}
    (h : HasShortAntipath G X p) (hXY : X ⊆ Y) : HasShortAntipath G Y p := by
  obtain ⟨h3, c, d, hcd, q, hq, hodd, hqX⟩ := h
  exact ⟨h3, c, d, hcd, q, hq, hodd, fun w hw => hXY (hqX w hw)⟩

/-- The set `T` is a triangle: it has three vertices, which are pairwise adjacent. -/
@[expose] def IsTriangle (G : SimpleGraph V) (T : Set V) : Prop :=
  T.ncard = 3 ∧ G.IsClique T

/-- Three pairwise adjacent vertices form a triangle. -/
theorem isTriangle_of_adj {G : SimpleGraph V} {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c)
    (hbc : G.Adj b c) : IsTriangle G {a, b, c} :=
  ⟨Set.ncard_eq_three.mpr ⟨a, b, c, hab.ne, hac.ne, hbc.ne, rfl⟩, by
    simp [SimpleGraph.isClique_insert, hab, hac, hbc]⟩

/-- If `{a, b, c}` is a triangle, then `a`, `b` and `c` are pairwise adjacent. -/
theorem IsTriangle.adj {G : SimpleGraph V} {a b c : V} (h : IsTriangle G {a, b, c}) :
    G.Adj a b ∧ G.Adj a c ∧ G.Adj b c :=
  have ⟨hab, hac, hbc⟩ := ne_of_ncard_triple_eq_three h.1
  ⟨h.2 (by simp) (by simp) hab, h.2 (by simp) (by simp) hac, h.2 (by simp) (by simp) hbc⟩

/-- The paths `P 0, P 1, P 2` lead from the triangle `a 0, a 1, a 2` to vertices with the property
`Q`. The paths are pairwise disjoint, each `P i` has `a i` as an end and has a vertex with the
property `Q`, and the only edge between `P i` and `P j` is `a i a j`. -/
structure IsTriangleLinkage (G : SimpleGraph V) (Q : V → Prop) (a : Fin 3 → V)
    (P : Fin 3 → List V) : Prop where
  /-- The list `P i` is a path. -/
  isPathList (i : Fin 3) : IsPathList G (P i)
  /-- The paths are pairwise disjoint. -/
  disjoint {i j : Fin 3} (hij : i ≠ j) {x : V} (hx : x ∈ P i) : x ∉ P j
  /-- The vertex `a i` is an end of `P i`. -/
  eq_end (i : Fin 3) : (P i).head? = some (a i) ∨ (P i).getLast? = some (a i)
  /-- The only edge between `P i` and `P j` is `a i a j`. -/
  adj_iff {i j : Fin 3} (hij : i ≠ j) {x y : V} (hx : x ∈ P i) (hy : y ∈ P j) :
    G.Adj x y ↔ x = a i ∧ y = a j
  /-- The path `P i` has a vertex with the property `Q`. -/
  exists_mem (i : Fin 3) : ∃ x ∈ P i, Q x

/-- The vertex `v` can be linked onto the triangle `a 0, a 1, a 2`: some three paths lead from the
triangle to neighbours of `v`. -/
@[expose] def VertexCanBeLinkedOntoTriangle (G : SimpleGraph V) (v : V) (a : Fin 3 → V) : Prop :=
  ∃ P : Fin 3 → List V, IsTriangleLinkage G (G.Adj v) a P

/-- The set `X` is linked onto the triangle `a 0, a 1, a 2` by the paths `P 0, P 1, P 2`: each path
has an `X`-complete vertex. -/
@[expose] def SetLinkedOntoTriangle (G : SimpleGraph V) (X : Set V) (a : Fin 3 → V)
    (P : Fin 3 → List V) : Prop :=
  IsTriangleLinkage G (fun x => VertexComplete G x X) a P

/-- The pair `a, b` is a leap for the hole `c` at its edge `uv`, where `v` follows `u` in the cyclic
order of `c`. Deleting the edge `uv` from `G` turns the hole into a path from `v` to `u`, and `a, b`
is a leap for that path. -/
structure IsLeapForHole (G : SimpleGraph V) (c : List V) (u v a b : V) : Prop where
  /-- The list `c` is a hole. -/
  isHoleList : IsHoleList G c
  /-- The hole read from `v` to `u` is a path without the edge `uv`, and `a, b` is a leap for it. -/
  exists_rotate : ∃ i : ℕ, (c.rotate i).head? = some v ∧ (c.rotate i).getLast? = some u ∧
    IsLeapForPath (G.deleteEdges {s(u, v)}) (c.rotate i) a b

/-- The vertex `h` is a hat for the hole `c` at its edge `uv`: `u` and `v` are adjacent vertices of
`c`, and the only neighbours of `h` in `c` are `u` and `v`. -/
structure IsHatForHole (G : SimpleGraph V) (c : List V) (u v h : V) : Prop where
  /-- The list `c` is a hole. -/
  isHoleList : IsHoleList G c
  /-- The vertex `u` is on the hole. -/
  left_mem : u ∈ c
  /-- The vertex `v` is on the hole. -/
  right_mem : v ∈ c
  /-- The vertices `u` and `v` are adjacent. -/
  adj : G.Adj u v
  /-- The hat is adjacent to `u`. -/
  adj_left : G.Adj h u
  /-- The hat is adjacent to `v`. -/
  adj_right : G.Adj h v
  /-- The hat has no other neighbour on the hole. -/
  not_adj : ∀ x ∈ c, x ≠ u → x ≠ v → ¬ G.Adj h x

/-! ### Examples -/

section Examples

/-- The graph of the examples below. The vertices `0, …, 5` form a hole, `6` is adjacent to `0`,
`1` and `5`, and `7` is adjacent to `0`, `4` and `5`. -/
private def leapWitness : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun x y => (y.val < 6 ∧ y.val = x.val + 1) ∨ (x = 0 ∧ y = 5) ∨
    (x = 6 ∧ (y = 0 ∨ y = 1 ∨ y = 5)) ∨ (x = 7 ∧ (y = 0 ∨ y = 4 ∨ y = 5))

private instance : DecidableRel leapWitness.Adj := fun x y => by
  unfold leapWitness; infer_instance

private instance : DecidableRel (leapWitness.deleteEdges {s(5, 0)}).Adj := fun x y =>
  decidable_of_iff (leapWitness.Adj x y ∧ s(x, y) ≠ s(5, 0)) (by simp [SimpleGraph.deleteEdges_adj])

private theorem isPathList_of_forall_fin {G : SimpleGraph (Fin 8)} {p : List (Fin 8)}
    (h : p ≠ [] ∧ p.Nodup ∧
      ∀ i j : Fin p.length, G.Adj p[i] p[j] ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    IsPathList G p :=
  ⟨h.1, h.2.1, fun i j hi hj => h.2.2 ⟨i, hi⟩ ⟨j, hj⟩⟩

private theorem isHoleList_of_forall_fin {G : SimpleGraph (Fin 8)} {c : List (Fin 8)}
    (h : 4 ≤ c.length ∧ c.Nodup ∧ ∀ i j : Fin c.length,
      G.Adj c[i] c[j] ↔ j.val = (i.val + 1) % c.length ∨ i.val = (j.val + 1) % c.length) :
    IsHoleList G c :=
  ⟨h.1, h.2.1, fun i j hi hj => h.2.2 ⟨i, hi⟩ ⟨j, hj⟩⟩

/-- Without the edge between `5` and `0`, the vertices `6` and `7` are a leap for the path
`0-1-2-3-4-5`. -/
private theorem isLeapForPath_leapWitness :
    IsLeapForPath (leapWitness.deleteEdges {s(5, 0)}) [0, 1, 2, 3, 4, 5] 6 7 where
  isPathList := isPathList_of_forall_fin (by decide)
  two_le_pathLength := by decide
  ne := by decide
  not_adj := by decide
  left_adj_iff i hi := by
    have h : ∀ i : Fin 6, (leapWitness.deleteEdges {s(5, 0)}).Adj 6 [0, 1, 2, 3, 4, 5][i] ↔
        i.val = 0 ∨ i.val = 1 ∨ i.val = 5 := by decide
    exact h ⟨i, hi⟩
  right_adj_iff i hi := by
    have h : ∀ i : Fin 6, (leapWitness.deleteEdges {s(5, 0)}).Adj 7 [0, 1, 2, 3, 4, 5][i] ↔
        i.val = 0 ∨ i.val = 4 ∨ i.val = 5 := by decide
    exact h ⟨i, hi⟩

/-- The vertices `6` and `7` are a leap for the path `0-1-2-3-4-5` of length five, after the edge
between `5` and `0` is deleted. -/
example : HasLongLeap (leapWitness.deleteEdges {s(5, 0)}) {6, 7} [0, 1, 2, 3, 4, 5] :=
  ⟨by decide, 6, by simp, 7, by simp, isLeapForPath_leapWitness⟩

/-- With the edge between `5` and `0`, the same two vertices are a leap for the hole. -/
example : IsLeapForHole leapWitness [0, 1, 2, 3, 4, 5] 5 0 6 7 :=
  ⟨isHoleList_of_forall_fin (by decide), 0, rfl, rfl, isLeapForPath_leapWitness⟩

/-- The only neighbours of `7` in the hole `1-2-3-4-5-6-1` are `4` and `5`. -/
example : IsHatForHole leapWitness [1, 2, 3, 4, 5, 6] 4 5 7 :=
  ⟨isHoleList_of_forall_fin (by decide), by decide, by decide, by decide, by decide, by decide,
    by decide⟩

/-- The interior vertices `0` and `5` of the path `1-0-5-4` are joined by the antipath
`0-4-1-5`. -/
example : HasShortAntipath leapWitness {1, 4} [1, 0, 5, 4] :=
  ⟨rfl, 0, 5, rfl, [0, 4, 1, 5], ⟨isPathList_of_forall_fin (by decide), rfl, rfl⟩, by decide,
    by simp [interior]⟩

/-- The vertices `0`, `5` and `6` are pairwise adjacent. -/
example : IsTriangle leapWitness {0, 5, 6} :=
  isTriangle_of_adj (by decide) (by decide) (by decide)

/-- The one-vertex paths `0` and `6` and the path `5-4-3-2` lead from the triangle `0, 5, 6` to
neighbours of `1`. -/
private theorem isTriangleLinkage_leapWitness :
    IsTriangleLinkage leapWitness (leapWitness.Adj 1) ![0, 5, 6] ![[0], [5, 4, 3, 2], [6]] where
  isPathList i := by
    fin_cases i
    all_goals exact isPathList_of_forall_fin (by decide)
  disjoint := by decide
  eq_end := by decide
  adj_iff := by decide
  exists_mem := by decide

/-- The vertex `1` can be linked onto the triangle `0, 5, 6`. -/
example : VertexCanBeLinkedOntoTriangle leapWitness 1 ![0, 5, 6] :=
  ⟨_, isTriangleLinkage_leapWitness⟩

/-- The paths `0`, `5-4-3-2` and `6` link the set `{1}` onto the triangle `0, 5, 6`. -/
example : SetLinkedOntoTriangle leapWitness {1} ![0, 5, 6] ![[0], [5, 4, 3, 2], [6]] :=
  { isTriangleLinkage_leapWitness with
    exists_mem := fun i => by
      obtain ⟨x, hx, h⟩ := isTriangleLinkage_leapWitness.exists_mem i
      exact ⟨x, hx, fun y hy => Set.mem_singleton_iff.mp hy ▸ h.symm⟩ }

end Examples

end PaperLib.PerfectGraph
