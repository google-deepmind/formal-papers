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
# Leaps, hats and linking onto a triangle

Let `P` be a path `p₁-⋯-pₙ` of length at least two. A leap for `P` is a pair of nonadjacent vertices
`a, b` such that the neighbours of `a` in `P` are `p₁, p₂, pₙ` and the neighbours of `b` in `P` are
`p₁, pₙ₋₁, pₙ`. For a hole `C` with an edge `uv`, a leap at `uv` is a leap for the path left after
deleting that edge, and a hat at `uv` is a vertex whose only neighbours in `C` are `u` and `v`. A
vertex or a set is linked onto a triangle by three disjoint paths that end at the triangle and have
no edges between them except the triangle edges. This file defines these notions, which are used
with the Roussel–Rubio lemma.

## Main definitions

* `IsLeapForPath`: leaps for a path
* `IsTriangle`: triangles
* `VertexLinkedOntoTriangle`: three paths that link a vertex onto a triangle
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
@[expose] def IsLeapForPath (G : SimpleGraph V) (p : List V) (a b : V) : Prop :=
  IsPathList G p ∧ 2 ≤ pathLength p ∧
    a ≠ b ∧ ¬ G.Adj a b ∧
    (∀ (i : ℕ) (hi : i < p.length),
        (G.Adj a (p[i]'hi) ↔ (i = 0 ∨ i = 1 ∨ i = p.length - 1))) ∧
    (∀ (i : ℕ) (hi : i < p.length),
        (G.Adj b (p[i]'hi) ↔ (i = 0 ∨ i = p.length - 2 ∨ i = p.length - 1)))

/-- The set `T` is a triangle: it has three vertices, which are pairwise adjacent. -/
@[expose] def IsTriangle (G : SimpleGraph V) (T : Set V) : Prop :=
  T.ncard = 3 ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v

/-- The vertex `v` is linked onto the triangle `{a₁, a₂, a₃}` by the paths `p₁, p₂, p₃`. The paths
are pairwise disjoint, each `pᵢ` has `aᵢ` as an end, the only edge between `pᵢ` and `pⱼ` is `aᵢaⱼ`,
and `v` has a neighbour in each path. -/
@[expose] def VertexLinkedOntoTriangle (G : SimpleGraph V) (v a₁ a₂ a₃ : V)
    (p₁ p₂ p₃ : List V) : Prop :=
  (IsPathList G p₁ ∧ IsPathList G p₂ ∧ IsPathList G p₃) ∧
  ((∀ x ∈ p₁, x ∉ p₂) ∧ (∀ x ∈ p₁, x ∉ p₃) ∧ (∀ x ∈ p₂, x ∉ p₃)) ∧
  ((p₁.head? = some a₁ ∨ p₁.getLast? = some a₁) ∧
    (p₂.head? = some a₂ ∨ p₂.getLast? = some a₂) ∧
    (p₃.head? = some a₃ ∨ p₃.getLast? = some a₃)) ∧
  ((∀ x ∈ p₁, ∀ y ∈ p₂, (G.Adj x y ↔ (x = a₁ ∧ y = a₂))) ∧
    (∀ x ∈ p₁, ∀ y ∈ p₃, (G.Adj x y ↔ (x = a₁ ∧ y = a₃))) ∧
    (∀ x ∈ p₂, ∀ y ∈ p₃, (G.Adj x y ↔ (x = a₂ ∧ y = a₃)))) ∧
  ((∃ x ∈ p₁, G.Adj v x) ∧ (∃ x ∈ p₂, G.Adj v x) ∧ (∃ x ∈ p₃, G.Adj v x))

/-- Some three paths link the vertex `v` onto the triangle `{a₁, a₂, a₃}`. -/
@[expose] def VertexCanBeLinkedOntoTriangle (G : SimpleGraph V) (v a₁ a₂ a₃ : V) : Prop :=
  ∃ p₁ p₂ p₃ : List V, VertexLinkedOntoTriangle G v a₁ a₂ a₃ p₁ p₂ p₃

/-- The set `X` is linked onto the triangle `{a₁, a₂, a₃}` by the paths `p₁, p₂, p₃`. The paths
satisfy the same conditions as for a vertex, except that each path must contain an `X`-complete
vertex. -/
@[expose] def SetLinkedOntoTriangle (G : SimpleGraph V) (X : Set V) (a₁ a₂ a₃ : V)
    (p₁ p₂ p₃ : List V) : Prop :=
  (IsPathList G p₁ ∧ IsPathList G p₂ ∧ IsPathList G p₃) ∧
  ((∀ x ∈ p₁, x ∉ p₂) ∧ (∀ x ∈ p₁, x ∉ p₃) ∧ (∀ x ∈ p₂, x ∉ p₃)) ∧
  ((p₁.head? = some a₁ ∨ p₁.getLast? = some a₁) ∧
    (p₂.head? = some a₂ ∨ p₂.getLast? = some a₂) ∧
    (p₃.head? = some a₃ ∨ p₃.getLast? = some a₃)) ∧
  ((∀ x ∈ p₁, ∀ y ∈ p₂, (G.Adj x y ↔ (x = a₁ ∧ y = a₂))) ∧
    (∀ x ∈ p₁, ∀ y ∈ p₃, (G.Adj x y ↔ (x = a₁ ∧ y = a₃))) ∧
    (∀ x ∈ p₂, ∀ y ∈ p₃, (G.Adj x y ↔ (x = a₂ ∧ y = a₃)))) ∧
  ((∃ x ∈ p₁, VertexComplete G x X) ∧ (∃ x ∈ p₂, VertexComplete G x X) ∧
    (∃ x ∈ p₃, VertexComplete G x X))

/-- The "can be linked" form: some choice of the three paths witnesses
`SetLinkedOntoTriangle`.  As above, anticonnectedness of `X` is left to the
surrounding statement. -/
private def SetCanBeLinkedOntoTriangle (G : SimpleGraph V) (X : Set V) (a₁ a₂ a₃ : V) :
    Prop :=
  ∃ p₁ p₂ p₃ : List V, SetLinkedOntoTriangle G X a₁ a₂ a₃ p₁ p₂ p₃

/-- The pair `a, b` is a leap for the hole `c` at its edge `uv`, where `v` follows `u` in the cyclic
order of `c`. Deleting the edge `uv` from `G` turns the hole into a path from `v` to `u`, and `a, b`
is a leap for that path. -/
@[expose] def IsLeapForHole (G : SimpleGraph V) (c : List V) (u v a b : V) : Prop :=
  IsHoleList G c ∧
    ∃ i : ℕ, (c.rotate i).head? = some v ∧ (c.rotate i).getLast? = some u ∧
      IsLeapForPath (G.deleteEdges {s(u, v)}) (c.rotate i) a b

/-- The vertex `h` is a hat for the hole `c` at its edge `uv`: `u` and `v` are adjacent vertices of
`c`, and the only neighbours of `h` in `c` are `u` and `v`. -/
@[expose] def IsHatForHole (G : SimpleGraph V) (c : List V) (u v h : V) : Prop :=
  IsHoleList G c ∧ u ∈ c ∧ v ∈ c ∧ G.Adj u v ∧
    G.Adj h u ∧ G.Adj h v ∧
    (∀ x ∈ c, x ≠ u → x ≠ v → ¬ G.Adj h x)

/-- The index `i` is in range for the path `p` and `p[i]` is complete to `X`. -/
@[expose] def CompleteAtIndex {V : Type*} (G : SimpleGraph V) (X : Set V) (p : List V) (i : ℕ) :
    Prop :=
  ∃ hi : i < p.length, VertexComplete G (p[i]'hi) X

end PaperLib.PerfectGraph
