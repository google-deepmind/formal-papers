/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.SimpleGraph.VertexCritical
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import Mathlib.Tactic.TypeStar

/-!
# Double diamonds and cubes

A double diamond is the graph on eight vertices `a₁, …, a₄, b₁, …, b₄` in which all pairs of `aᵢ`
are adjacent except `a₃a₄`, all pairs of `bᵢ` are adjacent except `b₃b₄`, and `aᵢbᵢ` is an edge for
each `i`. A cube is a quadruple `(A, B, C, D)` of disjoint nonempty sets with `A` complete to `C`,
`B` complete to `D`, `A` anticomplete to `D` and `B` anticomplete to `C`, such that `(A, B)` is
square-connected and `(C, D)` is antisquare-connected. This file defines these notions, maximal
cubes, and the minor and major vertices for a cube.

## Main definitions

* `IsDoubleDiamond`: eight vertices that induce a double diamond
* `IsSquareIn`: a hole of length four with two vertices in each of two sets
* `SquareConnected`: pairs of sets in which squares link every split of either side
* `AntisquareConnected`: square-connected pairs of the complement
* `IsCube`: cubes
* `MaximalCube`: cubes not contained in a larger cube
* `MinorForCube`: minor vertices for a cube
* `MajorForCube`: major vertices for a cube

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The eight distinct vertices `a₁, …, a₄, b₁, …, b₄` induce a double diamond: all pairs of `aᵢ`
are adjacent except `a₃a₄`, all pairs of `bᵢ` are adjacent except `b₃b₄`, each `aᵢ` is adjacent to
`bᵢ`, and there are no other edges among them. -/
@[mk_iff isDoubleDiamond_def]
structure IsDoubleDiamond (G : SimpleGraph V) (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : V) : Prop where
  /-- The eight vertices are distinct. -/
  nodup : ([a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄] : List V).Nodup
  /-- Every two of the `aᵢ` are adjacent except `a₃` and `a₄`. -/
  adj_a : G.Adj a₁ a₂ ∧ G.Adj a₁ a₃ ∧ G.Adj a₁ a₄ ∧ G.Adj a₂ a₃ ∧ G.Adj a₂ a₄ ∧ ¬ G.Adj a₃ a₄
  /-- Every two of the `bᵢ` are adjacent except `b₃` and `b₄`. -/
  adj_b : G.Adj b₁ b₂ ∧ G.Adj b₁ b₃ ∧ G.Adj b₁ b₄ ∧ G.Adj b₂ b₃ ∧ G.Adj b₂ b₄ ∧ ¬ G.Adj b₃ b₄
  /-- The vertices `aᵢ` and `bᵢ` are adjacent. -/
  adj_a_b : G.Adj a₁ b₁ ∧ G.Adj a₂ b₂ ∧ G.Adj a₃ b₃ ∧ G.Adj a₄ b₄
  /-- The vertices `aᵢ` and `bⱼ` are not adjacent if `i ≠ j`. -/
  not_adj_a_b : ¬ G.Adj a₁ b₂ ∧ ¬ G.Adj a₁ b₃ ∧ ¬ G.Adj a₁ b₄ ∧ ¬ G.Adj a₂ b₁ ∧ ¬ G.Adj a₂ b₃ ∧
    ¬ G.Adj a₂ b₄ ∧ ¬ G.Adj a₃ b₁ ∧ ¬ G.Adj a₃ b₂ ∧ ¬ G.Adj a₃ b₄ ∧ ¬ G.Adj a₄ b₁ ∧
    ¬ G.Adj a₄ b₂ ∧ ¬ G.Adj a₄ b₃

/-- The list `[a₁, b₁, b₂, a₂]` is a hole of length four with `a₁, a₂ ∈ A` and `b₁, b₂ ∈ B`. This is
a square in `(A, B)`. -/
structure IsSquareIn (G : SimpleGraph V) (A B : Set V) (a₁ b₁ b₂ a₂ : V) : Prop where
  /-- The four vertices form a hole in the given order. -/
  isHoleList : IsHoleList G [a₁, b₁, b₂, a₂]
  /-- The first vertex lies in `A`. -/
  a₁_mem : a₁ ∈ A
  /-- The last vertex lies in `A`. -/
  a₂_mem : a₂ ∈ A
  /-- The second vertex lies in `B`. -/
  b₁_mem : b₁ ∈ B
  /-- The third vertex lies in `B`. -/
  b₂_mem : b₂ ∈ B

/-- The pair `(A, B)` is square-connected: both sets have at least two vertices, and for every
partition of `A` or of `B` into two nonempty sets, some square of `(A, B)` crosses the partition. -/
structure SquareConnected (G : SimpleGraph V) (A B : Set V) : Prop where
  /-- The set `A` has at least two vertices. -/
  nontrivial_left : A.Nontrivial
  /-- The set `B` has at least two vertices. -/
  nontrivial_right : B.Nontrivial
  /-- For every partition of `A` into nonempty sets `X` and `Y`, some square `a₁-b₁-b₂-a₂` has
  `a₁ ∈ X` and `a₂ ∈ Y`. -/
  exists_square_of_union_left : ∀ X Y : Set V, X ∪ Y = A → Disjoint X Y → X.Nonempty →
    Y.Nonempty → ∃ a₁ b₁ b₂ a₂ : V, IsSquareIn G A B a₁ b₁ b₂ a₂ ∧ a₁ ∈ X ∧ a₂ ∈ Y
  /-- For every partition of `B` into nonempty sets `X` and `Y`, some square `a₁-b₁-b₂-a₂` has
  `b₁ ∈ X` and `b₂ ∈ Y`. -/
  exists_square_of_union_right : ∀ X Y : Set V, X ∪ Y = B → Disjoint X Y → X.Nonempty →
    Y.Nonempty → ∃ a₁ b₁ b₂ a₂ : V, IsSquareIn G A B a₁ b₁ b₂ a₂ ∧ b₁ ∈ X ∧ b₂ ∈ Y

/-- The pair `(A, B)` is antisquare-connected: it is square-connected in the complement `Gᶜ`. -/
@[expose] def AntisquareConnected (G : SimpleGraph V) (A B : Set V) : Prop :=
  SquareConnected Gᶜ A B

/-- The quadruple `(A, B, C, D)` is a cube: the four sets are nonempty and pairwise disjoint, `A` is
complete to `C`, `B` is complete to `D`, `A` is anticomplete to `D`, `B` is anticomplete to `C`,
`(A, B)` is square-connected, and `(C, D)` is antisquare-connected. -/
structure IsCube (G : SimpleGraph V) (A B C D : Set V) : Prop where
  /-- The sets `A` and `B` are disjoint. -/
  disjoint_A_B : Disjoint A B
  /-- The sets `A` and `C` are disjoint. -/
  disjoint_A_C : Disjoint A C
  /-- The sets `A` and `D` are disjoint. -/
  disjoint_A_D : Disjoint A D
  /-- The sets `B` and `C` are disjoint. -/
  disjoint_B_C : Disjoint B C
  /-- The sets `B` and `D` are disjoint. -/
  disjoint_B_D : Disjoint B D
  /-- The sets `C` and `D` are disjoint. -/
  disjoint_C_D : Disjoint C D
  /-- The set `A` is nonempty. -/
  nonempty_A : A.Nonempty
  /-- The set `B` is nonempty. -/
  nonempty_B : B.Nonempty
  /-- The set `C` is nonempty. -/
  nonempty_C : C.Nonempty
  /-- The set `D` is nonempty. -/
  nonempty_D : D.Nonempty
  /-- The set `A` is complete to `C`. -/
  complete_A_C : G.IsCompleteBetween A C
  /-- The set `B` is complete to `D`. -/
  complete_B_D : G.IsCompleteBetween B D
  /-- The set `A` is anticomplete to `D`. -/
  anticomplete_A_D : G.IsAntiCompleteBetween A D
  /-- The set `B` is anticomplete to `C`. -/
  anticomplete_B_C : G.IsAntiCompleteBetween B C
  /-- The pair `(A, B)` is square-connected. -/
  squareConnected : SquareConnected G A B
  /-- The pair `(C, D)` is antisquare-connected. -/
  antisquareConnected : AntisquareConnected G C D

/-- The cube `(A, B, C, D)` is maximal: every cube that contains it componentwise is equal to it. -/
structure MaximalCube (G : SimpleGraph V) (A B C D : Set V) : Prop extends IsCube G A B C D where
  /-- A cube that contains `(A, B, C, D)` componentwise is equal to it. -/
  eq_of_subset {A' B' C' D' : Set V} : IsCube G A' B' C' D' → A ⊆ A' → B ⊆ B' → C ⊆ C' → D ⊆ D' →
    A = A' ∧ B = B' ∧ C = C' ∧ D = D'

/-- The vertex `v` is minor for the cube: it lies outside `A ∪ B ∪ C ∪ D`, its neighbours there lie
inside one of `A ∪ B`, `C ∪ D`, `A ∪ C` and `B ∪ D`, and its neighbours in `A ∪ C` are complete to
its neighbours in `B ∪ D`. -/
@[mk_iff minorForCube_def]
structure MinorForCube (G : SimpleGraph V) (A B C D : Set V) (v : V) : Prop where
  /-- The vertex lies outside the cube. -/
  notMem : v ∉ A ∪ B ∪ C ∪ D
  /-- The neighbours in the cube lie inside one of `A ∪ B`, `C ∪ D`, `A ∪ C` and `B ∪ D`. -/
  subset_or : G.neighborSet v ∩ (A ∪ B ∪ C ∪ D) ⊆ A ∪ B ∨
    G.neighborSet v ∩ (A ∪ B ∪ C ∪ D) ⊆ C ∪ D ∨ G.neighborSet v ∩ (A ∪ B ∪ C ∪ D) ⊆ A ∪ C ∨
    G.neighborSet v ∩ (A ∪ B ∪ C ∪ D) ⊆ B ∪ D
  /-- The neighbours in `A ∪ C` are complete to the neighbours in `B ∪ D`. -/
  isCompleteBetween : G.IsCompleteBetween (G.neighborSet v ∩ (A ∪ B ∪ C ∪ D) ∩ (A ∪ C))
    (G.neighborSet v ∩ (A ∪ B ∪ C ∪ D) ∩ (B ∪ D))

/-- The vertex `v` is major for the cube: it lies outside `A ∪ B ∪ C ∪ D`, it is complete to one of
`A ∪ B`, `C ∪ D`, `A ∪ D` and `B ∪ C`, and its nonneighbours in `A ∪ D` are anticomplete to its
nonneighbours in `B ∪ C`. -/
@[mk_iff majorForCube_def]
structure MajorForCube (G : SimpleGraph V) (A B C D : Set V) (v : V) : Prop where
  /-- The vertex lies outside the cube. -/
  notMem : v ∉ A ∪ B ∪ C ∪ D
  /-- The neighbours in the cube contain one of `A ∪ B`, `C ∪ D`, `A ∪ D` and `B ∪ C`. -/
  subset_or : A ∪ B ⊆ G.neighborSet v ∩ (A ∪ B ∪ C ∪ D) ∨
    C ∪ D ⊆ G.neighborSet v ∩ (A ∪ B ∪ C ∪ D) ∨ A ∪ D ⊆ G.neighborSet v ∩ (A ∪ B ∪ C ∪ D) ∨
    B ∪ C ⊆ G.neighborSet v ∩ (A ∪ B ∪ C ∪ D)
  /-- The nonneighbours in `A ∪ D` are anticomplete to the nonneighbours in `B ∪ C`. -/
  isAntiCompleteBetween :
    G.IsAntiCompleteBetween ((A ∪ D) \ (G.neighborSet v ∩ (A ∪ B ∪ C ∪ D)))
      ((B ∪ C) \ (G.neighborSet v ∩ (A ∪ B ∪ C ∪ D)))

/-- A square of `(A, B)` is a square of any pair of larger sets. -/
theorem IsSquareIn.mono {G : SimpleGraph V} {A B A' B' : Set V} (hA : A ⊆ A') (hB : B ⊆ B')
    {a₁ b₁ b₂ a₂ : V} (h : IsSquareIn G A B a₁ b₁ b₂ a₂) : IsSquareIn G A' B' a₁ b₁ b₂ a₂ :=
  ⟨h.isHoleList, hA h.a₁_mem, hA h.a₂_mem, hB h.b₁_mem, hB h.b₂_mem⟩

/-- If `a₁-b₁-b₂-a₂-a₁` is a hole, then `({a₁, a₂}, {b₁, b₂})` is square-connected. The hole, read
in one of its two directions, crosses the partition of either set into two single vertices. -/
theorem IsHoleList.squareConnected_pair {G : SimpleGraph V} {a₁ b₁ b₂ a₂ : V}
    (h : IsHoleList G [a₁, b₁, b₂, a₂]) : SquareConnected G {a₁, a₂} {b₁, b₂} := by
  have hs₁ : IsSquareIn G {a₁, a₂} {b₁, b₂} a₁ b₁ b₂ a₂ := ⟨h, by simp, by simp, by simp, by simp⟩
  have hs₂ : IsSquareIn G {a₁, a₂} {b₁, b₂} a₂ b₂ b₁ a₁ :=
    ⟨by simpa using h.reverse, by simp, by simp, by simp, by simp⟩
  have hnodup := h.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
  obtain ⟨⟨-, -, ha⟩, ⟨hb, -⟩, -⟩ := hnodup
  refine ⟨⟨a₁, by simp, a₂, by simp, ha⟩, ⟨b₁, by simp, b₂, by simp, hb⟩, ?_, ?_⟩ <;>
  · rintro X Y hXY hd ⟨x, hx⟩ ⟨y, hy⟩
    have hxy : x ≠ y := hd.ne_of_mem hx hy
    have hx' : x ∈ X ∪ Y := Or.inl hx
    have hy' : y ∈ X ∪ Y := Or.inr hy
    rw [hXY] at hx' hy'
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
      first
        | exact absurd rfl hxy
        | exact ⟨_, _, _, _, hs₁, hx, hy⟩
        | exact ⟨_, _, _, _, hs₂, hx, hy⟩

/-! ### Examples -/

section Examples

/-- The graph used in the double diamond witness below: the diamonds on `0, 1, 2, 3` and on
`4, 5, 6, 7`, missing the edges `23` and `67`, joined by the matching `04, 15, 26, 37`. -/
private def doubleDiamondWitness : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7),
      (0, 4), (1, 5), (2, 6), (3, 7)]

private instance : DecidableRel doubleDiamondWitness.Adj := fun x y => by
  unfold doubleDiamondWitness; infer_instance

/-- The two diamonds joined by a perfect matching form a double diamond. -/
example : IsDoubleDiamond doubleDiamondWitness 0 1 2 3 4 5 6 7 := by
  rw [isDoubleDiamond_def]
  decide

/-- The graph used in the cube witnesses below. The square `0-2-3-1`, the antisquare `4-6-7-5`
(whose only edges are `47` and `56`), the pairs `{0, 1}` complete to `{4, 5}`, and `{2, 3}` complete
to `{6, 7}` form a cube. The vertex `8` is isolated, and the vertex `9` is adjacent to the vertices
of the cube. -/
private def cubeWitness : SimpleGraph (Fin 10) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ [(0, 1), (0, 2), (1, 3), (2, 3), (4, 7), (5, 6),
    (0, 4), (0, 5), (1, 4), (1, 5), (2, 6), (2, 7), (3, 6), (3, 7),
    (9, 0), (9, 1), (9, 2), (9, 3), (9, 4), (9, 5), (9, 6), (9, 7)]

private instance : DecidableRel cubeWitness.Adj := fun x y => by
  unfold cubeWitness; infer_instance

/-- The square `0-2-3-1` makes `({0, 1}, {2, 3})` square-connected. -/
private theorem squareConnected_cubeWitness : SquareConnected cubeWitness {0, 1} {2, 3} :=
  IsHoleList.squareConnected_pair <| isHoleList_four (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- The antisquare `4-6-7-5` makes `({4, 5}, {6, 7})` antisquare-connected. -/
private theorem antisquareConnected_cubeWitness : AntisquareConnected cubeWitness {4, 5} {6, 7} :=
  IsHoleList.squareConnected_pair <| isHoleList_four (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- The sets `{0, 1}`, `{2, 3}`, `{4, 5}` and `{6, 7}` form a cube. -/
private theorem isCube_cubeWitness : IsCube cubeWitness {0, 1} {2, 3} {4, 5} {6, 7} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨0, by simp⟩, ⟨2, by simp⟩, ⟨4, by simp⟩, ⟨6, by simp⟩, ?_, ?_,
    ?_, ?_, squareConnected_cubeWitness, antisquareConnected_cubeWitness⟩
  any_goals (rw [Set.disjoint_left]; decide)
  all_goals (intro v hv w hw; revert v w; decide)

/-- In `cubeWitness`, the cube `({0, 1}, {2, 3}, {4, 5}, {6, 7})` is maximal: each of its four sets
consists of all vertices with the right neighbours in the two sets to which it is complete or
anticomplete. -/
example : MaximalCube cubeWitness {0, 1} {2, 3} {4, 5} {6, 7} := by
  refine ⟨isCube_cubeWitness, fun h hA hB hC hD => ?_⟩
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff] at hA hB hC hD
  refine ⟨subset_antisymm ?_ fun x hx => ?_, subset_antisymm ?_ fun x hx => ?_,
    subset_antisymm ?_ fun x hx => ?_, subset_antisymm ?_ fun x hx => ?_⟩
  any_goals simpa only [Set.insert_subset_iff, Set.singleton_subset_iff]
  · have := And.intro (h.complete_A_C hx hC.1)
      (And.intro (h.complete_A_C hx hC.2) (h.anticomplete_A_D hx hD.1))
    clear hx; revert x; decide
  · have := And.intro (h.complete_B_D hx hD.1)
      (And.intro (h.complete_B_D hx hD.2) (h.anticomplete_B_C hx hC.1))
    clear hx; revert x; decide
  · have := And.intro (h.complete_A_C hA.1 hx)
      (And.intro (h.complete_A_C hA.2 hx) (h.anticomplete_B_C hB.1 hx))
    clear hx; revert x; decide
  · have := And.intro (h.complete_B_D hB.1 hx)
      (And.intro (h.complete_B_D hB.2 hx) (h.anticomplete_A_D hA.1 hx))
    clear hx; revert x; decide

/-- In `cubeWitness`, the isolated vertex `8` is minor for the cube. -/
example : MinorForCube cubeWitness {0, 1} {2, 3} {4, 5} {6, 7} 8 :=
  ⟨by decide, Or.inl fun x hx => absurd hx.1 (by revert x; decide),
    fun x hx => absurd hx.1.1 (by revert x; decide)⟩

/-- In `cubeWitness`, the vertex `9` is adjacent to all vertices of the cube, so it is major for the
cube. -/
example : MajorForCube cubeWitness {0, 1} {2, 3} {4, 5} {6, 7} 9 :=
  ⟨by decide, Or.inl fun x hx => ⟨by revert x; decide, by revert x; decide⟩,
    fun x hx => absurd hx.2 (by revert x; decide)⟩

end Examples

end PaperLib.PerfectGraph
