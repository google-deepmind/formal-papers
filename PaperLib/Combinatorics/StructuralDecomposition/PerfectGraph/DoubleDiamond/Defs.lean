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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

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
* `IsSquare`: a hole of length four with two vertices in each of two sets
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
@[expose] def IsDoubleDiamond (G : SimpleGraph V) (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : V) : Prop :=
  ([a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄] : List V).Nodup ∧
    -- every two `aᵢ`'s are adjacent except `a₃a₄`
    (G.Adj a₁ a₂ ∧ G.Adj a₁ a₃ ∧ G.Adj a₁ a₄ ∧ G.Adj a₂ a₃ ∧ G.Adj a₂ a₄ ∧
      ¬ G.Adj a₃ a₄) ∧
    -- every two `bᵢ`'s are adjacent except `b₃b₄`
    (G.Adj b₁ b₂ ∧ G.Adj b₁ b₃ ∧ G.Adj b₁ b₄ ∧ G.Adj b₂ b₃ ∧ G.Adj b₂ b₄ ∧
      ¬ G.Adj b₃ b₄) ∧
    -- `aᵢbᵢ` is an edge for `1 ≤ i ≤ 4`
    (G.Adj a₁ b₁ ∧ G.Adj a₂ b₂ ∧ G.Adj a₃ b₃ ∧ G.Adj a₄ b₄) ∧
    -- there are no further adjacencies among the eight vertices
    (¬ G.Adj a₁ b₂ ∧ ¬ G.Adj a₁ b₃ ∧ ¬ G.Adj a₁ b₄ ∧
      ¬ G.Adj a₂ b₁ ∧ ¬ G.Adj a₂ b₃ ∧ ¬ G.Adj a₂ b₄ ∧
      ¬ G.Adj a₃ b₁ ∧ ¬ G.Adj a₃ b₂ ∧ ¬ G.Adj a₃ b₄ ∧
      ¬ G.Adj a₄ b₁ ∧ ¬ G.Adj a₄ b₂ ∧ ¬ G.Adj a₄ b₃)

/-- The list `[a₁, b₁, b₂, a₂]` is a hole of length four with `a₁, a₂ ∈ A` and `b₁, b₂ ∈ B`. This is
a square in `(A, B)`. -/
@[expose] def IsSquare (G : SimpleGraph V) (A B : Set V) (a₁ b₁ b₂ a₂ : V) : Prop :=
  IsHoleList G [a₁, b₁, b₂, a₂] ∧ a₁ ∈ A ∧ a₂ ∈ A ∧ b₁ ∈ B ∧ b₂ ∈ B

/-- The pair `(A, B)` is square-connected. Each of `A` and `B` has at least two vertices. For every
partition of `A` into two nonempty sets `X, Y`, some square `a₁-b₁-b₂-a₂` in `(A, B)` has `a₁ ∈ X`
and `a₂ ∈ Y`. For every partition of `B` into two nonempty sets `X, Y`, some square has `b₁ ∈ X` and
`b₂ ∈ Y`. -/
@[expose] def SquareConnected (G : SimpleGraph V) (A B : Set V) : Prop :=
  (A.Nontrivial ∧ B.Nontrivial) ∧
    (∀ X Y : Set V, X ∪ Y = A → Disjoint X Y → X.Nonempty → Y.Nonempty →
      ∃ a₁ b₁ b₂ a₂ : V, IsSquare G A B a₁ b₁ b₂ a₂ ∧ a₁ ∈ X ∧ a₂ ∈ Y) ∧
    (∀ X Y : Set V, X ∪ Y = B → Disjoint X Y → X.Nonempty → Y.Nonempty →
      ∃ a₁ b₁ b₂ a₂ : V, IsSquare G A B a₁ b₁ b₂ a₂ ∧ b₁ ∈ X ∧ b₂ ∈ Y)

/-- Since an antihole of `G` is a hole of `Gᶜ` (`IsAntiholeList`), this is
literally `IsSquare Gᶜ A B`. -/
private def IsAntisquare (G : SimpleGraph V) (A B : Set V) (a₁ b₁ b₂ a₂ : V) : Prop :=
  IsSquare Gᶜ A B a₁ b₁ b₂ a₂

/-- The pair `(A, B)` is antisquare-connected: it is square-connected in the complement `Gᶜ`. -/
@[expose] def AntisquareConnected (G : SimpleGraph V) (A B : Set V) : Prop :=
  SquareConnected Gᶜ A B

/-- The quadruple `(A, B, C, D)` is a cube: the four sets are nonempty and pairwise disjoint, `A` is
complete to `C`, `B` is complete to `D`, `A` is anticomplete to `D`, `B` is anticomplete to `C`,
`(A, B)` is square-connected, and `(C, D)` is antisquare-connected. -/
@[expose] def IsCube (G : SimpleGraph V) (A B C D : Set V) : Prop :=
  ((Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧
      Disjoint B C ∧ Disjoint B D ∧ Disjoint C D) ∧
    A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧ D.Nonempty) ∧
    (G.IsCompleteBetween A C ∧ G.IsCompleteBetween B D ∧ G.IsAntiCompleteBetween A D ∧
      G.IsAntiCompleteBetween B C) ∧
    (SquareConnected G A B ∧ AntisquareConnected G C D)

/-- The cube `(A, B, C, D)` is maximal: every cube that contains it componentwise is equal to it. -/
@[expose] def MaximalCube (G : SimpleGraph V) (A B C D : Set V) : Prop :=
  IsCube G A B C D ∧
    ∀ A' B' C' D' : Set V, IsCube G A' B' C' D' →
      A ⊆ A' → B ⊆ B' → C ⊆ C' → D ⊆ D' → A = A' ∧ B = B' ∧ C = C' ∧ D = D'

private def FormedByCube (G : SimpleGraph V) (A B C D : Set V) :
    SimpleGraph ↥(A ∪ B ∪ C ∪ D) :=
  G.induce (A ∪ B ∪ C ∪ D)

/-- The vertex `v` is minor for the cube: it lies outside `A ∪ B ∪ C ∪ D`, its neighbours there lie
inside one of `A ∪ B`, `C ∪ D`, `A ∪ C` and `B ∪ D`, and its neighbours in `A ∪ C` are complete to
its neighbours in `B ∪ D`. -/
@[expose] def MinorForCube (G : SimpleGraph V) (A B C D : Set V) (v : V) : Prop :=
  v ∉ A ∪ B ∪ C ∪ D ∧
    (G.neighborSet v ∩ (A ∪ B ∪ C ∪ D) ⊆ A ∪ B ∨
      G.neighborSet v ∩ (A ∪ B ∪ C ∪ D) ⊆ C ∪ D ∨
      G.neighborSet v ∩ (A ∪ B ∪ C ∪ D) ⊆ A ∪ C ∨
      G.neighborSet v ∩ (A ∪ B ∪ C ∪ D) ⊆ B ∪ D) ∧
    G.IsCompleteBetween (G.neighborSet v ∩ (A ∪ B ∪ C ∪ D) ∩ (A ∪ C))
      (G.neighborSet v ∩ (A ∪ B ∪ C ∪ D) ∩ (B ∪ D))

/-- The vertex `v` is major for the cube: it lies outside `A ∪ B ∪ C ∪ D`, it is complete to one of
`A ∪ B`, `C ∪ D`, `A ∪ D` and `B ∪ C`, and its nonneighbours in `A ∪ D` are anticomplete to its
nonneighbours in `B ∪ C`. -/
@[expose] def MajorForCube (G : SimpleGraph V) (A B C D : Set V) (v : V) : Prop :=
  v ∉ A ∪ B ∪ C ∪ D ∧
    (A ∪ B ⊆ G.neighborSet v ∩ (A ∪ B ∪ C ∪ D) ∨
      C ∪ D ⊆ G.neighborSet v ∩ (A ∪ B ∪ C ∪ D) ∨
      A ∪ D ⊆ G.neighborSet v ∩ (A ∪ B ∪ C ∪ D) ∨
      B ∪ C ⊆ G.neighborSet v ∩ (A ∪ B ∪ C ∪ D)) ∧
    G.IsAntiCompleteBetween ((A ∪ D) \ (G.neighborSet v ∩ (A ∪ B ∪ C ∪ D)))
      ((B ∪ C) \ (G.neighborSet v ∩ (A ∪ B ∪ C ∪ D)))

/-! ### The parts of the definitions

These lemmas name the parts of squares and cubes, so that proofs can write `h.isHoleList` or
`h.complete_A_C` instead of chains of projections. -/

section Parts

variable {G : SimpleGraph V} {A B C D : Set V}

/-- A square is a hole. -/
theorem IsSquare.isHoleList {a₁ b₁ b₂ a₂ : V} (h : IsSquare G A B a₁ b₁ b₂ a₂) :
    IsHoleList G [a₁, b₁, b₂, a₂] := h.1

/-- The first vertex of a square in `(A, B)` lies in `A`. -/
theorem IsSquare.a₁_mem {a₁ b₁ b₂ a₂ : V} (h : IsSquare G A B a₁ b₁ b₂ a₂) : a₁ ∈ A := h.2.1

/-- The last vertex of a square in `(A, B)` lies in `A`. -/
theorem IsSquare.a₂_mem {a₁ b₁ b₂ a₂ : V} (h : IsSquare G A B a₁ b₁ b₂ a₂) : a₂ ∈ A := h.2.2.1

/-- The second vertex of a square in `(A, B)` lies in `B`. -/
theorem IsSquare.b₁_mem {a₁ b₁ b₂ a₂ : V} (h : IsSquare G A B a₁ b₁ b₂ a₂) : b₁ ∈ B := by
  obtain ⟨-, -, -, hb₁, -⟩ := h
  exact hb₁

/-- The third vertex of a square in `(A, B)` lies in `B`. -/
theorem IsSquare.b₂_mem {a₁ b₁ b₂ a₂ : V} (h : IsSquare G A B a₁ b₁ b₂ a₂) : b₂ ∈ B := by
  obtain ⟨-, -, -, -, hb₂⟩ := h
  exact hb₂

/-- The sets `A` and `B` of a cube are disjoint. -/
theorem IsCube.disjoint_A_B (h : IsCube G A B C D) : Disjoint A B := h.1.1.1

/-- The sets `A` and `C` of a cube are disjoint. -/
theorem IsCube.disjoint_A_C (h : IsCube G A B C D) : Disjoint A C := by
  obtain ⟨⟨⟨-, hAC, -⟩, -⟩, -⟩ := h
  exact hAC

/-- The sets `A` and `D` of a cube are disjoint. -/
theorem IsCube.disjoint_A_D (h : IsCube G A B C D) : Disjoint A D := by
  obtain ⟨⟨⟨-, -, hAD, -⟩, -⟩, -⟩ := h
  exact hAD

/-- The sets `B` and `C` of a cube are disjoint. -/
theorem IsCube.disjoint_B_C (h : IsCube G A B C D) : Disjoint B C := by
  obtain ⟨⟨⟨-, -, -, hBC, -⟩, -⟩, -⟩ := h
  exact hBC

/-- The sets `B` and `D` of a cube are disjoint. -/
theorem IsCube.disjoint_B_D (h : IsCube G A B C D) : Disjoint B D := by
  obtain ⟨⟨⟨-, -, -, -, hBD, -⟩, -⟩, -⟩ := h
  exact hBD

/-- The sets `C` and `D` of a cube are disjoint. -/
theorem IsCube.disjoint_C_D (h : IsCube G A B C D) : Disjoint C D := by
  obtain ⟨⟨⟨-, -, -, -, -, hCD⟩, -⟩, -⟩ := h
  exact hCD

/-- The set `A` of a cube is nonempty. -/
theorem IsCube.nonempty_A (h : IsCube G A B C D) : A.Nonempty := h.1.2.1

/-- The set `B` of a cube is nonempty. -/
theorem IsCube.nonempty_B (h : IsCube G A B C D) : B.Nonempty := by
  obtain ⟨⟨-, -, hB, -⟩, -⟩ := h
  exact hB

/-- The set `C` of a cube is nonempty. -/
theorem IsCube.nonempty_C (h : IsCube G A B C D) : C.Nonempty := by
  obtain ⟨⟨-, -, -, hC, -⟩, -⟩ := h
  exact hC

/-- The set `D` of a cube is nonempty. -/
theorem IsCube.nonempty_D (h : IsCube G A B C D) : D.Nonempty := by
  obtain ⟨⟨-, -, -, -, hD⟩, -⟩ := h
  exact hD

/-- In a cube, `A` is complete to `C`. -/
theorem IsCube.complete_A_C (h : IsCube G A B C D) : G.IsCompleteBetween A C := h.2.1.1

/-- In a cube, `B` is complete to `D`. -/
theorem IsCube.complete_B_D (h : IsCube G A B C D) : G.IsCompleteBetween B D := by
  obtain ⟨-, ⟨-, hBD, -⟩, -⟩ := h
  exact hBD

/-- In a cube, `A` is anticomplete to `D`. -/
theorem IsCube.anticomplete_A_D (h : IsCube G A B C D) : G.IsAntiCompleteBetween A D := by
  obtain ⟨-, ⟨-, -, hAD, -⟩, -⟩ := h
  exact hAD

/-- In a cube, `B` is anticomplete to `C`. -/
theorem IsCube.anticomplete_B_C (h : IsCube G A B C D) : G.IsAntiCompleteBetween B C := by
  obtain ⟨-, ⟨-, -, -, hBC⟩, -⟩ := h
  exact hBC

/-- In a cube, `(A, B)` is square-connected. -/
theorem IsCube.squareConnected (h : IsCube G A B C D) : SquareConnected G A B := h.2.2.1

/-- In a cube, `(C, D)` is antisquare-connected. -/
theorem IsCube.antisquareConnected (h : IsCube G A B C D) : AntisquareConnected G C D := h.2.2.2

/-- A maximal cube is a cube. -/
theorem MaximalCube.isCube (h : MaximalCube G A B C D) : IsCube G A B C D := h.1

/-- A cube that contains a maximal cube componentwise is equal to it. -/
theorem MaximalCube.eq_of_subset (h : MaximalCube G A B C D) {A' B' C' D' : Set V}
    (h' : IsCube G A' B' C' D') (hA : A ⊆ A') (hB : B ⊆ B') (hC : C ⊆ C') (hD : D ⊆ D') :
    A = A' ∧ B = B' ∧ C = C' ∧ D = D' :=
  h.2 A' B' C' D' h' hA hB hC hD

end Parts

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
  unfold IsDoubleDiamond
  decide

/-- If `a₁-b₁-b₂-a₂` and `a₂-b₂-b₁-a₁` are holes, then `({a₁, a₂}, {b₁, b₂})` is square-connected:
each of the two partitions of either set is crossed by one of these two squares. -/
private theorem squareConnected_pair {W : Type*} {H : SimpleGraph W} {a₁ a₂ b₁ b₂ : W}
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) (h₁ : IsHoleList H [a₁, b₁, b₂, a₂])
    (h₂ : IsHoleList H [a₂, b₂, b₁, a₁]) : SquareConnected H {a₁, a₂} {b₁, b₂} := by
  have hs₁ : IsSquare H {a₁, a₂} {b₁, b₂} a₁ b₁ b₂ a₂ := ⟨h₁, by simp, by simp, by simp, by simp⟩
  have hs₂ : IsSquare H {a₁, a₂} {b₁, b₂} a₂ b₂ b₁ a₁ := ⟨h₂, by simp, by simp, by simp, by simp⟩
  refine ⟨⟨⟨a₁, by simp, a₂, by simp, ha⟩, ⟨b₁, by simp, b₂, by simp, hb⟩⟩, ?_, ?_⟩ <;>
  · rintro X Y hXY hd ⟨x, hx⟩ ⟨y, hy⟩
    have hxy : x ≠ y := fun h => Set.disjoint_left.1 hd hx (h ▸ hy)
    have hx' : x ∈ X ∪ Y := Or.inl hx
    have hy' : y ∈ X ∪ Y := Or.inr hy
    rw [hXY] at hx' hy'
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
      first
        | exact absurd rfl hxy
        | exact ⟨_, _, _, _, hs₁, hx, hy⟩
        | exact ⟨_, _, _, _, hs₂, hx, hy⟩

/-- The graph used in the cube witness below: the square `0-2-3-1`, the antisquare `4-6-7-5`
(whose only edges are `47` and `56`), `{0, 1}` complete to `{4, 5}`, and `{2, 3}` complete to
`{6, 7}`. -/
private def cubeWitness : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ [(0, 1), (0, 2), (1, 3), (2, 3), (4, 7), (5, 6),
    (0, 4), (0, 5), (1, 4), (1, 5), (2, 6), (2, 7), (3, 6), (3, 7)]

private instance : DecidableRel cubeWitness.Adj := fun x y => by
  unfold cubeWitness; infer_instance

/-- The sets `{0, 1}`, `{2, 3}`, `{4, 5}` and `{6, 7}` form a cube. -/
example : IsCube cubeWitness {0, 1} {2, 3} {4, 5} {6, 7} := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨0, by simp⟩, ⟨2, by simp⟩, ⟨4, by simp⟩, ⟨6, by simp⟩⟩,
    ⟨?_, ?_, ?_, ?_⟩, squareConnected_pair (by decide) (by decide) ?_ ?_,
    squareConnected_pair (by decide) (by decide) ?_ ?_⟩
  any_goals (rw [Set.disjoint_left]; decide)
  any_goals (intro v hv w hw; revert v w; decide)
  all_goals refine ⟨by decide, by decide, fun i j hi hj => ?_⟩
  all_goals simp only [List.length_cons, List.length_nil] at hi hj
  all_goals interval_cases i <;> interval_cases j <;> decide +revert

end Examples

end PaperLib.PerfectGraph
