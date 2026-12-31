/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import Mathlib.Tactic.TypeStar

/-!
# Diagonal antipaths

Fix a staircase with strip `(A, C, B)` and banister `R₀` from `a₀` to `b₀`. An antipath outside the
staircase is diagonal if its interior vertices are left-diagonal and right-diagonal, its first
vertex `q₁` is left-diagonal and not right-diagonal, and its last vertex `q_k` is right-diagonal and
not left-diagonal. So the vertices of `A ∪ {b₀}` can miss only `q_k` on it, and the vertices of `B ∪
{a₀}` can miss only `q₁`. This file collects the first consequences.

## Main definitions

* `IsDiagonalAntipath`: a diagonal antipath of a staircase

## Main results

* `IsDiagonalAntipath.swap`: the reversed antipath is diagonal for the staircase with the two ends
  exchanged
* `IsDiagonalAntipath.odd_pathLength`, `IsDiagonalAntipath.even_pathLength`: the parity of a
  diagonal antipath from two vertices of the staircase that miss its two ends

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 12.5)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- The antipath `q₁-⋯-q_k` is diagonal for the staircase with strip `(A, C, B)` and banister `R₀`
from `a₀` to `b₀`. -/
structure IsDiagonalAntipath (G : SimpleGraph V) (A C B : Set V) (a₀ : V) (R₀ : List V) (b₀ : V)
    (q : List V) (q₁ qk : V) : Prop where
  /-- The list `q` is an antipath from `q₁` to `q_k`. -/
  isAntipathFrom : IsAntipathFrom G q q₁ qk
  /-- The interior vertices are left-diagonal and right-diagonal. -/
  interior_diagonal : ∀ w ∈ interior q,
    LeftDiagonal G A C B R₀ b₀ w ∧ RightDiagonal G A C B a₀ R₀ w
  /-- The first vertex is left-diagonal and not right-diagonal. -/
  first : LeftDiagonal G A C B R₀ b₀ q₁ ∧ ¬ RightDiagonal G A C B a₀ R₀ q₁
  /-- The last vertex is right-diagonal and not left-diagonal. -/
  last : RightDiagonal G A C B a₀ R₀ qk ∧ ¬ LeftDiagonal G A C B R₀ b₀ qk

namespace IsDiagonalAntipath

variable {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ q₁ qk x y z : V} {R₀ q : List V}

/-- The first vertex lies on the antipath. -/
theorem first_mem (h : IsDiagonalAntipath G A C B a₀ R₀ b₀ q q₁ qk) : q₁ ∈ q :=
  h.isAntipathFrom.ends_mem.1

/-- The last vertex lies on the antipath. -/
theorem last_mem (h : IsDiagonalAntipath G A C B a₀ R₀ b₀ q q₁ qk) : qk ∈ q :=
  h.isAntipathFrom.ends_mem.2

/-- The two ends are distinct. -/
theorem ne (h : IsDiagonalAntipath G A C B a₀ R₀ b₀ q q₁ qk) : q₁ ≠ qk := fun he =>
  h.last.2 (he ▸ h.first.1)

/-- The reversed antipath is diagonal for the staircase with the two ends exchanged. -/
theorem swap (h : IsDiagonalAntipath G A C B a₀ R₀ b₀ q q₁ qk) :
    IsDiagonalAntipath G B C A b₀ R₀.reverse a₀ q.reverse qk q₁ where
  isAntipathFrom := h.isAntipathFrom.reverse
  interior_diagonal := fun w hw => (h.interior_diagonal w (mem_interior_reverse.mp hw)).symm.imp
    rightDiagonal_swap.mp leftDiagonal_swap.mp
  first := h.last.imp rightDiagonal_swap.mp (mt leftDiagonal_swap.mpr)
  last := h.first.imp leftDiagonal_swap.mp (mt rightDiagonal_swap.mpr)

/-- Every vertex of the antipath other than the last one is left-diagonal. -/
theorem leftDiagonal (h : IsDiagonalAntipath G A C B a₀ R₀ b₀ q q₁ qk) (hz : z ∈ q)
    (hzk : z ≠ qk) : LeftDiagonal G A C B R₀ b₀ z := by
  by_cases hz₁ : z = q₁
  · exact hz₁ ▸ h.first.1
  · exact (h.interior_diagonal z
      (h.isAntipathFrom.mem_interior_iff.mpr ⟨hz, hz₁, hzk⟩)).1

/-- Every vertex of the antipath other than the first one is right-diagonal. -/
theorem rightDiagonal (h : IsDiagonalAntipath G A C B a₀ R₀ b₀ q q₁ qk) (hz : z ∈ q)
    (hz₁ : z ≠ q₁) : RightDiagonal G A C B a₀ R₀ z :=
  rightDiagonal_swap.mpr (h.swap.leftDiagonal (List.mem_reverse.mpr hz) hz₁)

/-- The antipath avoids the staircase. -/
theorem notMem (h : IsDiagonalAntipath G A C B a₀ R₀ b₀ q q₁ qk) (hz : z ∈ q) :
    z ∉ staircaseVertices A C B R₀ := by
  by_cases hzk : z = qk
  · exact hzk ▸ h.last.1.notMem
  · exact (h.leftDiagonal hz hzk).notMem

/-- A vertex of `A ∪ {b₀}` can miss only the last vertex of the antipath. -/
theorem complete_left (h : IsDiagonalAntipath G A C B a₀ R₀ b₀ q q₁ qk) (hx : x ∈ A ∪ {b₀}) :
    VertexComplete G x ({z | z ∈ q} \ {qk}) := fun _ hz =>
  ((h.leftDiagonal hz.1 hz.2).complete x hx).symm

/-- A vertex of `B ∪ {a₀}` can miss only the first vertex of the antipath. -/
theorem complete_right (h : IsDiagonalAntipath G A C B a₀ R₀ b₀ q q₁ qk) (hx : x ∈ B ∪ {a₀}) :
    VertexComplete G x ({z | z ∈ q} \ {q₁}) := fun _ hz =>
  ((h.rightDiagonal hz.1 hz.2).complete x hx).symm

/-- A vertex of `B ∪ {a₀}` that sees the first vertex is complete to the antipath. -/
theorem vertexComplete_of_adj_first (h : IsDiagonalAntipath G A C B a₀ R₀ b₀ q q₁ qk)
    (hx : x ∈ B ∪ {a₀}) (hx₁ : G.Adj x q₁) : VertexComplete G x {z | z ∈ q} := fun z hz => by
  by_cases hz₁ : z = q₁
  · exact hz₁ ▸ hx₁
  · exact h.complete_right hx z ⟨hz, hz₁⟩

/-- A vertex of `A ∪ {b₀}` that sees the last vertex is complete to the antipath. -/
theorem vertexComplete_of_adj_last (h : IsDiagonalAntipath G A C B a₀ R₀ b₀ q q₁ qk)
    (hx : x ∈ A ∪ {b₀}) (hxk : G.Adj x qk) : VertexComplete G x {z | z ∈ q} := fun z hz =>
  h.swap.vertexComplete_of_adj_first hx hxk z (List.mem_reverse.mpr hz)

/-- If `a₀` sees the first vertex, then some vertex of `B` misses it. -/
theorem exists_not_adj_first (h : IsDiagonalAntipath G A C B a₀ R₀ b₀ q q₁ qk)
    (ha₀ : G.Adj a₀ q₁) : ∃ b ∈ B, ¬ G.Adj b q₁ := by
  by_contra! hno
  exact h.first.2 ⟨h.first.1.notMem, fun x hx => (hx.elim (hno x) fun hx => hx ▸ ha₀).symm⟩

/-- Every vertex of the antipath has a neighbour in the strip. -/
theorem exists_adj_strip (h : IsDiagonalAntipath G A C B a₀ R₀ b₀ q q₁ qk)
    (hS : StepConnected G A C B) (hz : z ∈ q) : ∃ w ∈ A ∪ B ∪ C, G.Adj z w := by
  obtain ⟨a, ha⟩ := hS.left_nonempty
  obtain ⟨b, hb⟩ := hS.right_nonempty
  by_cases hz₁ : z = q₁
  · exact ⟨a, Or.inl (Or.inl ha), hz₁ ▸ h.first.1.complete a (Or.inl ha)⟩
  · exact ⟨b, Or.inl (Or.inr hb), (h.rightDiagonal hz hz₁).complete b (Or.inl hb)⟩

/-- Only the first vertex of the antipath can be a left-star, since the others see `B`. -/
theorem isLeftStar_first (h : IsDiagonalAntipath G A C B a₀ R₀ b₀ q q₁ qk)
    (hS : StepConnected G A C B) (hz : z ∈ q) (hstar : IsLeftStar G A C B z) :
    IsLeftStar G A C B q₁ := by
  obtain ⟨b, hb⟩ := hS.right_nonempty
  by_cases hz₁ : z = q₁
  · exact hz₁ ▸ hstar
  · exact absurd ((h.rightDiagonal hz hz₁).complete b (Or.inl hb))
      (hstar.anticomplete b (Or.inl hb))

/-- Let `x` and `y` be nonadjacent vertices, where `x` misses only the
first vertex of a diagonal antipath and `y` misses only the last one. In a Berge graph the antipath
then has odd length. -/
theorem odd_pathLength (hG : IsBerge G) (h : IsDiagonalAntipath G A C B a₀ R₀ b₀ q q₁ qk)
    (hx : VertexComplete G x ({z | z ∈ q} \ {q₁})) (hy : VertexComplete G y ({z | z ∈ q} \ {qk}))
    (hx₁ : ¬ G.Adj x q₁) (hyk : ¬ G.Adj y qk) (hxy : ¬ G.Adj x y) :
    Odd (pathLength q) :=
  odd_pathLength_of_nonadjacent_missing_ends hG h.isAntipathFrom (fun _ hz => hz) h.ne hx hy hx₁
    hyk hxy

/-- Let `x` and `y` be adjacent vertices, where `x` misses only the first vertex of a diagonal
antipath and `y` misses only the last one. If some vertex misses both of them and is complete to the
antipath, then in a Berge graph the antipath has even length. -/
theorem even_pathLength (hG : IsBerge G) (h : IsDiagonalAntipath G A C B a₀ R₀ b₀ q q₁ qk)
    (hx : VertexComplete G x ({z | z ∈ q} \ {q₁})) (hy : VertexComplete G y ({z | z ∈ q} \ {qk}))
    (hx₁ : ¬ G.Adj x q₁) (hyk : ¬ G.Adj y qk) (hxy : G.Adj x y) {w : V}
    (hw : VertexComplete G w {z | z ∈ q}) (hwx : ¬ G.Adj w x) (hwy : ¬ G.Adj w y) :
    Even (pathLength q) :=
  even_pathLength_of_adjacent_missing_ends hG h.isAntipathFrom (fun _ hz => hz) hx hy hx₁ hyk hxy hw
    hwx hwy

end IsDiagonalAntipath

/-! ### Examples -/

/-- The edges of a graph with a diagonal antipath `4-5`. The strip has `A = {0}`, `B = {1}` and
`C = ∅`, and the banister is `2-3`. The vertex `4` sees `0` and `3`, and `5` sees `1` and `2`. -/
example : IsDiagonalAntipath (SimpleGraph.fromRel fun x y : Fin 6 => (x, y) ∈
    [(0, 1), (0, 2), (1, 3), (2, 3), (4, 0), (4, 3), (5, 1), (5, 2)]) {0} ∅ {1} 2 [2, 3] 3
    [4, 5] 4 5 := by
  refine ⟨isPathFrom_pair (by decide), fun _ h => absurd h List.not_mem_nil,
    ⟨⟨?_, ?_⟩, fun h => absurd (h.complete 1 (by simp)) (by decide)⟩, ⟨?_, ?_⟩,
    fun h => absurd (h.complete 0 (by simp)) (by decide)⟩
  all_goals first | (unfold staircaseVertices; decide) | (unfold VertexComplete; decide)

end PaperLib.PerfectGraph
