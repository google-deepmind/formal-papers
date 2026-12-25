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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar

/-!
# Step-connected strips and staircases

Let `(A, C, B)` be a strip, so that every vertex of the strip lies on a rung from `A` to `B` with
interior in `C`. A step is a pair of disjoint rungs whose only edges join their ends in `A` and
their ends in `B`. The strip is step-connected if every vertex lies in a step, and for every
partition of `A` or of `B` into two nonempty parts some step has an end in each part. A banister is
a path outside the strip from a vertex complete to `A` to a vertex complete to `B`. A staircase is a
step-connected strip together with a banister of length at least three. This file defines these
notions, the three kinds of breakers, and the kinds of vertices outside a staircase.

## Main definitions

* `IsRungOfStrip`: rungs of a strip
* `IsStep`: steps
* `DisjointStrip`: strips with pairwise disjoint sets
* `StepConnected`: step-connected strips
* `IsLeftStar`: left-stars
* `IsRightStar`: right-stars
* `IsBanister`: banisters
* `IsOneBreaker`: 1-breakers
* `IsStaircase`: staircases
* `staircaseVertices`: the vertex set of a staircase
* `MaximalStaircase`: maximal staircases
* `LocalForStaircase`: local sets for a staircase
* `MinorForStaircase`: minor vertices for a staircase
* `MajorForStaircase`: major vertices for a staircase
* `LeftDiagonal`: left-diagonal vertices
* `RightDiagonal`: right-diagonal vertices
* `CentralForStaircase`: central vertices
* `StronglyMaximalStaircase`: strongly maximal staircases
* `IsTwoBreaker`: 2-breakers
* `IsThreeBreaker`: 3-breakers

## Main results

* `IsStep.symm`: the two rungs of a step can be exchanged
* `isStep_of_edges`: two edges that form a step
* `DisjointStrip.stepConnected_of_isStep`: a strip covered by one step is step-connected
* `stepConnected_square`: a square is a step-connected strip

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-! ### Rungs of a strip -/

/-- The list `p` is a rung `a-p-b` of the strip `(A, C, B)`: a path from `a ∈ A` to `b ∈ B` whose
only vertex in `A` is `a`, whose only vertex in `B` is `b`, and whose interior lies in `C`. -/
structure IsRungOfStrip (G : SimpleGraph V) (A C B : Set V) (a : V) (p : List V) (b : V) :
    Prop where
  /-- The rung is a path from `a` to `b`. -/
  isPathFrom : IsPathFrom G p a b
  /-- The first end lies in `A`. -/
  left_mem : a ∈ A
  /-- The last end lies in `B`. -/
  right_mem : b ∈ B
  /-- The only vertex of the rung in `A` is `a`. -/
  eq_left : ∀ w ∈ p, w ∈ A → w = a
  /-- The only vertex of the rung in `B` is `b`. -/
  eq_right : ∀ w ∈ p, w ∈ B → w = b
  /-- The interior of the rung lies in `C`. -/
  interior_mem : ∀ w ∈ interior p, w ∈ C

/-! ### Step-connected strips -/

/-- The rungs `a₁-R₁-b₁` and `a₂-R₂-b₂` form a step: they are disjoint, and the only edges between
them are `a₁a₂` and `b₁b₂`, which are both present. -/
structure IsStep (G : SimpleGraph V) (A C B : Set V)
    (a₁ : V) (R₁ : List V) (b₁ : V) (a₂ : V) (R₂ : List V) (b₂ : V) : Prop where
  /-- The first rung. -/
  rung₁ : IsRungOfStrip G A C B a₁ R₁ b₁
  /-- The second rung. -/
  rung₂ : IsRungOfStrip G A C B a₂ R₂ b₂
  /-- The two rungs are disjoint. -/
  disjoint : ∀ v : V, v ∈ R₁ → v ∉ R₂
  /-- The only edges between the rungs are `a₁a₂` and `b₁b₂`. -/
  adj_iff : JoinedAtEnds G R₁ a₁ b₁ R₂ a₂ b₂

/-- The three sets of the strip `(A, C, B)` are pairwise disjoint. -/
@[mk_iff]
structure DisjointStrip (A C B : Set V) : Prop where
  /-- The sets `A` and `B` are disjoint. -/
  disjoint_left_right : Disjoint A B
  /-- The sets `A` and `C` are disjoint. -/
  disjoint_left_middle : Disjoint A C
  /-- The sets `B` and `C` are disjoint. -/
  disjoint_right_middle : Disjoint B C

/-- The triple `(A, C, B)` is a step-connected strip. The three sets are pairwise disjoint, `A` and
`B` are nonempty, and every vertex of `A ∪ B ∪ C` lies on a rung and in a step. For every partition
of `A`, or of `B`, into two nonempty sets `X, Y`, some step has an end of its first rung in `X` and
an end of its second rung in `Y`. -/
structure StepConnected (G : SimpleGraph V) (A C B : Set V) : Prop
    extends DisjointStrip A C B where
  /-- The set `A` is nonempty. -/
  left_nonempty : A.Nonempty
  /-- The set `B` is nonempty. -/
  right_nonempty : B.Nonempty
  /-- Every vertex of the strip lies on a rung. -/
  exists_rung : ∀ v ∈ A ∪ B ∪ C, ∃ (a : V) (p : List V) (b : V), IsRungOfStrip G A C B a p b ∧ v ∈ p
  /-- Every vertex of the strip lies in a step. -/
  exists_step : ∀ v ∈ A ∪ B ∪ C,
    ∃ (a₁ : V) (R₁ : List V) (b₁ : V) (a₂ : V) (R₂ : List V) (b₂ : V),
      IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂ ∧ (v ∈ R₁ ∨ v ∈ R₂)
  /-- Every partition of `A`, or of `B`, into two nonempty parts is crossed by a step. -/
  exists_step_of_partition : ∀ X Y : Set V, (X ∪ Y = A ∨ X ∪ Y = B) → Disjoint X Y →
    X.Nonempty → Y.Nonempty →
    ∃ (a₁ : V) (R₁ : List V) (b₁ : V) (a₂ : V) (R₂ : List V) (b₂ : V),
      IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂ ∧ (a₁ ∈ X ∨ b₁ ∈ X) ∧ (a₂ ∈ Y ∨ b₂ ∈ Y)

/-- The vertex `v` is a left-star: it lies outside `A ∪ B ∪ C`, is complete to `A`, and is
anticomplete to `B ∪ C`. -/
structure IsLeftStar (G : SimpleGraph V) (A C B : Set V) (v : V) : Prop where
  /-- The vertex lies outside the strip. -/
  notMem : v ∉ A ∪ B ∪ C
  /-- The vertex is complete to `A`. -/
  complete : VertexComplete G v A
  /-- The vertex is anticomplete to `B ∪ C`. -/
  anticomplete : VertexAnticomplete G v (B ∪ C)

/-- The vertex `v` is a right-star: it lies outside `A ∪ B ∪ C`, is complete to `B`, and is
anticomplete to `A ∪ C`. -/
structure IsRightStar (G : SimpleGraph V) (A C B : Set V) (v : V) : Prop where
  /-- The vertex lies outside the strip. -/
  notMem : v ∉ A ∪ B ∪ C
  /-- The vertex is complete to `B`. -/
  complete : VertexComplete G v B
  /-- The vertex is anticomplete to `A ∪ C`. -/
  anticomplete : VertexAnticomplete G v (A ∪ C)

/-- The path `a-R-b` is a banister: it avoids `A ∪ B ∪ C`, the end `a` is a left-star, the end `b`
is a right-star, and the interior of `R` is anticomplete to `A ∪ B ∪ C`. A banister may have length
one. -/
structure IsBanister (G : SimpleGraph V) (A C B : Set V) (a : V) (R : List V) (b : V) :
    Prop where
  /-- The banister is a path from `a` to `b`. -/
  isPathFrom : IsPathFrom G R a b
  /-- The banister avoids the strip. -/
  notMem : ∀ v ∈ R, v ∉ A ∪ B ∪ C
  /-- The first end is a left-star. -/
  isLeftStar : IsLeftStar G A C B a
  /-- The last end is a right-star. -/
  isRightStar : IsRightStar G A C B b
  /-- The interior of the banister is anticomplete to the strip. -/
  interior_anticomplete : G.IsAntiCompleteBetween {u : V | u ∈ interior R} (A ∪ B ∪ C)

/-- The strip `(A, C, B)` and the sets `F, Q` form a 1-breaker. The strip is step-connected. The set
`F` is connected, disjoint from and anticomplete to the strip, and has a neighbour that is a
right-star. The set `Q` is anticonnected and disjoint from the strip and from `F`. Some vertex of
`A` and some vertex of `B` each have a nonneighbour in `Q`. Every vertex of `Q` has a neighbour in
`F` and a neighbour in the strip. Some left-star with a neighbour in `F` is complete to `Q`, and no
vertex of `Q` is a left-star. -/
structure IsOneBreaker (G : SimpleGraph V) (A C B F Q : Set V) : Prop where
  /-- The strip is step-connected. -/
  stepConnected : StepConnected G A C B
  /-- The set `F` avoids the strip. -/
  link_notMem : ∀ v ∈ F, v ∉ A ∪ B ∪ C
  /-- The set `F` is connected. -/
  link_connectedSet : ConnectedSet G F
  /-- The set `F` is anticomplete to the strip. -/
  link_anticomplete : G.IsAntiCompleteBetween F (A ∪ B ∪ C)
  /-- Some right-star has a neighbour in `F`. -/
  exists_isRightStar : ∃ w : V, IsRightStar G A C B w ∧ ∃ f ∈ F, G.Adj w f
  /-- The set `Q` avoids the strip and `F`. -/
  notMem : ∀ v ∈ Q, v ∉ (A ∪ B ∪ C) ∪ F
  /-- The set `Q` is anticonnected. -/
  anticonnectedSet : AnticonnectedSet G Q
  /-- Some vertex of `A` has a nonneighbour in `Q`. -/
  exists_not_adj_left : ∃ a ∈ A, ∃ q ∈ Q, ¬ G.Adj a q
  /-- Some vertex of `B` has a nonneighbour in `Q`. -/
  exists_not_adj_right : ∃ b ∈ B, ∃ q ∈ Q, ¬ G.Adj b q
  /-- Every vertex of `Q` has a neighbour in `F`. -/
  exists_adj_link : ∀ q ∈ Q, ∃ f ∈ F, G.Adj q f
  /-- Every vertex of `Q` has a neighbour in the strip. -/
  exists_adj_strip : ∀ q ∈ Q, ∃ w ∈ A ∪ B ∪ C, G.Adj q w
  /-- Some left-star with a neighbour in `F` is complete to `Q`. -/
  exists_isLeftStar : ∃ u : V, IsLeftStar G A C B u ∧ (∃ f ∈ F, G.Adj u f) ∧ VertexComplete G u Q
  /-- No vertex of `Q` is a left-star. -/
  not_isLeftStar : ∀ q ∈ Q, ¬ IsLeftStar G A C B q

/-! ### Staircases -/

/-- The strip `(A, C, B)` with the path `a₀-R₀-b₀` is a staircase: the strip is step-connected, and
`R₀` is a banister of length at least three. -/
structure IsStaircase (G : SimpleGraph V) (A C B : Set V) (a₀ : V) (R₀ : List V) (b₀ : V) :
    Prop where
  /-- The strip is step-connected. -/
  stepConnected : StepConnected G A C B
  /-- The path `R₀` is a banister. -/
  isBanister : IsBanister G A C B a₀ R₀ b₀
  /-- The banister has length at least three. -/
  three_le_length : 3 ≤ pathLength R₀

/-- The vertex set of a staircase: the vertices of `R₀` together with `A ∪ B ∪ C`. -/
@[expose] def staircaseVertices (A C B : Set V) (R₀ : List V) : Set V :=
  {v : V | v ∈ R₀} ∪ (A ∪ B ∪ C)

/-- The staircase is maximal: no staircase with strip `(A', C', B')`, where `A ⊆ A'`, `B ⊆ B'` and
`C ⊆ C'`, has a strictly larger strip vertex set. -/
structure MaximalStaircase (G : SimpleGraph V) (A C B : Set V) (a₀ : V) (R₀ : List V)
    (b₀ : V) : Prop extends IsStaircase G A C B a₀ R₀ b₀ where
  /-- No staircase has a larger strip. -/
  not_ssubset : ∀ {A' C' B' : Set V} {a₀' : V} {R₀' : List V} {b₀' : V},
    IsStaircase G A' C' B' a₀' R₀' b₀' → A ⊆ A' → B ⊆ B' → C ⊆ C' →
      ¬ (A ∪ B ∪ C) ⊂ (A' ∪ B' ∪ C')

/-- The set `X` is local for the staircase: it lies inside `A ∪ B ∪ C`, inside the vertex set of
`R₀`, inside `A ∪ {a₀}`, or inside `B ∪ {b₀}`. -/
@[expose]
def LocalForStaircase (A C B : Set V) (a₀ : V) (R₀ : List V) (b₀ : V) (X : Set V) : Prop :=
  X ⊆ A ∪ B ∪ C ∨ X ⊆ {v : V | v ∈ R₀} ∨ X ⊆ A ∪ {a₀} ∨ X ⊆ B ∪ {b₀}

/-- The vertex `v` is minor for the staircase: it lies outside the staircase, and its neighbours in
the staircase form a local set. -/
@[expose] def MinorForStaircase (G : SimpleGraph V) (A C B : Set V) (a₀ : V) (R₀ : List V) (b₀ : V)
    (v : V) : Prop :=
  v ∉ staircaseVertices A C B R₀ ∧
    LocalForStaircase A C B a₀ R₀ b₀ (G.neighborSet v ∩ staircaseVertices A C B R₀)

/-- The vertex `v` is major for the staircase: it lies outside the staircase and has neighbours in
`A`, in `B` and in `R₀`. -/
structure MajorForStaircase (G : SimpleGraph V) (A C B : Set V) (R₀ : List V) (v : V) :
    Prop where
  /-- The vertex lies outside the staircase. -/
  notMem : v ∉ staircaseVertices A C B R₀
  /-- The vertex has a neighbour in `A`. -/
  exists_adj_left : ∃ x ∈ A, G.Adj v x
  /-- The vertex has a neighbour in `B`. -/
  exists_adj_right : ∃ y ∈ B, G.Adj v y
  /-- The vertex has a neighbour on `R₀`. -/
  exists_adj_banister : ∃ z : V, z ∈ R₀ ∧ G.Adj v z

/-- The vertex `v` is left-diagonal: it lies outside the staircase and is complete to `A ∪ {b₀}`. -/
structure LeftDiagonal (G : SimpleGraph V) (A C B : Set V) (R₀ : List V) (b₀ : V) (v : V) :
    Prop where
  /-- The vertex lies outside the staircase. -/
  notMem : v ∉ staircaseVertices A C B R₀
  /-- The vertex is complete to `A ∪ {b₀}`. -/
  complete : VertexComplete G v (A ∪ {b₀})

/-- The vertex `v` is right-diagonal: it lies outside the staircase and is complete to `B ∪ {a₀}`.
-/
structure RightDiagonal (G : SimpleGraph V) (A C B : Set V) (a₀ : V) (R₀ : List V) (v : V) :
    Prop where
  /-- The vertex lies outside the staircase. -/
  notMem : v ∉ staircaseVertices A C B R₀
  /-- The vertex is complete to `B ∪ {a₀}`. -/
  complete : VertexComplete G v (B ∪ {a₀})

/-- The vertex `v` is central: it lies outside the staircase, is complete to `A ∪ B`, and is
nonadjacent to both `a₀` and `b₀`. -/
structure CentralForStaircase (G : SimpleGraph V) (A C B : Set V) (a₀ : V) (R₀ : List V)
    (b₀ : V) (v : V) : Prop where
  /-- The vertex lies outside the staircase. -/
  notMem : v ∉ staircaseVertices A C B R₀
  /-- The vertex is complete to `A ∪ B`. -/
  complete : VertexComplete G v (A ∪ B)
  /-- The vertex is not adjacent to `a₀`. -/
  not_adj_left : ¬ G.Adj v a₀
  /-- The vertex is not adjacent to `b₀`. -/
  not_adj_right : ¬ G.Adj v b₀

/-- The staircase is strongly maximal: it is maximal, and either `C` is nonempty or no staircase of
the complement `Gᶜ` has a strip vertex set strictly containing `A ∪ B ∪ C`. -/
structure StronglyMaximalStaircase (G : SimpleGraph V) (A C B : Set V) (a₀ : V) (R₀ : List V)
    (b₀ : V) : Prop extends MaximalStaircase G A C B a₀ R₀ b₀ where
  /-- The set `C` is nonempty, or no staircase of the complement has a larger strip. -/
  nonempty_or_not_ssubset : C.Nonempty ∨
    ∀ {A' C' B' : Set V} {a₀' : V} {R' : List V} {b₀' : V},
      IsStaircase Gᶜ A' C' B' a₀' R' b₀' → ¬ (A ∪ B ∪ C) ⊂ (A' ∪ B' ∪ C')

/-- The staircase and the set `Q` form a 2-breaker. The staircase is strongly maximal, and `Q` is
anticonnected and disjoint from the staircase. Some vertex of `A` and some vertex of `B` are
complete to `Q`, neither `a₀` nor `b₀` is complete to `Q`, and some vertex of `R₀` is complete to
`Q`. -/
structure IsTwoBreaker (G : SimpleGraph V) (A C B : Set V) (a₀ : V) (R₀ : List V) (b₀ : V)
    (Q : Set V) : Prop extends StronglyMaximalStaircase G A C B a₀ R₀ b₀ where
  /-- The set `Q` avoids the staircase. -/
  notMem : ∀ q ∈ Q, q ∉ staircaseVertices A C B R₀
  /-- The set `Q` is anticonnected. -/
  anticonnectedSet : AnticonnectedSet G Q
  /-- Some vertex of `A` is complete to `Q`. -/
  exists_left_complete : ∃ a ∈ A, VertexComplete G a Q
  /-- Some vertex of `B` is complete to `Q`. -/
  exists_right_complete : ∃ b ∈ B, VertexComplete G b Q
  /-- The vertex `a₀` is not complete to `Q`. -/
  not_vertexComplete_a₀ : ¬ VertexComplete G a₀ Q
  /-- The vertex `b₀` is not complete to `Q`. -/
  not_vertexComplete_b₀ : ¬ VertexComplete G b₀ Q
  /-- Some vertex of `R₀` is complete to `Q`. -/
  exists_banister_complete : ∃ r ∈ R₀, VertexComplete G r Q

/-- The staircase and the vertex `x` form a 3-breaker: the staircase is strongly maximal, and `x`
lies outside it, is complete to `B`, and is neither complete nor anticomplete to `A`. -/
structure IsThreeBreaker (G : SimpleGraph V) (A C B : Set V) (a₀ : V) (R₀ : List V)
    (b₀ : V) (x : V) : Prop extends StronglyMaximalStaircase G A C B a₀ R₀ b₀ where
  /-- The vertex lies outside the staircase. -/
  notMem : x ∉ staircaseVertices A C B R₀
  /-- The vertex is complete to `B`. -/
  complete_right : VertexComplete G x B
  /-- The vertex is not complete to `A`. -/
  not_complete_left : ¬ VertexComplete G x A
  /-- The vertex is not anticomplete to `A`. -/
  not_anticomplete_left : ¬ VertexAnticomplete G x A

/-! ### Strips given by one step -/

/-- Exchanging the two rungs of a step gives a step. -/
theorem IsStep.symm {G : SimpleGraph V} {A C B : Set V} {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V}
    (h : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) : IsStep G A C B a₂ R₂ b₂ a₁ R₁ b₁ :=
  ⟨h.rung₂, h.rung₁, fun z hz₂ hz₁ => h.disjoint z hz₁ hz₂, h.adj_iff.symm⟩

/-- An edge from `A` to `B` is a rung, where `A` and `B` are disjoint. -/
theorem isRungOfStrip_of_adj {G : SimpleGraph V} {A C B : Set V} (hAB : Disjoint A B) {a b : V}
    (ha : a ∈ A) (hb : b ∈ B) (hab : G.Adj a b) : IsRungOfStrip G A C B a [a, b] b := by
  refine ⟨⟨isPathList_pair hab, rfl, rfl⟩, ha, hb, fun w hw hwA => ?_, fun w hw hwB => ?_,
    fun _ h => absurd h List.not_mem_nil⟩ <;> rcases List.mem_pair.mp hw with rfl | rfl
  exacts [rfl, (hAB.notMem_of_mem_left hwA hb).elim, (hAB.notMem_of_mem_left ha hwB).elim, rfl]

/-- Let `a₁, a₂ ∈ A` and `b₁, b₂ ∈ B`, where `A` and `B` are disjoint. If `a₁b₁`, `a₂b₂`, `a₁a₂` and
`b₁b₂` are edges and `a₁b₂` and `b₁a₂` are not, then the edges `a₁b₁` and `a₂b₂` form a step. -/
theorem isStep_of_edges {G : SimpleGraph V} {A C B : Set V} (hAB : Disjoint A B) {a₁ b₁ a₂ b₂ : V}
    (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ B) (ha₂ : a₂ ∈ A) (hb₂ : b₂ ∈ B)
    (h₁ : G.Adj a₁ b₁) (h₂ : G.Adj a₂ b₂) (ha : G.Adj a₁ a₂) (hb : G.Adj b₁ b₂)
    (hab : ¬ G.Adj a₁ b₂) (hba : ¬ G.Adj b₁ a₂) :
    IsStep G A C B a₁ [a₁, b₁] b₁ a₂ [a₂, b₂] b₂ := by
  have hne := hAB.ne_of_mem
  refine ⟨isRungOfStrip_of_adj hAB ha₁ hb₁ h₁, isRungOfStrip_of_adj hAB ha₂ hb₂ h₂, ?_, ?_⟩
  · intro z hz₁ hz₂
    rcases List.mem_pair.mp hz₁ with rfl | rfl <;> rcases List.mem_pair.mp hz₂ with h | h
    exacts [ha.ne h, hne ha₁ hb₂ h, hne ha₂ hb₁ h.symm, hb.ne h]
  · intro u hu v hv
    rcases List.mem_pair.mp hu with rfl | rfl <;> rcases List.mem_pair.mp hv with rfl | rfl
    · exact iff_of_true ha (Or.inl ⟨rfl, rfl⟩)
    · exact iff_of_false hab
        (fun h => h.elim (fun h => hne ha₂ hb₂ h.2.symm) (fun h => hne ha₁ hb₁ h.1))
    · exact iff_of_false hba
        (fun h => h.elim (fun h => hne ha₁ hb₁ h.1.symm) (fun h => hne ha₂ hb₂ h.2))
    · exact iff_of_true hb (Or.inr ⟨rfl, rfl⟩)

/-- Let `A`, `B` and `C` be pairwise disjoint sets, let `a₁-R₁-b₁, a₂-R₂-b₂` be a step of the strip
`(A, C, B)`, and suppose that every vertex of the strip lies on `R₁` or on `R₂`. Then the strip is
step-connected: the only partition of `A` into two nonempty sets separates `a₁` from `a₂`, and the
same holds for `B`. -/
theorem DisjointStrip.stepConnected_of_isStep {G : SimpleGraph V} {A C B : Set V} {a₁ b₁ a₂ b₂ : V}
    {R₁ R₂ : List V} (hdisj : DisjointStrip A C B)
    (h : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) (hcover : ∀ v ∈ A ∪ B ∪ C, v ∈ R₁ ∨ v ∈ R₂) :
    StepConnected G A C B := by
  refine ⟨hdisj, ⟨a₁, h.rung₁.left_mem⟩, ⟨b₁, h.rung₁.right_mem⟩, fun v hv => ?_,
    fun v hv => ⟨a₁, R₁, b₁, a₂, R₂, b₂, h, hcover v hv⟩, ?_⟩
  · rcases hcover v hv with hv | hv
    exacts [⟨a₁, R₁, b₁, h.rung₁, hv⟩, ⟨a₂, R₂, b₂, h.rung₂, hv⟩]
  · rintro X Y hXY hXYdisj ⟨x, hx⟩ ⟨y, hy⟩
    have hsep : ∀ {p q : V}, (∀ v ∈ X ∪ Y, v = p ∨ v = q) → (p ∈ X ∧ q ∈ Y) ∨ (q ∈ X ∧ p ∈ Y) := by
      intro p q hpq
      have hne := hXYdisj.ne_of_mem hx hy
      rcases hpq x (Or.inl hx) with rfl | rfl <;> rcases hpq y (Or.inr hy) with rfl | rfl
      exacts [absurd rfl hne, Or.inl ⟨hx, hy⟩, Or.inr ⟨hx, hy⟩, absurd rfl hne]
    rcases hXY with rfl | rfl
    · rcases hsep fun v hv => (hcover v (Or.inl (Or.inl hv))).imp (h.rung₁.eq_left v · hv)
        (h.rung₂.eq_left v · hv) with ⟨hX, hY⟩ | ⟨hX, hY⟩
      exacts [⟨_, _, _, _, _, _, h, Or.inl hX, Or.inl hY⟩,
        ⟨_, _, _, _, _, _, h.symm, Or.inl hX, Or.inl hY⟩]
    · rcases hsep fun v hv => (hcover v (Or.inl (Or.inr hv))).imp (h.rung₁.eq_right v · hv)
        (h.rung₂.eq_right v · hv) with ⟨hX, hY⟩ | ⟨hX, hY⟩
      exacts [⟨_, _, _, _, _, _, h, Or.inr hX, Or.inr hY⟩,
        ⟨_, _, _, _, _, _, h.symm, Or.inr hX, Or.inr hY⟩]

/-- A square `a₁-b₁-b₂-a₂-a₁` is a step-connected strip with `A = {a₁, a₂}`, `B = {b₁, b₂}` and
`C = ∅`: the edges `a₁b₁` and `a₂b₂` form a step. -/
theorem stepConnected_square {G : SimpleGraph V} {a₁ a₂ b₁ b₂ : V}
    (hAB : Disjoint ({a₁, a₂} : Set V) {b₁, b₂}) (h₁ : G.Adj a₁ b₁) (h₂ : G.Adj a₂ b₂)
    (ha : G.Adj a₁ a₂) (hb : G.Adj b₁ b₂) (hn₁ : ¬ G.Adj a₁ b₂) (hn₂ : ¬ G.Adj b₁ a₂) :
    StepConnected G {a₁, a₂} ∅ {b₁, b₂} := by
  refine DisjointStrip.stepConnected_of_isStep ⟨hAB, Set.disjoint_empty _, Set.disjoint_empty _⟩
    (isStep_of_edges hAB (by simp) (by simp) (by simp) (by simp) h₁ h₂ ha hb hn₁ hn₂) ?_
  rintro v (((rfl | rfl) | (rfl | rfl)) | h)
  exacts [Or.inl (by simp), Or.inr (by simp), Or.inl (by simp), Or.inr (by simp), h.elim]

/-! ### Examples

A strongly maximal staircase on eight vertices with one more vertex that gives a 2-breaker and a
3-breaker, and the same staircase with other vertices that give a 1-breaker and one vertex of each
kind. -/

/-- The edges of a graph with a staircase. The strip is the square `0-2-3-1-0`, with `A = {0, 1}`,
`B = {2, 3}` and `C = ∅`, and the banister is the path `4-5-6-7`, where `4` is complete to `A` and
`7` is complete to `B`. The vertex `8` outside the staircase sees `0`, `2`, `3` and `5`. -/
private def staircaseEdges : List (Fin 9 × Fin 9) :=
  [(0, 2), (1, 3), (0, 1), (2, 3), (4, 0), (4, 1), (7, 2), (7, 3), (4, 5), (5, 6), (6, 7),
    (8, 0), (8, 2), (8, 3), (8, 5)]

/-- The graph on nine vertices given by `staircaseEdges`. -/
private def staircaseWitness : SimpleGraph (Fin 9) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ staircaseEdges

private instance : DecidableRel staircaseWitness.Adj := fun x y => by
  unfold staircaseWitness; infer_instance

/-- In `staircaseWitness`, the square is a step-connected strip and `4-5-6-7` is a banister. So they
form a staircase. -/
private theorem isStaircase_staircaseWitness :
    IsStaircase staircaseWitness {0, 1} ∅ {2, 3} 4 [4, 5, 6, 7] 7 := by
  refine ⟨stepConnected_square (by rw [Set.disjoint_left]; decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide), ⟨⟨⟨by simp, by decide, fun i j hi hj => ?_⟩,
    rfl, rfl⟩, by decide,
    ⟨by decide, by unfold VertexComplete; decide, by unfold VertexAnticomplete; decide⟩,
    ⟨by decide, by unfold VertexComplete; decide, by unfold VertexAnticomplete; decide⟩, ?_⟩,
    by decide⟩
  · simp only [List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> decide +revert
  · unfold SimpleGraph.IsAntiCompleteBetween
    decide

/-- Let `H` be a graph on nine vertices such that every edge has an end with at least three
neighbours. Then the strip of a staircase in `H` has at most four vertices. If it had five, then the
banister would be a path `p-q-r-s` and all other vertices would be in the strip. So `p, r` would be
the only neighbours of `q`, and `q, s` the only neighbours of `r`. -/
private theorem ncard_le_four_of_isStaircase {H : SimpleGraph (Fin 9)}
    (hH : ∀ u v, H.Adj u v → (∀ p, ∃ x, H.Adj u x ∧ x ≠ p ∧ x ≠ v) ∨
      ∀ s, ∃ x, H.Adj v x ∧ x ≠ s ∧ x ≠ u)
    {A C B : Set (Fin 9)} {a₀ b₀ : Fin 9} {R₀ : List (Fin 9)}
    (h : IsStaircase H A C B a₀ R₀ b₀) : (A ∪ B ∪ C).ncard ≤ 4 := by
  by_contra! h5
  have h3 := h.three_le_length
  have hP := h.isBanister.isPathFrom.isPathList
  have hdisj : Disjoint {x | x ∈ R₀} (A ∪ B ∪ C) := Set.disjoint_left.mpr h.isBanister.notMem
  have hsum := Set.ncard_union_eq hdisj
  have hle := Set.ncard_le_card ({x | x ∈ R₀} ∪ (A ∪ B ∪ C))
  rw [ncard_setOf_mem hP.nodup] at hsum
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  unfold pathLength at h3
  have huniv := (Set.eq_univ_iff_ncard _).mpr
    (show ({x | x ∈ R₀} ∪ (A ∪ B ∪ C)).ncard = Nat.card (Fin 9) by
      rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
  obtain ⟨p, q, r, s, rfl⟩ := List.length_eq_four.mp (show R₀.length = 4 by omega)
  have hmem : ∀ v ∈ [q, r], ∀ x, H.Adj v x → x ∈ [p, q, r, s] := fun v hv x hvx =>
    (huniv.symm.subset (Set.mem_univ x)).resolve_right fun hx =>
      h.isBanister.interior_anticomplete (by simpa [interior] using hv) hx hvx
  have hadj := fun i j hi hj => hP.adj_iff (i := i) (j := j) hi hj
  have hqs : ¬ H.Adj q s := fun h => by simpa using (hadj 1 3 (by simp) (by simp)).mp h
  have hpr : ¬ H.Adj p r := fun h => by simpa using (hadj 0 2 (by simp) (by simp)).mp h
  rcases hH q r ((hadj 1 2 (by simp) (by simp)).mpr (by simp)) with h | h
  · obtain ⟨x, hx, hxp, hxr⟩ := h p
    have := hmem q (by simp) x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl
    exacts [hxp rfl, H.irrefl hx, hxr rfl, hqs hx]
  · obtain ⟨x, hx, hxs, hxq⟩ := h s
    have := hmem r (by simp) x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl
    exacts [hpr hx.symm, hxq rfl, H.irrefl hx, hxs rfl]

/-- The staircase of `staircaseWitness` is strongly maximal. In the graph and in its complement
every edge has an end with at least three neighbours, so no strip has more than four vertices. -/
private theorem stronglyMaximalStaircase_staircaseWitness :
    StronglyMaximalStaircase staircaseWitness {0, 1} ∅ {2, 3} 4 [4, 5, 6, 7] 7 := by
  have hcard : (({0, 1} ∪ {2, 3} ∪ ∅ : Set (Fin 9))).ncard = 4 := by
    rw [show ({0, 1} ∪ {2, 3} ∪ ∅ : Set (Fin 9)) = (({0, 1, 2, 3} : Finset (Fin 9)) : Set _) by
      ext x; fin_cases x <;> simp, Set.ncard_coe_finset]
    rfl
  refine ⟨⟨isStaircase_staircaseWitness, ?_⟩, Or.inr ?_⟩
  · intro A' C' B' a' R' b' h _ _ _ hlt
    have := hcard ▸ Set.ncard_lt_ncard hlt
    have := ncard_le_four_of_isStaircase (by decide) h
    omega
  · intro A' C' B' a' R' b' h hlt
    have := hcard ▸ Set.ncard_lt_ncard hlt
    have := ncard_le_four_of_isStaircase (by decide) h
    omega

/-- The strip `({0, 1}, ∅, {2, 3})` of `staircaseWitness` with the banister `4-5-6-7` is a strongly
maximal staircase. So it satisfies the weaker notions too. -/
example : DisjointStrip ({0, 1} : Set (Fin 9)) ∅ {2, 3} ∧
    StepConnected staircaseWitness {0, 1} ∅ {2, 3} ∧
    IsBanister staircaseWitness {0, 1} ∅ {2, 3} 4 [4, 5, 6, 7] 7 ∧
    IsStaircase staircaseWitness {0, 1} ∅ {2, 3} 4 [4, 5, 6, 7] 7 ∧
    MaximalStaircase staircaseWitness {0, 1} ∅ {2, 3} 4 [4, 5, 6, 7] 7 ∧
    StronglyMaximalStaircase staircaseWitness {0, 1} ∅ {2, 3} 4 [4, 5, 6, 7] 7 :=
  have h := stronglyMaximalStaircase_staircaseWitness
  ⟨h.stepConnected.toDisjointStrip, h.stepConnected, h.isBanister, h.toIsStaircase,
    h.toMaximalStaircase, h⟩

/-- The rungs `0-2` and `1-3` of `staircaseWitness` form a step. -/
example : IsRungOfStrip staircaseWitness {0, 1} ∅ {2, 3} 0 [0, 2] 2 ∧
    IsStep staircaseWitness {0, 1} ∅ {2, 3} 0 [0, 2] 2 1 [1, 3] 3 :=
  have hAB : Disjoint ({0, 1} : Set (Fin 9)) {2, 3} := by rw [Set.disjoint_left]; decide
  ⟨isRungOfStrip_of_adj hAB (by simp) (by simp) (by decide),
    isStep_of_edges hAB (by simp) (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)⟩

/-- The ends of the banister of `staircaseWitness` are a left-star and a right-star. -/
example : IsLeftStar staircaseWitness {0, 1} ∅ {2, 3} 4 ∧
    IsRightStar staircaseWitness {0, 1} ∅ {2, 3} 7 :=
  ⟨isStaircase_staircaseWitness.isBanister.isLeftStar,
    isStaircase_staircaseWitness.isBanister.isRightStar⟩

/-- In `staircaseWitness`, the staircase and the set `{8}` form a 2-breaker, and the staircase and
the vertex `8` form a 3-breaker. -/
example : IsTwoBreaker staircaseWitness {0, 1} ∅ {2, 3} 4 [4, 5, 6, 7] 7 {8} ∧
    IsThreeBreaker staircaseWitness {0, 1} ∅ {2, 3} 4 [4, 5, 6, 7] 7 8 := by
  have hK := stronglyMaximalStaircase_staircaseWitness
  refine ⟨⟨hK, by unfold staircaseVertices; decide, anticonnectedSet_singleton 8,
    ⟨0, by simp, ?_⟩, ⟨2, by simp, ?_⟩, ?_, ?_, 5, by simp, ?_⟩,
    hK, by unfold staircaseVertices; decide, ?_, ?_, ?_⟩
  all_goals first | (unfold VertexComplete; decide) | (unfold VertexAnticomplete; decide)

/-- The staircase of `staircaseWitness` with six other vertices. Vertex `8` has neighbours `0`, `4`
and `5`, and gives a 1-breaker with `F = {5, 6}` and `Q = {8}`. Vertices `9` to `13` are a minor, a
major, a left-diagonal, a right-diagonal and a central vertex for the staircase. -/
private def breakerEdges : List (Fin 14 × Fin 14) :=
  [(0, 2), (1, 3), (0, 1), (2, 3), (4, 0), (4, 1), (7, 2), (7, 3), (4, 5), (5, 6), (6, 7),
    (8, 0), (8, 4), (8, 5), (9, 0), (10, 0), (10, 2), (10, 5), (11, 0), (11, 1), (11, 7),
    (12, 2), (12, 3), (12, 4), (13, 0), (13, 1), (13, 2), (13, 3)]

/-- The graph on fourteen vertices given by `breakerEdges`. -/
private def breakerWitness : SimpleGraph (Fin 14) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ breakerEdges

private instance : DecidableRel breakerWitness.Adj := fun x y => by
  unfold breakerWitness; infer_instance

/-- In `breakerWitness`, the sets `F = {5, 6}` and `Q = {8}` form a 1-breaker. -/
example : IsOneBreaker breakerWitness {0, 1} ∅ {2, 3} {5, 6} {8} := by
  have hu : IsLeftStar breakerWitness {0, 1} ∅ {2, 3} 4 :=
    ⟨by decide, by unfold VertexComplete; decide, by unfold VertexAnticomplete; decide⟩
  have hw : IsRightStar breakerWitness {0, 1} ∅ {2, 3} 7 :=
    ⟨by decide, by unfold VertexComplete; decide, by unfold VertexAnticomplete; decide⟩
  refine ⟨stepConnected_square (by rw [Set.disjoint_left]; decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), by decide,
    (SimpleGraph.induce_pair_connected_of_adj (by decide : breakerWitness.Adj 5 6)).preconnected,
    by unfold SimpleGraph.IsAntiCompleteBetween; decide, ⟨7, hw, 6, by simp, by decide⟩,
    by decide, anticonnectedSet_singleton 8, ⟨1, by simp, 8, rfl, by decide⟩,
    ⟨2, by simp, 8, rfl, by decide⟩, Set.forall_mem_singleton.mpr ⟨5, by simp, by decide⟩,
    Set.forall_mem_singleton.mpr ⟨0, by simp, by decide⟩,
    ⟨4, hu, ⟨5, by simp, by decide⟩, by unfold VertexComplete; decide⟩,
    Set.forall_mem_singleton.mpr fun h => absurd (h.complete 1 (by simp)) (by decide)⟩

/-- In `breakerWitness`, the set `{0, 1}` is local, `9` is minor, `10` is major, `11` is
left-diagonal, `12` is right-diagonal and `13` is central for the staircase. -/
example : LocalForStaircase {0, 1} ∅ {2, 3} 4 [4, 5, 6, 7] 7 ({0, 1} : Set (Fin 14)) ∧
    MinorForStaircase breakerWitness {0, 1} ∅ {2, 3} 4 [4, 5, 6, 7] 7 9 ∧
    MajorForStaircase breakerWitness {0, 1} ∅ {2, 3} [4, 5, 6, 7] 10 ∧
    LeftDiagonal breakerWitness {0, 1} ∅ {2, 3} [4, 5, 6, 7] 7 11 ∧
    RightDiagonal breakerWitness {0, 1} ∅ {2, 3} 4 [4, 5, 6, 7] 12 ∧
    CentralForStaircase breakerWitness {0, 1} ∅ {2, 3} 4 [4, 5, 6, 7] 7 13 := by
  refine ⟨Or.inl fun x hx => Or.inl (Or.inl hx), ⟨by unfold staircaseVertices; decide, Or.inl ?_⟩,
    ⟨by unfold staircaseVertices; decide, ⟨0, by simp, by decide⟩, ⟨2, by simp, by decide⟩,
      ⟨5, by simp, by decide⟩⟩,
    ⟨by unfold staircaseVertices; decide, by unfold VertexComplete; decide⟩,
    ⟨by unfold staircaseVertices; decide, by unfold VertexComplete; decide⟩,
    ⟨by unfold staircaseVertices; decide, by unfold VertexComplete; decide, by decide, by decide⟩⟩
  intro x hx
  revert x
  simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, staircaseVertices]
  decide

end PaperLib.PerfectGraph
