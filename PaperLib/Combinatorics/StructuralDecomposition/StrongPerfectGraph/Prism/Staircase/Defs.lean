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
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Step-connected strips and staircases

Let `(A, C, B)` be a strip, so that every vertex of the strip lies on a rung from `A` to `B` with
interior in `C`. A step is a pair of disjoint rungs whose only edges join their ends in `A` and
their ends in `B`. The strip is step-connected if every vertex lies in a step, and for every
partition of `A` or of `B` into two nonempty parts some step has an end in each part. A banister is
a path outside the strip from a vertex complete to `A` to a vertex complete to `B`. A staircase is a
step-connected strip together with a banister of length at least three. This file defines these
notions, 1-breakers and 2-breakers, and the kinds of vertices outside a staircase.

## Main definitions

* `IsRungOfStrip`: rungs of a strip
* `IsStep`: steps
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
  adj_iff : ∀ u ∈ R₁, ∀ v ∈ R₂, (G.Adj u v ↔ (u = a₁ ∧ v = a₂) ∨ (u = b₁ ∧ v = b₂))

/-- `steppedEdges G A C B` is the set of stepped edges of the strip `S = (A, C, B)`,
an edge being an unordered pair `s(x, y) : Sym2 V` as in Mathlib's
`SimpleGraph.edgeSet`. -/
private def steppedEdges (G : SimpleGraph V) (A C B : Set V) : Set (Sym2 V) :=
  {e : Sym2 V | ∃ (a₁ : V) (R₁ : List V) (b₁ : V) (a₂ : V) (R₂ : List V) (b₂ : V),
    IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂ ∧ (e = s(a₁, a₂) ∨ e = s(b₁, b₂))}

/-- The triple `(A, C, B)` is a step-connected strip. The three sets are pairwise disjoint, `A` and
`B` are nonempty, and every vertex of `A ∪ B ∪ C` lies on a rung and in a step. For every partition
of `A`, or of `B`, into two nonempty sets `X, Y`, some step has an end of its first rung in `X` and
an end of its second rung in `Y`. -/
structure StepConnected (G : SimpleGraph V) (A C B : Set V) : Prop where
  /-- The sets `A`, `B` and `C` are pairwise disjoint. -/
  disjoint : Disjoint A B ∧ Disjoint A C ∧ Disjoint B C
  /-- The sets `A` and `B` are nonempty. -/
  nonempty : A.Nonempty ∧ B.Nonempty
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
left-star and a neighbour that is a right-star. The set `Q` is anticonnected and disjoint from the
strip and from `F`. Some vertex of `A` and some vertex of `B` each have a nonneighbour in `Q`. Every
vertex of `Q` has a neighbour in `F` and a neighbour in the strip. Some left-star with a neighbour
in `F` is complete to `Q`, and no vertex of `Q` is a left-star. -/
structure IsOneBreaker (G : SimpleGraph V) (A C B F Q : Set V) : Prop where
  /-- The strip is step-connected. -/
  stepConnected : StepConnected G A C B
  /-- The set `F` avoids the strip, is connected, is anticomplete to the strip, and has a neighbour
  that is a left-star and a neighbour that is a right-star. -/
  f_spec : (∀ v ∈ F, v ∉ A ∪ B ∪ C) ∧ ConnectedSet G F ∧
      G.IsAntiCompleteBetween F (A ∪ B ∪ C) ∧
      (∃ u : V, IsLeftStar G A C B u ∧ ∃ f ∈ F, G.Adj u f) ∧
      (∃ w : V, IsRightStar G A C B w ∧ ∃ f ∈ F, G.Adj w f)
  /-- The set `Q` avoids the strip and `F`, and is anticonnected. -/
  q_spec : (∀ v ∈ Q, v ∉ (A ∪ B ∪ C) ∪ F) ∧ AnticonnectedSet G Q
  /-- Some vertex of `A` and some vertex of `B` have a nonneighbour in `Q`. -/
  exists_nonadj : (∃ a ∈ A, ∃ q ∈ Q, ¬ G.Adj a q) ∧ (∃ b ∈ B, ∃ q ∈ Q, ¬ G.Adj b q)
  /-- Every vertex of `Q` has a neighbour in `F` and a neighbour in the strip. -/
  q_adj : ∀ q ∈ Q, (∃ f ∈ F, G.Adj q f) ∧ (∃ w ∈ A ∪ B ∪ C, G.Adj q w)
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
@[expose] def MaximalStaircase (G : SimpleGraph V) (A C B : Set V) (a₀ : V) (R₀ : List V)
    (b₀ : V) : Prop :=
  IsStaircase G A C B a₀ R₀ b₀ ∧
    ¬ ∃ (A' C' B' : Set V) (a₀' : V) (R₀' : List V) (b₀' : V),
        IsStaircase G A' C' B' a₀' R₀' b₀' ∧
          A ⊆ A' ∧ B ⊆ B' ∧ C ⊆ C' ∧ (A ∪ B ∪ C) ⊂ (A' ∪ B' ∪ C')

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
@[expose] def LeftDiagonal (G : SimpleGraph V) (A C B : Set V) (R₀ : List V) (b₀ : V) (v : V) :
    Prop :=
  v ∉ staircaseVertices A C B R₀ ∧ VertexComplete G v (A ∪ {b₀})

/-- The vertex `v` is right-diagonal: it lies outside the staircase and is complete to `B ∪ {a₀}`.
-/
@[expose] def RightDiagonal (G : SimpleGraph V) (A C B : Set V) (a₀ : V) (R₀ : List V) (v : V) :
    Prop :=
  v ∉ staircaseVertices A C B R₀ ∧ VertexComplete G v (B ∪ {a₀})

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
@[expose] def StronglyMaximalStaircase (G : SimpleGraph V) (A C B : Set V) (a₀ : V) (R₀ : List V)
    (b₀ : V) : Prop :=
  MaximalStaircase G A C B a₀ R₀ b₀ ∧
    (C.Nonempty ∨
      ¬ ∃ (A' C' B' : Set V) (a₀' : V) (R' : List V) (b₀' : V),
          IsStaircase Gᶜ A' C' B' a₀' R' b₀' ∧ (A ∪ B ∪ C) ⊂ (A' ∪ B' ∪ C'))

/-- The staircase and the set `Q` form a 2-breaker. The staircase is strongly maximal, and `Q` is
anticonnected and disjoint from the staircase. Some vertex of `A` and some vertex of `B` are
complete to `Q`, neither `a₀` nor `b₀` is complete to `Q`, and some vertex of `R₀` is complete to
`Q`. -/
structure IsTwoBreaker (G : SimpleGraph V) (A C B : Set V) (a₀ : V) (R₀ : List V) (b₀ : V)
    (Q : Set V) : Prop where
  /-- The staircase is strongly maximal. -/
  stronglyMaximal : StronglyMaximalStaircase G A C B a₀ R₀ b₀
  /-- The set `Q` avoids the staircase and is anticonnected. -/
  q_spec : (∀ q ∈ Q, q ∉ staircaseVertices A C B R₀) ∧ AnticonnectedSet G Q
  /-- Some vertex of `A` and some vertex of `B` are complete to `Q`. -/
  exists_complete : (∃ a ∈ A, VertexComplete G a Q) ∧ (∃ b ∈ B, VertexComplete G b Q)
  /-- Neither `a₀` nor `b₀` is complete to `Q`. -/
  not_complete : ¬ VertexComplete G a₀ Q ∧ ¬ VertexComplete G b₀ Q
  /-- Some vertex of `R₀` is complete to `Q`. -/
  exists_banister_complete : ∃ r : V, r ∈ R₀ ∧ VertexComplete G r Q

/-! ### Examples

A staircase on eight vertices, and the same staircase with six more vertices that give a 1-breaker
and one vertex of each kind. There is no example of a 2-breaker here: checking that a staircase is
strongly maximal when a vertex outside it is present needs a long case analysis. -/

/-- An edge `ab` with `a ∈ A \ B` and `b ∈ B \ A` is a rung with two vertices. -/
private theorem isRungOfStrip_pair {G : SimpleGraph V} {A C B : Set V} {a b : V}
    (hab : G.Adj a b) (ha : a ∈ A) (hb : b ∈ B) (haB : a ∉ B) (hbA : b ∉ A) :
    IsRungOfStrip G A C B a [a, b] b := by
  refine ⟨⟨⟨by simp, by simp [hab.ne], fun i j hi hj => ?_⟩, rfl, rfl⟩, ha, hb, ?_, ?_, ?_⟩
  · simp only [List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp [hab, hab.symm]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro w (rfl | rfl) hw
    · rfl
    · exact absurd hw hbA
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro w (rfl | rfl) hw
    · exact absurd hw haB
    · rfl
  · simp [interior]

/-- A square `a₁-b₁-b₂-a₂-a₁` is a step-connected strip with `A = {a₁, a₂}`, `B = {b₁, b₂}` and
`C = ∅`: the rungs `a₁-b₁` and `a₂-b₂` form a step, in both orders. -/
private theorem stepConnected_square {G : SimpleGraph V} {a₁ a₂ b₁ b₂ : V}
    (hnd : [a₁, a₂, b₁, b₂].Nodup) (h₁ : G.Adj a₁ b₁) (h₂ : G.Adj a₂ b₂) (ha : G.Adj a₁ a₂)
    (hb : G.Adj b₁ b₂) (hn₁ : ¬ G.Adj a₁ b₂) (hn₂ : ¬ G.Adj a₂ b₁) :
    StepConnected G {a₁, a₂} ∅ {b₁, b₂} := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨h12, h1b1, h1b2⟩, ⟨h2b1, h2b2⟩, hb12, -⟩ := hnd
  have hr₁ : IsRungOfStrip G {a₁, a₂} ∅ {b₁, b₂} a₁ [a₁, b₁] b₁ :=
    isRungOfStrip_pair h₁ (by simp) (by simp) (by simp [h1b1, h1b2])
      (by simp [Ne.symm h1b1, Ne.symm h2b1])
  have hr₂ : IsRungOfStrip G {a₁, a₂} ∅ {b₁, b₂} a₂ [a₂, b₂] b₂ :=
    isRungOfStrip_pair h₂ (by simp) (by simp) (by simp [h2b1, h2b2])
      (by simp [Ne.symm h1b2, Ne.symm h2b2])
  have hs : IsStep G {a₁, a₂} ∅ {b₁, b₂} a₁ [a₁, b₁] b₁ a₂ [a₂, b₂] b₂ := by
    refine ⟨hr₁, hr₂, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro v (rfl | rfl) (h | h) <;> simp_all
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro u (rfl | rfl) v (rfl | rfl) <;> simp_all [eq_comm, G.adj_comm]
  have hs' : IsStep G {a₁, a₂} ∅ {b₁, b₂} a₂ [a₂, b₂] b₂ a₁ [a₁, b₁] b₁ := by
    refine ⟨hr₂, hr₁, fun v h h' => hs.disjoint v h' h, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro u (rfl | rfl) v (rfl | rfl) <;> simp_all [eq_comm, G.adj_comm]
  refine ⟨⟨?_, Set.disjoint_empty _, Set.disjoint_empty _⟩, ⟨⟨a₁, by simp⟩, ⟨b₁, by simp⟩⟩,
    ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro x (rfl | rfl) (h | h) <;> simp_all
  · rintro v (((rfl | rfl) | (rfl | rfl)) | h)
    · exact ⟨_, _, _, hr₁, by simp⟩
    · exact ⟨_, _, _, hr₂, by simp⟩
    · exact ⟨_, _, _, hr₁, by simp⟩
    · exact ⟨_, _, _, hr₂, by simp⟩
    · exact absurd h (Set.notMem_empty v)
  · rintro v (((rfl | rfl) | (rfl | rfl)) | h)
    · exact ⟨_, _, _, _, _, _, hs, by simp⟩
    · exact ⟨_, _, _, _, _, _, hs, by simp⟩
    · exact ⟨_, _, _, _, _, _, hs, by simp⟩
    · exact ⟨_, _, _, _, _, _, hs, by simp⟩
    · exact absurd h (Set.notMem_empty v)
  · intro X Y hXY hdisj ⟨x, hx⟩ ⟨y, hy⟩
    have hxy : x ≠ y := fun h => Set.disjoint_left.mp hdisj hx (h ▸ hy)
    have hx' : x ∈ X ∪ Y := Or.inl hx
    have hy' : y ∈ X ∪ Y := Or.inr hy
    rcases hXY with hXY | hXY <;> rw [hXY] at hx' hy' <;>
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact absurd rfl hxy
    · exact ⟨_, _, _, _, _, _, hs, Or.inl hx, Or.inl hy⟩
    · exact ⟨_, _, _, _, _, _, hs', Or.inl hx, Or.inl hy⟩
    · exact absurd rfl hxy
    · exact absurd rfl hxy
    · exact ⟨_, _, _, _, _, _, hs, Or.inr hx, Or.inr hy⟩
    · exact ⟨_, _, _, _, _, _, hs', Or.inr hx, Or.inr hy⟩
    · exact absurd rfl hxy

/-- The edges of a staircase on eight vertices. The strip is the square `0-2-3-1-0`, with
`A = {0, 1}`, `B = {2, 3}` and `C = ∅`, and the banister is the path `4-5-6-7`, where `4` is
complete to `A` and `7` is complete to `B`. -/
private def staircaseEdges : List (Fin 8 × Fin 8) :=
  [(0, 2), (1, 3), (0, 1), (2, 3), (4, 0), (4, 1), (7, 2), (7, 3), (4, 5), (5, 6), (6, 7)]

/-- The staircase on eight vertices given by `staircaseEdges`. -/
private def staircaseWitness : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ staircaseEdges

private instance : DecidableRel staircaseWitness.Adj := fun x y => by
  unfold staircaseWitness; infer_instance

/-- The banister `4-5-6-7` of `staircaseWitness`. -/
private theorem isBanister_staircaseWitness :
    IsBanister staircaseWitness {0, 1} ∅ {2, 3} 4 [4, 5, 6, 7] 7 := by
  refine ⟨⟨⟨by simp, by decide, fun i j hi hj => ?_⟩, rfl, rfl⟩, by decide,
    ⟨by decide, by unfold VertexComplete; decide, by unfold VertexAnticomplete; decide⟩,
    ⟨by decide, by unfold VertexComplete; decide, by unfold VertexAnticomplete; decide⟩, ?_⟩
  · simp only [List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> decide +revert
  · unfold SimpleGraph.IsAntiCompleteBetween
    decide

/-- `staircaseWitness` is a staircase. -/
private theorem isStaircase_staircaseWitness :
    IsStaircase staircaseWitness {0, 1} ∅ {2, 3} 4 [4, 5, 6, 7] 7 :=
  ⟨stepConnected_square (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), isBanister_staircaseWitness, by decide⟩

/-- In a graph on eight vertices, the strip of a staircase has at most four vertices, since the
banister has at least four vertices and avoids the strip. -/
private theorem ncard_le_four_of_isStaircase {H : SimpleGraph (Fin 8)} {A C B : Set (Fin 8)}
    {a₀ b₀ : Fin 8} {R₀ : List (Fin 8)} (h : IsStaircase H A C B a₀ R₀ b₀) :
    (A ∪ B ∪ C).ncard ≤ 4 := by
  have hlen : 4 ≤ R₀.length := by
    have := h.three_le_length
    simp only [pathLength] at this
    omega
  have hR : {x | x ∈ R₀}.ncard = R₀.length := by
    rw [show {x | x ∈ R₀} = ((R₀.toFinset : Finset (Fin 8)) : Set (Fin 8)) by ext; simp,
      Set.ncard_coe_finset, List.toFinset_card_of_nodup h.isBanister.isPathFrom.nodup]
  have hsub : {x | x ∈ R₀} ⊆ (A ∪ B ∪ C)ᶜ := fun x hx => h.isBanister.notMem x hx
  have hle := Set.ncard_le_ncard hsub
  have hsum := Set.ncard_add_ncard_compl (A ∪ B ∪ C)
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
  omega

/-- The strip of `staircaseWitness` has four vertices. -/
private theorem ncard_strip_staircaseWitness : (({0, 1} ∪ {2, 3} ∪ ∅ : Set (Fin 8))).ncard = 4 := by
  rw [show ({0, 1} ∪ {2, 3} ∪ ∅ : Set (Fin 8)) = (({0, 1, 2, 3} : Finset (Fin 8)) : Set (Fin 8)) by
    ext x; fin_cases x <;> simp, Set.ncard_coe_finset]
  rfl

/-- `staircaseWitness` is a maximal staircase: a larger strip would leave fewer than four vertices
for the banister. -/
private theorem maximalStaircase_staircaseWitness :
    MaximalStaircase staircaseWitness {0, 1} ∅ {2, 3} 4 [4, 5, 6, 7] 7 := by
  refine ⟨isStaircase_staircaseWitness, ?_⟩
  rintro ⟨A', C', B', a', R', b', h, -, -, -, hlt⟩
  have := Set.ncard_lt_ncard hlt
  have := ncard_le_four_of_isStaircase h
  rw [ncard_strip_staircaseWitness] at *
  omega

/-- `staircaseWitness` is a strongly maximal staircase. Its set `C` is empty, and a staircase of
the complement with a larger strip would leave fewer than four vertices for the banister. -/
example : StronglyMaximalStaircase staircaseWitness {0, 1} ∅ {2, 3} 4 [4, 5, 6, 7] 7 := by
  refine ⟨maximalStaircase_staircaseWitness, Or.inr ?_⟩
  rintro ⟨A', C', B', a', R', b', h, hlt⟩
  have := Set.ncard_lt_ncard hlt
  have := ncard_le_four_of_isStaircase h
  rw [ncard_strip_staircaseWitness] at *
  omega

/-- The rungs `0-2` and `1-3` of `staircaseWitness` form a step. -/
example : IsStep staircaseWitness {0, 1} ∅ {2, 3} 0 [0, 2] 2 1 [1, 3] 3 :=
  ⟨isRungOfStrip_pair (by decide) (by simp) (by simp) (by decide) (by decide),
    isRungOfStrip_pair (by decide) (by simp) (by simp) (by decide) (by decide), by decide,
    by decide⟩

/-- The ends of the banister of `staircaseWitness` are a left-star and a right-star. -/
example : IsLeftStar staircaseWitness {0, 1} ∅ {2, 3} 4 ∧
    IsRightStar staircaseWitness {0, 1} ∅ {2, 3} 7 :=
  ⟨isBanister_staircaseWitness.isLeftStar, isBanister_staircaseWitness.isRightStar⟩

/-- The graph `staircaseWitness` with six more vertices. Vertex `8` has neighbours `0`, `4` and
`5`, and gives a 1-breaker with `F = {5, 6}` and `Q = {8}`. Vertices `9` to `13` are a minor, a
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
  refine ⟨stepConnected_square (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), ⟨by decide,
      (SimpleGraph.induce_pair_connected_of_adj (by decide : breakerWitness.Adj 5 6)).preconnected,
      by unfold SimpleGraph.IsAntiCompleteBetween; decide, ⟨4, hu, 5, by simp, by decide⟩,
      ⟨7, hw, 6, by simp, by decide⟩⟩,
    ⟨by decide, fun x y => Subsingleton.elim x y ▸ SimpleGraph.Reachable.refl x⟩,
    ⟨⟨1, by simp, 8, rfl, by decide⟩, ⟨2, by simp, 8, rfl, by decide⟩⟩,
    fun q hq => ?_, ⟨4, hu, ⟨5, by simp, by decide⟩, by unfold VertexComplete; decide⟩,
    fun q hq h => ?_⟩
  · rw [Set.mem_singleton_iff] at hq
    subst hq
    exact ⟨⟨5, by simp, by decide⟩, ⟨0, by simp, by decide⟩⟩
  · rw [Set.mem_singleton_iff] at hq
    subst hq
    exact absurd (h.complete 1 (by simp)) (by decide)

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
