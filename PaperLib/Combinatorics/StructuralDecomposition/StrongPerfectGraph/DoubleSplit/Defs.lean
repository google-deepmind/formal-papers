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
# Knots, strips and striations

Degenerate appearances of `K₄` can also be described by sets of paths and antipaths. A knot is a
quadruple of two paths and two antipaths with a fixed pattern of edges between them. A strip is a
triple of sets `(A, C, B)` in which every vertex lies on a rung, that is, a path from `A` to `B`
with interior in `C`. An antistrip is a strip of the complement. A striation is a family of at least
two strips and at least two antistrips that are pairwise disjoint, with odd rungs and antirungs and
fixed patterns of edges between them. This file defines knots, strips and striations, and what it
means for a set to be local for them or to resolve them.

## Main definitions

* `IsKnot`: two paths and two antipaths in the knot pattern
* `KnotInduces`: the vertex set of a knot
* `LocalForKnot`: local sets for a knot
* `ResolvesKnot`: sets that resolve a knot
* `IsSRung`: rungs of a triple of sets
* `IsStrip`: strips
* `stripVertices`: the vertex set of a triple
* `reverseStrip`: the reverse of a triple
* `IsAntistrip`: strips of the complement
* `ParallelStripAntistrip`: a strip and an antistrip that are parallel
* `CoParallel`: a strip and an antistrip that are co-parallel
* `AgreeOn`: two strips that agree on an antistrip
* `IsTwist`: two strips and two antistrips that form a twist
* `IsStriation`: striations
* `striationVertices`: the vertex set of a striation
* `LocalForStriation`: local sets for a striation
* `ResolvesStriation`: sets that resolve a striation
* `MaximalStriation`: striations with a largest vertex set

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-! ### Knots -/

/-- The quadruple `(P₁, P₂, Q₁, Q₂)` is a knot. Here `P₁, P₂` are paths with ends `a₁, b₁` and `a₂,
b₂`, and `Q₁, Q₂` are antipaths with ends `x₁, y₁` and `x₂, y₂`, all of length at least one and
pairwise disjoint. There are no edges between `P₁` and `P₂`, and `Q₁` is complete to `Q₂`. The only
edges from `P₁` to `{xⱼ, yⱼ}` are `a₁xⱼ` and `b₁yⱼ`, and the only edges from `P₂` to `{x₁, y₁}` are
`a₂x₁` and `b₂y₁`, while the only edges from `P₂` to `{x₂, y₂}` are `a₂y₂` and `b₂x₂`. Dually, the
only nonedges from `Qⱼ` to `{aᵢ, bᵢ}` are `aᵢyⱼ` and `bᵢxⱼ`, except that from `Q₂` to `{a₂, b₂}`
they are `a₂x₂` and `b₂y₂`. -/
@[expose] def IsKnot (G : SimpleGraph V) (P₁ P₂ Q₁ Q₂ : List V) : Prop :=
  ∃ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V,
    IsPathFrom G P₁ a₁ b₁ ∧ IsPathFrom G P₂ a₂ b₂ ∧
    IsAntipathFrom G Q₁ x₁ y₁ ∧ IsAntipathFrom G Q₂ x₂ y₂ ∧
    (∀ v ∈ P₁, v ∉ P₂) ∧ (∀ v ∈ P₁, v ∉ Q₁) ∧ (∀ v ∈ P₁, v ∉ Q₂) ∧
    (∀ v ∈ P₂, v ∉ Q₁) ∧ (∀ v ∈ P₂, v ∉ Q₂) ∧ (∀ v ∈ Q₁, v ∉ Q₂) ∧
    1 ≤ pathLength P₁ ∧ 1 ≤ pathLength P₂ ∧
    1 ≤ pathLength Q₁ ∧ 1 ≤ pathLength Q₂ ∧
    G.IsAntiCompleteBetween {v : V | v ∈ P₁} {v : V | v ∈ P₂} ∧
    G.IsCompleteBetween {v : V | v ∈ Q₁} {v : V | v ∈ Q₂} ∧
    (∀ u ∈ P₁, ∀ w ∈ ({x₁, y₁} : Set V),
      (G.Adj u w ↔ ((u = a₁ ∧ w = x₁) ∨ (u = b₁ ∧ w = y₁)))) ∧
    (∀ u ∈ P₁, ∀ w ∈ ({x₂, y₂} : Set V),
      (G.Adj u w ↔ ((u = a₁ ∧ w = x₂) ∨ (u = b₁ ∧ w = y₂)))) ∧
    (∀ u ∈ P₂, ∀ w ∈ ({x₁, y₁} : Set V),
      (G.Adj u w ↔ ((u = a₂ ∧ w = x₁) ∨ (u = b₂ ∧ w = y₁)))) ∧
    (∀ u ∈ P₂, ∀ w ∈ ({x₂, y₂} : Set V),
      (G.Adj u w ↔ ((u = a₂ ∧ w = y₂) ∨ (u = b₂ ∧ w = x₂)))) ∧
    (∀ u ∈ Q₁, ∀ w ∈ ({a₁, b₁} : Set V),
      (¬ G.Adj u w ↔ ((w = a₁ ∧ u = y₁) ∨ (w = b₁ ∧ u = x₁)))) ∧
    (∀ u ∈ Q₂, ∀ w ∈ ({a₁, b₁} : Set V),
      (¬ G.Adj u w ↔ ((w = a₁ ∧ u = y₂) ∨ (w = b₁ ∧ u = x₂)))) ∧
    (∀ u ∈ Q₁, ∀ w ∈ ({a₂, b₂} : Set V),
      (¬ G.Adj u w ↔ ((w = a₂ ∧ u = y₁) ∨ (w = b₂ ∧ u = x₁)))) ∧
    (∀ u ∈ Q₂, ∀ w ∈ ({a₂, b₂} : Set V),
      (¬ G.Adj u w ↔ ((w = a₂ ∧ u = x₂) ∨ (w = b₂ ∧ u = y₂))))

/-- The set `K` is the union of the vertex sets of `P₁, P₂, Q₁, Q₂`. The graph plays no role here.
-/
@[expose] def KnotInduces (P₁ P₂ Q₁ Q₂ : List V) (K : Set V) : Prop :=
  K = {v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂}

/-- The set `X` is local for the knot: it is disjoint from `P₁` or from `P₂`, it contains neither
the vertex set of `Q₁` nor that of `Q₂`, and its vertices in `P₁ ∪ P₂` are complete to its vertices
in `Q₁ ∪ Q₂`. -/
@[expose] def LocalForKnot (G : SimpleGraph V) (P₁ P₂ Q₁ Q₂ : List V) (X : Set V) : Prop :=
  (Disjoint X {v : V | v ∈ P₁} ∨ Disjoint X {v : V | v ∈ P₂}) ∧
  ¬ ({v : V | v ∈ Q₁} ⊆ X) ∧ ¬ ({v : V | v ∈ Q₂} ⊆ X) ∧
  G.IsCompleteBetween (X ∩ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂}))
    (X ∩ ({v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂}))

/-- The set `X` resolves the knot: it contains the vertex set of `Q₁` or of `Q₂`, it meets both `P₁`
and `P₂`, and it contains an end of every edge between `P₁ ∪ P₂` and `Q₁ ∪ Q₂`. -/
@[expose] def ResolvesKnot (G : SimpleGraph V) (P₁ P₂ Q₁ Q₂ : List V) (X : Set V) : Prop :=
  ({v : V | v ∈ Q₁} ⊆ X ∨ {v : V | v ∈ Q₂} ⊆ X) ∧
  (X ∩ {v : V | v ∈ P₁}).Nonempty ∧ (X ∩ {v : V | v ∈ P₂}).Nonempty ∧
  ∀ u ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} : Set V),
    ∀ w ∈ ({v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V), G.Adj u w → (u ∈ X ∨ w ∈ X)

/-! ### Strips and antistrips -/

/-- For a triple `S = (A, C, B)`, the list `p` is an `S`-rung: a path from a vertex of `A` to a
vertex of `B` whose only vertex in `A` is the first, whose only vertex in `B` is the last, and whose
interior lies in `C`. -/
@[expose] def IsSRung (G : SimpleGraph V) : Set V × Set V × Set V → List V → Prop
  | (A, C, B), p =>
      ∃ a b : V, IsPathFrom G p a b ∧ a ∈ A ∧ b ∈ B ∧
        (∀ v ∈ p.tail, v ∉ A) ∧ (∀ v ∈ p.dropLast, v ∉ B) ∧
        (∀ v ∈ interior p, v ∈ C)

/-- The triple `(A, C, B)` is a strip: the three sets are pairwise disjoint, `A` and `B` are
nonempty, and every vertex of `A ∪ B ∪ C` lies on a rung. -/
@[expose] def IsStrip (G : SimpleGraph V) : Set V × Set V × Set V → Prop
  | (A, C, B) =>
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      A.Nonempty ∧ B.Nonempty ∧
      ∀ v ∈ A ∪ B ∪ C, ∃ p : List V, IsSRung G (A, C, B) p ∧ v ∈ p

/-- The vertex set `A ∪ B ∪ C` of a triple `(A, C, B)`. -/
@[expose] def stripVertices : Set V × Set V × Set V → Set V
  | (A, C, B) => A ∪ B ∪ C

/-- The reverse `(B, C, A)` of a triple `(A, C, B)`. -/
@[expose] def reverseStrip : Set V × Set V × Set V → Set V × Set V × Set V
  | (A, C, B) => (B, C, A)

/-- The triple `T` is an antistrip: a strip of the complement `Gᶜ`. Its antirungs are its rungs in
`Gᶜ`. -/
@[expose] def IsAntistrip (G : SimpleGraph V) (T : Set V × Set V × Set V) : Prop := IsStrip Gᶜ T

/-! ### Parallel, co-parallel, agreement, twists -/

/-- The strip `(A, C, B)` and the antistrip `(X, Z, Y)` are parallel: `A` is complete to `X ∪ Z`,
`B` is complete to `Y ∪ Z`, `X` is anticomplete to `B ∪ C`, and `Y` is anticomplete to `A ∪ C`. -/
@[expose] def ParallelStripAntistrip (G : SimpleGraph V) :
    Set V × Set V × Set V → Set V × Set V × Set V → Prop
  | (A, C, B), (X, Z, Y) =>
      (G.IsCompleteBetween A (X ∪ Z) ∧ G.IsCompleteBetween B (Y ∪ Z)) ∧
      (G.IsAntiCompleteBetween X (B ∪ C) ∧ G.IsAntiCompleteBetween Y (A ∪ C))

/-- The strip `S` and the antistrip `T` are co-parallel: `S` is parallel to the reverse of `T`. -/
@[expose] def CoParallel (G : SimpleGraph V) (S T : Set V × Set V × Set V) : Prop :=
  ParallelStripAntistrip G S (reverseStrip T)

/-- The strips `S₁, S₂` agree on the antistrip `T`: both are parallel to `T`, or both are
co-parallel to `T`. -/
@[expose] def AgreeOn (G : SimpleGraph V) (S₁ S₂ T : Set V × Set V × Set V) : Prop :=
  (ParallelStripAntistrip G S₁ T ∧ ParallelStripAntistrip G S₂ T) ∨
  (CoParallel G S₁ T ∧ CoParallel G S₂ T)

/-- The quadruple `(S₁, S₂, T₁, T₂)` is a twist: the strips `S₁, S₂` agree on one of the antistrips
`T₁, T₂` and disagree on the other. Two strips disagree on an antistrip if one is parallel and the
other co-parallel to it. -/
@[expose] def IsTwist (G : SimpleGraph V) (S₁ S₂ T₁ T₂ : Set V × Set V × Set V) : Prop :=
  (AgreeOn G S₁ S₂ T₁ ∧
      ((ParallelStripAntistrip G S₁ T₂ ∧ CoParallel G S₂ T₂) ∨
        (CoParallel G S₁ T₂ ∧ ParallelStripAntistrip G S₂ T₂))) ∨
  (AgreeOn G S₁ S₂ T₂ ∧
      ((ParallelStripAntistrip G S₁ T₁ ∧ CoParallel G S₂ T₁) ∨
        (CoParallel G S₁ T₁ ∧ ParallelStripAntistrip G S₂ T₁)))

/-! ### Striations -/

/-- The strips `S i` and the antistrips `T j` form a striation. There are at least two of each, they
are pairwise disjoint, and all their rungs and antirungs have odd length. Different strips are
anticomplete, and different antistrips are complete. Each strip and each antistrip are parallel or
co-parallel. Every two strips form a twist with some two antistrips, and every two antistrips form a
twist with some two strips. -/
@[expose] def IsStriation (G : SimpleGraph V) {m n : ℕ}
    (S : Fin m → Set V × Set V × Set V) (T : Fin n → Set V × Set V × Set V) : Prop :=
  (∀ i : Fin m, IsStrip G (S i)) ∧
  (∀ j : Fin n, IsAntistrip G (T j)) ∧
  (∀ i i' : Fin m, i ≠ i' → Disjoint (stripVertices (S i)) (stripVertices (S i'))) ∧
  (∀ j j' : Fin n, j ≠ j' → Disjoint (stripVertices (T j)) (stripVertices (T j'))) ∧
  (∀ (i : Fin m) (j : Fin n), Disjoint (stripVertices (S i)) (stripVertices (T j))) ∧
  (∀ (i : Fin m) (p : List V), IsSRung G (S i) p → Odd (pathLength p)) ∧
  (∀ (j : Fin n) (p : List V), IsSRung Gᶜ (T j) p → Odd (pathLength p)) ∧
  2 ≤ m ∧ 2 ≤ n ∧
  (∀ i i' : Fin m, i < i' →
    G.IsAntiCompleteBetween (stripVertices (S i)) (stripVertices (S i'))) ∧
  (∀ j j' : Fin n, j < j' →
    G.IsCompleteBetween (stripVertices (T j)) (stripVertices (T j'))) ∧
  (∀ (i : Fin m) (j : Fin n),
    ParallelStripAntistrip G (S i) (T j) ∨ CoParallel G (S i) (T j)) ∧
  (∀ i i' : Fin m, i < i' →
    ∃ j j' : Fin n, j ≠ j' ∧ IsTwist G (S i) (S i') (T j) (T j')) ∧
  (∀ j j' : Fin n, j < j' →
    ∃ i i' : Fin m, i ≠ i' ∧ IsTwist G (S i) (S i') (T j) (T j'))

/-- The vertex set of a striation: the union of the vertex sets of all its strips and antistrips. -/
@[expose] def striationVertices {m n : ℕ}
    (S : Fin m → Set V × Set V × Set V) (T : Fin n → Set V × Set V × Set V) : Set V :=
  (⋃ i : Fin m, stripVertices (S i)) ∪ (⋃ j : Fin n, stripVertices (T j))

/-- The set `X` is local for the striation: it meets at most one strip, every antirung has a vertex
outside `X`, and the vertices of `X` in strips are complete to the vertices of `X` in antistrips. -/
@[expose] def LocalForStriation (G : SimpleGraph V) {m n : ℕ}
    (S : Fin m → Set V × Set V × Set V) (T : Fin n → Set V × Set V × Set V)
    (X : Set V) : Prop :=
  (∀ i i' : Fin m, (X ∩ stripVertices (S i)).Nonempty →
      (X ∩ stripVertices (S i')).Nonempty → i = i') ∧
  (∀ (j : Fin n) (p : List V), IsSRung Gᶜ (T j) p → ∃ v ∈ p, v ∉ X) ∧
  G.IsCompleteBetween (X ∩ (⋃ i : Fin m, stripVertices (S i)))
    (X ∩ (⋃ j : Fin n, stripVertices (T j)))

/-- The set `X` resolves the striation: at most one antistrip is not contained in `X`, every rung
meets `X`, and `X` contains an end of every edge between the strips and the antistrips. -/
@[expose] def ResolvesStriation (G : SimpleGraph V) {m n : ℕ}
    (S : Fin m → Set V × Set V × Set V) (T : Fin n → Set V × Set V × Set V)
    (X : Set V) : Prop :=
  (∀ j j' : Fin n, ¬ (stripVertices (T j) ⊆ X) → ¬ (stripVertices (T j') ⊆ X) → j = j') ∧
  (∀ (i : Fin m) (p : List V), IsSRung G (S i) p → ∃ v ∈ p, v ∈ X) ∧
  (∀ u ∈ (⋃ i : Fin m, stripVertices (S i)), ∀ w ∈ (⋃ j : Fin n, stripVertices (T j)),
    G.Adj u w → (u ∈ X ∨ w ∈ X))

/-- The striation is maximal: no striation of `G` has a strictly larger vertex set. -/
@[expose] def MaximalStriation (G : SimpleGraph V) {m n : ℕ}
    (S : Fin m → Set V × Set V × Set V) (T : Fin n → Set V × Set V × Set V) : Prop :=
  IsStriation G S T ∧
  ¬ ∃ (m' n' : ℕ) (S' : Fin m' → Set V × Set V × Set V)
      (T' : Fin n' → Set V × Set V × Set V),
      IsStriation G S' T' ∧ striationVertices S T ⊂ striationVertices S' T'

/-! ### The parts of the definition of a striation

These lemmas name the parts of a striation, so that proofs can write `h.isStrip i` instead of chains
of projections. -/

section Parts

variable {G : SimpleGraph V} {m n : ℕ} {S : Fin m → Set V × Set V × Set V}
  {T : Fin n → Set V × Set V × Set V}

/-- Each `S i` of a striation is a strip. -/
theorem IsStriation.isStrip (h : IsStriation G S T) (i : Fin m) : IsStrip G (S i) := h.1 i

/-- Each `T j` of a striation is an antistrip. -/
theorem IsStriation.isAntistrip (h : IsStriation G S T) (j : Fin n) : IsAntistrip G (T j) :=
  h.2.1 j

/-- Distinct strips of a striation are disjoint. -/
theorem IsStriation.disjoint_strips (h : IsStriation G S T) {i i' : Fin m} (hii' : i ≠ i') :
    Disjoint (stripVertices (S i)) (stripVertices (S i')) := by
  obtain ⟨-, -, hdisj, -, -, -, -, -, -, -, -, -, -, -⟩ := h
  exact hdisj i i' hii'

/-- Distinct antistrips of a striation are disjoint. -/
theorem IsStriation.disjoint_antistrips (h : IsStriation G S T) {j j' : Fin n} (hjj' : j ≠ j') :
    Disjoint (stripVertices (T j)) (stripVertices (T j')) := by
  obtain ⟨-, -, -, hdisj, -, -, -, -, -, -, -, -, -, -⟩ := h
  exact hdisj j j' hjj'

/-- In a striation, every strip is disjoint from every antistrip. -/
theorem IsStriation.disjoint_strip_antistrip (h : IsStriation G S T) (i : Fin m) (j : Fin n) :
    Disjoint (stripVertices (S i)) (stripVertices (T j)) := by
  obtain ⟨-, -, -, -, hdisj, -, -, -, -, -, -, -, -, -⟩ := h
  exact hdisj i j

/-- Every rung of a strip of a striation has odd length. -/
theorem IsStriation.odd_of_isSRung (h : IsStriation G S T) (i : Fin m) {p : List V}
    (hp : IsSRung G (S i) p) : Odd (pathLength p) := by
  obtain ⟨-, -, -, -, -, hodd, -, -, -, -, -, -, -, -⟩ := h
  exact hodd i p hp

/-- Every antirung of an antistrip of a striation has odd length. -/
theorem IsStriation.odd_of_isSRung_compl (h : IsStriation G S T) (j : Fin n) {p : List V}
    (hp : IsSRung Gᶜ (T j) p) : Odd (pathLength p) := by
  obtain ⟨-, -, -, -, -, -, hodd, -, -, -, -, -, -, -⟩ := h
  exact hodd j p hp

/-- A striation has at least two strips. -/
theorem IsStriation.two_le_m (h : IsStriation G S T) : 2 ≤ m := by
  obtain ⟨-, -, -, -, -, -, -, hm, -, -, -, -, -, -⟩ := h
  exact hm

/-- A striation has at least two antistrips. -/
theorem IsStriation.two_le_n (h : IsStriation G S T) : 2 ≤ n := by
  obtain ⟨-, -, -, -, -, -, -, -, hn, -, -, -, -, -⟩ := h
  exact hn

/-- Different strips of a striation are anticomplete. -/
theorem IsStriation.anticomplete_strips (h : IsStriation G S T) {i i' : Fin m} (hii' : i < i') :
    G.IsAntiCompleteBetween (stripVertices (S i)) (stripVertices (S i')) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hanti, -, -, -, -⟩ := h
  exact hanti i i' hii'

/-- Different antistrips of a striation are complete. -/
theorem IsStriation.complete_antistrips (h : IsStriation G S T) {j j' : Fin n} (hjj' : j < j') :
    G.IsCompleteBetween (stripVertices (T j)) (stripVertices (T j')) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hcomp, -, -, -⟩ := h
  exact hcomp j j' hjj'

/-- In a striation, each strip is parallel or co-parallel to each antistrip. -/
theorem IsStriation.parallel_or_coParallel (h : IsStriation G S T) (i : Fin m) (j : Fin n) :
    ParallelStripAntistrip G (S i) (T j) ∨ CoParallel G (S i) (T j) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hpar, -, -⟩ := h
  exact hpar i j

/-- In a striation, every two strips form a twist with some two antistrips. -/
theorem IsStriation.exists_isTwist_of_strips (h : IsStriation G S T) {i i' : Fin m}
    (hii' : i < i') : ∃ j j' : Fin n, j ≠ j' ∧ IsTwist G (S i) (S i') (T j) (T j') := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, htwist, -⟩ := h
  exact htwist i i' hii'

/-- In a striation, every two antistrips form a twist with some two strips. -/
theorem IsStriation.exists_isTwist_of_antistrips (h : IsStriation G S T) {j j' : Fin n}
    (hjj' : j < j') : ∃ i i' : Fin m, i ≠ i' ∧ IsTwist G (S i) (S i') (T j) (T j') := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, htwist⟩ := h
  exact htwist j j' hjj'

/-- A maximal striation is a striation. -/
theorem MaximalStriation.isStriation (h : MaximalStriation G S T) : IsStriation G S T := h.1

end Parts

/-! ### Examples -/

section Examples

/-- A rung of `({x}, ∅, {y})` with `x ≠ y` has no interior vertex, so it is the edge `xy` and has
odd length. -/
private theorem odd_of_isSRung_singleton {W : Type*} {H : SimpleGraph W} {x y : W} (hxy : x ≠ y)
    {p : List W} (hp : IsSRung H ({x}, ∅, {y}) p) : Odd (pathLength p) := by
  obtain ⟨a, b, ⟨-, ha, hb⟩, hax, hby, -, -, hint⟩ := hp
  rw [Set.mem_singleton_iff] at hax hby
  subst hax hby
  match p, ha, hb, hint with
  | [], ha, _, _ => simp at ha
  | [_], ha, hb, _ =>
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at ha hb
    exact absurd (ha.symm.trans hb) hxy
  | [_, _], _, _, _ => exact ⟨0, rfl⟩
  | _ :: v :: _ :: _, _, _, hint => exact absurd (hint v (by simp [interior])) (Set.notMem_empty v)

/-- For an edge `xy` of `H`, the triple `({x}, ∅, {y})` is a strip of `H`, with the rung `x-y`. -/
private theorem isStrip_singleton {W : Type*} {H : SimpleGraph W} {x y : W} (hxy : H.Adj x y) :
    IsStrip H ({x}, ∅, {y}) := by
  have hrung : IsSRung H ({x}, ∅, {y}) [x, y] := by
    refine ⟨x, y, ⟨⟨by simp, by simp [hxy.ne], fun i j hi hj => ?_⟩, rfl, rfl⟩, rfl, rfl,
      by simp [hxy.ne'], by simp [hxy.ne], by simp [interior]⟩
    simp only [List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp [hxy, hxy.symm]
  refine ⟨Set.disjoint_singleton.mpr hxy.ne, Set.disjoint_empty _, Set.disjoint_empty _,
    Set.singleton_nonempty x, Set.singleton_nonempty y, fun v hv => ⟨[x, y], hrung, ?_⟩⟩
  rcases hv with (rfl | rfl) | hv
  · simp
  · simp
  · exact absurd hv (Set.notMem_empty v)

/-- The vertex sets of `({x}, ∅, {y})` and `({u}, ∅, {w})` are disjoint when `x, y, u, w` are
distinct. -/
private theorem disjoint_stripVertices_singleton {W : Type*} {x y u w : W}
    (h : x ≠ u ∧ x ≠ w ∧ y ≠ u ∧ y ≠ w) :
    Disjoint (stripVertices (({x} : Set W), (∅ : Set W), ({y} : Set W)))
      (stripVertices (({u} : Set W), (∅ : Set W), ({w} : Set W))) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp [stripVertices, h1.symm, h2.symm, h3.symm, h4.symm]

/-- The vertex set of `({x}, ∅, {y})` is complete to that of `({u}, ∅, {w})` when each of `x, y`
is adjacent to each of `u, w`. -/
private theorem isCompleteBetween_stripVertices_singleton {W : Type*} {H : SimpleGraph W}
    {x y u w : W} (h : H.Adj x u ∧ H.Adj x w ∧ H.Adj y u ∧ H.Adj y w) :
    H.IsCompleteBetween (stripVertices (({x} : Set W), (∅ : Set W), ({y} : Set W)))
      (stripVertices (({u} : Set W), (∅ : Set W), ({w} : Set W))) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rintro a ((rfl | rfl) | ha) b ((rfl | rfl) | hb) <;>
    first | assumption | exact absurd ha (Set.notMem_empty a) | exact absurd hb (Set.notMem_empty b)

/-- The vertex set of `({x}, ∅, {y})` is anticomplete to that of `({u}, ∅, {w})` when neither of
`x, y` is adjacent to either of `u, w`. -/
private theorem isAntiCompleteBetween_stripVertices_singleton {W : Type*} {H : SimpleGraph W}
    {x y u w : W} (h : ¬ H.Adj x u ∧ ¬ H.Adj x w ∧ ¬ H.Adj y u ∧ ¬ H.Adj y w) :
    H.IsAntiCompleteBetween (stripVertices (({x} : Set W), (∅ : Set W), ({y} : Set W)))
      (stripVertices (({u} : Set W), (∅ : Set W), ({w} : Set W))) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rintro a ((rfl | rfl) | ha) b ((rfl | rfl) | hb) <;>
    first | assumption | exact absurd ha (Set.notMem_empty a) | exact absurd hb (Set.notMem_empty b)

/-- The strip `({a}, ∅, {b})` and the antistrip `({c}, ∅, {d})` are parallel when `a` sees `c`,
`b` sees `d`, `c` misses `b` and `d` misses `a`. -/
private theorem parallel_singleton {W : Type*} {H : SimpleGraph W} {a b c d : W}
    (h : H.Adj a c ∧ H.Adj b d ∧ ¬ H.Adj c b ∧ ¬ H.Adj d a) :
    ParallelStripAntistrip H ({a}, ∅, {b}) ({c}, ∅, {d}) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> intro x hx y hy <;>
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false] at hx hy <;>
    subst hx hy <;> assumption

/-- The graph of the striation witness below. Its vertices are `aᵢ = 2i`, `bᵢ = 2i + 1`,
`cⱼ = 4 + 2j` and `dⱼ = 5 + 2j` for `i, j < 2`. Its edges are `a₀b₀` and `a₁b₁`, all edges
between `{c₀, d₀}` and `{c₁, d₁}`, the edges `aᵢcⱼ` and `bᵢdⱼ` unless `i = j = 1`, and the edges
`a₁d₁` and `b₁c₁`. -/
private def striationWitness : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ ([(0, 1), (2, 3), (4, 6), (4, 7), (5, 6), (5, 7),
    (0, 4), (1, 5), (0, 6), (1, 7), (2, 4), (3, 5), (2, 7), (3, 6)] : List (Fin 8 × Fin 8))

private instance : DecidableRel striationWitness.Adj := fun x y => by
  unfold striationWitness; infer_instance

/-- The strips `({aᵢ}, ∅, {bᵢ})` of `striationWitness`. -/
private def witnessStrip (i : Fin 2) : Set (Fin 8) × Set (Fin 8) × Set (Fin 8) :=
  ({![0, 2] i}, ∅, {![1, 3] i})

/-- The antistrips `({cⱼ}, ∅, {dⱼ})` of `striationWitness`. -/
private def witnessAntistrip (j : Fin 2) : Set (Fin 8) × Set (Fin 8) × Set (Fin 8) :=
  ({![4, 6] j}, ∅, {![5, 7] j})

/-- The two strips and two antistrips of `striationWitness` form a striation. The first strip is
parallel to both antistrips, and the second strip is parallel to the first antistrip and
co-parallel to the second, so the two strips and the two antistrips form a twist. -/
example : IsStriation striationWitness witnessStrip witnessAntistrip := by
  have hpar : ∀ i j : Fin 2, i = 0 ∨ j = 0 →
      ParallelStripAntistrip striationWitness (witnessStrip i) (witnessAntistrip j) := by
    intro i j h
    exact parallel_singleton (by revert h; fin_cases i <;> fin_cases j <;> decide)
  have hcop : CoParallel striationWitness (witnessStrip 1) (witnessAntistrip 1) :=
    parallel_singleton (by decide)
  have htwist : IsTwist striationWitness (witnessStrip 0) (witnessStrip 1) (witnessAntistrip 0)
      (witnessAntistrip 1) :=
    Or.inl ⟨Or.inl ⟨hpar 0 0 (Or.inl rfl), hpar 1 0 (Or.inr rfl)⟩,
      Or.inl ⟨hpar 0 1 (Or.inl rfl), hcop⟩⟩
  refine ⟨fun i => isStrip_singleton (by fin_cases i <;> decide),
    fun j => isStrip_singleton (by fin_cases j <;> decide),
    fun i i' h => disjoint_stripVertices_singleton
      (by revert h; fin_cases i <;> fin_cases i' <;> decide),
    fun j j' h => disjoint_stripVertices_singleton
      (by revert h; fin_cases j <;> fin_cases j' <;> decide),
    fun i j => disjoint_stripVertices_singleton (by fin_cases i <;> fin_cases j <;> decide),
    fun i p hp => odd_of_isSRung_singleton (by fin_cases i <;> decide) hp,
    fun j p hp => odd_of_isSRung_singleton (by fin_cases j <;> decide) hp, le_rfl, le_rfl,
    fun i i' h => isAntiCompleteBetween_stripVertices_singleton
      (by revert h; fin_cases i <;> fin_cases i' <;> decide),
    fun j j' h => isCompleteBetween_stripVertices_singleton
      (by revert h; fin_cases j <;> fin_cases j' <;> decide),
    fun i j => ?_, fun i i' h => ⟨0, 1, by decide, ?_⟩, fun j j' h => ⟨0, 1, by decide, ?_⟩⟩
  · by_cases h : i = 0 ∨ j = 0
    · exact Or.inl (hpar i j h)
    · obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 1 := by revert h; fin_cases i <;> fin_cases j <;> decide
      exact Or.inr hcop
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ i' = 1 := by revert h; fin_cases i <;> fin_cases i' <;> decide
    exact htwist
  · obtain ⟨rfl, rfl⟩ : j = 0 ∧ j' = 1 := by revert h; fin_cases j <;> fin_cases j' <;> decide
    exact htwist

end Examples

end PaperLib.PerfectGraph
