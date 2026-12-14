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
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar

/-!
# Prisms and hyperprisms

A prism consists of two disjoint triangles `{a₁, a₂, a₃}` and `{b₁, b₂, b₃}` and three paths `P₁,
P₂, P₃`, where `Pᵢ` joins `aᵢ` to `bᵢ` and the only edges between two of the paths are `aᵢaⱼ` and
`bᵢbⱼ`. A prism is long if some path has length more than one, and even if all three paths have even
length. A hyperprism replaces each path by three sets `Aᵢ, Cᵢ, Bᵢ` whose rungs play the role of
`Pᵢ`. This file defines prisms and hyperprisms, and the saturating sets, major vertices and local
sets for them.

## Main definitions

* `FormPrism`: three paths that form a prism
* `IsPrism`: the vertex set of a prism
* `IsLongPrism`: prisms with a path of length more than one
* `IsEvenPrism`: prisms whose paths have even length
* `IsOddPrism`: prisms that are not even
* `SaturatesPrism`: sets with two vertices of each triangle
* `MajorForPrism`: major vertices for a prism
* `LocalForPrism`: local sets for a prism
* `IsRungOfHyperprism`: rungs of a hyperprism
* `IsHyperprism`: hyperprisms
* `LocalForHyperprism`: local sets for a hyperprism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The paths `P₁, P₂, P₃` form a prism with triangles `{a 0, a 1, a 2}` and `{b 0, b 1, b 2}`.
Distinct `a i` are adjacent, distinct `b i` are adjacent, and no `a i` equals a `b j`. The paths
`P₁, P₂, P₃` run from `a 0, a 1, a 2` to `b 0, b 1, b 2`. For two of the paths, the only edges
between them join their `a`-ends or their `b`-ends. -/
@[expose] def FormPrism (G : SimpleGraph V) (a b : Fin 3 → V) (P₁ P₂ P₃ : List V) : Prop :=
  (∀ i j : Fin 3, i ≠ j → G.Adj (a i) (a j)) ∧
  (∀ i j : Fin 3, i ≠ j → G.Adj (b i) (b j)) ∧
  (∀ i j : Fin 3, a i ≠ b j) ∧
  IsPathFrom G P₁ (a 0) (b 0) ∧
  IsPathFrom G P₂ (a 1) (b 1) ∧
  IsPathFrom G P₃ (a 2) (b 2) ∧
  (∀ u ∈ P₁, ∀ v ∈ P₂, (G.Adj u v ↔ (u = a 0 ∧ v = a 1) ∨ (u = b 0 ∧ v = b 1))) ∧
  (∀ u ∈ P₁, ∀ v ∈ P₃, (G.Adj u v ↔ (u = a 0 ∧ v = a 2) ∨ (u = b 0 ∧ v = b 2))) ∧
  (∀ u ∈ P₂, ∀ v ∈ P₃, (G.Adj u v ↔ (u = a 1 ∧ v = a 2) ∨ (u = b 1 ∧ v = b 2)))

/-- The set `K` is the vertex set of a prism of `G`: the union of the vertex sets of three paths
that form a prism. -/
@[expose] def IsPrism (G : SimpleGraph V) (K : Set V) : Prop :=
  ∃ (a b : Fin 3 → V) (P₁ P₂ P₃ : List V),
    FormPrism G a b P₁ P₂ P₃ ∧
      K = {v | v ∈ P₁} ∪ {v | v ∈ P₂} ∪ {v | v ∈ P₃}

/-- The paths form a prism, and at least one of them has length more than one. -/
@[expose] def IsLongPrism (G : SimpleGraph V) (a b : Fin 3 → V) (P₁ P₂ P₃ : List V) : Prop :=
  FormPrism G a b P₁ P₂ P₃ ∧
    (1 < pathLength P₁ ∨ 1 < pathLength P₂ ∨ 1 < pathLength P₃)

/-- The paths form a prism, and all three have even length. -/
@[expose] def IsEvenPrism (G : SimpleGraph V) (a b : Fin 3 → V) (R₁ R₂ R₃ : List V) : Prop :=
  FormPrism G a b R₁ R₂ R₃ ∧
    Even (pathLength R₁) ∧ Even (pathLength R₂) ∧ Even (pathLength R₃)

/-- The paths form a prism, and not all three have even length. -/
@[expose] def IsOddPrism (G : SimpleGraph V) (a b : Fin 3 → V) (R₁ R₂ R₃ : List V) : Prop :=
  FormPrism G a b R₁ R₂ R₃ ∧
    ¬ (Even (pathLength R₁) ∧ Even (pathLength R₂) ∧ Even (pathLength R₃))

/-- The set `X` saturates the prism: it contains at least two vertices of each of the two triangles.
-/
@[expose] def SaturatesPrism (a b : Fin 3 → V) (X : Set V) : Prop :=
  2 ≤ (({a 0, a 1, a 2} : Set V) ∩ X).ncard ∧
  2 ≤ (({b 0, b 1, b 2} : Set V) ∩ X).ncard

/-- The vertex `v` is major for the prism: its neighbours saturate the prism. -/
@[expose] def MajorForPrism (G : SimpleGraph V) (a b : Fin 3 → V) (v : V) : Prop :=
  SaturatesPrism a b (G.neighborSet v)

/-- The set `X` is local for the prism: it lies inside the vertex set of one of the three paths, or
inside one of the two triangles. -/
@[expose] def LocalForPrism (a b : Fin 3 → V) (R₁ R₂ R₃ : List V) (X : Set V) : Prop :=
  X ⊆ {v | v ∈ R₁} ∨ X ⊆ {v | v ∈ R₂} ∨ X ⊆ {v | v ∈ R₃} ∨
    X ⊆ ({a 0, a 1, a 2} : Set V) ∨ X ⊆ ({b 0, b 1, b 2} : Set V)

/-- The list `p` is an `i`-rung: a path from a vertex of `A i` to a vertex of `B i` with interior in
`C i`. -/
@[expose] def IsRungOfHyperprism (G : SimpleGraph V) (A B C : Fin 3 → Set V) (i : Fin 3)
    (p : List V) : Prop :=
  ∃ x y : V, x ∈ A i ∧ y ∈ B i ∧ IsPathFrom G p x y ∧ ∀ w ∈ interior p, w ∈ C i

/-- The nine sets `A i, C i, B i` form a hyperprism. They are nonempty and pairwise disjoint. For `i
≠ j`, the set `A i` is complete to `A j`, `B i` is complete to `B j`, and these are the only edges
between `A i ∪ B i ∪ C i` and `A j ∪ B j ∪ C j`. Every vertex of `A i ∪ B i ∪ C i` lies on an
`i`-rung, and some rung for the first index has even length. -/
@[expose] def IsHyperprism (G : SimpleGraph V) (A B C : Fin 3 → Set V) : Prop :=
  (∀ i : Fin 3, (A i).Nonempty ∧ (B i).Nonempty ∧ (C i).Nonempty) ∧
  (∀ i j : Fin 3, Disjoint (A i) (B j)) ∧
  (∀ i j : Fin 3, Disjoint (A i) (C j)) ∧
  (∀ i j : Fin 3, Disjoint (B i) (C j)) ∧
  (∀ i j : Fin 3, i ≠ j → Disjoint (A i) (A j)) ∧
  (∀ i j : Fin 3, i ≠ j → Disjoint (B i) (B j)) ∧
  (∀ i j : Fin 3, i ≠ j → Disjoint (C i) (C j)) ∧
  (∀ i j : Fin 3, i < j →
      G.IsCompleteBetween (A i) (A j) ∧ G.IsCompleteBetween (B i) (B j) ∧
        ∀ u ∈ A i ∪ B i ∪ C i, ∀ v ∈ A j ∪ B j ∪ C j,
          G.Adj u v → (u ∈ A i ∧ v ∈ A j) ∨ (u ∈ B i ∧ v ∈ B j)) ∧
  (∀ i : Fin 3, ∀ v ∈ A i ∪ B i ∪ C i,
      ∃ p : List V, IsRungOfHyperprism G A B C i p ∧ v ∈ p) ∧
  (∃ p : List V, IsRungOfHyperprism G A B C 0 p ∧ Even (pathLength p))

/-- The set `X` is local for the hyperprism: it lies inside one of the sets `A i ∪ B i ∪ C i`, or
inside `A 0 ∪ A 1 ∪ A 2`, or inside `B 0 ∪ B 1 ∪ B 2`. -/
@[expose] def LocalForHyperprism (A B C : Fin 3 → Set V) (X : Set V) : Prop :=
  X ⊆ A 0 ∪ B 0 ∪ C 0 ∨ X ⊆ A 1 ∪ B 1 ∪ C 1 ∨ X ⊆ A 2 ∪ B 2 ∪ C 2 ∨
    X ⊆ A 0 ∪ A 1 ∪ A 2 ∨ X ⊆ B 0 ∪ B 1 ∪ B 2

/-- Every element of `Fin 3` is `0`, `1` or `2`. The triangles and rungs of a prism are indexed by
`Fin 3`, so many proofs split into these three cases. -/
theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide

/-! ### The parts of the definitions

These lemmas name the parts of the prism and hyperprism conditions, so that proofs can write
`h.isPathFrom₁` or `h.exists_rung` instead of chains of projections. -/

section Parts

variable {G : SimpleGraph V} {a b : Fin 3 → V} {P₁ P₂ P₃ : List V}

/-- In a prism, distinct vertices of the first triangle are adjacent. -/
theorem FormPrism.adj_a (h : FormPrism G a b P₁ P₂ P₃) {i j : Fin 3} (hij : i ≠ j) :
    G.Adj (a i) (a j) := h.1 i j hij

/-- In a prism, distinct vertices of the second triangle are adjacent. -/
theorem FormPrism.adj_b (h : FormPrism G a b P₁ P₂ P₃) {i j : Fin 3} (hij : i ≠ j) :
    G.Adj (b i) (b j) := h.2.1 i j hij

/-- In a prism, no vertex of the first triangle is a vertex of the second. -/
theorem FormPrism.a_ne_b (h : FormPrism G a b P₁ P₂ P₃) (i j : Fin 3) : a i ≠ b j := by
  obtain ⟨-, -, hne, -, -, -, -, -, -⟩ := h
  exact hne i j

/-- The first path of a prism runs from `a 0` to `b 0`. -/
theorem FormPrism.isPathFrom₁ (h : FormPrism G a b P₁ P₂ P₃) : IsPathFrom G P₁ (a 0) (b 0) := by
  obtain ⟨-, -, -, hp, -, -, -, -, -⟩ := h
  exact hp

/-- The second path of a prism runs from `a 1` to `b 1`. -/
theorem FormPrism.isPathFrom₂ (h : FormPrism G a b P₁ P₂ P₃) : IsPathFrom G P₂ (a 1) (b 1) := by
  obtain ⟨-, -, -, -, hp, -, -, -, -⟩ := h
  exact hp

/-- The third path of a prism runs from `a 2` to `b 2`. -/
theorem FormPrism.isPathFrom₃ (h : FormPrism G a b P₁ P₂ P₃) : IsPathFrom G P₃ (a 2) (b 2) := by
  obtain ⟨-, -, -, -, -, hp, -, -, -⟩ := h
  exact hp

/-- The only edges between the first two paths of a prism join their ends in the same triangle. -/
theorem FormPrism.adj_iff₁₂ (h : FormPrism G a b P₁ P₂ P₃) {u v : V} (hu : u ∈ P₁)
    (hv : v ∈ P₂) : G.Adj u v ↔ (u = a 0 ∧ v = a 1) ∨ (u = b 0 ∧ v = b 1) := by
  obtain ⟨-, -, -, -, -, -, hadj, -, -⟩ := h
  exact hadj u hu v hv

/-- The only edges between the first and third paths of a prism join their ends in the same
triangle. -/
theorem FormPrism.adj_iff₁₃ (h : FormPrism G a b P₁ P₂ P₃) {u v : V} (hu : u ∈ P₁)
    (hv : v ∈ P₃) : G.Adj u v ↔ (u = a 0 ∧ v = a 2) ∨ (u = b 0 ∧ v = b 2) := by
  obtain ⟨-, -, -, -, -, -, -, hadj, -⟩ := h
  exact hadj u hu v hv

/-- The only edges between the last two paths of a prism join their ends in the same triangle. -/
theorem FormPrism.adj_iff₂₃ (h : FormPrism G a b P₁ P₂ P₃) {u v : V} (hu : u ∈ P₂)
    (hv : v ∈ P₃) : G.Adj u v ↔ (u = a 1 ∧ v = a 2) ∨ (u = b 1 ∧ v = b 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, hadj⟩ := h
  exact hadj u hu v hv

/-- A long prism is a prism. -/
theorem IsLongPrism.formPrism (h : IsLongPrism G a b P₁ P₂ P₃) : FormPrism G a b P₁ P₂ P₃ := h.1

/-- Some path of a long prism has length more than one. -/
theorem IsLongPrism.one_lt_pathLength (h : IsLongPrism G a b P₁ P₂ P₃) :
    1 < pathLength P₁ ∨ 1 < pathLength P₂ ∨ 1 < pathLength P₃ := h.2

/-- An even prism is a prism. -/
theorem IsEvenPrism.formPrism (h : IsEvenPrism G a b P₁ P₂ P₃) : FormPrism G a b P₁ P₂ P₃ := h.1

/-- The first path of an even prism has even length. -/
theorem IsEvenPrism.even₁ (h : IsEvenPrism G a b P₁ P₂ P₃) : Even (pathLength P₁) := h.2.1

/-- The second path of an even prism has even length. -/
theorem IsEvenPrism.even₂ (h : IsEvenPrism G a b P₁ P₂ P₃) : Even (pathLength P₂) := by
  obtain ⟨-, -, he, -⟩ := h
  exact he

/-- The third path of an even prism has even length. -/
theorem IsEvenPrism.even₃ (h : IsEvenPrism G a b P₁ P₂ P₃) : Even (pathLength P₃) := by
  obtain ⟨-, -, -, he⟩ := h
  exact he

/-- An odd prism is a prism. -/
theorem IsOddPrism.formPrism (h : IsOddPrism G a b P₁ P₂ P₃) : FormPrism G a b P₁ P₂ P₃ := h.1

/-- Not all paths of an odd prism have even length. -/
theorem IsOddPrism.not_even (h : IsOddPrism G a b P₁ P₂ P₃) :
    ¬ (Even (pathLength P₁) ∧ Even (pathLength P₂) ∧ Even (pathLength P₃)) := h.2

end Parts

section HyperprismParts

variable {G : SimpleGraph V} {A B C : Fin 3 → Set V}

/-- Each set `A i` of a hyperprism is nonempty. -/
theorem IsHyperprism.nonempty_A (h : IsHyperprism G A B C) (i : Fin 3) : (A i).Nonempty :=
  (h.1 i).1

/-- Each set `B i` of a hyperprism is nonempty. -/
theorem IsHyperprism.nonempty_B (h : IsHyperprism G A B C) (i : Fin 3) : (B i).Nonempty :=
  (h.1 i).2.1

/-- Each set `C i` of a hyperprism is nonempty. -/
theorem IsHyperprism.nonempty_C (h : IsHyperprism G A B C) (i : Fin 3) : (C i).Nonempty :=
  (h.1 i).2.2

/-- In a hyperprism, every `A i` is disjoint from every `B j`. -/
theorem IsHyperprism.disjoint_A_B (h : IsHyperprism G A B C) (i j : Fin 3) :
    Disjoint (A i) (B j) := h.2.1 i j

/-- In a hyperprism, every `A i` is disjoint from every `C j`. -/
theorem IsHyperprism.disjoint_A_C (h : IsHyperprism G A B C) (i j : Fin 3) :
    Disjoint (A i) (C j) := by
  obtain ⟨-, -, hd, -, -, -, -, -, -, -⟩ := h
  exact hd i j

/-- In a hyperprism, every `B i` is disjoint from every `C j`. -/
theorem IsHyperprism.disjoint_B_C (h : IsHyperprism G A B C) (i j : Fin 3) :
    Disjoint (B i) (C j) := by
  obtain ⟨-, -, -, hd, -, -, -, -, -, -⟩ := h
  exact hd i j

/-- In a hyperprism, distinct sets `A i` and `A j` are disjoint. -/
theorem IsHyperprism.disjoint_A (h : IsHyperprism G A B C) {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (A i) (A j) := by
  obtain ⟨-, -, -, -, hd, -, -, -, -, -⟩ := h
  exact hd i j hij

/-- In a hyperprism, distinct sets `B i` and `B j` are disjoint. -/
theorem IsHyperprism.disjoint_B (h : IsHyperprism G A B C) {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (B i) (B j) := by
  obtain ⟨-, -, -, -, -, hd, -, -, -, -⟩ := h
  exact hd i j hij

/-- In a hyperprism, distinct sets `C i` and `C j` are disjoint. -/
theorem IsHyperprism.disjoint_C (h : IsHyperprism G A B C) {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (C i) (C j) := by
  obtain ⟨-, -, -, -, -, -, hd, -, -, -⟩ := h
  exact hd i j hij

/-- In a hyperprism, `A i` is complete to `A j` for `i < j`. -/
theorem IsHyperprism.complete_A (h : IsHyperprism G A B C) {i j : Fin 3} (hij : i < j) :
    G.IsCompleteBetween (A i) (A j) := by
  obtain ⟨-, -, -, -, -, -, -, hcross, -, -⟩ := h
  exact (hcross i j hij).1

/-- In a hyperprism, `B i` is complete to `B j` for `i < j`. -/
theorem IsHyperprism.complete_B (h : IsHyperprism G A B C) {i j : Fin 3} (hij : i < j) :
    G.IsCompleteBetween (B i) (B j) := by
  obtain ⟨-, -, -, -, -, -, -, hcross, -, -⟩ := h
  exact (hcross i j hij).2.1

/-- In a hyperprism, for `i < j` the only edges between `A i ∪ B i ∪ C i` and `A j ∪ B j ∪ C j` go
from `A i` to `A j` or from `B i` to `B j`. -/
theorem IsHyperprism.mem_of_adj (h : IsHyperprism G A B C) {i j : Fin 3} (hij : i < j) {u v : V}
    (hu : u ∈ A i ∪ B i ∪ C i) (hv : v ∈ A j ∪ B j ∪ C j) (huv : G.Adj u v) :
    (u ∈ A i ∧ v ∈ A j) ∨ (u ∈ B i ∧ v ∈ B j) := by
  obtain ⟨-, -, -, -, -, -, -, hcross, -, -⟩ := h
  exact (hcross i j hij).2.2 u hu v hv huv

/-- In a hyperprism, every vertex of `A i ∪ B i ∪ C i` lies on an `i`-rung. -/
theorem IsHyperprism.exists_rung (h : IsHyperprism G A B C) (i : Fin 3) {v : V}
    (hv : v ∈ A i ∪ B i ∪ C i) : ∃ p : List V, IsRungOfHyperprism G A B C i p ∧ v ∈ p := by
  obtain ⟨-, -, -, -, -, -, -, -, hrung, -⟩ := h
  exact hrung i v hv

/-- Some rung of a hyperprism for the first index has even length. -/
theorem IsHyperprism.exists_even_rung (h : IsHyperprism G A B C) :
    ∃ p : List V, IsRungOfHyperprism G A B C 0 p ∧ Even (pathLength p) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, heven⟩ := h
  exact heven

end HyperprismParts

/-! ### Examples -/

section Examples

/-- The graph used in the prism witness below: the triangles `0 1 2` and `6 7 8`, joined by the
paths `0 3 6`, `1 4 7` and `2 5 8`. -/
private def prismWitness : SimpleGraph (Fin 9) :=
  SimpleGraph.fromRel fun x y =>
    (x.val < 3 ∧ y.val < 3) ∨ (6 ≤ x.val ∧ 6 ≤ y.val) ∨ y.val = x.val + 3

private instance : DecidableRel prismWitness.Adj := fun x y => by
  unfold prismWitness; infer_instance

/-- Three paths of length two joining the triangles `0 1 2` and `6 7 8` form an even prism. -/
example : IsEvenPrism prismWitness ![0, 1, 2] ![6, 7, 8] [0, 3, 6] [1, 4, 7] [2, 5, 8] := by
  refine ⟨⟨by decide, by decide, by decide, ?_, ?_, ?_, by decide, by decide, by decide⟩, by decide,
    by decide, by decide⟩ <;>
  refine ⟨⟨by simp, by decide, fun i j hi hj => ?_⟩, rfl, rfl⟩ <;>
  simp only [List.length_cons, List.length_nil] at hi hj <;>
  interval_cases i <;> interval_cases j <;> decide +revert

/-- The same prism is a hyperprism with `A i = {i}`, `C i = {i + 3}` and `B i = {i + 6}`. -/
example : IsHyperprism prismWitness (fun i => {v | v.val = i.val})
    (fun i => {v | v.val = i.val + 6}) (fun i => {v | v.val = i.val + 3}) := by
  have hrung : ∀ i : Fin 3, IsRungOfHyperprism prismWitness (fun i => {v | v.val = i.val})
      (fun i => {v | v.val = i.val + 6}) (fun i => {v | v.val = i.val + 3}) i
      [⟨i.val, by omega⟩, ⟨i.val + 3, by omega⟩, ⟨i.val + 6, by omega⟩] := by
    intro i
    refine ⟨⟨i.val, by omega⟩, ⟨i.val + 6, by omega⟩, rfl, rfl, ?_,
      fun w hw => by obtain rfl := List.mem_singleton.mp hw; rfl⟩
    fin_cases i <;> refine ⟨⟨by simp, by decide, fun a b ha hb => ?_⟩, rfl, rfl⟩ <;>
      simp only [List.length_cons, List.length_nil] at ha hb <;>
      interval_cases a <;> interval_cases b <;> decide +revert
  refine ⟨fun i => ⟨⟨⟨i.val, by omega⟩, rfl⟩, ⟨⟨i.val + 6, by omega⟩, rfl⟩,
      ⟨⟨i.val + 3, by omega⟩, rfl⟩⟩, fun i j => Set.disjoint_left.2 fun a ha hb => ?_,
    fun i j => Set.disjoint_left.2 fun a ha hb => ?_,
    fun i j => Set.disjoint_left.2 fun a ha hb => ?_,
    fun i j hij => Set.disjoint_left.2 fun a ha hb => hij (Fin.ext ?_),
    fun i j hij => Set.disjoint_left.2 fun a ha hb => hij (Fin.ext ?_),
    fun i j hij => Set.disjoint_left.2 fun a ha hb => hij (Fin.ext ?_),
    fun i j hij => ⟨fun a ha b hb => ?_, fun a ha b hb => ?_, fun u hu v hv huv => ?_⟩,
    fun i v hv => ⟨_, hrung i, ?_⟩, ⟨_, hrung 0, ⟨1, rfl⟩⟩⟩
  all_goals simp only [Set.mem_ofPred_eq, Set.mem_union, prismWitness, SimpleGraph.fromRel_adj,
    ne_eq, Fin.ext_iff, List.mem_cons, List.not_mem_nil, or_false] at *
  all_goals omega

end Examples

end PaperLib.PerfectGraph
