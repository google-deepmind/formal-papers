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
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar

/-!
# Prisms

A prism consists of two disjoint triangles `{a₁, a₂, a₃}` and `{b₁, b₂, b₃}` and three paths `P₁,
P₂, P₃`, where `Pᵢ` joins `aᵢ` to `bᵢ` and the only edges between two of the paths are `aᵢaⱼ` and
`bᵢbⱼ`. A prism is long if some path has length more than one, and even if all three paths have even
length. This file defines prisms, and the saturating sets, major vertices and local sets for them.
The three paths are given as a family over `Fin 3`.

## Main definitions

* `IsPrism`: three paths that form a prism
* `IsLongPrism`: prisms with a path of length more than one
* `IsEvenPrism`: prisms whose paths have even length
* `IsNineVertexEvenPrism`: graphs that are an even prism with nine vertices
* `SaturatesPrism`: sets with two vertices of each triangle
* `MajorForPrism`: major vertices for a prism
* `LocalForPrism`: local sets for a prism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The paths `R 0, R 1, R 2` form a prism with triangles `{a 0, a 1, a 2}` and `{b 0, b 1, b 2}`.
The path `R i` runs from `a i` to `b i`, and these two vertices are distinct. The edges between two
of the paths are the edge between their first vertices and the edge between their last vertices. -/
structure IsPrism (G : SimpleGraph V) (a b : Fin 3 → V) (R : Fin 3 → List V) : Prop where
  /-- The path `R i` runs from `a i` to `b i`. -/
  isPathFrom (i : Fin 3) : IsPathFrom G (R i) (a i) (b i)
  /-- The ends of each path are distinct. -/
  ne (i : Fin 3) : a i ≠ b i
  /-- Two of the paths are joined by the edges `a i a j` and `b i b j`, and by no other edges. -/
  adj_iff {i j : Fin 3} (hij : i ≠ j) {u v : V} (hu : u ∈ R i) (hv : v ∈ R j) :
    G.Adj u v ↔ (u = a i ∧ v = a j) ∨ (u = b i ∧ v = b j)

/-- The paths form a prism, and at least one of them has length more than one. -/
structure IsLongPrism (G : SimpleGraph V) (a b : Fin 3 → V) (R : Fin 3 → List V) : Prop
    extends IsPrism G a b R where
  /-- Some path has length more than one. -/
  exists_one_lt : ∃ i, 1 < pathLength (R i)

/-- The paths form a prism, and all three have even length. -/
structure IsEvenPrism (G : SimpleGraph V) (a b : Fin 3 → V) (R : Fin 3 → List V) : Prop
    extends IsPrism G a b R where
  /-- The path `R i` has even length. -/
  even (i : Fin 3) : Even (pathLength (R i))

/-- The graph `G` is an even prism with nine vertices. -/
@[expose] def IsNineVertexEvenPrism (G : SimpleGraph V) : Prop :=
  (∃ a b R, IsEvenPrism G a b R ∧ ∀ v, ∃ i, v ∈ R i) ∧ Nat.card V = 9

/-- The set `X` saturates the prism: it contains at least two vertices of each of the two triangles.
-/
@[expose] def SaturatesPrism (a b : Fin 3 → V) (X : Set V) : Prop :=
  {i | a i ∈ X}.Nontrivial ∧ {i | b i ∈ X}.Nontrivial

/-- The vertex `v` is major for the prism: its neighbours saturate the prism. -/
@[expose] def MajorForPrism (G : SimpleGraph V) (a b : Fin 3 → V) (v : V) : Prop :=
  SaturatesPrism a b (G.neighborSet v)

/-- If at least two of three vertices lie in `X`, then of any two of them at least one does. -/
theorem mem_or_mem_of_nontrivial {c : Fin 3 → V} {X : Set V} (h : {i | c i ∈ X}.Nontrivial)
    {i j : Fin 3} (hij : i ≠ j) : c i ∈ X ∨ c j ∈ X := by
  obtain ⟨k, hk, l, hl, hkl⟩ := h
  obtain rfl | rfl | rfl | rfl : k = i ∨ k = j ∨ l = i ∨ l = j := by omega
  exacts [Or.inl hk, Or.inr hk, Or.inl hl, Or.inr hl]

/-- The set `X` is local for the prism: it lies inside the vertex set of one of the three paths, or
inside one of the two triangles. -/
@[expose] def LocalForPrism (a b : Fin 3 → V) (R : Fin 3 → List V) (X : Set V) : Prop :=
  (∃ i, X ⊆ {v | v ∈ R i}) ∨ X ⊆ Set.range a ∨ X ⊆ Set.range b

/-- A major vertex for a prism sees at least one of any two vertices of the first triangle. -/
theorem MajorForPrism.adj_a {G : SimpleGraph V} {a b : Fin 3 → V} {v : V}
    (h : MajorForPrism G a b v) {i j : Fin 3} (hij : i ≠ j) : G.Adj v (a i) ∨ G.Adj v (a j) :=
  mem_or_mem_of_nontrivial h.1 hij

/-- A major vertex for a prism sees at least one of any two vertices of the second triangle. -/
theorem MajorForPrism.adj_b {G : SimpleGraph V} {a b : Fin 3 → V} {v : V}
    (h : MajorForPrism G a b v) {i j : Fin 3} (hij : i ≠ j) : G.Adj v (b i) ∨ G.Adj v (b j) :=
  mem_or_mem_of_nontrivial h.2 hij

/-! ### Examples -/

section Examples

/-- The graph of the examples below. The triangles `0 1 2` and `6 7 8` are joined by the paths
`0 3 6`, `1 4 7` and `2 5 8`. -/
private def prismWitness : SimpleGraph (Fin 9) :=
  SimpleGraph.fromRel fun x y =>
    (x.val < 3 ∧ y.val < 3) ∨ (6 ≤ x.val ∧ 6 ≤ y.val) ∨ y.val = x.val + 3

private instance : DecidableRel prismWitness.Adj := fun x y => by
  unfold prismWitness; infer_instance

/-- Three paths of length two that join the triangles `0 1 2` and `6 7 8` form an even prism. -/
private theorem isEvenPrism_prismWitness :
    IsEvenPrism prismWitness ![0, 1, 2] ![6, 7, 8] ![[0, 3, 6], [1, 4, 7], [2, 5, 8]] where
  isPathFrom i := by
    fin_cases i <;>
    refine ⟨⟨by simp, by decide, fun i j hi hj => ?_⟩, rfl, rfl⟩ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, List.length_cons,
      List.length_nil] at hi hj <;>
    interval_cases i <;> interval_cases j <;> decide +revert
  ne := by decide
  adj_iff := by decide
  even := by decide

/-- The three paths form a prism. -/
example : IsPrism prismWitness ![0, 1, 2] ![6, 7, 8] ![[0, 3, 6], [1, 4, 7], [2, 5, 8]] :=
  isEvenPrism_prismWitness.toIsPrism

/-- The prism is long, since its paths have length two. -/
example : IsLongPrism prismWitness ![0, 1, 2] ![6, 7, 8] ![[0, 3, 6], [1, 4, 7], [2, 5, 8]] :=
  ⟨isEvenPrism_prismWitness.toIsPrism, 0, by decide⟩

/-- The graph is an even prism with nine vertices. -/
example : IsNineVertexEvenPrism prismWitness :=
  ⟨⟨_, _, _, isEvenPrism_prismWitness, by decide⟩, by simp⟩

/-- The vertices `0`, `1`, `6` and `7` saturate the prism. -/
example : SaturatesPrism ![0, 1, 2] ![6, 7, 8] ({0, 1, 6, 7} : Set (Fin 9)) :=
  ⟨⟨0, by simp, 1, by simp, by decide⟩, 0, by simp, 1, by simp, by decide⟩

/-- The vertices `0` and `3` lie on the first path, so they form a local set. -/
example : LocalForPrism ![0, 1, 2] ![6, 7, 8] ![[0, 3, 6], [1, 4, 7], [2, 5, 8]]
    ({0, 3} : Set (Fin 9)) :=
  Or.inl ⟨0, by simp [Set.insert_subset_iff]⟩

/-- In a complete graph, each vertex outside the two triangles is major. -/
example : MajorForPrism (⊤ : SimpleGraph (Fin 7)) ![0, 1, 2] ![3, 4, 5] 6 :=
  ⟨⟨0, by simp, 1, by simp, by decide⟩, 0, by simp, 1, by simp, by decide⟩

end Examples

end PaperLib.PerfectGraph
