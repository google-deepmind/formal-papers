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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.InducedMap
import Mathlib.Tactic.TypeStar

/-!
# Adjoining a vertex with a given neighbourhood

This file defines `adjoinVertex G S`: the graph `G` with one new vertex adjacent
exactly to the vertices of `S`. It lives on `V ⊕ Unit`, and the new vertex is `Sum.inr ()`. Paths,
holes and antiholes of `G` are exactly those of the new graph that avoid the new vertex, by the
transport along `Sum.inl` in `Basic/InducedMap.lean`. The construction is used in the proof that a
minimum imperfect graph has no balanced skew partition.

## Main definitions

* `adjoinVertex`: `G` with one new vertex adjacent exactly to `S`

## Main results

* `isHoleList_map_inl`: holes of `G` are the holes of `adjoinVertex G S` avoiding the new vertex
* `exists_eq_map_inl`: a list avoiding the new vertex comes from a list of old vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V W : Type*}

/-! ### The definition -/

/-- The graph on `V ⊕ Unit` obtained from `G` by adding one new vertex `Sum.inr ()` whose neighbours
are exactly the vertices `Sum.inl a` with `a ∈ S`. On the old vertices it agrees with `G`. -/
@[expose] def adjoinVertex (G : SimpleGraph V) (S : Set V) : SimpleGraph (V ⊕ Unit) where
  Adj x y :=
    match x, y with
    | Sum.inl a, Sum.inl b => G.Adj a b
    | Sum.inl a, Sum.inr _ => a ∈ S
    | Sum.inr _, Sum.inl b => b ∈ S
    | Sum.inr _, Sum.inr _ => False
  symm := by
    refine ⟨?_⟩
    rintro (a | u) (b | v) h
    · exact (h : G.Adj a b).symm
    · exact (h : a ∈ S)
    · exact (h : b ∈ S)
    · exact (h : False)
  loopless := by
    constructor
    rintro (a | u) h
    · exact G.loopless.irrefl a (h : G.Adj a a)
    · exact (h : False)

/-! ### (a) The four defining adjacency equations -/

/-- Two old vertices are adjacent in `adjoinVertex G S` exactly when they are adjacent
in `G`. -/
@[simp]
theorem adjoinVertex_adj_inl_inl (G : SimpleGraph V) (S : Set V) (a b : V) :
    (adjoinVertex G S).Adj (Sum.inl a) (Sum.inl b) ↔ G.Adj a b := by
  exact Iff.rfl

/-- The new vertex is adjacent to exactly the old vertices lying in `S`. -/
@[simp]
theorem adjoinVertex_adj_inl_inr (G : SimpleGraph V) (S : Set V) (a : V) (u : Unit) :
    (adjoinVertex G S).Adj (Sum.inl a) (Sum.inr u) ↔ a ∈ S := by
  exact Iff.rfl

/-- The new vertex is adjacent to exactly the old vertices lying in `S`. -/
@[simp]
theorem adjoinVertex_adj_inr_inl (G : SimpleGraph V) (S : Set V) (b : V) (u : Unit) :
    (adjoinVertex G S).Adj (Sum.inr u) (Sum.inl b) ↔ b ∈ S := by
  exact Iff.rfl

/-- There is only one new vertex, and no loop at it. -/
theorem adjoinVertex_not_adj_inr_inr (G : SimpleGraph V) (S : Set V) (u v : Unit) :
    ¬ (adjoinVertex G S).Adj (Sum.inr u) (Sum.inr v) := by
  exact id

/-! ### (b) The complement -/

/-- Complementation commutes with the inclusion of the old vertices. -/
theorem adjoinVertex_compl_adj_inl_inl (G : SimpleGraph V) (S : Set V) (a b : V) :
    ((adjoinVertex G S)ᶜ).Adj (Sum.inl a) (Sum.inl b) ↔ Gᶜ.Adj a b :=
  (compl_adj_iff_of_induced_injection Sum.inl_injective
    (fun a b => (adjoinVertex_adj_inl_inl G S a b).symm) a b).symm

/-! ### (c) Transport of paths and holes along `Sum.inl` -/

/-- Paths of `G` are exactly the paths of `adjoinVertex G S` avoiding the new vertex. -/
theorem isPathList_map_inl (G : SimpleGraph V) (S : Set V) (p : List V) :
    IsPathList G p ↔ IsPathList (adjoinVertex G S) (p.map Sum.inl) :=
  isPathList_map Sum.inl_injective (fun a b => (adjoinVertex_adj_inl_inl G S a b).symm) p

/-- Holes of `G` are exactly the holes of `adjoinVertex G S` avoiding the new vertex. -/
theorem isHoleList_map_inl (G : SimpleGraph V) (S : Set V) (c : List V) :
    IsHoleList G c ↔ IsHoleList (adjoinVertex G S) (c.map Sum.inl) :=
  isHoleList_map Sum.inl_injective (fun a b => (adjoinVertex_adj_inl_inl G S a b).symm) c

/-- The complement version of `isHoleList_map_inl` (antiholes). -/
theorem isHoleList_compl_map_inl (G : SimpleGraph V) (S : Set V) (c : List V) :
    IsHoleList Gᶜ c ↔ IsHoleList ((adjoinVertex G S)ᶜ) (c.map Sum.inl) :=
  isHoleList_map Sum.inl_injective (fun a b => (adjoinVertex_compl_adj_inl_inl G S a b).symm) c

/-- Transport of a path with named ends. -/
theorem isPathFrom_map_inl (G : SimpleGraph V) (S : Set V) (p : List V) (u v : V) :
    IsPathFrom G p u v ↔
      IsPathFrom (adjoinVertex G S) (p.map Sum.inl) (Sum.inl u) (Sum.inl v) :=
  isPathFrom_map Sum.inl_injective (fun a b => (adjoinVertex_adj_inl_inl G S a b).symm) p u v

/-- Transport of an antipath with named ends. -/
theorem isPathFrom_compl_map_inl (G : SimpleGraph V) (S : Set V) (p : List V) (u v : V) :
    IsPathFrom Gᶜ p u v ↔
      IsPathFrom ((adjoinVertex G S)ᶜ) (p.map Sum.inl) (Sum.inl u) (Sum.inl v) :=
  isPathFrom_map Sum.inl_injective (fun a b => (adjoinVertex_compl_adj_inl_inl G S a b).symm)
    p u v

/-! ### (d) The interior commutes with `List.map` -/

/-- The interior of a mapped list is the mapped interior.  (Mathlib's names here are
`List.map_tail` and `List.map_dropLast`; there is no `List.tail_map` nor
`List.dropLast_map`.) -/
theorem interior_map (f : V → W) (p : List V) :
    interior (p.map f) = (interior p).map f := by
  simp only [interior, List.map_tail, List.map_dropLast]

/-! ### (e) Lists over `V ⊕ Unit` avoiding the new vertex come from `V` -/

/-- A list over `V ⊕ Unit` with no entry equal to the new vertex is the image of a
list over `V` of the same length.  (Take `ℓ₀ := ℓ.filterMap Sum.getLeft?`.) -/
theorem exists_eq_map_inl {ℓ : List (V ⊕ Unit)} (h : ∀ x ∈ ℓ, x ≠ Sum.inr ()) :
    ∃ ℓ₀ : List V, ℓ = ℓ₀.map Sum.inl ∧ ℓ₀.length = ℓ.length := by
  induction ℓ with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons x t ih =>
      obtain ⟨t₀, ht, htlen⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      rcases x with a | u
      · exact ⟨a :: t₀, by rw [List.map_cons, ← ht], by simp [htlen]⟩
      · exact absurd (by cases u; rfl) (h (Sum.inr u) (by simp))

end PaperLib.PerfectGraph
