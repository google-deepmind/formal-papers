/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import Mathlib.Tactic.TypeStar

/-!
# Reflections of a triangle and catching a triangle

A reflection of a triangle `{a₁, a₂, a₃}` is a disjoint triangle `{b₁, b₂, b₃}` such that the only
edges between the two triangles are `a₁b₁`, `a₂b₂` and `a₃b₃`. A set `F` catches a triangle if it is
connected and disjoint from the triangle, and every vertex of the triangle has a neighbour in `F`.
This file defines both notions.

## Main definitions

* `IsReflectionOfTriangle`: reflections of a triangle
* `Catches`: connected sets that every vertex of a triangle sees

## Main results

* `catches_of_adj`: a connected set outside a triangle with a neighbour of each of its three
  vertices catches it

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The triangle `{b₁, b₂, b₃}` is a reflection of the triangle `{a₁, a₂, a₃}`: the two triangles
are disjoint, and the only edges between them are `a₁b₁`, `a₂b₂` and `a₃b₃`. -/
structure IsReflectionOfTriangle (G : SimpleGraph V) (a₁ a₂ a₃ b₁ b₂ b₃ : V) : Prop where
  /-- The vertices `a₁, a₂, a₃` form a triangle. -/
  isTriangle : IsTriangle G {a₁, a₂, a₃}
  /-- The vertices `b₁, b₂, b₃` form a triangle. -/
  isTriangle_reflection : IsTriangle G {b₁, b₂, b₃}
  /-- The two triangles are disjoint. -/
  disjoint : Disjoint ({a₁, a₂, a₃} : Set V) ({b₁, b₂, b₃} : Set V)
  /-- The only edges between the two triangles are `a₁b₁`, `a₂b₂` and `a₃b₃`. -/
  adj_iff : ∀ x ∈ ({a₁, a₂, a₃} : Set V), ∀ y ∈ ({b₁, b₂, b₃} : Set V),
    (G.Adj x y ↔ ((x = a₁ ∧ y = b₁) ∨ (x = a₂ ∧ y = b₂) ∨ (x = a₃ ∧ y = b₃)))

/-- The set `F` catches the triangle `T`: `F` is connected and disjoint from `T`, and every vertex
of `T` has a neighbour in `F`. -/
structure Catches (G : SimpleGraph V) (F T : Set V) : Prop where
  /-- The set `T` is a triangle. -/
  isTriangle : IsTriangle G T
  /-- The set `F` is connected. -/
  connectedSet : ConnectedSet G F
  /-- The set `F` is disjoint from the triangle. -/
  disjoint : Disjoint F T
  /-- Every vertex of the triangle has a neighbour in `F`. -/
  exists_adj : ∀ a ∈ T, ∃ f ∈ F, G.Adj a f

/-- Let `abc` be a triangle. A connected set that contains none of `a`, `b`, `c` and has a neighbour
of each of them catches the triangle. -/
theorem catches_of_adj {G : SimpleGraph V} {a b c : V} {F : Set V} (hab : G.Adj a b)
    (hac : G.Adj a c) (hbc : G.Adj b c) (hF : ConnectedSet G F) (haF : a ∉ F) (hbF : b ∉ F)
    (hcF : c ∉ F) (ha : ∃ f ∈ F, G.Adj a f) (hb : ∃ f ∈ F, G.Adj b f)
    (hc : ∃ f ∈ F, G.Adj c f) : Catches G F {a, b, c} where
  isTriangle := isTriangle_of_adj hab hac hbc
  connectedSet := hF
  disjoint := Set.disjoint_insert_right.mpr
    ⟨haF, Set.disjoint_insert_right.mpr ⟨hbF, Set.disjoint_singleton_right.mpr hcF⟩⟩
  exists_adj := by
    rintro v (rfl | rfl | rfl)
    exacts [ha, hb, hc]

/-! ### Examples -/

/-- The prism with the triangles `0, 1, 2` and `3, 4, 5` and the edges `03`, `14` and `25`. -/
private def reflectionWitness : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun x y => (x.val < 3 ↔ y.val < 3) ∨ y.val = x.val + 3

private instance : DecidableRel reflectionWitness.Adj := fun x y => by
  unfold reflectionWitness; infer_instance

/-- Each triangle of the prism is a reflection of the other. -/
example : IsReflectionOfTriangle reflectionWitness 0 1 2 3 4 5 where
  isTriangle := isTriangle_of_adj (by decide) (by decide) (by decide)
  isTriangle_reflection := isTriangle_of_adj (by decide) (by decide) (by decide)
  disjoint := by simp
  adj_iff := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide

/-- In the complete graph on four vertices, one vertex catches the triangle on the other three. -/
example : Catches (⊤ : SimpleGraph (Fin 4)) {3} {0, 1, 2} :=
  catches_of_adj (by decide) (by decide) (by decide) (connectedSet_singleton _ 3) (by decide)
    (by decide) (by decide) ⟨3, rfl, by decide⟩ ⟨3, rfl, by decide⟩ ⟨3, rfl, by decide⟩

end PaperLib.PerfectGraph
