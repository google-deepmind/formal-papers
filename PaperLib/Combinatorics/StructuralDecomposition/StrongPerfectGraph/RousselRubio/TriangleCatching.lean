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
public import Mathlib.Order.CompletePartialOrder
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

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The triangle `{b₁, b₂, b₃}` is a reflection of the triangle `{a₁, a₂, a₃}`: the two triangles
are disjoint, and the only edges between them are `a₁b₁`, `a₂b₂` and `a₃b₃`. -/
@[expose] def IsReflectionOfTriangle (G : SimpleGraph V) (a₁ a₂ a₃ b₁ b₂ b₃ : V) : Prop :=
  IsTriangle G {a₁, a₂, a₃} ∧
  IsTriangle G {b₁, b₂, b₃} ∧
  Disjoint ({a₁, a₂, a₃} : Set V) ({b₁, b₂, b₃} : Set V) ∧
  ∀ x ∈ ({a₁, a₂, a₃} : Set V), ∀ y ∈ ({b₁, b₂, b₃} : Set V),
    (G.Adj x y ↔ ((x = a₁ ∧ y = b₁) ∨ (x = a₂ ∧ y = b₂) ∨ (x = a₃ ∧ y = b₃)))

/-- The set `F` catches the triangle `T`: `F` is connected and disjoint from `T`, and every vertex
of `T` has a neighbour in `F`. -/
@[expose] def Catches (G : SimpleGraph V) (F T : Set V) : Prop :=
  IsTriangle G T ∧ ConnectedSet G F ∧ Disjoint F T ∧ ∀ a ∈ T, ∃ f ∈ F, G.Adj a f

end PaperLib.PerfectGraph

