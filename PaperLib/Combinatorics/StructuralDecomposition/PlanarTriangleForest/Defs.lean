/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarTriangleForest.Basic

/-!
# Triangle-Forest Colorings: Definitions

Definitions shared by the proof of Thomassen's planar triangle-forest partition theorem
(C. Thomassen, *Decomposing a planar graph into degenerate graphs*, J. Combin. Theory Ser. B 65
(1995), 305--314, Theorem 4.1): triangle-forest colorings, the boundary condition at a precolored
triangle, separating triangles, and the extension property proved by induction.
-/

public section

namespace SimpleGraph

variable {V : Type*}

/-- `c` is a *triangle-forest coloring* of `G`: both color classes induce triangle-forests. -/
def IsTFColoring (G : SimpleGraph V) (c : V → Bool) : Prop :=
  ∀ b : Bool, (G.induce {v | c v = b}).IsTriangleForest

/-- Boundary condition of a coloring at the triangle `{x, y, z}`: no vertex outside the
triangle is adjacent to two distinct triangle vertices of its own color. -/
def TFBoundary (G : SimpleGraph V) (c : V → Bool) (x y z : V) : Prop :=
  ∀ w a b : V, w ∉ ({x, y, z} : Set V) → a ∈ ({x, y, z} : Set V) → b ∈ ({x, y, z} : Set V) →
    a ≠ b → G.Adj a w → G.Adj w b → c a = c w → c b = c w → False

/-- A triangle `{a, b, c}` of `G` whose removal disconnects `G`. -/
def IsSeparatingTriangle (G : SimpleGraph V) (a b c : V) : Prop :=
  G.Adj a b ∧ G.Adj b c ∧ G.Adj a c ∧ ¬ (G.induce ({a, b, c} : Set V)ᶜ).Preconnected

/-- Every precoloring of the triangle `{x, y, z}` extends to a triangle-forest coloring of `G`
satisfying the boundary condition at `{x, y, z}`. -/
def TFExtends (G : SimpleGraph V) (x y z : V) : Prop :=
  ∀ φ : V → Bool, ∃ c : V → Bool, c x = φ x ∧ c y = φ y ∧ c z = φ z ∧
    G.IsTFColoring c ∧ G.TFBoundary c x y z

/-- Unfolding characterization of `SimpleGraph.IsTFColoring`. -/
theorem isTFColoring_iff {G : SimpleGraph V} {c : V → Bool} :
    G.IsTFColoring c ↔ ∀ b : Bool, (G.induce {v | c v = b}).IsTriangleForest := Iff.rfl

/-- Unfolding characterization of `SimpleGraph.TFBoundary`. -/
theorem tfBoundary_iff {G : SimpleGraph V} {c : V → Bool} {x y z : V} :
    G.TFBoundary c x y z ↔
      ∀ w a b : V, w ∉ ({x, y, z} : Set V) → a ∈ ({x, y, z} : Set V) →
        b ∈ ({x, y, z} : Set V) → a ≠ b → G.Adj a w → G.Adj w b → c a = c w → c b = c w →
          False := Iff.rfl

/-- Unfolding characterization of `SimpleGraph.IsSeparatingTriangle`. -/
theorem isSeparatingTriangle_iff {G : SimpleGraph V} {a b c : V} :
    G.IsSeparatingTriangle a b c ↔
      G.Adj a b ∧ G.Adj b c ∧ G.Adj a c ∧ ¬ (G.induce ({a, b, c} : Set V)ᶜ).Preconnected :=
  Iff.rfl

/-- Unfolding characterization of `SimpleGraph.TFExtends`. -/
theorem tfExtends_iff {G : SimpleGraph V} {x y z : V} :
    G.TFExtends x y z ↔
      ∀ φ : V → Bool, ∃ c : V → Bool, c x = φ x ∧ c y = φ y ∧ c z = φ z ∧
        G.IsTFColoring c ∧ G.TFBoundary c x y z := Iff.rfl

/-- Triangle-forest colorings pass to spanning subgraphs. -/
theorem IsTFColoring.mono {G H : SimpleGraph V} (hle : G ≤ H) {c : V → Bool}
    (hc : H.IsTFColoring c) : G.IsTFColoring c :=
  isTFColoring_iff.mpr fun b ↦ IsTriangleForest.mono
    (fun _ _ hab ↦ induce_adj.mpr (hle (induce_adj.mp hab))) (isTFColoring_iff.mp hc b)

end SimpleGraph
