/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.ConvexDrawingGraph

/-!
# Faces and the Dual Graph of a Convex Drawing: Definitions

Definitions for the dual-graph argument in Thomassen's planar triangle-forest theorem
(C. Thomassen, *Decomposing a planar graph into degenerate graphs*, J. Combin. Theory Ser. B 65
(1995), 305--314, Theorem 4.1): faces of a `SimpleGraph.ConvexDrawing` as dual vertices (bounded
faces and `none` for the outer face), darts with their face on the left, face vertex sets,
triangulated drawings, the dual graph and its edge cuts, each with an unfolding lemma.
-/

public section

namespace SimpleGraph

namespace ConvexDrawing

variable {V : Type*} {G : SimpleGraph V}

/-- Dual vertices of a convex drawing: its bounded faces, and `none` for the outer face. -/
abbrev DualVert (D : ConvexDrawing G) : Type _ := Option {F : List V // F ∈ D.faces}

/-- `D.faceDart f u v`: the dart `u → v` has the face `f` on its left. Bounded faces are listed
counterclockwise; the outer face carries the reversed outer darts. -/
def faceDart (D : ConvexDrawing G) : D.DualVert → V → V → Prop
  | none, u, v => hasDirEdge D.outer v u
  | some F, u, v => hasDirEdge F.val u v

/-- Unfolding `faceDart` at the outer face. -/
@[simp]
theorem faceDart_none (D : ConvexDrawing G) (u v : V) :
    D.faceDart none u v ↔ hasDirEdge D.outer v u := Iff.rfl

/-- Unfolding `faceDart` at a bounded face. -/
@[simp]
theorem faceDart_some (D : ConvexDrawing G) (F : {F : List V // F ∈ D.faces}) (u v : V) :
    D.faceDart (some F) u v ↔ hasDirEdge F.val u v := Iff.rfl

/-- The vertex set of a face. -/
def faceVerts (D : ConvexDrawing G) (f : D.DualVert) : Set V :=
  {u | ∃ w, D.faceDart f u w}

/-- Membership in `faceVerts`. -/
theorem mem_faceVerts (D : ConvexDrawing G) (f : D.DualVert) (u : V) :
    u ∈ D.faceVerts f ↔ ∃ w, D.faceDart f u w := Iff.rfl

/-- A convex drawing is *triangulated* when its outer cycle and all bounded faces are triangles. -/
structure IsTriangulated (D : ConvexDrawing G) : Prop where
  outer_length : D.outer.length = 3
  faces_length : ∀ F ∈ D.faces, F.length = 3

/-- The dual graph of a convex drawing: two distinct faces are adjacent when they share an edge. -/
def dualGraph (D : ConvexDrawing G) : SimpleGraph D.DualVert where
  Adj f g := f ≠ g ∧ ∃ u v, D.faceDart f u v ∧ D.faceDart g v u
  symm := ⟨fun _ _ ⟨hne, u, v, h1, h2⟩ ↦ ⟨hne.symm, v, u, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Unfolding adjacency in the dual graph. -/
theorem dualGraph_adj (D : ConvexDrawing G) (f g : D.DualVert) :
    D.dualGraph.Adj f g ↔ f ≠ g ∧ ∃ u v, D.faceDart f u v ∧ D.faceDart g v u := Iff.rfl

/-- The edges of the dual graph leaving a set `W` of faces. -/
def dualCut (D : ConvexDrawing G) (W : Set D.DualVert) : Set (Sym2 D.DualVert) :=
  {e | ∃ f g, e = s(f, g) ∧ D.dualGraph.Adj f g ∧ f ∈ W ∧ g ∉ W}

/-- Membership in `dualCut`. -/
theorem mem_dualCut (D : ConvexDrawing G) (W : Set D.DualVert) (e : Sym2 D.DualVert) :
    e ∈ D.dualCut W ↔ ∃ f g, e = s(f, g) ∧ D.dualGraph.Adj f g ∧ f ∈ W ∧ g ∉ W := Iff.rfl

end ConvexDrawing

end SimpleGraph
