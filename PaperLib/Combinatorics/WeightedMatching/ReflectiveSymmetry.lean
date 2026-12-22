/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.OuterString.HalfPlaneEmbed
public import PaperLib.Combinatorics.WeightedMatching.Basic
import PaperLib.Topology.JordanCurve.ArcCrossing
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Reflective Symmetry Decomposition and Upper-Half-Plane Embeddings

This module develops the structural and planar-topological foundations for graphs with reflective
symmetry across a line containing `2 * w` vertices:

1. **Symmetric Graph Decomposition & Reduced Subgraphs**:
   * `WeightedGraph.reflectSymm`: the reflection involution on `V_pos ⊕ Fin (2 * w) ⊕ V_pos`
     swapping `Sum.inl v ↔ Sum.inr (Sum.inr v)` and fixing `Sum.inr (Sum.inl k)`.
   * `WeightedGraph.IsReflectiveSymmetric`: invariance of `weight` under `reflectSymm`, vanishing
     along the symmetry axis `Fin (2 * w)`, and vanishing on non-perpendicular cross pairs
     `Sum.inl u` and `Sum.inr (Sum.inr v)` (`u ≠ v`).
   * `WeightedGraph.reducedEdgeWeight`: for `ε : Fin w → Bool`, at each even axis vertex
     `a_k = Sum.inr (Sum.inl ⟨2 * k.1, _⟩)`, deletes edges to `Sum.inr (Sum.inr v)` when
     `ε k = true` and deletes edges to `Sum.inl v` when `ε k = false`, leaving all edges incident
     to odd axis vertices `b_k = Sum.inr (Sum.inl ⟨2 * k.1 + 1, _⟩)`, perpendicular cross-edges,
     and within each half unchanged.

2. **Upper-Half-Plane Planar Embedding & Non-Crossing Axis Paths**:
   * `WeightedGraph.HasUpperHalfPlaneEmbedding`: planar realization of the upper half
     `V_pos ⊕ Fin (2 * w)` with axis vertices ordered monotonically along `ℝ × {0}`, off-axis
     vertices in `ℝ × (0, ∞)`, and active edges realized by continuous open-interior curves in
     `ℝ × (0, ∞)` disjoint from vertices and non-incident edge interiors.
   * `WeightedGraph.noncrossing_axis_walks` and `WeightedGraph.noncrossing_axis_paths`:
     vertex-disjoint paths in `upperSupportGraph weight` with axis endpoints cannot cross.
   * `WeightedGraph.hasUpperHalfPlaneEmbedding_of_segments`: straight-line-segment constructor for
     `HasUpperHalfPlaneEmbedding`.

## References

* M. Ciucu, *Enumeration of perfect matchings in graphs with reflective symmetry*,
  J. Combin. Theory Ser. A 77 (1997), 67–97.
* Aidan Dunkelberg, *One and Seven-Eighths Divisibility Problems of Propp*, arXiv:2609.38493
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace WeightedGraph

section GeneralTheory

variable {V_pos : Type*} {w : ℕ} {R : Type*}

/-! ### 1. Symmetric Graph Decomposition & Reduced Subgraphs -/

section ReflectiveSymmetryDefs

/-- Reflection involution on `V_pos ⊕ Fin (2 * w) ⊕ V_pos` swapping `Sum.inl v` with
`Sum.inr (Sum.inr v)` and fixing `Sum.inr (Sum.inl k)`. -/
def reflectSymm : (V_pos ⊕ Fin (2 * w) ⊕ V_pos) ≃ (V_pos ⊕ Fin (2 * w) ⊕ V_pos) where
  toFun | .inl v => .inr (.inr v) | .inr (.inl k) => .inr (.inl k) | .inr (.inr v) => .inl v
  invFun | .inl v => .inr (.inr v) | .inr (.inl k) => .inr (.inl k) | .inr (.inr v) => .inl v
  left_inv x := by rcases x with v | (k | v) <;> rfl
  right_inv x := by rcases x with v | (k | v) <;> rfl

@[simp] theorem reflectSymm_inl (v : V_pos) :
    (reflectSymm (.inl v) : V_pos ⊕ Fin (2 * w) ⊕ V_pos) = .inr (.inr v) := rfl

@[simp] theorem reflectSymm_axis (k : Fin (2 * w)) :
    (reflectSymm (.inr (.inl k)) : V_pos ⊕ Fin (2 * w) ⊕ V_pos) = .inr (.inl k) := rfl

@[simp] theorem reflectSymm_inr (v : V_pos) :
    (reflectSymm (.inr (.inr v)) : V_pos ⊕ Fin (2 * w) ⊕ V_pos) = .inl v := rfl

@[simp] theorem reflectSymm_symm :
    (reflectSymm (V_pos := V_pos) (w := w)).symm = reflectSymm := rfl

@[simp] theorem reflectSymm_apply_apply (x : V_pos ⊕ Fin (2 * w) ⊕ V_pos) :
    reflectSymm (reflectSymm x) = x := by rcases x with v | (k | v) <;> rfl

/-- An edge weight on `V_pos ⊕ Fin (2 * w) ⊕ V_pos` is *reflective symmetric* when it is
invariant under `reflectSymm`, vanishes identically along the symmetry axis `Fin (2 * w)`, and
vanishes on non-perpendicular cross pairs between `Sum.inl u` and `Sum.inr (Sum.inr v)`
(`u ≠ v`). -/
structure IsReflectiveSymmetric [CommRing R]
    (weight : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R) : Prop where
  /-- Reflection invariance: `weight.weight (reflectSymm u) (reflectSymm v) = weight.weight u v`. -/
  symm_weight : ∀ u v, weight.weight (reflectSymm u) (reflectSymm v) = weight.weight u v
  /-- Vanishing of edge weights along the symmetry axis `Fin (2 * w)`. -/
  axis_zero : ∀ k₁ k₂ : Fin (2 * w), weight.weight (.inr (.inl k₁)) (.inr (.inl k₂)) = 0
  /-- Vanishing of non-perpendicular cross-edge weights between `V_pos` and its reflection. -/
  cross_zero : ∀ u v : V_pos, u ≠ v → weight.weight (.inl u) (.inr (.inr v)) = 0

/-- Logical characterization of `WeightedGraph.IsReflectiveSymmetric`. -/
@[simp, grind =] theorem isReflectiveSymmetric_iff [CommRing R]
    (wgt : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R) : IsReflectiveSymmetric wgt ↔
      (∀ u v, wgt.weight (reflectSymm u) (reflectSymm v) = wgt.weight u v) ∧
      (∀ k₁ k₂ : Fin (2 * w), wgt.weight (.inr (.inl k₁)) (.inr (.inl k₂)) = 0) ∧
      (∀ u v : V_pos, u ≠ v → wgt.weight (.inl u) (.inr (.inr v)) = 0) :=
  ⟨fun h ↦ ⟨h.symm_weight, h.axis_zero, h.cross_zero⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Symmetry form of `IsReflectiveSymmetric.cross_zero`. -/
theorem IsReflectiveSymmetric.cross_zero' [CommRing R]
    {wgt : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R} (h : IsReflectiveSymmetric wgt)
    (u v : V_pos) (huv : u ≠ v) : wgt.weight (.inr (.inr u)) (.inl v) = 0 := by
  rw [wgt.weight_symm]; exact h.cross_zero v u huv.symm

/-- Reflection invariance between an upper-half vertex and an axis vertex. -/
theorem IsReflectiveSymmetric.weight_inr_axis [CommRing R]
    {wgt : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R} (h : IsReflectiveSymmetric wgt)
    (v : V_pos) (k : Fin (2 * w)) :
    wgt.weight (.inr (.inr v)) (.inr (.inl k)) = wgt.weight (.inl v) (.inr (.inl k)) := by
  simpa using h.symm_weight (.inl v) (.inr (.inl k))

/-- Reflection invariance between two reflected off-axis vertices. -/
theorem IsReflectiveSymmetric.weight_inr_inr [CommRing R]
    {wgt : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R} (h : IsReflectiveSymmetric wgt)
    (u v : V_pos) : wgt.weight (.inr (.inr u)) (.inr (.inr v)) = wgt.weight (.inl u) (.inl v) := by
  simpa using h.symm_weight (.inl u) (.inl v)

/-- Boolean filter predicate determining which edges of `V_pos ⊕ Fin (2 * w) ⊕ V_pos` are
retained in `reducedEdgeWeight weight ε`. -/
def keepReducedEdge (ε : Fin w → Bool) :
    (V_pos ⊕ Fin (2 * w) ⊕ V_pos) → (V_pos ⊕ Fin (2 * w) ⊕ V_pos) → Bool
  | .inl _, .inr (.inl m) => if _ : m.val % 2 = 0 then ε ⟨m.val / 2, by omega⟩ else true
  | .inr (.inl m), .inl _ => if _ : m.val % 2 = 0 then ε ⟨m.val / 2, by omega⟩ else true
  | .inr (.inr _), .inr (.inl m) => if _ : m.val % 2 = 0 then !(ε ⟨m.val / 2, by omega⟩) else true
  | .inr (.inl m), .inr (.inr _) => if _ : m.val % 2 = 0 then !(ε ⟨m.val / 2, by omega⟩) else true
  | _, _ => true

/-- Symmetry of `keepReducedEdge`. -/
theorem keepReducedEdge_symm (ε : Fin w → Bool) (x y : V_pos ⊕ Fin (2 * w) ⊕ V_pos) :
    keepReducedEdge ε x y = keepReducedEdge ε y x := by
  rcases x with u | (m | u) <;> rcases y with v | (n | v) <;> rfl

@[simp] theorem keepReducedEdge_self (ε : Fin w → Bool) (x : V_pos ⊕ Fin (2 * w) ⊕ V_pos) :
    keepReducedEdge ε x x = true := by rcases x with u | (m | u) <;> rfl

/-- Evaluation of `keepReducedEdge` on an even axis vertex paired with an upper-half vertex. -/
theorem keepReducedEdge_even_inl (ε : Fin w → Bool) (k : Fin w) (v : V_pos) :
    keepReducedEdge (V_pos := V_pos) ε (.inr (.inl ⟨2 * k.val, by omega⟩)) (.inl v) = ε k := by
  dsimp [keepReducedEdge]; rw [dite_eq_left (by omega)]
  exact congrArg ε (Fin.ext (Nat.mul_div_right k.val two_pos))

/-- Evaluation of `keepReducedEdge` on an even axis vertex paired with a lower-half vertex. -/
theorem keepReducedEdge_even_inr (ε : Fin w → Bool) (k : Fin w) (v : V_pos) :
    keepReducedEdge (V_pos := V_pos) ε (.inr (.inl ⟨2 * k.val, by omega⟩)) (.inr (.inr v)) =
      !(ε k) := by
  dsimp [keepReducedEdge]; rw [dite_eq_left (by omega)]
  exact congrArg (fun x ↦ !(ε x)) (Fin.ext (Nat.mul_div_right k.val two_pos))

/-- Evaluation of `keepReducedEdge` on an odd axis vertex paired with an upper-half vertex. -/
theorem keepReducedEdge_odd_inl (ε : Fin w → Bool) (k : Fin w) (v : V_pos) :
    keepReducedEdge (V_pos := V_pos) ε (.inr (.inl ⟨2 * k.val + 1, by omega⟩)) (.inl v) =
      true := by
  dsimp [keepReducedEdge]; rw [dite_eq_right (by omega)]

/-- Evaluation of `keepReducedEdge` on an odd axis vertex paired with a lower-half vertex. -/
theorem keepReducedEdge_odd_inr (ε : Fin w → Bool) (k : Fin w) (v : V_pos) :
    keepReducedEdge (V_pos := V_pos) ε (.inr (.inl ⟨2 * k.val + 1, by omega⟩)) (.inr (.inr v)) =
      true := by
  dsimp [keepReducedEdge]; rw [dite_eq_right (by omega)]

/-- Reduced edge weight `reducedEdgeWeight weight ε` for `ε : Fin w → Bool`:
at each even axis vertex `a_k := Sum.inr (Sum.inl ⟨2 * k.1, _⟩)`, if `ε k = true` it deletes all
edges between `a_k` and `Sum.inr (Sum.inr v)` (keeping `Sum.inl v` edges), and if `ε k = false`
it deletes all edges between `a_k` and `Sum.inl v` (keeping `Sum.inr (Sum.inr v)` edges). All
edges incident to `b_k := Sum.inr (Sum.inl ⟨2 * k.1 + 1, _⟩)` and within each half remain
unchanged. -/
def reducedEdgeWeight [CommSemiring R]
    (weight : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R) (ε : Fin w → Bool) :
    EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R where
  weight x y := if keepReducedEdge ε x y then weight.weight x y else 0
  symm x y := by rw [keepReducedEdge_symm, weight.symm]
  diag x := by simp

/-- Definitional equation for `(reducedEdgeWeight wgt ε).weight`. -/
theorem reducedEdgeWeight_weight [CommSemiring R]
    (wgt : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R) (ε : Fin w → Bool)
    (x y : V_pos ⊕ Fin (2 * w) ⊕ V_pos) :
    (reducedEdgeWeight wgt ε).weight x y =
      if keepReducedEdge ε x y then wgt.weight x y else 0 := rfl

@[simp] theorem reducedEdgeWeight_weight_inl_inl [CommSemiring R]
    (wgt : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R) (ε : Fin w → Bool) (u v : V_pos) :
    (reducedEdgeWeight wgt ε).weight (.inl u) (.inl v) = wgt.weight (.inl u) (.inl v) := rfl

@[simp] theorem reducedEdgeWeight_weight_inr_inr [CommSemiring R]
    (wgt : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R) (ε : Fin w → Bool) (u v : V_pos) :
    (reducedEdgeWeight wgt ε).weight (.inr (.inr u)) (.inr (.inr v)) =
      wgt.weight (.inr (.inr u)) (.inr (.inr v)) := rfl

@[simp] theorem reducedEdgeWeight_weight_inl_inr [CommSemiring R]
    (wgt : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R) (ε : Fin w → Bool) (u v : V_pos) :
    (reducedEdgeWeight wgt ε).weight (.inl u) (.inr (.inr v)) =
      wgt.weight (.inl u) (.inr (.inr v)) := rfl

@[simp] theorem reducedEdgeWeight_weight_inr_inl [CommSemiring R]
    (wgt : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R) (ε : Fin w → Bool) (u v : V_pos) :
    (reducedEdgeWeight wgt ε).weight (.inr (.inr u)) (.inl v) =
      wgt.weight (.inr (.inr u)) (.inl v) := rfl

@[simp] theorem reducedEdgeWeight_weight_axis_axis [CommSemiring R]
    (wgt : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R) (ε : Fin w → Bool) (k₁ k₂ : Fin (2 * w)) :
    (reducedEdgeWeight wgt ε).weight (.inr (.inl k₁)) (.inr (.inl k₂)) =
      wgt.weight (.inr (.inl k₁)) (.inr (.inl k₂)) := rfl

@[simp] theorem reducedEdgeWeight_weight_even_inl [CommSemiring R]
    (wgt : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R) (ε : Fin w → Bool) (k : Fin w) (v : V_pos) :
    (reducedEdgeWeight wgt ε).weight (.inr (.inl ⟨2 * k.val, by omega⟩)) (.inl v) =
      if ε k then wgt.weight (.inr (.inl ⟨2 * k.val, by omega⟩)) (.inl v) else 0 := by
  rw [reducedEdgeWeight_weight, keepReducedEdge_even_inl]

@[simp] theorem reducedEdgeWeight_weight_inl_even [CommSemiring R]
    (wgt : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R) (ε : Fin w → Bool) (v : V_pos) (k : Fin w) :
    (reducedEdgeWeight wgt ε).weight (.inl v) (.inr (.inl ⟨2 * k.val, by omega⟩)) =
      if ε k then wgt.weight (.inl v) (.inr (.inl ⟨2 * k.val, by omega⟩)) else 0 := by
  rw [(reducedEdgeWeight wgt ε).weight_symm, wgt.weight_symm]
  exact reducedEdgeWeight_weight_even_inl wgt ε k v

@[simp] theorem reducedEdgeWeight_weight_even_inr [CommSemiring R]
    (wgt : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R) (ε : Fin w → Bool) (k : Fin w) (v : V_pos) :
    (reducedEdgeWeight wgt ε).weight (.inr (.inl ⟨2 * k.val, by omega⟩)) (.inr (.inr v)) =
      if ε k then 0 else wgt.weight (.inr (.inl ⟨2 * k.val, by omega⟩)) (.inr (.inr v)) := by
  rw [reducedEdgeWeight_weight, keepReducedEdge_even_inr]; cases ε k <;> rfl

@[simp] theorem reducedEdgeWeight_weight_inr_even [CommSemiring R]
    (wgt : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R) (ε : Fin w → Bool) (v : V_pos) (k : Fin w) :
    (reducedEdgeWeight wgt ε).weight (.inr (.inr v)) (.inr (.inl ⟨2 * k.val, by omega⟩)) =
      if ε k then 0 else wgt.weight (.inr (.inr v)) (.inr (.inl ⟨2 * k.val, by omega⟩)) := by
  rw [(reducedEdgeWeight wgt ε).weight_symm, wgt.weight_symm]
  exact reducedEdgeWeight_weight_even_inr wgt ε k v

@[simp] theorem reducedEdgeWeight_weight_odd_inl [CommSemiring R]
    (wgt : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R) (ε : Fin w → Bool) (k : Fin w) (v : V_pos) :
    (reducedEdgeWeight wgt ε).weight (.inr (.inl ⟨2 * k.val + 1, by omega⟩)) (.inl v) =
      wgt.weight (.inr (.inl ⟨2 * k.val + 1, by omega⟩)) (.inl v) := by
  rw [reducedEdgeWeight_weight, keepReducedEdge_odd_inl]; rfl

@[simp] theorem reducedEdgeWeight_weight_inl_odd [CommSemiring R]
    (wgt : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R) (ε : Fin w → Bool) (v : V_pos) (k : Fin w) :
    (reducedEdgeWeight wgt ε).weight (.inl v) (.inr (.inl ⟨2 * k.val + 1, by omega⟩)) =
      wgt.weight (.inl v) (.inr (.inl ⟨2 * k.val + 1, by omega⟩)) := by
  rw [(reducedEdgeWeight wgt ε).weight_symm, wgt.weight_symm]
  exact reducedEdgeWeight_weight_odd_inl wgt ε k v

@[simp] theorem reducedEdgeWeight_weight_odd_inr [CommSemiring R]
    (wgt : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R) (ε : Fin w → Bool) (k : Fin w) (v : V_pos) :
    (reducedEdgeWeight wgt ε).weight (.inr (.inl ⟨2 * k.val + 1, by omega⟩)) (.inr (.inr v)) =
      wgt.weight (.inr (.inl ⟨2 * k.val + 1, by omega⟩)) (.inr (.inr v)) := by
  rw [reducedEdgeWeight_weight, keepReducedEdge_odd_inr]; rfl

@[simp] theorem reducedEdgeWeight_weight_inr_odd [CommSemiring R]
    (wgt : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R) (ε : Fin w → Bool) (v : V_pos) (k : Fin w) :
    (reducedEdgeWeight wgt ε).weight (.inr (.inr v)) (.inr (.inl ⟨2 * k.val + 1, by omega⟩)) =
      wgt.weight (.inr (.inr v)) (.inr (.inl ⟨2 * k.val + 1, by omega⟩)) := by
  rw [(reducedEdgeWeight wgt ε).weight_symm, wgt.weight_symm]
  exact reducedEdgeWeight_weight_odd_inr wgt ε k v

end ReflectiveSymmetryDefs

/-! ### 2. Upper-Half-Plane Planar Embedding & Non-Crossing Axis Paths -/

section UpperHalfPlane

/-- Canonical embedding of the upper-half-plane vertex set `V_pos ⊕ Fin (2 * w)` into
`V_pos ⊕ Fin (2 * w) ⊕ V_pos`. -/
def upperEmbed : (V_pos ⊕ Fin (2 * w)) ↪ (V_pos ⊕ Fin (2 * w) ⊕ V_pos) where
  toFun | .inl v => .inl v | .inr k => .inr (.inl k)
  inj' x y h := by rcases x with v | k <;> rcases y with v' | k' <;> simp_all

@[simp] theorem upperEmbed_inl (v : V_pos) :
    (upperEmbed (.inl v) : V_pos ⊕ Fin (2 * w) ⊕ V_pos) = .inl v := rfl

@[simp] theorem upperEmbed_inr (k : Fin (2 * w)) :
    (upperEmbed (.inr k) : V_pos ⊕ Fin (2 * w) ⊕ V_pos) = .inr (.inl k) := rfl

/-- Support simple graph of `weight` restricted to the upper-half-plane vertices
`V_pos ⊕ Fin (2 * w)`. -/
def upperSupportGraph [CommSemiring R] (weight : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R) :
    SimpleGraph (V_pos ⊕ Fin (2 * w)) where
  Adj u v := weight.weight (upperEmbed u) (upperEmbed v) ≠ 0
  symm := ⟨fun _ _ h ↦ by rwa [weight.symm]⟩
  loopless := ⟨fun v h ↦ h (weight.diag _)⟩

@[simp] theorem upperSupportGraph_adj [CommSemiring R]
    (weight : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R) (u v : V_pos ⊕ Fin (2 * w)) :
    (upperSupportGraph weight).Adj u v ↔ weight.weight (upperEmbed u) (upperEmbed v) ≠ 0 := Iff.rfl

/-- An edge weight on `V_pos ⊕ Fin (2 * w) ⊕ V_pos` admits an upper-half-plane planar embedding
when `V_pos ⊕ Fin (2 * w)` embeds into `ℝ²` with `Fin (2 * w)` ordered monotonically along
`ℝ × {0}`, `V_pos` lying in `ℝ × (0, ∞)`, and every active edge `(u, v)` realized by a continuous
curve whose open interior `Set.Ioo 0 1` lies in `ℝ × (0, ∞)` and is disjoint from all vertices
and all other non-incident edge interiors. -/
def HasUpperHalfPlaneEmbedding [CommSemiring R]
    (weight : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R) : Prop :=
  ∃ (pos : (V_pos ⊕ Fin (2 * w)) ↪ EuclideanSpace ℝ (Fin 2))
    (γ : (V_pos ⊕ Fin (2 * w)) → (V_pos ⊕ Fin (2 * w)) → unitInterval → EuclideanSpace ℝ (Fin 2)),
    (∀ k : Fin (2 * w), (pos (.inr k)).ofLp 1 = 0) ∧
    StrictMono (fun k : Fin (2 * w) ↦ (pos (.inr k)).ofLp 0) ∧
    (∀ v : V_pos, 0 < (pos (.inl v)).ofLp 1) ∧
    (∀ u v, weight.weight (upperEmbed u) (upperEmbed v) ≠ 0 → Continuous (γ u v)) ∧
    (∀ u v, weight.weight (upperEmbed u) (upperEmbed v) ≠ 0 → γ u v 0 = pos u) ∧
    (∀ u v, weight.weight (upperEmbed u) (upperEmbed v) ≠ 0 → γ u v 1 = pos v) ∧
    (∀ u v, weight.weight (upperEmbed u) (upperEmbed v) ≠ 0 →
      ∀ t ∈ Set.Ioo (0 : unitInterval) 1, 0 < (γ u v t).ofLp 1) ∧
    (∀ u v, weight.weight (upperEmbed u) (upperEmbed v) ≠ 0 →
      ∀ t ∈ Set.Ioo (0 : unitInterval) 1, ∀ z, γ u v t ≠ pos z) ∧
    (∀ u₁ v₁ u₂ v₂, weight.weight (upperEmbed u₁) (upperEmbed v₁) ≠ 0 →
      weight.weight (upperEmbed u₂) (upperEmbed v₂) ≠ 0 → u₁ ≠ u₂ → u₁ ≠ v₂ → v₁ ≠ u₂ → v₁ ≠ v₂ →
      Disjoint (γ u₁ v₁ '' Set.Ioo (0 : unitInterval) 1)
        (γ u₂ v₂ '' Set.Ioo (0 : unitInterval) 1))

/-- If `orient2d p q r ≠ 0`, then `r` does not lie on the closed line segment `segment ℝ p q`. -/
theorem not_mem_segment_of_orient2d_ne_zero {p q r : EuclideanSpace ℝ (Fin 2)}
    (h : PaperLib.SimpleGraph.orient2d p q r ≠ 0) : r ∉ segment ℝ p q := by
  intro hr; rw [← PaperLib.SimpleGraph.range_segParam_unitInterval] at hr; obtain ⟨t, rfl⟩ := hr
  apply h; dsimp only; rw [PaperLib.SimpleGraph.orient2d_def, PaperLib.SimpleGraph.segParam_def]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Straight-line-segment constructor for `HasUpperHalfPlaneEmbedding`. -/
theorem hasUpperHalfPlaneEmbedding_of_segments [CommSemiring R]
    (weight : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R)
    (haxis : ∀ k₁ k₂ : Fin (2 * w), weight.weight (.inr (.inl k₁)) (.inr (.inl k₂)) = 0)
    (pos : (V_pos ⊕ Fin (2 * w)) ↪ EuclideanSpace ℝ (Fin 2))
    (hpos_axis : ∀ k : Fin (2 * w), (pos (.inr k)).ofLp 1 = 0)
    (hpos_mono : StrictMono (fun k : Fin (2 * w) ↦ (pos (.inr k)).ofLp 0))
    (hpos_upper : ∀ v : V_pos, 0 < (pos (.inl v)).ofLp 1) (hvert : ∀ u v z : V_pos ⊕ Fin (2 * w),
      weight.weight (upperEmbed u) (upperEmbed v) ≠ 0 → z ≠ u → z ≠ v →
      pos z ∉ segment ℝ (pos u) (pos v)) (hedge : ∀ u₁ v₁ u₂ v₂ : V_pos ⊕ Fin (2 * w),
      weight.weight (upperEmbed u₁) (upperEmbed v₁) ≠ 0 →
      weight.weight (upperEmbed u₂) (upperEmbed v₂) ≠ 0 → u₁ ≠ u₂ → u₁ ≠ v₂ → v₁ ≠ u₂ → v₁ ≠ v₂ →
      Disjoint (segment ℝ (pos u₁) (pos v₁)) (segment ℝ (pos u₂) (pos v₂))) :
    HasUpperHalfPlaneEmbedding weight := by
  refine ⟨pos, fun u v t ↦ PaperLib.SimpleGraph.segParam (pos u) (pos v) (t : ℝ), hpos_axis,
    hpos_mono, hpos_upper,
    fun u v _ ↦ (PaperLib.SimpleGraph.continuous_segParam (pos u) (pos v)).comp
      continuous_subtypeVal, fun u v _ ↦ PaperLib.SimpleGraph.segParam_zero (pos u) (pos v),
    fun u v _ ↦ PaperLib.SimpleGraph.segParam_one (pos u) (pos v), fun u v huv t ht ↦ ?_,
    fun u v huv t ht z hz ↦ ?_, fun u₁ v₁ u₂ v₂ h1 h2 h11 h12 h21 h22 ↦
      (hedge u₁ v₁ u₂ v₂ h1 h2 h11 h12 h21 h22).mono
        (fun _ ⟨t, _, ht_eq⟩ ↦
          ht_eq ▸ PaperLib.SimpleGraph.segParam_mem_segment _ _ ⟨t.property.1, t.property.2⟩)
        (fun _ ⟨t, _, ht_eq⟩ ↦
          ht_eq ▸ PaperLib.SimpleGraph.segParam_mem_segment _ _ ⟨t.property.1, t.property.2⟩)⟩
  · have ht0 : (0 : ℝ) < t := ht.1; have h1t : 0 < 1 - (t : ℝ) := sub_pos.mpr ht.2
    dsimp only; rw [PaperLib.SimpleGraph.segParam_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases u with u' | ku <;> rcases v with v' | kv
    · exact add_pos (mul_pos h1t (hpos_upper u')) (mul_pos ht0 (hpos_upper v'))
    · rw [hpos_axis kv, mul_zero, add_zero]; exact mul_pos h1t (hpos_upper u')
    · rw [hpos_axis ku, mul_zero, zero_add]; exact mul_pos ht0 (hpos_upper v')
    · exact False.elim (huv (haxis ku kv))
  · have hinj := PaperLib.SimpleGraph.injective_segParam
      (pos.injective.ne (fun h ↦ huv (by rw [h, weight.diag]) : u ≠ v))
    by_cases hzu : z = u
    · subst hzu; exact ht.1.ne'
        (Subtype.ext (hinj (hz.trans (PaperLib.SimpleGraph.segParam_zero (pos z) (pos v)).symm)))
    · by_cases hzv : z = v
      · subst hzv; exact ht.2.ne
          (Subtype.ext (hinj (hz.trans (PaperLib.SimpleGraph.segParam_one (pos u) (pos z)).symm)))
      · exact hvert u v z huv hzu hzv
          (hz ▸ PaperLib.SimpleGraph.segParam_mem_segment (pos u)
              (pos v) ⟨t.property.1, t.property.2⟩)

private noncomputable def walkPlanePath [CommSemiring R]
    {weight : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R}
    (pos : (V_pos ⊕ Fin (2 * w)) ↪ EuclideanSpace ℝ (Fin 2))
    (γ : (V_pos ⊕ Fin (2 * w)) → (V_pos ⊕ Fin (2 * w)) → unitInterval → EuclideanSpace ℝ (Fin 2))
    (hcont : ∀ u v, weight.weight (upperEmbed u) (upperEmbed v) ≠ 0 → Continuous (γ u v))
    (hsrc : ∀ u v, weight.weight (upperEmbed u) (upperEmbed v) ≠ 0 → γ u v 0 = pos u)
    (htgt : ∀ u v, weight.weight (upperEmbed u) (upperEmbed v) ≠ 0 → γ u v 1 = pos v) :
    ∀ {u v : V_pos ⊕ Fin (2 * w)}, (upperSupportGraph weight).Walk u v → Path (pos u) (pos v)
  | u, _, .nil => Path.refl (pos u)
  | u, _, .cons (v := m) hadj p' => Path.trans
      ⟨⟨γ u m, hcont u m hadj⟩, hsrc u m hadj, htgt u m hadj⟩
      (walkPlanePath pos γ hcont hsrc htgt p')

private lemma walkPlanePath_mem_spec [CommSemiring R]
    {weight : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R}
    (pos : (V_pos ⊕ Fin (2 * w)) ↪ EuclideanSpace ℝ (Fin 2))
    (γ : (V_pos ⊕ Fin (2 * w)) → (V_pos ⊕ Fin (2 * w)) → unitInterval → EuclideanSpace ℝ (Fin 2))
    (hcont : ∀ u v, weight.weight (upperEmbed u) (upperEmbed v) ≠ 0 → Continuous (γ u v))
    (hsrc : ∀ u v, weight.weight (upperEmbed u) (upperEmbed v) ≠ 0 → γ u v 0 = pos u)
    (htgt : ∀ u v, weight.weight (upperEmbed u) (upperEmbed v) ≠ 0 → γ u v 1 = pos v)
    {u v : V_pos ⊕ Fin (2 * w)} (p : (upperSupportGraph weight).Walk u v)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Set.range (walkPlanePath pos γ hcont hsrc htgt p)) :
    (∃ a ∈ p.support, x = pos a) ∨ (∃ a ∈ p.support, ∃ b ∈ p.support,
        weight.weight (upperEmbed a) (upperEmbed b) ≠ 0 ∧
        x ∈ γ a b '' Set.Ioo (0 : unitInterval) 1) := by
  induction p generalizing x with
  | nil => obtain ⟨_, rfl⟩ := hx; exact Or.inl ⟨_, SimpleGraph.Walk.start_mem_support _, rfl⟩
  | @cons u m v hadj p' ih =>
    obtain ⟨t, rfl⟩ := hx
    rw [show (walkPlanePath pos γ hcont hsrc htgt (.cons hadj p')) t =
      (Path.trans ⟨⟨γ u m, hcont u m hadj⟩, hsrc u m hadj, htgt u m hadj⟩
        (walkPlanePath pos γ hcont hsrc htgt p')) t from rfl, Path.trans_apply]
    have hm_sup : m ∈ (SimpleGraph.Walk.cons hadj p').support := by
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
    split_ifs with ht
    · set s : unitInterval := ⟨2 * (t : ℝ), ⟨by linarith [t.property.1], by linarith⟩⟩
      by_cases h0 : s = 0
      · exact Or.inl ⟨u, SimpleGraph.Walk.start_mem_support _, by rw [h0]; exact hsrc u m hadj⟩
      · by_cases h1 : s = 1
        · exact Or.inl ⟨m, hm_sup, by rw [h1]; exact htgt u m hadj⟩
        · exact Or.inr ⟨u, SimpleGraph.Walk.start_mem_support _, m, hm_sup, hadj,
            ⟨s, ⟨lt_of_le_of_ne s.property.1 (Ne.symm h0), lt_of_le_of_ne s.property.2 h1⟩, rfl⟩⟩
    · rcases ih (Set.mem_range_self _) with ⟨a, ha, ha_eq⟩ | ⟨a, ha, b, hb, hab, hxab⟩
      · exact Or.inl ⟨a, by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ ha,
          ha_eq⟩
      · exact Or.inr ⟨a, by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ ha,
          b, by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hb, hab, hxab⟩

/-- Two vertex-disjoint walks in `upperSupportGraph weight` with endpoints `k₁, l₁` and `k₂, l₂`
on the symmetry axis cannot interleave (`¬ (k₁ < k₂ ∧ k₂ < l₁ ∧ l₁ < l₂)`). -/
theorem noncrossing_axis_walks [CommSemiring R]
    {weight : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R}
    (hEmb : HasUpperHalfPlaneEmbedding weight) {k₁ l₁ k₂ l₂ : Fin (2 * w)}
    (p : (upperSupportGraph weight).Walk (.inr k₁) (.inr l₁))
    (q : (upperSupportGraph weight).Walk (.inr k₂) (.inr l₂))
    (hdisj : ∀ a ∈ p.support, ∀ b ∈ q.support, a ≠ b) : ¬ (k₁ < k₂ ∧ k₂ < l₁ ∧ l₁ < l₂) := by
  rintro ⟨hk12, hk2l1, hl12⟩
  obtain ⟨pos, γ, haxis_y, haxis_mono, hupper_y, hcont, hsrc, htgt,
    hint_up, hint_vert, hint_edge⟩ := hEmb
  let γP := walkPlanePath pos γ hcont hsrc htgt p
  let γQ := walkPlanePath pos γ hcont hsrc htgt q
  have hnonneg_y : ∀ {u v : V_pos ⊕ Fin (2 * w)} (r : (upperSupportGraph weight).Walk u v)
      {x : EuclideanSpace ℝ (Fin 2)},
      x ∈ Set.range (walkPlanePath pos γ hcont hsrc htgt r) → 0 ≤ x.ofLp 1 := by
    intro u v r x hx
    rcases walkPlanePath_mem_spec pos γ hcont hsrc htgt r hx with
      ⟨a, _, rfl⟩ | ⟨a, _, b, _, hab, t, ht, rfl⟩
    · rcases a with va | ka <;> [exact (hupper_y va).le; rw [haxis_y ka]]
    · exact (hint_up a b hab t ht).le
  have hdisj_range : Disjoint (Set.range γP) (Set.range γQ) := by
    rw [Set.disjoint_left]; intro x hxp hxq
    rcases walkPlanePath_mem_spec pos γ hcont hsrc htgt p hxp with
      ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, hab, t, ht, rfl⟩ <;>
      rcases walkPlanePath_mem_spec pos γ hcont hsrc htgt q hxq with
      ⟨c, hc, hxc⟩ | ⟨c, hc, d, hd, hcd, s, hs, htx⟩
    · exact hdisj a ha c hc (pos.injective hxc)
    · exact hint_vert c d hcd s hs a htx
    · exact hint_vert a b hab t ht c hxc
    · exact Set.disjoint_left.mp (hint_edge a b c d hab hcd (hdisj a ha c hc) (hdisj a ha d hd)
        (hdisj b hb c hc) (hdisj b hb d hd)) ⟨t, ht, rfl⟩ ⟨s, hs, htx⟩
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    Set.range γP ∪ Set.range γQ ∪ Set.range (fun k : Fin (2 * w) ↦ pos (.inr k))
  obtain ⟨R₀, hR₀⟩ :=
    (((isCompact_range γP.continuous).union (isCompact_range γQ.continuous)).union
      (Set.Finite.isCompact
        (Set.finite_range fun k : Fin (2 * w) ↦ pos (.inr k)))).isBounded.subset_closedBall
      (0 : EuclideanSpace ℝ (Fin 2))
  let M : ℝ := max R₀ 1; have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right R₀ 1)
  have hK_box : ∀ z ∈ K, z.ofLp 0 ∈ Set.Icc (-M) M ∧ z.ofLp 1 ∈ Set.Icc 0 M := fun z hz ↦ by
    have hzR₀ : ‖z‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hz
    have hz_ball : ‖z‖ ≤ M := hzR₀.trans (le_max_left R₀ 1)
    have hz0 : |z.ofLp 0| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0
    have hz1 : |z.ofLp 1| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 1
    refine ⟨abs_le.mp (hz0.trans hz_ball), ?_, (le_abs_self _).trans (hz1.trans hz_ball)⟩
    rcases hz with (hzP | hzQ) | ⟨k, rfl⟩
    · exact hnonneg_y p hzP
    · exact hnonneg_y q hzQ
    · rw [haxis_y k]
  have hMM : -M < M := by linarith
  let diskMap := PaperLib.SimpleGraph.boxToDisk (-M) M M hMM hM
  let φ : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ := diskMap.trans PaperLib.SimpleGraph.euclidToComplex
  have hφ_closedBall : ∀ z ∈ K, φ z ∈ Metric.closedBall (0 : ℂ) 1 := fun z hz ↦ by
    obtain ⟨hx0, hx1⟩ := hK_box z hz; rw [Metric.mem_closedBall, dist_zero_right]
    change ‖PaperLib.SimpleGraph.euclidToComplex (diskMap z)‖ ≤ 1
    rw [PaperLib.SimpleGraph.norm_euclidToComplex, PaperLib.SimpleGraph.boxToDisk_apply,
      PaperLib.SimpleGraph.norm_squareToDisk_le_one_iff, PaperLib.SimpleGraph.boxToSquare_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; have hd : 0 < M - -M := sub_pos.mpr hMM
    have h0_ge : 0 ≤ 2 * (z.ofLp 0 - -M) / (M - -M) :=
      div_nonneg (by linarith [hx0.1]) hd.le
    have h0_le : 2 * (z.ofLp 0 - -M) / (M - -M) ≤ 2 :=
      (div_le_iff₀ hd).mpr (by linarith [hx0.2])
    have h1_ge : 0 ≤ 2 * z.ofLp 1 / M := div_nonneg (by linarith [hx1.1]) hM.le
    have h1_le : 2 * z.ofLp 1 / M ≤ 2 := (div_le_iff₀ hM).mpr (by linarith [hx1.2])
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let uAxis (k : Fin (2 * w)) : Circle :=
    PaperLib.SimpleGraph.unitVecToCircle (diskMap (pos (.inr k)))
      (PaperLib.SimpleGraph.norm_boxToDisk_bottom hMM hM
        (hK_box _ (Or.inr (Set.mem_range_self k))).1 (haxis_y k))
  have huAxis_coe (k : Fin (2 * w)) : (uAxis k : ℂ) = φ (pos (.inr k)) := by
    change (PaperLib.SimpleGraph.unitVecToCircle (diskMap (pos (.inr k))) _ : ℂ) =
      PaperLib.SimpleGraph.euclidToComplex (diskMap (pos (.inr k)))
    rw [PaperLib.SimpleGraph.unitVecToCircle_coe]
    exact Complex.ext (by simp [Complex.orthonormalBasisOneI])
      (by simp [Complex.orthonormalBasisOneI])
  have htriple (a b c : Fin (2 * w)) (hab : a < b) (hbc : b < c) :
      Circle.IsStrictCyclicTriple (uAxis a) (uAxis b) (uAxis c) := by
    have hpe : ∀ k, pos (.inr k) = WithLp.toLp 2 ![(pos (.inr k)).ofLp 0, 0] :=
      fun k ↦ PiLp.ext fun i ↦ by fin_cases i <;> [rfl; exact haxis_y k]
    simpa [uAxis, ← hpe] using PaperLib.SimpleGraph.circle_boxToDisk_bottom_triple hMM hM
      (hK_box _ (Or.inr (Set.mem_range_self a))).1
      (hK_box _ (Or.inr (Set.mem_range_self b))).1
      (hK_box _ (Or.inr (Set.mem_range_self c))).1 (haxis_mono hab) (haxis_mono hbc)
  have hsep : TauCeti.CurveSeparates (Metric.sphere (0 : ℂ) 1)
      (φ (pos (.inr k₁))) (φ (pos (.inr l₁))) (φ (pos (.inr k₂))) (φ (pos (.inr l₂))) := by
    have hm (k : Fin (2 * w)) : φ (pos (.inr k)) ∈ Metric.sphere (0 : ℂ) 1 :=
      huAxis_coe k ▸ (uAxis k).property
    have hs (k : Fin (2 * w)) : Circle.homeomorphSphere.symm ⟨φ (pos (.inr k)), hm k⟩ = uAxis k :=
      Subtype.ext (by simp [huAxis_coe])
    rw [TauCeti.curveSeparates_iff_circleSeparates Circle.homeomorphSphere.symm
      (hm k₁) (hm l₁) (hm k₂) (hm l₂), hs k₁, hs l₁, hs k₂, hs l₂]
    exact Circle.separates_iff.mpr (Or.inl ⟨htriple k₁ k₂ l₁ hk12 hk2l1,
      (htriple k₁ l₁ l₂ (hk12.trans hk2l1) hl12).rotate⟩)
  obtain ⟨s, t, hst⟩ :=
    (TauCeti.isJordanCurve_sphere 0 one_pos).exists_eq_of_curveSeparates_of_subset_filledHull hsep
      (γ := γP.map φ.continuous) (δ := γQ.map φ.continuous)
      (fun z ⟨s, hs⟩ ↦ hs ▸ TauCeti.filledHull_sphere (0 : ℂ) zero_le_one ▸
        hφ_closedBall _ (Or.inl (Or.inl (Set.mem_range_self s))))
      (fun z ⟨t, ht⟩ ↦ ht ▸ TauCeti.filledHull_sphere (0 : ℂ) zero_le_one ▸
        hφ_closedBall _ (Or.inl (Or.inr (Set.mem_range_self t))))
  exact Set.disjoint_left.mp hdisj_range (Set.mem_range_self s)
    (φ.injective hst ▸ Set.mem_range_self t)

/-- Two vertex-disjoint simple paths in `upperSupportGraph weight` with endpoints `k₁, l₁` and
`k₂, l₂` on the symmetry axis cannot cross (`¬ (k₁ < k₂ ∧ k₂ < l₁ ∧ l₁ < l₂)`). -/
theorem noncrossing_axis_paths [CommSemiring R]
    {weight : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R}
    (hEmb : HasUpperHalfPlaneEmbedding weight) {k₁ l₁ k₂ l₂ : Fin (2 * w)}
    (p : (upperSupportGraph weight).Path (.inr k₁) (.inr l₁))
    (q : (upperSupportGraph weight).Path (.inr k₂) (.inr l₂))
    (hdisj : ∀ a ∈ p.val.support, ∀ b ∈ q.val.support, a ≠ b) : ¬ (k₁ < k₂ ∧ k₂ < l₁ ∧ l₁ < l₂) :=
  noncrossing_axis_walks hEmb p.val q.val hdisj

/-- Min-max non-crossing form for two vertex-disjoint walks in `upperSupportGraph weight` with
axis endpoints `k₁, l₁` and `k₂, l₂`. -/
theorem noncrossing_axis_walks_min_max [CommSemiring R]
    {weight : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R}
    (hEmb : HasUpperHalfPlaneEmbedding weight) {k₁ l₁ k₂ l₂ : Fin (2 * w)}
    (p : (upperSupportGraph weight).Walk (.inr k₁) (.inr l₁))
    (q : (upperSupportGraph weight).Walk (.inr k₂) (.inr l₂))
    (hdisj : ∀ a ∈ p.support, ∀ b ∈ q.support, a ≠ b) :
    ¬ (min k₁ l₁ < min k₂ l₂ ∧ min k₂ l₂ < max k₁ l₁ ∧ max k₁ l₁ < max k₂ l₂) := by
  have hrev_p : ∀ a ∈ p.reverse.support, ∀ b ∈ q.support, a ≠ b := fun a ha b hb ↦
    hdisj a (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at ha) b hb
  have hrev_q : ∀ a ∈ p.support, ∀ b ∈ q.reverse.support, a ≠ b := fun a ha b hb ↦
    hdisj a ha b (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hb)
  have hrev_pq : ∀ a ∈ p.reverse.support, ∀ b ∈ q.reverse.support, a ≠ b := fun a ha b hb ↦
    hrev_p a ha b (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hb)
  rcases le_total k₁ l₁ with h1 | h1 <;> rcases le_total k₂ l₂ with h2 | h2
  · rw [min_eq_left h1, max_eq_right h1, min_eq_left h2, max_eq_right h2]
    exact noncrossing_axis_walks hEmb p q hdisj
  · rw [min_eq_left h1, max_eq_right h1, min_eq_right h2, max_eq_left h2]
    exact noncrossing_axis_walks hEmb p q.reverse hrev_q
  · rw [min_eq_right h1, max_eq_left h1, min_eq_left h2, max_eq_right h2]
    exact noncrossing_axis_walks hEmb p.reverse q hrev_p
  · rw [min_eq_right h1, max_eq_left h1, min_eq_right h2, max_eq_left h2]
    exact noncrossing_axis_walks hEmb p.reverse q.reverse hrev_pq

/-- Cyclic-separation non-crossing form for two vertex-disjoint walks in
`upperSupportGraph weight` with axis endpoints `k₁, l₁` and `k₂, l₂`. -/
theorem not_areCyclicallySeparated_axis_walks [CommSemiring R]
    {weight : EdgeWeight (V_pos ⊕ Fin (2 * w) ⊕ V_pos) R}
    (hEmb : HasUpperHalfPlaneEmbedding weight) {k₁ l₁ k₂ l₂ : Fin (2 * w)}
    (p : (upperSupportGraph weight).Walk (.inr k₁) (.inr l₁))
    (q : (upperSupportGraph weight).Walk (.inr k₂) (.inr l₂))
    (hdisj : ∀ a ∈ p.support, ∀ b ∈ q.support, a ≠ b) :
    ¬ Order.Circular.AreCyclicallySeparated k₁ k₂ l₁ l₂ := by
  intro hsep; have h1 := noncrossing_axis_walks_min_max hEmb p q hdisj
  have h2 := noncrossing_axis_walks_min_max hEmb q p fun a ha b hb ↦ (hdisj b hb a ha).symm
  rw [Order.Circular.areCyclicallySeparated_iff, Fin.sbtw_iff, Fin.sbtw_iff,
    Fin.sbtw_iff, Fin.sbtw_iff] at hsep
  simp only [Fin.lt_def, min_def, max_def] at hsep h1 h2; split_ifs at h1 h2 <;> omega

end UpperHalfPlane

end GeneralTheory

end WeightedGraph
