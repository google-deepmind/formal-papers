/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Geometry.Polygon.Basic
public import TauCeti.Geometry.Polygon.Simple

/-!
# Polygonal Links and Knots in Affine Spaces

This module defines universe-polymorphic `m`-component polygonal links `KnotTheory.PolygonalLink`
and `1`-component polygonal knots `KnotTheory.PolygonalKnot` built from `TauCeti.SimplePolygon`,
together with componentwise cyclic relabelling (`rotateComponent`), component orientation reversal
(`reverseSimplePolygon`, `reverseComponent`), and component permutation (`permuteComponents`).

## Main declarations

* `KnotTheory.PolygonalLink`: `m`-component simple closed polygonal curves with pairwise disjoint
  boundaries.
* `KnotTheory.PolygonalLink.support`, `KnotTheory.PolygonalLink.support_def`,
  `KnotTheory.PolygonalLink.mem_support_iff`.
* `KnotTheory.PolygonalKnot`, `KnotTheory.polygonalKnotEquivSimplePolygon`,
  `KnotTheory.emptyPolygonalLink`.
* `KnotTheory.PolygonalLink.rotateComponent`, `KnotTheory.reverseSimplePolygon`,
  `KnotTheory.PolygonalLink.reverseComponent`, `KnotTheory.PolygonalLink.permuteComponents`.

## References

* Matthew Stevens, *Knots, Braids, and Knot Invariants*, arXiv:2202.06118 (2022) (source
  licensed under CC0 1.0).
-/

public section

open Set Function TauCeti

namespace KnotTheory

section PolygonalLink

variable (R : Type*) {V : Type*} (P : Type*)
variable [Ring R] [PartialOrder R] [ZeroLEOneClass R] [AddCommGroup V] [Module R V]
  [AddTorsor V P]

/-- A **polygonal link** with `m` components in an affine space `P` over `R`: an indexed family of
`m` simple closed polygonal curves (`TauCeti.SimplePolygon`) whose boundaries in `P` are pairwise
disjoint. -/
@[ext]
structure PolygonalLink (m : ℕ) where
  /-- The `m` simple closed polygonal curve components of the link. -/
  component : Fin m → SimplePolygon R P
  /-- Distinct components have disjoint boundaries in `P`. -/
  pairwiseDisjoint_boundary :
    Pairwise (Function.onFun Disjoint fun i ↦ (component i).toPolygon.boundary R)

variable {R P}

/-- The geometric subset of `P` traced out by all components of a polygonal link. -/
def PolygonalLink.support {m : ℕ} (L : PolygonalLink R P m) : Set P :=
  ⋃ i : Fin m, (L.component i).toPolygon.boundary R

/-- Defining union for `PolygonalLink.support`. -/
theorem PolygonalLink.support_def {m : ℕ} (L : PolygonalLink R P m) :
    L.support = ⋃ i : Fin m, (L.component i).toPolygon.boundary R :=
  (rfl)

/-- Membership characterization for `PolygonalLink.support`. -/
@[simp]
theorem PolygonalLink.mem_support_iff {m : ℕ} (L : PolygonalLink R P m) {x : P} :
    x ∈ L.support ↔ ∃ i : Fin m, x ∈ (L.component i).toPolygon.boundary R :=
  Set.mem_iUnion

variable (R P) in
/-- A **polygonal knot** in `P` over `R` is a polygonal link with one component. -/
abbrev PolygonalKnot :=
  PolygonalLink R P 1

variable (R P) in
/-- Polygonal knots (`PolygonalLink R P 1`) are canonically equivalent to simple polygons. -/
def polygonalKnotEquivSimplePolygon : PolygonalKnot R P ≃ SimplePolygon R P where
  toFun K := K.component 0
  invFun p :=
    { component := fun _ ↦ p
      pairwiseDisjoint_boundary := fun i j hij ↦ absurd (Subsingleton.elim i j) hij }
  left_inv K := by
    ext i
    rw [Subsingleton.elim i 0]
  right_inv _ := rfl

/-- Evaluating `polygonalKnotEquivSimplePolygon` extracts the single component `K.component 0`. -/
@[simp]
theorem polygonalKnotEquivSimplePolygon_apply (K : PolygonalKnot R P) :
    polygonalKnotEquivSimplePolygon R P K = K.component 0 :=
  (rfl)

/-- The unique component of `(polygonalKnotEquivSimplePolygon R P).symm p` is `p`. -/
@[simp]
theorem polygonalKnotEquivSimplePolygon_symm_component
    (p : SimplePolygon R P) (i : Fin 1) :
    ((polygonalKnotEquivSimplePolygon R P).symm p).component i = p :=
  (rfl)

variable (R P) in
/-- The empty polygonal link in `P` with `0` components. -/
def emptyPolygonalLink : PolygonalLink R P 0 where
  component := Fin.elim0
  pairwiseDisjoint_boundary i := Fin.elim0 i

private lemma boundary_ite_component {m : ℕ} (L : PolygonalLink R P m) (i₀ k : Fin m)
    (p : SimplePolygon R P)
    (hp : p.toPolygon.boundary R = (L.component i₀).toPolygon.boundary R) :
    (if k = i₀ then p else L.component k).toPolygon.boundary R =
      (L.component k).toPolygon.boundary R := by
  by_cases hk : k = i₀
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, hk, hp]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]

/-- Cyclically relabelling the vertices of component `i₀` of an `m`-component polygonal link. -/
def PolygonalLink.rotateComponent {m : ℕ} (L : PolygonalLink R P m) (i₀ : Fin m) :
    PolygonalLink R P m where
  component j := if j = i₀ then (L.component i₀).rotate else L.component j
  pairwiseDisjoint_boundary := by
    intro i j hij
    have hrot : (L.component i₀).rotate.toPolygon.boundary R =
        (L.component i₀).toPolygon.boundary R :=
      Polygon.boundary_rotate (L.component i₀).toPolygon
    dsimp only [Function.onFun]
    rw [boundary_ite_component L i₀ i _ hrot, boundary_ite_component L i₀ j _ hrot]
    exact L.pairwiseDisjoint_boundary hij

/-- Component `i₀` after rotating component `i₀` is `(L.component i₀).rotate`. -/
@[simp]
theorem PolygonalLink.component_rotateComponent_self {m : ℕ} (L : PolygonalLink R P m)
    (i₀ : Fin m) :
    (L.rotateComponent i₀).component i₀ = (L.component i₀).rotate := by
  dsimp only [PolygonalLink.rotateComponent]
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- Components `j ≠ i₀` are untouched by `rotateComponent`. -/
@[simp]
theorem PolygonalLink.component_rotateComponent_of_ne {m : ℕ} (L : PolygonalLink R P m)
    {i₀ j : Fin m} (hj : j ≠ i₀) :
    (L.rotateComponent i₀).component j = L.component j :=
  ite_eq_right fun h ↦ absurd h hj

/-- Rotating component `i₀` leaves the geometric boundary of every component unchanged. -/
@[simp]
theorem PolygonalLink.boundary_rotateComponent {m : ℕ} (L : PolygonalLink R P m) (i₀ j : Fin m) :
    ((L.rotateComponent i₀).component j).toPolygon.boundary R =
      (L.component j).toPolygon.boundary R := by
  by_cases hj : j = i₀
  · subst hj
    rw [component_rotateComponent_self, SimplePolygon.rotate_toPolygon]
    exact Polygon.boundary_rotate (L.component j).toPolygon
  · rw [component_rotateComponent_of_ne L hj]

/-- Rotating component `i₀` preserves the geometric support of the polygonal link. -/
@[simp]
theorem PolygonalLink.support_rotateComponent {m : ℕ} (L : PolygonalLink R P m) (i₀ : Fin m) :
    (L.rotateComponent i₀).support = L.support := by
  simp [PolygonalLink.support_def]

/-- Permuting the component labels of an `m`-component polygonal link by `e : Equiv.Perm (Fin m)`
preserves pairwise disjointness and geometric support. -/
def PolygonalLink.permuteComponents {m : ℕ} (L : PolygonalLink R P m)
    (e : Equiv.Perm (Fin m)) : PolygonalLink R P m where
  component j := L.component (e.symm j)
  pairwiseDisjoint_boundary _i _j hij :=
    L.pairwiseDisjoint_boundary (e.symm.injective.ne hij)

/-- Component evaluation of `PolygonalLink.permuteComponents`. -/
@[simp]
theorem PolygonalLink.component_permuteComponents {m : ℕ} (L : PolygonalLink R P m)
    (e : Equiv.Perm (Fin m)) (j : Fin m) :
    (L.permuteComponents e).component j = L.component (e.symm j) :=
  (rfl)

/-- Permuting components by the identity permutation leaves a polygonal link unchanged. -/
@[simp]
theorem PolygonalLink.permuteComponents_refl {m : ℕ} (L : PolygonalLink R P m) :
    L.permuteComponents (Equiv.refl (Fin m)) = L := by
  ext j
  rfl

/-- Composition law for component permutations on a polygonal link. -/
@[simp]
theorem PolygonalLink.permuteComponents_trans {m : ℕ} (L : PolygonalLink R P m)
    (e₁ e₂ : Equiv.Perm (Fin m)) :
    (L.permuteComponents e₁).permuteComponents e₂ = L.permuteComponents (e₁.trans e₂) := by
  ext j
  rfl

/-- Permuting the components of a polygonal link preserves its geometric support. -/
@[simp]
theorem PolygonalLink.support_permuteComponents {m : ℕ} (L : PolygonalLink R P m)
    (e : Equiv.Perm (Fin m)) :
    (L.permuteComponents e).support = L.support := by
  ext x
  simp only [PolygonalLink.mem_support_iff]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨e.symm j, hj⟩, fun ⟨k, hk⟩ ↦
    ⟨e k, by rw [PolygonalLink.component_permuteComponents, Equiv.symm_apply_apply]; exact hk⟩⟩

end PolygonalLink

section Reverse

variable {R P : Type*} {V : Type*}
variable [Ring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommGroup V] [Module R V] [AddTorsor V P]

/-- Reverse the cyclic vertex ordering of a simple polygon, keeping its underlying geometric
curve while reversing traversal direction. -/
@[expose] def reverseSimplePolygon (p : SimplePolygon R P) : SimplePolygon R P where
  numVertices := p.numVertices
  toPolygon := p.toPolygon.reverse
  isSimple := p.isSimple.reverse

/-- Reversing a simple polygon preserves its number of vertices. -/
@[simp]
theorem reverseSimplePolygon_numVertices (p : SimplePolygon R P) :
    (reverseSimplePolygon p).numVertices = p.numVertices :=
  (rfl)

/-- Reversing a simple polygon reverses its underlying polygon. -/
@[simp]
theorem reverseSimplePolygon_toPolygon (p : SimplePolygon R P) :
    (reverseSimplePolygon p).toPolygon = p.toPolygon.reverse :=
  (rfl)

/-- Reverse the orientation (cyclic vertex ordering) of component `i₀` of a polygonal link. -/
def PolygonalLink.reverseComponent {m : ℕ} (L : PolygonalLink R P m) (i₀ : Fin m) :
    PolygonalLink R P m where
  component j := if j = i₀ then reverseSimplePolygon (L.component i₀) else L.component j
  pairwiseDisjoint_boundary := by
    intro i j hij
    have hrev : (reverseSimplePolygon (L.component i₀)).toPolygon.boundary R =
        (L.component i₀).toPolygon.boundary R :=
      Polygon.boundary_reverse (L.component i₀).toPolygon
    dsimp only [Function.onFun]
    rw [boundary_ite_component L i₀ i _ hrev, boundary_ite_component L i₀ j _ hrev]
    exact L.pairwiseDisjoint_boundary hij

/-- Component `i₀` after reversing component `i₀` is `reverseSimplePolygon (L.component i₀)`. -/
@[simp]
theorem PolygonalLink.component_reverseComponent_self {m : ℕ} (L : PolygonalLink R P m)
    (i₀ : Fin m) :
    (L.reverseComponent i₀).component i₀ = reverseSimplePolygon (L.component i₀) := by
  dsimp only [PolygonalLink.reverseComponent]
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- Components `j ≠ i₀` are untouched by `reverseComponent`. -/
@[simp]
theorem PolygonalLink.component_reverseComponent_of_ne {m : ℕ} (L : PolygonalLink R P m)
    {i₀ j : Fin m} (hj : j ≠ i₀) :
    (L.reverseComponent i₀).component j = L.component j :=
  ite_eq_right fun h ↦ absurd h hj

/-- Reversing the orientation of component `i₀` leaves the geometric boundary of every component
unchanged. -/
@[simp]
theorem PolygonalLink.boundary_reverseComponent {m : ℕ} (L : PolygonalLink R P m) (i₀ j : Fin m) :
    ((L.reverseComponent i₀).component j).toPolygon.boundary R =
      (L.component j).toPolygon.boundary R := by
  by_cases hj : j = i₀
  · subst hj
    rw [component_reverseComponent_self, reverseSimplePolygon_toPolygon]
    exact Polygon.boundary_reverse (R := R) (L.component j).toPolygon
  · rw [component_reverseComponent_of_ne L hj]

/-- Reversing component `i₀` preserves the geometric support of the polygonal link. -/
@[simp]
theorem PolygonalLink.support_reverseComponent {m : ℕ} (L : PolygonalLink R P m) (i₀ : Fin m) :
    (L.reverseComponent i₀).support = L.support := by
  simp [PolygonalLink.support_def]

end Reverse

section Real

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- Reversing the orientation of component `i₀` traverses its boundary parametrization backwards. -/
theorem PolygonalLink.boundaryParam_reverseComponent {m : ℕ} (L : PolygonalLink ℝ P m) (i₀ : Fin m)
    (t : ℝ) :
    ((L.reverseComponent i₀).component i₀).toPolygon.boundaryParam t =
      (L.component i₀).toPolygon.boundaryParam (-t) := by
  rw [component_reverseComponent_self, reverseSimplePolygon_toPolygon]
  exact Polygon.boundaryParam_reverse (L.component i₀).toPolygon t

end Real

end KnotTheory
