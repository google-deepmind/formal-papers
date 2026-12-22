module

public import PaperLib.Topology.SurfaceMappingClass.CommPolygon
public import Mathlib.Basic.Finite.Defs

/-!
# Polygonal Cellular Decomposition Interface for Closed Surfaces

Defines the shared (under standard Lean axioms) interface `TopologicalSpace.CellularSurfaceComplex
S`
representing a
finite polygonal cellular decomposition of a closed topological surface `S` by Euclidean regular
polygons (`regularPolygon (sides f)` with `3 ≤ sides f`) glued pairwise along boundary sides
(with either orientation-reversing or orientation-preserving side identifications `sideSign`).

This lightweight interface decouples the topological construction of a cellular polygonal
decomposition from a finite embedded surface graph (`CubicSurfaceGraph.lean`) from the homological
orientation and combinatorial surface classification (`SurfaceClassification.lean`).
-/

@[expose] public section

noncomputable section

open Set unitInterval

namespace TopologicalSpace

/-- Parameter `s : I` oriented according to `sign : Bool`: `s` when `sign = true`
(orientation-preserving side gluing) and `unitInterval.symm s` when `sign = false`
(orientation-reversing side gluing). -/
def orientParam (sign : Bool) (s : I) : I :=
  if sign then s else unitInterval.symm s

@[simp]
theorem orientParam_false (s : I) : orientParam false s = unitInterval.symm s := rfl

@[simp]
theorem orientParam_true (s : I) : orientParam true s = s := rfl

@[simp]
theorem orientParam_orientParam (sign : Bool) (s : I) :
    orientParam sign (orientParam sign s) = s := by
  cases sign <;> simp [orientParam]

/-- Elementary side-gluing step between polygonal faces indexed by `face` with `sides f ≥ 3`,
side-pairing involution `opp`, and per-dart orientation flag `sideSign`. -/
def cellularSideRel {face : Type} (sides : face → ℕ) (hsides : ∀ f, 3 ≤ sides f)
    (opp : Equiv.Perm (Σ f : face, Fin (sides f)))
    (sideSign : (Σ f : face, Fin (sides f)) → Bool)
    (p q : Σ f : face, regularPolygon (sides f)) : Prop :=
  ∃ (d : Σ f : face, Fin (sides f)) (s : I),
    have _ : NeZero (sides d.1) := ⟨by have := hsides d.1; omega⟩
    have _ : NeZero (sides (opp d).1) := ⟨by have := hsides (opp d).1; omega⟩
    p.1 = d.1 ∧ p.2.val = regularPolyParam (sides d.1) d.2 s ∧
    q.1 = (opp d).1 ∧
    q.2.val = regularPolyParam (sides (opp d).1) (opp d).2 (orientParam (sideSign d) s)

theorem cellularSideRel_symm {face : Type} {sides : face → ℕ} {hsides : ∀ f, 3 ≤ sides f}
    {opp : Equiv.Perm (Σ f : face, Fin (sides f))}
    {sideSign : (Σ f : face, Fin (sides f)) → Bool}
    (hopp : Function.Involutive opp) (hsign : ∀ d, sideSign (opp d) = sideSign d)
    {p q : Σ f : face, regularPolygon (sides f)}
    (h : cellularSideRel sides hsides opp sideSign p q) :
    cellularSideRel sides hsides opp sideSign q p := by
  rcases h with ⟨d, s, hp1, hp2, hq1, hq2⟩
  refine ⟨opp d, orientParam (sideSign d) s, hq1, hq2, ?_, ?_⟩
  · simpa [hopp d] using hp1
  · have h2 : orientParam (sideSign (opp d)) (orientParam (sideSign d) s) = s := by
      rw [hsign d, orientParam_orientParam]
    rw [h2]
    have hEq : ∀ (d₁ d₂ : Σ f : face, Fin (sides f)) (hd : d₁ = d₂),
        @regularPolyParam (sides d₁.1) ⟨by have := hsides d₁.1; omega⟩ d₁.2 s =
        @regularPolyParam (sides d₂.1) ⟨by have := hsides d₂.1; omega⟩ d₂.2 s := by
      rintro d₁ _ rfl; rfl
    exact hp2.trans (hEq d (opp (opp d)) (hopp d).symm)

/-- A finite polygonal cellular decomposition of a closed topological surface `S`: finitely many
regular Euclidean `sides f`-gons (`sides f ≥ 3`) mapped continuously onto `S` so that two points
have the same image in `S` if and only if they are identified by the equivalence relation generated
by the fixed-point-free involutive side pairing `opp` (with orientation signs `sideSign`). -/
structure CellularSurfaceComplex (S : Type) [TopologicalSpace S] where
  /-- Index type of polygonal 2-cells (faces). -/
  face : Type
  /-- Finiteness of the set of faces. -/
  finite_face : Finite face
  /-- Nonemptiness of the set of faces. -/
  nonempty_face : Nonempty face
  /-- Number of sides of each polygonal face. -/
  sides : face → ℕ
  /-- Every polygonal face has at least three sides. -/
  sides_ge : ∀ f, 3 ≤ sides f
  /-- Fixed-point-free involutive side-pairing permutation on directed sides (darts). -/
  opp : Equiv.Perm (Σ f : face, Fin (sides f))
  /-- Involution property of the side-pairing permutation `opp`. -/
  opp_invol : Function.Involutive opp
  /-- No side is paired with itself. -/
  opp_ne : ∀ d, opp d ≠ d
  /-- Orientation sign (`true` for orientation-reversing, `false` for orientation-preserving). -/
  sideSign : (Σ f : face, Fin (sides f)) → Bool
  /-- Symmetry of the orientation sign across paired sides. -/
  sideSign_opp : ∀ d, sideSign (opp d) = sideSign d
  /-- Continuous characteristic map from each regular Euclidean polygon into `S`. -/
  map : ∀ f : face, regularPolygon (sides f) → S
  /-- Continuity of each face characteristic map. -/
  map_continuous : ∀ f : face, Continuous (map f)
  /-- Surjectivity of the combined face characteristic maps onto `S`. -/
  map_surjective : ∀ x : S, ∃ (f : face) (z : regularPolygon (sides f)), map f z = x
  /-- Exact fiber identification criterion via the equivalence relation generated by side gluing. -/
  map_eq_iff : ∀ p q : (Σ f : face, regularPolygon (sides f)),
    map p.1 p.2 = map q.1 q.2 ↔
      Relation.EqvGen (cellularSideRel sides sides_ge opp sideSign) p q

namespace CellularSurfaceComplex

variable {S : Type} [TopologicalSpace S]

theorem side_glue (C : CellularSurfaceComplex S) (d : Σ f : C.face, Fin (C.sides f)) (s : I) :
    have _ : NeZero (C.sides d.1) := ⟨by have := C.sides_ge d.1; omega⟩
    have _ : NeZero (C.sides (C.opp d).1) := ⟨by have := C.sides_ge (C.opp d).1; omega⟩
    C.map d.1 ⟨regularPolyParam (C.sides d.1) d.2 s,
      regularPolyParam_mem_regularPolygon (C.sides d.1) d.2 s⟩ =
    C.map (C.opp d).1 ⟨regularPolyParam (C.sides (C.opp d).1) (C.opp d).2
        (orientParam (C.sideSign d) s),
      regularPolyParam_mem_regularPolygon (C.sides (C.opp d).1) (C.opp d).2
        (orientParam (C.sideSign d) s)⟩ := by
  have _ : NeZero (C.sides d.1) := ⟨by have := C.sides_ge d.1; omega⟩
  have _ : NeZero (C.sides (C.opp d).1) := ⟨by have := C.sides_ge (C.opp d).1; omega⟩
  exact (C.map_eq_iff
    ⟨d.1, ⟨regularPolyParam (C.sides d.1) d.2 s,
      regularPolyParam_mem_regularPolygon _ _ _⟩⟩
    ⟨(C.opp d).1, ⟨regularPolyParam (C.sides (C.opp d).1) (C.opp d).2
        (orientParam (C.sideSign d) s),
      regularPolyParam_mem_regularPolygon _ _ _⟩⟩).mpr
    (Relation.EqvGen.rel _ _ ⟨d, s, rfl, rfl, rfl, rfl⟩)

end CellularSurfaceComplex

end TopologicalSpace
