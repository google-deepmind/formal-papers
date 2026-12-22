module

public import PaperLib.Combinatorics.PolygonalComplex.Homotopy

/-!
# Face Boundary Vertex and Prefix Path Evaluation API

Evaluation and unfolding lemmas for `TauCeti.PolygonalComplex.faceVertex`,
`TauCeti.PolygonalComplex.facePrefix`, and `TauCeti.PolygonalComplex.faceBoundary`.

## Main declarations

- `TauCeti.PolygonalComplex.faceVertex_of_lt`: evaluation of `faceVertex f k` for `k < C.sides f`.
- `TauCeti.PolygonalComplex.faceVertex_of_le`: evaluation of `faceVertex f k` for `C.sides f ≤ k`.
- `TauCeti.PolygonalComplex.faceVertex_zero`: identity `C.faceVertex f 0 = C.faceBase f`.
- `TauCeti.PolygonalComplex.faceVertex_sides`: identity `C.faceVertex f (C.sides f) = C.faceBase f`.
- `TauCeti.PolygonalComplex.facePrefix_zero`: evaluation of `facePrefix f 0`.
- `TauCeti.PolygonalComplex.facePrefix_succ`: inductive step equation for `facePrefix f (k + 1)`.
- `TauCeti.PolygonalComplex.faceBoundary_def`: definitional unfolding of `faceBoundary`.

## References

* Natalia S. Dergacheva, Anton A. Klyachko, *Forester's lattices and small non-Leighton
  complexes*, arXiv:2407.06680 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u v w

namespace TauCeti.PolygonalComplex

variable (C : PolygonalComplex.{u, v, w})

/-- Evaluation of `faceVertex f k` for `k < C.sides f`. -/
theorem faceVertex_of_lt (f : C.Face) {k : ℕ} (hk : k < C.sides f) :
    C.faceVertex f k = C.graph.src (C.side f ⟨k, hk⟩) :=
  dite_eq_left hk

/-- Evaluation of `faceVertex f k` for `C.sides f ≤ k`. -/
theorem faceVertex_of_le (f : C.Face) {k : ℕ} (hk : C.sides f ≤ k) :
    C.faceVertex f k = C.faceBase f :=
  dite_eq_right (Nat.not_lt.mpr hk)

/-- The `0`-th boundary vertex of face `f` equals `C.faceBase f`. -/
theorem faceVertex_zero (f : C.Face) : C.faceVertex f 0 = C.faceBase f :=
  (C.faceVertex_of_lt f (C.sides_pos f)).trans (C.faceBase_def f).symm

/-- The final boundary vertex at step `C.sides f` of face `f` equals `C.faceBase f`. -/
theorem faceVertex_sides (f : C.Face) : C.faceVertex f (C.sides f) = C.faceBase f :=
  C.faceVertex_of_le f le_rfl

/-- Evaluation of `facePrefix f 0`. -/
theorem facePrefix_zero (f : C.Face) (hk : 0 ≤ C.sides f) :
    C.facePrefix f 0 hk = .nil := rfl

/-- Step equation for `facePrefix f (k + 1)`. -/
theorem facePrefix_succ (f : C.Face) (k : ℕ) (hk : k + 1 ≤ C.sides f) :
    C.facePrefix f (k + 1) hk =
      (C.facePrefix f k (Nat.le_of_succ_le hk)).cons
        ⟨C.side f ⟨k, hk⟩, by rw [C.faceVertex_of_lt f hk], C.faceVertex_tgt f hk⟩ := rfl

/-- Definitional unfolding of `faceBoundary`. -/
theorem faceBoundary_def (f : C.Face) :
    C.faceBoundary f =
      (C.facePrefix f (C.sides f) le_rfl).cast
        (C.faceVertex_zero f) (C.faceVertex_sides f) := rfl

end TauCeti.PolygonalComplex
