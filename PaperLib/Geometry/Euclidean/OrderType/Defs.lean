/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Topology.Dimension.GeneralPosition
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.LinearAlgebra.AffineSpace.Matrix
import Mathlib.Tactic.Positivity

/-!
# Euclidean Orientation Determinants, Order-Type Homogeneity, and Moment-Curve Configurations

This module develops the standard Lean axioms of orientation determinants, general-position finite
sets, order-type homogeneous sequences and finite sets, and cyclic moment-curve configurations on
`EuclideanSpace ℝ (Fin d)`:

1. **Orientation matrices, determinants, and affine transformations**:
   `PaperLib.EuclideanSpace.orientationMatrix`, `PaperLib.EuclideanSpace.orientationDet`,
   permutation antisymmetry, the $d \times d$ difference-matrix identity
   `PaperLib.EuclideanSpace.orientationDet_eq_det_sub`, equivalence with affine independence
   `PaperLib.EuclideanSpace.orientationDet_ne_zero_iff_affineIndependent`, and determinant scaling
   under linear maps and affine equivalences
   (`PaperLib.EuclideanSpace.orientationDet_add_linearMap`,
   `PaperLib.EuclideanSpace.orientationDet_comp_affineEquiv`).
2. **General-position finite point sets**:
   `PaperLib.EuclideanSpace.IsInGeneralPositionSet`, characterization via orientation determinants
   `PaperLib.EuclideanSpace.inGeneralPosition_iff_orientationDet_ne_zero`, enumeration equivalence
   `PaperLib.EuclideanSpace.isInGeneralPositionSet_iff_inGeneralPosition`, and affine-equivalence
   invariance `PaperLib.EuclideanSpace.isInGeneralPositionSet_map_affineEquiv_iff`.
3. **Order-type homogeneous sequences and finite sets**:
   `PaperLib.EuclideanSpace.IsPositivelyOriented`, `PaperLib.EuclideanSpace.IsNegativelyOriented`,
   `PaperLib.EuclideanSpace.IsOrderTypeHomogeneous`,
   `PaperLib.EuclideanSpace.IsOrderTypeHomogeneousSet`, subset heredity, affine-equivalence
   invariance, and dimension-$1$ universality.
4. **Moment-curve realizations and collinear obstructions**:
   Vandermonde evaluation along `EuclideanSpace.momentCurve`,
   `PaperLib.EuclideanSpace.momentCurveFinset`, `PaperLib.EuclideanSpace.cyclicPolytope`,
   coordinate reflection `PaperLib.EuclideanSpace.reflectCoordZero`, and collinear diagonal
   counterexamples `PaperLib.EuclideanSpace.diagonalFinset` in dimension $d \ge 2$.

## Main declarations

* `PaperLib.EuclideanSpace.orientationMatrix`, `PaperLib.EuclideanSpace.orientationDet`,
  `PaperLib.EuclideanSpace.orientationDet_eq_det_sub`,
  `PaperLib.EuclideanSpace.orientationDet_ne_zero_iff_affineIndependent`,
  `PaperLib.EuclideanSpace.orientationDet_add_linearMap`,
  `PaperLib.EuclideanSpace.orientationDet_comp_affineEquiv`
* `PaperLib.EuclideanSpace.IsInGeneralPositionSet`,
  `PaperLib.EuclideanSpace.inGeneralPosition_iff_orientationDet_ne_zero`,
  `PaperLib.EuclideanSpace.isInGeneralPositionSet_iff_inGeneralPosition`,
  `PaperLib.EuclideanSpace.isInGeneralPositionSet_map_affineEquiv_iff`
* `PaperLib.EuclideanSpace.IsPositivelyOriented`, `PaperLib.EuclideanSpace.IsNegativelyOriented`,
  `PaperLib.EuclideanSpace.IsOrderTypeHomogeneous`,
  `PaperLib.EuclideanSpace.IsOrderTypeHomogeneousSet`,
  `PaperLib.EuclideanSpace.isOrderTypeHomogeneousSet_map_affineEquiv_iff`
* `PaperLib.EuclideanSpace.momentCurveFinset`, `PaperLib.EuclideanSpace.cyclicPolytope`,
  `PaperLib.EuclideanSpace.orientationMatrix_momentCurve`,
  `PaperLib.EuclideanSpace.orientationDet_momentCurve`,
  `PaperLib.EuclideanSpace.momentCurve_isOrderTypeHomogeneous`,
  `PaperLib.EuclideanSpace.reflectCoordZero`, `PaperLib.EuclideanSpace.diagonalFinset`,
  `PaperLib.EuclideanSpace.not_isOrderTypeHomogeneousSet_diagonalFinset`
-/

public section

namespace PaperLib.EuclideanSpace

open Finset Matrix

section OrientationDeterminant

variable {d n : ℕ}

/-- The `(d + 1) × (d + 1)` orientation matrix of a `(d + 1)`-tuple of points
`p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)`. Row `i` has `1` in column `0` and coordinate `p i j`
in column `j.succ`. -/
@[expose] def orientationMatrix (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.cases 1 (fun k ↦ p i k) j

/-- Definitional unfolding of `PaperLib.EuclideanSpace.orientationMatrix`. -/
lemma orientationMatrix_def (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    orientationMatrix p = Matrix.of fun i j ↦ Fin.cases 1 (fun k ↦ p i k) j :=
  rfl

/-- Column `0` of `PaperLib.EuclideanSpace.orientationMatrix p` has entry `1` in every row. -/
@[simp, grind =]
lemma orientationMatrix_apply_zero (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (d + 1)) :
    orientationMatrix p i 0 = 1 :=
  rfl

/-- Column `j.succ` of `PaperLib.EuclideanSpace.orientationMatrix p` in row `i` is `p i j`. -/
@[simp, grind =]
lemma orientationMatrix_apply_succ (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (d + 1))
    (j : Fin d) :
    orientationMatrix p i j.succ = p i j :=
  rfl

/-- Reindexing `p` reindexes the rows of `PaperLib.EuclideanSpace.orientationMatrix p`. -/
lemma orientationMatrix_comp (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (f : Fin (d + 1) → Fin (d + 1)) :
    orientationMatrix (p ∘ f) = (orientationMatrix p).submatrix f id :=
  rfl

/-- The orientation determinant $\Delta(p_0, \dots, p_d)$ of a `(d + 1)`-tuple in
`EuclideanSpace ℝ (Fin d)`, defined as the determinant of
`PaperLib.EuclideanSpace.orientationMatrix p`. -/
@[expose] def orientationDet (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (orientationMatrix p).det

/-- Definitional unfolding of `PaperLib.EuclideanSpace.orientationDet`. -/
lemma orientationDet_def (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    orientationDet p = (orientationMatrix p).det :=
  rfl

/-- Permuting `p` by `σ : Equiv.Perm (Fin (d + 1))` multiplies `orientationDet p` by the sign of
`σ`. -/
theorem orientationDet_comp_perm (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (σ : Equiv.Perm (Fin (d + 1))) :
    orientationDet (p ∘ σ) = Equiv.Perm.sign σ * orientationDet p := by
  simpa [orientationDet_def, orientationMatrix_comp] using
    Matrix.det_permute σ (orientationMatrix p)

/-- If `p i = p j` for distinct indices `i ≠ j`, then `orientationDet p = 0`. -/
theorem orientationDet_eq_zero_of_eq {p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    {i j : Fin (d + 1)} (hij : i ≠ j) (hp : p i = p j) :
    orientationDet p = 0 := by
  rw [orientationDet_def]
  apply Matrix.det_zero_of_row_eq hij
  ext k
  refine Fin.cases rfl (fun k' ↦ ?_) k
  simp [hp]

private def orientationSubMatrix (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun k ↦ p 0 k) j)
      (fun i' ↦ Fin.cases 0 (fun j' ↦ p i'.succ j' - p 0 j') j) i

private lemma det_orientationMatrix_eq_det_orientationSubMatrix
    (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    (orientationMatrix p).det = (orientationSubMatrix p).det := by
  refine Matrix.det_eq_of_forall_row_eq_smul_add_const (Fin.cases 0 (fun _ ↦ (1 : ℝ))) 0 rfl ?_
  intro i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · simp [orientationMatrix, orientationSubMatrix]
  · refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
      simp [orientationMatrix, orientationSubMatrix]

/-- Difference-matrix reduction: `orientationDet p` equals the `d × d` determinant of the row
difference vectors `p i.succ - p 0`. -/
theorem orientationDet_eq_det_sub (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    orientationDet p = (Matrix.of fun i j : Fin d ↦ p i.succ j - p 0 j).det := by
  rw [orientationDet_def, det_orientationMatrix_eq_det_orientationSubMatrix,
    Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have h0 : (orientationSubMatrix p).submatrix (Fin.succAbove 0) Fin.succ =
      Matrix.of fun i j : Fin d ↦ p i.succ j - p 0 j := by
    ext i j
    simp [orientationSubMatrix]
  have hrest : ∑ i : Fin d, (-1 : ℝ) ^ (i.succ : ℕ) * orientationSubMatrix p i.succ 0 *
      ((orientationSubMatrix p).submatrix i.succ.succAbove Fin.succ).det = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [orientationSubMatrix]
  rw [h0, hrest, add_zero]
  simp [orientationSubMatrix]

/-- In degenerate dimension `d = 0`, every `1`-tuple has orientation determinant `1`. -/
@[simp, grind =]
lemma orientationDet_fin_zero (p : Fin 1 → EuclideanSpace ℝ (Fin 0)) :
    orientationDet p = 1 := by
  rw [orientationDet_eq_det_sub]
  simp

/-- In dimension `d = 1`, `orientationDet p = p 1 0 - p 0 0`. -/
theorem orientationDet_fin_one (p : Fin 2 → EuclideanSpace ℝ (Fin 1)) :
    orientationDet p = p 1 0 - p 0 0 := by
  rw [orientationDet_eq_det_sub, Matrix.det_fin_one]
  rfl

/-- A `(d + 1)`-tuple `p` in `EuclideanSpace ℝ (Fin d)` has nonzero orientation determinant if and
only if it is affinely independent over `ℝ`. -/
theorem orientationDet_ne_zero_iff_affineIndependent
    {p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} :
    orientationDet p ≠ 0 ↔ AffineIndependent ℝ p := by
  let e := (EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv
  rw [orientationDet_eq_det_sub, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_row_iff_isUnit, ← e.toAffineEquiv.affineIndependent_iff,
    affineIndependent_iff_linearIndependent_vsub ℝ (e.toAffineEquiv ∘ p) 0,
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin (d + 1)))]
  rfl

/-- Applying a translation `v₀` and a linear endomorphism `L` scales `orientationDet` by
`LinearMap.det L`. -/
theorem orientationDet_add_linearMap (v₀ : EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    orientationDet (fun i ↦ v₀ + L (p i)) = LinearMap.det L * orientationDet p := by
  let B : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let A : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix B B L
  have hB : ∀ (w : EuclideanSpace ℝ (Fin d)) (j : Fin d), B.repr w j = w j :=
    fun w j ↦ by simp [B]
  have hmul : (Matrix.of fun i j : Fin d ↦ (v₀ + L (p i.succ)) j - (v₀ + L (p 0)) j) =
      (Matrix.of fun i k : Fin d ↦ p i.succ k - p 0 k) * Aᵀ := by
    ext i j
    have hdiff : (v₀ + L (p i.succ)) j - (v₀ + L (p 0)) j = (L (p i.succ - p 0)) j := by
      simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    have hrepr : (L (p i.succ - p 0)) j = (A.mulVec (B.repr (p i.succ - p 0))) j := by
      rw [← hB (L _), ← LinearMap.toMatrix_mulVec_repr B B L]
    rw [Matrix.of_apply, hdiff, hrepr, Matrix.mulVec, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [hB, mul_comm]
  rw [orientationDet_eq_det_sub, orientationDet_eq_det_sub, hmul, Matrix.det_mul,
    Matrix.det_transpose, mul_comm, LinearMap.det_toMatrix B L]

/-- Composing `p` with an affine equivalence `T` scales `orientationDet p` by the determinant of
the linear part `T.linear`. -/
theorem orientationDet_comp_affineEquiv
    (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    orientationDet (T ∘ p) = LinearMap.det T.linear.toLinearMap * orientationDet p := by
  have hT : (T ∘ p) = fun i ↦ T 0 + T.linear.toLinearMap (p i) := by
    ext i j
    have hmap : T (p i) = T.linear (p i -ᵥ 0) +ᵥ T 0 := by
      simpa using T.toAffineMap.map_vadd (0 : EuclideanSpace ℝ (Fin d)) (p i -ᵥ 0)
    rw [Function.comp_apply, hmap]
    simp [add_comm]
  rw [hT, orientationDet_add_linearMap]

end OrientationDeterminant


section GeneralPositionSet

variable {d m n : ℕ}

/-- Every strictly increasing `(d + 1)`-tuple of a sequence in general position in
`EuclideanSpace ℝ (Fin d)` has nonzero orientation determinant. -/
theorem InGeneralPosition.orientationDet_ne_zero {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : EuclideanSpace.InGeneralPosition x) (f : Fin (d + 1) ↪o Fin n) :
    orientationDet (x ∘ f) ≠ 0 := by
  rw [orientationDet_ne_zero_iff_affineIndependent]
  exact (hx.comp_injective f.injective).affineIndependent_of_card_le (by simp)

/-- For `n ≥ d + 1`, a sequence `x : Fin n → EuclideanSpace ℝ (Fin d)` is in general position if
and only if every strictly increasing `(d + 1)`-tuple has nonzero orientation determinant. -/
theorem inGeneralPosition_iff_orientationDet_ne_zero {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hn : d + 1 ≤ n) :
    EuclideanSpace.InGeneralPosition x ↔
      ∀ f : Fin (d + 1) ↪o Fin n, orientationDet (x ∘ f) ≠ 0 := by
  refine ⟨fun hx f ↦ InGeneralPosition.orientationDet_ne_zero hx f,
    fun h ↦ EuclideanSpace.inGeneralPosition_iff.mpr fun s hs ↦ ?_⟩
  obtain ⟨t, hst, -, ht⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ s) hs (by simpa using hn)
  let f : Fin (d + 1) ↪o Fin n := t.orderEmbOfFin ht
  have haf : AffineIndependent ℝ (x ∘ f) :=
    orientationDet_ne_zero_iff_affineIndependent.mp (h f)
  let iso := t.orderIsoOfFin ht
  let g : s ↪ Fin (d + 1) :=
    ⟨fun i ↦ iso.symm ⟨i.val, hst i.property⟩, fun i j hij ↦ by
      have h1 := congr_arg iso hij
      simpa using h1⟩
  have hcomp : (x ∘ f) ∘ g = fun i : s ↦ x i.val := by
    ext i k
    change x (f (iso.symm ⟨i.val, hst i.property⟩)) k = x i.val k
    have hiso : f (iso.symm ⟨i.val, hst i.property⟩) = i.val := by
      change (iso (iso.symm ⟨i.val, hst i.property⟩)).val = i.val
      simp
    rw [hiso]
  simpa [hcomp] using haf.comp_embedding g

/-- A finite point set `X : Finset (EuclideanSpace ℝ (Fin d))` is in general position if its
inclusion family `(↑) : X → EuclideanSpace ℝ (Fin d)` is in general position. -/
@[expose] def IsInGeneralPositionSet (X : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  EuclideanSpace.InGeneralPosition ((↑) : X → EuclideanSpace ℝ (Fin d))

/-- Definitional unfolding of `PaperLib.EuclideanSpace.IsInGeneralPositionSet`. -/
lemma isInGeneralPositionSet_def (X : Finset (EuclideanSpace ℝ (Fin d))) :
    IsInGeneralPositionSet X =
      EuclideanSpace.InGeneralPosition ((↑) : X → EuclideanSpace ℝ (Fin d)) :=
  rfl

/-- Subset characterization of `PaperLib.EuclideanSpace.IsInGeneralPositionSet`: every subset
`s ⊆ X` of cardinality at most `d + 1` is affinely independent over `ℝ`. -/
@[grind =]
theorem isInGeneralPositionSet_iff {X : Finset (EuclideanSpace ℝ (Fin d))} :
    IsInGeneralPositionSet X ↔
      ∀ s : Finset (EuclideanSpace ℝ (Fin d)), s ⊆ X → s.card ≤ d + 1 →
        AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin d)) := by
  rw [isInGeneralPositionSet_def, EuclideanSpace.inGeneralPosition_iff]
  constructor
  · intro h s hsX hscard
    let t : Finset X := s.attach.map
      ⟨fun p ↦ ⟨p.val, hsX p.property⟩, fun p q hpq ↦ Subtype.ext (Subtype.mk.inj hpq)⟩
    have htcard : t.card ≤ d + 1 := by simpa [t] using hscard
    let emb : s ↪ t :=
      ⟨fun p ↦ ⟨⟨p.val, hsX p.property⟩, Finset.mem_map.mpr ⟨p, Finset.mem_attach _ _, rfl⟩⟩,
        fun p q hpq ↦ Subtype.ext (Subtype.mk.inj (Subtype.mk.inj hpq))⟩
    have hcomp : (fun i : t ↦ (i.val : EuclideanSpace ℝ (Fin d))) ∘ emb = Subtype.val := rfl
    simpa only [hcomp] using (h t htcard).comp_embedding emb
  · intro h t htcard
    let s : Finset (EuclideanSpace ℝ (Fin d)) := t.map ⟨Subtype.val, Subtype.val_injective⟩
    have hsX : s ⊆ X := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨p, -, rfl⟩
      exact p.property
    have hscard : s.card ≤ d + 1 := by simpa [s] using htcard
    let emb : t ↪ s :=
      ⟨fun p ↦ ⟨p.val.val, Finset.mem_map.mpr ⟨p.val, p.property, rfl⟩⟩,
        fun p q hpq ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj hpq))⟩
    have hcomp : Subtype.val ∘ emb = fun i : t ↦ (i.val : EuclideanSpace ℝ (Fin d)) := rfl
    simpa only [hcomp] using (h s hsX hscard).comp_embedding emb

/-- Any subset of a general-position finite set is in general position. -/
theorem IsInGeneralPositionSet.subset {X Y : Finset (EuclideanSpace ℝ (Fin d))}
    (hY : IsInGeneralPositionSet Y) (hXY : X ⊆ Y) :
    IsInGeneralPositionSet X :=
  isInGeneralPositionSet_iff.mpr fun s hs ↦ isInGeneralPositionSet_iff.mp hY s (hs.trans hXY)

/-- A finite set `X` is in general position if and only if its enumeration by any equivalence
`e : Fin X.card ≃ X` is in general position. -/
theorem isInGeneralPositionSet_iff_inGeneralPosition (X : Finset (EuclideanSpace ℝ (Fin d)))
    (e : Fin X.card ≃ X) :
    IsInGeneralPositionSet X ↔
      EuclideanSpace.InGeneralPosition (fun i ↦ (e i : EuclideanSpace ℝ (Fin d))) := by
  rw [isInGeneralPositionSet_def]
  exact (EuclideanSpace.inGeneralPosition_comp_equiv_iff e).symm

/-- General position of finite sets in `EuclideanSpace ℝ (Fin d)` is invariant under any affine
equivalence `T`. -/
theorem isInGeneralPositionSet_map_affineEquiv_iff
    (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (X : Finset (EuclideanSpace ℝ (Fin d))) :
    IsInGeneralPositionSet (X.map T.toEquiv.toEmbedding) ↔ IsInGeneralPositionSet X := by
  simp only [isInGeneralPositionSet_iff]
  constructor
  · intro h s hsX hscard
    let s' := s.map T.toEquiv.toEmbedding
    have hs' : s' ⊆ X.map T.toEquiv.toEmbedding := Finset.map_subset_map.mpr hsX
    have hcard' : s'.card ≤ d + 1 := by simpa [s'] using hscard
    have haf := h s' hs' hcard'
    let emb : s ↪ s' :=
      ⟨fun p ↦ ⟨T p.val, Finset.mem_map.mpr ⟨p.val, p.property, rfl⟩⟩,
        fun p q hpq ↦ Subtype.ext (T.injective (Subtype.mk.inj hpq))⟩
    have hcomp : ((↑) : s' → EuclideanSpace ℝ (Fin d)) ∘ emb = T ∘ ((↑) : s → _) := rfl
    have haf' := haf.comp_embedding emb
    rwa [hcomp, T.affineIndependent_iff] at haf'
  · intro h s' hs' hcard'
    let s := s'.map T.symm.toEquiv.toEmbedding
    have hsX : s ⊆ X := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      rcases Finset.mem_map.mp (hs' hy) with ⟨z, hzX, hTz⟩
      change T.symm y ∈ X
      rw [← hTz]
      simpa using hzX
    have hscard : s.card ≤ d + 1 := by simpa [s] using hcard'
    have haf := T.affineIndependent_iff.mpr (h s hsX hscard)
    let emb : s' ↪ s :=
      ⟨fun p ↦ ⟨T.symm p.val, Finset.mem_map.mpr ⟨p.val, p.property, rfl⟩⟩,
        fun p q hpq ↦ Subtype.ext (T.symm.injective (Subtype.mk.inj hpq))⟩
    have hcomp : (T ∘ ((↑) : s → _)) ∘ emb = ((↑) : s' → EuclideanSpace ℝ (Fin d)) := by
      ext p k
      change T (T.symm p.val) k = p.val k
      simp
    simpa [hcomp] using haf.comp_embedding emb

end GeneralPositionSet


section OrderTypeHomogeneous

variable {d m n : ℕ}

/-- A point sequence `x : Fin n → EuclideanSpace ℝ (Fin d)` is positively oriented if every
strictly increasing `(d + 1)`-tuple of indices has strictly positive orientation determinant. -/
@[expose] def IsPositivelyOriented (x : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ f : Fin (d + 1) ↪o Fin n, 0 < orientationDet (x ∘ f)

/-- Definitional characterization of `PaperLib.EuclideanSpace.IsPositivelyOriented`. -/
@[grind =]
lemma isPositivelyOriented_iff {x : Fin n → EuclideanSpace ℝ (Fin d)} :
    IsPositivelyOriented x ↔ ∀ f : Fin (d + 1) ↪o Fin n, 0 < orientationDet (x ∘ f) :=
  Iff.rfl

/-- A point sequence `x : Fin n → EuclideanSpace ℝ (Fin d)` is negatively oriented if every
strictly increasing `(d + 1)`-tuple of indices has strictly negative orientation determinant. -/
@[expose] def IsNegativelyOriented (x : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ f : Fin (d + 1) ↪o Fin n, orientationDet (x ∘ f) < 0

/-- Definitional characterization of `PaperLib.EuclideanSpace.IsNegativelyOriented`. -/
@[grind =]
lemma isNegativelyOriented_iff {x : Fin n → EuclideanSpace ℝ (Fin d)} :
    IsNegativelyOriented x ↔ ∀ f : Fin (d + 1) ↪o Fin n, orientationDet (x ∘ f) < 0 :=
  Iff.rfl

/-- A point sequence `x : Fin n → EuclideanSpace ℝ (Fin d)` is order-type homogeneous if it is
either positively oriented or negatively oriented. -/
@[expose] def IsOrderTypeHomogeneous (x : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsPositivelyOriented x ∨ IsNegativelyOriented x

/-- Definitional characterization of `PaperLib.EuclideanSpace.IsOrderTypeHomogeneous`. -/
@[simp, grind =]
lemma isOrderTypeHomogeneous_iff {x : Fin n → EuclideanSpace ℝ (Fin d)} :
    IsOrderTypeHomogeneous x ↔ IsPositivelyOriented x ∨ IsNegativelyOriented x :=
  Iff.rfl

/-- Positive orientation implies order-type homogeneity. -/
lemma IsPositivelyOriented.isOrderTypeHomogeneous {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : IsPositivelyOriented x) :
    IsOrderTypeHomogeneous x :=
  Or.inl hx

/-- Negative orientation implies order-type homogeneity. -/
lemma IsNegativelyOriented.isOrderTypeHomogeneous {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : IsNegativelyOriented x) :
    IsOrderTypeHomogeneous x :=
  Or.inr hx

/-- Positive orientation is preserved under precomposition by an order embedding. -/
lemma IsPositivelyOriented.comp_orderEmb {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : IsPositivelyOriented x) (g : Fin m ↪o Fin n) :
    IsPositivelyOriented (x ∘ g) :=
  fun f ↦ hx (f.trans g)

/-- Negative orientation is preserved under precomposition by an order embedding. -/
lemma IsNegativelyOriented.comp_orderEmb {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : IsNegativelyOriented x) (g : Fin m ↪o Fin n) :
    IsNegativelyOriented (x ∘ g) :=
  fun f ↦ hx (f.trans g)

/-- Order-type homogeneity is preserved under precomposition by an order embedding. -/
theorem IsOrderTypeHomogeneous.comp_orderEmb {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : IsOrderTypeHomogeneous x) (g : Fin m ↪o Fin n) :
    IsOrderTypeHomogeneous (x ∘ g) :=
  hx.imp (fun h ↦ h.comp_orderEmb g) (fun h ↦ h.comp_orderEmb g)

/-- Every order-type homogeneous sequence of length `n ≥ d + 1` is in general position. -/
theorem IsOrderTypeHomogeneous.inGeneralPosition {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : IsOrderTypeHomogeneous x) (hn : d + 1 ≤ n) :
    EuclideanSpace.InGeneralPosition x := by
  rw [inGeneralPosition_iff_orientationDet_ne_zero hn]
  intro f
  rcases hx with hpos | hneg
  · exact (hpos f).ne'
  · exact (hneg f).ne

/-- Any point sequence of length `n ≤ d` in `EuclideanSpace ℝ (Fin d)` is vacuously positively
oriented. -/
lemma isPositivelyOriented_of_le (hn : n ≤ d) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsPositivelyOriented x := by
  intro f
  have hcard := Fintype.card_le_of_embedding f.toEmbedding
  simp only [Fintype.card_fin] at hcard
  omega

/-- Any point sequence of length `n ≤ d` in `EuclideanSpace ℝ (Fin d)` is order-type homogeneous. -/
theorem isOrderTypeHomogeneous_of_le (hn : n ≤ d) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsOrderTypeHomogeneous x :=
  (isPositivelyOriented_of_le hn x).isOrderTypeHomogeneous

/-- Order-type homogeneity of sequences is invariant under postcomposition with any affine
equivalence `T`. -/
theorem isOrderTypeHomogeneous_comp_affineEquiv_iff
    (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsOrderTypeHomogeneous (T ∘ x) ↔ IsOrderTypeHomogeneous x := by
  have hdet_ne : LinearMap.det T.linear.toLinearMap ≠ 0 :=
    isUnit_iff_ne_zero.mp T.linear.isUnit_det'
  have hstep : ∀ (S : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
      (y : Fin n → EuclideanSpace ℝ (Fin d)),
      LinearMap.det S.linear.toLinearMap ≠ 0 →
      IsOrderTypeHomogeneous y → IsOrderTypeHomogeneous (S ∘ y) := by
    intro S y hSne hy
    rcases lt_or_gt_of_ne hSne with hlt | hgt
    · rcases hy with hpos | hneg
      · refine Or.inr fun f ↦ ?_
        have hcomp : (S ∘ y) ∘ f = S ∘ (y ∘ f) := rfl
        rw [hcomp, orientationDet_comp_affineEquiv]
        exact mul_neg_of_neg_of_pos hlt (hpos f)
      · refine Or.inl fun f ↦ ?_
        have hcomp : (S ∘ y) ∘ f = S ∘ (y ∘ f) := rfl
        rw [hcomp, orientationDet_comp_affineEquiv]
        exact mul_pos_of_neg_of_neg hlt (hneg f)
    · rcases hy with hpos | hneg
      · refine Or.inl fun f ↦ ?_
        have hcomp : (S ∘ y) ∘ f = S ∘ (y ∘ f) := rfl
        rw [hcomp, orientationDet_comp_affineEquiv]
        exact mul_pos hgt (hpos f)
      · refine Or.inr fun f ↦ ?_
        have hcomp : (S ∘ y) ∘ f = S ∘ (y ∘ f) := rfl
        rw [hcomp, orientationDet_comp_affineEquiv]
        exact mul_neg_of_pos_of_neg hgt (hneg f)
  refine ⟨fun h ↦ ?_, hstep T x hdet_ne⟩
  have hsymm_ne : LinearMap.det T.symm.linear.toLinearMap ≠ 0 :=
    isUnit_iff_ne_zero.mp T.symm.linear.isUnit_det'
  have hback := hstep T.symm (T ∘ x) hsymm_ne h
  have hid : T.symm ∘ (T ∘ x) = x := by
    ext i k
    simp
  rwa [hid] at hback

/-- A finite point set `X : Finset (EuclideanSpace ℝ (Fin d))` is order-type homogeneous if some
bijection `e : Fin X.card ≃ X` yields an order-type homogeneous sequence. -/
@[expose] def IsOrderTypeHomogeneousSet (X : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ e : Fin X.card ≃ X, IsOrderTypeHomogeneous (fun i ↦ (e i : EuclideanSpace ℝ (Fin d)))

/-- Definitional characterization of `PaperLib.EuclideanSpace.IsOrderTypeHomogeneousSet`. -/
@[grind =]
lemma isOrderTypeHomogeneousSet_iff {X : Finset (EuclideanSpace ℝ (Fin d))} :
    IsOrderTypeHomogeneousSet X ↔
      ∃ e : Fin X.card ≃ X, IsOrderTypeHomogeneous (fun i ↦ (e i : EuclideanSpace ℝ (Fin d))) :=
  Iff.rfl

/-- Any order-type homogeneous finite set of cardinality at least `d + 1` is in general position. -/
theorem IsOrderTypeHomogeneousSet.isInGeneralPositionSet {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX : IsOrderTypeHomogeneousSet X) (hcard : d + 1 ≤ X.card) :
    IsInGeneralPositionSet X := by
  rcases hX with ⟨e, he⟩
  exact (isInGeneralPositionSet_iff_inGeneralPosition X e).mpr (he.inGeneralPosition hcard)

/-- Any finite set of cardinality at most `d` is order-type homogeneous. -/
lemma isOrderTypeHomogeneousSet_of_card_le {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX : X.card ≤ d) :
    IsOrderTypeHomogeneousSet X :=
  ⟨X.equivFin.symm, isOrderTypeHomogeneous_of_le hX _⟩

/-- The image of an injective order-type homogeneous sequence is an order-type homogeneous set. -/
lemma IsOrderTypeHomogeneous.isOrderTypeHomogeneousSet_univ_image
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : IsOrderTypeHomogeneous x)
    (hinj : Function.Injective x) :
    IsOrderTypeHomogeneousSet (Finset.univ.image x) := by
  classical
  have hcard : (Finset.univ.image x).card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hmem (i : Fin n) : x i ∈ Finset.univ.image x :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  let e₀ : Fin n ≃ Finset.univ.image x :=
    ⟨fun i ↦ ⟨x i, hmem i⟩,
      fun p ↦ (Finset.mem_image.mp p.property).choose,
      fun i ↦ hinj (Finset.mem_image.mp (hmem i)).choose_spec.2,
      fun p ↦ Subtype.ext (Finset.mem_image.mp p.property).choose_spec.2⟩
  let e : Fin (Finset.univ.image x).card ≃ Finset.univ.image x :=
    (Fin.castOrderIso hcard).toEquiv.trans e₀
  refine ⟨e, ?_⟩
  have hcomp : (fun i : Fin (Finset.univ.image x).card ↦ (e i : EuclideanSpace ℝ (Fin d))) =
      x ∘ (Fin.castOrderIso hcard).toOrderEmbedding := rfl
  rw [hcomp]
  exact hx.comp_orderEmb (Fin.castOrderIso hcard).toOrderEmbedding

/-- Every subset of an order-type homogeneous finite set is order-type homogeneous. -/
theorem IsOrderTypeHomogeneousSet.subset {X Y : Finset (EuclideanSpace ℝ (Fin d))}
    (hX : IsOrderTypeHomogeneousSet X) (hYX : Y ⊆ X) :
    IsOrderTypeHomogeneousSet Y := by
  rcases hX with ⟨e, he⟩
  let embY : Y ↪ Fin X.card :=
    ⟨fun p ↦ e.symm ⟨p.val, hYX p.property⟩, fun p q hpq ↦ by
      have h1 := e.symm.injective hpq
      exact Subtype.ext (Subtype.mk.inj h1)⟩
  let S : Finset (Fin X.card) := Y.attach.map embY
  have hScard : S.card = Y.card := by simp [S]
  let g : Fin Y.card ↪o Fin X.card := S.orderEmbOfFin hScard
  have hmemY (i : Fin Y.card) : (e (g i)).val ∈ Y := by
    have hgS : g i ∈ S := Finset.orderEmbOfFin_mem S hScard i
    rcases Finset.mem_map.mp hgS with ⟨p, -, hp⟩
    have hp' : e.symm ⟨p.val, hYX p.property⟩ = g i := hp
    have heq : e (g i) = ⟨p.val, hYX p.property⟩ := by
      rw [← hp', Equiv.apply_symm_apply]
    simp [heq]
  have hinj : Function.Injective (fun i : Fin Y.card ↦ (⟨(e (g i)).val, hmemY i⟩ : Y)) :=
    fun i j hij ↦ g.injective (e.injective (Subtype.ext (Subtype.mk.inj hij)))
  let eY : Fin Y.card ≃ Y :=
    Equiv.ofBijective (fun i ↦ ⟨(e (g i)).val, hmemY i⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩)
  exact ⟨eY, he.comp_orderEmb g⟩

/-- Every order-type homogeneous finite set of cardinality at least `m` contains an `m`-element
order-type homogeneous subset. -/
theorem IsOrderTypeHomogeneousSet.exists_subset_card_eq {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX : IsOrderTypeHomogeneousSet X) (hm : m ≤ X.card) :
    ∃ Y ⊆ X, Y.card = m ∧ IsOrderTypeHomogeneousSet Y := by
  obtain ⟨Y, hYX, hYcard⟩ := Finset.exists_subset_card_eq hm
  exact ⟨Y, hYX, hYcard, hX.subset hYX⟩

private lemma orderEmb_fin_self_coe (f : Fin n ↪o Fin n) :
    (f : Fin n → Fin n) = id := by
  have hf := Finset.orderEmbOfFin_unique' (Finset.card_fin n) (fun j ↦ Finset.mem_univ (f j))
  have hrefl := Finset.orderEmbOfFin_unique' (Finset.card_fin n)
    (fun j ↦ Finset.mem_univ ((OrderIso.refl (Fin n)).toOrderEmbedding j))
  exact congr_arg DFunLike.coe (hf.trans hrefl.symm)

/-- Any general-position sequence of exact length `d + 1` in `EuclideanSpace ℝ (Fin d)` is
order-type homogeneous. -/
lemma InGeneralPosition.isOrderTypeHomogeneous_of_eq
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : EuclideanSpace.InGeneralPosition x) :
    IsOrderTypeHomogeneous x := by
  rcases lt_trichotomy (orientationDet x) 0 with hneg | hzero | hpos
  · refine Or.inr fun f ↦ ?_
    simpa [orderEmb_fin_self_coe f] using hneg
  · exact False.elim
      (InGeneralPosition.orientationDet_ne_zero hx
        (OrderIso.refl (Fin (d + 1))).toOrderEmbedding hzero)
  · refine Or.inl fun f ↦ ?_
    simpa [orderEmb_fin_self_coe f] using hpos

/-- Any general-position finite set of cardinality at most `d + 1` is order-type homogeneous. -/
theorem IsInGeneralPositionSet.isOrderTypeHomogeneousSet_of_card_le_succ
    {X : Finset (EuclideanSpace ℝ (Fin d))} (hX : IsInGeneralPositionSet X)
    (hcard : X.card ≤ d + 1) :
    IsOrderTypeHomogeneousSet X := by
  rcases Nat.lt_or_eq_of_le hcard with hlt | heq
  · exact isOrderTypeHomogeneousSet_of_card_le (Nat.le_of_lt_succ hlt)
  · let e : Fin X.card ≃ X := X.equivFin.symm
    have hgen : EuclideanSpace.InGeneralPosition (fun i ↦ (e i : EuclideanSpace ℝ (Fin d))) :=
      (isInGeneralPositionSet_iff_inGeneralPosition X e).mp hX
    let castIso : Fin (d + 1) ≃o Fin X.card := (Fin.castOrderIso heq).symm
    have hoth' :=
      InGeneralPosition.isOrderTypeHomogeneous_of_eq (hgen.comp_injective castIso.injective)
    refine ⟨e, ?_⟩
    have hcomp : (fun i ↦ (e i : EuclideanSpace ℝ (Fin d))) =
        ((fun i ↦ (e i : EuclideanSpace ℝ (Fin d))) ∘ castIso.toOrderEmbedding) ∘
          castIso.symm.toOrderEmbedding := by
      ext i k
      simp [castIso]
    rw [hcomp]
    exact hoth'.comp_orderEmb castIso.symm.toOrderEmbedding

/-- Order-type homogeneity of finite sets is invariant under any affine equivalence `T`. -/
theorem isOrderTypeHomogeneousSet_map_affineEquiv_iff
    (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (X : Finset (EuclideanSpace ℝ (Fin d))) :
    IsOrderTypeHomogeneousSet (X.map T.toEquiv.toEmbedding) ↔ IsOrderTypeHomogeneousSet X := by
  have hstep : ∀ (S : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
      (A : Finset (EuclideanSpace ℝ (Fin d))),
      IsOrderTypeHomogeneousSet A → IsOrderTypeHomogeneousSet (A.map S.toEquiv.toEmbedding) := by
    intro S A ⟨e, he⟩
    let M := A.map S.toEquiv.toEmbedding
    have hcard : M.card = A.card := Finset.card_map _
    let eM : Fin M.card ≃ M :=
      (Fin.castOrderIso hcard).toEquiv.trans
        { toFun := fun i ↦ ⟨S (e i).val, Finset.mem_map.mpr ⟨(e i).val, (e i).property, rfl⟩⟩
          invFun := fun p ↦ e.symm ⟨S.symm p.val, by
            rcases Finset.mem_map.mp p.property with ⟨a, ha, hSa⟩
            have hSa' : S a = p.val := hSa
            rw [← hSa']
            simpa using ha⟩
          left_inv := fun i ↦ by simp
          right_inv := fun p ↦ Subtype.ext (by simp) }
    refine ⟨eM, ?_⟩
    have hcomp : (fun i : Fin M.card ↦ (eM i : EuclideanSpace ℝ (Fin d))) =
        (S ∘ fun i : Fin A.card ↦ (e i : EuclideanSpace ℝ (Fin d))) ∘
          (Fin.castOrderIso hcard).toOrderEmbedding := rfl
    rw [hcomp]
    exact ((isOrderTypeHomogeneous_comp_affineEquiv_iff S _).mpr he).comp_orderEmb _
  refine ⟨fun h ↦ ?_, hstep T X⟩
  have hback := hstep T.symm (X.map T.toEquiv.toEmbedding) h
  have hmap : (X.map T.toEquiv.toEmbedding).map T.symm.toEquiv.toEmbedding = X := by
    ext x
    simp
  rwa [hmap] at hback

/-- Every finite point set `X : Finset (EuclideanSpace ℝ (Fin 1))` in dimension `1` is order-type
homogeneous. -/
theorem isOrderTypeHomogeneousSet_fin_one (X : Finset (EuclideanSpace ℝ (Fin 1))) :
    IsOrderTypeHomogeneousSet X := by
  let toReal : EuclideanSpace ℝ (Fin 1) ≃ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toEquiv.trans (Equiv.funUnique (Fin 1) ℝ)
  let s : Finset ℝ := X.map toReal.toEmbedding
  have hs : s.card = X.card := Finset.card_map _
  let iso : Fin X.card ≃o s := s.orderIsoOfFin hs
  have hmem (i : Fin X.card) : toReal.symm (iso i).val ∈ X := by
    rcases Finset.mem_map.mp (iso i).property with ⟨p, hpX, hp⟩
    simpa [← hp] using hpX
  let e : Fin X.card ≃ X :=
    { toFun := fun i ↦ ⟨toReal.symm (iso i).val, hmem i⟩
      invFun := fun p ↦ iso.symm ⟨toReal p.val, Finset.mem_map.mpr ⟨p.val, p.property, rfl⟩⟩
      left_inv := fun i ↦ by simp
      right_inv := fun p ↦ Subtype.ext (by simp) }
  refine ⟨e, Or.inl fun f ↦ ?_⟩
  rw [orientationDet_fin_one]
  have hval : ∀ j : Fin X.card, (e j : EuclideanSpace ℝ (Fin 1)) 0 = (iso j).val := fun _ ↦ rfl
  rw [Function.comp_apply, Function.comp_apply, hval, hval]
  exact sub_pos.mpr (iso.strictMono (f.strictMono (by decide : (0 : Fin 2) < 1)))

/-- Every finite point set `X : Finset (EuclideanSpace ℝ (Fin 1))` in dimension `1` is in general
position. -/
theorem isInGeneralPositionSet_fin_one (X : Finset (EuclideanSpace ℝ (Fin 1))) :
    IsInGeneralPositionSet X := by
  classical
  let A : Finset (EuclideanSpace ℝ (Fin 1)) :=
    {EuclideanSpace.momentCurve 1 0, EuclideanSpace.momentCurve 1 1}
  have hne : EuclideanSpace.momentCurve 1 0 ≠ EuclideanSpace.momentCurve 1 1 :=
    fun h ↦ zero_ne_one (EuclideanSpace.momentCurve_injective Nat.one_pos h)
  have hAcard : A.card = 2 := Finset.card_pair hne
  have hcard : 2 ≤ (X ∪ A).card := hAcard ▸ Finset.card_le_card Finset.subset_union_right
  exact ((isOrderTypeHomogeneousSet_fin_one (X ∪ A)).isInGeneralPositionSet hcard).subset
    Finset.subset_union_left

end OrderTypeHomogeneous


section MomentCurveAndObstructions

variable {d n : ℕ}

/-- The orientation matrix of `d + 1` points on `EuclideanSpace.momentCurve d` with parameters
`α : Fin (d + 1) → ℝ` is the Vandermonde matrix `Matrix.vandermonde α`. -/
theorem orientationMatrix_momentCurve (α : Fin (d + 1) → ℝ) :
    orientationMatrix (EuclideanSpace.momentCurve d ∘ α) = Matrix.vandermonde α := by
  ext i j
  refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp

/-- Vandermonde formula for the orientation determinant along `EuclideanSpace.momentCurve d`. -/
theorem orientationDet_momentCurve (α : Fin (d + 1) → ℝ) :
    orientationDet (EuclideanSpace.momentCurve d ∘ α) =
      ∏ i : Fin (d + 1), ∏ j ∈ Finset.Ioi i, (α j - α i) := by
  rw [orientationDet_def, orientationMatrix_momentCurve, Matrix.det_vandermonde]

/-- For strictly increasing parameters `α : Fin n → ℝ`, `EuclideanSpace.momentCurve d ∘ α` is
positively oriented. -/
theorem momentCurve_isPositivelyOriented {α : Fin n → ℝ} (hα : StrictMono α) :
    IsPositivelyOriented (EuclideanSpace.momentCurve d ∘ α) := by
  intro f
  rw [show (EuclideanSpace.momentCurve d ∘ α) ∘ f = EuclideanSpace.momentCurve d ∘ (α ∘ f) from rfl,
    orientationDet_momentCurve]
  refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_
  exact sub_pos.mpr (hα (f.strictMono (Finset.mem_Ioi.mp hj)))

/-- For strictly increasing parameters `α : Fin n → ℝ`, `EuclideanSpace.momentCurve d ∘ α` is
order-type homogeneous. -/
theorem momentCurve_isOrderTypeHomogeneous {α : Fin n → ℝ} (hα : StrictMono α) :
    IsOrderTypeHomogeneous (EuclideanSpace.momentCurve d ∘ α) :=
  (momentCurve_isPositivelyOriented hα).isOrderTypeHomogeneous

/-- Reflection of coordinate `0` in `EuclideanSpace ℝ (Fin d)` (identity when `d = 0`). -/
@[expose] def reflectCoordZero (p : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ if j.val = 0 then -p j else p j

/-- Coordinate evaluation of `PaperLib.EuclideanSpace.reflectCoordZero`. -/
@[simp, grind =]
lemma reflectCoordZero_apply (p : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    reflectCoordZero p j = if j.val = 0 then -p j else p j :=
  rfl

/-- For `d ≥ 1`, reflecting coordinate `0` negates `orientationDet`. -/
theorem orientationDet_reflectCoordZero (hd : 1 ≤ d)
    (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    orientationDet (reflectCoordZero ∘ p) = -orientationDet p := by
  rcases d with _ | k
  · omega
  · rw [orientationDet_eq_det_sub, orientationDet_eq_det_sub]
    let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      Matrix.of fun i j ↦ p i.succ j - p 0 j
    have hupd : (Matrix.of fun i j : Fin (k + 1) ↦
        (reflectCoordZero ∘ p) i.succ j - (reflectCoordZero ∘ p) 0 j) =
        M.updateCol 0 ((-1 : ℝ) • fun i ↦ M i 0) := by
      ext i j
      refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [M, sub_eq_add_neg, add_comm]
      · simp [M]
    rw [hupd, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self, neg_one_mul]

/-- For `d ≥ 1` and strictly increasing `α`, reflecting coordinate `0` along
`EuclideanSpace.momentCurve d ∘ α` yields a negatively oriented sequence. -/
theorem reflectCoordZero_momentCurve_isNegativelyOriented (hd : 1 ≤ d) {α : Fin n → ℝ}
    (hα : StrictMono α) :
    IsNegativelyOriented (reflectCoordZero ∘ EuclideanSpace.momentCurve d ∘ α) := by
  intro f
  have hcomp : (reflectCoordZero ∘ EuclideanSpace.momentCurve d ∘ α) ∘ f =
      reflectCoordZero ∘ ((EuclideanSpace.momentCurve d ∘ α) ∘ f) := rfl
  rw [hcomp, orientationDet_reflectCoordZero hd]
  exact neg_neg_of_pos (momentCurve_isPositivelyOriented hα f)

/-- The `d`-dimensional cyclic polytope on parameters `α : Fin n → ℝ`. -/
noncomputable def cyclicPolytope (d : ℕ) (α : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  convexHull ℝ (Set.range (EuclideanSpace.momentCurve d ∘ α))

/-- Definitional unfolding of `PaperLib.EuclideanSpace.cyclicPolytope`. -/
lemma cyclicPolytope_def (d : ℕ) (α : Fin n → ℝ) :
    cyclicPolytope d α = convexHull ℝ (Set.range (EuclideanSpace.momentCurve d ∘ α)) := by
  rfl

/-- Standard `n`-point configuration `M_d(n) = {γ_d(0), ..., γ_d(n - 1)}` along the moment curve in
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def momentCurveFinset (d n : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  (Finset.univ : Finset (Fin n)).image (fun i : Fin n ↦ EuclideanSpace.momentCurve d (i.val : ℝ))

/-- Definitional unfolding of `PaperLib.EuclideanSpace.momentCurveFinset`. -/
lemma momentCurveFinset_def (d n : ℕ) :
    momentCurveFinset d n =
      (Finset.univ : Finset (Fin n)).image
        (fun i : Fin n ↦ EuclideanSpace.momentCurve d (i.val : ℝ)) :=
  rfl

/-- In positive dimension `d ≥ 1`, `momentCurveFinset d n` has cardinality `n`. -/
@[simp, grind =]
theorem card_momentCurveFinset {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (momentCurveFinset d n).card = n := by
  rw [momentCurveFinset_def, Finset.card_image_of_injective, Finset.card_fin]
  exact (EuclideanSpace.momentCurve_injective hd).comp (Nat.cast_injective.comp Fin.val_injective)

/-- In positive dimension `d ≥ 1`, `momentCurveFinset d n` is order-type homogeneous. -/
theorem isOrderTypeHomogeneousSet_momentCurveFinset {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    IsOrderTypeHomogeneousSet (momentCurveFinset d n) := by
  have hmono : StrictMono (fun i : Fin n ↦ (i.val : ℝ)) :=
    fun _ _ h ↦ Nat.cast_lt.mpr h
  have hinj : Function.Injective (EuclideanSpace.momentCurve d ∘ fun i : Fin n ↦ (i.val : ℝ)) :=
    (EuclideanSpace.momentCurve_injective hd).comp (Nat.cast_injective.comp Fin.val_injective)
  exact (momentCurve_isOrderTypeHomogeneous hmono).isOrderTypeHomogeneousSet_univ_image hinj

/-- For every `d, n : ℕ`, `momentCurveFinset d n` is in general position. -/
theorem isInGeneralPositionSet_momentCurveFinset (d n : ℕ) :
    IsInGeneralPositionSet (momentCurveFinset d n) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine isInGeneralPositionSet_iff.mpr fun s _ _ ↦ ?_
    have hsub : Subsingleton s :=
      Fintype.card_le_one_iff_subsingleton.mp (Fintype.card_le_of_injective Subtype.val
        Subtype.val_injective)
    exact affineIndependent_of_subsingleton ℝ _
  · exact ((isOrderTypeHomogeneousSet_momentCurveFinset hd (n + (d + 1))).isInGeneralPositionSet
      (by rw [card_momentCurveFinset hd]; omega)).subset (by
        intro x hx
        rw [momentCurveFinset_def] at hx ⊢
        rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
        exact Finset.mem_image.mpr ⟨Fin.castAdd (d + 1) i, Finset.mem_univ _, by simp⟩)

/-- Collinear diagonal finite set `{(k, ..., k) : 0 ≤ k < n}` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def diagonalFinset (d n : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  (Finset.univ : Finset (Fin n)).image (fun i : Fin n ↦ WithLp.toLp 2 fun _ : Fin d ↦ (i.val : ℝ))

/-- Definitional unfolding of `PaperLib.EuclideanSpace.diagonalFinset`. -/
lemma diagonalFinset_def (d n : ℕ) :
    diagonalFinset d n = (Finset.univ : Finset (Fin n)).image
      (fun i : Fin n ↦ WithLp.toLp 2 fun _ : Fin d ↦ (i.val : ℝ)) :=
  rfl

/-- For `d ≥ 1`, `diagonalFinset d n` has cardinality `n`. -/
@[simp, grind =]
lemma card_diagonalFinset {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (diagonalFinset d n).card = n := by
  rw [diagonalFinset_def, Finset.card_image_of_injective, Finset.card_fin]
  intro i j hij
  have h0 := congr_fun (congr_arg WithLp.ofLp hij) ⟨0, hd⟩
  exact Fin.ext (Nat.cast_injective h0)

/-- For `d ≥ 2` and `n ≥ 3`, `diagonalFinset d n` is not in general position. -/
theorem not_isInGeneralPositionSet_diagonalFinset {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) :
    ¬ IsInGeneralPositionSet (diagonalFinset d n) := by
  classical
  intro hgp
  let diag (k : ℕ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ : Fin d ↦ (k : ℝ)
  have hmem (k : ℕ) (hk : k < n) : diag k ∈ diagonalFinset d n :=
    Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩
  have hne : ∀ {a b : ℕ}, a ≠ b → diag a ≠ diag b := by
    intro a b hab heq
    have h0 := congr_fun (congr_arg WithLp.ofLp heq) ⟨0, by omega⟩
    exact hab (Nat.cast_injective h0)
  let s : Finset (EuclideanSpace ℝ (Fin d)) := {diag 0, diag 1, diag 2}
  have hs_sub : s ⊆ diagonalFinset d n := by
    intro x hx
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hmem 0 (by omega)
    · exact hmem 1 (by omega)
    · exact hmem 2 (by omega)
  have hs_card : s.card ≤ d + 1 := by
    have hle : s.card ≤ 3 := Finset.card_le_three
    omega
  have haf := isInGeneralPositionSet_iff.mp hgp s hs_sub hs_card
  let p : Fin 3 ↪ s :=
    ⟨![⟨diag 0, by simp [s]⟩, ⟨diag 1, by simp [s]⟩, ⟨diag 2, by simp [s]⟩], by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact False.elim (hne (by decide) (Subtype.mk.inj hij))
      · exact False.elim (hne (by decide) (Subtype.mk.inj hij))
      · exact False.elim (hne (by decide) (Subtype.mk.inj hij))
      · rfl
      · exact False.elim (hne (by decide) (Subtype.mk.inj hij))
      · exact False.elim (hne (by decide) (Subtype.mk.inj hij))
      · exact False.elim (hne (by decide) (Subtype.mk.inj hij))
      · rfl⟩
  have haf3 : AffineIndependent ℝ (((↑) : s → EuclideanSpace ℝ (Fin d)) ∘ p) :=
    haf.comp_embedding p
  rw [affineIndependent_iff_of_fintype] at haf3
  let w : Fin 3 → ℝ := ![(1 : ℝ), -2, 1]
  have hw : ∑ i : Fin 3, w i = 0 := by
    simp [Fin.sum_univ_three, w]
    ring
  have hcomb : Finset.univ.weightedVSub (((↑) : s → EuclideanSpace ℝ (Fin d)) ∘ p) w = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw 0]
    ext j
    simp [Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three, w, p, diag]
  have h0 := haf3 w hw hcomb 0
  norm_num [w] at h0

/-- For `d ≥ 2` and `n ≥ d + 1`, `diagonalFinset d n` has cardinality `n` and is not order-type
homogeneous. -/
theorem not_isOrderTypeHomogeneousSet_diagonalFinset {d n : ℕ} (hd : 2 ≤ d) (hn : d + 1 ≤ n) :
    ¬ IsOrderTypeHomogeneousSet (diagonalFinset d n) := by
  intro hoth
  have hn3 : 3 ≤ n := by omega
  have hd1 : 1 ≤ d := by omega
  refine not_isInGeneralPositionSet_diagonalFinset hd hn3 ?_
  exact hoth.isInGeneralPositionSet (by rw [card_diagonalFinset hd1]; exact hn)

end MomentCurveAndObstructions

end PaperLib.EuclideanSpace
