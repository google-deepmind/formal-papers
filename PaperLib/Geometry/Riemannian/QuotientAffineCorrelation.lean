/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.PositiveDefiniteMetric
public import Mathlib.LinearAlgebra.Matrix.Hadamard

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# The Quotient-Affine Riemannian Geometry of Full-Rank Correlation Matrices

This module under standard Lean axioms develops the quotient-affine Riemannian metric on the
manifold `Matrix.PosDefCorrMatrix n` of real symmetric positive-definite correlation matrices
$\mathrm{Cor}_+(n) = \mathrm{SPD}(n) / \mathrm{Diag}^+(n)$, where positive diagonal matrices act
on positive-definite matrices by congruence $\Sigma \mapsto D \Sigma D$.

Equipping `Matrix.PosDefMatrix n` with the affine-invariant metric
`traceMetric C X Y = tr(C⁻¹ * X * C⁻¹ * Y)` induces the quotient-affine metric tensor
`quotientAffineMetric C Y₁ Y₂ = traceMetric C Y₁ Y₂ - 2 * ⟨q_C(Y₁), T(C)⁻¹ q_C(Y₂)⟩`,
where `A(C) = C ⊙ C⁻¹`, `T(C) = 1 + A(C)`, and `q_C(Y) = diag(C⁻¹ * Y)`.

## Main declarations

* `Matrix.PosDefCorrMatrix`: the space of real symmetric positive-definite `n × n` matrices with
  unit diagonal, equipped with `One`, `TopologicalSpace`, and `isEmbedding_coe`.
* `Matrix.PosDefCorrMatrix.IsTangent`: predicate characterizing the tangent space of symmetric
  hollow matrices at a correlation matrix.
* `Matrix.PosDefMatrix.hadamardSelfInv`, `Matrix.PosDefMatrix.scaleInfoMatrix`,
  `Matrix.PosDefMatrix.diagInvMul`: the Hadamard self-inverse `C ⊙ C⁻¹`, the positive-definite
  scaling information matrix `T(C) = 1 + C ⊙ C⁻¹`, and the vertical projection vector
  `diag(C⁻¹ * Y)`.
* `Matrix.PosDefMatrix.quotientAffineMetric`, `Matrix.PosDefMatrix.verticalScaleDir`,
  `Matrix.PosDefMatrix.horizontalLift`: the closed-form quotient-affine metric tensor, the
  vertical log-scale tangent directions, and the orthogonal horizontal lift.
* `Matrix.PosDefMatrix.quotientAffineMetric_eq_traceMetric_horizontalLift`,
  `Matrix.PosDefMatrix.quotientAffineMetric_nonneg`,
  `Matrix.PosDefMatrix.quotientAffineMetric_eq_zero_iff`: identification of the quotient metric
  with the ambient metric on horizontal lifts and positive definiteness on symmetric hollow
  tangent matrices.

## References

* Argyn Kuketayev, *Connecting Riemannian Geometry and Statistical Inference for Correlation
  Matrices*, arXiv:2608.27209 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Matrix
open scoped MatrixOrder

namespace Matrix

/-- The manifold of real symmetric positive-definite `n × n` correlation matrices: positive
definite matrices with diagonal entries equal to `1`. -/
@[ext]
structure PosDefCorrMatrix (n : Type*) where
  /-- The underlying positive definite matrix. -/
  val : PosDefMatrix n
  /-- Every diagonal entry equals `1`. -/
  diag_eq_one : ∀ i : n, (val : Matrix n n ℝ) i i = 1

namespace PosDefCorrMatrix

instance {n : Type*} : CoeOut (PosDefCorrMatrix n) (PosDefMatrix n) := ⟨PosDefCorrMatrix.val⟩

@[simp]
theorem coe_mk {n : Type*} (Q : PosDefMatrix n) (hQ : ∀ i : n, (Q : Matrix n n ℝ) i i = 1) :
    ((⟨Q, hQ⟩ : PosDefCorrMatrix n) : PosDefMatrix n) = Q := rfl

@[simp]
theorem coe_diag_apply {n : Type*} (C : PosDefCorrMatrix n) (i : n) :
    ((C : PosDefMatrix n) : Matrix n n ℝ) i i = 1 :=
  C.diag_eq_one i

instance {n : Type*} : TopologicalSpace (PosDefCorrMatrix n) :=
  TopologicalSpace.induced PosDefCorrMatrix.val inferInstance

/-- The subspace embedding `PosDefCorrMatrix n → PosDefMatrix n`. -/
theorem isEmbedding_coe {n : Type*} :
    Topology.IsEmbedding (PosDefCorrMatrix.val : PosDefCorrMatrix n → PosDefMatrix n) :=
  ⟨⟨rfl⟩, fun _ _ ↦ PosDefCorrMatrix.ext⟩

instance {n : Type*} [DecidableEq n] : One (PosDefCorrMatrix n) :=
  ⟨⟨1, fun i ↦ by simp⟩⟩

@[simp]
theorem coe_one {n : Type*} [DecidableEq n] :
    ((1 : PosDefCorrMatrix n) : PosDefMatrix n) = 1 := rfl

/-- Predicate characterizing tangent matrices to `PosDefCorrMatrix n`: symmetric matrices with zero
diagonal (symmetric hollow matrices). -/
def IsTangent {n : Type*} (Y : Matrix n n ℝ) : Prop :=
  Y.IsSymm ∧ ∀ i : n, Y i i = 0

theorem isTangent_def {n : Type*} (Y : Matrix n n ℝ) :
    IsTangent Y = (Y.IsSymm ∧ ∀ i : n, Y i i = 0) := rfl

@[simp]
theorem isTangent_iff {n : Type*} {Y : Matrix n n ℝ} :
    IsTangent Y ↔ Y.IsSymm ∧ ∀ i : n, Y i i = 0 := Iff.rfl

theorem isTangent_sub {n : Type*} (C₁ C₂ : PosDefCorrMatrix n) :
    IsTangent (((C₁ : PosDefMatrix n) : Matrix n n ℝ) -
      ((C₂ : PosDefMatrix n) : Matrix n n ℝ)) := by
  refine ⟨?_, fun i ↦ by simp⟩
  have h₁ : (((C₁ : PosDefMatrix n) : Matrix n n ℝ))ᵀ = (C₁ : PosDefMatrix n) := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact C₁.val.prop.1.eq
  have h₂ : (((C₂ : PosDefMatrix n) : Matrix n n ℝ))ᵀ = (C₂ : PosDefMatrix n) := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact C₂.val.prop.1.eq
  simp [IsSymm, transpose_sub, h₁, h₂]

end PosDefCorrMatrix

namespace PosDefMatrix

/-! ### 1. Scale-information matrix and quotient-affine metric tensor -/

section MetricTensor

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Hadamard (entrywise) product `A(C) = C ⊙ C⁻¹` of a positive definite matrix and its
inverse. -/
def hadamardSelfInv (C : PosDefMatrix n) : Matrix n n ℝ :=
  (C : Matrix n n ℝ) ⊙ (C : Matrix n n ℝ)⁻¹

theorem hadamardSelfInv_def (C : PosDefMatrix n) :
    C.hadamardSelfInv = (C : Matrix n n ℝ) ⊙ (C : Matrix n n ℝ)⁻¹ := rfl

@[simp]
theorem hadamardSelfInv_apply (C : PosDefMatrix n) (i j : n) :
    C.hadamardSelfInv i j = (C : Matrix n n ℝ) i j * (C : Matrix n n ℝ)⁻¹ i j := rfl

/-- The positive definite Hadamard self-inverse `C ⊙ C⁻¹` is symmetric positive definite by the
Schur product theorem. -/
theorem hadamardSelfInv_posDef (C : PosDefMatrix n) : C.hadamardSelfInv.PosDef :=
  C.prop.hadamard C.prop.inv

/-- The scaling information matrix `T(C) = I + C ⊙ C⁻¹` associated with marginal log-standard
deviation perturbations at `C`. -/
def scaleInfoMatrix (C : PosDefMatrix n) : Matrix n n ℝ :=
  1 + C.hadamardSelfInv

theorem scaleInfoMatrix_def (C : PosDefMatrix n) :
    C.scaleInfoMatrix = 1 + C.hadamardSelfInv := rfl

@[simp]
theorem scaleInfoMatrix_apply (C : PosDefMatrix n) (i j : n) :
    C.scaleInfoMatrix i j =
      (if i = j then 1 else 0) + (C : Matrix n n ℝ) i j * (C : Matrix n n ℝ)⁻¹ i j := by
  simp [scaleInfoMatrix_def, Matrix.one_apply]

/-- `T(C) = I + C ⊙ C⁻¹` is symmetric positive definite for every `C : PosDefMatrix n`. -/
theorem scaleInfoMatrix_posDef (C : PosDefMatrix n) : C.scaleInfoMatrix.PosDef :=
  PosDef.one.add C.hadamardSelfInv_posDef

/-- `T(C)` is invertible for every `C : PosDefMatrix n`. -/
theorem isUnit_scaleInfoMatrix (C : PosDefMatrix n) : IsUnit C.scaleInfoMatrix :=
  C.scaleInfoMatrix_posDef.isUnit

/-- The diagonal vector `q_C(Y) = diag(C⁻¹ * Y)` measuring the vertical component of `Y` at
`C`. -/
def diagInvMul (C : PosDefMatrix n) (Y : Matrix n n ℝ) : n → ℝ :=
  ((C : Matrix n n ℝ)⁻¹ * Y).diag

theorem diagInvMul_def (C : PosDefMatrix n) (Y : Matrix n n ℝ) :
    C.diagInvMul Y = ((C : Matrix n n ℝ)⁻¹ * Y).diag := rfl

@[simp]
theorem diagInvMul_apply (C : PosDefMatrix n) (Y : Matrix n n ℝ) (k : n) :
    C.diagInvMul Y k = ∑ j : n, (C : Matrix n n ℝ)⁻¹ k j * Y j k := by
  simp [diagInvMul_def, Matrix.mul_apply]

/-- The quotient-affine Riemannian metric tensor on `Cor_+(n) = SPD(n) / Diag^+(n)`:
`g^Q_C(Y₁, Y₂) = tr(C⁻¹ Y₁ C⁻¹ Y₂) - 2 ⟨q_C(Y₁), T(C)⁻¹ q_C(Y₂)⟩`. -/
def quotientAffineMetric (C : PosDefMatrix n) (Y₁ Y₂ : Matrix n n ℝ) : ℝ :=
  traceMetric C Y₁ Y₂ -
    2 * (C.diagInvMul Y₁ ⬝ᵥ C.scaleInfoMatrix⁻¹.mulVec (C.diagInvMul Y₂))

theorem quotientAffineMetric_def (C : PosDefMatrix n) (Y₁ Y₂ : Matrix n n ℝ) :
    C.quotientAffineMetric Y₁ Y₂ =
      traceMetric C Y₁ Y₂ -
        2 * (C.diagInvMul Y₁ ⬝ᵥ C.scaleInfoMatrix⁻¹.mulVec (C.diagInvMul Y₂)) := rfl

/-- The `k`-th vertical log-scale tangent vector `E_k = diag(e_k) * C + C * diag(e_k)` at `C`,
generated by varying the `k`-th marginal log-standard deviation. -/
def verticalScaleDir (C : PosDefMatrix n) (k : n) : Matrix n n ℝ :=
  Matrix.diagonal (Pi.single k 1) * (C : Matrix n n ℝ) +
    (C : Matrix n n ℝ) * Matrix.diagonal (Pi.single k 1)

theorem verticalScaleDir_def (C : PosDefMatrix n) (k : n) :
    C.verticalScaleDir k =
      Matrix.diagonal (Pi.single k 1) * (C : Matrix n n ℝ) +
        (C : Matrix n n ℝ) * Matrix.diagonal (Pi.single k 1) := rfl

theorem verticalScaleDir_apply (C : PosDefMatrix n) (k i j : n) :
    C.verticalScaleDir k i j =
      (if i = k then (C : Matrix n n ℝ) k j else 0) +
        (if j = k then (C : Matrix n n ℝ) i k else 0) := by
  simp only [verticalScaleDir_def, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Pi.single_apply]
  split_ifs with hi hj <;> simp_all

theorem isSymm_verticalScaleDir (C : PosDefMatrix n) (k : n) :
    (C.verticalScaleDir k).IsSymm := by
  have hCt : ((C : Matrix n n ℝ))ᵀ = (C : Matrix n n ℝ) := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact C.prop.1.eq
  ext i j
  simp only [transpose_apply, verticalScaleDir_apply]
  have hij : (C : Matrix n n ℝ) j i = (C : Matrix n n ℝ) i j := congr_fun (congr_fun hCt i) j
  have hkj : (C : Matrix n n ℝ) k j = (C : Matrix n n ℝ) j k := congr_fun (congr_fun hCt j) k
  have hik : (C : Matrix n n ℝ) i k = (C : Matrix n n ℝ) k i := congr_fun (congr_fun hCt k) i
  rw [hkj, hik, add_comm]

/-- Inner product of two vertical log-scale directions under the affine-invariant metric:
`G_C(E_k, E_l) = 2 T(C)_{kl}`. -/
theorem traceMetric_verticalScaleDir (C : PosDefMatrix n) (k l : n) :
    traceMetric C (C.verticalScaleDir k) (C.verticalScaleDir l) = 2 * C.scaleInfoMatrix k l := by
  have hinvL : (C : Matrix n n ℝ)⁻¹ * (C : Matrix n n ℝ) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_isUnit_det _ |>.mp C.prop.isUnit)
  have hinvR : (C : Matrix n n ℝ) * (C : Matrix n n ℝ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp C.prop.isUnit)
  have hCt : ((C : Matrix n n ℝ))ᵀ = (C : Matrix n n ℝ) := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact C.prop.1.eq
  have hCinvt : ((C : Matrix n n ℝ)⁻¹)ᵀ = (C : Matrix n n ℝ)⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact C.prop.inv.1.eq
  let Dk : Matrix n n ℝ := Matrix.diagonal (Pi.single k 1)
  let Dl : Matrix n n ℝ := Matrix.diagonal (Pi.single l 1)
  have h1 : (C : Matrix n n ℝ)⁻¹ * C.verticalScaleDir k =
      (C : Matrix n n ℝ)⁻¹ * Dk * (C : Matrix n n ℝ) + Dk := by
    rw [verticalScaleDir_def, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hinvL,
      Matrix.one_mul]
  have h2 : (C : Matrix n n ℝ)⁻¹ * C.verticalScaleDir l =
      (C : Matrix n n ℝ)⁻¹ * Dl * (C : Matrix n n ℝ) + Dl := by
    rw [verticalScaleDir_def, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hinvL,
      Matrix.one_mul]
  rw [traceMetric_def]
  have hassoc :
      ((C : Matrix n n ℝ)⁻¹ * C.verticalScaleDir k * (C : Matrix n n ℝ)⁻¹ *
        C.verticalScaleDir l).trace =
      (((C : Matrix n n ℝ)⁻¹ * C.verticalScaleDir k) *
        ((C : Matrix n n ℝ)⁻¹ * C.verticalScaleDir l)).trace := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, h1, h2, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    trace_add, trace_add, trace_add]
  have hDkt : Dkᵀ = Dk := Matrix.diagonal_transpose _
  have hDlt : Dlᵀ = Dl := Matrix.diagonal_transpose _
  have ht1 : ((C : Matrix n n ℝ)⁻¹ * Dk * (C : Matrix n n ℝ) *
      ((C : Matrix n n ℝ)⁻¹ * Dl * (C : Matrix n n ℝ))).trace = (Dk * Dl).trace := by
    calc
      ((C : Matrix n n ℝ)⁻¹ * Dk * (C : Matrix n n ℝ) *
          ((C : Matrix n n ℝ)⁻¹ * Dl * (C : Matrix n n ℝ))).trace
          = ((C : Matrix n n ℝ)⁻¹ * (Dk * ((C : Matrix n n ℝ) * (C : Matrix n n ℝ)⁻¹) * Dl) *
              (C : Matrix n n ℝ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((C : Matrix n n ℝ)⁻¹ * (Dk * Dl) * (C : Matrix n n ℝ)).trace := by
            rw [hinvR, Matrix.mul_one]
      _ = ((C : Matrix n n ℝ) * (C : Matrix n n ℝ)⁻¹ * (Dk * Dl)).trace :=
            trace_mul_cycle _ _ _
      _ = (Dk * Dl).trace := by
            rw [hinvR, Matrix.one_mul]
  have ht2 : ((C : Matrix n n ℝ)⁻¹ * Dk * (C : Matrix n n ℝ) * Dl).trace =
      (Dk * (C : Matrix n n ℝ) * Dl * (C : Matrix n n ℝ)⁻¹).trace := by
    calc
      ((C : Matrix n n ℝ)⁻¹ * Dk * (C : Matrix n n ℝ) * Dl).trace
          = ((C : Matrix n n ℝ)⁻¹ * (Dk * (C : Matrix n n ℝ)) * Dl).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Dl * (C : Matrix n n ℝ)⁻¹ * (Dk * (C : Matrix n n ℝ))).trace :=
            trace_mul_cycle _ _ _
      _ = (Dl * ((C : Matrix n n ℝ)⁻¹ * Dk) * (C : Matrix n n ℝ)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((C : Matrix n n ℝ) * Dl * ((C : Matrix n n ℝ)⁻¹ * Dk)).trace :=
            trace_mul_cycle _ _ _
      _ = ((C : Matrix n n ℝ) * Dl * (C : Matrix n n ℝ)⁻¹ * Dk).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Dk * ((C : Matrix n n ℝ) * Dl) * (C : Matrix n n ℝ)⁻¹).trace :=
            trace_mul_cycle _ _ _
      _ = (Dk * (C : Matrix n n ℝ) * Dl * (C : Matrix n n ℝ)⁻¹).trace := by
            simp only [Matrix.mul_assoc]
  have ht3 : (Dk * ((C : Matrix n n ℝ)⁻¹ * Dl * (C : Matrix n n ℝ))).trace =
      (Dk * (C : Matrix n n ℝ) * Dl * (C : Matrix n n ℝ)⁻¹).trace := by
    calc
      (Dk * ((C : Matrix n n ℝ)⁻¹ * Dl * (C : Matrix n n ℝ))).trace
          = (((Dk * ((C : Matrix n n ℝ)⁻¹ * Dl * (C : Matrix n n ℝ))))ᵀ).trace :=
            (trace_transpose _).symm
      _ = ((C : Matrix n n ℝ) * Dl * (C : Matrix n n ℝ)⁻¹ * Dk).trace := by
            simp only [transpose_mul, hDkt, hDlt, hCt, hCinvt, Matrix.mul_assoc]
      _ = (Dk * ((C : Matrix n n ℝ) * Dl) * (C : Matrix n n ℝ)⁻¹).trace :=
            trace_mul_cycle _ _ _
      _ = (Dk * (C : Matrix n n ℝ) * Dl * (C : Matrix n n ℝ)⁻¹).trace := by
            simp only [Matrix.mul_assoc]
  rw [ht1, ht2, ht3]
  have hdiag : (Dk * Dl).trace = if k = l then 1 else 0 := by
    rw [Matrix.diagonal_mul_diagonal, trace_diagonal]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hi; simp [Ne.symm hi]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    · simp only [hkl, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [Pi.single_apply]
      by_cases hik : i = k
      · subst hik; simp [hkl]
      · simp [hik]
  have hcross : (Dk * (C : Matrix n n ℝ) * Dl * (C : Matrix n n ℝ)⁻¹).trace =
      (C : Matrix n n ℝ) k l * (C : Matrix n n ℝ)⁻¹ k l := by
    have hCinv_symm : (C : Matrix n n ℝ)⁻¹ l k = (C : Matrix n n ℝ)⁻¹ k l :=
      congr_fun (congr_fun hCinvt k) l
    have h12 : Dk * (C : Matrix n n ℝ) * Dl =
        Matrix.of fun i j : n ↦ (Pi.single (M := fun _ : n ↦ ℝ) k 1 i) *
          (C : Matrix n n ℝ) i j * (Pi.single (M := fun _ : n ↦ ℝ) l 1 j) := by
      ext i j
      simp [Dk, Dl, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [h12]
    simp only [trace, diag_apply, Matrix.mul_apply, Matrix.of_apply, Pi.single_apply]
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, one_mul]
      rw [Finset.sum_eq_single l]
      · simp [hCinv_symm]
      · intro b _ hb; simp [hb]
      · intro hl; exact (hl (Finset.mem_univ l)).elim
    · intro b _ hb
      exact Finset.sum_eq_zero fun c _ ↦ by simp [hb]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  rw [hdiag, hcross, scaleInfoMatrix_apply]
  ring

/-- Pairing of the `k`-th vertical log-scale direction with any symmetric matrix `Y`:
`G_C(E_k, Y) = 2 q_C(Y)_k`. -/
theorem traceMetric_verticalScaleDir_right (C : PosDefMatrix n) (k : n)
    {Y : Matrix n n ℝ} (hY : Y.IsSymm) :
    traceMetric C (C.verticalScaleDir k) Y = 2 * C.diagInvMul Y k := by
  have hinvL : (C : Matrix n n ℝ)⁻¹ * (C : Matrix n n ℝ) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_isUnit_det _ |>.mp C.prop.isUnit)
  have hinvR : (C : Matrix n n ℝ) * (C : Matrix n n ℝ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp C.prop.isUnit)
  have hCinvt : ((C : Matrix n n ℝ)⁻¹)ᵀ = (C : Matrix n n ℝ)⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact C.prop.inv.1.eq
  let Dk : Matrix n n ℝ := Matrix.diagonal (Pi.single k 1)
  have hDkt : Dkᵀ = Dk := Matrix.diagonal_transpose _
  have h1 : (C : Matrix n n ℝ)⁻¹ * C.verticalScaleDir k =
      (C : Matrix n n ℝ)⁻¹ * Dk * (C : Matrix n n ℝ) + Dk := by
    rw [verticalScaleDir_def, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hinvL,
      Matrix.one_mul]
  rw [traceMetric_def]
  have hassoc :
      ((C : Matrix n n ℝ)⁻¹ * C.verticalScaleDir k * (C : Matrix n n ℝ)⁻¹ * Y).trace =
      (((C : Matrix n n ℝ)⁻¹ * C.verticalScaleDir k) * ((C : Matrix n n ℝ)⁻¹ * Y)).trace := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, h1, Matrix.add_mul, trace_add]
  have ht1 : ((C : Matrix n n ℝ)⁻¹ * Dk * (C : Matrix n n ℝ) * ((C : Matrix n n ℝ)⁻¹ * Y)).trace =
      (Dk * ((C : Matrix n n ℝ)⁻¹ * Y)).trace := by
    calc
      ((C : Matrix n n ℝ)⁻¹ * Dk * (C : Matrix n n ℝ) * ((C : Matrix n n ℝ)⁻¹ * Y)).trace
          = ((C : Matrix n n ℝ)⁻¹ * (Dk * ((C : Matrix n n ℝ) * (C : Matrix n n ℝ)⁻¹) * Y)).trace :=
            by simp only [Matrix.mul_assoc]
      _ = ((C : Matrix n n ℝ)⁻¹ * (Dk * Y)).trace := by rw [hinvR, Matrix.mul_one]
      _ = (((C : Matrix n n ℝ)⁻¹ * (Dk * Y))ᵀ).trace := (trace_transpose _).symm
      _ = (Y * Dk * (C : Matrix n n ℝ)⁻¹).trace := by
            simp only [transpose_mul, hDkt, hY.eq, hCinvt, Matrix.mul_assoc]
      _ = ((C : Matrix n n ℝ)⁻¹ * Y * Dk).trace := trace_mul_cycle _ _ _
      _ = ((((C : Matrix n n ℝ)⁻¹ * Y * Dk))ᵀ).trace := (trace_transpose _).symm
      _ = (Dk * Y * (C : Matrix n n ℝ)⁻¹).trace := by
            simp only [transpose_mul, hDkt, hY.eq, hCinvt, Matrix.mul_assoc]
      _ = ((C : Matrix n n ℝ)⁻¹ * Dk * Y).trace := trace_mul_cycle _ _ _
      _ = (((C : Matrix n n ℝ)⁻¹ * Dk * Y)ᵀ).trace := (trace_transpose _).symm
      _ = (Y * Dk * (C : Matrix n n ℝ)⁻¹).trace := by
            simp only [transpose_mul, hDkt, hY.eq, hCinvt, Matrix.mul_assoc]
      _ = (Dk * ((C : Matrix n n ℝ)⁻¹ * Y)).trace := by
            rw [← Matrix.mul_assoc Dk]
            exact (trace_mul_cycle Dk ((C : Matrix n n ℝ)⁻¹) Y).symm
  have hdiag : (Dk * ((C : Matrix n n ℝ)⁻¹ * Y)).trace = C.diagInvMul Y k := by
    let M : Matrix n n ℝ := (C : Matrix n n ℝ)⁻¹ * Y
    change (Dk * M).trace = M.diag k
    simp only [Dk, trace, diag_apply, Matrix.mul_apply, diagonal_apply, Pi.single_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  rw [ht1, hdiag]
  ring

/-- The horizontal lift of a tangent matrix `Y` at `C`, obtained by subtracting the unique linear
combination of vertical log-scale directions `E_k` orthogonalizing `Y` with respect to
`traceMetric C`. -/
def horizontalLift (C : PosDefMatrix n) (Y : Matrix n n ℝ) : Matrix n n ℝ :=
  Y - ∑ k : n, ((C.scaleInfoMatrix)⁻¹.mulVec (C.diagInvMul Y) k) • C.verticalScaleDir k

theorem horizontalLift_def (C : PosDefMatrix n) (Y : Matrix n n ℝ) :
    C.horizontalLift Y =
      Y - ∑ k : n, ((C.scaleInfoMatrix)⁻¹.mulVec (C.diagInvMul Y) k) • C.verticalScaleDir k := rfl

theorem isSymm_horizontalLift (C : PosDefMatrix n) {Y : Matrix n n ℝ} (hY : Y.IsSymm) :
    (C.horizontalLift Y).IsSymm := by
  rw [horizontalLift_def]
  refine hY.sub ?_
  ext i j
  simp only [transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(C.isSymm_verticalScaleDir k).apply j i]

/-- Bilinearity of `traceMetric C` in the left argument. -/
theorem traceMetric_sub_left (C : PosDefMatrix n) (X₁ X₂ Y : Matrix n n ℝ) :
    traceMetric C (X₁ - X₂) Y = traceMetric C X₁ Y - traceMetric C X₂ Y := by
  simp only [traceMetric_def, Matrix.mul_sub, Matrix.sub_mul, trace_sub]

/-- Bilinearity of `traceMetric C` in the right argument. -/
theorem traceMetric_sub_right (C : PosDefMatrix n) (X Y₁ Y₂ : Matrix n n ℝ) :
    traceMetric C X (Y₁ - Y₂) = traceMetric C X Y₁ - traceMetric C X Y₂ := by
  simp only [traceMetric_def, Matrix.mul_sub, trace_sub]

/-- Linearity of `traceMetric C` for sums in the left argument. -/
theorem traceMetric_sum_left {ι : Type*} (s : Finset ι) (C : PosDefMatrix n)
    (c : ι → ℝ) (X : ι → Matrix n n ℝ) (Y : Matrix n n ℝ) :
    traceMetric C (∑ i ∈ s, c i • X i) Y = ∑ i ∈ s, c i * traceMetric C (X i) Y := by
  simp only [traceMetric_def, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    trace_sum, trace_smul, smul_eq_mul]

/-- Linearity of `traceMetric C` for sums in the right argument. -/
theorem traceMetric_sum_right {ι : Type*} (s : Finset ι) (C : PosDefMatrix n)
    (X : Matrix n n ℝ) (c : ι → ℝ) (Y : ι → Matrix n n ℝ) :
    traceMetric C X (∑ i ∈ s, c i • Y i) = ∑ i ∈ s, c i * traceMetric C X (Y i) := by
  simp only [traceMetric_def, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul]

/-- The horizontal lift `C.horizontalLift Y` is `traceMetric C`-orthogonal to every vertical
log-scale direction `C.verticalScaleDir l`. -/
theorem traceMetric_verticalScaleDir_horizontalLift (C : PosDefMatrix n) (l : n)
    {Y : Matrix n n ℝ} (hY : Y.IsSymm) :
    traceMetric C (C.verticalScaleDir l) (C.horizontalLift Y) = 0 := by
  rw [horizontalLift_def, traceMetric_sub_right,
    traceMetric_verticalScaleDir_right C l hY,
    traceMetric_sum_right]
  simp only [traceMetric_verticalScaleDir]
  let T : Matrix n n ℝ := C.scaleInfoMatrix
  let Tinv : Matrix n n ℝ := T⁻¹
  let q : n → ℝ := C.diagInvMul Y
  change 2 * q l - ∑ k : n, (Tinv.mulVec q k) * (2 * T l k) = 0
  have hsum :
      (∑ k : n, Tinv.mulVec q k * (2 * T l k)) = 2 * (T * Tinv).mulVec q l := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]
  have hTT : T * Tinv = 1 :=
    Matrix.mul_nonsing_inv T (isUnit_iff_isUnit_det T |>.mp (isUnit_scaleInfoMatrix C))
  rw [hTT, Matrix.one_mulVec]
  ring

/-- The quotient-affine inner product equals the ambient affine-invariant inner product of the
horizontal lifts: `g^Q_C(Y₁, Y₂) = G_C(Y₁^hor, Y₂^hor)`. -/
theorem quotientAffineMetric_eq_traceMetric_horizontalLift (C : PosDefMatrix n)
    {Y₁ Y₂ : Matrix n n ℝ} (hY₁ : Y₁.IsSymm) (hY₂ : Y₂.IsSymm) :
    C.quotientAffineMetric Y₁ Y₂ =
      traceMetric C (C.horizontalLift Y₁) (C.horizontalLift Y₂) := by
  let α := (C.scaleInfoMatrix)⁻¹.mulVec (C.diagInvMul Y₁)
  have horth : traceMetric C (∑ k : n, α k • C.verticalScaleDir k) (C.horizontalLift Y₂) = 0 := by
    rw [traceMetric_sum_left]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [traceMetric_verticalScaleDir_horizontalLift C k hY₂, mul_zero]
  have hsplit :
      traceMetric C (C.horizontalLift Y₁) (C.horizontalLift Y₂) =
      traceMetric C Y₁ (C.horizontalLift Y₂) := by
    have hdef : C.horizontalLift Y₁ = Y₁ - ∑ k : n, α k • C.verticalScaleDir k := rfl
    rw [hdef, traceMetric_sub_left, horth, sub_zero]
  rw [hsplit]
  have hdef₂ : C.horizontalLift Y₂ =
      Y₂ - ∑ k : n, ((C.scaleInfoMatrix)⁻¹.mulVec (C.diagInvMul Y₂) k) • C.verticalScaleDir k := rfl
  rw [hdef₂, traceMetric_sub_right, traceMetric_sum_right, quotientAffineMetric_def]
  congr 1
  have hterm : ∀ k : n,
      traceMetric C Y₁ (C.verticalScaleDir k) = 2 * C.diagInvMul Y₁ k := fun k ↦
    (traceMetric_symm C hY₁ (C.isSymm_verticalScaleDir k)).trans
      (traceMetric_verticalScaleDir_right C k hY₁)
  let q₁ : n → ℝ := C.diagInvMul Y₁
  let q₂ : n → ℝ := C.diagInvMul Y₂
  let Tinv : Matrix n n ℝ := (C.scaleInfoMatrix)⁻¹
  change 2 * (q₁ ⬝ᵥ Tinv.mulVec q₂) =
    ∑ k : n, Tinv.mulVec q₂ k * traceMetric C Y₁ (C.verticalScaleDir k)
  simp only [hterm, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦
    (mul_assoc (2 : ℝ) (q₁ k) (Tinv.mulVec q₂ k)).symm.trans
      (mul_comm (2 * q₁ k) (Tinv.mulVec q₂ k))

private lemma invSqrt_mul_invSqrt (C : PosDefMatrix n) :
    (C.invSqrt : Matrix n n ℝ) * (C.invSqrt : Matrix n n ℝ) = (C : Matrix n n ℝ)⁻¹ := by
  refine (Matrix.inv_eq_left_inv (n := n) (α := ℝ) ?_).symm
  calc
    (C.invSqrt : Matrix n n ℝ) * (C.invSqrt : Matrix n n ℝ) * (C : Matrix n n ℝ)
        = (C.invSqrt : Matrix n n ℝ) *
            ((C.invSqrt : Matrix n n ℝ) * (C.sqrt : Matrix n n ℝ)) *
            (C.sqrt : Matrix n n ℝ) := by
          rw [← C.sqrt_mul_sqrt]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [C.invSqrt_mul_sqrt, Matrix.mul_one, C.invSqrt_mul_sqrt]

private lemma invSqrt_transpose (C : PosDefMatrix n) :
    ((C.invSqrt : Matrix n n ℝ))ᵀ = (C.invSqrt : Matrix n n ℝ) := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact C.invSqrt.prop.1.eq

private lemma traceMetric_self_eq_frobNormSq (C : PosDefMatrix n)
    {X : Matrix n n ℝ} (hX : X.IsSymm) :
    traceMetric C X X =
      frobNormSq ((C.invSqrt : Matrix n n ℝ) * X * (C.invSqrt : Matrix n n ℝ)) := by
  let S : Matrix n n ℝ := (C.invSqrt : Matrix n n ℝ) * X * (C.invSqrt : Matrix n n ℝ)
  have hSt : Sᵀ = S := by
    simp only [S, transpose_mul, hX.eq, invSqrt_transpose C, Matrix.mul_assoc]
  rw [frobNormSq_eq_trace_transpose_mul, hSt, traceMetric_def]
  have hmul : S * S =
      (C.invSqrt : Matrix n n ℝ) * (X * (C : Matrix n n ℝ)⁻¹ * X) *
        (C.invSqrt : Matrix n n ℝ) := by
    simp only [S, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (C.invSqrt : Matrix n n ℝ) (C.invSqrt : Matrix n n ℝ),
      invSqrt_mul_invSqrt C]
  rw [hmul, trace_mul_cycle (C.invSqrt : Matrix n n ℝ), invSqrt_mul_invSqrt C]
  simp only [Matrix.mul_assoc]

/-- `traceMetric C X X` is nonnegative for every symmetric matrix `X`. -/
theorem traceMetric_self_nonneg (C : PosDefMatrix n) {X : Matrix n n ℝ} (hX : X.IsSymm) :
    0 ≤ traceMetric C X X := by
  rw [traceMetric_self_eq_frobNormSq C hX]
  exact frobNormSq_nonneg _

/-- `traceMetric C X X = 0` iff `X = 0` for symmetric matrices `X`. -/
theorem traceMetric_self_eq_zero_iff (C : PosDefMatrix n) {X : Matrix n n ℝ} (hX : X.IsSymm) :
    traceMetric C X X = 0 ↔ X = 0 := by
  rw [traceMetric_self_eq_frobNormSq C hX]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, frobNormSq_def]⟩
  have hS0 : (C.invSqrt : Matrix n n ℝ) * X * (C.invSqrt : Matrix n n ℝ) = 0 :=
    (frobNorm_eq_zero_iff _).mp (by rw [frobNorm_def, h, Real.sqrt_zero])
  rw [← Matrix.zero_mul (C.invSqrt : Matrix n n ℝ)] at hS0
  have hS1 := C.invSqrt.prop.isUnit.mul_right_cancel hS0
  rw [← Matrix.mul_zero (C.invSqrt : Matrix n n ℝ)] at hS1
  exact C.invSqrt.prop.isUnit.mul_left_cancel hS1

/-- The quotient-affine quadratic form `g^Q_C(Y, Y)` is nonnegative for every symmetric matrix `Y`.
-/
theorem quotientAffineMetric_nonneg (C : PosDefMatrix n) {Y : Matrix n n ℝ} (hY : Y.IsSymm) :
    0 ≤ C.quotientAffineMetric Y Y := by
  rw [quotientAffineMetric_eq_traceMetric_horizontalLift C hY hY]
  exact traceMetric_self_nonneg C (C.isSymm_horizontalLift hY)

/-- The quotient-affine quadratic form `g^Q_C(Y, Y)` is strictly positive definite on the tangent
space of symmetric hollow matrices at `C : PosDefCorrMatrix n`. -/
theorem quotientAffineMetric_eq_zero_iff (C : PosDefCorrMatrix n) {Y : Matrix n n ℝ}
    (hY : PosDefCorrMatrix.IsTangent Y) :
    (C : PosDefMatrix n).quotientAffineMetric Y Y = 0 ↔ Y = 0 := by
  rw [quotientAffineMetric_eq_traceMetric_horizontalLift (C : PosDefMatrix n) hY.1 hY.1,
    traceMetric_self_eq_zero_iff (C : PosDefMatrix n)
      ((C : PosDefMatrix n).isSymm_horizontalLift hY.1)]
  refine ⟨fun hor0 ↦ ?_, fun h0 ↦ ?_⟩
  · have hsub : Y = ∑ k : n, (((C : PosDefMatrix n).scaleInfoMatrix)⁻¹.mulVec
        ((C : PosDefMatrix n).diagInvMul Y) k) • (C : PosDefMatrix n).verticalScaleDir k :=
      sub_eq_zero.mp hor0
    have hα : ∀ i : n, (((C : PosDefMatrix n).scaleInfoMatrix)⁻¹.mulVec
        ((C : PosDefMatrix n).diagInvMul Y) i) = 0 := by
      intro i
      have hdiag := congr_fun (congr_fun hsub i) i
      rw [hY.2 i] at hdiag
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, verticalScaleDir_apply] at hdiag
      rw [Finset.sum_eq_single i] at hdiag
      · simp only [↓reduceIte, C.diag_eq_one i] at hdiag
        linarith
      · intro k _ hk
        simp [Ne.symm hk]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hsub]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [hα k]
  · simp [horizontalLift_def, diagInvMul_def, h0]

end MetricTensor

end PosDefMatrix

end Matrix

