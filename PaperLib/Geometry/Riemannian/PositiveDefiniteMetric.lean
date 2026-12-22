/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Exponential.Log

import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import TauCeti.Algebra.Order.BigOperators.Sum.ByParts
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.Topology.Instances.Matrix

/-!
# The Affine-Invariant Metric on Positive Definite Real Matrices

This module under standard Lean axioms develops the canonical affine-invariant Riemannian metric
on the cone
`Matrix.PosDefMatrix n` of real symmetric positive definite `n × n` matrices.

The distance between `P, Q : PosDefMatrix n` is defined by
`dist P Q = √(∑ i, ∑ j, (cfc Real.log (P⁻¹/² * Q * P⁻¹/²)) i j ^ 2)`, i.e., the Frobenius norm
of `log (P^(-1/2) Q P^(-1/2))`. The triangle inequality is proved via Weyl/Horn multiplicative
majorization on exterior powers `⋀^k`, taking logarithms to obtain additive majorization, applying
Abel summation by parts (`TauCeti.sum_range_smul_le_sum_range_smul`), and finishing with the
Euclidean triangle inequality (Minkowski).

## Main declarations

* `Matrix.PosDefMatrix`: the cone of real positive definite `n × n` matrices, equipped with
  `One`, `Inv`, `TopologicalSpace`, `MetricSpace`, `ProperSpace`, and `SeparableSpace` instances
  whose metric topology agrees with the induced topology from `Matrix n n ℝ`.
* `Matrix.PosDefMatrix.sqrt`, `Matrix.PosDefMatrix.invSqrt`: symmetric positive definite square
  root and inverse square root, with continuity and congruence identities.
* `Matrix.PosDefMatrix.dist_def`, `Matrix.PosDefMatrix.dist_one_right`,
  `Matrix.PosDefMatrix.dist_one_right_eq_frobNorm`: affine-invariant distance formulas.
* `Matrix.PosDefMatrix.dist_congr`: congruence invariance `d(Aᵀ P A, Aᵀ Q A) = d(P, Q)`.
* `Matrix.PosDefMatrix.dist_inv`: inversion isometry `d(P⁻¹, Q⁻¹) = d(P, Q)`.
* `Matrix.PosDefMatrix.le_dist_inv_mul_transpose_one`,
  `Matrix.PosDefMatrix.dist_inv_mul_transpose_one_le`: singular-value comparison for
  `(A * Aᵀ)⁻¹` in terms of `max ‖A‖ ‖A⁻¹‖`.
* `Matrix.PosDefMatrix.traceMetric`, `Matrix.PosDefMatrix.geodesic`,
  `Matrix.PosDefMatrix.geodesic_speed`: the trace Riemannian inner product
  `⟨X, Y⟩_Q = (Q⁻¹ * X * Q⁻¹ * Y).trace` and constant-speed geodesics.
* Nontrivial witnesses on `PosDefMatrix (Fin 2)`.

## References

* Armine Bagyan, Donald Richards, *Hoffmann-J{\o}rgensen Inequalities for Random Walks on the
  Cone of Positive Definite Matrices*, arXiv:2206.10138 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Matrix
open scoped MatrixOrder

namespace Matrix

/-- The cone of real symmetric positive definite `n × n` matrices. Bundled as a two-field structure
rather than a bare `Subtype` so its affine-invariant `MetricSpace` does not collide with
`Subtype.pseudoMetricSpace` when `Matrix.Norms.L2Operator` is open. -/
@[ext]
structure PosDefMatrix (n : Type*) where
  /-- The underlying `n × n` real matrix. -/
  val : Matrix n n ℝ
  /-- Proof that `val` is symmetric positive definite. -/
  prop : val.PosDef

namespace PosDefMatrix

/-! ### 1. Basic algebraic & Frobenius utilities -/

section Algebraic

instance {n : Type*} : CoeOut (PosDefMatrix n) (Matrix n n ℝ) := ⟨PosDefMatrix.val⟩

@[simp]
theorem coe_mk {n : Type*} (Q : Matrix n n ℝ) (hQ : Q.PosDef) :
    ((⟨Q, hQ⟩ : PosDefMatrix n) : Matrix n n ℝ) = Q := rfl

instance {n : Type*} : TopologicalSpace (PosDefMatrix n) :=
  TopologicalSpace.induced PosDefMatrix.val inferInstance

/-- The embedding `PosDefMatrix n → Matrix n n ℝ` into the ambient matrix space. -/
theorem isEmbedding_coe {n : Type*} :
    Topology.IsEmbedding (PosDefMatrix.val : PosDefMatrix n → Matrix n n ℝ) :=
  ⟨⟨rfl⟩, fun _ _ ↦ PosDefMatrix.ext⟩

/-- For finite index types `n`, `PosDefMatrix n` is separable as a subspace of `Matrix n n ℝ`. -/
instance instSeparableSpace {n : Type*} [Finite n] :
    TopologicalSpace.SeparableSpace (PosDefMatrix n) := by
  have : SecondCountableTopology (PosDefMatrix n) :=
    (isEmbedding_coe (n := n)).isInducing.secondCountableTopology
  exact TopologicalSpace.SecondCountableTopology.to_separableSpace

instance {n : Type*} [DecidableEq n] : One (PosDefMatrix n) := ⟨⟨1, PosDef.one⟩⟩

@[simp]
theorem coe_one {n : Type*} [DecidableEq n] :
    ((1 : PosDefMatrix n) : Matrix n n ℝ) = 1 := rfl

instance {n : Type*} [Fintype n] [DecidableEq n] : Inv (PosDefMatrix n) :=
  ⟨fun Q ↦ ⟨(Q : Matrix n n ℝ)⁻¹, Q.prop.inv⟩⟩

@[simp]
theorem coe_inv {n : Type*} [Fintype n] [DecidableEq n] (Q : PosDefMatrix n) :
    ((Q⁻¹ : PosDefMatrix n) : Matrix n n ℝ) = (Q : Matrix n n ℝ)⁻¹ := rfl

/-- The squared Frobenius norm of a real matrix `A`, written directly as the entrywise sum of
squares without committing to a scoped `Norm` instance on `Matrix`. -/
def frobNormSq {n : Type*} [Fintype n] (A : Matrix n n ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

/-- The Frobenius norm of a real matrix `A`. -/
def frobNorm {n : Type*} [Fintype n] (A : Matrix n n ℝ) : ℝ := √(frobNormSq A)

theorem frobNormSq_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    frobNormSq A = ∑ i, ∑ j, A i j ^ 2 := rfl

theorem frobNorm_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    frobNorm A = √(frobNormSq A) := rfl

@[simp]
theorem frobNorm_nonneg {n : Type*} [Fintype n] (A : Matrix n n ℝ) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

@[simp]
theorem frobNormSq_nonneg {n : Type*} [Fintype n] (A : Matrix n n ℝ) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
theorem frobNorm_sq {n : Type*} [Fintype n] (A : Matrix n n ℝ) : frobNorm A ^ 2 = frobNormSq A :=
  Real.sq_sqrt (frobNormSq_nonneg A)

@[simp]
theorem frobNorm_zero {n : Type*} [Fintype n] : frobNorm (0 : Matrix n n ℝ) = 0 := by
  simp [frobNorm_def, frobNormSq_def]

@[simp]
theorem frobNorm_neg {n : Type*} [Fintype n] (A : Matrix n n ℝ) : frobNorm (-A) = frobNorm A := by
  simp [frobNorm_def, frobNormSq_def]

theorem frobNorm_eq_zero_iff {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    frobNorm A = 0 ↔ A = 0 := by
  rw [frobNorm_def, Real.sqrt_eq_zero (frobNormSq_nonneg A), frobNormSq_def]
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ by simp [h]⟩
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp h i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ sq_nonneg _)).mp hi j (Finset.mem_univ j))

theorem frobNormSq_eq_trace_transpose_mul {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    frobNormSq A = (Aᵀ * A).trace := by
  simp only [frobNormSq_def, trace, diag_apply, Matrix.mul_apply, transpose_apply, sq]
  exact Finset.sum_comm

private lemma frobNorm_smul {n : Type*} [Fintype n] {c : ℝ} (hc : 0 ≤ c) (M : Matrix n n ℝ) :
    frobNorm (c • M) = c * frobNorm M := by
  rw [frobNorm_def, frobNorm_def, frobNormSq_def, frobNormSq_def]
  have hsum : (∑ i, ∑ j, (c • M) i j ^ 2) = c ^ 2 * ∑ i, ∑ j, M i j ^ 2 := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

end Algebraic

/-! ### 2. Spectral, square-root, and CFC identities -/

section Spectral

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma frobNorm_conj_orthogonal (U : Matrix.unitaryGroup n ℝ) (A : Matrix n n ℝ) :
    frobNorm ((U : Matrix n n ℝ)ᵀ * A * (U : Matrix n n ℝ)) = frobNorm A := by
  have hU : (U : Matrix n n ℝ) * (U : Matrix n n ℝ)ᵀ = 1 := by
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self U
  rw [frobNorm_def, frobNorm_def, frobNormSq_eq_trace_transpose_mul,
    frobNormSq_eq_trace_transpose_mul]
  congr 1
  have hmul : ((U : Matrix n n ℝ)ᵀ * A * (U : Matrix n n ℝ))ᵀ *
        ((U : Matrix n n ℝ)ᵀ * A * (U : Matrix n n ℝ)) =
      (U : Matrix n n ℝ)ᵀ * (Aᵀ * A) * (U : Matrix n n ℝ) := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Matrix n n ℝ) (U : Matrix n n ℝ)ᵀ, hU, Matrix.one_mul]
  rw [hmul, trace_mul_cycle, hU, Matrix.one_mul]

private lemma frobNormSq_isHermitian_cfc {B : Matrix n n ℝ} (hB : B.IsHermitian) (f : ℝ → ℝ) :
    frobNormSq (cfc f B) = ∑ i, f (hB.eigenvalues i) ^ 2 := by
  have hc : (cfc f B).IsHermitian := cfc_predicate f B
  have hsq : (cfc f B)ᵀ * cfc f B = cfc (fun x ↦ f x ^ 2) B := by
    rw [← conjTranspose_eq_transpose_of_trivial, hc.eq,
      ← cfc_mul f f B (B.finite_real_spectrum.continuousOn _)
        (B.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun x _ ↦ (sq (f x)).symm
  rw [frobNormSq_eq_trace_transpose_mul, hsq, Matrix.IsHermitian.trace_cfc hB]
  simp

private lemma frobNorm_cfc_log_eq_eigenvalues₀ {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    frobNorm (cfc Real.log B) =
      √(∑ i : Fin (Fintype.card n), Real.log (hB.eigenvalues₀ i) ^ 2) := by
  rw [frobNorm_def, frobNormSq_isHermitian_cfc hB]
  congr 1
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [IsHermitian.eigenvalues, e]

private lemma isHermitian_rpow {P : Matrix n n ℝ} (hP : P.PosDef) (s : ℝ) :
    (P ^ s).IsHermitian := by
  open scoped Matrix.Norms.L2Operator in
  exact isHermitian_iff_isSelfAdjoint.mpr (hP.isStrictlyPositive.rpow P s).isSelfAdjoint

private lemma transpose_rpow {P : Matrix n n ℝ} (hP : P.PosDef) (s : ℝ) :
    (P ^ s)ᵀ = P ^ s := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact (isHermitian_rpow hP s).eq

private lemma posDef_rpow {P : Matrix n n ℝ} (hP : P.PosDef) (s : ℝ) :
    (P ^ s).PosDef := by
  open scoped Matrix.Norms.L2Operator in
  exact isStrictlyPositive_iff_posDef.mp (hP.isStrictlyPositive.rpow P s)

/-- The symmetric positive definite square root `Q^(1/2)` of `Q : PosDefMatrix n`. -/
def sqrt (Q : PosDefMatrix n) : PosDefMatrix n :=
  ⟨(Q : Matrix n n ℝ) ^ (1 / 2 : ℝ), by
    open scoped Matrix.Norms.L2Operator in
    exact isStrictlyPositive_iff_posDef.mp (Q.prop.isStrictlyPositive.rpow _ _)⟩

/-- The symmetric positive definite inverse square root `Q^(-1/2)` of `Q : PosDefMatrix n`. -/
def invSqrt (Q : PosDefMatrix n) : PosDefMatrix n :=
  ⟨(Q : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)), by
    open scoped Matrix.Norms.L2Operator in
    exact isStrictlyPositive_iff_posDef.mp (Q.prop.isStrictlyPositive.rpow _ _)⟩

@[simp]
theorem coe_sqrt (Q : PosDefMatrix n) :
    (Q.sqrt : Matrix n n ℝ) = (Q : Matrix n n ℝ) ^ (1 / 2 : ℝ) := rfl

@[simp]
theorem coe_invSqrt (Q : PosDefMatrix n) :
    (Q.invSqrt : Matrix n n ℝ) = (Q : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) := rfl

/-- The square root map `Q ↦ Q^(1/2)` is continuous on `PosDefMatrix n`. -/
theorem continuous_sqrt : Continuous (sqrt : PosDefMatrix n → PosDefMatrix n) := by
  open scoped Matrix.Norms.L2Operator in
  exact (isEmbedding_coe (n := n)).continuous_iff.mpr <|
    (Matrix.contDiffOn_rpow (n := n) (𝕜 := ℝ) (k := 0) (1 / 2 : ℝ)).continuousOn.comp_continuous
      continuous_induced_dom fun P ↦ P.prop

/-- The inverse square root map `Q ↦ Q^(-1/2)` is continuous on `PosDefMatrix n`. -/
theorem continuous_invSqrt : Continuous (invSqrt : PosDefMatrix n → PosDefMatrix n) := by
  open scoped Matrix.Norms.L2Operator in
  exact (isEmbedding_coe (n := n)).continuous_iff.mpr <|
    (Matrix.contDiffOn_rpow (n := n) (𝕜 := ℝ) (k := 0) (-(1 / 2 : ℝ))).continuousOn.comp_continuous
      continuous_induced_dom fun P ↦ P.prop

private lemma rpow_half_mul_rpow_half {P : Matrix n n ℝ} (hP : P.PosDef) :
    P ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) = P := by
  open scoped Matrix.Norms.L2Operator in
  rw [← CFC.rpow_add hP.isUnit]; norm_num; exact CFC.rpow_one P hP.posSemidef.nonneg

private lemma rpow_neg_half_mul_rpow_half {P : Matrix n n ℝ} (hP : P.PosDef) :
    P ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ) = 1 := by
  open scoped Matrix.Norms.L2Operator in
  exact CFC.rpow_neg_mul_rpow (1 / 2 : ℝ) hP.isStrictlyPositive

private lemma rpow_half_mul_rpow_neg_half {P : Matrix n n ℝ} (hP : P.PosDef) :
    P ^ (1 / 2 : ℝ) * P ^ (-(1 / 2 : ℝ)) = 1 := by
  open scoped Matrix.Norms.L2Operator in
  exact CFC.rpow_mul_rpow_neg (1 / 2 : ℝ) hP.isStrictlyPositive

private lemma rpow_neg_half_mul_self_mul_rpow_neg_half {P : Matrix n n ℝ} (hP : P.PosDef) :
    P ^ (-(1 / 2 : ℝ)) * P * P ^ (-(1 / 2 : ℝ)) = 1 := by
  open scoped Matrix.Norms.L2Operator in
  have h1 : P ^ (-(1 / 2 : ℝ)) * P = P ^ (1 / 2 : ℝ) := by
    conv_lhs => rhs; rw [← CFC.rpow_one P hP.posSemidef.nonneg]
    rw [← CFC.rpow_add hP.isUnit]; norm_num
  rw [h1]; exact CFC.rpow_mul_rpow_neg (1 / 2 : ℝ) hP.isStrictlyPositive

private lemma rpow_neg_half_sq_eq_inv {P : Matrix n n ℝ} (hP : P.PosDef) :
    P ^ (-(1 / 2 : ℝ)) * P ^ (-(1 / 2 : ℝ)) = P⁻¹ := by
  open scoped Matrix.Norms.L2Operator in
  rw [← CFC.rpow_add hP.isUnit, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
    ← hP.isUnit.unit_spec, CFC.rpow_neg_one_eq_inv hP.isUnit.unit, coe_units_inv]

private lemma rpow_inv_neg_half_eq_rpow_half {P : Matrix n n ℝ} (hP : P.PosDef) :
    (P⁻¹) ^ (-(1 / 2 : ℝ)) = P ^ (1 / 2 : ℝ) := by
  open scoped Matrix.Norms.L2Operator in
  let u := hP.isUnit.unit
  have huinv : ((↑u⁻¹ : Matrix n n ℝ)) = P⁻¹ := coe_units_inv u
  rw [← huinv, ← CFC.rpow_neg u (-(1 / 2 : ℝ)) hP.posSemidef.nonneg]; simp [u]

private lemma rpow_half_conj_rpow_neg_half {P : Matrix n n ℝ} (hP : P.PosDef) (Q : Matrix n n ℝ) :
    P ^ (1 / 2 : ℝ) * (P ^ (-(1 / 2 : ℝ)) * Q * P ^ (-(1 / 2 : ℝ))) * P ^ (1 / 2 : ℝ) = Q := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (P ^ (1 / 2 : ℝ)) (P ^ (-(1 / 2 : ℝ))),
    rpow_half_mul_rpow_neg_half hP, Matrix.one_mul,
    rpow_neg_half_mul_rpow_half hP, Matrix.mul_one]

/-- `Q.sqrt * Q.sqrt = Q` as matrices. -/
theorem sqrt_mul_sqrt (Q : PosDefMatrix n) :
    (Q.sqrt : Matrix n n ℝ) * (Q.sqrt : Matrix n n ℝ) = (Q : Matrix n n ℝ) :=
  rpow_half_mul_rpow_half Q.prop

/-- `Q.invSqrt * Q.sqrt = 1` as matrices. -/
theorem invSqrt_mul_sqrt (Q : PosDefMatrix n) :
    (Q.invSqrt : Matrix n n ℝ) * (Q.sqrt : Matrix n n ℝ) = 1 :=
  rpow_neg_half_mul_rpow_half Q.prop

/-- `Q.sqrt * Q.invSqrt = 1` as matrices. -/
theorem sqrt_mul_invSqrt (Q : PosDefMatrix n) :
    (Q.sqrt : Matrix n n ℝ) * (Q.invSqrt : Matrix n n ℝ) = 1 :=
  rpow_half_mul_rpow_neg_half Q.prop

private lemma eigenvalues₀_pos {P : Matrix n n ℝ} (hP : P.PosDef) (i : Fin (Fintype.card n)) :
    0 < hP.1.eigenvalues₀ i := by
  let eqv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have heq : hP.1.eigenvalues₀ i = hP.1.eigenvalues (eqv i) := by
    simp [IsHermitian.eigenvalues, eqv]
  exact heq ▸ hP.eigenvalues_pos (eqv i)

private lemma cfc_log_conj_orthogonal (U : Matrix.unitaryGroup n ℝ) {B : Matrix n n ℝ}
    (hB : B.IsHermitian) :
    cfc Real.log ((U : Matrix n n ℝ)ᵀ * B * (U : Matrix n n ℝ)) =
      (U : Matrix n n ℝ)ᵀ * cfc Real.log B * (U : Matrix n n ℝ) := by
  have hU : (U : Matrix n n ℝ) * (U : Matrix n n ℝ)ᵀ = 1 := by
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self U
  have hU' : (U : Matrix n n ℝ)ᵀ * (U : Matrix n n ℝ) = 1 := by
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self U
  have hB' : ((U : Matrix n n ℝ)ᵀ * B * (U : Matrix n n ℝ)).IsHermitian := by
    simpa [star_eq_conjTranspose] using isHermitian_conjTranspose_mul_mul (U : Matrix n n ℝ) hB
  have hint : ((U : Matrix n n ℝ)ᵀ * B * (U : Matrix n n ℝ)) * (U : Matrix n n ℝ)ᵀ =
      (U : Matrix n n ℝ)ᵀ * B := by simp only [Matrix.mul_assoc, hU, Matrix.mul_one]
  rw [← Matrix.mul_one (cfc Real.log _), ← hU', ← Matrix.mul_assoc,
    Matrix.IsHermitian.cfc_mul_eq_mul_cfc hB' hB hint Real.log]

private lemma cfc_log_inv {B : Matrix n n ℝ} (hB : B.PosDef) :
    cfc Real.log B⁻¹ = -cfc Real.log B := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  have hinv : B⁻¹ = B ^ (-1 : ℝ) := by
    rw [← hB.isUnit.unit_spec, CFC.rpow_neg_one_eq_inv hB.isUnit.unit, coe_units_inv]
  rw [hinv, hB.rpow_eq_exp_smul_cfc_log (-1 : ℝ), neg_one_smul]
  exact IsHermitian.cfc_log_exp
    (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log B)).neg

end Spectral

/-! ### 3. Weyl/Horn exterior-power majorization and Frobenius log-triangle inequality -/

section Majorization

open scoped RealInnerProductSpace

private def exteriorPowerEquiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (k : ℕ) (U : E ≃ₗᵢ[ℝ] E) :
    ⋀[ℝ]^k E ≃ₗᵢ[ℝ] ⋀[ℝ]^k E where
  toLinearEquiv := LinearEquiv.ofLinearMap (exteriorPower.map k (U : E →ₗ[ℝ] E))
    (exteriorPower.map k (U.symm : E →ₗ[ℝ] E))
    (by
      rw [← exteriorPower.map_comp,
        show (U : E →ₗ[ℝ] E) ∘ₗ (U.symm : E →ₗ[ℝ] E) = LinearMap.id by ext x; simp,
        exteriorPower.map_id])
    (by
      rw [← exteriorPower.map_comp,
        show (U.symm : E →ₗ[ℝ] E) ∘ₗ (U : E →ₗ[ℝ] E) = LinearMap.id by ext x; simp,
        exteriorPower.map_id])
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    exact exteriorPower.inner_map_map U.toLinearIsometry x x

private lemma exteriorPower_map_toLin_diagonal_basis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ E) (d : Fin m → ℝ) (k : ℕ)
    (s : Set.powersetCard (Fin m) k) :
    exteriorPower.map k (Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal d))
      (b.exteriorPower k s) = (∏ i ∈ s.val, d i) • b.exteriorPower k s := by
  let D := Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal d)
  have hb : (b.exteriorPower k s : ⋀[ℝ]^k E) = exteriorPower.ιMulti_family ℝ k b s := by
    change ((b.exteriorPower k).toBasis s : ⋀[ℝ]^k E) = _
    rw [OrthonormalBasis.toBasis_exteriorPower, exteriorPower.basis_apply,
      OrthonormalBasis.coe_toBasis]
  rw [hb, exteriorPower.map_apply_ιMulti_family]
  dsimp [exteriorPower.ιMulti_family]
  have hcomp : (D ∘ b) ∘ (Set.powersetCard.ofFinEmbEquiv.symm s) =
      fun j : Fin k ↦ d (Set.powersetCard.ofFinEmbEquiv.symm s j) •
        (b ∘ (Set.powersetCard.ofFinEmbEquiv.symm s)) j := by
    funext j; simp [D]
  rw [hcomp, (exteriorPower.ιMulti ℝ k).map_smul_univ]
  congr 1
  refine Finset.prod_bij (fun j _ ↦ Set.powersetCard.ofFinEmbEquiv.symm s j)
    (fun j _ ↦ by
      rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]; exact Finset.orderEmbOfFin_mem s.val
        s.property j)
    (fun _ _ _ _ h ↦ by simpa using h) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨j, hj⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i).mpr hi
  exact ⟨j, Finset.mem_univ j, hj⟩

private lemma norm_exteriorPower_map_toLin_diagonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ E) {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hanti : Antitone d) {k : ℕ} (hk : k ≤ m) :
    ‖(exteriorPower.map k
        (Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal d))).toContinuousLinearMap‖ =
      ∏ i : Fin k, d (Fin.castLE hk i) := by
  let D := Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal d)
  let e := b.exteriorPower k
  let M : ℝ := ∏ i : Fin k, d (Fin.castLE hk i)
  have hM : 0 ≤ M := Finset.prod_nonneg fun _ _ ↦ hd _
  have hprod (s : Set.powersetCard (Fin m) k) : ∏ i ∈ s.val, d i ≤ M := by
    let φ : Fin k ↪o Fin m := s.val.orderEmbOfFin s.property
    have hbij : ∏ i ∈ s.val, d i = ∏ j : Fin k, d (φ j) :=
      (Finset.prod_bij (fun j _ ↦ φ j) (fun j _ ↦ Finset.orderEmbOfFin_mem s.val s.property j)
        (fun _ _ _ _ h ↦ φ.injective h) (fun i hi ↦ by
          obtain ⟨j, hj⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i).mpr hi
          exact ⟨j, Finset.mem_univ j, by
            simpa [Set.powersetCard.ofFinEmbEquiv_symm_apply] using hj⟩)
        (fun _ _ ↦ rfl)).symm
    rw [hbij]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ hd _) fun j _ ↦ hanti (Fin.le_def.mpr ?_)
    have hmono : StrictMono (fun t : ℕ ↦ if h : t < k then (φ ⟨t, h⟩ : ℕ) else m + t) := by
      intro a b hab
      by_cases hb : b < k
      · have ha : a < k := hab.trans hb
        have hlt : (⟨a, ha⟩ : Fin k) < ⟨b, hb⟩ := Fin.mk_lt_mk.mpr hab
        simpa [ha, hb] using φ.strictMono hlt
      · by_cases ha : a < k
        · simp only [ha, hb, dite_true, dite_false]
          exact lt_of_lt_of_le (φ ⟨a, ha⟩).isLt (Nat.le_add_right m b)
        · simp only [ha, hb, dite_false]; omega
    simpa [j.isLt] using hmono.id_le j.val
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ hM fun x ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg x)), mul_pow]
    have hx : x = ∑ s, (e.repr x).ofLp s • e s := by
      simpa [OrthonormalBasis.repr_apply_apply] using (e.sum_repr' x).symm
    have hnorm_sq (c : Set.powersetCard (Fin m) k → ℝ) :
        ‖∑ s, c s • e s‖ ^ 2 = ∑ s, c s ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single s (fun t _ ht ↦ by
        rw [real_inner_smul_left, real_inner_smul_right, e.orthonormal.inner_eq_zero ht.symm,
          mul_zero, mul_zero]) (by simp),
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, e.norm_eq_one s,
        one_pow, mul_one, sq]
    have hDx : exteriorPower.map k D x =
        ∑ s, ((∏ i ∈ s.val, d i) * (e.repr x).ofLp s) • e s := by
      conv_lhs => rw [hx, map_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [map_smul, exteriorPower_map_toLin_diagonal_basis b d k s, smul_smul, mul_comm]
    have hDx_norm : ‖(exteriorPower.map k D).toContinuousLinearMap x‖ ^ 2 =
        ∑ s, ((∏ i ∈ s.val, d i) * (e.repr x).ofLp s) ^ 2 := by
      change ‖exteriorPower.map k D x‖ ^ 2 = _; rw [hDx, hnorm_sq]
    have hx_norm : ‖x‖ ^ 2 = ∑ s, (e.repr x).ofLp s ^ 2 := by conv_lhs => rw [hx, hnorm_sq]
    rw [hDx_norm, hx_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ hd _) (hprod s) 2) (sq_nonneg _)
  · have hs₀Card : (Finset.univ.image (Fin.castLE hk)).card = k := by
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_fin]
    let s₀ : Set.powersetCard (Fin m) k := ⟨Finset.univ.image (Fin.castLE hk), hs₀Card⟩
    have hmap := ContinuousLinearMap.le_opNorm
      (exteriorPower.map k D).toContinuousLinearMap (e s₀)
    rw [e.norm_eq_one s₀, mul_one, LinearMap.coe_toContinuousLinearMap',
      exteriorPower_map_toLin_diagonal_basis b d k s₀, norm_smul, e.norm_eq_one s₀, mul_one,
      Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ hd _),
      Finset.prod_image (fun _ _ _ _ h ↦ Fin.castLE_injective hk h)] at hmap
    exact hmap

private lemma opNorm_comp_linearIsometryEquiv_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (A B : F ≃ₗᵢ[ℝ] F) (L : F →L[ℝ] F) :
    ‖A.toContinuousLinearEquiv.toContinuousLinearMap ∘L L ∘L
      B.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ ‖L‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul_of_nonneg_right A.toLinearIsometry.norm_toContinuousLinearMap_le
      (norm_nonneg _)).trans <| by
      rw [one_mul]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        (mul_le_mul_of_nonneg_left B.toLinearIsometry.norm_toContinuousLinearMap_le
          (norm_nonneg _)).trans_eq (mul_one _)

private lemma norm_exteriorPower_map_eq_prod_singularValues {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E)
    {k : ℕ} (hk : k ≤ Module.finrank ℝ E) :
    ‖(exteriorPower.map k T).toContinuousLinearMap‖ = ∏ i ∈ Finset.range k, T.singularValues i := by
  let b := (stdOrthonormalBasis ℝ E).reindex
    (Fintype.equivFinOfCardEq (Fintype.card_fin (Module.finrank ℝ E)))
  obtain ⟨U, V, hT⟩ := T.exists_linearIsometryEquiv_eq_comp_toLin_diagonal_comp b
  let D := Matrix.toLin b.toBasis b.toBasis
    (Matrix.diagonal fun i : Fin (Module.finrank ℝ E) ↦ T.singularValues i)
  let eU := exteriorPowerEquiv k U
  let eV := exteriorPowerEquiv k V
  have hcomp : (exteriorPower.map k T).toContinuousLinearMap =
      eU.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (exteriorPower.map k D).toContinuousLinearMap ∘L
        eV.toContinuousLinearEquiv.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hmap : exteriorPower.map k T =
        exteriorPower.map k (U : E →ₗ[ℝ] E) ∘ₗ exteriorPower.map k D ∘ₗ
          exteriorPower.map k (V : E →ₗ[ℝ] E) := by
      rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]; exact congrArg _ hT
    exact LinearMap.congr_fun hmap x
  have hinv : (exteriorPower.map k D).toContinuousLinearMap =
      eU.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (exteriorPower.map k T).toContinuousLinearMap ∘L
        eV.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hD : D = (U.symm : E →ₗ[ℝ] E) ∘ₗ T ∘ₗ (V.symm : E →ₗ[ℝ] E) := by
      ext y
      have hy : T (V.symm y) = U (D y) := by
        simpa [LinearMap.comp_apply] using LinearMap.congr_fun hT (V.symm y)
      simp [LinearMap.comp_apply, hy]
    have hmap : exteriorPower.map k D =
        exteriorPower.map k (U.symm : E →ₗ[ℝ] E) ∘ₗ exteriorPower.map k T ∘ₗ
          exteriorPower.map k (V.symm : E →ₗ[ℝ] E) := by
      rw [← exteriorPower.map_comp, ← exteriorPower.map_comp, ← hD]
    exact LinearMap.congr_fun hmap x
  have hnorm : ‖(exteriorPower.map k T).toContinuousLinearMap‖ =
      ‖(exteriorPower.map k D).toContinuousLinearMap‖ :=
    le_antisymm (hcomp ▸ opNorm_comp_linearIsometryEquiv_le eU eV _)
      (hinv ▸ opNorm_comp_linearIsometryEquiv_le eU.symm eV.symm _)
  rw [hnorm, norm_exteriorPower_map_toLin_diagonal b (fun i ↦ T.singularValues_nonneg i)
    (fun _ _ hij ↦ T.singularValues_antitone (Fin.val_le_of_le hij)) hk]
  exact Fin.prod_univ_eq_prod_range (fun j ↦ T.singularValues j) k

private lemma prod_singularValues_comp_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (S T : E →ₗ[ℝ] E)
    {k : ℕ} (hk : k ≤ Module.finrank ℝ E) :
    ∏ i ∈ Finset.range k, (S ∘ₗ T).singularValues i ≤
      (∏ i ∈ Finset.range k, S.singularValues i) * (∏ i ∈ Finset.range k, T.singularValues i) := by
  rw [← norm_exteriorPower_map_eq_prod_singularValues (S ∘ₗ T) hk,
    ← norm_exteriorPower_map_eq_prod_singularValues S hk,
    ← norm_exteriorPower_map_eq_prod_singularValues T hk]
  have hcomp : (exteriorPower.map k (S ∘ₗ T)).toContinuousLinearMap =
      (exteriorPower.map k S).toContinuousLinearMap ∘L
        (exteriorPower.map k T).toContinuousLinearMap := by
    ext x; simp [exteriorPower.map_comp]
  exact hcomp ▸ ContinuousLinearMap.opNorm_comp_le _ _

private lemma prod_singularValues_comp_finrank {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (S T : E →ₗ[ℝ] E) :
    ∏ i ∈ Finset.range (Module.finrank ℝ E), (S ∘ₗ T).singularValues i =
      (∏ i ∈ Finset.range (Module.finrank ℝ E), S.singularValues i) *
        (∏ i ∈ Finset.range (Module.finrank ℝ E), T.singularValues i) := by
  rw [← LinearMap.normDet_eq_prod_singularValues, ← LinearMap.normDet_eq_prod_singularValues,
    ← LinearMap.normDet_eq_prod_singularValues]
  exact LinearMap.normDet_comp_of_finrank_eq T S rfl

private lemma posDef_toEuclideanLin_singularValues {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosDef) (i : Fin (Fintype.card n)) :
    X.toEuclideanLin.singularValues i = hX.1.eigenvalues₀ i := by
  have hm : Module.finrank ℝ (EuclideanSpace ℝ n) = Fintype.card n := finrank_euclideanSpace
  let hS := isSymmetric_toEuclideanLin_iff.mpr hX.1
  let e : OrthonormalBasis (Fin (Fintype.card n)) ℝ (EuclideanSpace ℝ n) := hS.eigenvectorBasis hm
  have heig (j : Fin (Fintype.card n)) :
      (LinearMap.adjoint X.toEuclideanLin ∘ₗ X.toEuclideanLin) (e j) =
        (hX.1.eigenvalues₀ j ^ 2) • e j := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, hX.1.eq, LinearMap.comp_apply]
    have hj : X.toEuclideanLin (e j) = hX.1.eigenvalues₀ j • e j := hS.apply_eigenvectorBasis hm j
    rw [hj, map_smul, hj, smul_smul, sq]
  have hanti : Antitone fun j ↦ hX.1.eigenvalues₀ j ^ 2 := fun _ _ hab ↦
    pow_le_pow_left₀ (eigenvalues₀_pos hX _).le (hX.1.eigenvalues₀_antitone hab) 2
  exact (sq_eq_sq₀ (X.toEuclideanLin.singularValues_nonneg _) (eigenvalues₀_pos hX i).le).mp
    (X.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hanti heig i)

private lemma cfc_log_sq_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosDef) :
    cfc Real.log (X * X) = (2 : ℝ) • cfc Real.log X := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  have hsq : X * X = X ^ (2 : ℝ) := by
    conv_lhs => rw [← CFC.rpow_one X hX.posSemidef.nonneg]
    rw [← CFC.rpow_add hX.isUnit]; norm_num
  rw [hsq, hX.rpow_eq_exp_smul_cfc_log (2 : ℝ)]
  exact IsHermitian.cfc_log_exp
    ((isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log X)).smul
      (IsSelfAdjoint.of_nonneg (by norm_num : (0 : ℝ) ≤ 2)))

private lemma frobNorm_cfc_log_mul_sq_mul_le {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ} (hX : X.PosDef) (hY : Y.PosDef) :
    frobNorm (cfc Real.log (X * (Y * Y) * X)) ≤
      frobNorm (cfc Real.log (X * X)) + frobNorm (cfc Real.log (Y * Y)) := by
  let m := Fintype.card n
  by_cases hm : m = 0
  · have : IsEmpty n := Fintype.card_eq_zero_iff.mp hm
    simp [frobNorm_def, frobNormSq_def]
  have hXY_pos : (X * (Y * Y) * X).PosDef := by
    have hY2 : (Y * Y).PosDef := by
      simpa only [← conjTranspose_eq_transpose_of_trivial, hY.1.eq] using
        PosDef.mul_conjTranspose_self Y (vecMul_injective_of_isUnit hY.isUnit)
    simpa only [← conjTranspose_eq_transpose_of_trivial, hX.1.eq] using
      hY2.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hX.isUnit)
  let P := X.toEuclideanLin
  let Q := Y.toEuclideanLin
  have hQP_sq (i : Fin m) : (Q ∘ₗ P).singularValues i ^ 2 = hXY_pos.1.eigenvalues₀ i := by
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ n) = m := finrank_euclideanSpace
    rw [(Q ∘ₗ P).sq_singularValues_fin hfin i]
    have hG : LinearMap.adjoint (Q ∘ₗ P) ∘ₗ (Q ∘ₗ P) = (X * (Y * Y) * X).toEuclideanLin := by
      rw [LinearMap.adjoint_comp, ← toEuclideanLin_conjTranspose_eq_adjoint,
        ← toEuclideanLin_conjTranspose_eq_adjoint, hX.1.eq, hY.1.eq]
      simp only [P, Q, toEuclideanLin, ← toLpLin_mul_same, Matrix.mul_assoc]
    change (Q ∘ₗ P).isSymmetric_adjoint_comp_self.eigenvalues hfin i =
      (isSymmetric_toEuclideanLin_iff.mpr hXY_pos.1).eigenvalues hfin i
    congr 2
  have hQP_pos (i : Fin m) : 0 < (Q ∘ₗ P).singularValues i :=
    lt_of_le_of_ne ((Q ∘ₗ P).singularValues_nonneg i) fun h0 ↦
      (hQP_sq i ▸ eigenvalues₀_pos hXY_pos i).ne (by rw [← h0, zero_pow two_ne_zero])
  have hP_pos (i : Fin m) : 0 < P.singularValues i :=
    posDef_toEuclideanLin_singularValues hX i ▸ eigenvalues₀_pos hX i
  have hQ_pos (i : Fin m) : 0 < Q.singularValues i :=
    posDef_toEuclideanLin_singularValues hY i ▸ eigenvalues₀_pos hY i
  let u : ℕ → ℝ := fun i ↦ if i < m then Real.log ((Q ∘ₗ P).singularValues i) else 0
  let x : ℕ → ℝ := fun i ↦ if i < m then Real.log (P.singularValues i) else 0
  let y : ℕ → ℝ := fun i ↦ if i < m then Real.log (Q.singularValues i) else 0
  let v : ℕ → ℝ := fun i ↦ y i + x i
  have hlog_u {k : ℕ} (hk : k ≤ m) :
      Real.log (∏ i ∈ Finset.range k, (Q ∘ₗ P).singularValues i) = ∑ i ∈ Finset.range k, u i := by
    rw [Real.log_prod fun i hi ↦ by
      simpa using (hQP_pos ⟨i, (Finset.mem_range.mp hi).trans_le hk⟩).ne']
    exact Finset.sum_congr rfl fun i hi ↦ (ite_eq_left ((Finset.mem_range.mp hi).trans_le hk)).symm
  have hlog_v {k : ℕ} (hk : k ≤ m) :
      Real.log ((∏ i ∈ Finset.range k, Q.singularValues i) *
        (∏ i ∈ Finset.range k, P.singularValues i)) = ∑ i ∈ Finset.range k, v i := by
    rw [Real.log_mul
        (Finset.prod_pos fun i hi ↦ by
          simpa using hQ_pos ⟨i, (Finset.mem_range.mp hi).trans_le hk⟩).ne'
        (Finset.prod_pos fun i hi ↦ by
          simpa using hP_pos ⟨i, (Finset.mem_range.mp hi).trans_le hk⟩).ne',
      Real.log_prod fun i hi ↦ by
        simpa using (hQ_pos ⟨i, (Finset.mem_range.mp hi).trans_le hk⟩).ne',
      Real.log_prod fun i hi ↦ by
        simpa using (hP_pos ⟨i, (Finset.mem_range.mp hi).trans_le hk⟩).ne',
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ by
      simp [v, x, y, (Finset.mem_range.mp hi).trans_le hk]
  have hfg : ∀ k ≤ m, ∑ i ∈ Finset.range k, u i ≤ ∑ i ∈ Finset.range k, v i := fun k hk ↦ by
    rw [← hlog_u hk, ← hlog_v hk]
    exact Real.log_le_log
      (Finset.prod_pos fun i hi ↦ by simpa using hQP_pos ⟨i, (Finset.mem_range.mp hi).trans_le hk⟩)
      (prod_singularValues_comp_le Q P (hk.trans_eq finrank_euclideanSpace.symm))
  have heq_m : ∑ i ∈ Finset.range m, u i = ∑ i ∈ Finset.range m, v i := by
    have hprod := prod_singularValues_comp_finrank Q P
    rw [finrank_euclideanSpace] at hprod
    rw [← hlog_u le_rfl, ← hlog_v le_rfl, hprod]
  let C : ℝ := u (m - 1) + v (m - 1)
  let w : ℕ → ℝ := fun i ↦ (u i + v i) - C
  have hw_anti : ∀ i, i + 1 < m → w (i + 1) ≤ w i := fun i hi ↦ by
    have hi' := Nat.lt_of_succ_lt hi
    refine sub_le_sub_right (add_le_add ?_ ?_) C
    · simp only [u, ite_eq_left hi, ite_eq_left hi']
      exact Real.log_le_log (by simpa using hQP_pos ⟨i + 1, hi⟩)
        ((Q ∘ₗ P).singularValues_antitone (Nat.le_succ i))
    · simp only [v, x, y, ite_eq_left hi, ite_eq_left hi']
      exact add_le_add
        (Real.log_le_log (by simpa using hQ_pos ⟨i + 1, hi⟩)
          (Q.singularValues_antitone (Nat.le_succ i)))
        (Real.log_le_log (by simpa using hP_pos ⟨i + 1, hi⟩)
          (P.singularValues_antitone (Nat.le_succ i)))
  have habel := TauCeti.sum_range_smul_le_sum_range_smul hfg hw_anti (by simp [w, C])
  have hsq_sum : ∑ i ∈ Finset.range m, u i ^ 2 ≤ ∑ i ∈ Finset.range m, v i ^ 2 := by
    have hsplit (f : ℕ → ℝ) : ∑ i ∈ Finset.range m, w i • f i =
        ∑ i ∈ Finset.range m, u i * f i + ∑ i ∈ Finset.range m, v i * f i -
          C * ∑ i ∈ Finset.range m, f i := by
      simp only [smul_eq_mul, w, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [hsplit u, hsplit v, heq_m] at habel
    have hcomm : ∑ i ∈ Finset.range m, v i * u i = ∑ i ∈ Finset.range m, u i * v i :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp only [← sq] at habel; linarith
  have hnorm_u_v : √(∑ i : Fin m, u i ^ 2) ≤ √(∑ i : Fin m, v i ^ 2) := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ u i ^ 2), Fin.sum_univ_eq_sum_range (fun i ↦ v i ^ 2)]
    exact Real.sqrt_le_sqrt hsq_sum
  have hnorm_vec (z : ℕ → ℝ) :
      ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (fun i : Fin m ↦ z i)‖ = √(∑ i : Fin m, z i ^ 2) := by
    rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hmink : √(∑ i : Fin m, v i ^ 2) ≤ √(∑ i : Fin m, x i ^ 2) + √(∑ i : Fin m, y i ^ 2) := by
    let ex := (EuclideanSpace.equiv (Fin m) ℝ).symm fun i : Fin m ↦ x i
    let ey := (EuclideanSpace.equiv (Fin m) ℝ).symm fun i : Fin m ↦ y i
    have hadd : ey + ex = (EuclideanSpace.equiv (Fin m) ℝ).symm fun i : Fin m ↦ v i := by
      ext i; simp [ex, ey, v]
    have htr := norm_add_le ey ex
    rw [hadd, hnorm_vec v, hnorm_vec x, hnorm_vec y, add_comm] at htr; exact htr
  have hLHS : frobNorm (cfc Real.log (X * (Y * Y) * X)) = 2 * √(∑ i : Fin m, u i ^ 2) := by
    rw [frobNorm_cfc_log_eq_eigenvalues₀ hXY_pos.1]
    have hsum : (∑ i : Fin m, Real.log (hXY_pos.1.eigenvalues₀ i) ^ 2) =
        2 ^ 2 * ∑ i : Fin m, u i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hQP_sq i, Real.log_pow, Nat.cast_ofNat]; simp only [u, ite_eq_left i.isLt]; ring
    rw [hsum, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hRHS {Z : Matrix n n ℝ} (hZ : Z.PosDef) (z : ℕ → ℝ)
      (hz : ∀ i : Fin m, z i = Real.log (Z.toEuclideanLin.singularValues i)) :
      frobNorm (cfc Real.log (Z * Z)) = 2 * √(∑ i : Fin m, z i ^ 2) := by
    rw [cfc_log_sq_posDef hZ, frobNorm_smul zero_le_two, frobNorm_cfc_log_eq_eigenvalues₀ hZ.1]
    congr 2; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hz i, posDef_toEuclideanLin_singularValues hZ i]
  rw [hLHS, hRHS hX x (fun i ↦ ite_eq_left i.isLt), hRHS hY y (fun i ↦ ite_eq_left i.isLt)]
  linarith [hnorm_u_v.trans hmink]

end Majorization

/-! ### 4. The affine-invariant metric space, topology agreement, and properness -/

section Metric

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The affine-invariant distance function on `PosDefMatrix n`:
`d(P, Q) = ‖log (P^(-1/2) * Q * P^(-1/2))‖_F`. -/
def posDefDist (P Q : PosDefMatrix n) : ℝ :=
  frobNorm (cfc Real.log ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (Q : Matrix n n ℝ) *
    (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))))

theorem posDefDist_def (P Q : PosDefMatrix n) :
    posDefDist P Q = frobNorm (cfc Real.log ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) *
      (Q : Matrix n n ℝ) * (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)))) := rfl

private lemma posDef_conj_rpow_neg_half (P Q : PosDefMatrix n) :
    ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (Q : Matrix n n ℝ) *
      (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))).PosDef := by
  have hP := posDef_rpow P.prop (-(1 / 2 : ℝ))
  simpa only [← conjTranspose_eq_transpose_of_trivial, hP.1.eq] using
    Q.prop.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hP.isUnit)

protected lemma posDefDist_self (P : PosDefMatrix n) : posDefDist P P = 0 := by
  rw [posDefDist_def, rpow_neg_half_mul_self_mul_rpow_neg_half P.prop,
    ← NormedSpace.exp_zero (𝔸 := Matrix n n ℝ), IsHermitian.cfc_log_exp isHermitian_zero,
    frobNorm_zero]

/-- Congruence action `Q ↦ Aᵀ * Q * A` of an invertible matrix `A` on `PosDefMatrix n`. -/
def congr (A : Matrix n n ℝ) (hA : IsUnit A) (Q : PosDefMatrix n) : PosDefMatrix n :=
  ⟨Aᵀ * (Q : Matrix n n ℝ) * A, by
    simpa only [← conjTranspose_eq_transpose_of_trivial] using
      Q.prop.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hA)⟩

@[simp]
theorem coe_congr (A : Matrix n n ℝ) (hA : IsUnit A) (Q : PosDefMatrix n) :
    (congr A hA Q : Matrix n n ℝ) = Aᵀ * (Q : Matrix n n ℝ) * A := rfl

/-- Congruence by `Q.invSqrt` sends `Q` to the identity matrix `1`. -/
theorem congr_invSqrt_self (Q : PosDefMatrix n) :
    congr (Q.invSqrt : Matrix n n ℝ) Q.invSqrt.prop.isUnit Q = 1 := by
  ext : 1
  simpa only [coe_congr, coe_invSqrt, coe_one, transpose_rpow Q.prop] using
    rpow_neg_half_mul_self_mul_rpow_neg_half Q.prop

private lemma posDefDist_congr (A : Matrix n n ℝ) (hA : IsUnit A) (P Q : PosDefMatrix n) :
    posDefDist (congr A hA P) (congr A hA Q) = posDefDist P Q := by
  let P' := congr A hA P
  let Q' := congr A hA Q
  let Umat := (P : Matrix n n ℝ) ^ (1 / 2 : ℝ) * A * (P' : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))
  have hUt : Umatᵀ = (P' : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * Aᵀ *
      (P : Matrix n n ℝ) ^ (1 / 2 : ℝ) := by
    simp only [Umat, transpose_mul, transpose_rpow P.prop, transpose_rpow P'.prop, Matrix.mul_assoc]
  have hUtU : Umatᵀ * Umat = 1 := by
    rw [hUt]
    calc
      (P' : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * Aᵀ * (P : Matrix n n ℝ) ^ (1 / 2 : ℝ) * Umat
          = (P' : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) *
              (Aᵀ * ((P : Matrix n n ℝ) ^ (1 / 2 : ℝ) * (P : Matrix n n ℝ) ^ (1 / 2 : ℝ)) * A) *
              (P' : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) := by simp only [Umat, Matrix.mul_assoc]
      _ = (P' : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (P' : Matrix n n ℝ) *
            (P' : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) := by rw [rpow_half_mul_rpow_half P.prop]; rfl
      _ = 1 := rpow_neg_half_mul_self_mul_rpow_neg_half P'.prop
  let U : Matrix.unitaryGroup n ℝ := ⟨Umat, by
    rw [Matrix.mem_unitaryGroup_iff']
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hUtU⟩
  have hconj : (U : Matrix n n ℝ)ᵀ *
        ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (Q : Matrix n n ℝ) *
          (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))) * (U : Matrix n n ℝ) =
      (P' : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (Q' : Matrix n n ℝ) *
        (P' : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) := by
    change Umatᵀ * _ * Umat = _
    rw [hUt]; simp only [Umat, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((P : Matrix n n ℝ) ^ (1 / 2 : ℝ)) ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))),
      rpow_half_mul_rpow_neg_half P.prop, Matrix.one_mul,
      ← Matrix.mul_assoc ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))) ((P : Matrix n n ℝ) ^ (1 / 2 : ℝ)),
      rpow_neg_half_mul_rpow_half P.prop, Matrix.one_mul]
    simp only [Q', coe_congr, Matrix.mul_assoc]
  rw [posDefDist_def, posDefDist_def, ← hconj,
    cfc_log_conj_orthogonal U (posDef_conj_rpow_neg_half P Q).1, frobNorm_conj_orthogonal]

protected lemma posDefDist_comm (P Q : PosDefMatrix n) : posDefDist P Q = posDefDist Q P := by
  let M := (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (Q : Matrix n n ℝ) *
    (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))
  have hM : M.PosDef := posDef_conj_rpow_neg_half P Q
  let Umat := (Q : Matrix n n ℝ) ^ (1 / 2 : ℝ) * (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) *
    M ^ (-(1 / 2 : ℝ))
  have hUt : Umatᵀ = M ^ (-(1 / 2 : ℝ)) * (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) *
      (Q : Matrix n n ℝ) ^ (1 / 2 : ℝ) := by
    simp only [Umat, transpose_mul, transpose_rpow Q.prop, transpose_rpow P.prop, transpose_rpow hM,
      Matrix.mul_assoc]
  have hUtU : Umatᵀ * Umat = 1 := by
    rw [hUt]
    calc
      M ^ (-(1 / 2 : ℝ)) * (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (Q : Matrix n n ℝ) ^ (1 / 2 : ℝ) *
          Umat
          = M ^ (-(1 / 2 : ℝ)) * ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) *
              ((Q : Matrix n n ℝ) ^ (1 / 2 : ℝ) * (Q : Matrix n n ℝ) ^ (1 / 2 : ℝ)) *
              (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))) * M ^ (-(1 / 2 : ℝ)) := by
            simp only [Umat, Matrix.mul_assoc]
      _ = M ^ (-(1 / 2 : ℝ)) * M * M ^ (-(1 / 2 : ℝ)) := by rw [rpow_half_mul_rpow_half Q.prop]
      _ = 1 := rpow_neg_half_mul_self_mul_rpow_neg_half hM
  let U : Matrix.unitaryGroup n ℝ := ⟨Umat, by
    rw [Matrix.mem_unitaryGroup_iff']
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hUtU⟩
  have hconj : (U : Matrix n n ℝ)ᵀ *
        ((Q : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (P : Matrix n n ℝ) *
          (Q : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))) * (U : Matrix n n ℝ) = M⁻¹ := by
    change Umatᵀ * _ * Umat = M⁻¹
    rw [hUt]; simp only [Umat, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((Q : Matrix n n ℝ) ^ (1 / 2 : ℝ)) ((Q : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))),
      rpow_half_mul_rpow_neg_half Q.prop, Matrix.one_mul,
      ← Matrix.mul_assoc ((Q : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))) ((Q : Matrix n n ℝ) ^ (1 / 2 : ℝ)),
      rpow_neg_half_mul_rpow_half Q.prop, Matrix.one_mul,
      ← Matrix.mul_assoc ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))) (P : Matrix n n ℝ),
      ← Matrix.mul_assoc ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (P : Matrix n n ℝ))
        ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))),
      rpow_neg_half_mul_self_mul_rpow_neg_half P.prop, Matrix.one_mul, rpow_neg_half_sq_eq_inv hM]
  symm
  rw [posDefDist_def, posDefDist_def, ← frobNorm_conj_orthogonal U,
    ← cfc_log_conj_orthogonal U (posDef_conj_rpow_neg_half Q P).1, hconj, cfc_log_inv hM,
    frobNorm_neg]

protected lemma posDefDist_triangle (P Q R : PosDefMatrix n) :
    posDefDist P R ≤ posDefDist P Q + posDefDist Q R := by
  let A : Matrix n n ℝ := Q.invSqrt
  have hA : IsUnit A := Q.invSqrt.prop.isUnit
  rw [← posDefDist_congr A hA P R, ← posDefDist_congr A hA P Q, ← posDefDist_congr A hA Q R,
    congr_invSqrt_self Q]
  let P' := congr A hA P
  let R' := congr A hA R
  let X : Matrix n n ℝ := (P' : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))
  let Y : Matrix n n ℝ := (R' : Matrix n n ℝ) ^ (1 / 2 : ℝ)
  have hY2 : Y * Y = (R' : Matrix n n ℝ) := rpow_half_mul_rpow_half R'.prop
  have h1r : (1 : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
    open scoped Matrix.Norms.L2Operator in exact CFC.one_rpow
  have h1 : posDefDist P' R' = frobNorm (cfc Real.log (X * (Y * Y) * X)) := by
    rw [posDefDist_def, hY2]
  have h2 : posDefDist P' 1 = frobNorm (cfc Real.log (X * X)) := by
    rw [posDefDist_def, coe_one, Matrix.mul_one]
  have h3 : posDefDist 1 R' = frobNorm (cfc Real.log (Y * Y)) := by
    rw [posDefDist_def, coe_one, hY2, h1r, Matrix.one_mul, Matrix.mul_one]
  change posDefDist P' R' ≤ posDefDist P' 1 + posDefDist 1 R'
  rw [h1, h2, h3]
  exact frobNorm_cfc_log_mul_sq_mul_le (posDef_rpow P'.prop _) (posDef_rpow R'.prop _)

protected lemma eq_of_posDefDist_eq_zero {P Q : PosDefMatrix n} (h : posDefDist P Q = 0) :
    P = Q := by
  let M : Matrix n n ℝ :=
    (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (Q : Matrix n n ℝ) * (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))
  have hM : M.PosDef := posDef_conj_rpow_neg_half P Q
  have hM1 : M = 1 := by
    open scoped Matrix.Norms.L2Operator in
    let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
    rw [← hM.exp_cfc_log, (frobNorm_eq_zero_iff _).mp h, NormedSpace.exp_zero]
  ext : 1
  rw [← rpow_half_conj_rpow_neg_half P.prop (Q : Matrix n n ℝ)]
  change (P : Matrix n n ℝ) =
    (P : Matrix n n ℝ) ^ (1 / 2 : ℝ) * M * (P : Matrix n n ℝ) ^ (1 / 2 : ℝ)
  rw [hM1, Matrix.mul_one, rpow_half_mul_rpow_half P.prop]

private lemma abs_log_eigenvalues_le_posDefDist (P Q : PosDefMatrix n) (i : n) :
    |Real.log ((posDef_conj_rpow_neg_half P Q).1.eigenvalues i)| ≤ posDefDist P Q := by
  have hsq : Real.log ((posDef_conj_rpow_neg_half P Q).1.eigenvalues i) ^ 2 ≤
      posDefDist P Q ^ 2 := by
    rw [posDefDist_def, frobNorm_sq, frobNormSq_isHermitian_cfc (posDef_conj_rpow_neg_half P Q).1]
    exact Finset.single_le_sum
      (f := fun k ↦ Real.log ((posDef_conj_rpow_neg_half P Q).1.eigenvalues k) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [← sq_abs] at hsq
  exact (sq_le_sq₀ (abs_nonneg _) (frobNorm_nonneg _)).mp hsq

private lemma continuous_posDefDist :
    Continuous (fun p : PosDefMatrix n × PosDefMatrix n ↦ posDefDist p.1 p.2) := by
  open scoped Matrix.Norms.L2Operator in
  have hval : Continuous (PosDefMatrix.val : PosDefMatrix n → Matrix n n ℝ) :=
    continuous_induced_dom
  have hrpow : Continuous (fun P : PosDefMatrix n ↦ (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))) :=
    hval.comp continuous_invSqrt
  have hmul := ((hrpow.comp continuous_fst).mul (hval.comp continuous_snd)).mul
    (hrpow.comp continuous_fst)
  have hlog := (Matrix.contDiffOn_cfc_log (n := n) (𝕜 := ℝ) (k := 0)).continuousOn.comp_continuous
    hmul fun p ↦ posDef_conj_rpow_neg_half p.1 p.2
  exact (Real.continuous_sqrt.comp (by
    change Continuous fun A : Matrix n n ℝ ↦ ∑ i, ∑ j, A i j ^ 2; fun_prop)).comp hlog

private lemma l2_opNorm_sub_le_of_posDefDist_le (P Q : PosDefMatrix n) :
    @Norm.norm (Matrix n n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm
        ((Q : Matrix n n ℝ) - (P : Matrix n n ℝ)) ≤
      @Norm.norm (Matrix n n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm
          ((P : Matrix n n ℝ) ^ (1 / 2 : ℝ)) ^ 2 *
        (Real.exp (posDefDist P Q) - 1) := by
  open scoped Matrix.Norms.L2Operator in
  let M : Matrix n n ℝ :=
    (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (Q : Matrix n n ℝ) * (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))
  have hM : M.PosDef := posDef_conj_rpow_neg_half P Q
  have hM_sub : ‖M - 1‖ ≤ Real.exp (posDefDist P Q) - 1 := by
    have hM_herm : (M - 1).IsHermitian := hM.1.sub isHermitian_one
    rw [hM_herm.l2_opNorm_eq_norm_eigenvalues]
    refine (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (frobNorm_nonneg _)))).2
      fun i ↦ ?_
    have hmem : hM_herm.eigenvalues i + 1 ∈ spectrum ℝ M := fun hu ↦
      hM_herm.eigenvalues_mem_spectrum_real i <| by
        have heq : algebraMap ℝ (Matrix n n ℝ) (hM_herm.eigenvalues i) - (M - 1) =
            algebraMap ℝ (Matrix n n ℝ) (hM_herm.eigenvalues i + 1) - M := by
          rw [map_add, map_one]; abel
        change IsUnit _ at hu ⊢; rwa [heq]
    obtain ⟨j, hj⟩ := hM.1.spectrum_real_eq_range_eigenvalues ▸ hmem
    rw [eq_sub_of_add_eq hj.symm, Real.norm_eq_abs, ← Real.exp_log (hM.eigenvalues_pos j), abs_le]
    have hlog : |Real.log (hM.1.eigenvalues j)| ≤ posDefDist P Q :=
      abs_log_eigenvalues_le_posDefDist P Q j
    change -(Real.exp (posDefDist P Q) - 1) ≤ _ ∧ _ ≤ Real.exp (posDefDist P Q) - 1
    refine ⟨?_, by linarith [Real.exp_le_exp.mpr (le_of_abs_le hlog)]⟩
    have h1 := Real.exp_le_exp.mpr (neg_le_of_abs_le hlog)
    have hprod : Real.exp (-posDefDist P Q) * Real.exp (posDefDist P Q) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [sq_nonneg (Real.exp (posDefDist P Q) - 1), Real.exp_pos (posDefDist P Q)]
  have hQP : (Q : Matrix n n ℝ) - (P : Matrix n n ℝ) =
      (P : Matrix n n ℝ) ^ (1 / 2 : ℝ) * (M - 1) * (P : Matrix n n ℝ) ^ (1 / 2 : ℝ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, rpow_half_mul_rpow_half P.prop,
      rpow_half_conj_rpow_neg_half P.prop (Q : Matrix n n ℝ)]
  rw [hQP]
  calc
    ‖(P : Matrix n n ℝ) ^ (1 / 2 : ℝ) * (M - 1) * (P : Matrix n n ℝ) ^ (1 / 2 : ℝ)‖
        ≤ (‖(P : Matrix n n ℝ) ^ (1 / 2 : ℝ)‖ * ‖M - 1‖) * ‖(P : Matrix n n ℝ) ^ (1 / 2 : ℝ)‖ :=
          (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
    _ = ‖(P : Matrix n n ℝ) ^ (1 / 2 : ℝ)‖ ^ 2 * ‖M - 1‖ := by ring
    _ ≤ ‖(P : Matrix n n ℝ) ^ (1 / 2 : ℝ)‖ ^ 2 * (Real.exp (posDefDist P Q) - 1) :=
          mul_le_mul_of_nonneg_left hM_sub (sq_nonneg _)

/-- The canonical affine-invariant metric space structure on `PosDefMatrix n`, whose metric
topology agrees definitionally with the induced topology from `Matrix n n ℝ`. -/
instance instMetricSpace : MetricSpace (PosDefMatrix n) :=
  MetricSpace.replaceTopology
    { dist := posDefDist
      dist_self := PosDefMatrix.posDefDist_self
      dist_comm := PosDefMatrix.posDefDist_comm
      dist_triangle := PosDefMatrix.posDefDist_triangle
      eq_of_dist_eq_zero := PosDefMatrix.eq_of_posDefDist_eq_zero } <| by
    let mAux : MetricSpace (PosDefMatrix n) :=
      { dist := posDefDist
        dist_self := PosDefMatrix.posDefDist_self
        dist_comm := PosDefMatrix.posDefDist_comm
        dist_triangle := PosDefMatrix.posDefDist_triangle
        eq_of_dist_eq_zero := PosDefMatrix.eq_of_posDefDist_eq_zero }
    refine le_antisymm (continuous_id_iff_le.1 ?_) ?_
    · exact (@continuous_iff_continuous_dist (PosDefMatrix n) (PosDefMatrix n)
        mAux.toPseudoMetricSpace _ _).2 continuous_posDefDist
    · open scoped Matrix.Norms.L2Operator in
      let : MetricSpace (PosDefMatrix n) := mAux
      refine le_of_nhds_le_nhds fun P ↦ ?_
      rw [nhds_induced]
      refine (Metric.nhds_basis_ball.le_basis_iff
        (Metric.nhds_basis_ball.comap PosDefMatrix.val)).2 fun ε hε ↦ ?_
      let c : ℝ := ‖(P : Matrix n n ℝ) ^ (1 / 2 : ℝ)‖ ^ 2 + 1
      have hc : 0 < c := by positivity
      refine ⟨Real.log (ε / c + 1), Real.log_pos (lt_add_of_pos_left 1 (div_pos hε hc)),
        fun Q hQ ↦ ?_⟩
      change dist (Q : Matrix n n ℝ) (P : Matrix n n ℝ) < ε
      rw [dist_eq_norm]
      have hlt : Real.exp (posDefDist P Q) < ε / c + 1 :=
        (Real.lt_log_iff_exp_lt (by positivity)).mp (PosDefMatrix.posDefDist_comm Q P ▸ hQ)
      calc
        ‖(Q : Matrix n n ℝ) - (P : Matrix n n ℝ)‖
            ≤ ‖(P : Matrix n n ℝ) ^ (1 / 2 : ℝ)‖ ^ 2 * (Real.exp (posDefDist P Q) - 1) :=
              l2_opNorm_sub_le_of_posDefDist_le P Q
        _ ≤ c * (Real.exp (posDefDist P Q) - 1) :=
              mul_le_mul_of_nonneg_right (by linarith)
                (sub_nonneg.mpr (Real.one_le_exp (frobNorm_nonneg _)))
        _ < c * (ε / c) := mul_lt_mul_of_pos_left (by linarith) hc
        _ = ε := mul_div_cancel₀ ε hc.ne'

theorem dist_def (P Q : PosDefMatrix n) :
    dist P Q = frobNorm (cfc Real.log ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) *
      (Q : Matrix n n ℝ) * (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)))) := rfl

/-- The affine-invariant distance is invariant under congruence `Q ↦ Aᵀ * Q * A` by any
invertible matrix `A`. -/
theorem dist_congr (A : Matrix n n ℝ) (hA : IsUnit A) (P Q : PosDefMatrix n) :
    dist (congr A hA P) (congr A hA Q) = dist P Q :=
  posDefDist_congr A hA P Q

/-- Matrix inversion is an isometry of `PosDefMatrix n`. -/
theorem dist_inv (P Q : PosDefMatrix n) : dist P⁻¹ Q⁻¹ = dist P Q := by
  let M := (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (Q : Matrix n n ℝ) *
    (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))
  have hMinv : M⁻¹ = (P : Matrix n n ℝ) ^ (1 / 2 : ℝ) * (Q : Matrix n n ℝ)⁻¹ *
      (P : Matrix n n ℝ) ^ (1 / 2 : ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    simp only [M, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))) ((P : Matrix n n ℝ) ^ (1 / 2 : ℝ)),
      rpow_neg_half_mul_rpow_half P.prop, Matrix.one_mul,
      ← Matrix.mul_assoc (Q : Matrix n n ℝ) (Q : Matrix n n ℝ)⁻¹,
      Matrix.mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp Q.prop.isUnit),
      Matrix.one_mul, rpow_neg_half_mul_rpow_half P.prop]
  rw [dist_def, dist_def, coe_inv, coe_inv, rpow_inv_neg_half_eq_rpow_half P.prop, ← hMinv,
    cfc_log_inv (posDef_conj_rpow_neg_half P Q), frobNorm_neg]

/-- Distance from `Q` to `1` equals `frobNorm (cfc Real.log Q)`. -/
theorem dist_one_right_eq_frobNorm (Q : PosDefMatrix n) :
    dist Q 1 = frobNorm (cfc Real.log (Q : Matrix n n ℝ)) := by
  rw [dist_comm, dist_def, coe_one]
  have h1r : (1 : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
    open scoped Matrix.Norms.L2Operator in exact CFC.one_rpow
  rw [h1r, Matrix.one_mul, Matrix.mul_one]

/-- Distance from a positive definite matrix to the identity is the `ℓ²` norm of the logarithms
of its eigenvalues. -/
theorem dist_one_right (Q : PosDefMatrix n) :
    dist Q 1 = √(∑ i, Real.log (Q.prop.1.eigenvalues i) ^ 2) := by
  rw [dist_one_right_eq_frobNorm, frobNorm_def, frobNormSq_isHermitian_cfc Q.prop.1]

/-- Every closed ball in `PosDefMatrix n` is compact: `PosDefMatrix n` is a proper metric space. -/
instance instProperSpace : ProperSpace (PosDefMatrix n) where
  isCompact_closedBall P R := by
    open scoped Matrix.Norms.L2Operator in
    rw [(isEmbedding_coe (n := n)).isCompact_iff]
    set S : Set (Matrix n n ℝ) :=
      (fun Q : PosDefMatrix n ↦ (Q : Matrix n n ℝ)) '' Metric.closedBall P R
    have hbound_top : ∀ Q ∈ Metric.closedBall P R,
        ‖(Q : Matrix n n ℝ)‖ ≤ ‖(P : Matrix n n ℝ) ^ (1 / 2 : ℝ)‖ ^ 2 * Real.exp (max R 0) := by
      intro Q hQ
      have hdist : posDefDist P Q ≤ max R 0 :=
        (Metric.mem_closedBall'.mp hQ).trans (le_max_left R 0)
      let M := (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (Q : Matrix n n ℝ) *
        (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))
      have hM : M.PosDef := posDef_conj_rpow_neg_half P Q
      have hMnorm : ‖M‖ ≤ Real.exp (max R 0) := by
        rw [hM.1.l2_opNorm_eq_norm_eigenvalues]
        refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 fun i ↦ ?_
        rw [Real.norm_of_nonneg (hM.eigenvalues_pos i).le, ← Real.exp_log (hM.eigenvalues_pos i)]
        exact Real.exp_le_exp.mpr
          ((le_abs_self _).trans ((abs_log_eigenvalues_le_posDefDist P Q i).trans hdist))
      rw [← rpow_half_conj_rpow_neg_half P.prop (Q : Matrix n n ℝ)]
      calc
        ‖(P : Matrix n n ℝ) ^ (1 / 2 : ℝ) * M * (P : Matrix n n ℝ) ^ (1 / 2 : ℝ)‖
            ≤ (‖(P : Matrix n n ℝ) ^ (1 / 2 : ℝ)‖ * ‖M‖) * ‖(P : Matrix n n ℝ) ^ (1 / 2 : ℝ)‖ :=
              (l2_opNorm_mul _ _).trans
                (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
        _ = ‖(P : Matrix n n ℝ) ^ (1 / 2 : ℝ)‖ ^ 2 * ‖M‖ := by ring
        _ ≤ ‖(P : Matrix n n ℝ) ^ (1 / 2 : ℝ)‖ ^ 2 * Real.exp (max R 0) :=
              mul_le_mul_of_nonneg_left hMnorm (sq_nonneg _)
    let cP : ℝ := ‖(P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))‖ ^ 2 + 1
    have hcP : 0 < cP := by positivity
    let c : ℝ := Real.exp (-(max R 0)) / cP
    have hc : 0 < c := div_pos (Real.exp_pos _) hcP
    have hlow : ∀ Q ∈ Metric.closedBall P R, ∀ v : EuclideanSpace ℝ n,
        c * ‖v‖ ^ 2 ≤ star v.ofLp ⬝ᵥ (Q : Matrix n n ℝ) *ᵥ v.ofLp := by
      intro Q hQ v
      have hdist : posDefDist P Q ≤ max R 0 :=
        (Metric.mem_closedBall'.mp hQ).trans (le_max_left R 0)
      let M := (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (Q : Matrix n n ℝ) *
        (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))
      have hM : M.PosDef := posDef_conj_rpow_neg_half P Q
      let w : EuclideanSpace ℝ n := ((P : Matrix n n ℝ) ^ (1 / 2 : ℝ)).toEuclideanLin v
      have hv_le : ‖v‖ ^ 2 ≤ cP * ‖w‖ ^ 2 := by
        have hvw : v = ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))).toEuclideanLin w := by
          simp only [w, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
            rpow_neg_half_mul_rpow_half P.prop, toLpLin_one, LinearMap.id_apply]
        have hnorm : ‖v‖ ≤ ‖(P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))‖ * ‖w‖ := by
          conv_lhs => rw [hvw]
          exact ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))).l2_opNorm_mulVec w
        have hsq : ‖v‖ ^ 2 ≤ ‖(P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))‖ ^ 2 * ‖w‖ ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        nlinarith [sq_nonneg ‖w‖]
      have hMw : Real.exp (-(max R 0)) * ‖w‖ ^ 2 ≤ star w.ofLp ⬝ᵥ M *ᵥ w.ofLp := by
        have hinner : star w.ofLp ⬝ᵥ M *ᵥ w.ofLp =
            ∑ i, hM.1.eigenvalues i * ‖hM.1.eigenvectorBasis.repr w i‖ ^ 2 := by
          have heq : star w.ofLp ⬝ᵥ M *ᵥ w.ofLp = @inner ℝ _ _ w (M.toEuclideanLin w) := by
            simp [PiLp.inner_apply, dotProduct, mulVec, star_trivial, toEuclideanLin, toLpLin_apply,
              mul_comm]
          rw [heq]
          let e := hM.1.eigenvectorBasis
          have hMe (j : n) : M.toEuclideanLin (e j) = hM.1.eigenvalues j • e j :=
            WithLp.ofLp_injective 2 (by
              simpa [toEuclideanLin, toLpLin_apply] using hM.1.mulVec_eigenvectorBasis j)
          conv_lhs => rw [← e.sum_repr' w]
          simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
            real_inner_smul_right]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i (fun j _ hj ↦ by
            rw [hMe i, real_inner_smul_right, e.orthonormal.inner_eq_zero hj,
              mul_zero, mul_zero, mul_zero]) (by simp),
            hMe i, real_inner_smul_right, real_inner_self_eq_norm_sq, e.norm_eq_one i, one_pow,
            mul_one, ← e.repr_apply_apply w i, Real.norm_eq_abs, sq_abs]
          ring
        rw [hinner, ← hM.1.eigenvectorBasis.repr.norm_map w, EuclideanSpace.norm_sq_eq,
          Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← Real.exp_log (hM.eigenvalues_pos i)]
        exact Real.exp_le_exp.mpr
          (neg_le_of_abs_le ((abs_log_eigenvalues_le_posDefDist P Q i).trans hdist))
      have hquad : star w.ofLp ⬝ᵥ M *ᵥ w.ofLp = star v.ofLp ⬝ᵥ (Q : Matrix n n ℝ) *ᵥ v.ofLp := by
        have hconj : ((P : Matrix n n ℝ) ^ (1 / 2 : ℝ))ᴴ * M * (P : Matrix n n ℝ) ^ (1 / 2 : ℝ) =
            (Q : Matrix n n ℝ) := by
          rw [(isHermitian_rpow P.prop _).eq, rpow_half_conj_rpow_neg_half P.prop]
        change star (((P : Matrix n n ℝ) ^ (1 / 2 : ℝ)) *ᵥ v.ofLp) ⬝ᵥ
            M *ᵥ (((P : Matrix n n ℝ) ^ (1 / 2 : ℝ)) *ᵥ v.ofLp) = _
        rw [star_mulVec]
        calc
          (star v.ofLp ᵥ* ((P : Matrix n n ℝ) ^ (1 / 2 : ℝ))ᴴ) ⬝ᵥ
              (M *ᵥ (((P : Matrix n n ℝ) ^ (1 / 2 : ℝ)) *ᵥ v.ofLp))
              = star v.ofLp ⬝ᵥ ((((P : Matrix n n ℝ) ^ (1 / 2 : ℝ))ᴴ * M *
                  (P : Matrix n n ℝ) ^ (1 / 2 : ℝ)) *ᵥ v.ofLp) := by
                simp only [← dotProduct_mulVec, mulVec_mulVec, Matrix.mul_assoc]
          _ = star v.ofLp ⬝ᵥ (Q : Matrix n n ℝ) *ᵥ v.ofLp := by rw [hconj]
      rw [hquad] at hMw
      rw [show c * ‖v‖ ^ 2 = Real.exp (-max R 0) * ‖v‖ ^ 2 / cP by ring, div_le_iff₀ hcP]
      calc
        Real.exp (-max R 0) * ‖v‖ ^ 2 ≤ Real.exp (-max R 0) * (cP * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hv_le (Real.exp_pos _).le
        _ = (Real.exp (-max R 0) * ‖w‖ ^ 2) * cP := by ring
        _ ≤ (star v.ofLp ⬝ᵥ (Q : Matrix n n ℝ) *ᵥ v.ofLp) * cP :=
          mul_le_mul_of_nonneg_right hMw hcP.le
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · rw [← isSeqClosed_iff_isClosed]
      intro u L hu hL
      have hsymm : L.IsHermitian :=
        (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).mem_of_tendsto hL
          (Filter.Eventually.of_forall fun k ↦ by obtain ⟨Q, _, hQ⟩ := hu k; exact hQ ▸ Q.prop.1)
      have hpos : L.PosDef := PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ by
        let v : EuclideanSpace ℝ n := (EuclideanSpace.equiv n ℝ).symm x
        have hv0 : v ≠ 0 := fun h ↦ hx (congrArg WithLp.ofLp h)
        refine (by positivity : 0 < c * ‖v‖ ^ 2).trans_le (ge_of_tendsto (x := Filter.atTop)
          (f := fun k : ℕ ↦ star x ⬝ᵥ (u k) *ᵥ x)
          (((continuous_const.dotProduct
            (continuous_id.matrix_mulVec continuous_const)).tendsto L).comp hL)
          (Filter.Eventually.of_forall fun k ↦ by
            obtain ⟨Q, hQ, hQeq⟩ := hu k; simpa [hQeq, v] using hlow Q hQ v))
      let Lpd : PosDefMatrix n := ⟨L, hpos⟩
      let f : ℕ → PosDefMatrix n := fun k ↦
        ⟨u k, by obtain ⟨Q, _, hQeq⟩ := hu k; exact hQeq ▸ Q.prop⟩
      have hseq : Filter.Tendsto f Filter.atTop (nhds Lpd) :=
        (isEmbedding_coe (n := n)).tendsto_nhds_iff.mpr hL
      have hL_mem : Lpd ∈ Metric.closedBall P R :=
        Metric.isClosed_closedBall.mem_of_tendsto hseq
          (Filter.Eventually.of_forall fun k ↦ by
            obtain ⟨Q, hQ, hQeq⟩ := hu k
            have heq : f k = Q := PosDefMatrix.ext hQeq.symm
            exact heq ▸ hQ)
      exact ⟨Lpd, hL_mem, rfl⟩
    · refine (Metric.isBounded_iff_subset_closedBall 0).mpr
        ⟨‖(P : Matrix n n ℝ) ^ (1 / 2 : ℝ)‖ ^ 2 * Real.exp (max R 0), ?_⟩
      rintro _ ⟨Q, hQ, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]; exact hbound_top Q hQ

end Metric

/-! ### 5. Singular-value comparison -/

section SingularValueComparison

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For an invertible matrix `A`, `(A * Aᵀ)⁻¹` is positive definite and packaged as a
`PosDefMatrix n`. -/
def invMulTranspose (A : Matrix n n ℝ) (hA : IsUnit A) : PosDefMatrix n :=
  ⟨(A * Aᵀ)⁻¹, by
    have hAA : (A * Aᵀ).PosDef := by
      simpa only [← conjTranspose_eq_transpose_of_trivial] using
        PosDef.mul_conjTranspose_self A (vecMul_injective_of_isUnit hA)
    exact hAA.inv⟩

@[simp]
theorem coe_invMulTranspose (A : Matrix n n ℝ) (hA : IsUnit A) :
    (invMulTranspose A hA : Matrix n n ℝ) = (A * Aᵀ)⁻¹ := rfl

open scoped Matrix.Norms.L2Operator in
private lemma max_abs_log_eigenvalues_eq (A : Matrix n n ℝ) (hA : IsUnit A) [Nonempty n] :
    ∃ i : n, |Real.log ((invMulTranspose A hA).prop.1.eigenvalues i)| =
        2 * Real.log (max ‖A‖ ‖A⁻¹‖) ∧
      ∀ j : n, |Real.log ((invMulTranspose A hA).prop.1.eigenvalues j)| ≤
        2 * Real.log (max ‖A‖ ‖A⁻¹‖) := by
  let Q := invMulTranspose A hA
  have hAA : (A * Aᵀ).PosDef := by
    simpa only [← conjTranspose_eq_transpose_of_trivial] using
      PosDef.mul_conjTranspose_self A (vecMul_injective_of_isUnit hA)
  have h1 : ‖A‖ ^ 2 = hAA.1.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    rw [← l2_opNorm_conjTranspose A, l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self Aᴴ]
    simp [conjTranspose_eq_transpose_of_trivial]
  have h2 : ‖A⁻¹‖ ^ 2 = Q.prop.1.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    have hAAinv : (A * Aᵀ)⁻¹ = (A⁻¹)ᴴ * A⁻¹ := Matrix.inv_eq_right_inv <| by
      have hdet := (isUnit_iff_isUnit_det A).mp hA
      rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc,
        ← Matrix.mul_assoc Aᵀ (A⁻¹)ᵀ, ← transpose_mul, Matrix.nonsing_inv_mul _ hdet,
        transpose_one, Matrix.one_mul, Matrix.mul_nonsing_inv _ hdet]
    rw [l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self A⁻¹]; congr 2; exact hAAinv.symm
  have hmax_ge_one : 1 ≤ max ‖A‖ ‖A⁻¹‖ := by
    have h1le : 1 ≤ ‖A‖ * ‖A⁻¹‖ := by
      have ⟨i⟩ := ‹Nonempty n›
      have h1norm : (1 : ℝ) ≤ ‖(1 : Matrix n n ℝ)‖ := by
        rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
        simpa only [Pi.one_apply, norm_one] using norm_le_pi_norm (fun _ : n ↦ (1 : ℝ)) i
      exact h1norm.trans (by
        rw [← Matrix.mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA)]
        exact l2_opNorm_mul A A⁻¹)
    by_contra hlt; push Not at hlt
    nlinarith [norm_nonneg A, norm_nonneg A⁻¹, (le_max_left ‖A‖ ‖A⁻¹‖).trans_lt hlt,
      (le_max_right ‖A‖ ‖A⁻¹‖).trans_lt hlt]
  have hinv_eig {B : Matrix n n ℝ} (hB : B.PosDef) (j : n) :
      (hB.1.eigenvalues j)⁻¹ ∈ spectrum ℝ B⁻¹ := fun hu ↦ by
    have hv := hB.1.mulVec_eigenvectorBasis j
    have hv_ne : (hB.1.eigenvectorBasis j : EuclideanSpace ℝ n).ofLp ≠ 0 := fun h0 ↦ by
      have h1 := hB.1.eigenvectorBasis.norm_eq_one j
      rw [WithLp.ofLp_injective 2 h0] at h1; simp at h1
    have hinv_v : B⁻¹ *ᵥ (hB.1.eigenvectorBasis j).ofLp =
        (hB.1.eigenvalues j)⁻¹ • (hB.1.eigenvectorBasis j).ofLp := by
      have hmul := congrArg (B⁻¹ *ᵥ ·) hv
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det B).mp hB.isUnit),
        one_mulVec, mulVec_smul] at hmul
      simpa [smul_smul, inv_mul_cancel₀ (hB.eigenvalues_pos j).ne'] using
        (congrArg ((hB.1.eigenvalues j)⁻¹ • ·) hmul).symm
    have hzero : (algebraMap ℝ (Matrix n n ℝ) (hB.1.eigenvalues j)⁻¹ - B⁻¹) *ᵥ
        (hB.1.eigenvectorBasis j).ofLp = 0 := by
      rw [sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, hinv_v, sub_self]
    exact hv_ne (mulVec_injective_of_isUnit hu (hzero.trans (mulVec_zero _).symm))
  have hQinv : (Q : Matrix n n ℝ)⁻¹ = A * Aᵀ := by
    simp [Q, invMulTranspose, Matrix.nonsing_inv_nonsing_inv _
      ((isUnit_iff_isUnit_det _).mp hAA.isUnit)]
  have hbound : ∀ j : n, |Real.log (Q.prop.1.eigenvalues j)| ≤ 2 * Real.log (max ‖A‖ ‖A⁻¹‖) := by
    intro j; rw [abs_le]
    have hj_le : Q.prop.1.eigenvalues j ≤ ‖A⁻¹‖ ^ 2 :=
      h2.symm ▸ Q.prop.1.eigenvalues₀_antitone (Fin.zero_le _)
    have hj_inv_le : (Q.prop.1.eigenvalues j)⁻¹ ≤ ‖A‖ ^ 2 := by
      obtain ⟨k, hk⟩ := hAA.1.spectrum_real_eq_range_eigenvalues ▸ (hQinv ▸ hinv_eig Q.prop j)
      rw [← hk, h1]; exact hAA.1.eigenvalues₀_antitone (Fin.zero_le _)
    refine ⟨?_, ?_⟩
    · have hlog1 : Real.log ((Q.prop.1.eigenvalues j)⁻¹) ≤ Real.log (max ‖A‖ ‖A⁻¹‖ ^ 2) :=
        Real.log_le_log (inv_pos.mpr (Q.prop.eigenvalues_pos j))
          (hj_inv_le.trans (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2))
      rw [Real.log_inv, Real.log_pow, Nat.cast_ofNat] at hlog1; linarith
    · have hlog2 : Real.log (Q.prop.1.eigenvalues j) ≤ Real.log (max ‖A‖ ‖A⁻¹‖ ^ 2) :=
        Real.log_le_log (Q.prop.eigenvalues_pos j)
          (hj_le.trans (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2))
      rwa [Real.log_pow, Nat.cast_ofNat] at hlog2
  let eqv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rcases le_total ‖A‖ ‖A⁻¹‖ with hle | hle
  · refine ⟨eqv ⟨0, Fintype.card_pos⟩, ?_, hbound⟩
    have heq : Q.prop.1.eigenvalues (eqv ⟨0, Fintype.card_pos⟩) = ‖A⁻¹‖ ^ 2 := by
      rw [h2]; simp [IsHermitian.eigenvalues, eqv]
    rw [max_eq_right hle, heq, Real.log_pow, Nat.cast_ofNat, abs_of_nonneg]
    exact mul_nonneg zero_le_two (Real.log_nonneg (max_eq_right hle ▸ hmax_ge_one))
  · obtain ⟨i, hi⟩ := Q.prop.1.spectrum_real_eq_range_eigenvalues ▸
      hinv_eig hAA (eqv ⟨0, Fintype.card_pos⟩)
    refine ⟨i, ?_, hbound⟩
    have heq : hAA.1.eigenvalues (eqv ⟨0, Fintype.card_pos⟩) = ‖A‖ ^ 2 := by
      rw [h1]; simp [IsHermitian.eigenvalues, eqv]
    rw [max_eq_left hle, hi, heq, Real.log_inv, abs_neg, Real.log_pow, Nat.cast_ofNat,
      abs_of_nonneg]
    exact mul_nonneg zero_le_two (Real.log_nonneg (max_eq_left hle ▸ hmax_ge_one))

open scoped Matrix.Norms.L2Operator in
/-- Lower singular-value comparison bound:
`2 * log (max ‖A‖ ‖A⁻¹‖) ≤ dist ((A * Aᵀ)⁻¹) 1` for any invertible `A`. -/
theorem le_dist_inv_mul_transpose_one (A : Matrix n n ℝ) (hA : IsUnit A) :
    2 * Real.log (max ‖A‖ ‖A⁻¹‖) ≤ dist (invMulTranspose A hA) 1 := by
  by_cases hn : Nonempty n
  · obtain ⟨i, hi, _⟩ := max_abs_log_eigenvalues_eq A hA
    rw [dist_one_right (invMulTranspose A hA), ← hi]
    exact Real.le_sqrt_of_sq_le <| by
      rw [sq_abs]
      exact Finset.single_le_sum
        (f := fun j ↦ Real.log ((invMulTranspose A hA).prop.1.eigenvalues j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  · have : IsEmpty n := not_nonempty_iff.mp hn
    have h1 : ‖A‖ = 0 := by rw [Subsingleton.elim A 0, norm_zero]
    have h2 : ‖A⁻¹‖ = 0 := by rw [Subsingleton.elim A⁻¹ 0, norm_zero]
    rw [h1, h2, max_self, Real.log_zero, mul_zero]
    exact dist_nonneg

open scoped Matrix.Norms.L2Operator in
/-- Upper singular-value comparison bound:
`dist ((A * Aᵀ)⁻¹) 1 ≤ 2 * √(Fintype.card n) * log (max ‖A‖ ‖A⁻¹‖)` for invertible `A`. -/
theorem dist_inv_mul_transpose_one_le (A : Matrix n n ℝ) (hA : IsUnit A) :
    dist (invMulTranspose A hA) 1 ≤
      2 * √(Fintype.card n : ℝ) * Real.log (max ‖A‖ ‖A⁻¹‖) := by
  by_cases hn : Nonempty n
  · obtain ⟨_, hi, hbound⟩ := max_abs_log_eigenvalues_eq A hA
    have hnonneg : 0 ≤ 2 * Real.log (max ‖A‖ ‖A⁻¹‖) := hi ▸ abs_nonneg _
    rw [dist_one_right (invMulTranspose A hA)]
    have hsum : ∑ j, Real.log ((invMulTranspose A hA).prop.1.eigenvalues j) ^ 2 ≤
        (Fintype.card n : ℝ) * (2 * Real.log (max ‖A‖ ‖A⁻¹‖)) ^ 2 := by
      calc
        ∑ j, Real.log ((invMulTranspose A hA).prop.1.eigenvalues j) ^ 2
            ≤ ∑ _j : n, (2 * Real.log (max ‖A‖ ‖A⁻¹‖)) ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbound j) 2
        _ = (Fintype.card n : ℝ) * (2 * Real.log (max ‖A‖ ‖A⁻¹‖)) ^ 2 := by simp
    calc
      √(∑ j, Real.log ((invMulTranspose A hA).prop.1.eigenvalues j) ^ 2)
          ≤ √((Fintype.card n : ℝ) * (2 * Real.log (max ‖A‖ ‖A⁻¹‖)) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = √(Fintype.card n : ℝ) * (2 * Real.log (max ‖A‖ ‖A⁻¹‖)) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hnonneg]
      _ = 2 * √(Fintype.card n : ℝ) * Real.log (max ‖A‖ ‖A⁻¹‖) := by ring
  · have : IsEmpty n := not_nonempty_iff.mp hn
    rw [dist_one_right (invMulTranspose A hA)]; simp

end SingularValueComparison

/-! ### 6. Trace Riemannian metric and constant-speed geodesics -/

section Geodesic

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The affine-invariant trace Riemannian inner product at `Q ∈ PosDefMatrix n`:
`⟨X, Y⟩_Q = tr (Q⁻¹ * X * Q⁻¹ * Y)`. -/
def traceMetric (Q : PosDefMatrix n) (X Y : Matrix n n ℝ) : ℝ :=
  ((Q : Matrix n n ℝ)⁻¹ * X * (Q : Matrix n n ℝ)⁻¹ * Y).trace

theorem traceMetric_def (Q : PosDefMatrix n) (X Y : Matrix n n ℝ) :
    traceMetric Q X Y = ((Q : Matrix n n ℝ)⁻¹ * X * (Q : Matrix n n ℝ)⁻¹ * Y).trace := rfl

/-- The trace Riemannian inner product is symmetric on symmetric tangent matrices. -/
theorem traceMetric_symm (Q : PosDefMatrix n) {X Y : Matrix n n ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    traceMetric Q X Y = traceMetric Q Y X := by
  have hXt : Xᵀ = X := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hX.eq
  have hYt : Yᵀ = Y := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hY.eq
  have hQt : ((Q : Matrix n n ℝ)⁻¹)ᵀ = (Q : Matrix n n ℝ)⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact Q.prop.inv.1.eq
  rw [traceMetric_def, traceMetric_def]
  calc
    ((Q : Matrix n n ℝ)⁻¹ * X * (Q : Matrix n n ℝ)⁻¹ * Y).trace
        = (((Q : Matrix n n ℝ)⁻¹ * X * (Q : Matrix n n ℝ)⁻¹ * Y)ᵀ).trace :=
          (trace_transpose _).symm
    _ = (Y * (Q : Matrix n n ℝ)⁻¹ * X * (Q : Matrix n n ℝ)⁻¹).trace := by
          simp only [transpose_mul, hXt, hYt, hQt, Matrix.mul_assoc]
    _ = ((Q : Matrix n n ℝ)⁻¹ * Y * (Q : Matrix n n ℝ)⁻¹ * X).trace := by
          rw [trace_mul_comm]; simp only [Matrix.mul_assoc]

/-- The affine-invariant geodesic joining `P` to `Q`:
`γ(t) = P^(1/2) * exp (t • log (P^(-1/2) * Q * P^(-1/2))) * P^(1/2)`. -/
def geodesic (P Q : PosDefMatrix n) (t : ℝ) : PosDefMatrix n :=
  let H := cfc Real.log ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (Q : Matrix n n ℝ) *
    (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)))
  ⟨(P : Matrix n n ℝ) ^ (1 / 2 : ℝ) * NormedSpace.exp (t • H) *
      (P : Matrix n n ℝ) ^ (1 / 2 : ℝ), by
    open scoped Matrix.Norms.L2Operator in
    have hH : H.IsHermitian := cfc_predicate Real.log _
    have htH : (t • H).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, star_trivial, hH.eq]
    have hPh := posDef_rpow P.prop (1 / 2 : ℝ)
    simpa only [← conjTranspose_eq_transpose_of_trivial, hPh.1.eq] using
      htH.posDef_exp.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hPh.isUnit)⟩

theorem coe_geodesic (P Q : PosDefMatrix n) (t : ℝ) :
    (geodesic P Q t : Matrix n n ℝ) =
      (P : Matrix n n ℝ) ^ (1 / 2 : ℝ) *
        NormedSpace.exp (t • cfc Real.log ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) *
          (Q : Matrix n n ℝ) * (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)))) *
        (P : Matrix n n ℝ) ^ (1 / 2 : ℝ) := rfl

@[simp]
theorem geodesic_zero (P Q : PosDefMatrix n) : geodesic P Q 0 = P := by
  ext : 1
  rw [coe_geodesic, zero_smul, NormedSpace.exp_zero, Matrix.mul_one,
    rpow_half_mul_rpow_half P.prop]

@[simp]
theorem geodesic_one (P Q : PosDefMatrix n) : geodesic P Q 1 = Q := by
  ext : 1
  rw [coe_geodesic, one_smul, (posDef_conj_rpow_neg_half P Q).exp_cfc_log,
    rpow_half_conj_rpow_neg_half P.prop (Q : Matrix n n ℝ)]

/-- The geodesic `t ↦ geodesic P Q t` has constant Riemannian speed equal to `dist P Q`:
`traceMetric (γ t) (γ' t) (γ' t) = (dist P Q) ^ 2` for every `t : ℝ`. -/
theorem geodesic_speed (P Q : PosDefMatrix n) (t : ℝ) :
    traceMetric (geodesic P Q t)
      (deriv (fun s : ℝ ↦ (geodesic P Q s : Matrix n n ℝ)) t)
      (deriv (fun s : ℝ ↦ (geodesic P Q s : Matrix n n ℝ)) t) = dist P Q ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  let H := cfc Real.log ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (Q : Matrix n n ℝ) *
    (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)))
  have hderiv : HasDerivAt (fun s : ℝ ↦ (geodesic P Q s : Matrix n n ℝ))
      ((P : Matrix n n ℝ) ^ (1 / 2 : ℝ) * (NormedSpace.exp (t • H) * H) *
        (P : Matrix n n ℝ) ^ (1 / 2 : ℝ)) t :=
    ((hasDerivAt_exp_smul_const H t).const_mul ((P : Matrix n n ℝ) ^ (1 / 2 : ℝ))).mul_const _
  have hexp_inv : NormedSpace.exp (t • H) * NormedSpace.exp (-(t • H)) = 1 := by
    rw [← Matrix.exp_add_of_commute (t • H) (-(t • H)) (Commute.neg_right (Commute.refl (t • H))),
      add_neg_cancel, NormedSpace.exp_zero]
  have hexp_inv' : NormedSpace.exp (-(t • H)) * NormedSpace.exp (t • H) = 1 := by
    rw [← Matrix.exp_add_of_commute (-(t • H)) (t • H) (Commute.neg_left (Commute.refl (t • H))),
      neg_add_cancel, NormedSpace.exp_zero]
  have hinv : ((geodesic P Q t : Matrix n n ℝ))⁻¹ =
      (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * NormedSpace.exp (-(t • H)) *
        (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) := Matrix.inv_eq_right_inv <| by
    change ((P : Matrix n n ℝ) ^ (1 / 2 : ℝ) * NormedSpace.exp (t • H) *
        (P : Matrix n n ℝ) ^ (1 / 2 : ℝ)) * _ = 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((P : Matrix n n ℝ) ^ (1 / 2 : ℝ)) ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))),
      rpow_half_mul_rpow_neg_half P.prop, Matrix.one_mul,
      ← Matrix.mul_assoc (NormedSpace.exp (t • H)), hexp_inv, Matrix.one_mul,
      rpow_half_mul_rpow_neg_half P.prop]
  rw [hderiv.deriv, traceMetric_def, hinv]
  have hsimp :
      ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * NormedSpace.exp (-(t • H)) *
          (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))) *
        ((P : Matrix n n ℝ) ^ (1 / 2 : ℝ) * (NormedSpace.exp (t • H) * H) *
          (P : Matrix n n ℝ) ^ (1 / 2 : ℝ)) =
      (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * H * (P : Matrix n n ℝ) ^ (1 / 2 : ℝ) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))) ((P : Matrix n n ℝ) ^ (1 / 2 : ℝ)),
      rpow_neg_half_mul_rpow_half P.prop, Matrix.one_mul,
      ← Matrix.mul_assoc (NormedSpace.exp (-(t • H))), hexp_inv', Matrix.one_mul]
  rw [Matrix.mul_assoc (_ * _), hsimp]
  have hsq :
      ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * H * (P : Matrix n n ℝ) ^ (1 / 2 : ℝ)) *
        ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * H * (P : Matrix n n ℝ) ^ (1 / 2 : ℝ)) =
      (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (H * H) * (P : Matrix n n ℝ) ^ (1 / 2 : ℝ) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((P : Matrix n n ℝ) ^ (1 / 2 : ℝ)) ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))),
      rpow_half_mul_rpow_neg_half P.prop, Matrix.one_mul]
  have hH_herm : H.IsHermitian := cfc_predicate Real.log _
  rw [hsq, trace_mul_cycle, rpow_half_mul_rpow_neg_half P.prop, Matrix.one_mul, dist_def,
    frobNorm_sq, frobNormSq_eq_trace_transpose_mul, ← conjTranspose_eq_transpose_of_trivial,
    hH_herm.eq]

end Geodesic

/-! ### 7. Nontrivial witnesses on `PosDefMatrix (Fin 2)` -/

section Witnesses

/-- Concrete witness on `PosDefMatrix (Fin 2)`: `diag(exp 1, 1)` has distance `1` from `1`. -/
theorem witness_dist_diag_exp_one :
    dist (⟨diagonal ![Real.exp 1, 1], PosDef.diagonal fun i ↦ by
      fin_cases i <;> simp [Real.exp_pos]⟩ : PosDefMatrix (Fin 2)) 1 = 1 := by
  rw [dist_one_right_eq_frobNorm, coe_mk]
  have hexp : diagonal ![Real.exp 1, 1] = NormedSpace.exp (diagonal (![1, 0] : Fin 2 → ℝ)) := by
    rw [Matrix.exp_diagonal]; congr 1; ext i; fin_cases i <;> simp [Real.exp_eq_exp_ℝ]
  rw [hexp, IsHermitian.cfc_log_exp (isHermitian_diagonal_of_self_adjoint ![1, 0]
    (IsSelfAdjoint.all _)), frobNorm_def, frobNormSq_def]
  simp [Fin.sum_univ_two]

/-- Non-identity congruence witness on `PosDefMatrix (Fin 2)`: scaling by `diag(2, 3)` is an
isometry preserving the unit distance between `diag(exp 1, 1)` and `1`. -/
theorem witness_congr_preserves_dist :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 3]
    have hA : IsUnit A := by
      rw [isUnit_iff_isUnit_det, det_diagonal, Fin.prod_univ_two]; norm_num
    let P : PosDefMatrix (Fin 2) :=
      ⟨diagonal ![Real.exp 1, 1], PosDef.diagonal fun i ↦ by
        fin_cases i <;> simp [Real.exp_pos]⟩
    dist (congr A hA P) (congr A hA 1) = 1 := by
  intro A hA P
  rw [dist_congr A hA P 1]
  exact witness_dist_diag_exp_one

end Witnesses

end PosDefMatrix

end Matrix
