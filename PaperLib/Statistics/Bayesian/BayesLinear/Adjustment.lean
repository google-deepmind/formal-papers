/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Bayesian.BayesLinear.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import TauCeti.Analysis.Matrix.SchurComplement

/-!
# Bayes Linear Adjustment, Belief Separation, and Subspace Prevision

Hilbert-space theory of Bayes linear belief adjustment, belief separation (sufficiency), and
closed-subspace orthogonal projection over real inner product spaces $H$ equipped with a unit
reference element $u \in H$ ($\|u\| = 1$):

1. **Adjusted expectation and adjusted variance (`ProbabilityTheory.adjustedExpectation`,
   `ProbabilityTheory.adjustedVariance`)**: affine belief updates
   $E_Z(X)_i = E_u(X_i) u + (\mathrm{Cov}_u(X, Z)\,\mathrm{Var}_u(Z)^+\,\tilde{Z})_i$ and
   residual variance matrices
   $\mathrm{Var}_Z(X) = \mathrm{Var}_u(X) - \mathrm{Cov}_u(X, Z)\,\mathrm{Var}_u(Z)^+\,
   \mathrm{Cov}_u(Z, X)$ valid unconditionally for singular observed variance matrices, with
   variational $L^2$ projection optimality, uniqueness among unbiased uncorrelated affine
   estimators, linearity and matrix equivariance, and positive-semidefinite Loewner variance
   reduction.
2. **Belief separation and Bayes linear sufficiency (`ProbabilityTheory.IsBeliefSeparated`)**:
   orthogonality of adjusted residuals given an intermediate collection $C$, equivalence to the
   Moore–Penrose covariance factorization
   $\mathrm{Cov}_u(A, B) = \mathrm{Cov}_u(A, C)\,\mathrm{Var}_u(C)^+\,\mathrm{Cov}_u(C, B)$,
   and invariance of adjusted expectations and adjusted variances under belief-separating affine
   summaries.
3. **Closed-subspace orthogonal projection (`ProbabilityTheory.subspacePrevision`)**:
   coordinatewise orthogonal projection $P_V(X)_i = \pi_V(X_i)$ onto a submodule $V \subseteq H$
   admitting an orthogonal projection, establishing conglomerability ($E_u(P_V(X)) = E_u(X)$ when
   $u \in V$), orthogonal inner-product, cross-covariance, squared-norm, and variance-matrix
   decompositions, and tower compatibility $E_Z(P_V(X)) = E_Z(X)$ for $V$-measurable data $Z$.
4. **Rank-deficient Euclidean witness (`ProbabilityTheory.exists_singular_bayesLinear_witness`)**:
   explicit realization on $\mathbb{R}^2$ exhibiting singular observed covariance, nontrivial
   belief update, strict Loewner variance reduction, and exact one-dimensional belief separation.

All results hold under standard Lean axioms.

## Main definitions

* `ProbabilityTheory.adjustedExpectation`, `ProbabilityTheory.adjustedVariance`: Bayes linear
  adjusted expectation and adjusted variance matrix via `Matrix.covariancePseudoInverse`.
* `ProbabilityTheory.IsBeliefSeparated`: belief separation of two families given an intermediate
  collection.
* `ProbabilityTheory.subspacePrevision`: coordinatewise orthogonal projection onto a submodule
  admitting an orthogonal projection.

## Main results

* `ProbabilityTheory.vecNormSq_sub_adjustedExpectation_le`,
  `ProbabilityTheory.eq_adjustedExpectation_of_affine_of_covMatrix_eq_zero`: variational
  optimality and uniqueness of adjusted expectation over affine estimators.
* `ProbabilityTheory.adjustedVariance_posSemidef`,
  `ProbabilityTheory.varMatrix_sub_adjustedVariance_posSemidef`: positive semidefiniteness of
  adjusted variance and prior-to-posterior variance reduction.
* `ProbabilityTheory.isBeliefSeparated_iff`,
  `ProbabilityTheory.adjustedExpectation_eq_of_isBeliefSeparated`,
  `ProbabilityTheory.adjustedVariance_eq_of_isBeliefSeparated`: covariance factorization and
  Bayes linear sufficiency.
* `ProbabilityTheory.vecPrevision_subspacePrevision`,
  `ProbabilityTheory.vecNormSq_sub_eq_add_subspacePrevision`,
  `ProbabilityTheory.varMatrix_sub_eq_add_subspacePrevision`,
  `ProbabilityTheory.adjustedExpectation_subspacePrevision`: conglomerability, orthogonal error
  decompositions, and adjustment compatibility.
* `ProbabilityTheory.exists_singular_bayesLinear_witness`: rank-deficient Euclidean witness.

## References

* M. Goldstein and D. Wooff, *Bayes Linear Statistics: Theory and Methods*,
  John Wiley & Sons, 2007, doi:10.1002/9780470065662.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed.,
  Springer Nature Switzerland, 2021, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.
* Cassandra Bird, Daniel Williamson, Sabina Leonelli, *On the meaning of uncertainty for ethical
  AI: philosophy and practice*, arXiv:2309.05529 (2023) (source licensed under CC BY 4.0).
-/

public section

open Matrix
open scoped InnerProductSpace MatrixOrder

namespace ProbabilityTheory

/-! ### 1. Adjusted expectation, adjusted variance, and projection optimality -/

section AdjustedBeliefs

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [Fintype κ] [DecidableEq κ]

/-- Bayes linear adjusted expectation $E_Z(X)$ of `X : ι → H` given `Z : κ → H` relative to a
reference element `u : H`:
$E_Z(X)_i = E_u(X_i) u + (\mathrm{Cov}_u(X, Z)\,\mathrm{Var}_u(Z)^+\,\tilde{Z})_i$. -/
@[expose] noncomputable def adjustedExpectation (u : H) (Z : κ → H) (X : ι → H) : ι → H :=
  fun i ↦ prevision u (X i) • u +
    matAction (covMatrix u X Z * (varMatrix u Z).covariancePseudoInverse) (vecCenter u Z) i

/-- Bayes linear adjusted variance matrix
$\mathrm{Var}_Z(X) = \mathrm{Var}_u(X) - \mathrm{Cov}_u(X, Z)\,\mathrm{Var}_u(Z)^+\,
\mathrm{Cov}_u(Z, X)$. -/
@[expose] noncomputable def adjustedVariance (u : H) (Z : κ → H) (X : ι → H) : Matrix ι ι ℝ :=
  varMatrix u X - covMatrix u X Z * (varMatrix u Z).covariancePseudoInverse * covMatrix u Z X

/-- Unfolding equation for `ProbabilityTheory.adjustedExpectation`. -/
theorem adjustedExpectation_def (u : H) (Z : κ → H) (X : ι → H) :
    adjustedExpectation u Z X = fun i ↦ prevision u (X i) • u +
      matAction (covMatrix u X Z * (varMatrix u Z).covariancePseudoInverse) (vecCenter u Z) i :=
  rfl

/-- Coordinate evaluation of `ProbabilityTheory.adjustedExpectation`. -/
@[simp, grind =]
theorem adjustedExpectation_apply (u : H) (Z : κ → H) (X : ι → H) (i : ι) :
    adjustedExpectation u Z X i = prevision u (X i) • u +
      matAction (covMatrix u X Z * (varMatrix u Z).covariancePseudoInverse) (vecCenter u Z) i :=
  rfl

/-- Unfolding equation for `ProbabilityTheory.adjustedVariance`. -/
theorem adjustedVariance_def (u : H) (Z : κ → H) (X : ι → H) :
    adjustedVariance u Z X =
      varMatrix u X -
        covMatrix u X Z * (varMatrix u Z).covariancePseudoInverse * covMatrix u Z X :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.adjustedVariance`. -/
@[simp, grind =]
theorem adjustedVariance_apply (u : H) (Z : κ → H) (X : ι → H) (i j : ι) :
    adjustedVariance u Z X i j =
      varMatrix u X i j -
        (covMatrix u X Z * (varMatrix u Z).covariancePseudoInverse * covMatrix u Z X) i j :=
  rfl

private lemma covMatrix_smul_unit_left {α β : Type*} {u : H} (hu : ‖u‖ = 1)
    (c : α → ℝ) (Y : β → H) :
    covMatrix u (fun i ↦ c i • u) Y = 0 := by
  ext i j
  simp [center_smul_unit hu (c i)]

private lemma covMatrix_smul_unit_right {α β : Type*} {u : H} (hu : ‖u‖ = 1)
    (X : α → H) (c : β → ℝ) :
    covMatrix u X (fun j ↦ c j • u) = 0 := by
  ext i j
  simp [center_smul_unit hu (c j)]

private lemma adjustedExpectation_eq_add_matAction (u : H) (Z : κ → H) (X : ι → H) :
    adjustedExpectation u Z X = (fun i ↦ prevision u (X i) • u) +
      matAction (covMatrix u X Z * (varMatrix u Z).covariancePseudoInverse) (vecCenter u Z) :=
  rfl

/-- Unbiasedness of adjusted expectation: `vecPrevision u (adjustedExpectation u Z X)` agrees
with `vecPrevision u X` whenever `‖u‖ = 1`. -/
theorem vecPrevision_adjustedExpectation {u : H} (hu : ‖u‖ = 1) (Z : κ → H) (X : ι → H) :
    vecPrevision u (adjustedExpectation u Z X) = vecPrevision u X := by
  ext i
  rw [vecPrevision_apply, adjustedExpectation_apply, prevision_add, prevision_smul,
    prevision_unit hu, mul_one]
  have hmat : prevision u (matAction (covMatrix u X Z *
      (varMatrix u Z).covariancePseudoInverse) (vecCenter u Z) i) = 0 := by
    rw [← vecPrevision_apply, vecPrevision_matAction, vecPrevision_vecCenter hu,
      Matrix.mulVec_zero, Pi.zero_apply]
  rw [hmat, add_zero, vecPrevision_apply]

/-- Cross-covariance of `adjustedExpectation u Z X` with an arbitrary family `Y : ν → H` on the
right factors as $\mathrm{Cov}_u(X, Z)\,\mathrm{Var}_u(Z)^+\,\mathrm{Cov}_u(Z, Y)$. -/
theorem covMatrix_adjustedExpectation_left {ν : Type*} {u : H} (hu : ‖u‖ = 1)
    (Z : κ → H) (X : ι → H) (Y : ν → H) :
    covMatrix u (adjustedExpectation u Z X) Y =
      covMatrix u X Z * (varMatrix u Z).covariancePseudoInverse * covMatrix u Z Y := by
  rw [adjustedExpectation_eq_add_matAction, covMatrix_add_left, covMatrix_smul_unit_left hu,
    zero_add, covMatrix_matAction_left, covMatrix_vecCenter_left hu, Matrix.mul_assoc]

/-- Cross-covariance of an arbitrary family `Y : ν → H` with `adjustedExpectation u Z X` on the
right factors as $\mathrm{Cov}_u(Y, Z)\,\mathrm{Var}_u(Z)^+\,\mathrm{Cov}_u(Z, X)$. -/
theorem covMatrix_right_adjustedExpectation {ν : Type*} {u : H} (hu : ‖u‖ = 1)
    (Y : ν → H) (Z : κ → H) (X : ι → H) :
    covMatrix u Y (adjustedExpectation u Z X) =
      covMatrix u Y Z * (varMatrix u Z).covariancePseudoInverse * covMatrix u Z X := by
  have hP : ((varMatrix u Z).covariancePseudoInverse)ᵀ =
      (varMatrix u Z).covariancePseudoInverse :=
    (Matrix.posSemidef_covariancePseudoInverse (varMatrix u Z)).isHermitian.eq
  rw [← covMatrix_transpose, covMatrix_adjustedExpectation_left hu, Matrix.transpose_mul,
    Matrix.transpose_mul, covMatrix_transpose, covMatrix_transpose, hP, Matrix.mul_assoc]

/-- Cross-covariance between `adjustedExpectation u Z X` and `Z` reproduces `covMatrix u X Z`. -/
theorem covMatrix_adjustedExpectation_right {u : H} (hu : ‖u‖ = 1) (Z : κ → H) (X : ι → H) :
    covMatrix u (adjustedExpectation u Z X) Z = covMatrix u X Z := by
  rw [covMatrix_adjustedExpectation_left hu, ← varMatrix_def,
    covMatrix_mul_covariancePseudoInverse_mul_varMatrix]

/-- The adjusted residual `X - adjustedExpectation u Z X` has zero cross-covariance with `Z` on
the right. -/
theorem covMatrix_sub_adjustedExpectation_right {u : H} (hu : ‖u‖ = 1)
    (Z : κ → H) (X : ι → H) :
    covMatrix u (X - adjustedExpectation u Z X) Z = 0 := by
  rw [covMatrix_sub_left, covMatrix_adjustedExpectation_right hu Z X, sub_self]

/-- The observation family `Z` has zero cross-covariance with the adjusted residual
`X - adjustedExpectation u Z X` on the right. -/
theorem covMatrix_sub_adjustedExpectation_left {u : H} (hu : ‖u‖ = 1)
    (Z : κ → H) (X : ι → H) :
    covMatrix u Z (X - adjustedExpectation u Z X) = 0 := by
  rw [← covMatrix_transpose, covMatrix_sub_adjustedExpectation_right hu Z X,
    Matrix.transpose_zero]

/-- Variance matrix of the adjusted expectation:
$\mathrm{Var}_u(E_Z(X)) = \mathrm{Cov}_u(X, Z)\,\mathrm{Var}_u(Z)^+\,\mathrm{Cov}_u(Z, X)$. -/
theorem varMatrix_adjustedExpectation {u : H} (hu : ‖u‖ = 1) (Z : κ → H) (X : ι → H) :
    varMatrix u (adjustedExpectation u Z X) =
      covMatrix u X Z * (varMatrix u Z).covariancePseudoInverse * covMatrix u Z X := by
  rw [varMatrix_def, covMatrix_adjustedExpectation_left hu, covMatrix_right_adjustedExpectation hu]
  calc covMatrix u X Z * (varMatrix u Z).covariancePseudoInverse *
        (covMatrix u Z Z * (varMatrix u Z).covariancePseudoInverse * covMatrix u Z X)
      = (covMatrix u X Z * (varMatrix u Z).covariancePseudoInverse * varMatrix u Z) *
          (varMatrix u Z).covariancePseudoInverse * covMatrix u Z X := by
        simp only [varMatrix_def, Matrix.mul_assoc]
    _ = covMatrix u X Z * (varMatrix u Z).covariancePseudoInverse * covMatrix u Z X := by
        rw [covMatrix_mul_covariancePseudoInverse_mul_varMatrix]

/-- Cross-covariance of `X` with its adjusted expectation `adjustedExpectation u Z X` equals the
variance matrix of `adjustedExpectation u Z X`. -/
theorem covMatrix_self_adjustedExpectation {u : H} (hu : ‖u‖ = 1) (Z : κ → H) (X : ι → H) :
    covMatrix u X (adjustedExpectation u Z X) = varMatrix u (adjustedExpectation u Z X) := by
  rw [covMatrix_right_adjustedExpectation hu, varMatrix_adjustedExpectation hu]

private lemma add_matAction_vecCenter_eq {α β : Type*} [Fintype β]
    (u : H) (c : ℝ) (M : Matrix α β ℝ) (Z : β → H) (i : α) :
    c • u + matAction M (vecCenter u Z) i =
      (c - (M *ᵥ vecPrevision u Z) i) • u + matAction M Z i := by
  have hcenter : vecCenter u Z = Z - fun j ↦ prevision u (Z j) • u := by
    ext j
    rw [vecCenter_apply, center_def, Pi.sub_apply]
  have hconst : matAction M (fun j ↦ prevision u (Z j) • u) i = (M *ᵥ vecPrevision u Z) i • u := by
    simp only [matAction_apply, Matrix.mulVec, dotProduct, vecPrevision_apply, Finset.sum_smul,
      smul_smul]
  rw [hcenter, matAction_sub_right, Pi.sub_apply, hconst, sub_smul]
  abel

private lemma adjustedExpectation_eq_affine (u : H) (Z : κ → H) (X : ι → H) :
    ∃ (c₀ : ι → ℝ) (M₀ : Matrix ι κ ℝ),
      adjustedExpectation u Z X = fun i ↦ c₀ i • u + matAction M₀ Z i := by
  let K := covMatrix u X Z * (varMatrix u Z).covariancePseudoInverse
  refine ⟨fun i ↦ prevision u (X i) - (K *ᵥ vecPrevision u Z) i, K, funext fun i ↦ ?_⟩
  simpa only [adjustedExpectation_apply] using
    add_matAction_vecCenter_eq u (prevision u (X i)) K Z i

/-- Orthogonality of the adjusted residual `X - adjustedExpectation u Z X` to every affine
estimator `i ↦ c i • u + matAction M Z i` in the `vecInner` pairing. -/
theorem vecInner_sub_adjustedExpectation_affine [Fintype ι] {u : H} (hu : ‖u‖ = 1)
    (Z : κ → H) (X : ι → H) (c : ι → ℝ) (M : Matrix ι κ ℝ) :
    vecInner (X - adjustedExpectation u Z X) (fun i ↦ c i • u + matAction M Z i) = 0 := by
  let R := X - adjustedExpectation u Z X
  let W : ι → H := fun i ↦ c i • u + matAction M Z i
  have hRprev : vecPrevision u R = 0 := by
    rw [vecPrevision_sub, vecPrevision_adjustedExpectation hu Z X, sub_self]
  have hRcov : covMatrix u R W = 0 := by
    have hW : W = (fun i ↦ c i • u) + matAction M Z := rfl
    rw [hW, covMatrix_add_right, covMatrix_smul_unit_right hu, zero_add, covMatrix_matAction_right,
      covMatrix_sub_adjustedExpectation_right hu Z X, Matrix.zero_mul]
  rw [vecInner_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hRi : center u (R i) = R i := by
    rw [center_def, ← vecPrevision_apply, hRprev, Pi.zero_apply, zero_smul, sub_zero]
  have hii : ⟪center u (R i), center u (W i)⟫_ℝ = 0 := by
    simpa only [covMatrix_apply, Matrix.zero_apply] using congrFun (congrFun hRcov i) i
  rw [inner_center_right hu, hRi] at hii
  exact hii

/-- Pythagorean decomposition of quadratic error around `adjustedExpectation u Z X` for every
affine estimator `i ↦ c i • u + matAction M Z i`. -/
theorem vecNormSq_sub_eq_add_adjustedExpectation [Fintype ι] {u : H} (hu : ‖u‖ = 1)
    (Z : κ → H) (X : ι → H) (c : ι → ℝ) (M : Matrix ι κ ℝ) :
    vecNormSq (X - fun i ↦ c i • u + matAction M Z i) =
      vecNormSq (X - adjustedExpectation u Z X) +
        vecNormSq (adjustedExpectation u Z X - fun i ↦ c i • u + matAction M Z i) := by
  let A := adjustedExpectation u Z X
  let W : ι → H := fun i ↦ c i • u + matAction M Z i
  obtain ⟨c₀, M₀, hA⟩ := adjustedExpectation_eq_affine u Z X
  have hWA : W - A = fun i ↦ (c i - c₀ i) • u + matAction (M - M₀) Z i := by
    ext i
    simp only [Pi.sub_apply, W, A, hA, matAction_sub, sub_smul]
    abel
  have horth : vecInner (X - A) (W - A) = 0 := by
    rw [hWA]
    exact vecInner_sub_adjustedExpectation_affine hu Z X (c - c₀) (M - M₀)
  have hdecomp : X - W = (X - A) - (W - A) := by
    ext i
    simp only [Pi.sub_apply]
    abel
  have hrev : vecNormSq (W - A) = vecNormSq (A - W) := by
    simp only [vecNormSq_def, Pi.sub_apply, norm_sub_rev]
  rw [hdecomp, vecNormSq_sub_eq_add_of_vecInner_eq_zero horth, hrev]

/-- Variational projection optimality: among all affine estimators
`i ↦ c i • u + matAction M Z i`, `adjustedExpectation u Z X` minimizes `vecNormSq (X - ·)`. -/
theorem vecNormSq_sub_adjustedExpectation_le [Fintype ι] {u : H} (hu : ‖u‖ = 1)
    (Z : κ → H) (X : ι → H) (c : ι → ℝ) (M : Matrix ι κ ℝ) :
    vecNormSq (X - adjustedExpectation u Z X) ≤
      vecNormSq (X - fun i ↦ c i • u + matAction M Z i) := by
  rw [vecNormSq_sub_eq_add_adjustedExpectation hu Z X c M]
  exact le_add_of_nonneg_right (vecNormSq_nonneg _)

/-- Uniqueness of Bayes linear adjusted expectation: any affine estimator
`W = fun i ↦ c i • u + matAction M Z i` with `vecPrevision u W = vecPrevision u X` and
`covMatrix u (X - W) Z = 0` equals `adjustedExpectation u Z X`. -/
theorem eq_adjustedExpectation_of_affine_of_covMatrix_eq_zero {u : H} (hu : ‖u‖ = 1)
    {Z : κ → H} {X W : ι → H} {c : ι → ℝ} {M : Matrix ι κ ℝ}
    (hW : W = fun i ↦ c i • u + matAction M Z i)
    (hprev : vecPrevision u W = vecPrevision u X)
    (hcov : covMatrix u (X - W) Z = 0) :
    W = adjustedExpectation u Z X := by
  let A := adjustedExpectation u Z X
  obtain ⟨c₀, M₀, hA⟩ := adjustedExpectation_eq_affine u Z X
  have hDprev : vecPrevision u (A - W) = 0 := by
    rw [vecPrevision_sub, vecPrevision_adjustedExpectation hu Z X, hprev, sub_self]
  have hDcov : covMatrix u (A - W) Z = 0 := by
    have hsub : A - W = (X - W) - (X - A) := by
      ext i
      simp only [Pi.sub_apply]
      abel
    rw [hsub, covMatrix_sub_left, hcov, covMatrix_sub_adjustedExpectation_right hu Z X, sub_self]
  have hDA : A - W = (fun i ↦ (c₀ i - c i) • u) + matAction (M₀ - M) Z := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, A, hA, hW, matAction_sub, sub_smul]
    abel
  have hDcov2 : covMatrix u (A - W) (A - W) = 0 := by
    calc covMatrix u (A - W) (A - W)
        = covMatrix u (A - W) ((fun i ↦ (c₀ i - c i) • u) + matAction (M₀ - M) Z) := by
          rw [← hDA]
      _ = 0 := by
          rw [covMatrix_add_right, covMatrix_smul_unit_right hu, zero_add,
            covMatrix_matAction_right, hDcov, Matrix.zero_mul]
  ext i
  have hDi : center u ((A - W) i) = (A - W) i := by
    rw [center_def, ← vecPrevision_apply, hDprev, Pi.zero_apply, zero_smul, sub_zero]
  have hnorm : ‖(A - W) i‖ ^ 2 = 0 := by
    have hii : ⟪center u ((A - W) i), center u ((A - W) i)⟫_ℝ = 0 := by
      simpa only [covMatrix_apply, Matrix.zero_apply] using congrFun (congrFun hDcov2 i) i
    rwa [hDi, real_inner_self_eq_norm_sq] at hii
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))).symm

/-- Additivity of `adjustedExpectation u Z` in its target argument. -/
theorem adjustedExpectation_add (u : H) (Z : κ → H) (X Y : ι → H) :
    adjustedExpectation u Z (X + Y) =
      adjustedExpectation u Z X + adjustedExpectation u Z Y := by
  ext i
  simp only [adjustedExpectation_apply, Pi.add_apply, prevision_add, add_smul, covMatrix_add_left,
    Matrix.add_mul, matAction_add]
  abel

/-- Subtraction compatibility of `adjustedExpectation u Z` in its target argument. -/
theorem adjustedExpectation_sub (u : H) (Z : κ → H) (X Y : ι → H) :
    adjustedExpectation u Z (X - Y) =
      adjustedExpectation u Z X - adjustedExpectation u Z Y := by
  ext i
  simp only [adjustedExpectation_apply, Pi.sub_apply, prevision_sub, sub_smul, covMatrix_sub_left,
    Matrix.sub_mul, matAction_sub]
  abel

/-- Scalar homogeneity of `adjustedExpectation u Z` in its target argument. -/
theorem adjustedExpectation_smul (u : H) (Z : κ → H) (c : ℝ) (X : ι → H) :
    adjustedExpectation u Z (c • X) = c • adjustedExpectation u Z X := by
  ext i
  simp only [adjustedExpectation_apply, Pi.smul_apply, prevision_smul, smul_smul,
    covMatrix_smul_left, Matrix.smul_mul, matAction_smul, smul_add]

/-- Equivariance of `adjustedExpectation u Z` under left matrix actions `matAction M`. -/
theorem adjustedExpectation_matAction {τ : Type*} [Fintype ι]
    (u : H) (Z : κ → H) (M : Matrix τ ι ℝ) (X : ι → H) :
    adjustedExpectation u Z (matAction M X) = matAction M (adjustedExpectation u Z X) := by
  rw [adjustedExpectation_eq_add_matAction, adjustedExpectation_eq_add_matAction,
    matAction_add_right, covMatrix_matAction_left, Matrix.mul_assoc, matAction_mul]
  congr 1
  ext k
  simp [prevision_sum, Finset.sum_smul, smul_smul]

/-- Adjusted expectation of a deterministic multiple `i ↦ c i • u` leaves it unchanged. -/
theorem adjustedExpectation_const {u : H} (hu : ‖u‖ = 1) (Z : κ → H) (c : ι → ℝ) :
    adjustedExpectation u Z (fun i ↦ c i • u) = fun i ↦ c i • u := by
  refine (eq_adjustedExpectation_of_affine_of_covMatrix_eq_zero hu (c := c) (M := 0) ?_ rfl
    ?_).symm
  · ext i
    simp
  · rw [sub_self, covMatrix_zero_left]

/-- When `covMatrix u X Z = 0`, `adjustedExpectation u Z X` reduces to the prior prevision
`i ↦ prevision u (X i) • u`. -/
theorem adjustedExpectation_of_covMatrix_eq_zero (u : H) {Z : κ → H} {X : ι → H}
    (h : covMatrix u X Z = 0) :
    adjustedExpectation u Z X = fun i ↦ prevision u (X i) • u := by
  ext i
  simp [adjustedExpectation_apply, h]

/-- Adjusting `Z` by itself recovers `Z` whenever `‖u‖ = 1`. -/
theorem adjustedExpectation_self {u : H} (hu : ‖u‖ = 1) (Z : κ → H) :
    adjustedExpectation u Z Z = Z := by
  refine (eq_adjustedExpectation_of_affine_of_covMatrix_eq_zero hu (c := 0) (M := 1) ?_ rfl
    ?_).symm
  · ext i
    rw [← congrFun (matAction_one Z) i]
    simp
  · rw [sub_self, covMatrix_zero_left]

/-- The variance matrix of the adjusted residual `X - adjustedExpectation u Z X` equals
`adjustedVariance u Z X`. -/
theorem varMatrix_sub_adjustedExpectation_eq {u : H} (hu : ‖u‖ = 1) (Z : κ → H) (X : ι → H) :
    varMatrix u (X - adjustedExpectation u Z X) = adjustedVariance u Z X := by
  have hAX : covMatrix u (adjustedExpectation u Z X) X =
      varMatrix u (adjustedExpectation u Z X) := by
    rw [covMatrix_adjustedExpectation_left hu, varMatrix_adjustedExpectation hu]
  rw [varMatrix_def, covMatrix_sub_left, covMatrix_sub_right, covMatrix_sub_right,
    ← varMatrix_def, ← varMatrix_def, covMatrix_self_adjustedExpectation hu, hAX,
    sub_self, sub_zero, varMatrix_adjustedExpectation hu, adjustedVariance_def]

/-- Positive semidefiniteness of `adjustedVariance u Z X` as a generalized Schur complement. -/
theorem adjustedVariance_posSemidef (u : H) (Z : κ → H) (X : ι → H) :
    (adjustedVariance u Z X).PosSemidef := by
  let S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := varMatrix u (Sum.elim X Z)
  have hS : S.PosSemidef := varMatrix_posSemidef u (Sum.elim X Z)
  have hblk : S = Matrix.fromBlocks (varMatrix u X) (covMatrix u X Z)
      (covMatrix u X Z)ᴴ (varMatrix u Z) := by
    ext (i | i) (j | j) <;> simp [S, real_inner_comm]
  rw [hblk] at hS
  have hschur := hS.schur_complement₂₂_covariancePseudoInverse
  have hct : (covMatrix u X Z)ᴴ = covMatrix u Z X := covMatrix_transpose u X Z
  rwa [hct, ← adjustedVariance_def] at hschur

/-- Positive semidefiniteness of the variance reduction
`varMatrix u X - adjustedVariance u Z X`. -/
theorem varMatrix_sub_adjustedVariance_posSemidef (u : H) (Z : κ → H) (X : ι → H) :
    (varMatrix u X - adjustedVariance u Z X).PosSemidef := by
  let B := covMatrix u X Z
  let P := (varMatrix u Z).covariancePseudoInverse
  have hP : P.PosSemidef := Matrix.posSemidef_covariancePseudoInverse (varMatrix u Z)
  have hct : Bᴴ = covMatrix u Z X := covMatrix_transpose u X Z
  have heq : varMatrix u X - adjustedVariance u Z X = B * P * Bᴴ := by
    rw [adjustedVariance_def, sub_sub_cancel, ← hct]
  rw [heq]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hP.isHermitian.eq, ← Matrix.mul_assoc]
  · let B' : Matrix x.support κ ℝ := fun i k ↦ B i.val k
    have hpsd : (B' * P * B'ᴴ).PosSemidef := hP.mul_mul_conjTranspose_same B'
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 fun i ↦ x i.val
    have hij (i j : x.support) : (B' * P * B'ᴴ) i j = (B * P * Bᴴ) i.val j.val := rfl
    have hsum : (star fun i : x.support ↦ x i.val) ⬝ᵥ ((B' * P * B'ᴴ) *ᵥ fun i ↦ x i.val) =
        x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (B * P * Bᴴ) i j * xj := by
      simp only [dotProduct, Matrix.mulVec, hij, Finsupp.sum, Pi.star_apply, star_trivial,
        Finset.mul_sum]
      refine (Finset.sum_coe_sort x.support
        (fun a ↦ ∑ j : x.support, x a * ((B * P * Bᴴ) a j.val * x j.val))).trans ?_
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      refine (Finset.sum_coe_sort x.support
        (fun b ↦ x a * ((B * P * Bᴴ) a b * x b))).trans ?_
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    exact hsum ▸ hv

/-- Coordinatewise diagonal variance reduction:
`adjustedVariance u Z X i i ≤ varMatrix u X i i` for every `i : ι`. -/
theorem adjustedVariance_diag_le (u : H) (Z : κ → H) (X : ι → H) (i : ι) :
    adjustedVariance u Z X i i ≤ varMatrix u X i i := by
  have hdiag : 0 ≤ (varMatrix u X - adjustedVariance u Z X) i i :=
    (varMatrix_sub_adjustedVariance_posSemidef u Z X).diag_nonneg
  rwa [Matrix.sub_apply, sub_nonneg] at hdiag

/-- Minimum quadratic estimation error `vecNormSq (X - adjustedExpectation u Z X)` equals the
trace of `adjustedVariance u Z X`. -/
theorem vecNormSq_sub_adjustedExpectation_eq_trace [Fintype ι] {u : H} (hu : ‖u‖ = 1)
    (Z : κ → H) (X : ι → H) :
    vecNormSq (X - adjustedExpectation u Z X) = Matrix.trace (adjustedVariance u Z X) := by
  have hprev : vecPrevision u (X - adjustedExpectation u Z X) = 0 := by
    rw [vecPrevision_sub, vecPrevision_adjustedExpectation hu Z X, sub_self]
  rw [vecNormSq_eq_trace_varMatrix_of_vecPrevision_eq_zero u hprev,
    varMatrix_sub_adjustedExpectation_eq hu Z X]

end AdjustedBeliefs

/-! ### 2. Belief separation and Bayes linear sufficiency -/

section BeliefSeparation

variable {H ι κ τ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [Fintype τ] [DecidableEq τ]

/-- Indexed families `A : ι → H` and `B : κ → H` are *belief separated* given `C : τ → H`
relative to `u : H` if their adjusted residuals `A - adjustedExpectation u C A` and
`B - adjustedExpectation u C B` have zero cross-covariance. -/
@[expose] def IsBeliefSeparated (u : H) (A : ι → H) (B : κ → H) (C : τ → H) : Prop :=
  covMatrix u (A - adjustedExpectation u C A) (B - adjustedExpectation u C B) = 0

/-- Unfolding equivalence for `ProbabilityTheory.IsBeliefSeparated`. -/
theorem isBeliefSeparated_def (u : H) (A : ι → H) (B : κ → H) (C : τ → H) :
    IsBeliefSeparated u A B C ↔
      covMatrix u (A - adjustedExpectation u C A) (B - adjustedExpectation u C B) = 0 :=
  Iff.rfl

/-- Symmetry of belief separation in its first two arguments. -/
theorem IsBeliefSeparated.symm {u : H} {A : ι → H} {B : κ → H} {C : τ → H}
    (h : IsBeliefSeparated u A B C) : IsBeliefSeparated u B A C := by
  rw [isBeliefSeparated_def] at h ⊢
  rw [← covMatrix_transpose, h, Matrix.transpose_zero]

/-- One-sided residual characterization of belief separation: `IsBeliefSeparated u A B C` holds
if and only if `covMatrix u (A - adjustedExpectation u C A) B = 0`. -/
theorem isBeliefSeparated_iff_covMatrix_sub_left {u : H} (hu : ‖u‖ = 1)
    (A : ι → H) (B : κ → H) (C : τ → H) :
    IsBeliefSeparated u A B C ↔ covMatrix u (A - adjustedExpectation u C A) B = 0 := by
  have horth : covMatrix u (A - adjustedExpectation u C A) (adjustedExpectation u C B) = 0 := by
    rw [covMatrix_right_adjustedExpectation hu, covMatrix_sub_adjustedExpectation_right hu C A,
      Matrix.zero_mul, Matrix.zero_mul]
  rw [isBeliefSeparated_def, covMatrix_sub_right, horth, sub_zero]

/-- Covariance-factorization characterization of belief separation:
$\mathrm{Cov}_u(A, B) = \mathrm{Cov}_u(A, C)\,\mathrm{Var}_u(C)^+\,\mathrm{Cov}_u(C, B)$. -/
@[simp, grind =]
theorem isBeliefSeparated_iff {u : H} (hu : ‖u‖ = 1) (A : ι → H) (B : κ → H) (C : τ → H) :
    IsBeliefSeparated u A B C ↔
      covMatrix u A B =
        covMatrix u A C * (varMatrix u C).covariancePseudoInverse * covMatrix u C B := by
  rw [isBeliefSeparated_iff_covMatrix_sub_left hu A B C, covMatrix_sub_left,
    covMatrix_adjustedExpectation_left hu, sub_eq_zero]

/-- Bayes linear sufficiency for adjusted expectation: if `C` is an affine transformation of `Z`
and `Z` is belief separated from `μ` given `C`, then adjusting `μ` by `Z` agrees with adjusting
`μ` by `C`. -/
theorem adjustedExpectation_eq_of_isBeliefSeparated [Fintype κ] [DecidableEq κ]
    {u : H} (hu : ‖u‖ = 1) {Z : κ → H} {μ : ι → H} {C : τ → H}
    {c : τ → ℝ} {M : Matrix τ κ ℝ}
    (hsep : IsBeliefSeparated u Z μ C)
    (hC : C = fun i ↦ c i • u + matAction M Z i) :
    adjustedExpectation u Z μ = adjustedExpectation u C μ := by
  let W := adjustedExpectation u C μ
  let K := covMatrix u μ C * (varMatrix u C).covariancePseudoInverse
  have hcenterC : vecCenter u C = matAction M (vecCenter u Z) := by
    ext i
    rw [vecCenter_apply, hC, center_add, center_smul_unit hu, zero_add,
      ← vecCenter_apply, vecCenter_matAction]
  have hWaffine : W = fun i ↦
      (prevision u (μ i) - ((K * M) *ᵥ vecPrevision u Z) i) • u + matAction (K * M) Z i := by
    ext i
    dsimp only [W]
    rw [adjustedExpectation_apply, hcenterC, ← matAction_mul]
    exact add_matAction_vecCenter_eq u (prevision u (μ i)) (K * M) Z i
  have hprev : vecPrevision u W = vecPrevision u μ :=
    vecPrevision_adjustedExpectation hu C μ
  have hμZ : covMatrix u μ Z =
      covMatrix u μ C * (varMatrix u C).covariancePseudoInverse * covMatrix u C Z :=
    (isBeliefSeparated_iff hu μ Z C).mp hsep.symm
  have hcov : covMatrix u (μ - W) Z = 0 := by
    rw [covMatrix_sub_left, covMatrix_adjustedExpectation_left hu C μ Z, ← hμZ, sub_self]
  exact (eq_adjustedExpectation_of_affine_of_covMatrix_eq_zero hu hWaffine hprev hcov).symm

/-- Bayes linear sufficiency for adjusted variance: if `C` is an affine transformation of `Z` and
`Z` is belief separated from `μ` given `C`, then `adjustedVariance u Z μ` equals
`adjustedVariance u C μ`. -/
theorem adjustedVariance_eq_of_isBeliefSeparated [Fintype κ] [DecidableEq κ]
    {u : H} (hu : ‖u‖ = 1) {Z : κ → H} {μ : ι → H} {C : τ → H}
    {c : τ → ℝ} {M : Matrix τ κ ℝ}
    (hsep : IsBeliefSeparated u Z μ C)
    (hC : C = fun i ↦ c i • u + matAction M Z i) :
    adjustedVariance u Z μ = adjustedVariance u C μ := by
  rw [← varMatrix_sub_adjustedExpectation_eq hu Z μ,
    adjustedExpectation_eq_of_isBeliefSeparated hu hsep hC,
    varMatrix_sub_adjustedExpectation_eq hu C μ]

end BeliefSeparation

/-! ### 3. Closed-subspace orthogonal projection (conglomerable subspace prevision) -/

section SubspacePrevision

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Coordinatewise orthogonal projection `i ↦ V.starProjection (X i)` of an indexed family
`X : ι → H` onto a submodule `V : Submodule ℝ H` admitting an orthogonal projection. -/
@[expose] noncomputable def subspacePrevision (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    (X : ι → H) : ι → H :=
  fun i ↦ V.starProjection (X i)

/-- Unfolding equation for `ProbabilityTheory.subspacePrevision`. -/
theorem subspacePrevision_def (V : Submodule ℝ H) [V.HasOrthogonalProjection] (X : ι → H) :
    subspacePrevision V X = fun i ↦ V.starProjection (X i) :=
  rfl

/-- Coordinate evaluation of `ProbabilityTheory.subspacePrevision`. -/
@[simp, grind =]
theorem subspacePrevision_apply (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    (X : ι → H) (i : ι) :
    subspacePrevision V X i = V.starProjection (X i) :=
  rfl

/-- Every coordinate of `subspacePrevision V X` belongs to `V`. -/
theorem subspacePrevision_mem (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    (X : ι → H) (i : ι) :
    subspacePrevision V X i ∈ V :=
  V.starProjection_apply_mem (X i)

/-- `subspacePrevision V` fixes every family `X` whose coordinates already lie in `V`. -/
theorem subspacePrevision_eq_self {V : Submodule ℝ H} [V.HasOrthogonalProjection]
    {X : ι → H} (hX : ∀ i, X i ∈ V) :
    subspacePrevision V X = X := by
  ext i
  exact V.starProjection_eq_self_iff.mpr (hX i)

/-- Additivity of `ProbabilityTheory.subspacePrevision`. -/
@[simp]
theorem subspacePrevision_add (V : Submodule ℝ H) [V.HasOrthogonalProjection] (X Y : ι → H) :
    subspacePrevision V (X + Y) = subspacePrevision V X + subspacePrevision V Y := by
  ext i
  simp [map_add]

/-- Subtraction compatibility of `ProbabilityTheory.subspacePrevision`. -/
@[simp]
theorem subspacePrevision_sub (V : Submodule ℝ H) [V.HasOrthogonalProjection] (X Y : ι → H) :
    subspacePrevision V (X - Y) = subspacePrevision V X - subspacePrevision V Y := by
  ext i
  simp [map_sub]

/-- Scalar homogeneity of `ProbabilityTheory.subspacePrevision`. -/
@[simp]
theorem subspacePrevision_smul (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    (c : ℝ) (X : ι → H) :
    subspacePrevision V (c • X) = c • subspacePrevision V X := by
  ext i
  simp [map_smul]

private lemma prevision_subspacePrevision_apply {V : Submodule ℝ H}
    [V.HasOrthogonalProjection] {u : H} (huV : u ∈ V) (X : ι → H) (i : ι) :
    prevision u (subspacePrevision V X i) = prevision u (X i) := by
  rw [subspacePrevision_apply, prevision_def, V.inner_starProjection_left_eq_right,
    V.starProjection_eq_self_iff.mpr huV, ← prevision_def]

/-- Conglomerability (iterated prevision law): whenever `u ∈ V`, projecting onto `V` preserves
prior vector prevision `vecPrevision u`. -/
theorem vecPrevision_subspacePrevision {V : Submodule ℝ H} [V.HasOrthogonalProjection]
    {u : H} (huV : u ∈ V) (X : ι → H) :
    vecPrevision u (subspacePrevision V X) = vecPrevision u X := by
  ext i
  exact prevision_subspacePrevision_apply huV X i

/-- Cross-covariance invariance on `V`: when `u ∈ V` and every `Z j ∈ V`, replacing `X` by
`subspacePrevision V X` leaves `covMatrix u · Z` unchanged. -/
theorem covMatrix_subspacePrevision_left {V : Submodule ℝ H} [V.HasOrthogonalProjection]
    {u : H} (huV : u ∈ V) (X : ι → H) {Z : κ → H} (hZ : ∀ j, Z j ∈ V) :
    covMatrix u (subspacePrevision V X) Z = covMatrix u X Z := by
  symm
  rw [← sub_eq_zero, ← covMatrix_sub_left]
  ext i j
  rw [covMatrix_apply, Matrix.zero_apply]
  have hprev : prevision u ((X - subspacePrevision V X) i) = 0 := by
    rw [Pi.sub_apply, prevision_sub, prevision_subspacePrevision_apply huV X i, sub_self]
  have hleft : center u ((X - subspacePrevision V X) i) = X i - V.starProjection (X i) := by
    rw [center_def, hprev, zero_smul, sub_zero, Pi.sub_apply, subspacePrevision_apply]
  have hmem : center u (Z j) ∈ V := by
    rw [center_def]
    exact V.sub_mem (hZ j) (V.smul_mem _ huV)
  rw [hleft]
  exact V.starProjection_inner_eq_zero (X i) _ hmem

/-- Coordinatewise orthogonality of the projection residual `X i - subspacePrevision V X i` to
`subspacePrevision V X i - W i` for any `W i ∈ V`. -/
theorem inner_sub_subspacePrevision {V : Submodule ℝ H} [V.HasOrthogonalProjection]
    (X : ι → H) {W : ι → H} {i : ι} (hWi : W i ∈ V) :
    ⟪X i - subspacePrevision V X i, subspacePrevision V X i - W i⟫_ℝ = 0 :=
  V.starProjection_inner_eq_zero (X i) _ (V.sub_mem (subspacePrevision_mem V X i) hWi)

/-- Collection-level orthogonality `vecInner (X - subspacePrevision V X)
(subspacePrevision V X - W) = 0` for any family `W` in `V`. -/
theorem vecInner_sub_subspacePrevision [Fintype ι] {V : Submodule ℝ H}
    [V.HasOrthogonalProjection] (X : ι → H) {W : ι → H} (hW : ∀ i, W i ∈ V) :
    vecInner (X - subspacePrevision V X) (subspacePrevision V X - W) = 0 := by
  rw [vecInner_def]
  exact Finset.sum_eq_zero fun i _ ↦ inner_sub_subspacePrevision X (hW i)

/-- Cross-covariance orthogonality between the unresolvable residual `X - subspacePrevision V X`
and `subspacePrevision V X - W` whenever `u ∈ V` and `∀ i, W i ∈ V`. -/
theorem covMatrix_sub_subspacePrevision {V : Submodule ℝ H} [V.HasOrthogonalProjection]
    {u : H} (huV : u ∈ V) (X : ι → H) {W : ι → H} (hW : ∀ i, W i ∈ V) :
    covMatrix u (X - subspacePrevision V X) (subspacePrevision V X - W) = 0 := by
  have hsubV : ∀ i, (subspacePrevision V X - W) i ∈ V := fun i ↦
    V.sub_mem (subspacePrevision_mem V X i) (hW i)
  rw [covMatrix_sub_left, covMatrix_subspacePrevision_left huV X hsubV, sub_self]

/-- Coordinatewise Pythagorean squared-norm decomposition through `subspacePrevision V X i` for
any `W i ∈ V`. -/
theorem norm_sq_sub_eq_add_subspacePrevision {V : Submodule ℝ H} [V.HasOrthogonalProjection]
    (X : ι → H) {W : ι → H} {i : ι} (hWi : W i ∈ V) :
    ‖X i - W i‖ ^ 2 =
      ‖X i - subspacePrevision V X i‖ ^ 2 + ‖subspacePrevision V X i - W i‖ ^ 2 := by
  have hsplit : X i - W i =
      (X i - subspacePrevision V X i) + (subspacePrevision V X i - W i) := by
    abel
  rw [hsplit, norm_add_sq_real, inner_sub_subspacePrevision X hWi, mul_zero, add_zero]

/-- Collection-level Pythagorean `vecNormSq` decomposition through `subspacePrevision V X` for
any family `W` in `V`. -/
theorem vecNormSq_sub_eq_add_subspacePrevision [Fintype ι] {V : Submodule ℝ H}
    [V.HasOrthogonalProjection] (X : ι → H) {W : ι → H} (hW : ∀ i, W i ∈ V) :
    vecNormSq (X - W) =
      vecNormSq (X - subspacePrevision V X) + vecNormSq (subspacePrevision V X - W) := by
  simp only [vecNormSq_def, Pi.sub_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ norm_sq_sub_eq_add_subspacePrevision X (hW i)

/-- Additive variance-matrix decomposition of estimation error `X - W` through
`subspacePrevision V X` whenever `u ∈ V` and `∀ i, W i ∈ V`. -/
theorem varMatrix_sub_eq_add_subspacePrevision {V : Submodule ℝ H} [V.HasOrthogonalProjection]
    {u : H} (huV : u ∈ V) (X : ι → H) {W : ι → H} (hW : ∀ i, W i ∈ V) :
    varMatrix u (X - W) =
      varMatrix u (X - subspacePrevision V X) + varMatrix u (subspacePrevision V X - W) := by
  have hdecomp : X - W = (X - subspacePrevision V X) + (subspacePrevision V X - W) := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, sub_add_sub_cancel]
  rw [hdecomp]
  exact varMatrix_add_of_covMatrix_eq_zero u (covMatrix_sub_subspacePrevision huV X hW)

/-- Whenever `u ∈ V` and every `Z j ∈ V`, every coordinate of `adjustedExpectation u Z X` lies in
`V`. -/
theorem adjustedExpectation_mem_subspace [Fintype κ] [DecidableEq κ]
    {V : Submodule ℝ H} {u : H} (huV : u ∈ V) {Z : κ → H} (hZ : ∀ j, Z j ∈ V)
    (X : ι → H) (i : ι) :
    adjustedExpectation u Z X i ∈ V := by
  rw [adjustedExpectation_apply, matAction_apply]
  refine V.add_mem (V.smul_mem _ huV) (V.sum_mem fun j _ ↦ V.smul_mem _ ?_)
  rw [vecCenter_apply, center_def]
  exact V.sub_mem (hZ j) (V.smul_mem _ huV)

/-- Tower compatibility between closed-subspace projection and Bayes linear adjustment: when
`u ∈ V` and `∀ j, Z j ∈ V`, adjusting `subspacePrevision V X` by `Z` equals adjusting `X` by
`Z`. -/
theorem adjustedExpectation_subspacePrevision [Fintype κ] [DecidableEq κ]
    {V : Submodule ℝ H} [V.HasOrthogonalProjection] {u : H} (huV : u ∈ V)
    {Z : κ → H} (hZ : ∀ j, Z j ∈ V) (X : ι → H) :
    adjustedExpectation u Z (subspacePrevision V X) = adjustedExpectation u Z X := by
  ext i
  rw [adjustedExpectation_apply, adjustedExpectation_apply,
    prevision_subspacePrevision_apply huV X i, covMatrix_subspacePrevision_left huV X hZ]

end SubspacePrevision

/-! ### 4. Rank-deficient Euclidean witness -/

section Witness

private noncomputable def witnessU : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

private noncomputable def witnessX : Fin 1 → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 ![2, 3]

private noncomputable def witnessZ : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 2]
  | 1 => WithLp.toLp 2 ![-1, 4]

private noncomputable def witnessC : Fin 1 → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 ![0, 1]

private lemma witnessU_norm : ‖witnessU‖ = 1 := by
  have hsq : ‖witnessU‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [witnessU, dotProduct, Fin.sum_univ_two]
  nlinarith [norm_nonneg witnessU]

private lemma witnessVarZ_eq :
    varMatrix witnessU witnessZ = Matrix.of ![![4, 8], ![8, 16]] := by
  ext i j
  rw [varMatrix_apply, EuclideanSpace.inner_eq_star_dotProduct]
  fin_cases i <;> fin_cases j <;>
    simp [center_def, prevision_def, witnessU, witnessZ,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] <;>
    norm_num

private lemma witnessVarZ_pinv_eq :
    (varMatrix witnessU witnessZ).covariancePseudoInverse =
      Matrix.of ![![(1 : ℝ) / 100, 1 / 50], ![1 / 50, 1 / 25]] := by
  rw [witnessVarZ_eq]
  refine (Matrix.eq_covariancePseudoInverse_of_penrose
    (witnessVarZ_eq ▸ varMatrix_posSemidef witnessU witnessZ) ?_ ?_ ?_ ?_).symm <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        norm_num

private lemma witnessCovXZ_eq :
    covMatrix witnessU witnessX witnessZ = Matrix.of ![![6, 12]] := by
  ext i j
  rw [covMatrix_apply, EuclideanSpace.inner_eq_star_dotProduct]
  fin_cases i
  fin_cases j <;>
    simp [center_def, prevision_def, witnessU, witnessX, witnessZ,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] <;>
    norm_num

private lemma witnessVarX_eq :
    varMatrix witnessU witnessX = Matrix.of ![![9]] := by
  ext i j
  rw [varMatrix_apply, EuclideanSpace.inner_eq_star_dotProduct]
  fin_cases i
  fin_cases j
  simp [center_def, prevision_def, witnessU, witnessX,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  norm_num

private lemma witnessAdjVar_eq :
    adjustedVariance witnessU witnessZ witnessX = Matrix.of ![![0]] := by
  rw [adjustedVariance_def, witnessVarX_eq, witnessCovXZ_eq, witnessVarZ_pinv_eq,
    ← covMatrix_transpose, witnessCovXZ_eq]
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.vecHead, Matrix.vecTail, Function.swap]
  norm_num

private lemma witness_isBeliefSeparated :
    IsBeliefSeparated witnessU witnessZ witnessX witnessC := by
  rw [isBeliefSeparated_iff witnessU_norm]
  have hvarC : varMatrix witnessU witnessC = 1 := by
    ext i j
    rw [varMatrix_apply, EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases i
    fin_cases j
    simp [center_def, prevision_def, witnessU, witnessC,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hvarC_pinv : (varMatrix witnessU witnessC).covariancePseudoInverse = Matrix.of ![![1]] := by
    rw [hvarC]
    have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).covariancePseudoInverse = 1 :=
      (Matrix.eq_covariancePseudoInverse_of_penrose Matrix.PosSemidef.one
        (by simp) (by simp) (by simp) (by simp)).symm
    rw [h1]
    ext i j
    fin_cases i
    fin_cases j
    simp
  have hcovZC : covMatrix witnessU witnessZ witnessC = Matrix.of ![![2], ![4]] := by
    ext i j
    rw [covMatrix_apply, EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases j
    fin_cases i <;>
      simp [center_def, prevision_def, witnessU, witnessZ, witnessC,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hcovCX : covMatrix witnessU witnessC witnessX = Matrix.of ![![3]] := by
    ext i j
    rw [covMatrix_apply, EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases i
    fin_cases j
    simp [center_def, prevision_def, witnessU, witnessC, witnessX,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  rw [← covMatrix_transpose witnessU witnessX witnessZ, witnessCovXZ_eq, hcovZC, hvarC_pinv,
    hcovCX]
  ext i j
  fin_cases j
  fin_cases i <;> simp [Matrix.mul_apply, Matrix.transpose_apply] <;> norm_num

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` exhibiting a unit reference vector `u`, a
target `X`, a singular observed variance matrix `varMatrix u Z` (`det = 0`), a nontrivial adjusted
expectation `adjustedExpectation u Z X 0 ≠ prevision u (X 0) • u`, strict Loewner and entrywise
variance reduction, and a one-dimensional belief-separating affine summary `C` satisfying
`IsBeliefSeparated u Z X C` and `adjustedExpectation u Z X = adjustedExpectation u C X`. -/
theorem exists_singular_bayesLinear_witness :
    ∃ (u : EuclideanSpace ℝ (Fin 2)) (X : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (Z : Fin 2 → EuclideanSpace ℝ (Fin 2)) (C : Fin 1 → EuclideanSpace ℝ (Fin 2)),
      ‖u‖ = 1 ∧
      (varMatrix u Z).det = 0 ∧
      adjustedExpectation u Z X 0 ≠ prevision u (X 0) • u ∧
      adjustedVariance u Z X < varMatrix u X ∧
      adjustedVariance u Z X 0 0 < varMatrix u X 0 0 ∧
      IsBeliefSeparated u Z X C ∧
      adjustedExpectation u Z X = adjustedExpectation u C X := by
  refine ⟨witnessU, witnessX, witnessZ, witnessC, witnessU_norm, ?_, ?_, ?_, ?_,
    witness_isBeliefSeparated, ?_⟩
  · rw [witnessVarZ_eq, Matrix.det_fin_two_of]
    norm_num
  · have hadj : adjustedExpectation witnessU witnessZ witnessX 0 = witnessX 0 := by
      ext k
      rw [adjustedExpectation_apply, witnessCovXZ_eq, witnessVarZ_pinv_eq]
      fin_cases k <;>
        simp [matAction_apply, vecCenter_apply, center_def, prevision_def, witnessU, witnessX,
          witnessZ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      norm_num
    rw [hadj]
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [witnessX, witnessU] at h1
  · rw [lt_iff_le_and_ne]
    refine ⟨Matrix.le_iff.mpr
      (varMatrix_sub_adjustedVariance_posSemidef witnessU witnessZ witnessX), ?_⟩
    intro h
    have h00 := congrFun (congrFun h 0) 0
    rw [witnessAdjVar_eq, witnessVarX_eq] at h00
    simp at h00
  · rw [witnessAdjVar_eq, witnessVarX_eq]
    norm_num
  · refine adjustedExpectation_eq_of_isBeliefSeparated witnessU_norm
      (c := fun _ ↦ (-1 / 2 : ℝ)) (M := Matrix.of ![![1 / 2, 0]]) witness_isBeliefSeparated ?_
    ext i k
    fin_cases i
    fin_cases k <;>
      simp [witnessC, witnessU, witnessZ, matAction_apply, Fin.sum_univ_two]
    norm_num

end Witness

end ProbabilityTheory
