/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.SubGaussian

/-!
# Conditional Expectation and Conditional Variance of Jointly Gaussian Vectors

This module develops orthogonal linear regression and conditional variance identities for a
real-valued random variable `X` jointly Gaussian with a finite predictor family
`Y : Fin n → Ω → ℝ` over an arbitrary measurable space `(Ω, mΩ)`.

Even when the predictor covariance matrix `Σ_{k,j} = cov[Y k, Y j; P]` is singular, spectral
decomposition of the real symmetric matrix `Σ` produces a Moore–Penrose-type solution `γ` to the
normal equations `∑ j, cov[Y k, Y j; P] * γ j = cov[X, Y k; P]`. For any such `γ`, the
regression residual `Z ω = X ω - ∑ j, γ j * Y j ω` is uncorrelated with every coordinate `Y k`,
hence independent of `Y` by joint Gaussianity, yielding exact conditional expectation and
conditional variance formulas as well as optimal `L²` prediction bounds.

## Main declarations

* `ProbabilityTheory.exists_normal_equations_sol`: existence of a solution `γ : Fin n → ℝ` to the
  normal equations `∑ j, cov[Y k, Y j; P] * γ j = cov[X, Y k; P]` via spectral decomposition of
  the predictor covariance matrix, without invertibility assumptions.
* `ProbabilityTheory.indepFun_residual_of_normal_equations`: independence of the regression
  residual `X - ∑ j, γ j * Y j` from the predictor vector `Y` whenever `γ` solves the normal
  equations.
* `ProbabilityTheory.condExp_ae_eq_linear_add_integral_residual`: almost-sure identity
  `P[X | σ(Y)] =ᵐ[P] fun ω ↦ ∑ j, γ j * Y j ω + ∫ ω', (X ω' - ∑ j, γ j * Y j ω') ∂P`.
* `ProbabilityTheory.condVar_ae_eq_variance_residual`: almost-sure identity
  `Var[X; P | σ(Y)] =ᵐ[P] fun _ ↦ Var[X - ∑ j, γ j * Y j; P]`.
* `ProbabilityTheory.condVar_ae_le_integral_sub_sq`: almost-sure upper bound
  `Var[X; P | σ(Y)] ≤ᵐ[P] fun _ ↦ ∫ ω, (X ω - ∑ j, γ j * Y j ω) ^ 2 ∂P` in the centered case
  for any coefficient vector `γ : Fin n → ℝ`.
* `ProbabilityTheory.integral_condVar_le_integral_sub_sq`: integrated upper bound
  `∫ ω, Var[X; P | σ(Y)] ω ∂P ≤ ∫ ω, (X ω - ∑ j, γ j * Y j ω) ^ 2 ∂P` in the centered case.
* `ProbabilityTheory.condVar_fin_zero_ae_eq`, `ProbabilityTheory.condVar_fin_one_self_ae_eq_zero`,
  and `ProbabilityTheory.condVar_gaussianReal_std_witness`: base-case (`n = 0`), sharpness
  (`n = 1`, `Y 0 = X`), and standard Gaussian non-vacuity witnesses.

## References

* Xiaohong Lan, Yimin Xiao, *Strong Local Nondeterminism of Spherical Fractional Brownian
  Motion*, arXiv:1707.05021 (2017) (source licensed under CC0 1.0).
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

section LinearCombHelpers

private lemma memLp_linComb {n : ℕ} {Y : Fin n → Ω → ℝ} {P : Measure Ω}
    (hY : ∀ j : Fin n, MemLp (Y j) 2 P) (γ : Fin n → ℝ) :
    MemLp (fun ω ↦ ∑ j : Fin n, γ j * Y j ω) 2 P := by
  convert memLp_finsetSum' Finset.univ fun j _ ↦ (hY j).const_mul (γ j)
  simp

private lemma integrable_linComb {n : ℕ} {Y : Fin n → Ω → ℝ} {P : Measure Ω}
    (hY : ∀ j : Fin n, Integrable (Y j) P) (γ : Fin n → ℝ) :
    Integrable (fun ω ↦ ∑ j : Fin n, γ j * Y j ω) P := by
  simpa using integrable_finsetSum Finset.univ fun j _ ↦ (hY j).const_mul (γ j)

private lemma integral_linComb {n : ℕ} {Y : Fin n → Ω → ℝ} {P : Measure Ω}
    (hY : ∀ j : Fin n, Integrable (Y j) P) (γ : Fin n → ℝ) :
    ∫ ω, (∑ j : Fin n, γ j * Y j ω) ∂P = ∑ j : Fin n, γ j * ∫ ω, Y j ω ∂P := by
  rw [integral_finsetSum Finset.univ fun j _ ↦ (hY j).const_mul (γ j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul]

end LinearCombHelpers

section NormalEquations

private noncomputable def predictorCovMatrix {n : ℕ} (Y : Fin n → Ω → ℝ) (P : Measure Ω) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k j ↦ cov[Y k, Y j; P]

private lemma isHermitian_predictorCovMatrix {n : ℕ} (Y : Fin n → Ω → ℝ) (P : Measure Ω) :
    (predictorCovMatrix Y P).IsHermitian := by
  ext k j
  simp [predictorCovMatrix, covariance_comm]

private lemma mulVec_eigenvectorBasis_apply {n : ℕ} {Y : Fin n → Ω → ℝ} {P : Measure Ω}
    (hCov : (predictorCovMatrix Y P).IsHermitian) (r k : Fin n) :
    ∑ j : Fin n, cov[Y k, Y j; P] * (hCov.eigenvectorBasis r).ofLp j =
      hCov.eigenvalues r * (hCov.eigenvectorBasis r).ofLp k := by
  have h := congr_fun (hCov.mulVec_eigenvectorBasis r) k
  simpa [predictorCovMatrix, Matrix.mulVec, dotProduct] using h

private lemma variance_eigenvector_linComb {n : ℕ} {Y : Fin n → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : ∀ j : Fin n, MemLp (Y j) 2 P)
    (hCov : (predictorCovMatrix Y P).IsHermitian) (r : Fin n) :
    Var[fun ω ↦ ∑ j : Fin n, (hCov.eigenvectorBasis r).ofLp j * Y j ω; P] =
      hCov.eigenvalues r * ∑ k : Fin n, (hCov.eigenvectorBasis r).ofLp k ^ 2 := by
  rw [variance_fun_sum fun j ↦ (hY j).const_mul _]
  calc
    ∑ k : Fin n, ∑ j : Fin n,
        cov[fun ω ↦ (hCov.eigenvectorBasis r).ofLp k * Y k ω,
          fun ω ↦ (hCov.eigenvectorBasis r).ofLp j * Y j ω; P]
    _ = ∑ k : Fin n, (hCov.eigenvectorBasis r).ofLp k *
          ∑ j : Fin n, cov[Y k, Y j; P] * (hCov.eigenvectorBasis r).ofLp j := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [covariance_const_mul_left, covariance_const_mul_right]
      ring
    _ = ∑ k : Fin n, (hCov.eigenvectorBasis r).ofLp k *
          (hCov.eigenvalues r * (hCov.eigenvectorBasis r).ofLp k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mulVec_eigenvectorBasis_apply hCov r k]
    _ = hCov.eigenvalues r * ∑ k : Fin n, (hCov.eigenvectorBasis r).ofLp k ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma sum_eigenvector_mul_cov_eq_zero_of_eigenvalue_eq_zero {n : ℕ} {X : Ω → ℝ}
    {Y : Fin n → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : MemLp X 2 P) (hY : ∀ j : Fin n, MemLp (Y j) 2 P)
    (hCov : (predictorCovMatrix Y P).IsHermitian) {r : Fin n} (hr : hCov.eigenvalues r = 0) :
    ∑ j : Fin n, (hCov.eigenvectorBasis r).ofLp j * cov[X, Y j; P] = 0 := by
  let L : Ω → ℝ := fun ω ↦ ∑ j : Fin n, (hCov.eigenvectorBasis r).ofLp j * Y j ω
  have hL_mem : MemLp L 2 P := memLp_linComb hY _
  have hVar : Var[L; P] = 0 := by
    rw [variance_eigenvector_linComb hY hCov r, hr, zero_mul]
  have hLae : ∀ᵐ ω ∂P, L ω = P[L] :=
    ae_eq_integral_of_variance_eq_zero hL_mem hVar
  have hcovL : cov[X, L; P] = 0 := by
    rw [covariance]
    have hzero : (fun ω ↦ (X ω - P[X]) * (L ω - P[L])) =ᵐ[P] 0 := by
      filter_upwards [hLae] with ω hω
      simp [hω]
    rw [integral_congr_ae hzero]
    simp
  have hcov_expand : cov[X, L; P] =
      ∑ j : Fin n, (hCov.eigenvectorBasis r).ofLp j * cov[X, Y j; P] := by
    rw [covariance_fun_sum_right (fun j ↦ (hY j).const_mul _) hX]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_const_mul_right]
  linarith

private lemma sum_eigenvector_inner_mul_eq {n : ℕ}
    (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (b : Fin n → ℝ) (k : Fin n) :
    ∑ r : Fin n, (∑ l : Fin n, (v r).ofLp l * b l) * (v r).ofLp k = b k := by
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 b
  have hrepr : (∑ r : Fin n, (v.repr w).ofLp r • v r).ofLp k = w.ofLp k :=
    congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u.ofLp k) (v.sum_repr w)
  have hinner : ∀ r : Fin n, (v.repr w).ofLp r = ∑ l : Fin n, (v r).ofLp l * b l := by
    intro r
    rw [OrthonormalBasis.repr_apply_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [w, mul_comm]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, hinner] at hrepr
  simpa [w] using hrepr

/-- For any jointly Gaussian pair `(X, Y)` with `X : Ω → ℝ` and `Y : Fin n → Ω → ℝ`, there exists
a coefficient vector `γ : Fin n → ℝ` solving the normal equations
`∑ j, cov[Y k, Y j; P] * γ j = cov[X, Y k; P]` for all `k : Fin n`, even when the predictor
covariance matrix is singular. -/
theorem exists_normal_equations_sol {n : ℕ} {X : Ω → ℝ} {Y : Fin n → Ω → ℝ} {P : Measure Ω}
    (hXY : HasGaussianLaw (fun ω ↦ (X ω, fun j ↦ Y j ω)) P) :
    ∃ γ : Fin n → ℝ, ∀ k : Fin n, ∑ j : Fin n, cov[Y k, Y j; P] * γ j = cov[X, Y k; P] := by
  have := hXY.isProbabilityMeasure
  let hCov := isHermitian_predictorCovMatrix Y P
  let v := hCov.eigenvectorBasis
  let μ := hCov.eigenvalues
  let c : Fin n → ℝ := fun r ↦
    if μ r = 0 then 0 else (∑ l : Fin n, (v r).ofLp l * cov[X, Y l; P]) / μ r
  refine ⟨fun j ↦ ∑ r : Fin n, c r * (v r).ofLp j, fun k ↦ ?_⟩
  have hcmul : ∀ r : Fin n, c r * μ r = ∑ l : Fin n, (v r).ofLp l * cov[X, Y l; P] := by
    intro r
    by_cases hr : μ r = 0
    · simp only [c, hr, ↓reduceIte, zero_mul]
      exact (sum_eigenvector_mul_cov_eq_zero_of_eigenvalue_eq_zero
        hXY.fst.memLp_two (fun j ↦ (hXY.snd.eval j).memLp_two) hCov hr).symm
    · simp only [c, hr, ↓reduceIte]
      exact div_mul_cancel₀ _ hr
  calc
    ∑ j : Fin n, cov[Y k, Y j; P] * ∑ r : Fin n, c r * (v r).ofLp j
    _ = ∑ r : Fin n, c r * ∑ j : Fin n, cov[Y k, Y j; P] * (v r).ofLp j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ r : Fin n, (c r * μ r) * (v r).ofLp k := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mulVec_eigenvectorBasis_apply hCov r k]
      ring
    _ = ∑ r : Fin n, (∑ l : Fin n, (v r).ofLp l * cov[X, Y l; P]) * (v r).ofLp k := by
      refine Finset.sum_congr rfl fun r _ ↦ by rw [hcmul r]
    _ = cov[X, Y k; P] :=
      sum_eigenvector_inner_mul_eq v (fun l ↦ cov[X, Y l; P]) k

end NormalEquations

section ConditionalGaussian

private noncomputable def residualProjCLM {n : ℕ} (γ : Fin n → ℝ) :
    (ℝ × (Fin n → ℝ)) →L[ℝ] (ℝ × (Fin n → ℝ)) :=
  let f : (ℝ × (Fin n → ℝ)) →ₗ[ℝ] (ℝ × (Fin n → ℝ)) :=
    { toFun := fun p ↦ (p.1 - ∑ j : Fin n, γ j * p.2 j, p.2)
      map_add' := fun p q ↦ by
        ext
        · simp [mul_add, Finset.sum_add_distrib]
          ring
        · rfl
      map_smul' := fun a p ↦ by
        ext
        · simp only [Prod.smul_fst, smul_eq_mul, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
          rw [mul_sub, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        · rfl }
  f.toContinuousLinearMap

private lemma hasGaussianLaw_residual_prod {n : ℕ} {X : Ω → ℝ} {Y : Fin n → Ω → ℝ}
    {P : Measure Ω} (hXY : HasGaussianLaw (fun ω ↦ (X ω, fun j ↦ Y j ω)) P) (γ : Fin n → ℝ) :
    HasGaussianLaw (fun ω ↦ (X ω - ∑ j : Fin n, γ j * Y j ω, fun j ↦ Y j ω)) P :=
  hXY.map_fun (residualProjCLM γ)

private lemma covariance_residual_eval_eq_zero {n : ℕ} {X : Ω → ℝ} {Y : Fin n → Ω → ℝ}
    {P : Measure Ω} (hXY : HasGaussianLaw (fun ω ↦ (X ω, fun j ↦ Y j ω)) P)
    {γ : Fin n → ℝ} (hγ : ∀ k : Fin n, ∑ j : Fin n, cov[Y k, Y j; P] * γ j = cov[X, Y k; P])
    (k : Fin n) :
    cov[fun ω ↦ X ω - ∑ j : Fin n, γ j * Y j ω, Y k; P] = 0 := by
  have := hXY.isProbabilityMeasure
  have hX : MemLp X 2 P := hXY.fst.memLp_two
  have hY : ∀ j : Fin n, MemLp (Y j) 2 P := fun j ↦ (hXY.snd.eval j).memLp_two
  have hW : MemLp (fun ω ↦ ∑ j : Fin n, γ j * Y j ω) 2 P := memLp_linComb hY γ
  rw [covariance_fun_sub_left hX hW (hY k),
    covariance_fun_sum_left (fun j ↦ (hY j).const_mul _) (hY k)]
  have hsum : ∑ j : Fin n, cov[fun ω ↦ γ j * Y j ω, Y k; P] =
      ∑ j : Fin n, cov[Y k, Y j; P] * γ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_const_mul_left, covariance_comm]
    ring
  rw [hsum, hγ k, sub_self]

/-- For a jointly Gaussian pair `(X, Y)` and any normal-equation solution `γ`, the regression
residual `X - ∑ j, γ j * Y j` is independent of the predictor vector `Y` under `P`. -/
theorem indepFun_residual_of_normal_equations {n : ℕ} {X : Ω → ℝ} {Y : Fin n → Ω → ℝ}
    {P : Measure Ω} (hXY : HasGaussianLaw (fun ω ↦ (X ω, fun j ↦ Y j ω)) P)
    {γ : Fin n → ℝ} (hγ : ∀ k : Fin n, ∑ j : Fin n, cov[Y k, Y j; P] * γ j = cov[X, Y k; P]) :
    IndepFun (fun ω ↦ X ω - ∑ j : Fin n, γ j * Y j ω) (fun ω (j : Fin n) ↦ Y j ω) P := by
  let Z : Ω → ℝ := fun ω ↦ X ω - ∑ j : Fin n, γ j * Y j ω
  have hZY : HasGaussianLaw (fun ω ↦ (Z ω, fun j ↦ Y j ω)) P :=
    hasGaussianLaw_residual_prod hXY γ
  let eUnit : ℝ ≃L[ℝ] (Unit → ℝ) :=
    (ContinuousLinearEquiv.funUnique Unit ℝ ℝ).symm
  have hZY' : HasGaussianLaw (fun ω ↦ (fun (_ : Unit) ↦ Z ω, fun j ↦ Y j ω)) P :=
    hZY.map_equiv_fun (eUnit.prodCongr (ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)))
  have hIndep' : IndepFun (fun ω (_ : Unit) ↦ Z ω) (fun ω (j : Fin n) ↦ Y j ω) P :=
    hZY'.indepFun_of_covariance_eval fun _ k ↦ covariance_residual_eval_eq_zero hXY hγ k
  exact hIndep'.comp (measurable_pi_apply ()) measurable_id

private lemma measurable_pi_vec {n : ℕ} {Y : Fin n → Ω → ℝ}
    (hY : ∀ j : Fin n, Measurable (Y j)) :
    Measurable (fun ω (j : Fin n) ↦ Y j ω) :=
  Measurable.of_eval hY

private lemma comap_pi_le {n : ℕ} {Y : Fin n → Ω → ℝ}
    (hY : ∀ j : Fin n, Measurable (Y j)) :
    MeasurableSpace.comap (fun ω (j : Fin n) ↦ Y j ω) inferInstance ≤ mΩ :=
  (measurable_pi_vec hY).comap_le

private lemma stronglyMeasurable_comap_linComb {n : ℕ} {Y : Fin n → Ω → ℝ} (γ : Fin n → ℝ) :
    StronglyMeasurable[MeasurableSpace.comap (fun ω (j : Fin n) ↦ Y j ω) inferInstance]
      (fun ω ↦ ∑ j : Fin n, γ j * Y j ω) := by
  let mY := MeasurableSpace.comap (fun ω (j : Fin n) ↦ Y j ω) inferInstance
  have hmY_id : Measurable[mY] (fun ω (j : Fin n) ↦ Y j ω) :=
    Measurable.of_comap_le le_rfl
  refine Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset (Fin n)) fun j _ ↦ ?_
  have hj : Measurable[mY] (Y j) := (measurable_pi_apply j).comp hmY_id
  exact (measurable_const.mul hj).stronglyMeasurable

private lemma measurable_residual {n : ℕ} {X : Ω → ℝ} {Y : Fin n → Ω → ℝ}
    (hX : Measurable X) (hY : ∀ j : Fin n, Measurable (Y j)) (γ : Fin n → ℝ) :
    Measurable (fun ω ↦ X ω - ∑ j : Fin n, γ j * Y j ω) :=
  hX.sub (Finset.measurable_fun_sum (Finset.univ : Finset (Fin n)) fun j _ ↦
    measurable_const.mul (hY j))

/-- Conditional expectation of `X` given `σ(Y)` for a jointly Gaussian pair `(X, Y)` and any
normal-equation solution `γ`: `P[X | σ(Y)]` equals `∑ j, γ j * Y j + ∫ ω', Z ω' ∂P` almost
surely, where `Z ω = X ω - ∑ j, γ j * Y j ω`. -/
theorem condExp_ae_eq_linear_add_integral_residual {n : ℕ} {X : Ω → ℝ} {Y : Fin n → Ω → ℝ}
    {P : Measure Ω} (hXY : HasGaussianLaw (fun ω ↦ (X ω, fun j ↦ Y j ω)) P)
    (hX : Measurable X) (hY : ∀ j : Fin n, Measurable (Y j))
    {γ : Fin n → ℝ} (hγ : ∀ k : Fin n, ∑ j : Fin n, cov[Y k, Y j; P] * γ j = cov[X, Y k; P]) :
    P[X | MeasurableSpace.comap (fun ω (j : Fin n) ↦ Y j ω) inferInstance] =ᵐ[P]
      fun ω ↦ ∑ j : Fin n, γ j * Y j ω + ∫ ω', (X ω' - ∑ j : Fin n, γ j * Y j ω') ∂P := by
  have := hXY.isProbabilityMeasure
  let mY := MeasurableSpace.comap (fun ω (j : Fin n) ↦ Y j ω) inferInstance
  let W : Ω → ℝ := fun ω ↦ ∑ j : Fin n, γ j * Y j ω
  let Z : Ω → ℝ := fun ω ↦ X ω - W ω
  have hmY : mY ≤ mΩ := comap_pi_le hY
  have hW_meas : StronglyMeasurable[mY] W := stronglyMeasurable_comap_linComb γ
  have hW_int : Integrable W P :=
    integrable_linComb (fun j ↦ (hXY.snd.eval j).integrable) γ
  have hZ_meas : Measurable[mΩ] Z := measurable_residual hX hY γ
  have hZ_int : Integrable Z P := hXY.fst.integrable.sub hW_int
  have hIndep : Indep (MeasurableSpace.comap Z inferInstance) mY P :=
    (IndepFun_iff_Indep Z (fun ω (j : Fin n) ↦ Y j ω) P).mp
      (indepFun_residual_of_normal_equations hXY hγ)
  have hcondZ : P[Z | mY] =ᵐ[P] fun _ ↦ P[Z] :=
    condExp_indep_eq hZ_meas.comap_le hmY (Measurable.of_comap_le le_rfl).stronglyMeasurable hIndep
  have hX_eq : X = W + Z := by
    ext ω
    simp [W, Z]
  rw [hX_eq]
  filter_upwards [condExp_add hW_int hZ_int mY, hcondZ] with ω hadd hZω
  rw [hadd, Pi.add_apply, condExp_of_stronglyMeasurable hmY hW_meas hW_int, hZω]
  simp [W, Z]

/-- Conditional variance of `X` given `σ(Y)` for a jointly Gaussian pair `(X, Y)` equals the
unconditional variance of the orthogonal regression residual `Z ω = X ω - ∑ j, γ j * Y j ω`
almost surely whenever `γ` solves the normal equations. -/
theorem condVar_ae_eq_variance_residual {n : ℕ} {X : Ω → ℝ} {Y : Fin n → Ω → ℝ}
    {P : Measure Ω} (hXY : HasGaussianLaw (fun ω ↦ (X ω, fun j ↦ Y j ω)) P)
    (hX : Measurable X) (hY : ∀ j : Fin n, Measurable (Y j))
    {γ : Fin n → ℝ} (hγ : ∀ k : Fin n, ∑ j : Fin n, cov[Y k, Y j; P] * γ j = cov[X, Y k; P]) :
    Var[X; P | MeasurableSpace.comap (fun ω (j : Fin n) ↦ Y j ω) inferInstance] =ᵐ[P]
      fun _ ↦ Var[fun ω ↦ X ω - ∑ j : Fin n, γ j * Y j ω; P] := by
  have := hXY.isProbabilityMeasure
  let mY := MeasurableSpace.comap (fun ω (j : Fin n) ↦ Y j ω) inferInstance
  let W : Ω → ℝ := fun ω ↦ ∑ j : Fin n, γ j * Y j ω
  let Z : Ω → ℝ := fun ω ↦ X ω - W ω
  have hmY : mY ≤ mΩ := comap_pi_le hY
  have hZ_meas : Measurable[mΩ] Z := measurable_residual hX hY γ
  have hIndep : Indep (MeasurableSpace.comap Z inferInstance) mY P :=
    (IndepFun_iff_Indep Z (fun ω (j : Fin n) ↦ Y j ω) P).mp
      (indepFun_residual_of_normal_equations hXY hγ)
  have hcondX := condExp_ae_eq_linear_add_integral_residual hXY hX hY hγ
  have hsq_ae : (X - P[X | mY]) ^ 2 =ᵐ[P] fun ω ↦ (Z ω - P[Z]) ^ 2 := by
    filter_upwards [hcondX] with ω hω
    dsimp only [Pi.pow_apply, Pi.sub_apply, mY, Z, W]
    rw [hω]
    ring
  have hZ_comap : Measurable[MeasurableSpace.comap Z inferInstance] Z :=
    Measurable.of_comap_le le_rfl
  have hZsq_sm : StronglyMeasurable[MeasurableSpace.comap Z inferInstance]
      (fun ω ↦ (Z ω - P[Z]) ^ 2) :=
    ((hZ_comap.sub measurable_const).pow_const 2).stronglyMeasurable
  have hcondZsq : P[fun ω ↦ (Z ω - P[Z]) ^ 2 | mY] =ᵐ[P]
      fun _ ↦ ∫ ω, (Z ω - P[Z]) ^ 2 ∂P :=
    condExp_indep_eq hZ_meas.comap_le hmY hZsq_sm hIndep
  rw [condVar]
  filter_upwards [condExp_congr_ae hsq_ae, hcondZsq] with ω h1 h2
  rw [h1, h2, variance_eq_integral hZ_meas.aemeasurable]

/-- For a centered jointly Gaussian pair `(X, Y)` and any coefficient vector `γ : Fin n → ℝ`,
the conditional variance `Var[X; P | σ(Y)]` is almost surely bounded above by the mean squared
prediction error `∫ ω, (X ω - ∑ j, γ j * Y j ω) ^ 2 ∂P`. -/
theorem condVar_ae_le_integral_sub_sq {n : ℕ} {X : Ω → ℝ} {Y : Fin n → Ω → ℝ}
    {P : Measure Ω} (hXY : HasGaussianLaw (fun ω ↦ (X ω, fun j ↦ Y j ω)) P)
    (hX : Measurable X) (hY : ∀ j : Fin n, Measurable (Y j))
    (hmeanX : ∫ ω, X ω ∂P = 0) (hmeanY : ∀ j : Fin n, ∫ ω, Y j ω ∂P = 0)
    (γ : Fin n → ℝ) :
    Var[X; P | MeasurableSpace.comap (fun ω (j : Fin n) ↦ Y j ω) inferInstance] ≤ᵐ[P]
      fun _ ↦ ∫ ω, (X ω - ∑ j : Fin n, γ j * Y j ω) ^ 2 ∂P := by
  have := hXY.isProbabilityMeasure
  obtain ⟨γ₀, hγ₀⟩ := exists_normal_equations_sol hXY
  let Z₀ : Ω → ℝ := fun ω ↦ X ω - ∑ j : Fin n, γ₀ j * Y j ω
  let D : Ω → ℝ := fun ω ↦ ∑ j : Fin n, (γ₀ j - γ j) * Y j ω
  have hX_mem : MemLp X 2 P := hXY.fst.memLp_two
  have hY_mem : ∀ j : Fin n, MemLp (Y j) 2 P := fun j ↦ (hXY.snd.eval j).memLp_two
  have hY_int : ∀ j : Fin n, Integrable (Y j) P := fun j ↦ (hXY.snd.eval j).integrable
  have hZ₀_mem : MemLp Z₀ 2 P := hX_mem.sub (memLp_linComb hY_mem γ₀)
  have hD_mem : MemLp D 2 P := memLp_linComb hY_mem (fun j ↦ γ₀ j - γ j)
  have hmeanW₀ : ∫ ω, (∑ j : Fin n, γ₀ j * Y j ω) ∂P = 0 := by
    rw [integral_linComb hY_int γ₀]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hmeanY j, mul_zero]
  have hmeanZ₀ : ∫ ω, Z₀ ω ∂P = 0 := by
    rw [integral_sub hXY.fst.integrable (integrable_linComb hY_int γ₀),
      hmeanX, hmeanW₀, sub_zero]
  have hmeanD : ∫ ω, D ω ∂P = 0 := by
    rw [integral_linComb hY_int (fun j ↦ γ₀ j - γ j)]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hmeanY j, mul_zero]
  have hmeanZD : ∫ ω, (Z₀ + D) ω ∂P = 0 := by
    rw [Pi.add_def, integral_add (hZ₀_mem.integrable one_le_two) (hD_mem.integrable one_le_two),
      hmeanZ₀, hmeanD, add_zero]
  have hcovZD : cov[Z₀, D; P] = 0 := by
    rw [covariance_fun_sum_right (fun j ↦ (hY_mem j).const_mul _) hZ₀_mem]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [covariance_const_mul_right, covariance_residual_eval_eq_zero hXY hγ₀ j, mul_zero]
  have hZ₀_add_D : ∀ ω, (X ω - ∑ j : Fin n, γ j * Y j ω) ^ 2 = (Z₀ + D) ω ^ 2 := by
    intro ω
    have hlin : X ω - ∑ j : Fin n, γ j * Y j ω = (Z₀ + D) ω := by
      simp only [Z₀, D, Pi.add_apply, sub_mul, Finset.sum_sub_distrib]
      ring
    rw [hlin]
  have hVar_le : Var[Z₀; P] ≤ ∫ ω, (X ω - ∑ j : Fin n, γ j * Y j ω) ^ 2 ∂P := by
    simp_rw [hZ₀_add_D]
    rw [← variance_of_integral_eq_zero (hZ₀_mem.add hD_mem).aemeasurable hmeanZD,
      variance_add hZ₀_mem hD_mem, hcovZD, mul_zero, add_zero]
    exact le_add_of_nonneg_right (variance_nonneg D P)
  filter_upwards [condVar_ae_eq_variance_residual hXY hX hY hγ₀] with ω hω
  rw [hω]
  exact hVar_le

/-- Integrated conditional variance bound: for a centered jointly Gaussian pair `(X, Y)` and any
coefficient vector `γ : Fin n → ℝ`,
`∫ ω, Var[X; P | σ(Y)] ω ∂P ≤ ∫ ω, (X ω - ∑ j, γ j * Y j ω) ^ 2 ∂P`. -/
theorem integral_condVar_le_integral_sub_sq {n : ℕ} {X : Ω → ℝ} {Y : Fin n → Ω → ℝ}
    {P : Measure Ω} (hXY : HasGaussianLaw (fun ω ↦ (X ω, fun j ↦ Y j ω)) P)
    (hX : Measurable X) (hY : ∀ j : Fin n, Measurable (Y j))
    (hmeanX : ∫ ω, X ω ∂P = 0) (hmeanY : ∀ j : Fin n, ∫ ω, Y j ω ∂P = 0)
    (γ : Fin n → ℝ) :
    ∫ ω, Var[X; P | MeasurableSpace.comap (fun ω (j : Fin n) ↦ Y j ω) inferInstance] ω ∂P ≤
      ∫ ω, (X ω - ∑ j : Fin n, γ j * Y j ω) ^ 2 ∂P := by
  have := hXY.isProbabilityMeasure
  have hle := integral_mono_ae integrable_condVar (integrable_const _)
    (condVar_ae_le_integral_sub_sq hXY hX hY hmeanX hmeanY γ)
  simpa using hle

end ConditionalGaussian

section SharpnessWitnesses

/-- Base-case witness at `n = 0`: conditioning on an empty predictor family recovers the
unconditional variance `Var[X; P]` almost surely. -/
theorem condVar_fin_zero_ae_eq {X : Ω → ℝ} {Y : Fin 0 → Ω → ℝ} {P : Measure Ω}
    (hXY : HasGaussianLaw (fun ω ↦ (X ω, fun j ↦ Y j ω)) P) (hX : Measurable X) :
    Var[X; P | MeasurableSpace.comap (fun ω (j : Fin 0) ↦ Y j ω) inferInstance] =ᵐ[P]
      fun _ ↦ Var[X; P] := by
  have h := condVar_ae_eq_variance_residual hXY hX (fun j ↦ Fin.elim0 j)
    (γ := Fin.elim0) (fun k ↦ Fin.elim0 k)
  simpa using h

/-- Sharpness witness at `n = 1`: when `Y 0 = X`, the conditional variance `Var[X; P | σ(Y)]`
vanishes almost surely. -/
theorem condVar_fin_one_self_ae_eq_zero {X : Ω → ℝ} {P : Measure Ω}
    (hX_gauss : HasGaussianLaw X P) (hX : Measurable X) :
    Var[X; P | MeasurableSpace.comap (fun ω (_ : Fin 1) ↦ X ω) inferInstance] =ᵐ[P] 0 := by
  have := hX_gauss.isProbabilityMeasure
  let diagCLM : ℝ →L[ℝ] (ℝ × (Fin 1 → ℝ)) :=
    { toLinearMap :=
        { toFun := fun x ↦ (x, fun _ ↦ x)
          map_add' := fun x y ↦ by ext <;> rfl
          map_smul' := fun c x ↦ by ext <;> rfl }
      cont := by fun_prop }
  have hXY : HasGaussianLaw (fun ω ↦ (X ω, fun (_ : Fin 1) ↦ X ω)) P :=
    hX_gauss.map_fun diagCLM
  have hγ : ∀ k : Fin 1,
      ∑ j : Fin 1, cov[X, X; P] * (fun _ : Fin 1 ↦ (1 : ℝ)) j = cov[X, X; P] := by
    intro _
    simp
  have h := condVar_ae_eq_variance_residual hXY hX (fun _ ↦ hX) hγ
  have hzero : (fun ω ↦ X ω - ∑ j : Fin 1, (1 : ℝ) * X ω) = 0 := by
    ext ω
    simp
  rw [hzero, variance_zero] at h
  exact h

/-- Concrete non-vacuity witness on the standard Gaussian measure `P = gaussianReal 0 1` with
`X = id : ℝ → ℝ`: `Var[id; P | σ(Y)] =ᵐ[P] 1` at `n = 0` and `Var[id; P | σ(Y)] =ᵐ[P] 0` when
`Y 0 = id` at `n = 1`. -/
theorem condVar_gaussianReal_std_witness :
    let P : Measure ℝ := gaussianReal 0 1
    (Var[id; P | MeasurableSpace.comap (fun (_ : ℝ) (j : Fin 0) ↦ (Fin.elim0 j : ℝ)) inferInstance]
      =ᵐ[P] fun _ ↦ 1) ∧
    (Var[id; P | MeasurableSpace.comap (fun (x : ℝ) (_ : Fin 1) ↦ x) inferInstance] =ᵐ[P] 0) := by
  intro P
  have hId : HasGaussianLaw (id : ℝ → ℝ) P := IsGaussian.hasGaussianLaw_id
  let emptyCLM : ℝ →L[ℝ] (ℝ × (Fin 0 → ℝ)) :=
    { toLinearMap :=
        { toFun := fun x ↦ (x, fun j ↦ (Fin.elim0 j : ℝ))
          map_add' := fun x y ↦ by
            ext j
            · simp
            · exact j.elim0
          map_smul' := fun c x ↦ by
            ext j
            · simp
            · exact j.elim0 }
      cont := by fun_prop }
  have hXY0 : HasGaussianLaw (fun x : ℝ ↦ (id x, fun j : Fin 0 ↦ (Fin.elim0 j : ℝ))) P :=
    hId.map_fun emptyCLM
  have hVarId : Var[id; P] = 1 := by
    simp [P]
  refine ⟨?_, condVar_fin_one_self_ae_eq_zero hId measurable_id⟩
  filter_upwards [condVar_fin_zero_ae_eq hXY0 measurable_id] with x hx
  rw [hx, hVarId]

end SharpnessWitnesses

end ProbabilityTheory
