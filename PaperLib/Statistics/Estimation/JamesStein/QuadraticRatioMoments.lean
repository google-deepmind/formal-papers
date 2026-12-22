module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Statistics.Estimation.JamesStein.SteinRisk
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

/-!
# Moments and Laplace-Integral Identities for Gaussian Quadratic Forms and Ratios

This module develops finite-sample first- and second-order moments of quadratic forms for general
multivariate Gaussian laws `multivariateGaussian μ S` on `EuclideanSpace ℝ ι`, together with the
exponential-tilt and Laplace-integral identities of Bao and Kan for inverse squared norms and
quadratic-form ratios under the isotropic Gaussian law `multivariateGaussian η 1`:

1. **Expectation and variance of Gaussian quadratic forms**: exact formulas for
   `𝔼[‖X‖²] = tr(S) + ‖μ‖²`, `𝔼[⟨X, A X⟩] = tr(A S) + ⟨μ, A μ⟩` (for arbitrary matrices `A`), and
   `Var[‖X‖²] = 2 tr(S²) + 4 ⟨μ, S μ⟩` via spectral diagonalization of `S`.
2. **Exponential-tilted isotropic Gaussian moments**: closed-form expectations of
   `exp (-t ‖X‖²)` and `⟨X, A X⟩ exp (-t ‖X‖²)` for `X ~ N(η, I)` and `0 ≤ t`, derived by
   factorizing the tilted density into one-dimensional Gaussian tilts.
3. **Laplace-integral representations and centered ratio evaluation**: Fubini–Tonelli identities on
   `(0, ∞)` expressing `𝔼[‖X‖⁻²]` and `𝔼[⟨X, A X⟩ / ‖X‖⁴]` in dimension `3 ≤ Fintype.card ι` as
   explicit one-dimensional Laplace integrals, and exact evaluation at `η = 0` yielding
   `𝔼₀[⟨X, A X⟩ / ‖X‖⁴] = tr(A) / (d (d - 2))`.

## Main results

* `PaperLib.ProbabilityTheory.integral_norm_sq_multivariateGaussian`: expectation of `‖x‖ ^ 2`
  under `multivariateGaussian μ S` for positive semidefinite `S`.
* `PaperLib.ProbabilityTheory.integral_inner_toEuclideanLin_multivariateGaussian`: expectation of
  `⟪x, A.toEuclideanLin x⟫` under `multivariateGaussian μ S` for positive semidefinite `S` and any
  matrix `A`.
* `PaperLib.ProbabilityTheory.variance_norm_sq_multivariateGaussian`: variance of `‖x‖ ^ 2` under
  `multivariateGaussian μ S` for positive semidefinite `S`.
* `PaperLib.ProbabilityTheory.integral_exp_neg_mul_norm_sq_multivariateGaussian_one`: expectation
  of `Real.exp (-t * ‖x‖ ^ 2)` under `multivariateGaussian η 1` for `0 ≤ t`.
* `PaperLib.ProbabilityTheory.integral_inner_mul_exp_neg_mul_norm_sq_multivariateGaussian_one`:
  expectation of `⟪x, A.toEuclideanLin x⟫ * Real.exp (-t * ‖x‖ ^ 2)` under
  `multivariateGaussian η 1` for `0 ≤ t`.
* `PaperLib.ProbabilityTheory.integral_inv_norm_sq_eq_integral_Ioi_multivariateGaussian_one`:
  Laplace-integral representation of `∫ x, (‖x‖ ^ 2)⁻¹ ∂(multivariateGaussian η 1)` for
  `3 ≤ Fintype.card ι`.
* `PaperLib.ProbabilityTheory` Laplace-integral representation
  (`integral_inner_div_norm_pow_four_eq_integral_Ioi_multivariateGaussian_one`) of
  `∫ x, ⟪x, A.toEuclideanLin x⟫ / ‖x‖ ^ 4` under `multivariateGaussian η 1` for
  `3 ≤ Fintype.card ι`.
* `PaperLib.ProbabilityTheory.integral_inner_div_norm_pow_four_multivariateGaussian_zero_one`:
  exact centered evaluation `A.trace / (d * (d - 2))` at `η = 0` for `3 ≤ Fintype.card ι`.

## References

* S. R. Searle, *Linear Models*, John Wiley & Sons, New York, 1971, ISBN `978-0-471-76950-7`,
  Zbl `0218.62071`.
* Y. Bao and R. Kan, "On the moments of ratios of quadratic forms in normal random variables,"
  *Journal of Multivariate Analysis*, 2013, DOI `10.1016/j.jmva.2013.03.002`.
* E. L. Lehmann and G. Casella, *Theory of Point Estimation*, 2nd ed., Springer, 1998,
  DOI `10.1007/b98854`.
* Evan T. R. Rosenman, Kristen B. Hunter, *Adaptive Experimental Design Using Shrinkage
  Estimators*, arXiv:2602.07404 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Expectation and Variance of General Gaussian Quadratic Forms -/

section QuadraticMoments

/-- The second raw moment of `multivariateGaussian μ S` with positive semidefinite covariance `S`
equals `S.trace + ‖μ‖ ^ 2`. -/
theorem integral_norm_sq_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    ∫ x : EuclideanSpace ℝ ι, ‖x‖ ^ 2 ∂(multivariateGaussian μ S) = S.trace + ‖μ‖ ^ 2 := by
  have hcov := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (multivariateGaussian μ S) IsGaussian.memLp_two_id 0
  simp only [sub_zero, integral_id_multivariateGaussian, covMatrix_multivariateGaussian μ hS]
    at hcov
  exact hcov.trans (add_comm _ _)

/-- For any positive semidefinite covariance matrix `S` and any matrix `A : Matrix ι ι ℝ` (not
necessarily symmetric), the expectation of `⟪x, A.toEuclideanLin x⟫` under
`multivariateGaussian μ S` equals `(A * S).trace + ⟪μ, A.toEuclideanLin μ⟫`. -/
theorem integral_inner_toEuclideanLin_multivariateGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (A : Matrix ι ι ℝ) :
    ∫ x : EuclideanSpace ℝ ι, ⟪x, A.toEuclideanLin x⟫ ∂(multivariateGaussian μ S) =
      (A * S).trace + ⟪μ, A.toEuclideanLin μ⟫ := by
  let γ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian μ S
  have hadj (u v : EuclideanSpace ℝ ι) : ⟪u, A.toEuclideanLin v⟫ = ⟪Aᵀ.toEuclideanLin u, v⟫ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  have hc : MemLp (fun x : EuclideanSpace ℝ ι ↦ x - μ) 2 γ :=
    IsGaussian.memLp_two_id.sub (memLp_const μ)
  have hzero : ∫ x : EuclideanSpace ℝ ι, x - μ ∂γ = 0 := by
    have hid_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ x) γ := IsGaussian.integrable_fun_id
    rw [integral_sub hid_int (integrable_const μ),
      integral_id_multivariateGaussian, integral_const, probReal_univ, one_smul, sub_self]
  have h1_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ ⟪x - μ, A.toEuclideanLin (x - μ)⟫) γ :=
    (hc.integrable_inner_toEuclideanLin Aᵀ).congr (ae_of_all _ fun x ↦ (hadj (x - μ) (x - μ)).symm)
  have h2_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ ⟪x - μ, A.toEuclideanLin μ⟫) γ :=
    (hc.integrable one_le_two).inner_const _
  have h3_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ ⟪μ, A.toEuclideanLin (x - μ)⟫) γ :=
    ((hc.integrable one_le_two).const_inner (Aᵀ.toEuclideanLin μ)).congr
      (ae_of_all _ fun x ↦ (hadj μ (x - μ)).symm)
  have h1_val : ∫ x : EuclideanSpace ℝ ι, ⟪x - μ, A.toEuclideanLin (x - μ)⟫ ∂γ = (A * S).trace := by
    have hsub : ∫ x : EuclideanSpace ℝ ι, ⟪Aᵀ.toEuclideanLin (x - μ), x - μ⟫ ∂γ =
        (Aᵀ * S).trace := by
      have hcov := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix
        γ IsGaussian.memLp_two_id Aᵀ
      simpa [γ, integral_id_multivariateGaussian, covMatrix_multivariateGaussian μ hS] using hcov
    have hcongr : ∫ x : EuclideanSpace ℝ ι, ⟪x - μ, A.toEuclideanLin (x - μ)⟫ ∂γ =
        ∫ x : EuclideanSpace ℝ ι, ⟪Aᵀ.toEuclideanLin (x - μ), x - μ⟫ ∂γ :=
      integral_congr_ae (ae_of_all _ fun x ↦ hadj (x - μ) (x - μ))
    have htr : (Aᵀ * S).trace = (A * S).trace := by
      calc (Aᵀ * S).trace = (Aᵀ * S)ᵀ.trace := (Matrix.trace_transpose _).symm
        _ = (Sᵀ * A).trace := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = (S * A).trace := by
            rw [← Matrix.conjTranspose_eq_transpose_of_trivial S, hS.isHermitian.eq]
        _ = (A * S).trace := Matrix.trace_mul_comm S A
    exact hcongr.trans (hsub.trans htr)
  have h2_val : ∫ x : EuclideanSpace ℝ ι, ⟪x - μ, A.toEuclideanLin μ⟫ ∂γ = 0 := by
    have hcomm : (fun x : EuclideanSpace ℝ ι ↦ ⟪x - μ, A.toEuclideanLin μ⟫) =
        fun x ↦ ⟪A.toEuclideanLin μ, x - μ⟫ := funext fun x ↦ real_inner_comm _ _
    rw [hcomm, integral_inner (hc.integrable one_le_two), hzero, inner_zero_right]
  have h3_val : ∫ x : EuclideanSpace ℝ ι, ⟪μ, A.toEuclideanLin (x - μ)⟫ ∂γ = 0 := by
    have hcongr : ∫ x : EuclideanSpace ℝ ι, ⟪μ, A.toEuclideanLin (x - μ)⟫ ∂γ =
        ∫ x : EuclideanSpace ℝ ι, ⟪Aᵀ.toEuclideanLin μ, x - μ⟫ ∂γ :=
      integral_congr_ae (ae_of_all _ fun x ↦ hadj μ (x - μ))
    rw [hcongr, integral_inner (hc.integrable one_le_two), hzero, inner_zero_right]
  have hexpand (x : EuclideanSpace ℝ ι) :
      ⟪x, A.toEuclideanLin x⟫ =
        ⟪x - μ, A.toEuclideanLin (x - μ)⟫ + ⟪x - μ, A.toEuclideanLin μ⟫ +
          ⟪μ, A.toEuclideanLin (x - μ)⟫ + ⟪μ, A.toEuclideanLin μ⟫ := by
    have hx : x = (x - μ) + μ := (sub_add_cancel x μ).symm
    conv_lhs => rw [hx, map_add, inner_add_left, inner_add_right, inner_add_right]
    ring
  have h12_int : Integrable (fun x : EuclideanSpace ℝ ι ↦
      ⟪x - μ, A.toEuclideanLin (x - μ)⟫ + ⟪x - μ, A.toEuclideanLin μ⟫) γ := h1_int.add h2_int
  have h123_int : Integrable (fun x : EuclideanSpace ℝ ι ↦
      ⟪x - μ, A.toEuclideanLin (x - μ)⟫ + ⟪x - μ, A.toEuclideanLin μ⟫ +
        ⟪μ, A.toEuclideanLin (x - μ)⟫) γ := h12_int.add h3_int
  change ∫ x : EuclideanSpace ℝ ι, ⟪x, A.toEuclideanLin x⟫ ∂γ = _
  rw [integral_congr_ae (ae_of_all _ hexpand),
    integral_add h123_int (integrable_const _),
    integral_add h12_int h3_int, integral_add h1_int h2_int,
    h1_val, h2_val, h3_val, integral_const, probReal_univ, one_smul]
  ring

private lemma cfc_real_sqrt_eq_cfc_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    cfc Real.sqrt S = CFC.sqrt S := by
  rw [CFC.sqrt_eq_cfc, cfc_real_eq_nnreal S (fun x _ ↦ Real.sqrt_nonneg x) hS.nonneg]
  refine cfc_congr fun x _ ↦ ?_
  ext
  simp [Real.toNNReal_of_nonneg (Real.sqrt_nonneg _)]

private lemma toEuclideanCLM_cfc_sqrt_eigenvectorBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i : ι) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (hS.isHermitian.eigenvectorBasis i) =
      √(hS.isHermitian.eigenvalues i) • hS.isHermitian.eigenvectorBasis i := by
  rw [Matrix.toEuclideanCLM_apply, ← cfc_real_sqrt_eq_cfc_sqrt hS]
  exact hS.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.sqrt (by simp)

private lemma variance_add_mul_sq_gaussianReal_one (ν a : ℝ) :
    Var[fun z : ℝ ↦ (ν + a * z) ^ 2; gaussianReal 0 1] = 2 * a ^ 4 + 4 * a ^ 2 * ν ^ 2 := by
  let γ₀ : Measure ℝ := gaussianReal 0 1
  have hz_mem : MemLp (fun z : ℝ ↦ z) 2 γ₀ := memLp_id_gaussianReal' 2 (by simp)
  have hz2_mem : MemLp (fun z : ℝ ↦ z ^ 2) 2 γ₀ := by
    have h := TauCeti.memLp_eval_gaussianReal 0 1 (Polynomial.X ^ 2) (p := 2) (by norm_num)
    simpa [Polynomial.eval_pow, Polynomial.eval_X] using h
  have h1_mem : MemLp (fun z : ℝ ↦ 2 * ν * a * z) 2 γ₀ := hz_mem.const_mul _
  have h2_mem : MemLp (fun z : ℝ ↦ a ^ 2 * z ^ 2) 2 γ₀ := hz2_mem.const_mul _
  have hlin_var : Var[fun z : ℝ ↦ 2 * ν * a * z; γ₀] = 4 * a ^ 2 * ν ^ 2 := by
    rw [variance_const_mul, show (fun z : ℝ ↦ z) = id from rfl, variance_id_gaussianReal]
    norm_num
    ring
  have hsq_var : Var[fun z : ℝ ↦ z ^ 2; γ₀] = 2 := by
    have hid : Var[id; γ₀.map (fun z : ℝ ↦ z ^ 2)] = Var[fun z : ℝ ↦ z ^ 2; γ₀] := by
      simpa using variance_id_map (X := fun z : ℝ ↦ z ^ 2) (μ := γ₀) (by fun_prop)
    rw [← hid, TauCeti.Probability.gaussianReal_map_sq, variance_id_chiSquaredMeasure zero_le_one]
    norm_num
  have hquad_var : Var[fun z : ℝ ↦ a ^ 2 * z ^ 2; γ₀] = 2 * a ^ 4 := by
    rw [variance_const_mul, hsq_var]
    ring
  have hcov : cov[fun z : ℝ ↦ 2 * ν * a * z, fun z : ℝ ↦ a ^ 2 * z ^ 2; γ₀] = 0 := by
    rw [covariance_const_mul_left, covariance_const_mul_right, covariance_eq_sub hz_mem hz2_mem]
    have hm1 : ∫ z : ℝ, z ∂γ₀ = 0 := integral_id_gaussianReal
    have hm3 : ∫ z : ℝ, z * z ^ 2 ∂γ₀ = 0 := by
      have hcm := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 1
      simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
        sub_zero, Nat.reduceMul, Nat.reduceAdd] at hcm
      simpa [pow_succ, mul_assoc] using hcm
    simp only [Pi.mul_apply, hm1, hm3, zero_mul, sub_zero, mul_zero]
  have hfun : (fun z : ℝ ↦ (ν + a * z) ^ 2) =
      fun z : ℝ ↦ ν ^ 2 + ((fun u : ℝ ↦ 2 * ν * a * u) + (fun u : ℝ ↦ a ^ 2 * u ^ 2)) z := by
    funext z; simp only [Pi.add_apply]; ring
  rw [hfun, variance_const_add (h1_mem.add h2_mem).aestronglyMeasurable,
    variance_add h1_mem h2_mem, hlin_var, hquad_var, hcov]
  ring

/-- The variance of the squared Euclidean norm `‖x‖ ^ 2` under `multivariateGaussian μ S` for a
positive semidefinite covariance matrix `S` equals
`2 * (S * S).trace + 4 * ⟪μ, S.toEuclideanLin μ⟫`. -/
theorem variance_norm_sq_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    Var[fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2; multivariateGaussian μ S] =
      2 * (S * S).trace + 4 * ⟪μ, S.toEuclideanLin μ⟫ := by
  let b := hS.isHermitian.eigenvectorBasis
  let lam := hS.isHermitian.eigenvalues
  let g : (ι → ℝ) → EuclideanSpace ℝ ι := fun z ↦
    μ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (∑ i, z i • b i)
  have hlaw : multivariateGaussian μ S =
      (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1).map g := by
    rw [multivariateGaussian, stdGaussian_eq_map_pi_orthonormalBasis b,
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hcoord (z : ι → ℝ) (i : ι) : ⟪b i, g z⟫ = ⟪b i, μ⟫ + √(lam i) * z i := by
    have hsqrt_symm : (Matrix.toEuclideanLin (CFC.sqrt S)).IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian
    have hbasis : Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (b i) = √(lam i) • b i :=
      toEuclideanCLM_cfc_sqrt_eigenvectorBasis hS i
    have hact : ⟪b i, Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (∑ j, z j • b j)⟫ =
        √(lam i) * z i := by
      rw [Matrix.toEuclideanCLM_apply, ← hsqrt_symm (b i) _, ← Matrix.toEuclideanCLM_apply,
        hbasis, inner_smul_left, conj_trivial, inner_sum]
      simp only [inner_smul_right, b.inner_eq_ite, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp only [g, inner_add_right, hact]
  have hnorm (z : ι → ℝ) : ‖g z‖ ^ 2 = ∑ i, (⟪b i, μ⟫ + √(lam i) * z i) ^ 2 := by
    rw [← b.sum_sq_inner_right (g z)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hcoord z i]
  have hmem (i : ι) :
      MemLp (fun u : ℝ ↦ (⟪b i, μ⟫ + √(lam i) * u) ^ 2) 2 (gaussianReal 0 1) := by
    have hpoly := TauCeti.memLp_eval_gaussianReal 0 1
      ((Polynomial.C ⟪b i, μ⟫ + Polynomial.C (√(lam i)) * Polynomial.X) ^ 2) (p := 2)
      (by norm_num)
    simpa [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] using hpoly
  have hsum_eq : (fun z : ι → ℝ ↦ ∑ i, (⟪b i, μ⟫ + √(lam i) * z i) ^ 2) =
      ∑ i, fun z : ι → ℝ ↦ (⟪b i, μ⟫ + √(lam i) * z i) ^ 2 := by
    funext z; simp
  have hvar_eq :
      Var[fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2; multivariateGaussian μ S] =
        ∑ i, (2 * lam i ^ 2 + 4 * lam i * ⟪b i, μ⟫ ^ 2) := by
    rw [hlaw, variance_map (by fun_prop) (by fun_prop)]
    simp_rw [Function.comp_def, hnorm]
    rw [hsum_eq, variance_sum_pi hmem]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [variance_add_mul_sq_gaussianReal_one]
    have hlam_nn : 0 ≤ lam i := hS.eigenvalues_nonneg i
    have hsq : √(lam i) ^ 2 = lam i := Real.sq_sqrt hlam_nn
    have hfour : √(lam i) ^ 4 = lam i ^ 2 := by
      calc √(lam i) ^ 4 = (√(lam i) ^ 2) ^ 2 := by ring
        _ = lam i ^ 2 := by rw [hsq]
    rw [hsq, hfour]
  have htr : (S * S).trace = ∑ i, lam i ^ 2 := by
    simpa [pow_two] using hS.isHermitian.trace_pow_eq_sum_eigenvalues_pow 2
  have hquad : ⟪μ, S.toEuclideanLin μ⟫ = ∑ i, lam i * ⟪b i, μ⟫ ^ 2 := by
    have hrepr : μ = ∑ i, ⟪b i, μ⟫ • b i := (b.sum_repr' μ).symm
    conv_lhs => rw [hrepr]
    rw [hS.isHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis (fun i ↦ ⟪b i, μ⟫)]
    simp only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs]
    rfl
  rw [hvar_eq, htr, hquad, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

end QuadraticMoments

/-! ### 2. Exponentially Tilted Isotropic Gaussian Integrals -/

section ExponentialTilts

private lemma gaussianPDFReal_one_mul_exp_neg_mul_sq (m t u : ℝ) (ht : 0 ≤ t) {v : ℝ≥0}
    (hv : (v : ℝ) = (1 + 2 * t)⁻¹) :
    gaussianPDFReal m 1 u * Real.exp (-t * u ^ 2) =
      ((1 + 2 * t) ^ (-1 / 2 : ℝ) * Real.exp (-m ^ 2 * (t / (1 + 2 * t)))) *
        gaussianPDFReal (m / (1 + 2 * t)) v u := by
  have hc : 0 < 1 + 2 * t := by linarith
  have hexp_alg : -(u - m) ^ 2 / 2 + -t * u ^ 2 =
      -m ^ 2 * (t / (1 + 2 * t)) + -(u - m / (1 + 2 * t)) ^ 2 / (2 * (1 + 2 * t)⁻¹) := by
    field_simp
    ring
  have hsqrt : (√(2 * π * 1))⁻¹ * Real.exp (-m ^ 2 * (t / (1 + 2 * t))) =
      ((1 + 2 * t) ^ (-1 / 2 : ℝ) * Real.exp (-m ^ 2 * (t / (1 + 2 * t)))) *
        (√(2 * π * (1 + 2 * t)⁻¹))⁻¹ := by
    have hsqrt_div : √(2 * π * (1 + 2 * t)⁻¹) = √(2 * π) / √(1 + 2 * t) := by
      rw [← div_eq_mul_inv, Real.sqrt_div (by positivity)]
    have hrpow : (1 + 2 * t) ^ (-1 / 2 : ℝ) = (√(1 + 2 * t))⁻¹ := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hc.le, ← Real.sqrt_eq_rpow]
    have hpos : √(1 + 2 * t) ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    rw [mul_one, hsqrt_div, inv_div, hrpow]
    field_simp [hpos]
  simp only [gaussianPDFReal_def, NNReal.coe_one]
  calc (√(2 * π * 1))⁻¹ * Real.exp (-(u - m) ^ 2 / (2 * 1)) * Real.exp (-t * u ^ 2)
      = (√(2 * π * 1))⁻¹ * Real.exp (-(u - m) ^ 2 / 2 + -t * u ^ 2) := by
          rw [mul_one, mul_one, mul_assoc, ← Real.exp_add]
    _ = ((√(2 * π * 1))⁻¹ * Real.exp (-m ^ 2 * (t / (1 + 2 * t)))) *
          Real.exp (-(u - m / (1 + 2 * t)) ^ 2 / (2 * (1 + 2 * t)⁻¹)) := by
          rw [hexp_alg, Real.exp_add]; ring
    _ = ((1 + 2 * t) ^ (-1 / 2 : ℝ) * Real.exp (-m ^ 2 * (t / (1 + 2 * t)))) *
          ((√(2 * π * (v : ℝ)))⁻¹ *
            Real.exp (-(u - m / (1 + 2 * t)) ^ 2 / (2 * (v : ℝ)))) := by
          rw [hsqrt, hv]; ring

private lemma integral_mul_exp_neg_mul_sq_gaussianReal_one (m t : ℝ) (ht : 0 ≤ t)
    {v : ℝ≥0} (hv : (v : ℝ) = (1 + 2 * t)⁻¹) (f : ℝ → ℝ) :
    ∫ u : ℝ, f u * Real.exp (-t * u ^ 2) ∂(gaussianReal m 1) =
      ((1 + 2 * t) ^ (-1 / 2 : ℝ) * Real.exp (-m ^ 2 * (t / (1 + 2 * t)))) *
        ∫ u : ℝ, f u ∂(gaussianReal (m / (1 + 2 * t)) v) := by
  have hc : 0 < 1 + 2 * t := by linarith
  have hv_ne : v ≠ 0 := by
    rw [ne_eq, ← NNReal.coe_eq_zero, hv]
    exact (inv_pos.mpr hc).ne'
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul hv_ne, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp only [smul_eq_mul]
  calc gaussianPDFReal m 1 u * (f u * Real.exp (-t * u ^ 2))
      = (gaussianPDFReal m 1 u * Real.exp (-t * u ^ 2)) * f u := by ring
    _ = _ := by rw [gaussianPDFReal_one_mul_exp_neg_mul_sq m t u ht hv]; ring

private lemma integral_exp_neg_mul_sq_gaussianReal_one (m : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ u : ℝ, Real.exp (-t * u ^ 2) ∂(gaussianReal m 1) =
      (1 + 2 * t) ^ (-1 / 2 : ℝ) * Real.exp (-m ^ 2 * (t / (1 + 2 * t))) := by
  have hc : 0 < 1 + 2 * t := by linarith
  let v : ℝ≥0 := ⟨(1 + 2 * t)⁻¹, (inv_pos.mpr hc).le⟩
  have h := integral_mul_exp_neg_mul_sq_gaussianReal_one m t ht (v := v) rfl (fun _ ↦ 1)
  simpa [integral_const, probReal_univ] using h

private lemma integral_id_mul_exp_neg_mul_sq_gaussianReal_one (m : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ u : ℝ, u * Real.exp (-t * u ^ 2) ∂(gaussianReal m 1) =
      (1 + 2 * t) ^ (-1 / 2 : ℝ) * Real.exp (-m ^ 2 * (t / (1 + 2 * t))) *
        (m / (1 + 2 * t)) := by
  have hc : 0 < 1 + 2 * t := by linarith
  let v : ℝ≥0 := ⟨(1 + 2 * t)⁻¹, (inv_pos.mpr hc).le⟩
  have h := integral_mul_exp_neg_mul_sq_gaussianReal_one m t ht (v := v) rfl (fun u ↦ u)
  rw [integral_id_gaussianReal] at h
  exact h

private lemma integral_sq_mul_exp_neg_mul_sq_gaussianReal_one (m : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ u : ℝ, u ^ 2 * Real.exp (-t * u ^ 2) ∂(gaussianReal m 1) =
      (1 + 2 * t) ^ (-1 / 2 : ℝ) * Real.exp (-m ^ 2 * (t / (1 + 2 * t))) *
        ((1 + 2 * t)⁻¹ + m ^ 2 / (1 + 2 * t) ^ 2) := by
  have hc : 0 < 1 + 2 * t := by linarith
  let v : ℝ≥0 := ⟨(1 + 2 * t)⁻¹, (inv_pos.mpr hc).le⟩
  have hv : (v : ℝ) = (1 + 2 * t)⁻¹ := rfl
  have h := integral_mul_exp_neg_mul_sq_gaussianReal_one m t ht hv (fun u ↦ u ^ 2)
  rw [TauCeti.Probability.integral_sq_gaussianReal (m / (1 + 2 * t)) v, hv, div_pow] at h
  exact h

/-- Closed-form Laplace transform of `‖x‖ ^ 2` under the isotropic multivariate Gaussian law
`multivariateGaussian η 1` for `0 ≤ t`. -/
theorem integral_exp_neg_mul_norm_sq_multivariateGaussian_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] (η : EuclideanSpace ℝ ι) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : EuclideanSpace ℝ ι, Real.exp (-t * ‖x‖ ^ 2) ∂(multivariateGaussian η 1) =
      (1 + 2 * t) ^ (-(Fintype.card ι : ℝ) / 2) *
        Real.exp (-‖η‖ ^ 2 * (t / (1 + 2 * t))) := by
  have hc : 0 ≤ 1 + 2 * t := by linarith
  rw [multivariateGaussian_one_eq_map_pi η, integral_map (by fun_prop) (by fun_prop)]
  have hprod_eq (x : ι → ℝ) :
      Real.exp (-t * ‖WithLp.toLp 2 x‖ ^ 2) = ∏ i : ι, Real.exp ((-t) * x i ^ 2) := by
    rw [EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x), Finset.mul_sum, Real.exp_sum]
  simp_rw [hprod_eq]
  rw [integral_fintype_prod_eq_prod (fun _ (u : ℝ) ↦ Real.exp ((-t) * u ^ 2))]
  have hmgf (i : ι) :
      ∫ u : ℝ, Real.exp ((-t) * u ^ 2) ∂(gaussianReal (η i) 1) =
        (1 + 2 * t) ^ (-1 / 2 : ℝ) * Real.exp (-(η i) ^ 2 * (t / (1 + 2 * t))) :=
    integral_exp_neg_mul_sq_gaussianReal_one (η i) ht
  simp_rw [hmgf, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
    ← Finset.sum_mul, Finset.sum_neg_distrib]
  rw [← Real.rpow_natCast ((1 + 2 * t) ^ (-1 / 2 : ℝ)) (Fintype.card ι), ← Real.rpow_mul hc,
    ← EuclideanSpace.real_norm_sq_eq η]
  congr 2
  ring

private lemma integral_coord_mul_exp_neg_mul_norm_sq_multivariateGaussian_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] (η : EuclideanSpace ℝ ι) {t : ℝ} (ht : 0 ≤ t)
    (i j : ι) :
    ∫ x : EuclideanSpace ℝ ι, x i * x j * Real.exp (-t * ‖x‖ ^ 2)
        ∂(multivariateGaussian η 1) =
      ((1 + 2 * t) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖η‖ ^ 2 * (t / (1 + 2 * t)))) *
        ((if i = j then (1 + 2 * t)⁻¹ else 0) + (η i * η j) / (1 + 2 * t) ^ 2) := by
  have hc : 0 < 1 + 2 * t := by linarith
  let w : ι → ℝ := fun k ↦
    (1 + 2 * t) ^ (-1 / 2 : ℝ) * Real.exp (-(η k) ^ 2 * (t / (1 + 2 * t)))
  have hw_prod :
      ∏ k : ι, w k =
        (1 + 2 * t) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖η‖ ^ 2 * (t / (1 + 2 * t))) := by
    simp only [w, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
      ← Finset.sum_mul, Finset.sum_neg_distrib]
    rw [← Real.rpow_natCast ((1 + 2 * t) ^ (-1 / 2 : ℝ)) (Fintype.card ι), ← Real.rpow_mul hc.le,
      ← EuclideanSpace.real_norm_sq_eq η]
    congr 2
    ring
  rw [multivariateGaussian_one_eq_map_pi η, integral_map (by fun_prop) (by fun_prop)]
  by_cases hij : i = j
  · subst hij
    let g : ι → ℝ → ℝ := fun k u ↦
      if k = i then u ^ 2 * Real.exp (-t * u ^ 2) else Real.exp (-t * u ^ 2)
    have hfun (x : ι → ℝ) :
        (WithLp.toLp 2 x) i * (WithLp.toLp 2 x) i * Real.exp (-t * ‖WithLp.toLp 2 x‖ ^ 2) =
          ∏ k : ι, g k (x k) := by
      change x i * x i * Real.exp (-t * ‖WithLp.toLp 2 x‖ ^ 2) = ∏ k : ι, g k (x k)
      rw [EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x), Finset.mul_sum, Real.exp_sum,
        ← Finset.mul_prod_erase Finset.univ (fun k ↦ Real.exp (-t * x k ^ 2)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun k ↦ g k (x k)) (Finset.mem_univ i)]
      have hrest : ∏ k ∈ Finset.univ.erase i, g k (x k) =
          ∏ k ∈ Finset.univ.erase i, Real.exp (-t * x k ^ 2) :=
        Finset.prod_congr rfl fun k hk ↦ by simp [g, (Finset.mem_erase.mp hk).1]
      rw [hrest]
      simp only [g, ↓reduceIte]
      ring
    rw [integral_congr_ae (ae_of_all _ hfun), integral_fintype_prod_eq_prod g]
    have hg_int (k : ι) :
        ∫ u : ℝ, g k u ∂(gaussianReal (η k) 1) =
          w k * (if k = i then (1 + 2 * t)⁻¹ + (η i) ^ 2 / (1 + 2 * t) ^ 2 else 1) := by
      dsimp only [g, w]
      split_ifs with hki
      · subst hki; exact integral_sq_mul_exp_neg_mul_sq_gaussianReal_one (η k) ht
      · rw [integral_exp_neg_mul_sq_gaussianReal_one (η k) ht, mul_one]
    simp_rw [hg_int, Finset.prod_mul_distrib, hw_prod]
    have hfact :
        ∏ k : ι, (if k = i then (1 + 2 * t)⁻¹ + (η i) ^ 2 / (1 + 2 * t) ^ 2 else 1) =
          (1 + 2 * t)⁻¹ + (η i) ^ 2 / (1 + 2 * t) ^ 2 := by
      simp
    rw [hfact]
    simp only [↓reduceIte]
    ring
  · let g : ι → ℝ → ℝ := fun k u ↦
      if k = i then u * Real.exp (-t * u ^ 2)
      else if k = j then u * Real.exp (-t * u ^ 2)
      else Real.exp (-t * u ^ 2)
    have hfun (x : ι → ℝ) :
        (WithLp.toLp 2 x) i * (WithLp.toLp 2 x) j * Real.exp (-t * ‖WithLp.toLp 2 x‖ ^ 2) =
          ∏ k : ι, g k (x k) := by
      change x i * x j * Real.exp (-t * ‖WithLp.toLp 2 x‖ ^ 2) = ∏ k : ι, g k (x k)
      rw [EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x), Finset.mul_sum, Real.exp_sum,
        ← Finset.mul_prod_erase Finset.univ (fun k ↦ Real.exp (-t * x k ^ 2)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ Real.exp (-t * x k ^ 2))
          (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
        ← Finset.mul_prod_erase Finset.univ (fun k ↦ g k (x k)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ g k (x k))
          (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
      have hrest :
          ∏ k ∈ (Finset.univ.erase i).erase j, g k (x k) =
            ∏ k ∈ (Finset.univ.erase i).erase j, Real.exp (-t * x k ^ 2) := by
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [g, hki, hkj]
      rw [hrest]
      simp only [g, ↓reduceIte, Ne.symm hij]
      ring
    rw [integral_congr_ae (ae_of_all _ hfun), integral_fintype_prod_eq_prod g]
    have hg_int (k : ι) :
        ∫ u : ℝ, g k u ∂(gaussianReal (η k) 1) =
          w k * (if k = i then η i / (1 + 2 * t)
            else if k = j then η j / (1 + 2 * t) else 1) := by
      dsimp only [g, w]
      split_ifs with hki hkj
      · subst hki; exact integral_id_mul_exp_neg_mul_sq_gaussianReal_one (η k) ht
      · subst hkj; exact integral_id_mul_exp_neg_mul_sq_gaussianReal_one (η k) ht
      · rw [integral_exp_neg_mul_sq_gaussianReal_one (η k) ht, mul_one]
    simp_rw [hg_int, Finset.prod_mul_distrib, hw_prod]
    have hfact :
        ∏ k : ι, (if k = i then η i / (1 + 2 * t)
            else if k = j then η j / (1 + 2 * t) else 1) =
          (η i * η j) / (1 + 2 * t) ^ 2 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
      have hrest :
          ∏ k ∈ (Finset.univ.erase i).erase j,
            (if k = i then η i / (1 + 2 * t)
              else if k = j then η j / (1 + 2 * t) else 1) = 1 := by
        refine Finset.prod_eq_one fun k hk ↦ ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [hki, hkj]
      rw [hrest, mul_one]
      simp only [↓reduceIte, Ne.symm hij]
      field_simp [hc.ne']
    rw [hfact, ite_eq_right hij, zero_add]

/-- Expectation of the exponentially tilted quadratic form `⟪x, A.toEuclideanLin x⟫ * exp (-t ‖x‖²)`
under the isotropic multivariate Gaussian law `multivariateGaussian η 1` for `0 ≤ t`. -/
theorem integral_inner_mul_exp_neg_mul_norm_sq_multivariateGaussian_one {ι : Type*}
    [Fintype ι] [DecidableEq ι] (η : EuclideanSpace ℝ ι) (A : Matrix ι ι ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫ x : EuclideanSpace ℝ ι,
        ⟪x, A.toEuclideanLin x⟫ * Real.exp (-t * ‖x‖ ^ 2) ∂(multivariateGaussian η 1) =
      (1 + 2 * t) ^ (-(Fintype.card ι : ℝ) / 2) *
        Real.exp (-‖η‖ ^ 2 * (t / (1 + 2 * t))) *
        (A.trace / (1 + 2 * t) + ⟪η, A.toEuclideanLin η⟫ / (1 + 2 * t) ^ 2) := by
  let γ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian η 1
  have hinner_eq (x : EuclideanSpace ℝ ι) :
      ⟪x, A.toEuclideanLin x⟫ = ∑ i : ι, ∑ j : ι, A i j * (x i * x j) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hterm_int (i j : ι) :
      Integrable (fun x : EuclideanSpace ℝ ι ↦ A i j * (x i * x j * Real.exp (-t * ‖x‖ ^ 2)))
        γ := by
    have hcoord (k : ι) : MemLp (fun x : EuclideanSpace ℝ ι ↦ x k) 2 γ := by
      simpa using (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp'
        (IsGaussian.memLp_two_id (μ := γ))
    have hprod_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ |x i * x j|) γ :=
      ((hcoord i).integrable_mul (hcoord j)).abs
    refine (hprod_int.const_mul |A i j|).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    have hexp_le : Real.exp (-t * ‖x‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sq_nonneg _))
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |A i j| * (|x i * x j| * Real.exp (-t * ‖x‖ ^ 2))
        ≤ |A i j| * (|x i * x j| * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _))
            (abs_nonneg _)
      _ = |A i j| * |x i * x j| := by rw [mul_one]
  have hexpand (x : EuclideanSpace ℝ ι) :
      ⟪x, A.toEuclideanLin x⟫ * Real.exp (-t * ‖x‖ ^ 2) =
        ∑ i : ι, ∑ j : ι, A i j * (x i * x j * Real.exp (-t * ‖x‖ ^ 2)) := by
    rw [hinner_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexpand]
  rw [integral_finsetSum Finset.univ (fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    hterm_int i j)]
  let W : ℝ := (1 + 2 * t) ^ (-(Fintype.card ι : ℝ) / 2) *
    Real.exp (-‖η‖ ^ 2 * (t / (1 + 2 * t)))
  have hsum_eval :
      (∑ i : ι, ∫ x, ∑ j : ι, A i j * (x i * x j * Real.exp (-t * ‖x‖ ^ 2)) ∂γ) =
        ∑ i : ι, ∑ j : ι, A i j *
          (W * ((if i = j then (1 + 2 * t)⁻¹ else 0) + η i * η j / (1 + 2 * t) ^ 2)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ (fun j _ ↦ hterm_int i j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_coord_mul_exp_neg_mul_norm_sq_multivariateGaussian_one η ht]
  have hsum_split :
      (∑ i : ι, ∑ j : ι,
          A i j * (W * ((if i = j then (1 + 2 * t)⁻¹ else 0) + η i * η j / (1 + 2 * t) ^ 2))) =
        W * ((∑ i : ι, A i i) / (1 + 2 * t) +
          (∑ i : ι, ∑ j : ι, A i j * (η i * η j)) / (1 + 2 * t) ^ 2) := by
    have hpull (i j : ι) :
        A i j * (W * ((if i = j then (1 + 2 * t)⁻¹ else 0) + η i * η j / (1 + 2 * t) ^ 2)) =
          W * ((if i = j then A i i * (1 + 2 * t)⁻¹ else 0) +
            A i j * (η i * η j) / (1 + 2 * t) ^ 2) := by
      split_ifs with h
      · subst h; ring
      · ring
    simp_rw [hpull, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    simp_rw [← Finset.sum_mul, ← Finset.sum_div, ← div_eq_mul_inv]
  have htr : ∑ i : ι, A i i = A.trace := rfl
  rw [hsum_eval, hsum_split, htr, ← hinner_eq η]

end ExponentialTilts

/-! ### 3. Laplace-Integral Representations of Inverse Moments and Quadratic Ratios -/

section LaplaceRatios

private lemma ae_ne_zero_multivariateGaussian_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 3 ≤ Fintype.card ι) (η : EuclideanSpace ℝ ι) :
    ∀ᵐ x ∂(multivariateGaussian η 1), x ≠ 0 := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  inhabit ι
  let i₀ : ι := default
  have hm : (multivariateGaussian η 1) {0} = 0 := by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := η)
      (S := (1 : Matrix ι ι ℝ)) Matrix.PosSemidef.one (i := i₀)
    have hzero : (multivariateGaussian η 1) ((fun x : EuclideanSpace ℝ ι ↦ x i₀) ⁻¹' {0}) = 0 := by
      rw [hmp.measure_preimage (measurableSet_singleton 0).nullMeasurableSet]
      have _ : NullSingletonClass (gaussianReal (η i₀) ((1 : Matrix ι ι ℝ) i₀ i₀).toNNReal) :=
        nullSingletonClass_gaussianReal (by simp)
      exact measure_singleton 0
    exact measure_mono_null (fun x hx ↦ by simp [Set.mem_singleton_iff.mp hx]) hzero
  rw [ae_iff, show {x : EuclideanSpace ℝ ι | ¬x ≠ 0} = {0} by ext x; simp, hm]

private lemma integral_Ioi_exp_neg_mul_norm_sq {ι : Type*} [Fintype ι]
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    ∫ t : ℝ in Set.Ioi 0, Real.exp (-t * ‖x‖ ^ 2) = (‖x‖ ^ 2)⁻¹ := by
  have hs : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
  have hconv : (fun t : ℝ ↦ Real.exp (-t * ‖x‖ ^ 2)) =
      fun t : ℝ ↦ Real.exp ((-‖x‖ ^ 2) * t) := by
    funext t; ring_nf
  rw [hconv, integral_exp_mul_Ioi (neg_lt_zero.mpr hs) 0, mul_zero, Real.exp_zero]
  field_simp [hs.ne']

private lemma integrableOn_Ioi_mul_exp_neg_mul {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-t * s)) (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun t : ℝ ↦ (2 / s) * Real.exp (-(s / 2) * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hs)) 0).const_mul (2 / s)
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
  have hexp : s / 2 * t ≤ Real.exp (s / 2 * t) := by linarith [Real.add_one_le_exp (s / 2 * t)]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 (Real.exp_pos _).le)]
  calc t * Real.exp (-t * s)
      = (2 / s) * ((s / 2 * t) * Real.exp (-t * s)) := by field_simp [hs.ne']
    _ ≤ (2 / s) * (Real.exp (s / 2 * t) * Real.exp (-t * s)) := by gcongr
    _ = (2 / s) * Real.exp (-(s / 2) * t) := by rw [← Real.exp_add]; congr 2; ring

private lemma integral_Ioi_mul_exp_neg_mul {s : ℝ} (hs : 0 < s) :
    ∫ t : ℝ in Set.Ioi 0, t * Real.exp (-t * s) = (s ^ 2)⁻¹ := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := s) two_pos hs
  have hcongr : ∫ t : ℝ in Set.Ioi 0, t * Real.exp (-t * s) =
      ∫ t : ℝ in Set.Ioi 0, t ^ ((2 : ℝ) - 1) * Real.exp (-(s * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm s t, neg_mul]
  rw [hcongr, h, Real.Gamma_two, mul_one, Real.rpow_two, one_div, inv_pow]

/-- **Laplace-integral representation of `𝔼[(‖X‖ ^ 2)⁻¹]`**: in dimension `3 ≤ Fintype.card ι`,
the inverse squared-norm expectation under `multivariateGaussian η 1` equals the improper integral
over `(0, ∞)` of `(1 + 2t)^(-d/2) * exp (-‖η‖² t / (1 + 2t))`. -/
theorem integral_inv_norm_sq_eq_integral_Ioi_multivariateGaussian_one {ι : Type*}
    [Fintype ι] [DecidableEq ι] (hcard : 3 ≤ Fintype.card ι) (η : EuclideanSpace ℝ ι) :
    ∫ x : EuclideanSpace ℝ ι, (‖x‖ ^ 2)⁻¹ ∂(multivariateGaussian η 1) =
      ∫ t in Set.Ioi (0 : ℝ),
        (1 + 2 * t) ^ (-(Fintype.card ι : ℝ) / 2) *
          Real.exp (-‖η‖ ^ 2 * (t / (1 + 2 * t))) := by
  let γ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian η 1
  let ν : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let f : EuclideanSpace ℝ ι → ℝ → ℝ := fun x t ↦ Real.exp (-t * ‖x‖ ^ 2)
  have hf_meas : AEStronglyMeasurable (Function.uncurry f) (γ.prod ν) :=
    (by fun_prop : Continuous (Function.uncurry f)).aestronglyMeasurable
  have hf_slice : ∀ᵐ x ∂γ, Integrable (fun t ↦ f x t) ν := by
    filter_upwards [ae_ne_zero_multivariateGaussian_one hcard η] with x hx
    have hs : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
    have hi := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
    exact hi.congr_fun (fun t _ ↦ by simp [f, neg_mul, mul_comm]) measurableSet_Ioi
  have hf_outer : Integrable (fun x ↦ ∫ t, ‖f x t‖ ∂ν) γ := by
    have hae : (fun x ↦ ∫ t, ‖f x t‖ ∂ν) =ᵐ[γ] fun x ↦ (‖x‖ ^ 2)⁻¹ := by
      filter_upwards [ae_ne_zero_multivariateGaussian_one hcard η] with x hx
      simp only [f, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact integral_Ioi_exp_neg_mul_norm_sq hx
    exact (integrable_inv_norm_sq_multivariateGaussian hcard η).congr hae.symm
  have hf_int : Integrable (Function.uncurry f) (γ.prod ν) :=
    (integrable_prod_iff hf_meas).mpr ⟨hf_slice, hf_outer⟩
  have hlhs : ∫ x, (‖x‖ ^ 2)⁻¹ ∂γ = ∫ x, (∫ t, f x t ∂ν) ∂γ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_multivariateGaussian_one hcard η] with x hx
    exact (integral_Ioi_exp_neg_mul_norm_sq hx).symm
  have hrhs :
      ∫ t, (∫ x, f x t ∂γ) ∂ν =
        ∫ t in Set.Ioi (0 : ℝ),
          (1 + 2 * t) ^ (-(Fintype.card ι : ℝ) / 2) *
            Real.exp (-‖η‖ ^ 2 * (t / (1 + 2 * t))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    exact integral_exp_neg_mul_norm_sq_multivariateGaussian_one η (Set.mem_Ioi.mp ht).le
  exact hlhs.trans ((integral_integral_swap hf_int).trans hrhs)

/-- **Bao–Kan Laplace-integral representation** for `∫ x, ⟪x, A.toEuclideanLin x⟫ / ‖x‖ ^ 4`
under `multivariateGaussian η 1` in dimension `3 ≤ Fintype.card ι`. -/
theorem integral_inner_div_norm_pow_four_eq_integral_Ioi_multivariateGaussian_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : 3 ≤ Fintype.card ι)
    (η : EuclideanSpace ℝ ι) (A : Matrix ι ι ℝ) :
    ∫ x : EuclideanSpace ℝ ι,
        ⟪x, A.toEuclideanLin x⟫ / ‖x‖ ^ 4 ∂(multivariateGaussian η 1) =
      ∫ t in Set.Ioi (0 : ℝ),
        (1 + 2 * t) ^ (-(Fintype.card ι : ℝ) / 2) *
          Real.exp (-‖η‖ ^ 2 * (t / (1 + 2 * t))) *
          (A.trace / (1 + 2 * t) + ⟪η, A.toEuclideanLin η⟫ / (1 + 2 * t) ^ 2) * t := by
  let γ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian η 1
  let ν : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let f : EuclideanSpace ℝ ι → ℝ → ℝ :=
    fun x t ↦ ⟪x, A.toEuclideanLin x⟫ * Real.exp (-t * ‖x‖ ^ 2) * t
  have hf_meas : AEStronglyMeasurable (Function.uncurry f) (γ.prod ν) :=
    (by fun_prop : Continuous (Function.uncurry f)).aestronglyMeasurable
  have hinner_val {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
      ∫ t, f x t ∂ν = ⟪x, A.toEuclideanLin x⟫ / ‖x‖ ^ 4 := by
    have hs : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
    have hpull : (fun t : ℝ ↦ f x t) =
        fun t : ℝ ↦ ⟪x, A.toEuclideanLin x⟫ * (t * Real.exp (-t * ‖x‖ ^ 2)) := by
      funext t; simp only [f]; ring
    rw [hpull, integral_const_mul, integral_Ioi_mul_exp_neg_mul hs, div_eq_mul_inv]
    congr 1; ring
  have hf_slice : ∀ᵐ x ∂γ, Integrable (fun t ↦ f x t) ν := by
    filter_upwards [ae_ne_zero_multivariateGaussian_one hcard η] with x hx
    have hs : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
    have hpull : (fun t : ℝ ↦ f x t) =
        fun t : ℝ ↦ ⟪x, A.toEuclideanLin x⟫ * (t * Real.exp (-t * ‖x‖ ^ 2)) := by
      funext t; simp only [f]; ring
    rw [hpull]
    exact (integrableOn_Ioi_mul_exp_neg_mul hs).const_mul _
  have hf_outer : Integrable (fun x ↦ ∫ t, ‖f x t‖ ∂ν) γ := by
    have hae : (fun x ↦ ∫ t, ‖f x t‖ ∂ν) =ᵐ[γ]
        fun x ↦ |⟪x, A.toEuclideanLin x⟫| / ‖x‖ ^ 4 := by
      filter_upwards [ae_ne_zero_multivariateGaussian_one hcard η] with x hx
      have hs : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
      have hcongr : ∫ t, ‖f x t‖ ∂ν =
          |⟪x, A.toEuclideanLin x⟫| * ∫ t : ℝ in Set.Ioi 0, t * Real.exp (-t * ‖x‖ ^ 2) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg ht0]
        ring
      rw [hcongr, integral_Ioi_mul_exp_neg_mul hs, div_eq_mul_inv]
      congr 1; ring
    let C : ℝ := ‖A.toEuclideanLin.toContinuousLinearMap‖
    have hdom : Integrable (fun x : EuclideanSpace ℝ ι ↦ C * (‖x‖ ^ 2)⁻¹) γ :=
      (integrable_inv_norm_sq_multivariateGaussian hcard η).const_mul C
    have hmeas : Measurable (fun x : EuclideanSpace ℝ ι ↦ |⟪x, A.toEuclideanLin x⟫| / ‖x‖ ^ 4) :=
      ((by fun_prop : Continuous fun x : EuclideanSpace ℝ ι ↦
        |⟪x, A.toEuclideanLin x⟫|).measurable).div
        ((by fun_prop : Continuous fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 4).measurable)
    refine (hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)).congr hae.symm
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) (pow_nonneg (norm_nonneg _) 4))]
    by_cases hx : x = 0
    · simp [hx]
    · have hn2 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
      have hcs : |⟪x, A.toEuclideanLin x⟫| ≤ C * ‖x‖ ^ 2 := by
        calc |⟪x, A.toEuclideanLin x⟫|
            ≤ ‖x‖ * ‖A.toEuclideanLin.toContinuousLinearMap x‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖x‖ * (C * ‖x‖) := mul_le_mul_of_nonneg_left
              (A.toEuclideanLin.toContinuousLinearMap.le_opNorm x) (norm_nonneg _)
          _ = C * ‖x‖ ^ 2 := by ring
      calc |⟪x, A.toEuclideanLin x⟫| / ‖x‖ ^ 4
          ≤ (C * ‖x‖ ^ 2) / ‖x‖ ^ 4 :=
            div_le_div_of_nonneg_right hcs (pow_nonneg (norm_nonneg _) 4)
        _ = C * (‖x‖ ^ 2)⁻¹ := by
            have hn4 : ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 := by ring
            rw [hn4, sq, div_eq_mul_inv, mul_inv]
            field_simp [hn2.ne']
  have hf_int : Integrable (Function.uncurry f) (γ.prod ν) :=
    (integrable_prod_iff hf_meas).mpr ⟨hf_slice, hf_outer⟩
  have hlhs : ∫ x, ⟪x, A.toEuclideanLin x⟫ / ‖x‖ ^ 4 ∂γ = ∫ x, (∫ t, f x t ∂ν) ∂γ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_multivariateGaussian_one hcard η] with x hx
    exact (hinner_val hx).symm
  have hrhs :
      ∫ t, (∫ x, f x t ∂γ) ∂ν =
        ∫ t in Set.Ioi (0 : ℝ),
          (1 + 2 * t) ^ (-(Fintype.card ι : ℝ) / 2) *
            Real.exp (-‖η‖ ^ 2 * (t / (1 + 2 * t))) *
            (A.trace / (1 + 2 * t) + ⟪η, A.toEuclideanLin η⟫ / (1 + 2 * t) ^ 2) * t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    dsimp only [f]
    rw [integral_mul_const,
      integral_inner_mul_exp_neg_mul_norm_sq_multivariateGaussian_one η A (Set.mem_Ioi.mp ht).le]
  exact hlhs.trans ((integral_integral_swap hf_int).trans hrhs)

/-- Exact centered evaluation at `η = 0`: in dimension `3 ≤ Fintype.card ι`,
`∫ x, ⟪x, A.toEuclideanLin x⟫ / ‖x‖ ^ 4 ∂(multivariateGaussian 0 1)` equals
`A.trace / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 2))`. -/
theorem integral_inner_div_norm_pow_four_multivariateGaussian_zero_one {ι : Type*}
    [Fintype ι] [DecidableEq ι] (hcard : 3 ≤ Fintype.card ι) (A : Matrix ι ι ℝ) :
    ∫ x : EuclideanSpace ℝ ι,
        ⟪x, A.toEuclideanLin x⟫ / ‖x‖ ^ 4 ∂(multivariateGaussian 0 (1 : Matrix ι ι ℝ)) =
      A.trace / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 2)) := by
  let d : ℝ := (Fintype.card ι : ℝ)
  have hd3 : (3 : ℝ) ≤ d := show (3 : ℝ) ≤ (Fintype.card ι : ℝ) from by exact_mod_cast hcard
  have hd0 : d ≠ 0 := by linarith
  have hd2 : d - 2 ≠ 0 := by linarith
  have hrep := integral_inner_div_norm_pow_four_eq_integral_Ioi_multivariateGaussian_one
    hcard (0 : EuclideanSpace ℝ ι) A
  have hcongr :
      ∫ t in Set.Ioi (0 : ℝ),
          (1 + 2 * t) ^ (-d / 2) * Real.exp (-‖(0 : EuclideanSpace ℝ ι)‖ ^ 2 * (t / (1 + 2 * t))) *
            (A.trace / (1 + 2 * t) + ⟪(0 : EuclideanSpace ℝ ι), A.toEuclideanLin 0⟫ /
              (1 + 2 * t) ^ 2) * t =
        A.trace * ∫ t in Set.Ioi (0 : ℝ), t * (1 + 2 * t) ^ (-d / 2 - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hc : 0 < 1 + 2 * t := by linarith [Set.mem_Ioi.mp ht]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      zero_mul, Real.exp_zero, mul_one, map_zero, inner_zero_right, zero_div, add_zero]
    have hpow : (1 + 2 * t) ^ (-d / 2) * (1 + 2 * t)⁻¹ = (1 + 2 * t) ^ (-d / 2 - 1) := by
      rw [← Real.rpow_neg_one (1 + 2 * t), ← Real.rpow_add hc, sub_eq_add_neg]
    calc (1 + 2 * t) ^ (-d * 2⁻¹) * (A.trace / (1 + 2 * t)) * t
        = A.trace * (t * ((1 + 2 * t) ^ (-d / 2) * (1 + 2 * t)⁻¹)) := by
            rw [div_eq_mul_inv (A.trace), show -d * 2⁻¹ = -d / 2 by ring]; ring
      _ = A.trace * (t * (1 + 2 * t) ^ (-d / 2 - 1)) := by rw [hpow]
  let G : ℝ → ℝ := fun t ↦
    -(1 / (2 * (d - 2))) * (1 + 2 * t) ^ (1 - d / 2) + (1 / (2 * d)) * (1 + 2 * t) ^ (-d / 2)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt G (t * (1 + 2 * t) ^ (-d / 2 - 1)) t := by
    intro t ht
    have hc : 0 < 1 + 2 * t := by linarith [Set.mem_Ici.mp ht]
    have harg : HasDerivAt (fun s : ℝ ↦ 1 + 2 * s) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).const_add 1
    have hpow1 : HasDerivAt (fun s : ℝ ↦ (1 + 2 * s) ^ (1 - d / 2))
        (2 * (1 - d / 2) * (1 + 2 * t) ^ (1 - d / 2 - 1)) t :=
      harg.rpow_const (Or.inl hc.ne')
    have hpow2 : HasDerivAt (fun s : ℝ ↦ (1 + 2 * s) ^ (-d / 2))
        (2 * (-d / 2) * (1 + 2 * t) ^ (-d / 2 - 1)) t :=
      harg.rpow_const (Or.inl hc.ne')
    have hG := (hpow1.const_mul (-(1 / (2 * (d - 2))))).add (hpow2.const_mul (1 / (2 * d)))
    convert hG using 1
    have h1 : (1 + 2 * t) ^ (-d / 2) = (1 + 2 * t) ^ (-d / 2 - 1) * (1 + 2 * t) := by
      calc (1 + 2 * t) ^ (-d / 2)
          = (1 + 2 * t) ^ ((-d / 2 - 1) + 1) := by ring_nf
        _ = (1 + 2 * t) ^ (-d / 2 - 1) * (1 + 2 * t) ^ (1 : ℝ) := Real.rpow_add hc _ _
        _ = (1 + 2 * t) ^ (-d / 2 - 1) * (1 + 2 * t) := by rw [Real.rpow_one]
    have h2 : 1 - d / 2 - 1 = -d / 2 := by ring
    rw [h2, h1]
    field_simp [hd0, hd2]
    ring
  have hnonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ t * (1 + 2 * t) ^ (-d / 2 - 1) := fun t ht ↦
    mul_nonneg (Set.mem_Ioi.mp ht).le
      (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht]) _)
  have htend_arg : Tendsto (fun t : ℝ ↦ 1 + 2 * t) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop zero_lt_two)
  have htend1 : Tendsto (fun t : ℝ ↦ -(1 / (2 * (d - 2))) * (1 + 2 * t) ^ (1 - d / 2)) atTop
      (𝓝 0) := by
    have hp : Tendsto (fun u : ℝ ↦ u ^ (1 - d / 2)) atTop (𝓝 0) := by
      rw [show (1 - d / 2 : ℝ) = -((d - 2) / 2) by ring]
      exact tendsto_rpow_neg_atTop (by linarith)
    simpa using (hp.comp htend_arg).const_mul (-(1 / (2 * (d - 2))))
  have htend2 : Tendsto (fun t : ℝ ↦ (1 / (2 * d)) * (1 + 2 * t) ^ (-d / 2)) atTop (𝓝 0) := by
    have hp : Tendsto (fun u : ℝ ↦ u ^ (-d / 2)) atTop (𝓝 0) := by
      rw [show (-d / 2 : ℝ) = -(d / 2) by ring]
      exact tendsto_rpow_neg_atTop (by linarith)
    simpa using (hp.comp htend_arg).const_mul (1 / (2 * d))
  have htend : Tendsto G atTop (𝓝 0) := by
    simpa [G] using htend1.add htend2
  have hint_val : ∫ t in Set.Ioi (0 : ℝ), t * (1 + 2 * t) ^ (-d / 2 - 1) = (d * (d - 2))⁻¹ := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend]
    simp only [G, mul_zero, add_zero, Real.one_rpow, mul_one, zero_sub]
    field_simp [hd0, hd2]
    ring
  rw [hrep, hcongr, hint_val, ← div_eq_mul_inv]

end LaplaceRatios

end PaperLib.ProbabilityTheory

end
