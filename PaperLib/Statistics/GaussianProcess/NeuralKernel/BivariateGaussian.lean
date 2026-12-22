module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PaperLib.Statistics.GaussianProcess.NeuralKernel.Defs
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Bivariate Centered Gaussian Expectations for Neural Activation Kernels

This module evaluates the four exact bivariate centered Gaussian expectation formulas underlying
neural network Gaussian process (NNGP) kernels for error-function (`TauCeti.Real.erf`),
Gaussian-derivative, Heaviside step, and rectified linear unit ($\mathrm{ReLU}$) activations,
all proved under standard Lean axioms:

1. **Cholesky Pushforward Factorization**:
   representation of `multivariateGaussian 0 (covMat2 u v c)` (for $u \ge 0$, $v \ge 0$,
   $c^2 \le uv$) as the pushforward of two independent standard real Gaussian laws under a
   lower-triangular $2 \times 2$ Cholesky factor, including singular and zero-variance boundaries.
2. **Smooth Error-Function and Derivative Kernels**:
   - `PaperLib.ProbabilityTheory.integral_deriv_erf_mul_deriv_erf_multivariateGaussian` via
     Fubini's theorem and completed-square one-dimensional Gaussian integrals;
   - `PaperLib.ProbabilityTheory.integral_erf_mul_erf_multivariateGaussian` (Williams's $\arcsin$
     kernel identity) via angular correlation parameterization, parametric differentiation under the
     integral sign, orthogonal rotation invariance, and Stein's Gaussian integration-by-parts
     identity (`TauCeti.Probability.integral_mul_comp_affine_gaussianReal`).
3. **Homogeneous $\mathrm{ReLU}$ and Heaviside Arc-Cosine Kernels**:
   - `PaperLib.ProbabilityTheory.integral_indicator_pos_mul_indicator_pos_multivariateGaussian` and
     `PaperLib.ProbabilityTheory.integral_relu_mul_relu_multivariateGaussian` (Cho and Saul's
     arc-cosine kernel identities of orders $0$ and $1$) via polar coordinates on $\mathbb{R}^2$
     in the non-degenerate regime $c^2 < uv$ and degenerate Cholesky reductions at
     $c = \pm\sqrt{uv}$, together with `PaperLib.ProbabilityTheory.reluActivationKernel_nonneg`.

## Main results

* `PaperLib.ProbabilityTheory.integral_deriv_erf_mul_deriv_erf_multivariateGaussian`: bivariate
  centered Gaussian expectation of $\sigma'(X_0)\sigma'(X_1)$ for
  $\sigma'(x) = \frac{2}{\sqrt{\pi}} e^{-x^2}$.
* `PaperLib.ProbabilityTheory.integral_erf_mul_erf_multivariateGaussian`: Williams's closed-form
  $\arcsin$ expectation identity for $\mathrm{erf}(X_0)\,\mathrm{erf}(X_1)$.
* `PaperLib.ProbabilityTheory.integral_indicator_pos_mul_indicator_pos_multivariateGaussian`:
  Cho--Saul order-$0$ arc-cosine expectation for
  $\mathbf{1}_{(0, \infty)}(X_0)\mathbf{1}_{(0, \infty)}(X_1)$.
* `PaperLib.ProbabilityTheory.integral_relu_mul_relu_multivariateGaussian`: Cho--Saul order-$1$
  arc-cosine expectation identity for $\max(0, X_0)\max(0, X_1)$.
* `PaperLib.ProbabilityTheory.reluActivationKernel_nonneg`: nonnegativity of
  `PaperLib.ProbabilityTheory.reluActivationKernel` for $u \ge 0$, $v \ge 0$, and $c^2 \le uv$.

## References

* W. F. Sheppard, *On the application of the theory of error to cases of normal distribution and
  normal correlation*, Philos. Trans. Roy. Soc. London Ser. A 192 (1899), 101--167,
  doi:10.1098/rsta.1899.0003.
* R. M. Neal, *Bayesian Learning for Neural Networks*, Springer, 1996,
  doi:10.1007/978-1-4612-0745-0.
* Y. Cho and L. K. Saul, *Analysis and Extension of Arc-Cosine Kernels for Large Margin
  Classification*, 2011, arXiv:1112.3712.
* J. Lee, Y. Bahri, R. Novak, S. S. Schoenholz, J. Pennington, and J. Sohl-Dickstein,
  *Deep Neural Networks as Gaussian Processes*, 2018, arXiv:1711.00165.
* A. Jacot, F. Gabriel, and C. Hongler, *Neural Tangent Kernel: Convergence and Generalization in
  Neural Networks*, 2018, arXiv:1806.07572.
* Vignesh Kothapalli, Tom Tirer, *Can Kernel Methods Explain How the Data Affects Neural
  Collapse?*, arXiv:2406.02105 (2024) (source licensed under CC BY 4.0).

## Tags

Gaussian process, neural tangent kernel, activation kernel, arc-cosine kernel, ReLU, erf,
bivariate Gaussian, Cholesky factorization
-/

public section

noncomputable section

open MeasureTheory _root_.ProbabilityTheory Filter Set
open scoped Topology NNReal MatrixOrder RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### Cholesky pushforward factorization -/

section CholeskyPushforward

/-- Lower-triangular $2 \times 2$ Cholesky factor for `covMat2 u v c`. -/
private noncomputable def cholMat2 (u v c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.sqrt u, 0], ![c / Real.sqrt u, Real.sqrt (v - c ^ 2 / u)]]

private lemma cholMat2_apply_zero_zero (u v c : ℝ) : cholMat2 u v c 0 0 = Real.sqrt u := rfl

private lemma cholMat2_apply_zero_one (u v c : ℝ) : cholMat2 u v c 0 1 = 0 := rfl

private lemma cholMat2_apply_one_zero (u v c : ℝ) :
    cholMat2 u v c 1 0 = c / Real.sqrt u := rfl

private lemma cholMat2_apply_one_one (u v c : ℝ) :
    cholMat2 u v c 1 1 = Real.sqrt (v - c ^ 2 / u) := rfl

/-- Coordinate evaluation of `M.toEuclideanLin` on `p : ℝ × ℝ` for any $2 \times 2$ matrix `M`. -/
private lemma toEuclideanLin_finTwo_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) :
    (M.toEuclideanLin (WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p))) 0 =
      M 0 0 * p.1 + M 0 1 * p.2 ∧
    (M.toEuclideanLin (WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p))) 1 =
      M 1 0 * p.1 + M 1 1 * p.2 := by
  constructor <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, MeasurableEquiv.finTwoArrow]

/-- Entrywise characterization of `M * Mᵀ = covMat2 u v c` for $2 \times 2$ real matrices. -/
private lemma mul_transpose_finTwo_eq_covMat2 {M : Matrix (Fin 2) (Fin 2) ℝ} {u v c : ℝ}
    (h00 : M 0 0 * M 0 0 + M 0 1 * M 0 1 = u)
    (h01 : M 0 0 * M 1 0 + M 0 1 * M 1 1 = c)
    (h11 : M 1 0 * M 1 0 + M 1 1 * M 1 1 = v) :
    M * M.transpose = covMat2 u v c := by
  ext i j
  revert i j
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two] <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      covMat2_apply_zero_zero, covMat2_apply_zero_one, covMat2_apply_one_zero,
      covMat2_apply_one_one]
  · exact ⟨h00, h01⟩
  · exact ⟨by linarith [mul_comm (M 1 0) (M 0 0), mul_comm (M 1 1) (M 0 1)], h11⟩

/-- For $u \ge 0$, $v \ge 0$, and $c^2 \le uv$,
`cholMat2 u v c * (cholMat2 u v c)ᵀ = covMat2 u v c`, including at singular and zero-variance
boundaries via totalized division by zero. -/
private lemma cholMat2_mul_transpose {u v c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : c ^ 2 ≤ u * v) :
    cholMat2 u v c * (cholMat2 u v c).transpose = covMat2 u v c := by
  refine mul_transpose_finTwo_eq_covMat2 ?_ ?_ ?_ <;>
    simp only [cholMat2_apply_zero_zero, cholMat2_apply_zero_one, cholMat2_apply_one_zero,
      cholMat2_apply_one_one, mul_zero, zero_mul, add_zero]
  · exact Real.mul_self_sqrt hu
  · rcases hu.eq_or_lt with rfl | hupos
    · have hc0 : c = 0 := by nlinarith [sq_nonneg c]
      simp [hc0]
    · exact mul_div_cancel₀ c (Real.sqrt_pos.2 hupos).ne'
  · rcases hu.eq_or_lt with rfl | hupos
    · have hc0 : c = 0 := by nlinarith [sq_nonneg c]
      simp [hc0, Real.mul_self_sqrt hv]
    · have hdiv : c ^ 2 / u ≤ v := (div_le_iff₀ hupos).2 (by linarith)
      rw [← sq, div_pow, Real.sq_sqrt hu, Real.mul_self_sqrt (sub_nonneg.2 hdiv)]
      ring

/-- Any $2 \times 2$ matrix factor `M` with `M * Mᵀ = S` realizes `multivariateGaussian 0 S`
as the pushforward of `(gaussianReal 0 1).prod (gaussianReal 0 1)`. -/
private lemma multivariateGaussian_eq_map_prod_of_mul_transpose {M S : Matrix (Fin 2) (Fin 2) ℝ}
    (hMS : M * M.transpose = S) :
    multivariateGaussian 0 S =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ =>
          M.toEuclideanLin (WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p))) := by
  have h1 :
      (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map M.toEuclideanLin =
        multivariateGaussian 0 S := by
    simpa [hMS] using
      TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin 2)) Matrix.PosSemidef.one M 0
  have h2 :
      (Measure.pi fun _ : Fin 2 => (gaussianReal 0 1 : Measure ℝ)) =
        ((gaussianReal 0 1).prod (gaussianReal 0 1)).map MeasurableEquiv.finTwoArrow.symm :=
    (measurePreserving_finTwoArrow (gaussianReal 0 1)).symm.map_eq.symm
  have h3 : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      (Measure.pi fun _ : Fin 2 => (gaussianReal 0 1 : Measure ℝ)).map (WithLp.toLp 2) := by
    simpa using
      TauCeti.Probability.multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (Fin 2))
  rw [← h1, h3, h2, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Evaluating coordinates `0` and `1` of the Cholesky pushforward map on `p : ℝ × ℝ`. -/
private lemma cholMat2_toEuclideanLin_apply (u v c : ℝ) (p : ℝ × ℝ) :
    ((cholMat2 u v c).toEuclideanLin (WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p))) 0 =
      Real.sqrt u * p.1 ∧
    ((cholMat2 u v c).toEuclideanLin (WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p))) 1 =
      c / Real.sqrt u * p.1 + Real.sqrt (v - c ^ 2 / u) * p.2 := by
  obtain ⟨h0, h1⟩ := toEuclideanLin_finTwo_apply (cholMat2 u v c) p
  rw [h0, h1, cholMat2_apply_zero_zero, cholMat2_apply_zero_one, cholMat2_apply_one_zero,
    cholMat2_apply_one_one]
  exact ⟨by ring, rfl⟩

/-- Integral against `multivariateGaussian 0 (covMat2 u v c)` rewritten over the product of two
independent standard real Gaussians. -/
private lemma integral_multivariateGaussian_covMat2 {u v c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc : c ^ 2 ≤ u * v) {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : StronglyMeasurable f) :
    (∫ x, f x ∂(multivariateGaussian 0 (covMat2 u v c))) =
      ∫ p : ℝ × ℝ,
        f ((cholMat2 u v c).toEuclideanLin
          (WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p)))
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  rw [multivariateGaussian_eq_map_prod_of_mul_transpose (cholMat2_mul_transpose hu hv hc),
    integral_map (by fun_prop) hf.aestronglyMeasurable]

end CholeskyPushforward

/-! ### Exact bivariate Gaussian expectation identities -/

section GaussianExpectations

/-- One-dimensional standard Gaussian expectation of $\exp(-(m + d z)^2)$. -/
private lemma integral_exp_neg_sq_add_mul_gaussianReal (m d : ℝ) :
    (∫ z : ℝ, Real.exp (-(m + d * z) ^ 2) ∂(gaussianReal 0 1)) =
      (Real.sqrt (1 + 2 * d ^ 2))⁻¹ * Real.exp (-m ^ 2 / (1 + 2 * d ^ 2)) := by
  let α : ℝ := (1 + 2 * d ^ 2) / 2
  let s : ℝ := m * d / α
  have hexp (z : ℝ) :
      gaussianPDFReal 0 1 z • Real.exp (-(m + d * z) ^ 2) =
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-m ^ 2 / (1 + 2 * d ^ 2))) *
          Real.exp (-α * (z + s) ^ 2) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, smul_eq_mul, mul_assoc, ← Real.exp_add,
      mul_assoc, ← Real.exp_add]
    congr 2
    dsimp only [α, s]
    field_simp
    ring
  rw [_root_.ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [hexp]
  rw [integral_const_mul, integral_add_right_eq_self (fun z : ℝ => Real.exp (-α * z ^ 2)) s,
    integral_gaussian α]
  have hdiv : Real.pi / α = 2 * Real.pi / (1 + 2 * d ^ 2) := by
    dsimp only [α]
    field_simp
  rw [hdiv, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
  field_simp

/-- **Exact bivariate Gaussian expectation of the $\mathrm{erf}$ derivative.**
For $u \ge 0$, $v \ge 0$, and $c^2 \le uv$,
$$\mathbb{E}\!\left[\left(\frac{2}{\sqrt{\pi}} e^{-X_0^2}\right)
  \left(\frac{2}{\sqrt{\pi}} e^{-X_1^2}\right)\right]
  = \frac{4}{\pi \sqrt{(1 + 2u)(1 + 2v) - 4c^2}}.$$ -/
theorem integral_deriv_erf_mul_deriv_erf_multivariateGaussian {u v c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc : c ^ 2 ≤ u * v) :
    (∫ x : EuclideanSpace ℝ (Fin 2),
      (2 / Real.sqrt Real.pi * Real.exp (-(x 0) ^ 2)) *
        (2 / Real.sqrt Real.pi * Real.exp (-(x 1) ^ 2))
      ∂(multivariateGaussian 0 (covMat2 u v c))) =
      erfDerivActivationKernel u v c := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hf_meas : StronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) =>
      (2 / Real.sqrt Real.pi * Real.exp (-(x 0) ^ 2)) *
        (2 / Real.sqrt Real.pi * Real.exp (-(x 1) ^ 2))) := by
    have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact (((continuous_const.mul (Real.continuous_exp.comp (hc0.pow 2).neg)).mul
      (continuous_const.mul (Real.continuous_exp.comp (hc1.pow 2).neg)))).stronglyMeasurable
  rw [integral_multivariateGaussian_covMat2 hu hv hc hf_meas]
  let a : ℝ := Real.sqrt u
  let b : ℝ := c / Real.sqrt u
  let d : ℝ := Real.sqrt (v - c ^ 2 / u)
  have hcoord :
      (fun p : ℝ × ℝ =>
        (2 / Real.sqrt Real.pi *
          Real.exp (-(((cholMat2 u v c).toEuclideanLin
            (WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p))) 0) ^ 2)) *
        (2 / Real.sqrt Real.pi *
          Real.exp (-(((cholMat2 u v c).toEuclideanLin
            (WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p))) 1) ^ 2))) =
      fun p : ℝ × ℝ =>
        (4 / Real.pi) * (Real.exp (-(a * p.1) ^ 2) * Real.exp (-(b * p.1 + d * p.2) ^ 2)) := by
    funext p
    obtain ⟨h0, h1⟩ := cholMat2_toEuclideanLin_apply u v c p
    rw [h0, h1]
    have hsqrtpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt hpi_pos.le
    dsimp only [a, b, d]
    calc
      (2 / Real.sqrt Real.pi * Real.exp (-(Real.sqrt u * p.1) ^ 2)) *
          (2 / Real.sqrt Real.pi *
            Real.exp (-(c / Real.sqrt u * p.1 + Real.sqrt (v - c ^ 2 / u) * p.2) ^ 2)) =
          (4 / (Real.sqrt Real.pi * Real.sqrt Real.pi)) *
            (Real.exp (-(Real.sqrt u * p.1) ^ 2) *
              Real.exp (-(c / Real.sqrt u * p.1 + Real.sqrt (v - c ^ 2 / u) * p.2) ^ 2)) := by
        ring
      _ = _ := by rw [hsqrtpi]
  rw [hcoord, integral_const_mul]
  have hint_prod : Integrable
      (fun p : ℝ × ℝ => Real.exp (-(a * p.1) ^ 2) * Real.exp (-(b * p.1 + d * p.2) ^ 2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-(a * p.1) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (a * p.1)])
    have h2 : Real.exp (-(b * p.1 + d * p.2) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (b * p.1 + d * p.2)])
    nlinarith [Real.exp_pos (-(a * p.1) ^ 2), Real.exp_pos (-(b * p.1 + d * p.2) ^ 2)]
  rw [integral_prod _ hint_prod]
  have hinner (z0 : ℝ) :
      (∫ z1 : ℝ, Real.exp (-(a * z0) ^ 2) * Real.exp (-(b * z0 + d * z1) ^ 2)
        ∂(gaussianReal 0 1)) =
        (Real.sqrt (1 + 2 * d ^ 2))⁻¹ *
          Real.exp (-(a ^ 2 + b ^ 2 / (1 + 2 * d ^ 2)) * z0 ^ 2) := by
    rw [integral_const_mul, integral_exp_neg_sq_add_mul_gaussianReal (b * z0) d]
    have hd2 : 1 + 2 * d ^ 2 ≠ 0 := by positivity
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    field_simp
    ring
  simp_rw [hinner]
  rw [integral_const_mul]
  let c0 : ℝ := Real.sqrt (a ^ 2 + b ^ 2 / (1 + 2 * d ^ 2))
  have hc0_sq : c0 ^ 2 = a ^ 2 + b ^ 2 / (1 + 2 * d ^ 2) := Real.sq_sqrt (by positivity)
  have houter_eq :
      (fun z0 : ℝ => Real.exp (-(a ^ 2 + b ^ 2 / (1 + 2 * d ^ 2)) * z0 ^ 2)) =
        fun z0 : ℝ => Real.exp (-(0 + c0 * z0) ^ 2) := by
    funext z0; congr 1; rw [zero_add, mul_pow, hc0_sq]; ring
  rw [houter_eq, integral_exp_neg_sq_add_mul_gaussianReal 0 c0]
  simp only [zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
  have hchol := cholMat2_mul_transpose hu hv hc
  have ha2 : a ^ 2 = u := Real.sq_sqrt hu
  have hab : a * b = c := by
    have h01 := congrFun (congrFun hchol 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, cholMat2, covMat2_apply_zero_one, a, b] using h01
  have hbd2 : b ^ 2 + d ^ 2 = v := by
    have h11 := congrFun (congrFun hchol 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, cholMat2, covMat2_apply_one_one, b, d, sq] using h11
  have hdisc_eq : (1 + 2 * d ^ 2) * (1 + 2 * c0 ^ 2) = (1 + 2 * u) * (1 + 2 * v) - 4 * c ^ 2 := by
    have hd2_ne : 1 + 2 * d ^ 2 ≠ 0 := by positivity
    rw [hc0_sq]
    have h1 : (1 + 2 * d ^ 2) * (1 + 2 * (a ^ 2 + b ^ 2 / (1 + 2 * d ^ 2))) =
        1 + 2 * a ^ 2 + 2 * (b ^ 2 + d ^ 2) + 4 * (a ^ 2 * (b ^ 2 + d ^ 2) - (a * b) ^ 2) := by
      field_simp; ring
    rw [h1, ha2, hbd2, hab]
    ring
  rw [erfDerivActivationKernel_def, ← mul_inv,
    ← Real.sqrt_mul (by positivity), hdisc_eq]
  ring

/-- Odd functions have zero expectation under the standard one-dimensional Gaussian law. -/
private lemma integral_odd_gaussianReal {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_odd : ∀ x, f (-x) = -f x) :
    (∫ x : ℝ, f x ∂(gaussianReal 0 1)) = 0 := by
  have hneg : (∫ x : ℝ, f (-x) ∂(gaussianReal 0 1)) = ∫ x : ℝ, f x ∂(gaussianReal 0 1) := by
    have hmap : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
      simp
    conv_rhs => rw [← hmap]
    exact (integral_map measurable_neg.aemeasurable hf_meas.aestronglyMeasurable).symm
  have hneg2 : (∫ x : ℝ, f (-x) ∂(gaussianReal 0 1)) = -(∫ x : ℝ, f x ∂(gaussianReal 0 1)) := by
    simp_rw [hf_odd]
    exact integral_neg f
  linarith

/-- Orthogonal rotation $(w_0, w_1) \mapsto (\cos\theta\, w_0 + \sin\theta\, w_1,
-\sin\theta\, w_0 + \cos\theta\, w_1)$ preserves the product of two standard Gaussians. -/
private lemma map_rot_prod_gaussianReal (θ : ℝ) :
    let γ : Measure ℝ := gaussianReal 0 1
    (γ.prod γ).map (fun p : ℝ × ℝ =>
      (Real.cos θ * p.1 + Real.sin θ * p.2, -Real.sin θ * p.1 + Real.cos θ * p.2)) =
      γ.prod γ := by
  intro γ
  let R : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![Real.cos θ, Real.sin θ], ![-Real.sin θ, Real.cos θ]]
  have hRR : R * R.transpose = 1 := by
    have hcov := mul_transpose_finTwo_eq_covMat2 (M := R) (u := 1) (v := 1) (c := 0)
      (by dsimp only [R]; change Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1
          rw [← sq, ← sq, Real.cos_sq_add_sin_sq])
      (by dsimp only [R]; change Real.cos θ * (-Real.sin θ) + Real.sin θ * Real.cos θ = 0; ring)
      (by dsimp only [R]; change (-Real.sin θ) * (-Real.sin θ) + Real.cos θ * Real.cos θ = 1
          rw [neg_mul_neg, ← sq, ← sq, Real.sin_sq_add_cos_sq])
    have h1 : covMat2 (1 : ℝ) 1 0 = 1 := by
      ext i j; revert i j; rw [Fin.forall_fin_two]
      refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two] <;>
        simp [covMat2_apply_zero_zero, covMat2_apply_zero_one, covMat2_apply_one_zero,
          covMat2_apply_one_one]
    rwa [h1] at hcov
  have hmap_mg := multivariateGaussian_eq_map_prod_of_mul_transpose hRR
  have hmg1 : multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1 =
      (γ.prod γ).map (fun p : ℝ × ℝ => WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p)) := by
    have h1 := multivariateGaussian_eq_map_prod_of_mul_transpose
      (M := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (S := 1) (by simp)
    simpa [Matrix.toEuclideanLin] using h1
  let back : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun x => (x 0, x 1)
  have hback_meas : Measurable back :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
  have hcomp_id :
      (back ∘ fun p : ℝ × ℝ => WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p)) = id := by
    ext p <;> simp [back, MeasurableEquiv.finTwoArrow]
  have hcomp_rot :
      (back ∘ fun p : ℝ × ℝ =>
        R.toEuclideanLin (WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p))) =
      fun p : ℝ × ℝ =>
        (Real.cos θ * p.1 + Real.sin θ * p.2, -Real.sin θ * p.1 + Real.cos θ * p.2) := by
    funext p
    obtain ⟨h0, h1⟩ := toEuclideanLin_finTwo_apply R p
    ext <;> dsimp only [Function.comp_apply, back]
    · rw [h0]; rfl
    · rw [h1]; rfl
  calc
    (γ.prod γ).map (fun p : ℝ × ℝ =>
        (Real.cos θ * p.1 + Real.sin θ * p.2, -Real.sin θ * p.1 + Real.cos θ * p.2)) =
        (γ.prod γ).map (back ∘ fun p : ℝ × ℝ =>
          R.toEuclideanLin (WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p))) := by
      rw [hcomp_rot]
    _ = ((γ.prod γ).map (fun p : ℝ × ℝ =>
          R.toEuclideanLin (WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p)))).map back :=
      (Measure.map_map hback_meas (by fun_prop)).symm
    _ = ((γ.prod γ).map (fun p : ℝ × ℝ =>
          WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p))).map back := by
      rw [← hmap_mg, hmg1]
    _ = (γ.prod γ).map (back ∘ fun p : ℝ × ℝ =>
          WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p)) :=
      Measure.map_map hback_meas (by fun_prop)
    _ = γ.prod γ := by rw [hcomp_id, Measure.map_id]

/-- Stein's integration-by-parts identity for the rotated directional derivative
$\cos\theta\,\partial_{z_0} - \sin\theta\,\partial_{z_1}$ via orthogonal rotation and
`TauCeti.Probability.integral_mul_comp_affine_gaussianReal`. -/
private lemma integral_rot_stein_gaussianReal {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (θ : ℝ) :
    (∫ p : ℝ × ℝ,
      TauCeti.Real.erf (Real.sqrt u * p.1) *
        (2 / Real.sqrt Real.pi *
          Real.exp (-(Real.sqrt v * (Real.sin θ * p.1 + Real.cos θ * p.2)) ^ 2)) *
        (Real.sqrt v * (Real.cos θ * p.1 - Real.sin θ * p.2))
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) =
      Real.sqrt (u * v) * Real.cos θ *
        erfDerivActivationKernel u v (Real.sqrt (u * v) * Real.sin θ) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have htwo_pi : 0 < 2 / Real.sqrt Real.pi := div_pos two_pos (Real.sqrt_pos.2 hpi_pos)
  let γ : Measure ℝ := gaussianReal 0 1
  let μ : Measure (ℝ × ℝ) := γ.prod γ
  let ψ : ℝ → ℝ := fun t => 2 / Real.sqrt Real.pi * Real.exp (-t ^ 2)
  let rot : ℝ × ℝ → ℝ × ℝ := fun p =>
    (Real.cos θ * p.1 + Real.sin θ * p.2, -Real.sin θ * p.1 + Real.cos θ * p.2)
  have hrot_meas : Measurable rot := by
    have hm1 : Measurable (fun p : ℝ × ℝ => Real.cos θ * p.1 + Real.sin θ * p.2) :=
      ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).measurable
    have hm2 : Measurable (fun p : ℝ × ℝ => -Real.sin θ * p.1 + Real.cos θ * p.2) :=
      ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).measurable
    exact hm1.prodMk hm2
  have hrot_map : μ.map rot = μ := map_rot_prod_gaussianReal θ
  have hψ_cont : Continuous ψ :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_id.pow 2).neg)
  have hψ_bd (t : ℝ) : |ψ t| ≤ 2 / Real.sqrt Real.pi := by
    dsimp only [ψ]
    rw [abs_mul, abs_of_pos htwo_pi, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-t ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg t])
    nlinarith
  have herf_c1 : ContDiff ℝ 1 TauCeti.Real.erf :=
    contDiff_one_iff_deriv.2 ⟨TauCeti.Real.differentiable_erf, by
      rw [TauCeti.Real.deriv_erf]; exact hψ_cont⟩
  have hrot_alg1 (p : ℝ × ℝ) :
      Real.sin θ * (Real.cos θ * p.1 + Real.sin θ * p.2) +
        Real.cos θ * (-Real.sin θ * p.1 + Real.cos θ * p.2) = p.2 := by
    calc
      Real.sin θ * (Real.cos θ * p.1 + Real.sin θ * p.2) +
          Real.cos θ * (-Real.sin θ * p.1 + Real.cos θ * p.2) =
          (Real.sin θ ^ 2 + Real.cos θ ^ 2) * p.2 := by ring
      _ = p.2 := by rw [Real.sin_sq_add_cos_sq, one_mul]
  have hrot_alg2 (p : ℝ × ℝ) :
      Real.cos θ * (Real.cos θ * p.1 + Real.sin θ * p.2) -
        Real.sin θ * (-Real.sin θ * p.1 + Real.cos θ * p.2) = p.1 := by
    calc
      Real.cos θ * (Real.cos θ * p.1 + Real.sin θ * p.2) -
          Real.sin θ * (-Real.sin θ * p.1 + Real.cos θ * p.2) =
          (Real.cos θ ^ 2 + Real.sin θ ^ 2) * p.1 := by ring
      _ = p.1 := by rw [Real.cos_sq_add_sin_sq, one_mul]
  let G : ℝ × ℝ → ℝ := fun q =>
    TauCeti.Real.erf (Real.sqrt u * q.1) *
      ψ (Real.sqrt v * (Real.sin θ * q.1 + Real.cos θ * q.2)) *
      (Real.sqrt v * (Real.cos θ * q.1 - Real.sin θ * q.2))
  have hG_meas : StronglyMeasurable G := by
    have hm1 : Measurable (fun q : ℝ × ℝ => TauCeti.Real.erf (Real.sqrt u * q.1)) :=
      (TauCeti.Real.continuous_erf.comp (continuous_const.mul continuous_fst)).measurable
    have hm2 : Measurable (fun q : ℝ × ℝ =>
        ψ (Real.sqrt v * (Real.sin θ * q.1 + Real.cos θ * q.2))) :=
      (hψ_cont.comp (continuous_const.mul
        ((continuous_const.mul continuous_fst).add
          (continuous_const.mul continuous_snd)))).measurable
    have hm3 : Measurable (fun q : ℝ × ℝ =>
        Real.sqrt v * (Real.cos θ * q.1 - Real.sin θ * q.2)) :=
      (continuous_const.mul
        ((continuous_const.mul continuous_fst).sub
          (continuous_const.mul continuous_snd))).measurable
    exact ((hm1.mul hm2).mul hm3).stronglyMeasurable
  have hG_rot (p : ℝ × ℝ) :
      G (rot p) = Real.sqrt v * ψ (Real.sqrt v * p.2) *
        (p.1 * TauCeti.Real.erf
          (Real.sqrt u * Real.sin θ * p.2 + Real.sqrt u * Real.cos θ * p.1)) := by
    dsimp only [G, rot]
    rw [hrot_alg1 p, hrot_alg2 p]
    have harg : Real.sqrt u * (Real.cos θ * p.1 + Real.sin θ * p.2) =
        Real.sqrt u * Real.sin θ * p.2 + Real.sqrt u * Real.cos θ * p.1 := by ring
    rw [harg]
    ring
  have hint_lhs : Integrable (fun p : ℝ × ℝ =>
      Real.sqrt v * ψ (Real.sqrt v * p.2) *
        (p.1 * TauCeti.Real.erf (Real.sqrt u * Real.sin θ * p.2 +
          Real.sqrt u * Real.cos θ * p.1))) μ := by
    let B : ℝ := Real.sqrt v * (2 / Real.sqrt Real.pi)
    refine (((TauCeti.Probability.integrable_abs_gaussianReal 0 1).comp_fst
      (gaussianReal 0 1)).const_mul B).mono' ?_ ?_
    · have hm_erf : Measurable (fun p : ℝ × ℝ =>
          TauCeti.Real.erf (Real.sqrt u * Real.sin θ * p.2 + Real.sqrt u * Real.cos θ * p.1)) :=
        (TauCeti.Real.continuous_erf.comp
          ((continuous_const.mul continuous_snd).add
            (continuous_const.mul continuous_fst))).measurable
      have hm_psi : Measurable (fun p : ℝ × ℝ => Real.sqrt v * ψ (Real.sqrt v * p.2)) :=
        (continuous_const.mul (hψ_cont.comp (continuous_const.mul continuous_snd))).measurable
      exact (hm_psi.mul (measurable_fst.mul hm_erf)).aestronglyMeasurable
    · refine ae_of_all _ fun p => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v), abs_mul p.1]
      have h1 : |ψ (Real.sqrt v * p.2)| ≤ 2 / Real.sqrt Real.pi := hψ_bd _
      have h2 : |TauCeti.Real.erf (Real.sqrt u * Real.sin θ * p.2 +
          Real.sqrt u * Real.cos θ * p.1)| ≤ 1 := (TauCeti.Real.abs_erf_lt_one _).le
      have h3 : |p.1| * |TauCeti.Real.erf _| ≤ |p.1| * 1 :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg p.1)
      have h4 : Real.sqrt v * |ψ (Real.sqrt v * p.2)| ≤ B :=
        mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg v)
      calc
        Real.sqrt v * |ψ (Real.sqrt v * p.2)| * (|p.1| * |TauCeti.Real.erf _|) ≤
            B * (|p.1| * 1) := mul_le_mul h4 h3 (by positivity) (by positivity)
        _ = B * |p.1| := by ring
  have hstein_inner (y : ℝ) :
      (∫ x : ℝ, x * TauCeti.Real.erf (Real.sqrt u * Real.sin θ * y +
        Real.sqrt u * Real.cos θ * x) ∂γ) =
        (Real.sqrt u * Real.cos θ) *
          ∫ x : ℝ, ψ (Real.sqrt u * (Real.cos θ * x + Real.sin θ * y)) ∂γ := by
    have h := TauCeti.Probability.integral_mul_comp_affine_gaussianReal herf_c1
      (fun x => (TauCeti.Real.abs_erf_lt_one x).le)
      (fun x => by rw [TauCeti.Real.deriv_erf]; exact hψ_bd x)
      (Real.sqrt u * Real.sin θ * y) (Real.sqrt u * Real.cos θ)
    rw [h]
    congr 2 with x
    rw [TauCeti.Real.deriv_erf]
    dsimp only [ψ]
    congr 2
    ring
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![Real.sqrt u, 0], ![Real.sqrt v * Real.sin θ, Real.sqrt v * Real.cos θ]]
  have hMM : M * M.transpose = covMat2 u v (Real.sqrt (u * v) * Real.sin θ) := by
    refine mul_transpose_finTwo_eq_covMat2 (M := M) ?_ ?_ ?_
    · change Real.sqrt u * Real.sqrt u + 0 * 0 = u
      rw [mul_zero, add_zero, Real.mul_self_sqrt hu.le]
    · change Real.sqrt u * (Real.sqrt v * Real.sin θ) + 0 * (Real.sqrt v * Real.cos θ) =
        Real.sqrt (u * v) * Real.sin θ
      rw [zero_mul, add_zero, Real.sqrt_mul hu.le]; ring
    · change (Real.sqrt v * Real.sin θ) * (Real.sqrt v * Real.sin θ) +
        (Real.sqrt v * Real.cos θ) * (Real.sqrt v * Real.cos θ) = v
      have hsq : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv.le
      calc Real.sqrt v * Real.sin θ * (Real.sqrt v * Real.sin θ) +
            Real.sqrt v * Real.cos θ * (Real.sqrt v * Real.cos θ) =
            (Real.sqrt v * Real.sqrt v) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        _ = v := by rw [hsq, Real.sin_sq_add_cos_sq, mul_one]
  have hderiv_id := integral_deriv_erf_mul_deriv_erf_multivariateGaussian hu.le hv.le
    (c := Real.sqrt (u * v) * Real.sin θ) (by
      rw [mul_pow, Real.sq_sqrt (mul_pos hu hv).le]
      nlinarith [Real.sin_sq_le_one θ, mul_pos hu hv])
  have hf_meas : StronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) =>
      ψ (x 0) * ψ (x 1)) := by
    have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact ((hψ_cont.comp hc0).mul (hψ_cont.comp hc1)).stronglyMeasurable
  have hpull :
      (∫ q : ℝ × ℝ,
        ψ (Real.sqrt u * q.1) * ψ (Real.sqrt v * (Real.sin θ * q.1 + Real.cos θ * q.2)) ∂μ) =
        erfDerivActivationKernel u v (Real.sqrt (u * v) * Real.sin θ) := by
    rw [← hderiv_id, multivariateGaussian_eq_map_prod_of_mul_transpose hMM,
      integral_map (by fun_prop) hf_meas.aestronglyMeasurable]
    congr 1 with p
    obtain ⟨h0, h1⟩ := toEuclideanLin_finTwo_apply M p
    rw [h0, h1]
    have hM00 : M 0 0 = Real.sqrt u := rfl
    have hM01 : M 0 1 = 0 := rfl
    have hM10 : M 1 0 = Real.sqrt v * Real.sin θ := rfl
    have hM11 : M 1 1 = Real.sqrt v * Real.cos θ := rfl
    rw [hM00, hM01, hM10, hM11]
    ring_nf
  have hint_rhs : Integrable (fun p : ℝ × ℝ =>
      ψ (Real.sqrt u * (Real.cos θ * p.1 + Real.sin θ * p.2)) * ψ (Real.sqrt v * p.2)) μ := by
    refine Integrable.of_bound ?_ ((2 / Real.sqrt Real.pi) * (2 / Real.sqrt Real.pi))
      (ae_of_all _ fun p => ?_)
    · have hm1 : Measurable (fun p : ℝ × ℝ =>
          ψ (Real.sqrt u * (Real.cos θ * p.1 + Real.sin θ * p.2))) :=
        (hψ_cont.comp (continuous_const.mul
          ((continuous_const.mul continuous_fst).add
            (continuous_const.mul continuous_snd)))).measurable
      have hm2 : Measurable (fun p : ℝ × ℝ => ψ (Real.sqrt v * p.2)) :=
        (hψ_cont.comp (continuous_const.mul continuous_snd)).measurable
      exact (hm1.mul hm2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hψ_bd _) (hψ_bd _) (abs_nonneg _) htwo_pi.le
  have hrot_rhs :
      (∫ p : ℝ × ℝ,
        ψ (Real.sqrt u * (Real.cos θ * p.1 + Real.sin θ * p.2)) * ψ (Real.sqrt v * p.2) ∂μ) =
        erfDerivActivationKernel u v (Real.sqrt (u * v) * Real.sin θ) := by
    have hm_q : Measurable (fun q : ℝ × ℝ =>
        ψ (Real.sqrt u * q.1) * ψ (Real.sqrt v * (Real.sin θ * q.1 + Real.cos θ * q.2))) := by
      have hm1 : Measurable (fun q : ℝ × ℝ => ψ (Real.sqrt u * q.1)) :=
        (hψ_cont.comp (continuous_const.mul continuous_fst)).measurable
      have hm2 : Measurable (fun q : ℝ × ℝ =>
          ψ (Real.sqrt v * (Real.sin θ * q.1 + Real.cos θ * q.2))) :=
        (hψ_cont.comp (continuous_const.mul
          ((continuous_const.mul continuous_fst).add
            (continuous_const.mul continuous_snd)))).measurable
      exact hm1.mul hm2
    rw [← hpull]
    conv_rhs => rw [← hrot_map]
    rw [integral_map hrot_meas.aemeasurable hm_q.aestronglyMeasurable]
    congr 1 with p
    dsimp only [rot]
    rw [hrot_alg1 p]
  change (∫ q : ℝ × ℝ, G q ∂μ) = _
  rw [← hrot_map, integral_map hrot_meas.aemeasurable hG_meas.aestronglyMeasurable]
  simp_rw [hG_rot]
  rw [integral_prod_symm _ hint_lhs]
  simp_rw [integral_const_mul, hstein_inner]
  have hpull_const :
      (∫ y : ℝ, Real.sqrt v * ψ (Real.sqrt v * y) *
          (Real.sqrt u * Real.cos θ *
            ∫ x : ℝ, ψ (Real.sqrt u * (Real.cos θ * x + Real.sin θ * y)) ∂γ) ∂γ) =
        (Real.sqrt (u * v) * Real.cos θ) *
          ∫ y : ℝ, ∫ x : ℝ,
            ψ (Real.sqrt u * (Real.cos θ * x + Real.sin θ * y)) * ψ (Real.sqrt v * y) ∂γ ∂γ := by
    conv_rhs => rw [← integral_const_mul]
    congr 1 with y
    conv_lhs => rw [← mul_assoc, ← integral_const_mul]
    conv_rhs => rw [← integral_const_mul]
    congr 1 with x
    rw [Real.sqrt_mul hu.le]
    ring
  rw [hpull_const, ← integral_prod_symm _ hint_rhs, hrot_rhs]

/-- **Williams's $\arcsin$ kernel identity for the error function.**
For $u \ge 0$, $v \ge 0$, and $c^2 \le uv$,
$$\mathbb{E}[\mathrm{erf}(X_0)\,\mathrm{erf}(X_1)]
  = \frac{2}{\pi} \arcsin\!\left(\frac{2c}{\sqrt{1 + 2u}\sqrt{1 + 2v}}\right).$$ -/
theorem integral_erf_mul_erf_multivariateGaussian {u v c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc : c ^ 2 ≤ u * v) :
    (∫ x : EuclideanSpace ℝ (Fin 2),
      TauCeti.Real.erf (x 0) * TauCeti.Real.erf (x 1)
      ∂(multivariateGaussian 0 (covMat2 u v c))) =
      erfActivationKernel u v c := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have htwo_pi : 0 < 2 / Real.sqrt Real.pi := div_pos two_pos (Real.sqrt_pos.2 hpi_pos)
  have hf_meas : StronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) =>
      TauCeti.Real.erf (x 0) * TauCeti.Real.erf (x 1)) := by
    have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact ((TauCeti.Real.continuous_erf.comp hc0).mul
      (TauCeti.Real.continuous_erf.comp hc1)).stronglyMeasurable
  rcases hu.eq_or_lt with rfl | hupos
  · have hc0 : c = 0 := by nlinarith [sq_nonneg c]
    subst hc0
    rw [integral_multivariateGaussian_covMat2 le_rfl hv (by norm_num) hf_meas]
    have hzero : ∀ p : ℝ × ℝ,
        TauCeti.Real.erf (((cholMat2 0 v 0).toEuclideanLin
          (WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p))) 0) *
        TauCeti.Real.erf (((cholMat2 0 v 0).toEuclideanLin
          (WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p))) 1) = 0 := fun p => by
      obtain ⟨h0, _⟩ := cholMat2_toEuclideanLin_apply 0 v 0 p; rw [h0]; simp
    simp_rw [hzero]; simp
  rcases hv.eq_or_lt with rfl | hvpos
  · have hc0 : c = 0 := by nlinarith [sq_nonneg c]
    subst hc0
    rw [integral_multivariateGaussian_covMat2 hupos.le le_rfl (by norm_num) hf_meas]
    have hzero : ∀ p : ℝ × ℝ,
        TauCeti.Real.erf (((cholMat2 u 0 0).toEuclideanLin
          (WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p))) 0) *
        TauCeti.Real.erf (((cholMat2 u 0 0).toEuclideanLin
          (WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p))) 1) = 0 := fun p => by
      obtain ⟨_, h1⟩ := cholMat2_toEuclideanLin_apply u 0 0 p; rw [h1]; simp
    simp_rw [hzero]; simp
  let γ : Measure ℝ := gaussianReal 0 1
  let μ : Measure (ℝ × ℝ) := γ.prod γ
  let g : ℝ → ℝ × ℝ → ℝ := fun θ p =>
    TauCeti.Real.erf (Real.sqrt u * p.1) *
      TauCeti.Real.erf (Real.sqrt v * (Real.sin θ * p.1 + Real.cos θ * p.2))
  let I : ℝ → ℝ := fun θ => ∫ p : ℝ × ℝ, g θ p ∂μ
  let A : ℝ := Real.sqrt (1 + 2 * u) * Real.sqrt (1 + 2 * v)
  let B : ℝ := 2 * Real.sqrt (u * v)
  let F : ℝ → ℝ := fun θ => 2 / Real.pi * Real.arcsin (B * Real.sin θ / A)
  have hA_pos : 0 < A := mul_pos (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_pos.2 (by linarith))
  have hA_sq : A ^ 2 = (1 + 2 * u) * (1 + 2 * v) := by
    dsimp only [A]; rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  have hB_sq : B ^ 2 = 4 * (u * v) := by
    dsimp only [B]; rw [mul_pow, Real.sq_sqrt (mul_pos hupos hvpos).le]; ring
  have hBA_lt : B < A :=
    (sq_lt_sq₀ (by positivity) hA_pos.le).1 (by rw [hA_sq, hB_sq]; nlinarith)
  have harg_lt_one (θ : ℝ) : |B * Real.sin θ / A| < 1 := by
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ B), abs_of_pos hA_pos,
      div_lt_one hA_pos]
    nlinarith [Real.abs_sin_le_one θ, show (0 : ℝ) ≤ B by positivity]
  have hIdiff : ∀ θ : ℝ, HasDerivAt I
      (Real.sqrt (u * v) * Real.cos θ *
        erfDerivActivationKernel u v (Real.sqrt (u * v) * Real.sin θ)) θ := by
    intro θ
    let g' : ℝ → ℝ × ℝ → ℝ := fun φ p =>
      TauCeti.Real.erf (Real.sqrt u * p.1) *
        (2 / Real.sqrt Real.pi *
          Real.exp (-(Real.sqrt v * (Real.sin φ * p.1 + Real.cos φ * p.2)) ^ 2)) *
        (Real.sqrt v * (Real.cos φ * p.1 - Real.sin φ * p.2))
    let bound : ℝ × ℝ → ℝ := fun p => 2 / Real.sqrt Real.pi * Real.sqrt v * (|p.1| + |p.2|)
    have hbound_int : Integrable bound μ :=
      (((TauCeti.Probability.integrable_abs_gaussianReal 0 1).comp_fst (gaussianReal 0 1)).add
        ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).comp_snd
          (gaussianReal 0 1))).const_mul _
    have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := g) (F' := g')
      (bound := bound) (s := univ) (x₀ := θ) univ_mem
      (Eventually.of_forall fun φ => by dsimp only [g]; fun_prop)
      (Integrable.of_bound (by dsimp only [g]; fun_prop) 1 (ae_of_all _ fun p => by
        dsimp only [g]
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (TauCeti.Real.abs_erf_lt_one _).le (TauCeti.Real.abs_erf_lt_one _).le
          (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)))
      (by dsimp only [g']; fun_prop)
      (ae_of_all _ fun p φ _ => by
        dsimp only [g', bound]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos htwo_pi,
          abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.sqrt_nonneg v)]
        have hexp : Real.exp (-(Real.sqrt v * (Real.sin φ * p.1 + Real.cos φ * p.2)) ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.2
            (by nlinarith [sq_nonneg (Real.sqrt v * (Real.sin φ * p.1 + Real.cos φ * p.2))])
        have herf : |TauCeti.Real.erf (Real.sqrt u * p.1)| ≤ 1 :=
          (TauCeti.Real.abs_erf_lt_one _).le
        have htri : |Real.cos φ * p.1 - Real.sin φ * p.2| ≤ |p.1| + |p.2| := by
          have hc : |Real.cos φ| * |p.1| ≤ 1 * |p.1| :=
            mul_le_mul_of_nonneg_right (Real.abs_cos_le_one φ) (abs_nonneg _)
          have hs : |Real.sin φ| * |p.2| ≤ 1 * |p.2| :=
            mul_le_mul_of_nonneg_right (Real.abs_sin_le_one φ) (abs_nonneg _)
          linarith [abs_sub (Real.cos φ * p.1) (Real.sin φ * p.2),
            abs_mul (Real.cos φ) p.1, abs_mul (Real.sin φ) p.2]
        have h1 : |TauCeti.Real.erf (Real.sqrt u * p.1)| *
            (2 / Real.sqrt Real.pi *
              Real.exp (-(Real.sqrt v * (Real.sin φ * p.1 + Real.cos φ * p.2)) ^ 2)) ≤
            2 / Real.sqrt Real.pi :=
          (mul_le_of_le_one_left (by positivity) herf).trans
            (mul_le_of_le_one_right htwo_pi.le hexp)
        have h2 : Real.sqrt v * |Real.cos φ * p.1 - Real.sin φ * p.2| ≤
            Real.sqrt v * (|p.1| + |p.2|) :=
          mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg v)
        calc
          |TauCeti.Real.erf (Real.sqrt u * p.1)| *
              (2 / Real.sqrt Real.pi *
                Real.exp (-(Real.sqrt v * (Real.sin φ * p.1 + Real.cos φ * p.2)) ^ 2)) *
              (Real.sqrt v * |Real.cos φ * p.1 - Real.sin φ * p.2|) ≤
              (2 / Real.sqrt Real.pi) * (Real.sqrt v * (|p.1| + |p.2|)) :=
            mul_le_mul h1 h2 (by positivity) htwo_pi.le
          _ = 2 / Real.sqrt Real.pi * Real.sqrt v * (|p.1| + |p.2|) := by ring)
      hbound_int
      (ae_of_all _ fun p φ _ => by
        have harg : HasDerivAt (fun ψ => Real.sqrt v * (Real.sin ψ * p.1 + Real.cos ψ * p.2))
            (Real.sqrt v * (Real.cos φ * p.1 - Real.sin φ * p.2)) φ := by
          convert (((Real.hasDerivAt_sin φ).mul_const p.1).add
            ((Real.hasDerivAt_cos φ).mul_const p.2)).const_mul (Real.sqrt v) using 1
          ring
        have herf := ((TauCeti.Real.hasDerivAt_erf
          (Real.sqrt v * (Real.sin φ * p.1 + Real.cos φ * p.2))).comp φ harg).const_mul
          (TauCeti.Real.erf (Real.sqrt u * p.1))
        exact herf.congr_deriv (by dsimp only [g']; ring))
    exact hdom.2.congr_deriv (integral_rot_stein_gaussianReal hupos hvpos θ)
  have hFdiff : ∀ θ : ℝ, HasDerivAt F
      (Real.sqrt (u * v) * Real.cos θ *
        erfDerivActivationKernel u v (Real.sqrt (u * v) * Real.sin θ)) θ := by
    intro θ
    have hlt := harg_lt_one θ
    have hne1 : B * Real.sin θ / A ≠ -1 := by linarith [(abs_lt.1 hlt).1]
    have hne2 : B * Real.sin θ / A ≠ 1 := by linarith [(abs_lt.1 hlt).2]
    have harg : HasDerivAt (fun ψ => B * Real.sin ψ / A) (B * Real.cos θ / A) θ :=
      ((Real.hasDerivAt_sin θ).const_mul B).div_const A
    have hcomp := ((Real.hasDerivAt_arcsin hne1 hne2).comp θ harg).const_mul (2 / Real.pi)
    refine hcomp.congr_deriv ?_
    have hsq_eq : A * Real.sqrt (1 - (B * Real.sin θ / A) ^ 2) =
        Real.sqrt ((1 + 2 * u) * (1 + 2 * v) - 4 * (Real.sqrt (u * v) * Real.sin θ) ^ 2) := by
      calc
        A * Real.sqrt (1 - (B * Real.sin θ / A) ^ 2) =
            Real.sqrt (A ^ 2) * Real.sqrt (1 - (B * Real.sin θ / A) ^ 2) := by
          rw [Real.sqrt_sq hA_pos.le]
        _ = Real.sqrt (A ^ 2 * (1 - (B * Real.sin θ / A) ^ 2)) :=
          (Real.sqrt_mul (sq_nonneg A) _).symm
        _ = Real.sqrt ((1 + 2 * u) * (1 + 2 * v) - 4 * (Real.sqrt (u * v) * Real.sin θ) ^ 2) := by
          congr 1
          rw [div_pow, mul_sub, mul_one, mul_div_cancel₀ _ (sq_pos_of_pos hA_pos).ne',
            mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), mul_pow, hB_sq,
            mul_pow, Real.sq_sqrt (mul_pos hupos hvpos).le]
          ring
    rw [erfDerivActivationKernel_def, ← hsq_eq]
    dsimp only [B]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsq1 : Real.sqrt (1 - (2 * Real.sqrt (u * v) * Real.sin θ / A) ^ 2) ≠ 0 := by
      have : 0 < 1 - (2 * Real.sqrt (u * v) * Real.sin θ / A) ^ 2 := by
        rw [sub_pos, sq_lt_one_iff_abs_lt_one]
        exact hlt
      exact (Real.sqrt_pos.2 this).ne'
    field_simp [hpi, hsq1]
    ring
  have hI0 : I 0 = 0 := by
    have h0 : I 0 =
        ∫ p : ℝ × ℝ, TauCeti.Real.erf (Real.sqrt u * p.1) * TauCeti.Real.erf (Real.sqrt v * p.2)
          ∂(γ.prod γ) := by
      dsimp only [I, g, μ]; congr 1 with p; simp
    rw [h0, integral_prod_mul (fun x => TauCeti.Real.erf (Real.sqrt u * x))
      (fun y => TauCeti.Real.erf (Real.sqrt v * y))]
    have hodd0 : (∫ x : ℝ, TauCeti.Real.erf (Real.sqrt u * x) ∂γ) = 0 :=
      integral_odd_gaussianReal (TauCeti.Real.continuous_erf.comp (by fun_prop)).measurable
        (fun x => by rw [mul_neg, TauCeti.Real.erf_neg])
    rw [hodd0, zero_mul]
  have hF0 : F 0 = 0 := by simp [F]
  have hIF : ∀ θ : ℝ, I θ = F θ := by
    intro θ
    have hconst := is_const_of_deriv_eq_zero
      (fun ψ => (hIdiff ψ).differentiableAt.sub (hFdiff ψ).differentiableAt)
      (fun ψ => by rw [deriv_sub (hIdiff ψ).differentiableAt (hFdiff ψ).differentiableAt,
        (hIdiff ψ).deriv, (hFdiff ψ).deriv, sub_self]) θ 0
    simp only [Pi.sub_apply] at hconst
    linarith [hconst, hI0, hF0]
  have huv_pos : 0 < u * v := mul_pos hupos hvpos
  have hsqrt_uv : 0 < Real.sqrt (u * v) := Real.sqrt_pos.2 huv_pos
  have habs_rho : |c / Real.sqrt (u * v)| ≤ 1 := by
    rw [abs_div, abs_of_pos hsqrt_uv, div_le_one hsqrt_uv]
    exact abs_le_of_sq_le_sq (by rwa [Real.sq_sqrt huv_pos.le]) hsqrt_uv.le
  have hrho_le : -1 ≤ c / Real.sqrt (u * v) ∧ c / Real.sqrt (u * v) ≤ 1 := abs_le.1 habs_rho
  let θ₀ : ℝ := Real.arcsin (c / Real.sqrt (u * v))
  have hsin_θ₀ : Real.sin θ₀ = c / Real.sqrt (u * v) :=
    Real.sin_arcsin hrho_le.1 hrho_le.2
  have hcos_θ₀ : Real.cos θ₀ = Real.sqrt (v - c ^ 2 / u) / Real.sqrt v := by
    rw [Real.cos_arcsin, div_pow, Real.sq_sqrt huv_pos.le]
    have hdiv_u : c ^ 2 / u ≤ v := (div_le_iff₀ hupos).2 (by linarith)
    have hrew : 1 - c ^ 2 / (u * v) = (v - c ^ 2 / u) / v := by field_simp
    rw [hrew, Real.sqrt_div (sub_nonneg.2 hdiv_u)]
  rw [integral_multivariateGaussian_covMat2 hu hv hc hf_meas]
  have hmatch :
      (∫ p : ℝ × ℝ,
        TauCeti.Real.erf (((cholMat2 u v c).toEuclideanLin
          (WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p))) 0) *
        TauCeti.Real.erf (((cholMat2 u v c).toEuclideanLin
          (WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p))) 1) ∂μ) = I θ₀ := by
    congr 1 with p
    obtain ⟨h0, h1⟩ := cholMat2_toEuclideanLin_apply u v c p
    rw [h0, h1]; dsimp only [g]; congr 2
    have h1_eq : Real.sqrt v * (Real.sin θ₀ * p.1 + Real.cos θ₀ * p.2) =
        c / Real.sqrt u * p.1 + Real.sqrt (v - c ^ 2 / u) * p.2 := by
      rw [hsin_θ₀, hcos_θ₀, Real.sqrt_mul hupos.le]
      have hsu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.2 hupos).ne'
      have hsv : Real.sqrt v ≠ 0 := (Real.sqrt_pos.2 hvpos).ne'
      field_simp
    rw [h1_eq]
  rw [hmatch, hIF θ₀, erfActivationKernel_def]
  dsimp only [F, B, A]
  rw [hsin_θ₀]
  congr 2
  rw [mul_assoc, mul_div_cancel₀ c hsqrt_uv.ne']

/-- Rewriting an integral over `(gaussianReal 0 1).prod (gaussianReal 0 1)` as a Lebesgue integral
over `ℝ × ℝ` weighted by `(2 * π)⁻¹ * exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)`. -/
private lemma integral_prod_gaussianReal_eq_volume {f : ℝ × ℝ → ℝ}
    (hf : Integrable f ((gaussianReal 0 1).prod (gaussianReal 0 1))) :
    (∫ p : ℝ × ℝ, f p ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) =
      ∫ p : ℝ × ℝ,
        ((2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) * f p := by
  have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
  have hdens (x y : ℝ) :
      gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y =
        (2 * Real.pi)⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / 2) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one]
    have hsqrt : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt (by positivity)
    calc
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2))) =
          (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (-(x ^ 2 / 2)) * Real.exp (-(y ^ 2 / 2))) := by
        rw [mul_inv]; ring
      _ = (2 * Real.pi)⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / 2) := by
        rw [hsqrt, ← Real.exp_add]; congr 2; ring
  have hpi_int : Integrable (fun q : Fin 2 → ℝ => f (MeasurableEquiv.finTwoArrow q))
      (Measure.pi fun _ : Fin 2 => (gaussianReal 0 1 : Measure ℝ)) :=
    (measurePreserving_finTwoArrow (gaussianReal 0 1)).integrable_comp_emb
      MeasurableEquiv.finTwoArrow.measurableEmbedding |>.2 hf
  have hvol_pi_int : Integrable
      (fun q : Fin 2 → ℝ =>
        (∏ i : Fin 2, gaussianPDFReal 0 1 (q i)) *
          f (MeasurableEquiv.finTwoArrow q))
      (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) := by
    rw [TauCeti.Probability.pi_gaussianReal_eq_withDensity] at hpi_int
    have hwd := (integrable_withDensity_iff_integrable_smul'
      (TauCeti.Probability.measurable_prod_gaussianPDFReal (Fin 2)).ennreal_ofReal
      (ae_of_all _ fun q => ENNReal.ofReal_lt_top)).1 hpi_int
    refine hwd.congr (ae_of_all _ fun q => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ =>
      gaussianPDFReal_nonneg 0 1 (q i)), smul_eq_mul]
  have hvol_prod_int : Integrable
      (fun p : ℝ × ℝ =>
        ((2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) * f p)
      (volume.prod volume) := by
    have hcomp := (volume_preserving_finTwoArrow ℝ).symm.integrable_comp_emb
      MeasurableEquiv.finTwoArrow.symm.measurableEmbedding |>.2 hvol_pi_int
    refine hcomp.congr (ae_of_all _ fun p => ?_)
    simp [MeasurableEquiv.finTwoArrow, Fin.prod_univ_two, hdens p.1 p.2]
  rw [integral_prod f hf, hvol, integral_prod _ hvol_prod_int,
    _root_.ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  congr 1 with x
  rw [_root_.ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero, smul_eq_mul,
    ← integral_const_mul]
  congr 1 with y
  rw [smul_eq_mul, ← hdens x y]
  ring

/-- Radial integral $\int_0^\infty r e^{-r^2 / 2}\,dr = 1$. -/
private lemma integral_Ioi_mul_exp_neg_half_sq :
    (∫ r : ℝ in Ioi 0, r * Real.exp (-r ^ 2 / 2)) = 1 := by
  have hint_rpow :
      IntegrableOn (fun r : ℝ => r ^ (1 : ℝ) * Real.exp (-(1 / 2) * r ^ 2)) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_sq
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (-1 : ℝ) < 1)
  have hint : IntegrableOn (fun r : ℝ => r * Real.exp (-r ^ 2 / 2)) (Ioi 0) := by
    refine hint_rpow.congr_fun (fun r _ => ?_) measurableSet_Ioi
    dsimp only; rw [Real.rpow_one]; congr 2; ring
  have hderiv (r : ℝ) (_ : r ∈ Ici (0 : ℝ)) :
      HasDerivAt (fun x : ℝ => -Real.exp (-x ^ 2 / 2)) (r * Real.exp (-r ^ 2 / 2)) r := by
    have h0 := (((hasDerivAt_pow 2 r).neg.div_const 2).exp).neg
    refine (h0.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_deriv ?_
    · simp only [Pi.neg_apply]
    · simp only [Pi.neg_apply]; ring
  have htend : Tendsto (fun x : ℝ => -Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by norm_num))
    refine (by simpa using h0.neg : Tendsto (fun x : ℝ => -Real.exp (-(1 / 2 : ℝ) * x ^ 2))
      atTop (𝓝 0)).congr fun x => ?_
    congr 2; ring
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend

/-- Radial integral $\int_0^\infty r^3 e^{-r^2 / 2}\,dr = 2$. -/
private lemma integral_Ioi_pow_three_mul_exp_neg_half_sq :
    (∫ r : ℝ in Ioi 0, r ^ 3 * Real.exp (-r ^ 2 / 2)) = 2 := by
  have hint_rpow :
      IntegrableOn (fun r : ℝ => r ^ (3 : ℝ) * Real.exp (-(1 / 2) * r ^ 2)) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_sq
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (-1 : ℝ) < 3)
  have hint : IntegrableOn (fun r : ℝ => r ^ 3 * Real.exp (-r ^ 2 / 2)) (Ioi 0) := by
    refine hint_rpow.congr_fun (fun r _ => ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_ofNat, show -(1 / 2 : ℝ) * r ^ 2 = -r ^ 2 / 2 by ring]
  have hderiv (r : ℝ) (_ : r ∈ Ici (0 : ℝ)) :
      HasDerivAt (fun x : ℝ => -(x ^ 2 + 2) * Real.exp (-x ^ 2 / 2))
        (r ^ 3 * Real.exp (-r ^ 2 / 2)) r := by
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 + 2)) (-(2 * r)) r :=
      (((hasDerivAt_pow 2 r).add_const (2 : ℝ)).neg.congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp only [Pi.neg_apply])).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2 / 2))
        (Real.exp (-r ^ 2 / 2) * (-r)) r :=
      ((((hasDerivAt_pow 2 r).neg.div_const 2).exp).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp only [Pi.neg_apply])).congr_deriv
        (by simp only [Pi.neg_apply]; ring)
    exact (h1.mul h2).congr_deriv (by ring)
  have htend : Tendsto (fun x : ℝ => -(x ^ 2 + 2) * Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
    have hexp_lim : Tendsto (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    have h2 : Tendsto (fun x : ℝ => x ^ (2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) atTop (𝓝 0) :=
      (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (by norm_num : (0 : ℝ) < 1 / 2) 2).trans_tendsto
        hexp_lim
    have h0 : Tendsto (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by norm_num))
    have hcomb : Tendsto (fun x : ℝ =>
        -(x ^ (2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) - 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2))
        atTop (𝓝 (-0 - 2 * 0)) := h2.neg.sub (h0.const_mul 2)
    rw [neg_zero, mul_zero, sub_zero] at hcomb
    refine hcomb.congr fun x => ?_
    rw [Real.rpow_ofNat, show -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 by ring]
    ring
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend

private lemma cos_pos_and_cos_sub_pos_iff {θ₀ φ : ℝ} (hθ0 : 0 < θ₀) (hθpi : θ₀ < Real.pi)
    (hφ : φ ∈ Ioo (-Real.pi) Real.pi) :
    (0 < Real.cos φ ∧ 0 < Real.cos (φ - θ₀)) ↔
      φ ∈ Ioo (θ₀ - Real.pi / 2) (Real.pi / 2) := by
  refine ⟨fun ⟨hc1, hc2⟩ => ?_, fun hmem => ?_⟩
  · have hφ_half : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      refine ⟨?_, ?_⟩
      · by_contra! hle
        have hcos_eq : Real.cos φ = -Real.cos (φ + Real.pi) := by rw [Real.cos_add_pi, neg_neg]
        have hnn : 0 ≤ Real.cos (φ + Real.pi) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], by linarith⟩
        linarith [hc1]
      · by_contra! hge
        have hcos_eq : Real.cos φ = -Real.cos (φ - Real.pi) := by rw [Real.cos_sub_pi, neg_neg]
        have hnn : 0 ≤ Real.cos (φ - Real.pi) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [hφ.2, Real.pi_pos]⟩
        linarith [hc1]
    have hdiff_half : θ₀ - Real.pi / 2 < φ := by
      by_contra! hle
      have hcos_eq : Real.cos (φ - θ₀) = -Real.cos (φ - θ₀ + Real.pi) := by
        rw [Real.cos_add_pi, neg_neg]
      have hnn : 0 ≤ Real.cos (φ - θ₀ + Real.pi) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ_half.1, hθpi], by linarith⟩
      linarith [hc2]
    exact ⟨hdiff_half, hφ_half.2⟩
  · exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1, hθ0], hmem.2⟩,
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1], by linarith [hmem.2, hθ0]⟩⟩

/-- Sign trichotomy for the rotated polar coordinates on `polarCoord.target`. -/
private lemma polar_sector_cases {u v θ₀ : ℝ} (hu : 0 < u) (hv : 0 < v) (hθ0 : 0 < θ₀)
    (hθpi : θ₀ < Real.pi) {q : ℝ × ℝ} (hq : q ∈ polarCoord.target) :
    (q.2 ∈ Ioo (θ₀ - Real.pi / 2) (Real.pi / 2) →
      0 < Real.sqrt u * q.1 * Real.cos q.2 ∧ 0 < Real.sqrt v * q.1 * Real.cos (q.2 - θ₀)) ∧
    (q.2 ∉ Ioo (θ₀ - Real.pi / 2) (Real.pi / 2) →
      Real.sqrt u * q.1 * Real.cos q.2 ≤ 0 ∨ Real.sqrt v * q.1 * Real.cos (q.2 - θ₀) ≤ 0) := by
  obtain ⟨hr, hφ⟩ := hq
  have hr_pos : 0 < q.1 := hr
  have hpos0 : 0 < Real.sqrt u * q.1 * Real.cos q.2 ↔ 0 < Real.cos q.2 :=
    mul_pos_iff_of_pos_left (mul_pos (Real.sqrt_pos.2 hu) hr_pos)
  have hpos1 : 0 < Real.sqrt v * q.1 * Real.cos (q.2 - θ₀) ↔ 0 < Real.cos (q.2 - θ₀) :=
    mul_pos_iff_of_pos_left (mul_pos (Real.sqrt_pos.2 hv) hr_pos)
  refine ⟨fun hmem => ?_, fun hnot => ?_⟩
  · obtain ⟨hc1, hc2⟩ := (cos_pos_and_cos_sub_pos_iff hθ0 hθpi hφ).2 hmem
    exact ⟨hpos0.2 hc1, hpos1.2 hc2⟩
  · by_cases hc1 : 0 < Real.cos q.2
    · right
      have hc2 : ¬ 0 < Real.cos (q.2 - θ₀) :=
        fun h => hnot ((cos_pos_and_cos_sub_pos_iff hθ0 hθpi hφ).1 ⟨hc1, h⟩)
      exact le_of_not_gt fun h => hc2 (hpos1.1 h)
    · exact Or.inl (le_of_not_gt fun h => hc1 (hpos0.1 h))

/-- Collinear Cholesky reduction at $c = s \sqrt{uv}$ with $s^2 = 1$ ($u > 0, v > 0$). -/
private lemma integral_chol_collinear {u v s : ℝ} (hu : 0 < u) (hv : 0 < v) (hs : s ^ 2 = 1)
    {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (hint : Integrable (fun t : ℝ => f (Real.sqrt u * t, s * Real.sqrt v * t)) (gaussianReal 0 1)) :
    (∫ x : EuclideanSpace ℝ (Fin 2), f (x 0, x 1)
      ∂(multivariateGaussian 0 (covMat2 u v (s * Real.sqrt (u * v))))) =
      ∫ t : ℝ, f (Real.sqrt u * t, s * Real.sqrt v * t) ∂(gaussianReal 0 1) := by
  have huv : 0 < u * v := mul_pos hu hv
  have hc : (s * Real.sqrt (u * v)) ^ 2 ≤ u * v := by
    rw [mul_pow, hs, one_mul, Real.sq_sqrt huv.le]
  have hmeas_vec : StronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) => f (x 0, x 1)) := by
    have hm0 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) => x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
    have hm1 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) => x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
    exact (hf.comp (hm0.prodMk hm1)).stronglyMeasurable
  rw [integral_multivariateGaussian_covMat2 hu.le hv.le hc hmeas_vec]
  have hmatch :
      (fun p : ℝ × ℝ =>
        f (((cholMat2 u v (s * Real.sqrt (u * v))).toEuclideanLin
          (WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p))) 0,
           ((cholMat2 u v (s * Real.sqrt (u * v))).toEuclideanLin
          (WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p))) 1)) =
      fun p : ℝ × ℝ => f (Real.sqrt u * p.1, s * Real.sqrt v * p.1) := by
    funext p
    obtain ⟨h0, h1⟩ := cholMat2_toEuclideanLin_apply u v (s * Real.sqrt (u * v)) p
    have hdiv_zero : v - (s * Real.sqrt (u * v)) ^ 2 / u = 0 := by
      rw [mul_pow, hs, one_mul, Real.sq_sqrt huv.le]; field_simp; ring
    have hcoeff : s * Real.sqrt (u * v) / Real.sqrt u = s * Real.sqrt v := by
      rw [mul_div_assoc, Real.sqrt_mul hu.le, mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hu).ne']
    rw [h0, h1, hdiv_zero, Real.sqrt_zero, zero_mul, add_zero, hcoeff]
  rw [hmatch, integral_prod _ (hint.comp_fst (gaussianReal 0 1))]
  simp

/-- Strict inequality $c^2 < uv$ whenever $c^2 \le uv$ and $c \ne \pm\sqrt{uv}$. -/
private lemma sq_lt_mul_of_ne_pm_sqrt {u v c : ℝ}
    (hc : c ^ 2 ≤ u * v) (hne1 : c ≠ Real.sqrt (u * v)) (hne2 : c ≠ -Real.sqrt (u * v)) :
    c ^ 2 < u * v := by
  refine lt_of_le_of_ne hc fun heq => ?_
  have habs : |c| = Real.sqrt (u * v) := by rw [← Real.sqrt_sq_eq_abs, heq]
  rcases (abs_eq (Real.sqrt_nonneg (u * v))).1 habs with h1 | h2
  · exact hne1 h1
  · exact hne2 h2

/-- For $u > 0$, $v > 0$, and $c^2 < uv$, the normalized covariance $c / \sqrt{uv}$ lies strictly
in $(-1, 1)$ and $\theta(u, v, c) \in (0, \pi)$. -/
private lemma div_sqrt_mul_mem_Ioo {u v c : ℝ} (hu : 0 < u) (hv : 0 < v) (hc : c ^ 2 < u * v) :
    (-1 < c / Real.sqrt (u * v) ∧ c / Real.sqrt (u * v) < 1) ∧
      0 < arcCosineAngle u v c ∧ arcCosineAngle u v c < Real.pi := by
  have huv : 0 < u * v := mul_pos hu hv
  have hsqrt_uv : 0 < Real.sqrt (u * v) := Real.sqrt_pos.2 huv
  have hrho_abs : |c / Real.sqrt (u * v)| < 1 := by
    rw [abs_div, abs_of_pos hsqrt_uv, div_lt_one hsqrt_uv]
    exact abs_lt_of_sq_lt_sq (by rwa [Real.sq_sqrt huv.le]) hsqrt_uv.le
  have hrho_ioo := abs_lt.1 hrho_abs
  exact ⟨hrho_ioo, Real.arccos_pos.2 hrho_ioo.2, Real.arccos_lt_pi.2 hrho_ioo.1⟩

/-- Polar-coordinate reduction for bivariate centered Gaussian expectations with $u > 0$,
$v > 0$, and $c^2 < uv$. -/
private lemma integral_polar_bivariateGaussian {u v c C : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hc : c ^ 2 < u * v) {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    (hf_bd : ∀ x y, |f (x, y)| ≤ C * (1 + x ^ 2 + y ^ 2)) :
    (∫ x : EuclideanSpace ℝ (Fin 2), f (x 0, x 1) ∂(multivariateGaussian 0 (covMat2 u v c))) =
      ∫ q : ℝ × ℝ in polarCoord.target,
        q.1 • (((2 * Real.pi)⁻¹ * Real.exp (-q.1 ^ 2 / 2)) *
          f (Real.sqrt u * q.1 * Real.cos q.2,
             Real.sqrt v * q.1 * Real.cos (q.2 - arcCosineAngle u v c))) := by
  have huv : 0 < u * v := mul_pos hu hv
  let θ₀ : ℝ := arcCosineAngle u v c
  obtain ⟨hrho_ioo, _, _⟩ := div_sqrt_mul_mem_Ioo hu hv hc
  have hcos_θ₀ : Real.cos θ₀ = c / Real.sqrt (u * v) :=
    Real.cos_arccos hrho_ioo.1.le hrho_ioo.2.le
  have hsin_θ₀ : Real.sin θ₀ = Real.sqrt (v - c ^ 2 / u) / Real.sqrt v := by
    dsimp only [θ₀]
    rw [arcCosineAngle_def, Real.sin_arccos, div_pow, Real.sq_sqrt huv.le]
    have hdiv_u : c ^ 2 / u ≤ v := (div_le_iff₀ hu).2 (by linarith)
    have hrew : 1 - c ^ 2 / (u * v) = (v - c ^ 2 / u) / v := by field_simp
    rw [hrew, Real.sqrt_div (sub_nonneg.2 hdiv_u)]
  have hmeas_vec : StronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) => f (x 0, x 1)) := by
    have hm0 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) => x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
    have hm1 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) => x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
    exact (hf_meas.comp (hm0.prodMk hm1)).stronglyMeasurable
  rw [integral_multivariateGaussian_covMat2 hu.le hv.le hc.le hmeas_vec]
  let a : ℝ := Real.sqrt u
  let b : ℝ := c / Real.sqrt u
  let d : ℝ := Real.sqrt (v - c ^ 2 / u)
  let F : ℝ × ℝ → ℝ := fun p =>
    f (((cholMat2 u v c).toEuclideanLin (WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p))) 0,
       ((cholMat2 u v c).toEuclideanLin (WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p))) 1)
  have hF_eq : F = fun p : ℝ × ℝ => f (a * p.1, b * p.1 + d * p.2) := by
    funext p
    obtain ⟨h0, h1⟩ := cholMat2_toEuclideanLin_apply u v c p
    dsimp only [F, a, b, d]
    rw [h0, h1]
  have hF_int : Integrable F ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    let γ : Measure ℝ := gaussianReal 0 1
    have hsq0 : Integrable (fun t : ℝ => t ^ 2) γ :=
      ((memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).integrable_norm_pow
        two_ne_zero).congr (ae_of_all _ fun t => by simp [Real.norm_eq_abs, sq_abs])
    let K : ℝ := |C| * (1 + 2 * (a ^ 2 + b ^ 2 + d ^ 2))
    have hdom_int : Integrable (fun p : ℝ × ℝ => K * (1 + p.1 ^ 2 + p.2 ^ 2)) (γ.prod γ) :=
      (((integrable_const (1 : ℝ)).add (hsq0.comp_fst γ)).add (hsq0.comp_snd γ)).const_mul K
    have hm_lin : Measurable (fun p : ℝ × ℝ => (a * p.1, b * p.1 + d * p.2)) :=
      ((continuous_const.mul continuous_fst).prodMk
        ((continuous_const.mul continuous_fst).add
          (continuous_const.mul continuous_snd))).measurable
    rw [hF_eq]
    refine hdom_int.mono' (hf_meas.comp hm_lin).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs]
    refine (hf_bd _ _).trans ?_
    have hquad : 1 + (a * p.1) ^ 2 + (b * p.1 + d * p.2) ^ 2 ≤
        (1 + 2 * (a ^ 2 + b ^ 2 + d ^ 2)) * (1 + p.1 ^ 2 + p.2 ^ 2) := by
      have hcomb : (a * p.1) ^ 2 + (b * p.1 + d * p.2) ^ 2 ≤
          2 * (a ^ 2 + b ^ 2 + d ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by
        nlinarith [sq_nonneg (b * p.1 - d * p.2), sq_nonneg a, sq_nonneg b, sq_nonneg d,
          sq_nonneg p.1, sq_nonneg p.2]
      nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    calc
      C * (1 + (a * p.1) ^ 2 + (b * p.1 + d * p.2) ^ 2) ≤
          |C| * (1 + (a * p.1) ^ 2 + (b * p.1 + d * p.2) ^ 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * ((1 + 2 * (a ^ 2 + b ^ 2 + d ^ 2)) * (1 + p.1 ^ 2 + p.2 ^ 2)) :=
        mul_le_mul_of_nonneg_left hquad (abs_nonneg C)
      _ = K * (1 + p.1 ^ 2 + p.2 ^ 2) := by dsimp only [K]; ring
  rw [integral_prod_gaussianReal_eq_volume hF_int, ← integral_comp_polarCoord_symm]
  refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun q _ => ?_
  have hnorm : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
    calc
      (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 =
          q.1 ^ 2 * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) := by ring
      _ = q.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  obtain ⟨h0, h1⟩ := cholMat2_toEuclideanLin_apply u v c (polarCoord.symm q)
  have hx0 : ((cholMat2 u v c).toEuclideanLin
      (WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm (polarCoord.symm q)))) 0 =
      Real.sqrt u * q.1 * Real.cos q.2 := by
    rw [h0]; simp only [polarCoord_symm_apply]; ring
  have hx1 : ((cholMat2 u v c).toEuclideanLin
      (WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm (polarCoord.symm q)))) 1 =
      Real.sqrt v * q.1 * Real.cos (q.2 - θ₀) := by
    rw [h1]; simp only [polarCoord_symm_apply]
    have hcoeff1 : c / Real.sqrt u = Real.sqrt v * Real.cos θ₀ := by
      rw [hcos_θ₀, Real.sqrt_mul hu.le]
      have hsu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.2 hu).ne'
      have hsv : Real.sqrt v ≠ 0 := (Real.sqrt_pos.2 hv).ne'
      field_simp
    have hcoeff2 : Real.sqrt (v - c ^ 2 / u) = Real.sqrt v * Real.sin θ₀ := by
      rw [hsin_θ₀]; exact (mul_div_cancel₀ _ (Real.sqrt_pos.2 hv).ne').symm
    rw [hcoeff1, hcoeff2, Real.cos_sub]; ring
  dsimp only [F]; rw [hx0, hx1]; simp only [polarCoord_symm_apply, hnorm]; dsimp only [θ₀]

/-- **Cho--Saul Heaviside step activation kernel identity (order $0$ arc-cosine kernel).**
For $u > 0$, $v > 0$, and $c^2 \le uv$,
$$\mathbb{E}[\mathbf{1}_{(0, \infty)}(X_0)\,\mathbf{1}_{(0, \infty)}(X_1)]
  = \frac{\pi - \theta(u, v, c)}{2\pi}.$$ -/
theorem integral_indicator_pos_mul_indicator_pos_multivariateGaussian {u v c : ℝ} (hu : 0 < u)
    (hv : 0 < v) (hc : c ^ 2 ≤ u * v) :
    (∫ x : EuclideanSpace ℝ (Fin 2),
      (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) (x 0) *
        (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) (x 1)
      ∂(multivariateGaussian 0 (covMat2 u v c))) =
      reluDerivActivationKernel u v c := by
  let ind : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ)
  have hind_meas : Measurable ind := measurable_const.indicator measurableSet_Ioi
  have hind_bd (t : ℝ) : |ind t| ≤ 1 := by
    dsimp only [ind]; by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [ht]
  have hf_pair : Measurable (fun q : ℝ × ℝ => ind q.1 * ind q.2) :=
    (hind_meas.comp measurable_fst).mul (hind_meas.comp measurable_snd)
  rcases eq_or_ne c (Real.sqrt (u * v)) with rfl | hne_pos
  · rw [reluDerivActivationKernel_sqrt_mul hu hv]
    have hint1 : Integrable (fun t : ℝ => ind (Real.sqrt u * t) * ind (1 * Real.sqrt v * t))
        (gaussianReal 0 1) :=
      Integrable.of_bound ((hind_meas.comp (by fun_prop)).mul
        (hind_meas.comp (by fun_prop))).aestronglyMeasurable 1 (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hind_bd _) (hind_bd _) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1))
    have hc1 : covMat2 u v (Real.sqrt (u * v)) = covMat2 u v (1 * Real.sqrt (u * v)) := by
      rw [one_mul]
    change (∫ x : EuclideanSpace ℝ (Fin 2), (fun q : ℝ × ℝ => ind q.1 * ind q.2) (x 0, x 1)
      ∂(multivariateGaussian 0 (covMat2 u v (Real.sqrt (u * v))))) = 1 / 2
    rw [hc1, integral_chol_collinear hu hv (one_pow 2) hf_pair hint1]
    have heq : (fun t : ℝ => ind (Real.sqrt u * t) * ind (1 * Real.sqrt v * t)) = ind := by
      funext t; dsimp only [ind]; rw [one_mul]
      by_cases ht : 0 < t
      · simp [mem_Ioi.2 ht, mem_Ioi.2 (mul_pos (Real.sqrt_pos.2 hu) ht),
          mem_Ioi.2 (mul_pos (Real.sqrt_pos.2 hv) ht)]
      · simp [not_lt.2 (le_of_not_gt ht),
          not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg u) (not_lt.1 ht))]
    rw [heq, integral_indicator measurableSet_Ioi]
    simp only [Pi.one_apply, integral_const, MeasurableSet.univ, measureReal_restrict_apply,
      univ_inter, smul_eq_mul, mul_one]
    have hmass := TauCeti.Probability.measureReal_Ioi_gaussianReal 0 one_ne_zero 0
    simp only [sub_self, zero_div, TauCeti.Real.erfc_zero] at hmass
    linarith
  rcases eq_or_ne c (-Real.sqrt (u * v)) with rfl | hne_neg
  · rw [reluDerivActivationKernel_neg_sqrt_mul hu hv]
    have hzero : (fun t : ℝ => ind (Real.sqrt u * t) * ind ((-1) * Real.sqrt v * t)) =
        fun _ => 0 := by
      funext t; dsimp only [ind]
      rcases le_or_gt t 0 with ht | ht
      · simp [not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg u) ht)]
      · rw [Set.indicator_of_notMem (a := (-1) * Real.sqrt v * t)
          (not_lt.2 (by nlinarith [Real.sqrt_pos.2 hv])) (1 : ℝ → ℝ), mul_zero]
    have hint1 : Integrable (fun t : ℝ => ind (Real.sqrt u * t) * ind ((-1) * Real.sqrt v * t))
        (gaussianReal 0 1) := by rw [hzero]; exact integrable_zero _ _ _
    have hc1 : covMat2 u v (-Real.sqrt (u * v)) = covMat2 u v ((-1) * Real.sqrt (u * v)) := by
      ring_nf
    change (∫ x : EuclideanSpace ℝ (Fin 2), (fun q : ℝ × ℝ => ind q.1 * ind q.2) (x 0, x 1)
      ∂(multivariateGaussian 0 (covMat2 u v (-Real.sqrt (u * v))))) = 0
    rw [hc1, integral_chol_collinear hu hv (by norm_num) hf_pair hint1, hzero]; simp
  have hc_lt := sq_lt_mul_of_ne_pm_sqrt hc hne_pos hne_neg
  let θ₀ : ℝ := arcCosineAngle u v c
  obtain ⟨_, (hθ0_pos : 0 < θ₀), (hθ0_lt_pi : θ₀ < Real.pi)⟩ := div_sqrt_mul_mem_Ioo hu hv hc_lt
  rw [integral_polar_bivariateGaussian hu hv hc_lt hf_pair
    (fun x y => by
      rw [abs_mul]
      have h1 : |ind x| * |ind y| ≤ 1 * 1 :=
        mul_le_mul (hind_bd x) (hind_bd y) (abs_nonneg _) zero_le_one
      nlinarith [sq_nonneg x, sq_nonneg y])]
  let S : Set ℝ := Ioo (θ₀ - Real.pi / 2) (Real.pi / 2)
  have hS_sub : S ⊆ Ioo (-Real.pi) Real.pi := fun φ hφ =>
    ⟨by linarith [hφ.1, hθ0_pos, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩
  have hpolar_eq :
      EqOn
        (fun q : ℝ × ℝ =>
          q.1 • (((2 * Real.pi)⁻¹ * Real.exp (-q.1 ^ 2 / 2)) *
            (ind (Real.sqrt u * q.1 * Real.cos q.2) *
              ind (Real.sqrt v * q.1 * Real.cos (q.2 - θ₀)))))
        (fun q : ℝ × ℝ =>
          (fun r : ℝ => r * Real.exp (-r ^ 2 / 2)) q.1 *
            (fun φ : ℝ => (2 * Real.pi)⁻¹ * S.indicator (1 : ℝ → ℝ) φ) q.2)
        polarCoord.target := by
    intro q hq; dsimp only
    have hind_eq : ind (Real.sqrt u * q.1 * Real.cos q.2) *
        ind (Real.sqrt v * q.1 * Real.cos (q.2 - θ₀)) = S.indicator (1 : ℝ → ℝ) q.2 := by
      dsimp only [ind]
      by_cases hmem : q.2 ∈ S
      · obtain ⟨h0, h1⟩ := (polar_sector_cases hu hv hθ0_pos hθ0_lt_pi hq).1 hmem
        simp [hmem, mem_Ioi.2 h0, mem_Ioi.2 h1]
      · rcases (polar_sector_cases hu hv hθ0_pos hθ0_lt_pi hq).2 hmem with h0 | h1
        · simp [hmem, not_lt.2 h0]
        · have hz : (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ)
              (Real.sqrt v * q.1 * Real.cos (q.2 - θ₀)) = 0 :=
            Set.indicator_of_notMem (not_lt.2 h1) (1 : ℝ → ℝ)
          rw [Set.indicator_of_notMem hmem, hz, mul_zero]
    rw [hind_eq, smul_eq_mul]; ring
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hpolar_eq, polarCoord_target,
    Measure.volume_eq_prod,
    setIntegral_prod_mul (fun r : ℝ => r * Real.exp (-r ^ 2 / 2))
      (fun φ : ℝ => (2 * Real.pi)⁻¹ * S.indicator (1 : ℝ → ℝ) φ),
    integral_Ioi_mul_exp_neg_half_sq, one_mul,
    integral_const_mul, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 hS_sub]
  simp only [Pi.one_apply, integral_const, MeasurableSet.univ, measureReal_restrict_apply,
    univ_inter, smul_eq_mul, mul_one]
  rw [Real.volume_real_Ioo_of_le (by linarith [hθ0_lt_pi]), reluDerivActivationKernel_def]
  dsimp only [θ₀]; ring

/-- Second moment of the positive part $\max(0, Z)$ under the standard normal law. -/
private lemma integral_relu_sq_gaussianReal :
    (∫ t : ℝ, max 0 t ^ 2 ∂(gaussianReal 0 1)) = 1 / 2 := by
  have hint_sq : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).integrable_norm_pow
      two_ne_zero).congr (ae_of_all _ fun t => by simp [Real.norm_eq_abs, sq_abs])
  have hint_relu : Integrable (fun t : ℝ => max 0 t ^ 2) (gaussianReal 0 1) := by
    refine hint_sq.mono' (by fun_prop) (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rcases le_or_gt t 0 with ht | ht
    · simp [max_eq_left ht, sq_nonneg t]
    · simp [max_eq_right ht.le]
  have hneg_eq : (∫ t : ℝ, max 0 (-t) ^ 2 ∂(gaussianReal 0 1)) =
      ∫ t : ℝ, max 0 t ^ 2 ∂(gaussianReal 0 1) := by
    have hmap : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
      simp
    conv_rhs => rw [← hmap]
    exact (integral_map measurable_neg.aemeasurable
      ((continuous_const.max continuous_id).pow 2).aestronglyMeasurable).symm
  have hneg_int : Integrable (fun t : ℝ => max 0 (-t) ^ 2) (gaussianReal 0 1) := by
    refine hint_sq.mono' (by fun_prop) (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rcases le_or_gt (-t) 0 with ht | ht
    · simp [max_eq_left ht, sq_nonneg t]
    · rw [max_eq_right ht.le, neg_sq]
  have hsum : (∫ t : ℝ, (max 0 t ^ 2 + max 0 (-t) ^ 2) ∂(gaussianReal 0 1)) =
      ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 1) := by
    congr 1 with t
    rcases le_or_gt t 0 with ht | ht
    · rw [max_eq_left ht, max_eq_right (neg_nonneg.2 ht), neg_sq, zero_pow two_ne_zero, zero_add]
    · rw [max_eq_right ht.le, max_eq_left (neg_nonpos.2 ht.le), zero_pow two_ne_zero, add_zero]
  rw [integral_add hint_relu hneg_int, hneg_eq, TauCeti.Probability.integral_sq_gaussianReal]
    at hsum
  simp only [NNReal.coe_one, zero_pow two_ne_zero, add_zero] at hsum
  linarith

/-- **Cho--Saul $\mathrm{ReLU}$ activation kernel identity (order $1$ arc-cosine kernel).**
For $u > 0$, $v > 0$, and $c^2 \le uv$,
$$\mathbb{E}[\max(0, X_0)\,\max(0, X_1)]
  = \frac{\sqrt{uv}}{2\pi}\bigl(\sin\theta + (\pi - \theta)\cos\theta\bigr),
  \qquad \theta = \theta(u, v, c).$$ -/
theorem integral_relu_mul_relu_multivariateGaussian {u v c : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hc : c ^ 2 ≤ u * v) :
    (∫ x : EuclideanSpace ℝ (Fin 2),
      max 0 (x 0) * max 0 (x 1)
      ∂(multivariateGaussian 0 (covMat2 u v c))) =
      reluActivationKernel u v c := by
  have huv : 0 < u * v := mul_pos hu hv
  have hsqrt_uv : 0 < Real.sqrt (u * v) := Real.sqrt_pos.2 huv
  have hf_pair : Measurable (fun q : ℝ × ℝ => max 0 q.1 * max 0 q.2) := by fun_prop
  have hint_sq : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).integrable_norm_pow
      two_ne_zero).congr (ae_of_all _ fun t => by simp [Real.norm_eq_abs, sq_abs])
  rcases eq_or_ne c (Real.sqrt (u * v)) with rfl | hne_pos
  · rw [reluActivationKernel_sqrt_mul hu hv]
    have hmatch :
        (fun t : ℝ => max 0 (Real.sqrt u * t) * max 0 (1 * Real.sqrt v * t)) =
          fun t : ℝ => Real.sqrt (u * v) * max 0 t ^ 2 := by
      funext t; rw [one_mul]
      rcases le_or_gt t 0 with ht | ht
      · simp [max_eq_left ht, max_eq_left (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg u) ht)]
      · rw [max_eq_right ht.le, max_eq_right (mul_nonneg (Real.sqrt_nonneg u) ht.le),
          max_eq_right (mul_nonneg (Real.sqrt_nonneg v) ht.le), Real.sqrt_mul hu.le]
        ring
    have hint1 : Integrable (fun t : ℝ => max 0 (Real.sqrt u * t) * max 0 (1 * Real.sqrt v * t))
        (gaussianReal 0 1) := by
      rw [hmatch]
      refine (hint_sq.const_mul (Real.sqrt (u * v))).mono' (by fun_prop) (ae_of_all _ fun t => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsqrt_uv.le, abs_of_nonneg (sq_nonneg _)]
      rcases le_or_gt t 0 with ht | ht
      · simp [max_eq_left ht, mul_nonneg hsqrt_uv.le (sq_nonneg t)]
      · simp [max_eq_right ht.le]
    have hc1 : covMat2 u v (Real.sqrt (u * v)) = covMat2 u v (1 * Real.sqrt (u * v)) := by
      rw [one_mul]
    change (∫ x : EuclideanSpace ℝ (Fin 2),
      (fun q : ℝ × ℝ => max 0 q.1 * max 0 q.2) (x 0, x 1)
      ∂(multivariateGaussian 0 (covMat2 u v (Real.sqrt (u * v))))) = Real.sqrt (u * v) / 2
    rw [hc1, integral_chol_collinear hu hv (one_pow 2) hf_pair hint1,
      hmatch, integral_const_mul, integral_relu_sq_gaussianReal]; ring
  rcases eq_or_ne c (-Real.sqrt (u * v)) with rfl | hne_neg
  · rw [reluActivationKernel_neg_sqrt_mul hu hv]
    have hzero :
        (fun t : ℝ => max 0 (Real.sqrt u * t) * max 0 ((-1) * Real.sqrt v * t)) = fun _ => 0 := by
      funext t; rcases le_or_gt t 0 with ht | ht
      · simp [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg u) ht)]
      · rw [max_eq_left (by nlinarith [Real.sqrt_pos.2 hv] : (-1) * Real.sqrt v * t ≤ 0), mul_zero]
    have hint1 : Integrable (fun t : ℝ => max 0 (Real.sqrt u * t) * max 0 ((-1) * Real.sqrt v * t))
        (gaussianReal 0 1) := by rw [hzero]; exact integrable_zero _ _ _
    have hc1 : covMat2 u v (-Real.sqrt (u * v)) = covMat2 u v ((-1) * Real.sqrt (u * v)) := by
      ring_nf
    change (∫ x : EuclideanSpace ℝ (Fin 2),
      (fun q : ℝ × ℝ => max 0 q.1 * max 0 q.2) (x 0, x 1)
      ∂(multivariateGaussian 0 (covMat2 u v (-Real.sqrt (u * v))))) = 0
    rw [hc1, integral_chol_collinear hu hv (by norm_num) hf_pair hint1, hzero]; simp
  have hc_lt := sq_lt_mul_of_ne_pm_sqrt hc hne_pos hne_neg
  let θ₀ : ℝ := arcCosineAngle u v c
  obtain ⟨_, (hθ0_pos : 0 < θ₀), (hθ0_lt_pi : θ₀ < Real.pi)⟩ := div_sqrt_mul_mem_Ioo hu hv hc_lt
  rw [integral_polar_bivariateGaussian hu hv hc_lt hf_pair
    (fun x y => by
      rw [abs_mul, abs_of_nonneg (le_max_left 0 x), abs_of_nonneg (le_max_left 0 y)]
      have hx : max 0 x ≤ |x| := max_le (abs_nonneg x) (le_abs_self x)
      have hy : max 0 y ≤ |y| := max_le (abs_nonneg y) (le_abs_self y)
      calc
        max 0 x * max 0 y ≤ |x| * |y| := mul_le_mul hx hy (le_max_left 0 y) (abs_nonneg x)
        _ ≤ 1 * (1 + x ^ 2 + y ^ 2) := by
          nlinarith [sq_abs x, sq_abs y, sq_nonneg (|x| - |y|)])]
  let S : Set ℝ := Ioo (θ₀ - Real.pi / 2) (Real.pi / 2)
  have hS_sub : S ⊆ Ioo (-Real.pi) Real.pi := fun φ hφ =>
    ⟨by linarith [hφ.1, hθ0_pos, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩
  have hpolar_eq :
      EqOn
        (fun q : ℝ × ℝ =>
          q.1 • (((2 * Real.pi)⁻¹ * Real.exp (-q.1 ^ 2 / 2)) *
            (max 0 (Real.sqrt u * q.1 * Real.cos q.2) *
              max 0 (Real.sqrt v * q.1 * Real.cos (q.2 - θ₀)))))
        (fun q : ℝ × ℝ =>
          (fun r : ℝ => r ^ 3 * Real.exp (-r ^ 2 / 2)) q.1 *
            (fun φ : ℝ => Real.sqrt (u * v) / (2 * Real.pi) *
              S.indicator (fun φ => Real.cos φ * Real.cos (φ - θ₀)) φ) q.2)
        polarCoord.target := by
    intro q hq; dsimp only
    by_cases hmem : q.2 ∈ S
    · obtain ⟨h0, h1⟩ := (polar_sector_cases hu hv hθ0_pos hθ0_lt_pi hq).1 hmem
      rw [max_eq_right h0.le, max_eq_right h1.le, Set.indicator_of_mem hmem, smul_eq_mul,
        Real.sqrt_mul hu.le]
      ring
    · rw [Set.indicator_of_notMem hmem, mul_zero, mul_zero]
      rcases (polar_sector_cases hu hv hθ0_pos hθ0_lt_pi hq).2 hmem with h0 | h1
      · rw [max_eq_left h0, zero_mul, mul_zero, smul_zero]
      · rw [max_eq_left h1, mul_zero, mul_zero, smul_zero]
  have hang_int :
      (∫ φ : ℝ in S, Real.cos φ * Real.cos (φ - θ₀)) =
        (Real.sin θ₀ + (Real.pi - θ₀) * Real.cos θ₀) / 2 := by
    have hab : θ₀ - Real.pi / 2 ≤ Real.pi / 2 := by linarith [hθ0_lt_pi]
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab]
    let H : ℝ → ℝ := fun φ => Real.sin (2 * φ - θ₀) / 4 + φ * Real.cos θ₀ / 2
    have hH_deriv (φ : ℝ) (_ : φ ∈ uIcc (θ₀ - Real.pi / 2) (Real.pi / 2)) :
        HasDerivAt H (Real.cos φ * Real.cos (φ - θ₀)) φ := by
      have ha : HasDerivAt (fun x : ℝ => 2 * x - θ₀) 2 φ := by
        simpa using ((hasDerivAt_id φ).const_mul (2 : ℝ)).sub_const θ₀
      have h1 : HasDerivAt (fun x => Real.sin (2 * x - θ₀) / 4) (Real.cos (2 * φ - θ₀) / 2) φ :=
        (ha.sin.div_const 4).congr_deriv (by ring)
      have h2 : HasDerivAt (fun x => x * Real.cos θ₀ / 2) (Real.cos θ₀ / 2) φ := by
        simpa using ((hasDerivAt_id φ).mul_const (Real.cos θ₀)).div_const 2
      refine (h1.add h2).congr_deriv ?_
      have h1' : Real.cos (2 * φ - θ₀) =
          Real.cos φ * Real.cos (φ - θ₀) - Real.sin φ * Real.sin (φ - θ₀) := by
        rw [show 2 * φ - θ₀ = φ + (φ - θ₀) by ring, Real.cos_add]
      have h2' : Real.cos θ₀ =
          Real.cos φ * Real.cos (φ - θ₀) + Real.sin φ * Real.sin (φ - θ₀) := by
        conv_lhs => rw [show θ₀ = φ - (φ - θ₀) by ring, Real.cos_sub]
      linarith [h1', h2']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv
      ((Real.continuous_cos.mul
        (Real.continuous_cos.comp (continuous_id.sub continuous_const))).intervalIntegrable _ _)]
    dsimp only [H]
    rw [show 2 * (Real.pi / 2) - θ₀ = Real.pi - θ₀ by ring, Real.sin_pi_sub,
      show 2 * (θ₀ - Real.pi / 2) - θ₀ = -(Real.pi - θ₀) by ring, Real.sin_neg,
      Real.sin_pi_sub]
    ring
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hpolar_eq, polarCoord_target,
    Measure.volume_eq_prod,
    setIntegral_prod_mul (fun r : ℝ => r ^ 3 * Real.exp (-r ^ 2 / 2))
      (fun φ : ℝ => Real.sqrt (u * v) / (2 * Real.pi) *
        S.indicator (fun φ => Real.cos φ * Real.cos (φ - θ₀)) φ),
    integral_Ioi_pow_three_mul_exp_neg_half_sq, integral_const_mul,
    integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.2 hS_sub, hang_int, reluActivationKernel_def]
  dsimp only [θ₀]; ring

/-- `reluActivationKernel` is nonnegative whenever $u \ge 0$, $v \ge 0$, and $c^2 \le uv$. -/
theorem reluActivationKernel_nonneg {u v c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc : c ^ 2 ≤ u * v) : 0 ≤ reluActivationKernel u v c := by
  rcases hu.eq_or_lt with rfl | hupos
  · simp [reluActivationKernel_def]
  · rcases hv.eq_or_lt with rfl | hvpos
    · simp [reluActivationKernel_def]
    · rw [← integral_relu_mul_relu_multivariateGaussian hupos hvpos hc]
      exact integral_nonneg fun x => mul_nonneg (le_max_left 0 _) (le_max_left 0 _)

end GaussianExpectations

end PaperLib.ProbabilityTheory
