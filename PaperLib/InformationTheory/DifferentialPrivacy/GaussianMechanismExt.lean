module

public import PaperLib.InformationTheory.DifferentialPrivacy.ProbabilisticDP
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# The Multivariate Gaussian Mechanism, Half-Space Bad Regions, and Analytical Calibration

This module develops the measure-theoretic differential privacy analysis of the shifted isotropic
multivariate Gaussian mechanism $\mathcal{N}(\mu, \sigma^2 I_I)$ on `EuclideanSpace ℝ I` under
standard Lean axioms, following the classical tail analysis of Dwork and Roth (2014) and the exact
analytical calibration of Balle and Wang (2018):

1. **Shifted isotropic multivariate Gaussian law and density**: `isotropicGaussian μ σ` as
   `multivariateGaussian μ ((σ ^ 2) • 1)`, covariance and mean simplifications, explicit Lebesgue
   density `isotropicGaussianPDFReal μ σ`, agreement with
   `TauCeti.Probability.multivariateGaussianPDFReal` for $\sigma > 0$, `withDensity`
   representation, and mutual absolute continuity with Lebesgue `volume`.
2. **Affine log-likelihood ratio and half-space bad regions**: exact inner-product polarization of
   $\ln(p_{\mu_1, \sigma}(v) / p_{\mu_2, \sigma}(v))$, measurable half-space decomposition of
   `gaussianBadRegion` into `gaussianUpperHalfSpace` and `gaussianLowerHalfSpace`, and
   `volume`-almost-everywhere identification with `minimalBadRegion`.
3. **Exact Gaussian bad-region probabilities and analytical slack**: closed-form univariate normal
   CDF formulas via orthogonal inner-product pushforwards (`gaussianBadRegionProb`), and
   Neyman--Pearson optimality of `gaussianAnalyticalSlack` characterizing
   `IsApproxIndistinguishable` on `isotropicGaussian`.
4. **Classical Dwork--Roth calibration and sharpness**: elementary normal tail bound
   $\Phi(-x) \le \frac{1}{2} e^{-x^2 / 2}$ for $x \ge 0$, symmetric $(\varepsilon, \delta)$
   probabilistic and approximate indistinguishability under
   $\sigma \ge \frac{\Delta}{\varepsilon}\sqrt{2\ln(5 / (4\delta))}$ for $\varepsilon, \delta \in
   (0, 1)$, dataset-level `HasL2Sensitivity` and `isDifferentiallyPrivate_isotropicGaussian`, and
   sharpness counterexamples on `Fin 2 → Bool` into `EuclideanSpace ℝ (Fin 1)`.

## Main declarations

- `InformationTheory.isotropicGaussian`, `InformationTheory.isotropicGaussianPDFReal`,
  `InformationTheory.isotropicGaussian_eq_withDensity`,
  `InformationTheory.volume_absolutelyContinuous_isotropicGaussian`
- `InformationTheory.log_div_isotropicGaussianPDFReal_eq_inner`,
  `InformationTheory.gaussianBadRegion`, `InformationTheory.gaussianUpperHalfSpace`,
  `InformationTheory.gaussianLowerHalfSpace`,
  `InformationTheory.isProbabilisticBadRegion_gaussianBadRegion`,
  `InformationTheory.minimalBadRegion_ae_eq_gaussianBadRegion`
- `InformationTheory.gaussianBadRegionProb`, `InformationTheory.measureReal_gaussianBadRegion`,
  `InformationTheory.gaussianAnalyticalSlack`,
  `InformationTheory.measureReal_isotropicGaussian_sub_exp_mul_le`,
  `InformationTheory.isApproxIndistinguishable_isotropicGaussian_iff`
- `InformationTheory.cdf_gaussianReal_zero_one_neg_le_half_exp`,
  `InformationTheory.isProbIndistinguishable_isotropicGaussian_of_dwork_roth`,
  `InformationTheory.HasL2Sensitivity`,
  `InformationTheory.isDifferentiallyPrivate_isotropicGaussian`,
  `InformationTheory.boolCountQuery`,
  `InformationTheory.not_isDifferentiallyPrivate_boolCountQuery_zero`,
  `InformationTheory.not_isDifferentiallyPrivate_boolCountQuery_small_sigma`

## References

* Jan Reiter Sørensen, Heidi Søgaard Christensen, Rasmus Rask Kragh Jørgensen, Martin Bøgsted,
  *Bounds on the Posterior-to-Prior Ratios for Inclusion Belief under Bounded Differential
  Privacy*, arXiv:2608.30473 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace InformationTheory

/-! ### Shifted isotropic multivariate Gaussian law and density -/

section MatrixPosDef

variable {I : Type*} [DecidableEq I]

private lemma posSemidef_smul_one_sq (σ : ℝ) :
    ((σ ^ 2) • (1 : Matrix I I ℝ)).PosSemidef :=
  Matrix.PosSemidef.one.smul (sq_nonneg σ)

/-- For $\sigma > 0$, the isotropic covariance matrix $\sigma^2 \cdot 1$ is positive definite. -/
theorem posDef_smul_one_sq {σ : ℝ} (hσ : 0 < σ) :
    ((σ ^ 2) • (1 : Matrix I I ℝ)).PosDef :=
  Matrix.PosDef.one.smul (sq_pos_of_pos hσ)

end MatrixPosDef

section IsotropicLaw

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Shifted isotropic multivariate Gaussian distribution $\mathcal{N}(\mu, \sigma^2 I_I)$ on
`EuclideanSpace ℝ I` with mean vector $\mu$ and covariance matrix $\sigma^2 \cdot 1$. -/
noncomputable def isotropicGaussian (μ : EuclideanSpace ℝ I) (σ : ℝ) :
    Measure (EuclideanSpace ℝ I) :=
  multivariateGaussian μ ((σ ^ 2) • (1 : Matrix I I ℝ))

/-- Unfolding formula for `InformationTheory.isotropicGaussian`. -/
theorem isotropicGaussian_def (μ : EuclideanSpace ℝ I) (σ : ℝ) :
    isotropicGaussian μ σ = multivariateGaussian μ ((σ ^ 2) • (1 : Matrix I I ℝ)) := by rfl

/-- Every `isotropicGaussian μ σ` is a Gaussian measure. -/
instance instIsGaussianIsotropicGaussian (μ : EuclideanSpace ℝ I) (σ : ℝ) :
    IsGaussian (isotropicGaussian μ σ) := by
  rw [isotropicGaussian_def]
  infer_instance

/-- Every `isotropicGaussian μ σ` is a probability measure. -/
instance instIsProbabilityMeasureIsotropicGaussian (μ : EuclideanSpace ℝ I) (σ : ℝ) :
    IsProbabilityMeasure (isotropicGaussian μ σ) := by
  rw [isotropicGaussian_def]
  infer_instance

/-- The covariance bilinear form of `isotropicGaussian μ σ` is $\sigma^2 \langle x, y \rangle$. -/
@[simp] theorem isotropicGaussian_apply_cov (μ : EuclideanSpace ℝ I) (σ : ℝ)
    (x y : EuclideanSpace ℝ I) :
    covarianceBilin (isotropicGaussian μ σ) x y = σ ^ 2 * ⟪x, y⟫ := by
  rw [isotropicGaussian_def, covarianceBilin_multivariateGaussian (posSemidef_smul_one_sq σ)]
  simp [Matrix.smul_mulVec, dotProduct_smul, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm]

/-- The mean of `isotropicGaussian μ σ` is $\mu$. -/
@[simp] theorem integral_id_isotropicGaussian (μ : EuclideanSpace ℝ I) (σ : ℝ) :
    ∫ x, x ∂(isotropicGaussian μ σ) = μ := by
  rw [isotropicGaussian_def, integral_id_multivariateGaussian]

/-- At mean $0$ and unit scale $\sigma = 1$, `isotropicGaussian` reduces to `stdGaussian`. -/
theorem isotropicGaussian_zero_one :
    isotropicGaussian (0 : EuclideanSpace ℝ I) 1 = stdGaussian (EuclideanSpace ℝ I) := by
  rw [isotropicGaussian_def, one_pow, one_smul, multivariateGaussian_zero_one]

end IsotropicLaw

section IsotropicDensity

variable {I : Type*} [Fintype I]

/-- Explicit real Lebesgue density of the shifted isotropic multivariate Gaussian law on
`EuclideanSpace ℝ I`:
$p_{\mu, \sigma}(v) = (2\pi\sigma^2)^{-|I| / 2} \exp(-\|v - \mu\|^2 / (2\sigma^2))$. -/
noncomputable def isotropicGaussianPDFReal (μ : EuclideanSpace ℝ I) (σ : ℝ)
    (v : EuclideanSpace ℝ I) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (-(Fintype.card I : ℝ) / 2) *
    Real.exp (-‖v - μ‖ ^ 2 / (2 * σ ^ 2))

/-- Unapplied unfolding formula for `InformationTheory.isotropicGaussianPDFReal`. -/
theorem isotropicGaussianPDFReal_def (μ : EuclideanSpace ℝ I) (σ : ℝ) :
    isotropicGaussianPDFReal μ σ = fun v ↦
      (2 * Real.pi * σ ^ 2) ^ (-(Fintype.card I : ℝ) / 2) *
        Real.exp (-‖v - μ‖ ^ 2 / (2 * σ ^ 2)) := by rfl

@[simp, grind =] theorem isotropicGaussianPDFReal_apply (μ : EuclideanSpace ℝ I) (σ : ℝ)
    (v : EuclideanSpace ℝ I) :
    isotropicGaussianPDFReal μ σ v =
      (2 * Real.pi * σ ^ 2) ^ (-(Fintype.card I : ℝ) / 2) *
        Real.exp (-‖v - μ‖ ^ 2 / (2 * σ ^ 2)) := by rfl

/-- For $\sigma > 0$, `isotropicGaussianPDFReal μ σ v` is strictly positive everywhere. -/
theorem isotropicGaussianPDFReal_pos {σ : ℝ} (hσ : 0 < σ) (μ v : EuclideanSpace ℝ I) :
    0 < isotropicGaussianPDFReal μ σ v := by
  rw [isotropicGaussianPDFReal_apply]
  positivity

/-- `isotropicGaussianPDFReal μ σ v` is nonnegative for all $\mu$, $\sigma$, and $v$. -/
theorem isotropicGaussianPDFReal_nonneg (μ : EuclideanSpace ℝ I) (σ : ℝ)
    (v : EuclideanSpace ℝ I) :
    0 ≤ isotropicGaussianPDFReal μ σ v := by
  rw [isotropicGaussianPDFReal_apply]
  positivity

/-- Borel measurability of `isotropicGaussianPDFReal μ σ`. -/
theorem measurable_isotropicGaussianPDFReal (μ : EuclideanSpace ℝ I) (σ : ℝ) :
    Measurable (isotropicGaussianPDFReal μ σ) := by
  rw [isotropicGaussianPDFReal_def]
  fun_prop

end IsotropicDensity

section IsotropicWithDensity

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- For $\sigma > 0$, `TauCeti.Probability.multivariateGaussianPDFReal` at covariance
$\sigma^2 \cdot 1$ agrees pointwise with `isotropicGaussianPDFReal`. -/
theorem multivariateGaussianPDFReal_smul_one_sq {σ : ℝ} (hσ : 0 < σ)
    (μ v : EuclideanSpace ℝ I) :
    TauCeti.Probability.multivariateGaussianPDFReal μ ((σ ^ 2) • (1 : Matrix I I ℝ)) v =
      isotropicGaussianPDFReal μ σ v := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  have hdet : (((σ ^ 2) • (1 : Matrix I I ℝ)).det) ^ (-(1 : ℝ) / 2) =
      (σ ^ 2) ^ (-(Fintype.card I : ℝ) / 2) := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, ← Real.rpow_natCast,
      ← Real.rpow_mul hσ2.le]
    ring_nf
  have hinv : ((σ ^ 2) • (1 : Matrix I I ℝ))⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix I I ℝ) := by
    have hmul : ((σ ^ 2) • (1 : Matrix I I ℝ)) * ((σ ^ 2)⁻¹ • (1 : Matrix I I ℝ)) = 1 := by
      rw [smul_mul_smul_comm, one_mul, mul_inv_cancel₀ hσ2.ne', one_smul]
    exact Matrix.inv_eq_right_inv hmul
  have hone : (1 : Matrix I I ℝ).toEuclideanLin (v - μ) = v - μ := by
    simp [Matrix.toEuclideanLin]
  have hquad : -⟪v - μ, (((σ ^ 2) • (1 : Matrix I I ℝ))⁻¹).toEuclideanLin (v - μ)⟫ / 2 =
      -‖v - μ‖ ^ 2 / (2 * σ ^ 2) := by
    rw [hinv, map_smul, LinearMap.smul_apply, hone, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp [hσ2.ne']
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, isotropicGaussianPDFReal_apply]
  dsimp only
  rw [hdet, hquad, ← Real.mul_rpow hpi hσ2.le]

/-- For $\sigma > 0$, `isotropicGaussian μ σ` has density `isotropicGaussianPDFReal μ σ` with
respect to Lebesgue `volume`. -/
theorem isotropicGaussian_eq_withDensity {σ : ℝ} (hσ : 0 < σ) (μ : EuclideanSpace ℝ I) :
    isotropicGaussian μ σ =
      volume.withDensity fun v ↦ ENNReal.ofReal (isotropicGaussianPDFReal μ σ v) := by
  rw [isotropicGaussian_def,
    TauCeti.Probability.multivariateGaussian_eq_withDensity (posDef_smul_one_sq hσ) μ]
  congr 1
  ext v
  rw [TauCeti.Probability.multivariateGaussianPDF_def]
  dsimp only
  rw [multivariateGaussianPDFReal_smul_one_sq hσ μ v]

/-- For $\sigma > 0$, `isotropicGaussian μ σ` is absolutely continuous wrt `volume`. -/
theorem absolutelyContinuous_isotropicGaussian_volume {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ I) :
    isotropicGaussian μ σ ≪ volume := by
  rw [isotropicGaussian_eq_withDensity hσ μ]
  exact withDensity_absolutelyContinuous volume _

/-- For $\sigma > 0$, Lebesgue `volume` is absolutely continuous with respect to
`isotropicGaussian μ σ`, since `isotropicGaussianPDFReal μ σ` is strictly positive everywhere. -/
theorem volume_absolutelyContinuous_isotropicGaussian {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ I) :
    volume ≪ isotropicGaussian μ σ := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_
  rw [isotropicGaussian_eq_withDensity hσ μ, withDensity_apply _ hs,
    setLIntegral_eq_zero_iff hs (measurable_isotropicGaussianPDFReal μ σ).ennreal_ofReal] at hμs
  have hae : ∀ᵐ v ∂volume, v ∉ s := by
    filter_upwards [hμs] with v hv hvs
    exact absurd (hv hvs)
      (ENNReal.ofReal_pos.mpr (isotropicGaussianPDFReal_pos hσ μ v)).ne'
  simp only [ae_iff, Classical.not_not] at hae
  exact hae

end IsotropicWithDensity

/-! ### Log-likelihood ratio and half-space bad regions -/

section BadRegionGeometry

variable {I : Type*} [Fintype I]

/-- Log-likelihood ratio of two isotropic Gaussian densities of common scale $\sigma > 0$ in terms
of squared Euclidean distances:
$\ln(p_{\mu_1, \sigma}(v) / p_{\mu_2, \sigma}(v)) = (\|v - \mu_2\|^2 - \|v - \mu_1\|^2) /
(2\sigma^2)$. -/
theorem log_div_isotropicGaussianPDFReal {σ : ℝ} (hσ : 0 < σ)
    (μ₁ μ₂ v : EuclideanSpace ℝ I) :
    Real.log (isotropicGaussianPDFReal μ₁ σ v / isotropicGaussianPDFReal μ₂ σ v) =
      (‖v - μ₂‖ ^ 2 - ‖v - μ₁‖ ^ 2) / (2 * σ ^ 2) := by
  have hC : (2 * Real.pi * σ ^ 2) ^ (-(Fintype.card I : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  rw [isotropicGaussianPDFReal_apply, isotropicGaussianPDFReal_apply,
    mul_div_mul_left _ _ hC, ← Real.exp_sub, Real.log_exp]
  ring

private lemma norm_sq_sub_norm_sq_eq_two_inner (μ₁ μ₂ v : EuclideanSpace ℝ I) :
    ‖v - μ₂‖ ^ 2 - ‖v - μ₁‖ ^ 2 = 2 * ⟪v - (2⁻¹ : ℝ) • (μ₁ + μ₂), μ₁ - μ₂⟫ := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  have hsub : (v - μ₂) - (v - μ₁) = μ₁ - μ₂ := by abel
  have hadd : (v - μ₂) + (v - μ₁) = (2 : ℝ) • (v - (2⁻¹ : ℝ) • (μ₁ + μ₂)) := by module
  have hpol : ∀ a b : EuclideanSpace ℝ I, ⟪a, a⟫ - ⟪b, b⟫ = ⟪a + b, a - b⟫ := fun a b ↦ by
    rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_comm b a]
    ring
  rw [hpol (v - μ₂) (v - μ₁), hadd, hsub, real_inner_smul_left]

/-- Affine inner-product form of the isotropic Gaussian log-likelihood ratio:
$\ln(p_{\mu_1, \sigma}(v) / p_{\mu_2, \sigma}(v)) =
\langle v - \frac{1}{2}(\mu_1 + \mu_2), \mu_1 - \mu_2 \rangle / \sigma^2$. -/
theorem log_div_isotropicGaussianPDFReal_eq_inner {σ : ℝ} (hσ : 0 < σ)
    (μ₁ μ₂ v : EuclideanSpace ℝ I) :
    Real.log (isotropicGaussianPDFReal μ₁ σ v / isotropicGaussianPDFReal μ₂ σ v) =
      ⟪v - (2⁻¹ : ℝ) • (μ₁ + μ₂), μ₁ - μ₂⟫ / σ ^ 2 := by
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  rw [log_div_isotropicGaussianPDFReal hσ, norm_sq_sub_norm_sq_eq_two_inner]
  field_simp [hσ2]

/-- Explicit Gaussian $\varepsilon$-bad region
$\{v \mid \varepsilon < |\langle v - \frac{1}{2}(\mu_1 + \mu_2), \mu_1 - \mu_2 \rangle| /
\sigma^2\}$. -/
def gaussianBadRegion (ε : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ I) (σ : ℝ) :
    Set (EuclideanSpace ℝ I) :=
  {v | ε < |⟪v - (2⁻¹ : ℝ) • (μ₁ + μ₂), μ₁ - μ₂⟫| / σ ^ 2}

/-- Unfolding formula for `InformationTheory.gaussianBadRegion`. -/
theorem gaussianBadRegion_def (ε : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ I) (σ : ℝ) :
    gaussianBadRegion ε μ₁ μ₂ σ =
      {v | ε < |⟪v - (2⁻¹ : ℝ) • (μ₁ + μ₂), μ₁ - μ₂⟫| / σ ^ 2} := by rfl

@[simp, grind =] theorem mem_gaussianBadRegion_iff (ε : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ I) (σ : ℝ)
    (v : EuclideanSpace ℝ I) :
    v ∈ gaussianBadRegion ε μ₁ μ₂ σ ↔
      ε < |⟪v - (2⁻¹ : ℝ) • (μ₁ + μ₂), μ₁ - μ₂⟫| / σ ^ 2 := by rfl

/-- Upper Gaussian half-space where the privacy loss exceeds $\varepsilon$:
$\{v \mid \varepsilon\sigma^2 / \|\mu_1 - \mu_2\| < \langle v - \frac{1}{2}(\mu_1 + \mu_2),
\|\mu_1 - \mu_2\|^{-1}(\mu_1 - \mu_2) \rangle\}$. -/
def gaussianUpperHalfSpace (ε : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ I) (σ : ℝ) :
    Set (EuclideanSpace ℝ I) :=
  {v | ε * σ ^ 2 / ‖μ₁ - μ₂‖ < ⟪v - (2⁻¹ : ℝ) • (μ₁ + μ₂), ‖μ₁ - μ₂‖⁻¹ • (μ₁ - μ₂)⟫}

/-- Unfolding formula for `InformationTheory.gaussianUpperHalfSpace`. -/
theorem gaussianUpperHalfSpace_def (ε : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ I) (σ : ℝ) :
    gaussianUpperHalfSpace ε μ₁ μ₂ σ =
      {v | ε * σ ^ 2 / ‖μ₁ - μ₂‖ < ⟪v - (2⁻¹ : ℝ) • (μ₁ + μ₂), ‖μ₁ - μ₂‖⁻¹ • (μ₁ - μ₂)⟫} := by
  rfl

@[simp, grind =] theorem mem_gaussianUpperHalfSpace_iff (ε : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ I)
    (σ : ℝ) (v : EuclideanSpace ℝ I) :
    v ∈ gaussianUpperHalfSpace ε μ₁ μ₂ σ ↔
      ε * σ ^ 2 / ‖μ₁ - μ₂‖ < ⟪v - (2⁻¹ : ℝ) • (μ₁ + μ₂), ‖μ₁ - μ₂‖⁻¹ • (μ₁ - μ₂)⟫ := by
  rfl

/-- Lower Gaussian half-space where the privacy loss falls below $-\varepsilon$:
$\{v \mid \langle v - \frac{1}{2}(\mu_1 + \mu_2), \|\mu_1 - \mu_2\|^{-1}(\mu_1 - \mu_2) \rangle <
-(\varepsilon\sigma^2 / \|\mu_1 - \mu_2\|)\}$. -/
def gaussianLowerHalfSpace (ε : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ I) (σ : ℝ) :
    Set (EuclideanSpace ℝ I) :=
  {v | ⟪v - (2⁻¹ : ℝ) • (μ₁ + μ₂), ‖μ₁ - μ₂‖⁻¹ • (μ₁ - μ₂)⟫ < -(ε * σ ^ 2 / ‖μ₁ - μ₂‖)}

/-- Unfolding formula for `InformationTheory.gaussianLowerHalfSpace`. -/
theorem gaussianLowerHalfSpace_def (ε : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ I) (σ : ℝ) :
    gaussianLowerHalfSpace ε μ₁ μ₂ σ =
      {v | ⟪v - (2⁻¹ : ℝ) • (μ₁ + μ₂), ‖μ₁ - μ₂‖⁻¹ • (μ₁ - μ₂)⟫ <
        -(ε * σ ^ 2 / ‖μ₁ - μ₂‖)} := by rfl

@[simp, grind =] theorem mem_gaussianLowerHalfSpace_iff (ε : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ I)
    (σ : ℝ) (v : EuclideanSpace ℝ I) :
    v ∈ gaussianLowerHalfSpace ε μ₁ μ₂ σ ↔
      ⟪v - (2⁻¹ : ℝ) • (μ₁ + μ₂), ‖μ₁ - μ₂‖⁻¹ • (μ₁ - μ₂)⟫ <
        -(ε * σ ^ 2 / ‖μ₁ - μ₂‖) := by rfl

/-- Borel measurability of `InformationTheory.gaussianBadRegion`. -/
theorem measurableSet_gaussianBadRegion (ε : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ I) (σ : ℝ) :
    MeasurableSet (gaussianBadRegion ε μ₁ μ₂ σ) := by
  rw [gaussianBadRegion_def]
  exact measurableSet_lt measurable_const (by fun_prop)

/-- Borel measurability of `InformationTheory.gaussianUpperHalfSpace`. -/
theorem measurableSet_gaussianUpperHalfSpace (ε : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ I) (σ : ℝ) :
    MeasurableSet (gaussianUpperHalfSpace ε μ₁ μ₂ σ) := by
  rw [gaussianUpperHalfSpace_def]
  exact measurableSet_lt measurable_const (by fun_prop)

/-- Borel measurability of `InformationTheory.gaussianLowerHalfSpace`. -/
theorem measurableSet_gaussianLowerHalfSpace (ε : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ I) (σ : ℝ) :
    MeasurableSet (gaussianLowerHalfSpace ε μ₁ μ₂ σ) := by
  rw [gaussianLowerHalfSpace_def]
  exact measurableSet_lt (by fun_prop) measurable_const

/-- For identical means $\mu_1 = \mu_2$ and $\varepsilon \ge 0$, `gaussianBadRegion` is empty. -/
theorem gaussianBadRegion_self {ε : ℝ} (hε : 0 ≤ ε) (μ : EuclideanSpace ℝ I) (σ : ℝ) :
    gaussianBadRegion ε μ μ σ = ∅ := by
  ext v
  simp only [mem_gaussianBadRegion_iff, sub_self, inner_zero_right, abs_zero, zero_div,
    Set.mem_empty_iff_false, iff_false, not_lt]
  exact hε

/-- Unit-direction inner-product form of `gaussianBadRegion` when $\mu_1 \ne \mu_2$ and
$\sigma > 0$. -/
theorem gaussianBadRegion_eq_unit_inner {ε σ : ℝ} {μ₁ μ₂ : EuclideanSpace ℝ I}
    (hμ : μ₁ ≠ μ₂) (hσ : 0 < σ) :
    gaussianBadRegion ε μ₁ μ₂ σ =
      {v | ε * σ ^ 2 / ‖μ₁ - μ₂‖ <
        |⟪v - (2⁻¹ : ℝ) • (μ₁ + μ₂), ‖μ₁ - μ₂‖⁻¹ • (μ₁ - μ₂)⟫|} := by
  have hΔ : 0 < ‖μ₁ - μ₂‖ := norm_sub_pos_iff.mpr hμ
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  ext v
  simp only [mem_gaussianBadRegion_iff, Set.mem_ofPred_eq, real_inner_smul_right, abs_mul,
    abs_of_pos (inv_pos.mpr hΔ)]
  rw [lt_div_iff₀ hσ2, div_lt_iff₀ hΔ, mul_comm (‖μ₁ - μ₂‖⁻¹),
    inv_mul_cancel_right₀ hΔ.ne']

/-- For $\mu_1 \ne \mu_2$ and $\sigma > 0$, `gaussianBadRegion` decomposes as the union of
`gaussianUpperHalfSpace` and `gaussianLowerHalfSpace`. -/
theorem gaussianBadRegion_eq_union {ε σ : ℝ} {μ₁ μ₂ : EuclideanSpace ℝ I}
    (hμ : μ₁ ≠ μ₂) (hσ : 0 < σ) :
    gaussianBadRegion ε μ₁ μ₂ σ =
      gaussianUpperHalfSpace ε μ₁ μ₂ σ ∪ gaussianLowerHalfSpace ε μ₁ μ₂ σ := by
  rw [gaussianBadRegion_eq_unit_inner hμ hσ]
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_union, mem_gaussianUpperHalfSpace_iff,
    mem_gaussianLowerHalfSpace_iff, lt_abs]
  exact or_congr_right lt_neg

/-- When $\varepsilon \ge 0$, `gaussianUpperHalfSpace` and `gaussianLowerHalfSpace` are
disjoint. -/
theorem disjoint_gaussianUpperHalfSpace_gaussianLowerHalfSpace {ε : ℝ} (hε : 0 ≤ ε)
    (μ₁ μ₂ : EuclideanSpace ℝ I) (σ : ℝ) :
    Disjoint (gaussianUpperHalfSpace ε μ₁ μ₂ σ) (gaussianLowerHalfSpace ε μ₁ μ₂ σ) := by
  rw [Set.disjoint_left]
  intro v hvU hvL
  rw [mem_gaussianUpperHalfSpace_iff] at hvU
  rw [mem_gaussianLowerHalfSpace_iff] at hvL
  have hnonneg : 0 ≤ ε * σ ^ 2 / ‖μ₁ - μ₂‖ := by positivity
  linarith

private lemma not_mem_gaussianBadRegion_iff_pdf_bounds {ε σ : ℝ} (hσ : 0 < σ)
    (μ₁ μ₂ v : EuclideanSpace ℝ I) :
    v ∉ gaussianBadRegion ε μ₁ μ₂ σ ↔
      Real.exp (-ε) * isotropicGaussianPDFReal μ₂ σ v ≤ isotropicGaussianPDFReal μ₁ σ v ∧
        isotropicGaussianPDFReal μ₁ σ v ≤ Real.exp ε * isotropicGaussianPDFReal μ₂ σ v := by
  have hp1 : 0 < isotropicGaussianPDFReal μ₁ σ v := isotropicGaussianPDFReal_pos hσ μ₁ v
  have hp2 : 0 < isotropicGaussianPDFReal μ₂ σ v := isotropicGaussianPDFReal_pos hσ μ₂ v
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hdiv : isotropicGaussianPDFReal μ₁ σ v =
      Real.exp (⟪v - (2⁻¹ : ℝ) • (μ₁ + μ₂), μ₁ - μ₂⟫ / σ ^ 2) *
        isotropicGaussianPDFReal μ₂ σ v := by
    rw [← log_div_isotropicGaussianPDFReal_eq_inner hσ μ₁ μ₂ v,
      Real.exp_log (div_pos hp1 hp2), div_mul_cancel₀ _ hp2.ne']
  rw [mem_gaussianBadRegion_iff, not_lt, ← abs_of_pos hσ2, ← abs_div, abs_le, hdiv,
    mul_le_mul_iff_left₀ hp2, mul_le_mul_iff_left₀ hp2, Real.exp_le_exp, Real.exp_le_exp]

private lemma mem_gaussianUpperHalfSpace_iff_pdf_lt (ε : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {μ₁ μ₂ : EuclideanSpace ℝ I} (hμ : μ₁ ≠ μ₂) (v : EuclideanSpace ℝ I) :
    v ∈ gaussianUpperHalfSpace ε μ₁ μ₂ σ ↔
      Real.exp ε * isotropicGaussianPDFReal μ₂ σ v < isotropicGaussianPDFReal μ₁ σ v := by
  have hΔ : 0 < ‖μ₁ - μ₂‖ := norm_sub_pos_iff.mpr hμ
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hp1 : 0 < isotropicGaussianPDFReal μ₁ σ v := isotropicGaussianPDFReal_pos hσ μ₁ v
  have hp2 : 0 < isotropicGaussianPDFReal μ₂ σ v := isotropicGaussianPDFReal_pos hσ μ₂ v
  have hdiv : isotropicGaussianPDFReal μ₁ σ v =
      Real.exp (⟪v - (2⁻¹ : ℝ) • (μ₁ + μ₂), μ₁ - μ₂⟫ / σ ^ 2) *
        isotropicGaussianPDFReal μ₂ σ v := by
    rw [← log_div_isotropicGaussianPDFReal_eq_inner hσ μ₁ μ₂ v,
      Real.exp_log (div_pos hp1 hp2), div_mul_cancel₀ _ hp2.ne']
  rw [mem_gaussianUpperHalfSpace_iff, real_inner_smul_right, hdiv,
    mul_lt_mul_iff_left₀ hp2, Real.exp_lt_exp, div_lt_iff₀ hΔ,
    mul_comm (‖μ₁ - μ₂‖⁻¹), inv_mul_cancel_right₀ hΔ.ne', lt_div_iff₀ hσ2]

end BadRegionGeometry

section MinimalBadRegionIdentification

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- For $\sigma > 0$, `gaussianBadRegion ε μ₁ μ₂ σ` is an $\varepsilon$-bad region for
`(isotropicGaussian μ₁ σ, isotropicGaussian μ₂ σ)`. -/
theorem isProbabilisticBadRegion_gaussianBadRegion (ε : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (μ₁ μ₂ : EuclideanSpace ℝ I) :
    IsProbabilisticBadRegion ε (isotropicGaussian μ₁ σ) (isotropicGaussian μ₂ σ)
      (gaussianBadRegion ε μ₁ μ₂ σ) := by
  rw [isProbabilisticBadRegion_withDensity_iff
    (measurable_isotropicGaussianPDFReal μ₁ σ) (measurable_isotropicGaussianPDFReal μ₂ σ)
    (isotropicGaussianPDFReal_nonneg μ₁ σ) (isotropicGaussianPDFReal_nonneg μ₂ σ)
    (isotropicGaussian_eq_withDensity hσ μ₁) (isotropicGaussian_eq_withDensity hσ μ₂)
    (measurableSet_gaussianBadRegion ε μ₁ μ₂ σ)]
  exact Filter.Eventually.of_forall fun v hv ↦
    (not_mem_gaussianBadRegion_iff_pdf_bounds hσ μ₁ μ₂ v).mp hv

/-- For $\sigma > 0$, the canonical Radon--Nikodym `minimalBadRegion` coincides `volume`-almost
everywhere with `gaussianBadRegion`. -/
theorem minimalBadRegion_ae_eq_gaussianBadRegion (ε : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (μ₁ μ₂ : EuclideanSpace ℝ I) :
    minimalBadRegion ε (isotropicGaussian μ₁ σ) (isotropicGaussian μ₂ σ) =ᵐ[volume]
      gaussianBadRegion ε μ₁ μ₂ σ := by
  let P₁ := isotropicGaussian μ₁ σ
  let P₂ := isotropicGaussian μ₂ σ
  let B := gaussianBadRegion ε μ₁ μ₂ σ
  let Bstar := minimalBadRegion ε P₁ P₂
  have hB_meas : MeasurableSet B := measurableSet_gaussianBadRegion ε μ₁ μ₂ σ
  have hBs_meas : MeasurableSet Bstar := measurableSet_minimalBadRegion ε P₁ P₂
  have hBs_bad : IsProbabilisticBadRegion ε P₁ P₂ Bstar :=
    isProbabilisticBadRegion_minimalBadRegion ε P₁ P₂
  have hae_sub : ∀ᵐ v ∂volume, v ∉ Bstar → v ∉ B := by
    have hrn := (isProbabilisticBadRegion_withDensity_iff
      (measurable_isotropicGaussianPDFReal μ₁ σ) (measurable_isotropicGaussianPDFReal μ₂ σ)
      (isotropicGaussianPDFReal_nonneg μ₁ σ) (isotropicGaussianPDFReal_nonneg μ₂ σ)
      (isotropicGaussian_eq_withDensity hσ μ₁) (isotropicGaussian_eq_withDensity hσ μ₂)
      hBs_meas).mp hBs_bad
    filter_upwards [hrn] with v hv hvBs
    exact (not_mem_gaussianBadRegion_iff_pdf_bounds hσ μ₁ μ₂ v).mpr (hv hvBs)
  have hvol_diff₁ : volume (B \ Bstar) = 0 := by
    have h1 : ∀ᵐ v ∂volume, v ∉ B \ Bstar := by
      filter_upwards [hae_sub] with v hv hmem
      exact hv hmem.2 hmem.1
    simp only [ae_iff, Classical.not_not] at h1
    exact h1
  have hP₁_diff₁ : P₁.real (B \ Bstar) = 0 := by
    rw [measureReal_def, absolutelyContinuous_isotropicGaussian_volume hσ μ₁ hvol_diff₁,
      ENNReal.toReal_zero]
  have hle : P₁.real Bstar ≤ P₁.real B :=
    measureReal_minimalBadRegion_le (isProbabilisticBadRegion_gaussianBadRegion ε hσ μ₁ μ₂)
  have hsplit_Bs : P₁.real (Bstar ∩ B) + P₁.real (Bstar \ B) = P₁.real Bstar :=
    measureReal_inter_add_sdiff hB_meas (measure_ne_top P₁ _)
  have hsplit_B : P₁.real (Bstar ∩ B) + P₁.real (B \ Bstar) = P₁.real B := by
    rw [Set.inter_comm]
    exact measureReal_inter_add_sdiff hBs_meas (measure_ne_top P₁ _)
  have hP₁_diff₂_real : P₁.real (Bstar \ B) = 0 :=
    le_antisymm (by linarith) measureReal_nonneg
  have hP₁_diff₂ : P₁ (Bstar \ B) = 0 :=
    (measureReal_eq_zero_iff (h := measure_ne_top P₁ _)).mp hP₁_diff₂_real
  have hvol_diff₂ : volume (Bstar \ B) = 0 :=
    volume_absolutelyContinuous_isotropicGaussian hσ μ₁ hP₁_diff₂
  exact ae_eq_set.mpr ⟨hvol_diff₂, hvol_diff₁⟩

/-- For $\sigma > 0$, `minimalBadRegion` and `gaussianBadRegion` have identical measure under
`isotropicGaussian μ₁ σ`. -/
theorem measureReal_minimalBadRegion_eq_gaussianBadRegion (ε : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (μ₁ μ₂ : EuclideanSpace ℝ I) :
    (isotropicGaussian μ₁ σ).real
        (minimalBadRegion ε (isotropicGaussian μ₁ σ) (isotropicGaussian μ₂ σ)) =
      (isotropicGaussian μ₁ σ).real (gaussianBadRegion ε μ₁ μ₂ σ) :=
  measureReal_congr
    ((absolutelyContinuous_isotropicGaussian_volume hσ μ₁).ae_le
      (minimalBadRegion_ae_eq_gaussianBadRegion ε hσ μ₁ μ₂))

end MinimalBadRegionIdentification

/-! ### Exact bad-region mass and Balle--Wang analytical slack -/

section BadRegionMassAndSlack

/-- Closed-form probability mass of the Gaussian $\varepsilon$-bad region at separation $\Delta$
and scale $\sigma$:
$\Phi(-\varepsilon\sigma / \Delta + \Delta / (2\sigma)) +
\Phi(-\varepsilon\sigma / \Delta - \Delta / (2\sigma))$. -/
noncomputable def gaussianBadRegionProb (ε Δ σ : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) (-(ε * σ / Δ) + Δ / (2 * σ)) +
    cdf (gaussianReal 0 1) (-(ε * σ / Δ) - Δ / (2 * σ))

/-- Unapplied unfolding formula for `InformationTheory.gaussianBadRegionProb`. -/
theorem gaussianBadRegionProb_def (ε Δ : ℝ) :
    gaussianBadRegionProb ε Δ = fun σ ↦
      cdf (gaussianReal 0 1) (-(ε * σ / Δ) + Δ / (2 * σ)) +
        cdf (gaussianReal 0 1) (-(ε * σ / Δ) - Δ / (2 * σ)) := by rfl

@[simp, grind =] theorem gaussianBadRegionProb_apply (ε Δ σ : ℝ) :
    gaussianBadRegionProb ε Δ σ =
      cdf (gaussianReal 0 1) (-(ε * σ / Δ) + Δ / (2 * σ)) +
        cdf (gaussianReal 0 1) (-(ε * σ / Δ) - Δ / (2 * σ)) := by rfl

/-- Exact analytical Gaussian privacy slack of Balle and Wang (2018) at privacy parameter
$\varepsilon$, $\ell_2$-separation $\Delta$, and noise scale $\sigma$:
$\Phi(-\varepsilon\sigma / \Delta + \Delta / (2\sigma)) -
e^\varepsilon \Phi(-\varepsilon\sigma / \Delta - \Delta / (2\sigma))$. -/
noncomputable def gaussianAnalyticalSlack (ε Δ σ : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) (-(ε * σ / Δ) + Δ / (2 * σ)) -
    Real.exp ε * cdf (gaussianReal 0 1) (-(ε * σ / Δ) - Δ / (2 * σ))

/-- Unapplied unfolding formula for `InformationTheory.gaussianAnalyticalSlack`. -/
theorem gaussianAnalyticalSlack_def (ε Δ : ℝ) :
    gaussianAnalyticalSlack ε Δ = fun σ ↦
      cdf (gaussianReal 0 1) (-(ε * σ / Δ) + Δ / (2 * σ)) -
        Real.exp ε * cdf (gaussianReal 0 1) (-(ε * σ / Δ) - Δ / (2 * σ)) := by rfl

@[simp, grind =] theorem gaussianAnalyticalSlack_apply (ε Δ σ : ℝ) :
    gaussianAnalyticalSlack ε Δ σ =
      cdf (gaussianReal 0 1) (-(ε * σ / Δ) + Δ / (2 * σ)) -
        Real.exp ε * cdf (gaussianReal 0 1) (-(ε * σ / Δ) - Δ / (2 * σ)) := by rfl

section ProjectionFormulas

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma map_inner_unit_isotropicGaussian {u : EuclideanSpace ℝ I} (hu : ‖u‖ = 1)
    (μ : EuclideanSpace ℝ I) (σ : ℝ) :
    (isotropicGaussian μ σ).map (fun v ↦ ⟪u, v⟫) = gaussianReal ⟪u, μ⟫ (σ ^ 2).toNNReal := by
  have hone : (1 : Matrix I I ℝ).toEuclideanLin u = u := by simp [Matrix.toEuclideanLin]
  rw [isotropicGaussian_def,
    TauCeti.Probability.map_inner_multivariateGaussian μ u (posSemidef_smul_one_sq σ)]
  congr 2
  rw [map_smul, LinearMap.smul_apply, hone, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hu, one_pow, mul_one]

private lemma measureReal_halfSpace_inner_gt {u : EuclideanSpace ℝ I} (hu : ‖u‖ = 1)
    {σ : ℝ} (hσ : 0 < σ) (μ : EuclideanSpace ℝ I) (t : ℝ) :
    (isotropicGaussian μ σ).real {v | t < ⟪u, v⟫} =
      cdf (gaussianReal 0 1) ((⟪u, μ⟫ - t) / σ) := by
  have hv : (σ ^ 2).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)).ne'
  have hmap : ((isotropicGaussian μ σ).map (fun v ↦ ⟪u, v⟫)).real (Set.Ioi t) =
      (isotropicGaussian μ σ).real {v | t < ⟪u, v⟫} :=
    map_measureReal_apply (by fun_prop) measurableSet_Ioi
  rw [← hmap, map_inner_unit_isotropicGaussian hu μ σ,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf _ hv,
    Real.coe_toNNReal _ (sq_nonneg σ), Real.sqrt_sq hσ.le]

/-- Exact probability of `gaussianUpperHalfSpace` under `isotropicGaussian μ₁ σ` for $\sigma > 0$
and $\mu_1 \ne \mu_2$. -/
theorem measureReal_gaussianUpperHalfSpace (ε : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {μ₁ μ₂ : EuclideanSpace ℝ I} (hμ : μ₁ ≠ μ₂) :
    (isotropicGaussian μ₁ σ).real (gaussianUpperHalfSpace ε μ₁ μ₂ σ) =
      cdf (gaussianReal 0 1) (-(ε * σ / ‖μ₁ - μ₂‖) + ‖μ₁ - μ₂‖ / (2 * σ)) := by
  have hΔ : 0 < ‖μ₁ - μ₂‖ := norm_sub_pos_iff.mpr hμ
  let u : EuclideanSpace ℝ I := ‖μ₁ - μ₂‖⁻¹ • (μ₁ - μ₂)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hΔ), inv_mul_cancel₀ hΔ.ne']
  have hset : gaussianUpperHalfSpace ε μ₁ μ₂ σ =
      {v | ⟪u, (2⁻¹ : ℝ) • (μ₁ + μ₂)⟫ + ε * σ ^ 2 / ‖μ₁ - μ₂‖ < ⟪u, v⟫} := by
    ext v
    rw [mem_gaussianUpperHalfSpace_iff, Set.mem_ofPred_eq]
    change ε * σ ^ 2 / ‖μ₁ - μ₂‖ < ⟪v - (2⁻¹ : ℝ) • (μ₁ + μ₂), u⟫ ↔ _
    rw [inner_sub_left, real_inner_comm u v, real_inner_comm u ((2⁻¹ : ℝ) • (μ₁ + μ₂))]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hmean : ⟪u, μ₁⟫ - ⟪u, (2⁻¹ : ℝ) • (μ₁ + μ₂)⟫ = ‖μ₁ - μ₂‖ / 2 := by
    have hdiff : μ₁ - (2⁻¹ : ℝ) • (μ₁ + μ₂) = (2⁻¹ : ℝ) • (μ₁ - μ₂) := by module
    rw [← inner_sub_right, hdiff]
    dsimp only [u]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hΔ.ne']
  rw [hset, measureReal_halfSpace_inner_gt hu hσ μ₁]
  congr 1
  have hnum : ⟪u, μ₁⟫ - (⟪u, (2⁻¹ : ℝ) • (μ₁ + μ₂)⟫ + ε * σ ^ 2 / ‖μ₁ - μ₂‖) =
      ‖μ₁ - μ₂‖ / 2 - ε * σ ^ 2 / ‖μ₁ - μ₂‖ := by linarith
  rw [hnum]
  field_simp [hΔ.ne', hσ.ne']
  ring

private lemma measureReal_gaussianUpperHalfSpace_right (ε : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {μ₁ μ₂ : EuclideanSpace ℝ I} (hμ : μ₁ ≠ μ₂) :
    (isotropicGaussian μ₂ σ).real (gaussianUpperHalfSpace ε μ₁ μ₂ σ) =
      cdf (gaussianReal 0 1) (-(ε * σ / ‖μ₁ - μ₂‖) - ‖μ₁ - μ₂‖ / (2 * σ)) := by
  have hΔ : 0 < ‖μ₁ - μ₂‖ := norm_sub_pos_iff.mpr hμ
  let u : EuclideanSpace ℝ I := ‖μ₁ - μ₂‖⁻¹ • (μ₁ - μ₂)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hΔ), inv_mul_cancel₀ hΔ.ne']
  have hset : gaussianUpperHalfSpace ε μ₁ μ₂ σ =
      {v | ⟪u, (2⁻¹ : ℝ) • (μ₁ + μ₂)⟫ + ε * σ ^ 2 / ‖μ₁ - μ₂‖ < ⟪u, v⟫} := by
    ext v
    rw [mem_gaussianUpperHalfSpace_iff, Set.mem_ofPred_eq]
    change ε * σ ^ 2 / ‖μ₁ - μ₂‖ < ⟪v - (2⁻¹ : ℝ) • (μ₁ + μ₂), u⟫ ↔ _
    rw [inner_sub_left, real_inner_comm u v, real_inner_comm u ((2⁻¹ : ℝ) • (μ₁ + μ₂))]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hmean : ⟪u, μ₂⟫ - ⟪u, (2⁻¹ : ℝ) • (μ₁ + μ₂)⟫ = -(‖μ₁ - μ₂‖ / 2) := by
    have hdiff : μ₂ - (2⁻¹ : ℝ) • (μ₁ + μ₂) = -((2⁻¹ : ℝ) • (μ₁ - μ₂)) := by module
    rw [← inner_sub_right, hdiff, inner_neg_right]
    dsimp only [u]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hΔ.ne']
  rw [hset, measureReal_halfSpace_inner_gt hu hσ μ₂]
  congr 1
  have hnum : ⟪u, μ₂⟫ - (⟪u, (2⁻¹ : ℝ) • (μ₁ + μ₂)⟫ + ε * σ ^ 2 / ‖μ₁ - μ₂‖) =
      -(‖μ₁ - μ₂‖ / 2) - ε * σ ^ 2 / ‖μ₁ - μ₂‖ := by linarith
  rw [hnum]
  field_simp [hΔ.ne', hσ.ne']
  ring

/-- Exact probability of `gaussianLowerHalfSpace` under `isotropicGaussian μ₁ σ` for $\sigma > 0$
and $\mu_1 \ne \mu_2$. -/
theorem measureReal_gaussianLowerHalfSpace (ε : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {μ₁ μ₂ : EuclideanSpace ℝ I} (hμ : μ₁ ≠ μ₂) :
    (isotropicGaussian μ₁ σ).real (gaussianLowerHalfSpace ε μ₁ μ₂ σ) =
      cdf (gaussianReal 0 1) (-(ε * σ / ‖μ₁ - μ₂‖) - ‖μ₁ - μ₂‖ / (2 * σ)) := by
  have hΔ : 0 < ‖μ₁ - μ₂‖ := norm_sub_pos_iff.mpr hμ
  let u : EuclideanSpace ℝ I := ‖μ₁ - μ₂‖⁻¹ • (μ₁ - μ₂)
  have hnu : ‖-u‖ = 1 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hΔ),
      inv_mul_cancel₀ hΔ.ne']
  have hset : gaussianLowerHalfSpace ε μ₁ μ₂ σ =
      {v | ε * σ ^ 2 / ‖μ₁ - μ₂‖ - ⟪u, (2⁻¹ : ℝ) • (μ₁ + μ₂)⟫ < ⟪-u, v⟫} := by
    ext v
    rw [mem_gaussianLowerHalfSpace_iff, Set.mem_ofPred_eq]
    change ⟪v - (2⁻¹ : ℝ) • (μ₁ + μ₂), u⟫ < -(ε * σ ^ 2 / ‖μ₁ - μ₂‖) ↔ _
    rw [inner_sub_left, inner_neg_left, real_inner_comm u v,
      real_inner_comm u ((2⁻¹ : ℝ) • (μ₁ + μ₂))]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hmean : ⟪u, μ₁⟫ - ⟪u, (2⁻¹ : ℝ) • (μ₁ + μ₂)⟫ = ‖μ₁ - μ₂‖ / 2 := by
    have hdiff : μ₁ - (2⁻¹ : ℝ) • (μ₁ + μ₂) = (2⁻¹ : ℝ) • (μ₁ - μ₂) := by module
    rw [← inner_sub_right, hdiff]
    dsimp only [u]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hΔ.ne']
  rw [hset, measureReal_halfSpace_inner_gt hnu hσ μ₁, inner_neg_left]
  congr 1
  have hnum : -⟪u, μ₁⟫ - (ε * σ ^ 2 / ‖μ₁ - μ₂‖ - ⟪u, (2⁻¹ : ℝ) • (μ₁ + μ₂)⟫) =
      -(‖μ₁ - μ₂‖ / 2) - ε * σ ^ 2 / ‖μ₁ - μ₂‖ := by linarith
  rw [hnum]
  field_simp [hΔ.ne', hσ.ne']
  ring

/-- For $\varepsilon \ge 0$, $\sigma > 0$, and $\mu_1 \ne \mu_2$, the Gaussian bad-region mass
equals `gaussianBadRegionProb ε ‖μ₁ - μ₂‖ σ`. -/
theorem measureReal_gaussianBadRegion {ε σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 < σ)
    {μ₁ μ₂ : EuclideanSpace ℝ I} (hμ : μ₁ ≠ μ₂) :
    (isotropicGaussian μ₁ σ).real (gaussianBadRegion ε μ₁ μ₂ σ) =
      gaussianBadRegionProb ε ‖μ₁ - μ₂‖ σ := by
  rw [gaussianBadRegion_eq_union hμ hσ,
    measureReal_union (disjoint_gaussianUpperHalfSpace_gaussianLowerHalfSpace hε μ₁ μ₂ σ)
      (measurableSet_gaussianLowerHalfSpace ε μ₁ μ₂ σ)
      (measure_ne_top _ _) (measure_ne_top _ _),
    measureReal_gaussianUpperHalfSpace ε hσ hμ,
    measureReal_gaussianLowerHalfSpace ε hσ hμ,
    gaussianBadRegionProb_apply]

/-- For $\varepsilon \ge 0$, $\sigma > 0$, and $\mu_1 \ne \mu_2$, the canonical minimal bad-region
mass of `(isotropicGaussian μ₁ σ, isotropicGaussian μ₂ σ)` equals
`gaussianBadRegionProb ε ‖μ₁ - μ₂‖ σ`. -/
theorem measureReal_minimalBadRegion_isotropicGaussian {ε σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 < σ)
    {μ₁ μ₂ : EuclideanSpace ℝ I} (hμ : μ₁ ≠ μ₂) :
    (isotropicGaussian μ₁ σ).real
        (minimalBadRegion ε (isotropicGaussian μ₁ σ) (isotropicGaussian μ₂ σ)) =
      gaussianBadRegionProb ε ‖μ₁ - μ₂‖ σ := by
  rw [measureReal_minimalBadRegion_eq_gaussianBadRegion ε hσ μ₁ μ₂,
    measureReal_gaussianBadRegion hε hσ hμ]

/-- Exact characterization of symmetric `IsProbIndistinguishable` for distinct shifted isotropic
Gaussians when $\varepsilon \ge 0$ and $\sigma > 0$. -/
theorem isProbIndistinguishable_isotropicGaussian_iff {ε δ σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 < σ)
    {μ₁ μ₂ : EuclideanSpace ℝ I} (hμ : μ₁ ≠ μ₂) :
    IsProbIndistinguishable ε δ (isotropicGaussian μ₁ σ) (isotropicGaussian μ₂ σ) ↔
      gaussianBadRegionProb ε ‖μ₁ - μ₂‖ σ ≤ δ := by
  rw [isProbIndistinguishable_iff, isOneSidedProbIndistinguishable_iff_minimalBadRegion,
    isOneSidedProbIndistinguishable_iff_minimalBadRegion,
    measureReal_minimalBadRegion_isotropicGaussian hε hσ hμ,
    measureReal_minimalBadRegion_isotropicGaussian hε hσ hμ.symm,
    norm_sub_rev μ₂ μ₁, and_self]

/-- On `gaussianUpperHalfSpace`, the privacy-loss excess $P_1(U) - e^\varepsilon P_2(U)$ equals
`gaussianAnalyticalSlack ε ‖μ₁ - μ₂‖ σ`. -/
theorem measureReal_gaussianUpperHalfSpace_sub_exp_mul (ε : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {μ₁ μ₂ : EuclideanSpace ℝ I} (hμ : μ₁ ≠ μ₂) :
    (isotropicGaussian μ₁ σ).real (gaussianUpperHalfSpace ε μ₁ μ₂ σ) -
        Real.exp ε * (isotropicGaussian μ₂ σ).real (gaussianUpperHalfSpace ε μ₁ μ₂ σ) =
      gaussianAnalyticalSlack ε ‖μ₁ - μ₂‖ σ := by
  rw [measureReal_gaussianUpperHalfSpace ε hσ hμ,
    measureReal_gaussianUpperHalfSpace_right ε hσ hμ,
    gaussianAnalyticalSlack_apply]

private lemma measureReal_isotropicGaussian_le_of_pdf_le {σ c : ℝ} (hσ : 0 < σ) (hc : 0 ≤ c)
    {μ₁ μ₂ : EuclideanSpace ℝ I} {E : Set (EuclideanSpace ℝ I)} (hE : MeasurableSet E)
    (hle : ∀ v ∈ E, isotropicGaussianPDFReal μ₁ σ v ≤ c * isotropicGaussianPDFReal μ₂ σ v) :
    (isotropicGaussian μ₁ σ).real E ≤ c * (isotropicGaussian μ₂ σ).real E := by
  have h1 := isotropicGaussian_eq_withDensity hσ μ₁
  have h2 := isotropicGaussian_eq_withDensity hσ μ₂
  have hp2_meas := (measurable_isotropicGaussianPDFReal μ₂ σ).ennreal_ofReal
  have hlin : ∫⁻ v in E, ENNReal.ofReal (isotropicGaussianPDFReal μ₁ σ v) ∂volume ≤
      ENNReal.ofReal c *
        ∫⁻ v in E, ENNReal.ofReal (isotropicGaussianPDFReal μ₂ σ v) ∂volume := by
    rw [← lintegral_const_mul _ hp2_meas]
    refine setLIntegral_mono (hp2_meas.const_mul _) fun v hv ↦ ?_
    rw [← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal (hle v hv)
  have hfin2 : (isotropicGaussian μ₂ σ) E ≠ ⊤ := measure_ne_top _ E
  rw [h2, withDensity_apply _ hE] at hfin2
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin2) hlin
  simpa only [measureReal_def, h1, h2, withDensity_apply _ hE, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc] using hto

private lemma measureReal_isotropicGaussian_ge_of_pdf_ge {σ c : ℝ} (hσ : 0 < σ) (hc : 0 ≤ c)
    {μ₁ μ₂ : EuclideanSpace ℝ I} {E : Set (EuclideanSpace ℝ I)} (hE : MeasurableSet E)
    (hge : ∀ v ∈ E, c * isotropicGaussianPDFReal μ₂ σ v ≤ isotropicGaussianPDFReal μ₁ σ v) :
    c * (isotropicGaussian μ₂ σ).real E ≤ (isotropicGaussian μ₁ σ).real E := by
  have h1 := isotropicGaussian_eq_withDensity hσ μ₁
  have h2 := isotropicGaussian_eq_withDensity hσ μ₂
  have hp1_meas := (measurable_isotropicGaussianPDFReal μ₁ σ).ennreal_ofReal
  have hp2_meas := (measurable_isotropicGaussianPDFReal μ₂ σ).ennreal_ofReal
  have hlin : ENNReal.ofReal c *
        ∫⁻ v in E, ENNReal.ofReal (isotropicGaussianPDFReal μ₂ σ v) ∂volume ≤
      ∫⁻ v in E, ENNReal.ofReal (isotropicGaussianPDFReal μ₁ σ v) ∂volume := by
    rw [← lintegral_const_mul _ hp2_meas]
    refine setLIntegral_mono hp1_meas fun v hv ↦ ?_
    rw [← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal (hge v hv)
  have hfin1 : (isotropicGaussian μ₁ σ) E ≠ ⊤ := measure_ne_top _ E
  rw [h1, withDensity_apply _ hE] at hfin1
  have hto := ENNReal.toReal_mono hfin1 hlin
  simpa only [measureReal_def, h1, h2, withDensity_apply _ hE, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc] using hto

/-- Neyman--Pearson optimality of `gaussianUpperHalfSpace`: for every measurable set $S$,
$P_1(S) - e^\varepsilon P_2(S) \le \mathrm{gaussianAnalyticalSlack}\,\varepsilon\,\|\mu_1 -
\mu_2\|\,\sigma$. -/
theorem measureReal_isotropicGaussian_sub_exp_mul_le (ε : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {μ₁ μ₂ : EuclideanSpace ℝ I} (hμ : μ₁ ≠ μ₂) {S : Set (EuclideanSpace ℝ I)}
    (hS : MeasurableSet S) :
    (isotropicGaussian μ₁ σ).real S - Real.exp ε * (isotropicGaussian μ₂ σ).real S ≤
      gaussianAnalyticalSlack ε ‖μ₁ - μ₂‖ σ := by
  let P₁ := isotropicGaussian μ₁ σ
  let P₂ := isotropicGaussian μ₂ σ
  let U := gaussianUpperHalfSpace ε μ₁ μ₂ σ
  have hU : MeasurableSet U := measurableSet_gaussianUpperHalfSpace ε μ₁ μ₂ σ
  have hSU : P₁.real (S \ U) ≤ Real.exp ε * P₂.real (S \ U) :=
    measureReal_isotropicGaussian_le_of_pdf_le hσ (Real.exp_nonneg ε) (hS.diff hU) fun v hv ↦
      le_of_not_gt ((mem_gaussianUpperHalfSpace_iff_pdf_lt ε hσ hμ v).not.mp hv.2)
  have hUS : Real.exp ε * P₂.real (U \ S) ≤ P₁.real (U \ S) :=
    measureReal_isotropicGaussian_ge_of_pdf_ge hσ (Real.exp_nonneg ε) (hU.diff hS) fun v hv ↦
      ((mem_gaussianUpperHalfSpace_iff_pdf_lt ε hσ hμ v).mp hv.1).le
  have hP₁S : P₁.real (S ∩ U) + P₁.real (S \ U) = P₁.real S :=
    measureReal_inter_add_sdiff hU (measure_ne_top P₁ _)
  have hP₂S : P₂.real (S ∩ U) + P₂.real (S \ U) = P₂.real S :=
    measureReal_inter_add_sdiff hU (measure_ne_top P₂ _)
  have hP₁U : P₁.real (S ∩ U) + P₁.real (U \ S) = P₁.real U := by
    rw [Set.inter_comm]
    exact measureReal_inter_add_sdiff hS (measure_ne_top P₁ _)
  have hP₂U : P₂.real (S ∩ U) + P₂.real (U \ S) = P₂.real U := by
    rw [Set.inter_comm]
    exact measureReal_inter_add_sdiff hS (measure_ne_top P₂ _)
  have heq : P₁.real U - Real.exp ε * P₂.real U = gaussianAnalyticalSlack ε ‖μ₁ - μ₂‖ σ :=
    measureReal_gaussianUpperHalfSpace_sub_exp_mul ε hσ hμ
  change P₁.real S - Real.exp ε * P₂.real S ≤ _
  rw [← heq, ← hP₁S, ← hP₂S, ← hP₁U, ← hP₂U, mul_add, mul_add]
  linarith

/-- Balle--Wang analytical Gaussian mechanism characterization: for $\sigma > 0$ and
$\mu_1 \ne \mu_2$, `IsApproxIndistinguishable ε δ (isotropicGaussian μ₁ σ)
(isotropicGaussian μ₂ σ)` holds if and only if `gaussianAnalyticalSlack ε ‖μ₁ - μ₂‖ σ ≤ δ`. -/
theorem isApproxIndistinguishable_isotropicGaussian_iff (ε δ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {μ₁ μ₂ : EuclideanSpace ℝ I} (hμ : μ₁ ≠ μ₂) :
    IsApproxIndistinguishable ε δ (isotropicGaussian μ₁ σ) (isotropicGaussian μ₂ σ) ↔
      gaussianAnalyticalSlack ε ‖μ₁ - μ₂‖ σ ≤ δ := by
  rw [isApproxIndistinguishable_iff_forall]
  refine ⟨fun h ↦ ?_, fun hδ S hS ↦ ?_⟩
  · have hU := (h _ (measurableSet_gaussianUpperHalfSpace ε μ₁ μ₂ σ)).le_exp_mul_add_left
    have heq := measureReal_gaussianUpperHalfSpace_sub_exp_mul ε hσ hμ
    linarith
  · rw [approxIndistinguishableReal_iff]
    have h1 := measureReal_isotropicGaussian_sub_exp_mul_le ε hσ hμ hS
    have h2 := measureReal_isotropicGaussian_sub_exp_mul_le ε hσ hμ.symm hS
    rw [norm_sub_rev μ₂ μ₁] at h2
    exact ⟨by linarith, by linarith⟩

end ProjectionFormulas

/-- For every $\varepsilon \in \mathbb{R}$, $\Delta > 0$, and $\sigma > 0$,
`gaussianAnalyticalSlack ε Δ σ` is strictly positive. -/
theorem gaussianAnalyticalSlack_pos (ε : ℝ) {Δ σ : ℝ} (hΔ : 0 < Δ) (hσ : 0 < σ) :
    0 < gaussianAnalyticalSlack ε Δ σ := by
  let μ₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ Δ
  let μ₂ : EuclideanSpace ℝ (Fin 1) := 0
  have hnorm : ‖μ₁ - μ₂‖ = Δ := by
    simp [μ₁, μ₂, EuclideanSpace.norm_eq, Real.sqrt_sq hΔ.le]
  have hμ : μ₁ ≠ μ₂ := fun h ↦ by
    have h0 : ‖μ₁ - μ₂‖ = 0 := by simp [h]
    linarith
  let U' := gaussianUpperHalfSpace (ε + 1) μ₁ μ₂ σ
  have hU'_meas : MeasurableSet U' := measurableSet_gaussianUpperHalfSpace (ε + 1) μ₁ μ₂ σ
  have hge : Real.exp (ε + 1) * (isotropicGaussian μ₂ σ).real U' ≤
      (isotropicGaussian μ₁ σ).real U' :=
    measureReal_isotropicGaussian_ge_of_pdf_ge hσ (Real.exp_nonneg _) hU'_meas fun v hv ↦
      ((mem_gaussianUpperHalfSpace_iff_pdf_lt (ε + 1) hσ hμ v).mp hv).le
  have hmul : Real.exp ε * (isotropicGaussian μ₂ σ).real U' ≤
      Real.exp (-1) * (isotropicGaussian μ₁ σ).real U' := by
    have h1 := mul_le_mul_of_nonneg_left hge (Real.exp_nonneg (-1))
    rwa [← mul_assoc, ← Real.exp_add, show -1 + (ε + 1) = ε by ring] at h1
  have hpos_U' : 0 < (isotropicGaussian μ₁ σ).real U' := by
    rw [measureReal_gaussianUpperHalfSpace (ε + 1) hσ hμ]
    exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
  have hexp_lt : Real.exp (-1 : ℝ) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  have hopt := measureReal_isotropicGaussian_sub_exp_mul_le ε hσ hμ hU'_meas
  rw [hnorm] at hopt
  have hstrict : 0 < (1 - Real.exp (-1 : ℝ)) * (isotropicGaussian μ₁ σ).real U' :=
    mul_pos (sub_pos.mpr hexp_lt) hpos_U'
  linarith

end BadRegionMassAndSlack

/-! ### Classical Dwork--Roth Gaussian mechanism and sharpness -/

section ClassicalGaussianMechanism

/-- Standard univariate normal tail bound: for $x \ge 0$,
$\Phi(-x) \le \frac{1}{2}\exp(-x^2 / 2)$. -/
theorem cdf_gaussianReal_zero_one_neg_le_half_exp {x : ℝ} (hx : 0 ≤ x) :
    cdf (gaussianReal 0 1) (-x) ≤ (1 / 2 : ℝ) * Real.exp (-(x ^ 2 / 2)) := by
  have hshift : ∫ t in Set.Ioi x, gaussianPDFReal 0 1 t =
      ∫ u in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 (u + x) := by
    have hmap := map_add_right_eq_self (volume : Measure ℝ) x
    have hpre : (· + x) ⁻¹' Set.Ioi x = Set.Ioi (0 : ℝ) := by
      ext u
      simp
    have hm : AEStronglyMeasurable (gaussianPDFReal 0 1)
        (Measure.map (· + x) (volume : Measure ℝ)) := by
      rw [hmap]
      exact (integrable_gaussianPDFReal 0 1).aestronglyMeasurable
    rw [← hpre, ← setIntegral_map measurableSet_Ioi hm (by fun_prop), hmap]
  have hpt : ∀ u ∈ Set.Ioi (0 : ℝ),
      gaussianPDFReal 0 1 (u + x) ≤ Real.exp (-(x ^ 2 / 2)) * gaussianPDFReal 0 1 u := by
    intro u (hu : 0 < u)
    rw [TauCeti.Probability.gaussianPDFReal_zero_one,
      TauCeti.Probability.gaussianPDFReal_zero_one, ← mul_assoc,
      mul_comm (Real.exp _) (√(2 * Real.pi))⁻¹, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith
  have hint_lhs : IntegrableOn (fun u ↦ gaussianPDFReal 0 1 (u + x)) (Set.Ioi (0 : ℝ)) :=
    ((integrable_gaussianPDFReal 0 1).comp_add_right x).integrableOn
  have hint_rhs : IntegrableOn
      (fun u ↦ Real.exp (-(x ^ 2 / 2)) * gaussianPDFReal 0 1 u) (Set.Ioi (0 : ℝ)) :=
    ((integrable_gaussianPDFReal 0 1).const_mul _).integrableOn
  have hmono := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi hpt
  have hcdfx : cdf (gaussianReal 0 1) (-x) = ∫ t in Set.Ioi x, gaussianPDFReal 0 1 t := by
    have h := TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 (v := 1) one_ne_zero x
    simpa using h.symm
  have hcdf0 : ∫ u in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 u = 1 / 2 := by
    have h := TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 (v := 1) one_ne_zero 0
    simpa [TauCeti.Probability.cdf_gaussianReal_self 0 (v := 1) one_ne_zero] using h
  rw [hcdfx, hshift]
  calc ∫ u in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 (u + x)
      ≤ ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(x ^ 2 / 2)) * gaussianPDFReal 0 1 u := hmono
    _ = Real.exp (-(x ^ 2 / 2)) * ∫ u in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 u :=
        integral_const_mul _ _
    _ = (1 / 2 : ℝ) * Real.exp (-(x ^ 2 / 2)) := by rw [hcdf0]; ring

private lemma exp_le_of_one_sub_le_inv {x b : ℝ} (hb : 0 < b) (h : b⁻¹ ≤ 1 - x) :
    Real.exp x ≤ b := by
  have h1 : b⁻¹ ≤ Real.exp (-x) := h.trans (by linarith [Real.add_one_le_exp (-x)])
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg x)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hb.le
  rwa [mul_inv_cancel_left₀ hb.ne', mul_one] at h3

private lemma exp_quarter_le : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 :=
  exp_le_of_one_sub_le_inv (by norm_num) (by norm_num)

private lemma exp_half_le : Real.exp (1 / 2 : ℝ) ≤ 16 / 9 := by
  have h0 : 0 ≤ Real.exp (1 / 4 : ℝ) := Real.exp_nonneg _
  have hsq : Real.exp (1 / 2 : ℝ) = Real.exp (1 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) := by
    rw [← Real.exp_add]
    norm_num
  rw [hsq]
  nlinarith [exp_quarter_le]

private lemma exp_neg_half_le : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 :=
  exp_le_of_one_sub_le_inv (by norm_num) (by norm_num)

private lemma exp_add_exp_neg_le_five_halves {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t + Real.exp (-t) ≤ 5 / 2 := by
  let X := Real.exp t
  let A := Real.exp (1 / 2 : ℝ)
  have hX_pos : 0 < X := Real.exp_pos t
  have hA_pos : 0 < A := Real.exp_pos (1 / 2 : ℝ)
  have hX_ge : 1 ≤ X := Real.one_le_exp ht0
  have hA_ge : 1 ≤ A := Real.one_le_exp (by norm_num)
  have hX_le_A : X ≤ A := Real.exp_le_exp.mpr ht1
  have hdiff : X + X⁻¹ - (A + A⁻¹) = (X - A) * (X * A - 1) / (X * A) := by
    field_simp [hX_pos.ne', hA_pos.ne']
    ring
  have hnum_le : (X - A) * (X * A - 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith)
  have hle_A : X + X⁻¹ ≤ A + A⁻¹ := by
    have hdiv_le : (X - A) * (X * A - 1) / (X * A) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum_le (mul_pos hX_pos hA_pos).le
    linarith
  have hsum_eq : Real.exp t + Real.exp (-t) = X + X⁻¹ := by
    dsimp only [X]
    rw [Real.exp_neg]
  have hA_eq : Real.exp (1 / 2 : ℝ) + Real.exp (-(1 / 2 : ℝ)) = A + A⁻¹ := by
    dsimp only [A]
    rw [Real.exp_neg]
  linarith [exp_half_le, exp_neg_half_le]

private lemma cdf_gaussianReal_zero_one_le_half_add_half {x : ℝ} (hx : 0 ≤ x) :
    cdf (gaussianReal 0 1) x ≤ 1 / 2 + x / 2 := by
  have hu : 0 ≤ x / √2 := div_nonneg hx (Real.sqrt_nonneg 2)
  have hint_fn : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2) := by fun_prop
  have hint : ∫ t in (0 : ℝ)..(x / √2), Real.exp (-t ^ 2) ≤ x / √2 := by
    calc ∫ t in (0 : ℝ)..(x / √2), Real.exp (-t ^ 2)
        ≤ ∫ _t in (0 : ℝ)..(x / √2), (1 : ℝ) := by
          refine intervalIntegral.integral_mono_on hu (hint_fn.intervalIntegrable _ _)
            intervalIntegrable_const fun t _ ↦ ?_
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr (by nlinarith)
      _ = x / √2 := by simp
  have hpi : √2 ≤ √Real.pi := Real.sqrt_le_sqrt Real.two_le_pi
  have herf : TauCeti.Real.erf (x / √2) ≤ x := by
    rw [TauCeti.Real.erf_def]
    have hmul := mul_le_mul_of_nonneg_left hint (by positivity : 0 ≤ 2 / √Real.pi)
    have hcoef : 2 / √Real.pi * (x / √2) ≤ x := by
      have hdiv : √2 / √Real.pi ≤ 1 := (div_le_one (Real.sqrt_pos.mpr Real.pi_pos)).mpr hpi
      have h2div : (2 : ℝ) / √2 = √2 :=
        (div_eq_iff (Real.sqrt_pos.mpr zero_lt_two).ne').mpr
          (Real.mul_self_sqrt zero_le_two).symm
      have heq : 2 / √Real.pi * (x / √2) = (√2 / √Real.pi) * x := by
        calc 2 / √Real.pi * (x / √2)
            = ((2 : ℝ) / √2) / √Real.pi * x := by ring
          _ = (√2 / √Real.pi) * x := by rw [h2div]
      rw [heq]
      exact mul_le_of_le_one_left hx hdiv
    exact hmul.trans hcoef
  rw [TauCeti.Probability.cdf_gaussianReal_zero_one]
  linarith

/-- Under the classical Dwork--Roth noise bound $\sigma \ge \frac{d}{\varepsilon}\sqrt{2\ln(5 /
(4\delta))}$ for $\varepsilon, \delta \in (0, 1)$ and $d > 0$, the Gaussian bad-region probability
satisfies `gaussianBadRegionProb ε d σ ≤ δ`. -/
theorem gaussianBadRegionProb_le_of_dwork_roth {ε δ d σ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hd : 0 < d) (hσ : 0 < σ)
    (hcal : d * √(2 * Real.log (5 / (4 * δ))) / ε ≤ σ) :
    gaussianBadRegionProb ε d σ ≤ δ := by
  have h54_gt_one : 1 < 5 / (4 * δ) := (one_lt_div (by positivity)).mpr (by linarith)
  have hlog_pos : 0 < Real.log (5 / (4 * δ)) := Real.log_pos h54_gt_one
  let c := √(2 * Real.log (5 / (4 * δ)))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 = 2 * Real.log (5 / (4 * δ)) := Real.sq_sqrt (by positivity)
  let s := ε * σ / d
  let r := d / (2 * σ)
  have hr_pos : 0 < r := by positivity
  have hs_ge_c : c ≤ s := by
    have h1 : d * c ≤ σ * ε := (div_le_iff₀ hε0).mp hcal
    exact (le_div_iff₀ hd).mpr (by linarith)
  have hs_pos : 0 < s := hc_pos.trans_le hs_ge_c
  have hsr : s * r = ε / 2 := by
    dsimp only [s, r]
    field_simp [hd.ne', hσ.ne']
  have harg1 : -(ε * σ / d) + d / (2 * σ) = -(s - r) := by ring
  have harg2 : -(ε * σ / d) - d / (2 * σ) = -(s + r) := by ring
  rw [gaussianBadRegionProb_apply, harg1, harg2]
  by_cases hsr_sign : 0 ≤ s - r
  · have h1 := cdf_gaussianReal_zero_one_neg_le_half_exp hsr_sign
    have h2 := cdf_gaussianReal_zero_one_neg_le_half_exp (by linarith : 0 ≤ s + r)
    have hexp_c : Real.exp (-(c ^ 2 / 2)) = 4 * δ / 5 := by
      have heq : -(c ^ 2 / 2) = -Real.log (5 / (4 * δ)) := by rw [hc_sq]; ring
      rw [heq, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have hc2 : c ^ 2 ≤ s ^ 2 := sq_le_sq' (by linarith) hs_ge_c
    have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
    have h_upper1 : Real.exp (-((s - r) ^ 2 / 2)) ≤
        Real.exp (-(c ^ 2 / 2)) * Real.exp (ε / 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hexp_id : -((s - r) ^ 2 / 2) = -(s ^ 2 / 2) - r ^ 2 / 2 + s * r := by ring
      linarith
    have h_upper2 : Real.exp (-((s + r) ^ 2 / 2)) ≤
        Real.exp (-(c ^ 2 / 2)) * Real.exp (-(ε / 2)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hexp_id : -((s + r) ^ 2 / 2) = -(s ^ 2 / 2) - r ^ 2 / 2 - s * r := by ring
      linarith
    have hcosh : Real.exp (ε / 2) + Real.exp (-(ε / 2)) ≤ 5 / 2 :=
      exp_add_exp_neg_le_five_halves (by linarith) (by linarith)
    calc cdf (gaussianReal 0 1) (-(s - r)) + cdf (gaussianReal 0 1) (-(s + r))
        ≤ (1 / 2 : ℝ) * (Real.exp (-((s - r) ^ 2 / 2)) +
            Real.exp (-((s + r) ^ 2 / 2))) := by linarith
      _ ≤ (1 / 2 : ℝ) * (Real.exp (-(c ^ 2 / 2)) *
            (Real.exp (ε / 2) + Real.exp (-(ε / 2)))) := by
          have hsum := add_le_add h_upper1 h_upper2
          linarith
      _ ≤ (1 / 2 : ℝ) * ((4 * δ / 5) * (5 / 2)) := by
          rw [hexp_c]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hcosh (by positivity)) (by norm_num)
      _ = δ := by ring
  · push Not at hsr_sign
    have hs_lt_r : s < r := by linarith
    have hs_sq_lt : s ^ 2 < 1 / 2 := by
      have hmul_lt : s * s < s * r := mul_lt_mul_of_pos_left hs_lt_r hs_pos
      linarith [show s ^ 2 = s * s by ring]
    have hc2 : c ^ 2 ≤ s ^ 2 := sq_le_sq' (by linarith) hs_ge_c
    have hlog_lt : Real.log (5 / (4 * δ)) < 1 / 4 := by linarith [hc_sq]
    have h54_lt : 5 / (4 * δ) < 4 / 3 := by
      have hexp := Real.exp_lt_exp.mpr hlog_lt
      rw [Real.exp_log (by positivity)] at hexp
      exact hexp.trans_le exp_quarter_le
    have hδ_gt : 15 / 16 < δ := by
      have hmul := (div_lt_iff₀ (by positivity : 0 < 4 * δ)).mp h54_lt
      linarith
    have hexp_fifth : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 :=
      exp_le_of_one_sub_le_inv (by norm_num) (by norm_num)
    have hlog_gt : 1 / 5 < Real.log (5 / (4 * δ)) := by
      have h54_gt : (5 / 4 : ℝ) < 5 / (4 * δ) := by
        rw [div_lt_div_iff_of_pos_left (by norm_num) (by norm_num) (by positivity)]
        linarith
      exact (Real.lt_log_iff_exp_lt (by positivity)).mpr (hexp_fifth.trans_lt h54_gt)
    have hs_gt : 3 / 5 < s := by
      have hs2 : (3 / 5 : ℝ) ^ 2 < s ^ 2 := by linarith [hc_sq]
      exact lt_of_pow_lt_pow_left₀ 2 hs_pos.le hs2
    have hr_lt : r < 5 / 6 := by
      have hmul_gt : (3 / 5 : ℝ) * r < s * r := mul_lt_mul_of_pos_right hs_gt hr_pos
      linarith
    have hterm1 : cdf (gaussianReal 0 1) (-(s - r)) < 5 / 8 := by
      have heq : -(s - r) = r - s := by ring
      rw [heq]
      exact (cdf_gaussianReal_zero_one_le_half_add_half (by linarith)).trans_lt (by linarith)
    have hsr_sum_gt : 6 / 5 < s + r := by linarith
    have hexp_twothirds : Real.exp (-(2 / 3 : ℝ)) ≤ 3 / 5 :=
      exp_le_of_one_sub_le_inv (by norm_num) (by norm_num)
    have hterm2 : cdf (gaussianReal 0 1) (-(s + r)) ≤ 3 / 10 := by
      have h2 := cdf_gaussianReal_zero_one_neg_le_half_exp (by linarith : 0 ≤ s + r)
      have hsq_gt : (6 / 5 : ℝ) ^ 2 < (s + r) ^ 2 :=
        pow_lt_pow_left₀ hsr_sum_gt (by norm_num) (by norm_num)
      have hsq : 2 / 3 < (s + r) ^ 2 / 2 := by linarith
      have hexp_le : Real.exp (-((s + r) ^ 2 / 2)) ≤ 3 / 5 :=
        (Real.exp_le_exp.mpr (by linarith)).trans hexp_twothirds
      linarith
    linarith

section DworkRothEuclidean

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Classical Dwork--Roth Gaussian mechanism theorem (probabilistic form): for $\varepsilon,
\delta \in (0, 1)$ and $\sigma \ge \frac{\Delta}{\varepsilon}\sqrt{2\ln(5 / (4\delta))}$ with
$\sigma > 0$, any two shifted isotropic Gaussians with $\|\mu_1 - \mu_2\| \le \Delta$ are
symmetrically $(\varepsilon, \delta)$-probabilistically indistinguishable. -/
theorem isProbIndistinguishable_isotropicGaussian_of_dwork_roth {ε δ Δ σ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hσ : 0 < σ)
    (hcal : Δ * √(2 * Real.log (5 / (4 * δ))) / ε ≤ σ)
    {μ₁ μ₂ : EuclideanSpace ℝ I} (hμ : ‖μ₁ - μ₂‖ ≤ Δ) :
    IsProbIndistinguishable ε δ (isotropicGaussian μ₁ σ) (isotropicGaussian μ₂ σ) := by
  by_cases heq : μ₁ = μ₂
  · subst heq
    exact isProbIndistinguishable_refl (isotropicGaussian μ₁ σ) hε0.le hδ0.le
  · rw [isProbIndistinguishable_isotropicGaussian_iff hε0.le hσ heq]
    have hd : 0 < ‖μ₁ - μ₂‖ := norm_sub_pos_iff.mpr heq
    have hcal_d : ‖μ₁ - μ₂‖ * √(2 * Real.log (5 / (4 * δ))) / ε ≤ σ := by
      refine (div_le_div_of_nonneg_right ?_ hε0.le).trans hcal
      exact mul_le_mul_of_nonneg_right hμ (Real.sqrt_nonneg _)
    exact gaussianBadRegionProb_le_of_dwork_roth hε0 hε1 hδ0 hδ1 hd hσ hcal_d

/-- Classical Dwork--Roth Gaussian mechanism theorem (approximate form): under the Dwork--Roth
noise calibration, `IsApproxIndistinguishable ε δ (isotropicGaussian μ₁ σ)
(isotropicGaussian μ₂ σ)` holds whenever $\|\mu_1 - \mu_2\| \le \Delta$. -/
theorem isApproxIndistinguishable_isotropicGaussian_of_dwork_roth {ε δ Δ σ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hσ : 0 < σ)
    (hcal : Δ * √(2 * Real.log (5 / (4 * δ))) / ε ≤ σ)
    {μ₁ μ₂ : EuclideanSpace ℝ I} (hμ : ‖μ₁ - μ₂‖ ≤ Δ) :
    IsApproxIndistinguishable ε δ (isotropicGaussian μ₁ σ) (isotropicGaussian μ₂ σ) :=
  (isProbIndistinguishable_isotropicGaussian_of_dwork_roth
    hε0 hε1 hδ0 hδ1 hσ hcal hμ).isApproxIndistinguishable

end DworkRothEuclidean

section DatasetMechanism

/-- A vector-valued query $f : (\mathrm{Fin}\,n \to Z) \to \mathrm{EuclideanSpace}\,\mathbb{R}\,I$
has $\ell_2$-sensitivity at most $\Delta$ if $\|f(S) - f(S')\| \le \Delta$ for all adjacent
datasets $S, S'$. -/
def HasL2Sensitivity {Z I : Type*} [Fintype I] {n : ℕ}
    (f : (Fin n → Z) → EuclideanSpace ℝ I) (Δ : ℝ) : Prop :=
  ∀ S S' : Fin n → Z, AdjacentDatasets S S' → ‖f S - f S'‖ ≤ Δ

/-- Unfolding formula for `InformationTheory.HasL2Sensitivity`. -/
theorem hasL2Sensitivity_def {Z I : Type*} [Fintype I] {n : ℕ}
    (f : (Fin n → Z) → EuclideanSpace ℝ I) (Δ : ℝ) :
    HasL2Sensitivity f Δ =
      (∀ S S' : Fin n → Z, AdjacentDatasets S S' → ‖f S - f S'‖ ≤ Δ) := by rfl

@[simp, grind =] theorem hasL2Sensitivity_iff {Z I : Type*} [Fintype I] {n : ℕ}
    (f : (Fin n → Z) → EuclideanSpace ℝ I) (Δ : ℝ) :
    HasL2Sensitivity f Δ ↔
      ∀ S S' : Fin n → Z, AdjacentDatasets S S' → ‖f S - f S'‖ ≤ Δ := by rfl

/-- Dataset-level Gaussian mechanism theorem: if $f$ has $\ell_2$-sensitivity at most $\Delta$,
then for $\varepsilon, \delta \in (0, 1)$ and $\sigma \ge \frac{\Delta}{\varepsilon}\sqrt{2\ln(5 /
(4\delta))}$ with $\sigma > 0$, `fun S ↦ isotropicGaussian (f S) σ` is
$(\varepsilon, \delta)$-differentially private. -/
theorem isDifferentiallyPrivate_isotropicGaussian {Z I : Type*} [Fintype I] [DecidableEq I]
    {n : ℕ} {f : (Fin n → Z) → EuclideanSpace ℝ I} {ε δ Δ σ : ℝ}
    (hf : HasL2Sensitivity f Δ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hσ : 0 < σ)
    (hcal : Δ * √(2 * Real.log (5 / (4 * δ))) / ε ≤ σ) :
    IsDifferentiallyPrivate (fun S ↦ isotropicGaussian (f S) σ) ε δ := by
  rw [isDifferentiallyPrivate_iff]
  exact fun S S' hAdj ↦ isApproxIndistinguishable_isotropicGaussian_of_dwork_roth
    hε0 hε1 hδ0 hδ1 hσ hcal (hf S S' hAdj)

end DatasetMechanism

section SharpnessCounterexamples

/-- Distinct shifted isotropic Gaussian distributions never satisfy pure $(\varepsilon, 0)$
approximate indistinguishability for any $\varepsilon \in \mathbb{R}$ and $\sigma > 0$. -/
theorem not_isApproxIndistinguishable_isotropicGaussian_zero {I : Type*} [Fintype I]
    [DecidableEq I] (ε : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {μ₁ μ₂ : EuclideanSpace ℝ I} (hμ : μ₁ ≠ μ₂) :
    ¬ IsApproxIndistinguishable ε 0 (isotropicGaussian μ₁ σ) (isotropicGaussian μ₂ σ) := by
  rw [isApproxIndistinguishable_isotropicGaussian_iff ε 0 hσ hμ, not_le]
  exact gaussianAnalyticalSlack_pos ε (norm_sub_pos_iff.mpr hμ) hσ

/-- Canonical 1-dimensional Boolean counting query on two samples:
$f(S) = (S_0 + S_1) \in \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,1)$. -/
noncomputable def boolCountQuery (S : Fin 2 → Bool) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ ∑ j : Fin 2, if S j then (1 : ℝ) else 0

/-- Unapplied unfolding formula for `InformationTheory.boolCountQuery`. -/
theorem boolCountQuery_def :
    boolCountQuery = fun S : Fin 2 → Bool ↦
      WithLp.toLp 2 fun _ ↦ ∑ j : Fin 2, if S j then (1 : ℝ) else 0 := by rfl

@[simp, grind =] theorem boolCountQuery_apply (S : Fin 2 → Bool) (i : Fin 1) :
    boolCountQuery S i = ∑ j : Fin 2, if S j then (1 : ℝ) else 0 := by rfl

/-- `boolCountQuery` has $\ell_2$-sensitivity $1$. -/
theorem hasL2Sensitivity_boolCountQuery : HasL2Sensitivity boolCountQuery 1 := by
  intro S S' hAdj
  rw [adjacentDatasets_iff] at hAdj
  obtain ⟨i₀, hEq⟩ := hAdj
  rw [EuclideanSpace.norm_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, WithLp.ofLp_sub,
    Pi.sub_apply, boolCountQuery_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  fin_cases i₀
  · have h1 : S 1 = S' 1 := hEq 1 (by decide)
    rw [Fin.sum_univ_two, Fin.sum_univ_two, h1]
    cases S 0 <;> cases S' 0 <;> norm_num
  · have h0 : S 0 = S' 0 := hEq 0 (by decide)
    rw [Fin.sum_univ_two, Fin.sum_univ_two, h0]
    cases S 1 <;> cases S' 1 <;> norm_num

private lemma adjacent_witness_boolCountQuery :
    ∃ S₁ S₀ : Fin 2 → Bool,
      AdjacentDatasets S₁ S₀ ∧ ‖boolCountQuery S₁ - boolCountQuery S₀‖ = 1 := by
  refine ⟨fun j ↦ j = 0, fun _ ↦ false, ?_, ?_⟩
  · rw [adjacentDatasets_iff]
    exact ⟨0, fun i hi ↦ by simp [hi]⟩
  · rw [EuclideanSpace.norm_eq]
    simp

/-- Sharpness witness (no pure DP): for every $\varepsilon \in \mathbb{R}$ and $\sigma > 0$, the
Gaussian mechanism on `boolCountQuery` fails pure $(\varepsilon, 0)$-differential privacy. -/
theorem not_isDifferentiallyPrivate_boolCountQuery_zero (ε : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ¬ IsDifferentiallyPrivate (fun S ↦ isotropicGaussian (boolCountQuery S) σ) ε 0 := by
  rw [isDifferentiallyPrivate_iff]
  intro hDP
  obtain ⟨S₁, S₀, hAdj, hnorm⟩ := adjacent_witness_boolCountQuery
  have hne : boolCountQuery S₁ ≠ boolCountQuery S₀ := fun h ↦ by
    simp [h] at hnorm
  exact not_isApproxIndistinguishable_isotropicGaussian_zero ε hσ hne (hDP S₁ S₀ hAdj)

/-- Sharpness witness (insufficient noise scale): at $\varepsilon = 1 / 2$, $\delta = 1 / 4$, and
$\sigma = 1 / 4$, the Gaussian mechanism on `boolCountQuery` fails
$(1 / 2, 1 / 4)$-differential privacy. -/
theorem not_isDifferentiallyPrivate_boolCountQuery_small_sigma :
    ¬ IsDifferentiallyPrivate
        (fun S ↦ isotropicGaussian (boolCountQuery S) (1 / 4)) (1 / 2) (1 / 4) := by
  rw [isDifferentiallyPrivate_iff]
  intro hDP
  obtain ⟨S₁, S₀, hAdj, hnorm⟩ := adjacent_witness_boolCountQuery
  have hne : boolCountQuery S₁ ≠ boolCountQuery S₀ := fun h ↦ by
    simp [h] at hnorm
  have hslack : gaussianAnalyticalSlack (1 / 2) 1 (1 / 4) ≤ 1 / 4 := by
    have h := (isApproxIndistinguishable_isotropicGaussian_iff
      (1 / 2) (1 / 4) (by norm_num : (0 : ℝ) < 1 / 4) hne).mp (hDP S₁ S₀ hAdj)
    rwa [hnorm] at h
  have harg1 : -((1 / 2 : ℝ) * (1 / 4) / 1) + 1 / (2 * (1 / 4 : ℝ)) = 15 / 8 := by norm_num
  have harg2 : -((1 / 2 : ℝ) * (1 / 4) / 1) - 1 / (2 * (1 / 4 : ℝ)) = -(17 / 8 : ℝ) := by
    norm_num
  have hphi_lower : (4 / 5 : ℝ) ≤ cdf (gaussianReal 0 1) (15 / 8) := by
    have hneg := cdf_gaussianReal_zero_one_neg_le_half_exp (by norm_num : (0 : ℝ) ≤ 15 / 8)
    have h2 : Real.exp (-(3 / 2 : ℝ)) ≤ 2 / 5 :=
      exp_le_of_one_sub_le_inv (by norm_num) (by norm_num)
    have hexp_le : Real.exp (-((15 / 8 : ℝ) ^ 2 / 2)) ≤ 2 / 5 :=
      (Real.exp_le_exp.mpr (by norm_num)).trans h2
    have hsym := TauCeti.Probability.cdf_gaussianReal_zero_one_neg (15 / 8)
    linarith
  have hphi_upper : Real.exp (1 / 2 : ℝ) * cdf (gaussianReal 0 1) (-(17 / 8 : ℝ)) ≤ 2 / 9 := by
    have hneg := cdf_gaussianReal_zero_one_neg_le_half_exp (by norm_num : (0 : ℝ) ≤ 17 / 8)
    have he1 : Real.exp (-1 : ℝ) ≤ 1 / 2 :=
      exp_le_of_one_sub_le_inv (by norm_num) (by norm_num)
    have h2 : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
      have hsq : Real.exp (-2 : ℝ) = Real.exp (-1 : ℝ) * Real.exp (-1 : ℝ) := by
        rw [← Real.exp_add]; norm_num
      rw [hsq]
      nlinarith [Real.exp_nonneg (-1 : ℝ)]
    have hexp_le : Real.exp (-((17 / 8 : ℝ) ^ 2 / 2)) ≤ 1 / 4 :=
      (Real.exp_le_exp.mpr (by norm_num)).trans h2
    have hcdf_le : cdf (gaussianReal 0 1) (-(17 / 8 : ℝ)) ≤ 1 / 8 := by linarith
    have hcdf_nn : 0 ≤ cdf (gaussianReal 0 1) (-(17 / 8 : ℝ)) :=
      (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).le
    nlinarith [exp_half_le, Real.exp_pos (1 / 2 : ℝ)]
  rw [gaussianAnalyticalSlack_apply, harg1, harg2] at hslack
  linarith

end SharpnessCounterexamples

end ClassicalGaussianMechanism

end InformationTheory
