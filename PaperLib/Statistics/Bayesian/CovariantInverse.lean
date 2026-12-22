module

public import PaperLib.Statistics.Bayesian.HilbertInverse

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density

/-!
# Covariant Bayesian Inverse Problems and Kullback–Leibler Stability

Finite-dimensional covariant Gaussian-misfit Bayesian inverse problems on Euclidean observation
spaces with positive-definite noise covariance matrices $\Gamma$, bridging to
`ProbabilityTheory.gibbsPosterior` and `InformationTheory.klDiv`.

## Main declarations

* `ProbabilityTheory.covMisfitPotential`, `ProbabilityTheory.covMisfitLikelihood`,
  `ProbabilityTheory.covPosteriorPartition`, `ProbabilityTheory.covPosteriorDensity`,
  `ProbabilityTheory.covPosterior`: covariant quadratic Gaussian misfit potential
  $\Phi_{\Gamma, y, G}(\theta) = \frac{1}{2}\langle y - G(\theta),
  \Gamma^{-1}(y - G(\theta))\rangle$, likelihood, normalizing constant, posterior density, and
  posterior measure, together with isotropic specialization
  `ProbabilityTheory.covMisfitPotential_smul_one_eq` and measurability and continuity API.
* `ProbabilityTheory.integrable_covMisfitLikelihood`,
  `ProbabilityTheory.covPosteriorPartition_pos`,
  `ProbabilityTheory.covPosteriorPartition_le_one`,
  `ProbabilityTheory.isProbabilityMeasure_covPosterior`: unconditional posterior well-posedness for
  arbitrary measurable forward maps $G$ under a probability prior $\pi_0$ and positive-definite
  noise covariance $\Gamma$.
* `ProbabilityTheory.norm_inv_toEuclideanLin_le_of_le_eigenvalues`,
  `ProbabilityTheory.covMinEigenvalue`, `ProbabilityTheory.covMinEigenvalue_pos`,
  `ProbabilityTheory.norm_inv_toEuclideanLin_le`,
  `ProbabilityTheory.abs_covMisfitPotential_sub_le`: spectral precision operator-norm bound via
  the minimum eigenvalue of $\Gamma$ and symmetric Cauchy–Schwarz misfit difference bound.
* `ProbabilityTheory.abs_covPosteriorPartition_sub_le`,
  `ProbabilityTheory.klDiv_covPosterior_ne_top`,
  `ProbabilityTheory.toReal_klDiv_covPosterior_le_of_bounds`,
  `ProbabilityTheory.klDiv_covPosterior_le_of_bounds`: quantitative $L^2(\pi_0)$ Lipschitz
  stability of partition functions and non-asymptotic Kullback–Leibler divergence bounds between
  covariant posteriors.
* `ProbabilityTheory.exists_klDiv_covPosterior_le_of_tendsto`,
  `ProbabilityTheory.klDiv_covPosterior_prior_eq`,
  `ProbabilityTheory.klDiv_covPosterior_prior_ne_top`,
  `ProbabilityTheory.klDiv_covPosterior_prior_le`: uniform $L^2(\pi_0)$ posterior KL convergence
  rates along forward-model approximations and prior-to-posterior relative entropy bounds.
* `ProbabilityTheory.exists_covPosterior_klDiv_rate_witness`: concrete nontrivial witness on
  $\mathbb{R}^2$ with standard Gaussian prior and non-diagonal positive-definite $2 \times 2$
  covariance matrix.

## References

* Terrence Alsup, Luca Venturi, Benjamin Peherstorfer, *Multilevel Stein variational gradient
  descent with applications to Bayesian inverse problems*, arXiv:2104.01945 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Filter InformationTheory Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace ProbabilityTheory

/-! ### Covariant Gaussian misfit potential, likelihood, and posterior -/

section Defs

variable {Θ ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The covariant Gaussian-misfit negative log-likelihood potential
$\Phi_{\Gamma, y, G}(\theta) = \frac{1}{2}\langle y - G(\theta), \Gamma^{-1}(y - G(\theta))\rangle$
for noise covariance matrix `Γ : Matrix ι ι ℝ`, observation `y : EuclideanSpace ℝ ι`, and
forward map `G : Θ → EuclideanSpace ℝ ι`. -/
noncomputable def covMisfitPotential (Γ : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι)
    (G : Θ → EuclideanSpace ℝ ι) (θ : Θ) : ℝ :=
  2⁻¹ * ⟪y - G θ, Γ⁻¹.toEuclideanLin (y - G θ)⟫_ℝ

/-- Unfolding equation for `ProbabilityTheory.covMisfitPotential`. -/
theorem covMisfitPotential_def (Γ : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι)
    (G : Θ → EuclideanSpace ℝ ι) :
    covMisfitPotential Γ y G =
      fun θ ↦ 2⁻¹ * ⟪y - G θ, Γ⁻¹.toEuclideanLin (y - G θ)⟫_ℝ := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.covMisfitPotential`. -/
@[simp, grind =]
theorem covMisfitPotential_apply (Γ : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι)
    (G : Θ → EuclideanSpace ℝ ι) (θ : Θ) :
    covMisfitPotential Γ y G θ =
      2⁻¹ * ⟪y - G θ, Γ⁻¹.toEuclideanLin (y - G θ)⟫_ℝ := by rfl

/-- Nonnegativity of `ProbabilityTheory.covMisfitPotential` for positive-definite covariance
`Γ`. -/
theorem covMisfitPotential_nonneg {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosDef)
    (y : EuclideanSpace ℝ ι) (G : Θ → EuclideanSpace ℝ ι) (θ : Θ) :
    0 ≤ covMisfitPotential Γ y G θ := by
  rw [covMisfitPotential_apply]
  refine mul_nonneg (by positivity) ?_
  have hinner : ⟪y - G θ, Γ⁻¹.toEuclideanLin (y - G θ)⟫_ℝ =
      star (y - G θ).ofLp ⬝ᵥ (Γ⁻¹ *ᵥ (y - G θ).ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, Matrix.toLpLin_apply]
  rw [hinner]
  exact hΓ.inv.posSemidef.dotProduct_mulVec_nonneg _

/-- Continuity of `ProbabilityTheory.covMisfitPotential` for a continuous forward map `G`. -/
@[fun_prop]
theorem continuous_covMisfitPotential [TopologicalSpace Θ] (Γ : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) {G : Θ → EuclideanSpace ℝ ι} (hG : Continuous G) :
    Continuous (covMisfitPotential Γ y G) := by
  rw [covMisfitPotential_def]
  have hlin : Continuous (Γ⁻¹.toEuclideanLin : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) :=
    LinearMap.continuous_of_finiteDimensional _
  exact continuous_const.mul ((continuous_const.sub hG).inner (hlin.comp (continuous_const.sub hG)))

/-- Measurability of `ProbabilityTheory.covMisfitPotential` for a measurable forward map `G`. -/
@[fun_prop]
theorem measurable_covMisfitPotential [MeasurableSpace Θ] (Γ : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) {G : Θ → EuclideanSpace ℝ ι} (hG : Measurable G) :
    Measurable (covMisfitPotential Γ y G) :=
  (continuous_covMisfitPotential Γ y continuous_id).measurable.comp hG

/-- Specialization of `ProbabilityTheory.covMisfitPotential` to isotropic covariance
`Γ = (σ ^ 2) • 1` with `σ ≠ 0`, recovering `ProbabilityTheory.gaussianMisfitPotential`. -/
theorem covMisfitPotential_smul_one_eq {σ : ℝ} (hσ : σ ≠ 0) (y : EuclideanSpace ℝ ι)
    (G : Θ → EuclideanSpace ℝ ι) (θ : Θ) :
    covMisfitPotential ((σ ^ 2) • (1 : Matrix ι ι ℝ)) y G θ =
      gaussianMisfitPotential σ G y θ := by
  have hdiag : (σ ^ 2) • (1 : Matrix ι ι ℝ) = Matrix.diagonal (fun _ ↦ σ ^ 2) := by
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  have hinv : ((σ ^ 2) • (1 : Matrix ι ι ℝ))⁻¹ = Matrix.diagonal (fun _ ↦ (σ ^ 2)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hdiag, Matrix.diagonal_mul_diagonal]
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply, mul_inv_cancel₀ (pow_ne_zero 2 hσ)]
  have hlin : ((σ ^ 2) • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (y - G θ) =
      (σ ^ 2)⁻¹ • (y - G θ) := by
    rw [hinv]
    apply PiLp.ext
    intro i
    simp [Matrix.toLpLin_apply]
  rw [covMisfitPotential_apply, hlin, inner_smul_right, real_inner_self_eq_norm_sq,
    gaussianMisfitPotential_apply]
  field_simp [hσ]

/-- The unnormalized covariant Gaussian-misfit likelihood
$L_{\Gamma, y, G}(\theta) = \exp(-\Phi_{\Gamma, y, G}(\theta))$. -/
noncomputable def covMisfitLikelihood (Γ : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι)
    (G : Θ → EuclideanSpace ℝ ι) (θ : Θ) : ℝ :=
  Real.exp (-covMisfitPotential Γ y G θ)

/-- Unfolding equation for `ProbabilityTheory.covMisfitLikelihood`. -/
theorem covMisfitLikelihood_def (Γ : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι)
    (G : Θ → EuclideanSpace ℝ ι) :
    covMisfitLikelihood Γ y G = fun θ ↦ Real.exp (-covMisfitPotential Γ y G θ) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.covMisfitLikelihood`. -/
@[simp, grind =]
theorem covMisfitLikelihood_apply (Γ : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι)
    (G : Θ → EuclideanSpace ℝ ι) (θ : Θ) :
    covMisfitLikelihood Γ y G θ = Real.exp (-covMisfitPotential Γ y G θ) := by rfl

/-- Positivity of `ProbabilityTheory.covMisfitLikelihood`. -/
theorem covMisfitLikelihood_pos (Γ : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι)
    (G : Θ → EuclideanSpace ℝ ι) (θ : Θ) :
    0 < covMisfitLikelihood Γ y G θ := Real.exp_pos _

/-- Upper bound `covMisfitLikelihood Γ y G θ ≤ 1` when `Γ` is positive definite. -/
theorem covMisfitLikelihood_le_one {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosDef)
    (y : EuclideanSpace ℝ ι) (G : Θ → EuclideanSpace ℝ ι) (θ : Θ) :
    covMisfitLikelihood Γ y G θ ≤ 1 := by
  rw [covMisfitLikelihood_apply, Real.exp_le_one_iff, neg_nonpos]
  exact covMisfitPotential_nonneg hΓ y G θ

/-- Continuity of `ProbabilityTheory.covMisfitLikelihood` for a continuous forward map `G`. -/
@[fun_prop]
theorem continuous_covMisfitLikelihood [TopologicalSpace Θ] (Γ : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) {G : Θ → EuclideanSpace ℝ ι} (hG : Continuous G) :
    Continuous (covMisfitLikelihood Γ y G) := by
  rw [covMisfitLikelihood_def]
  exact Real.continuous_exp.comp (continuous_covMisfitPotential Γ y hG).neg

/-- Measurability of `ProbabilityTheory.covMisfitLikelihood` for a measurable forward map `G`. -/
@[fun_prop]
theorem measurable_covMisfitLikelihood [MeasurableSpace Θ] (Γ : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) {G : Θ → EuclideanSpace ℝ ι} (hG : Measurable G) :
    Measurable (covMisfitLikelihood Γ y G) := by
  rw [covMisfitLikelihood_def]
  exact (measurable_covMisfitPotential Γ y hG).neg.exp

end Defs

section PosteriorDefs

variable {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι] [DecidableEq ι]

/-- The normalizing partition function
$Z_{\pi_0}(\Gamma, y, G) = \int_\Theta \exp(-\Phi_{\Gamma, y, G}(\theta))\,\mathrm{d}\pi_0(\theta)$
of the covariant Gaussian-misfit posterior. -/
noncomputable def covPosteriorPartition (π₀ : Measure Θ) (Γ : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) (G : Θ → EuclideanSpace ℝ ι) : ℝ :=
  gibbsPartition π₀ (covMisfitPotential Γ y G)

/-- Unfolding equation for `ProbabilityTheory.covPosteriorPartition`. -/
theorem covPosteriorPartition_def (π₀ : Measure Θ) (Γ : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) (G : Θ → EuclideanSpace ℝ ι) :
    covPosteriorPartition π₀ Γ y G = gibbsPartition π₀ (covMisfitPotential Γ y G) := by rfl

/-- Integral representation of `ProbabilityTheory.covPosteriorPartition` in terms of
`ProbabilityTheory.covMisfitLikelihood`. -/
theorem covPosteriorPartition_eq_integral (π₀ : Measure Θ) (Γ : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) (G : Θ → EuclideanSpace ℝ ι) :
    covPosteriorPartition π₀ Γ y G = ∫ θ, covMisfitLikelihood Γ y G θ ∂π₀ := by
  rw [covPosteriorPartition_def, gibbsPartition_eq_integral]
  rfl

/-- Evaluation of `ProbabilityTheory.covPosteriorPartition` as an exponential integral. -/
@[simp, grind =]
theorem covPosteriorPartition_apply (π₀ : Measure Θ) (Γ : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) (G : Θ → EuclideanSpace ℝ ι) :
    covPosteriorPartition π₀ Γ y G = ∫ θ, Real.exp (-covMisfitPotential Γ y G θ) ∂π₀ :=
  gibbsPartition_eq_integral π₀ (covMisfitPotential Γ y G)

/-- The normalized covariant Gaussian-misfit posterior density relative to `π₀`. -/
noncomputable def covPosteriorDensity (π₀ : Measure Θ) (Γ : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) (G : Θ → EuclideanSpace ℝ ι) (θ : Θ) : ℝ :=
  gibbsDensity π₀ (covMisfitPotential Γ y G) θ

/-- Unfolding equation for `ProbabilityTheory.covPosteriorDensity`. -/
theorem covPosteriorDensity_def (π₀ : Measure Θ) (Γ : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) (G : Θ → EuclideanSpace ℝ ι) :
    covPosteriorDensity π₀ Γ y G = gibbsDensity π₀ (covMisfitPotential Γ y G) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.covPosteriorDensity`. -/
@[simp, grind =]
theorem covPosteriorDensity_apply (π₀ : Measure Θ) (Γ : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) (G : Θ → EuclideanSpace ℝ ι) (θ : Θ) :
    covPosteriorDensity π₀ Γ y G θ =
      (covPosteriorPartition π₀ Γ y G)⁻¹ * covMisfitLikelihood Γ y G θ := by
  rw [covPosteriorDensity_def, gibbsDensity_apply, covPosteriorPartition_def,
    covMisfitLikelihood_apply]

/-- Measurability of `ProbabilityTheory.covPosteriorDensity` for a measurable forward map `G`. -/
@[fun_prop]
theorem measurable_covPosteriorDensity (π₀ : Measure Θ) (Γ : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) {G : Θ → EuclideanSpace ℝ ι} (hG : Measurable G) :
    Measurable (covPosteriorDensity π₀ Γ y G) := by
  rw [covPosteriorDensity_def]
  exact measurable_gibbsDensity π₀ (measurable_covMisfitPotential Γ y hG)

/-- Continuity of `ProbabilityTheory.covPosteriorDensity` for a continuous forward map `G`. -/
@[fun_prop]
theorem continuous_covPosteriorDensity [TopologicalSpace Θ] (π₀ : Measure Θ) (Γ : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) {G : Θ → EuclideanSpace ℝ ι} (hG : Continuous G) :
    Continuous (covPosteriorDensity π₀ Γ y G) := by
  rw [covPosteriorDensity_def, gibbsDensity_def]
  exact continuous_weightedGibbsDensity π₀ continuous_const
    (continuous_covMisfitPotential Γ y hG)

/-- The covariant Gaussian-misfit Bayesian posterior measure on `Θ` with prior `π₀`. -/
noncomputable def covPosterior (π₀ : Measure Θ) (Γ : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) (G : Θ → EuclideanSpace ℝ ι) : Measure Θ :=
  gibbsPosterior π₀ (covMisfitPotential Γ y G)

/-- Unfolding equation for `ProbabilityTheory.covPosterior`. -/
theorem covPosterior_def (π₀ : Measure Θ) (Γ : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) (G : Θ → EuclideanSpace ℝ ι) :
    covPosterior π₀ Γ y G = gibbsPosterior π₀ (covMisfitPotential Γ y G) := by rfl

/-- Evaluation of `ProbabilityTheory.covPosterior` on a measurable set. -/
@[simp, grind =]
theorem covPosterior_apply (π₀ : Measure Θ) (Γ : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) (G : Θ → EuclideanSpace ℝ ι) {s : Set Θ} (hs : MeasurableSet s) :
    covPosterior π₀ Γ y G s = ∫⁻ θ in s, ENNReal.ofReal (covPosteriorDensity π₀ Γ y G θ) ∂π₀ :=
  gibbsPosterior_apply π₀ (covMisfitPotential Γ y G) hs

private lemma measurable_uncurry_covMisfitLikelihood (Γ : Matrix ι ι ℝ)
    {G : Θ → EuclideanSpace ℝ ι} (hG : Measurable G) :
    Measurable (fun p : EuclideanSpace ℝ ι × Θ ↦ covMisfitLikelihood Γ p.1 G p.2) := by
  have hlin : Continuous (Γ⁻¹.toEuclideanLin : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) :=
    LinearMap.continuous_of_finiteDimensional _
  have hsub : Measurable (fun p : EuclideanSpace ℝ ι × Θ ↦ p.1 - G p.2) :=
    measurable_fst.sub (hG.comp measurable_snd)
  exact ((continuous_inner.measurable.comp
    (hsub.prodMk (hlin.measurable.comp hsub))).const_mul 2⁻¹).neg.exp

/-- Measurability of the partition function `y ↦ covPosteriorPartition π₀ Γ y G` in the
observation variable `y` for any finite prior `π₀` and measurable forward map `G`. -/
theorem measurable_covPosteriorPartition (π₀ : Measure Θ) [IsFiniteMeasure π₀]
    (Γ : Matrix ι ι ℝ) {G : Θ → EuclideanSpace ℝ ι} (hG : Measurable G) :
    Measurable (fun y : EuclideanSpace ℝ ι ↦ covPosteriorPartition π₀ Γ y G) := by
  have hZeq : (fun y : EuclideanSpace ℝ ι ↦ covPosteriorPartition π₀ Γ y G) =
      fun y ↦ (∫⁻ θ, ENNReal.ofReal (covMisfitLikelihood Γ y G θ) ∂π₀).toReal := by
    ext y
    rw [covPosteriorPartition_eq_integral]
    exact integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun θ ↦ (covMisfitLikelihood_pos Γ y G θ).le)
      (measurable_covMisfitLikelihood Γ y hG).aestronglyMeasurable
  rw [hZeq]
  exact (measurable_uncurry_covMisfitLikelihood Γ hG).ennreal_ofReal.lintegral_prod_right'
    |>.ennreal_toReal

/-- Measurability of the posterior map `y ↦ covPosterior π₀ Γ y G` in the observation variable `y`
for any finite prior `π₀` and measurable forward map `G`. -/
theorem measurable_covPosterior (π₀ : Measure Θ) [IsFiniteMeasure π₀]
    (Γ : Matrix ι ι ℝ) {G : Θ → EuclideanSpace ℝ ι} (hG : Measurable G) :
    Measurable (fun y : EuclideanSpace ℝ ι ↦ covPosterior π₀ Γ y G) := by
  rw [Measure.measurable_measure]
  intro s hs
  have heq : (fun y : EuclideanSpace ℝ ι ↦ covPosterior π₀ Γ y G s) =
      fun y ↦ ENNReal.ofReal (covPosteriorPartition π₀ Γ y G)⁻¹ *
        ∫⁻ θ in s, ENNReal.ofReal (covMisfitLikelihood Γ y G θ) ∂π₀ := by
    ext y
    have hZ_nn : 0 ≤ covPosteriorPartition π₀ Γ y G := by
      rw [covPosteriorPartition_eq_integral]
      exact integral_nonneg fun θ ↦ (covMisfitLikelihood_pos Γ y G θ).le
    rw [covPosterior_apply π₀ Γ y G hs, ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun hs fun θ _ ↦ ?_
    rw [covPosteriorDensity_apply, ENNReal.ofReal_mul (inv_nonneg.mpr hZ_nn)]
  rw [heq]
  exact ((measurable_covPosteriorPartition π₀ Γ hG).inv.ennreal_ofReal).mul
    (measurable_uncurry_covMisfitLikelihood Γ hG).ennreal_ofReal.lintegral_prod_right'

end PosteriorDefs

/-! ### Unconditional posterior well-posedness -/

section WellPosedness

variable {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι] [DecidableEq ι]

/-- Integrability of `ProbabilityTheory.covMisfitLikelihood` under any finite prior `π₀`,
positive-definite noise covariance `Γ`, and measurable forward map `G`. -/
theorem integrable_covMisfitLikelihood {π₀ : Measure Θ} [IsFiniteMeasure π₀]
    {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ ι)
    {G : Θ → EuclideanSpace ℝ ι} (hG : Measurable G) :
    Integrable (covMisfitLikelihood Γ y G) π₀ := by
  refine (integrable_const (1 : ℝ)).mono'
    (measurable_covMisfitLikelihood Γ y hG).aestronglyMeasurable ?_
  filter_upwards with θ
  rw [Real.norm_of_nonneg (covMisfitLikelihood_pos Γ y G θ).le]
  exact covMisfitLikelihood_le_one hΓ y G θ

/-- Strict positivity of the normalizing constant `ProbabilityTheory.covPosteriorPartition` for any
probability prior `π₀`, positive-definite noise covariance `Γ`, and measurable forward map `G`. -/
theorem covPosteriorPartition_pos {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ ι)
    {G : Θ → EuclideanSpace ℝ ι} (hG : Measurable G) :
    0 < covPosteriorPartition π₀ Γ y G := by
  rw [covPosteriorPartition_def]
  exact gibbsPartition_pos (integrable_covMisfitLikelihood hΓ y hG)

/-- Upper bound `covPosteriorPartition π₀ Γ y G ≤ 1` for any probability prior `π₀`,
positive-definite noise covariance `Γ`, and measurable forward map `G`. -/
theorem covPosteriorPartition_le_one {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ ι)
    {G : Θ → EuclideanSpace ℝ ι} (hG : Measurable G) :
    covPosteriorPartition π₀ Γ y G ≤ 1 := by
  rw [covPosteriorPartition_eq_integral]
  calc ∫ θ, covMisfitLikelihood Γ y G θ ∂π₀
      ≤ ∫ _, (1 : ℝ) ∂π₀ :=
        integral_mono (integrable_covMisfitLikelihood hΓ y hG) (integrable_const 1)
          (covMisfitLikelihood_le_one hΓ y G)
    _ = 1 := by simp

/-- Well-posedness of `ProbabilityTheory.covPosterior`: for any probability prior `π₀`,
positive-definite noise covariance `Γ`, and measurable forward map `G`,
`covPosterior π₀ Γ y G` is a probability measure. -/
theorem isProbabilityMeasure_covPosterior {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ ι)
    {G : Θ → EuclideanSpace ℝ ι} (hG : Measurable G) :
    IsProbabilityMeasure (covPosterior π₀ Γ y G) := by
  rw [covPosterior_def]
  exact isProbabilityMeasure_gibbsPosterior (integrable_covMisfitLikelihood hΓ y hG)

end WellPosedness

/-! ### Spectral precision norm bound and misfit Lipschitz bound -/

section SpectralAndMisfitBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Spectral operator-norm bound for the precision matrix `Γ⁻¹`: if every eigenvalue of a
positive-definite matrix `Γ` is at least `γmin > 0`, then
`‖Γ⁻¹.toEuclideanLin v‖ ≤ γmin⁻¹ * ‖v‖` for all `v : EuclideanSpace ℝ ι`. -/
theorem norm_inv_toEuclideanLin_le_of_le_eigenvalues {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosDef)
    {γmin : ℝ} (hγ_pos : 0 < γmin) (hγ_le : ∀ i, γmin ≤ hΓ.isHermitian.eigenvalues i)
    (v : EuclideanSpace ℝ ι) :
    ‖Γ⁻¹.toEuclideanLin v‖ ≤ γmin⁻¹ * ‖v‖ := by
  let b := hΓ.isHermitian.eigenvectorBasis
  have h_inv_comp : ∀ x : EuclideanSpace ℝ ι, Γ⁻¹.toEuclideanLin (Γ.toEuclideanLin x) = x := by
    intro x
    apply WithLp.ofLp_injective 2
    change Γ⁻¹ *ᵥ (Γ *ᵥ x.ofLp) = x.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Γ (IsUnit.mk0 Γ.det hΓ.det_pos.ne'),
      Matrix.one_mulVec]
  have hb_eig : ∀ j : ι,
      Γ⁻¹.toEuclideanLin (b j) = (hΓ.isHermitian.eigenvalues j)⁻¹ • b j := by
    intro j
    have hΓb : Γ.toEuclideanLin (b j) = (hΓ.isHermitian.eigenvalues j) • b j := by
      apply WithLp.ofLp_injective 2
      exact hΓ.isHermitian.mulVec_eigenvectorBasis j
    have heig_ne : hΓ.isHermitian.eigenvalues j ≠ 0 :=
      (lt_of_lt_of_le hγ_pos (hγ_le j)).ne'
    calc Γ⁻¹.toEuclideanLin (b j)
        = (hΓ.isHermitian.eigenvalues j)⁻¹ •
            ((hΓ.isHermitian.eigenvalues j) • Γ⁻¹.toEuclideanLin (b j)) := by
          rw [smul_smul, inv_mul_cancel₀ heig_ne, one_smul]
      _ = (hΓ.isHermitian.eigenvalues j)⁻¹ •
            Γ⁻¹.toEuclideanLin ((hΓ.isHermitian.eigenvalues j) • b j) := by
          rw [map_smul]
      _ = (hΓ.isHermitian.eigenvalues j)⁻¹ • Γ⁻¹.toEuclideanLin (Γ.toEuclideanLin (b j)) := by
          rw [hΓb]
      _ = (hΓ.isHermitian.eigenvalues j)⁻¹ • b j := by
          rw [h_inv_comp]
  let w : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 fun j ↦ b.repr v j * (hΓ.isHermitian.eigenvalues j)⁻¹
  have hv_exp : b.repr.symm w = Γ⁻¹.toEuclideanLin v := by
    have hw_sum : (∑ j : ι, w j • b j) = b.repr.symm w := by
      have hsr := b.sum_repr (b.repr.symm w)
      simpa only [b.repr.apply_symm_apply] using hsr
    rw [← hw_sum]
    conv_rhs => rw [← b.sum_repr v]
    simp_rw [map_sum, map_smul, hb_eig, smul_smul, w]
  have hnorm_v : ‖v‖ ^ 2 = ∑ j : ι, (b.repr v j) ^ 2 := by
    rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  have hnorm_Tv :
      ‖Γ⁻¹.toEuclideanLin v‖ ^ 2 =
        ∑ j : ι, (b.repr v j * (hΓ.isHermitian.eigenvalues j)⁻¹) ^ 2 := by
    rw [← hv_exp, b.repr.symm.norm_map, EuclideanSpace.norm_sq_eq]
    simp only [w, Real.norm_eq_abs, sq_abs]
  have hsq_le : ‖Γ⁻¹.toEuclideanLin v‖ ^ 2 ≤ (γmin⁻¹ * ‖v‖) ^ 2 := by
    rw [hnorm_Tv, mul_pow, hnorm_v, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_pow, mul_comm ((γmin⁻¹) ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hinv_nn : 0 ≤ (hΓ.isHermitian.eigenvalues j)⁻¹ :=
      inv_nonneg.mpr (hγ_pos.le.trans (hγ_le j))
    exact pow_le_pow_left₀ hinv_nn (inv_anti₀ hγ_pos (hγ_le j)) 2
  exact le_of_pow_le_pow_left₀ (by norm_num)
    (mul_nonneg (inv_nonneg.mpr hγ_pos.le) (norm_nonneg v)) hsq_le

/-- The minimum eigenvalue of a positive-definite real matrix `Γ` on a nonempty finite index set. -/
noncomputable def covMinEigenvalue {Γ : Matrix ι ι ℝ} [Nonempty ι] (hΓ : Γ.PosDef) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hΓ.isHermitian.eigenvalues

/-- Unfolding equation for `ProbabilityTheory.covMinEigenvalue`. -/
theorem covMinEigenvalue_def {Γ : Matrix ι ι ℝ} [Nonempty ι] (hΓ : Γ.PosDef) :
    covMinEigenvalue hΓ = Finset.univ.inf' Finset.univ_nonempty hΓ.isHermitian.eigenvalues := by
  rfl

/-- Strict positivity of `ProbabilityTheory.covMinEigenvalue` for a positive-definite matrix `Γ`. -/
theorem covMinEigenvalue_pos {Γ : Matrix ι ι ℝ} [Nonempty ι] (hΓ : Γ.PosDef) :
    0 < covMinEigenvalue hΓ := by
  rw [covMinEigenvalue_def, Finset.lt_inf'_iff]
  intro i _
  exact hΓ.eigenvalues_pos i

/-- Spectral operator-norm bound for `Γ⁻¹` in terms of `ProbabilityTheory.covMinEigenvalue`. -/
theorem norm_inv_toEuclideanLin_le {Γ : Matrix ι ι ℝ} [Nonempty ι] (hΓ : Γ.PosDef)
    (v : EuclideanSpace ℝ ι) :
    ‖Γ⁻¹.toEuclideanLin v‖ ≤ (covMinEigenvalue hΓ)⁻¹ * ‖v‖ :=
  norm_inv_toEuclideanLin_le_of_le_eigenvalues hΓ (covMinEigenvalue_pos hΓ)
    (fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)) v

/-- Pointwise symmetric Cauchy–Schwarz bound on the difference of covariant misfit potentials:
$|\Phi_{\Gamma, y, G_1}(\theta) - \Phi_{\Gamma, y, G_2}(\theta)| \le
\frac{1}{2} \|G_1(\theta) - G_2(\theta)\| \, \|\Gamma^{-1}(2y - G_1(\theta) - G_2(\theta))\|$. -/
theorem abs_covMisfitPotential_sub_le {Θ : Type*} {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosDef)
    (y : EuclideanSpace ℝ ι) (G₁ G₂ : Θ → EuclideanSpace ℝ ι) (θ : Θ) :
    |covMisfitPotential Γ y G₁ θ - covMisfitPotential Γ y G₂ θ| ≤
      2⁻¹ * ‖G₁ θ - G₂ θ‖ * ‖Γ⁻¹.toEuclideanLin (2 • y - G₁ θ - G₂ θ)‖ := by
  let T := Γ⁻¹.toEuclideanLin
  have hT_symm : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hΓ.inv.isHermitian
  let u₁ := y - G₁ θ
  let u₂ := y - G₂ θ
  have h_diff_id :
      ⟪u₁, T u₁⟫_ℝ - ⟪u₂, T u₂⟫_ℝ = -⟪G₁ θ - G₂ θ, T (2 • y - G₁ θ - G₂ θ)⟫_ℝ := by
    have hu_sub : u₁ - u₂ = -(G₁ θ - G₂ θ) := by
      dsimp [u₁, u₂]
      abel
    have hu_add : u₁ + u₂ = 2 • y - G₁ θ - G₂ θ := by
      dsimp [u₁, u₂]
      rw [two_smul]
      abel
    have hsplit : ⟪u₁, T u₁⟫_ℝ - ⟪u₂, T u₂⟫_ℝ =
        ⟪u₁ - u₂, T u₁⟫_ℝ + ⟪u₂, T u₁ - T u₂⟫_ℝ := by
      have h1 : ⟪u₁, T u₁⟫_ℝ - ⟪u₂, T u₁⟫_ℝ = ⟪u₁ - u₂, T u₁⟫_ℝ :=
        (inner_sub_left u₁ u₂ (T u₁)).symm
      have h2 : ⟪u₂, T u₁⟫_ℝ - ⟪u₂, T u₂⟫_ℝ = ⟪u₂, T u₁ - T u₂⟫_ℝ :=
        (inner_sub_right u₂ (T u₁) (T u₂)).symm
      linarith
    have hTu_sub : T u₁ - T u₂ = T (u₁ - u₂) := (map_sub T u₁ u₂).symm
    have hTu_add : T u₁ + T u₂ = T (u₁ + u₂) := (map_add T u₁ u₂).symm
    calc ⟪u₁, T u₁⟫_ℝ - ⟪u₂, T u₂⟫_ℝ
        = ⟪u₁ - u₂, T u₁⟫_ℝ + ⟪u₂, T u₁ - T u₂⟫_ℝ := hsplit
      _ = ⟪u₁ - u₂, T u₁⟫_ℝ + ⟪u₂, T (u₁ - u₂)⟫_ℝ := by
          rw [hTu_sub]
      _ = ⟪u₁ - u₂, T u₁⟫_ℝ + ⟪T u₂, u₁ - u₂⟫_ℝ := by
          rw [hT_symm u₂ (u₁ - u₂)]
      _ = ⟪u₁ - u₂, T u₁⟫_ℝ + ⟪u₁ - u₂, T u₂⟫_ℝ := by
          rw [real_inner_comm (T u₂) (u₁ - u₂)]
      _ = ⟪u₁ - u₂, T u₁ + T u₂⟫_ℝ := by
          rw [← inner_add_right]
      _ = ⟪u₁ - u₂, T (u₁ + u₂)⟫_ℝ := by
          rw [hTu_add]
      _ = -⟪G₁ θ - G₂ θ, T (2 • y - G₁ θ - G₂ θ)⟫_ℝ := by
          rw [hu_sub, hu_add, inner_neg_left]
  rw [covMisfitPotential_apply, covMisfitPotential_apply, ← mul_sub, h_diff_id, mul_neg, abs_neg,
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹), mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)

end SpectralAndMisfitBounds

/-! ### Quantitative L² stability of partition functions and KL divergence -/

section KLStability

variable {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι] [DecidableEq ι]

private lemma abs_exp_neg_sub_exp_neg_le_cov {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have hmono : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → Real.exp (-u) - Real.exp (-v) ≤ v - u := by
    intro u v hu huv
    have h1 : (u - v + 1) * Real.exp (-u) ≤ Real.exp (-v) :=
      (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (u - v)) (Real.exp_nonneg _)).trans_eq
        (by rw [← Real.exp_add]; ring_nf)
    exact (show Real.exp (-u) - Real.exp (-v) ≤ (v - u) * Real.exp (-u) by linarith).trans
      (mul_le_of_le_one_right (sub_nonneg.mpr huv) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)))
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab))), abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hmono ha hab
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hba))),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hmono hb hba

private lemma sqrt_integral_sq_eq_toReal_eLpNorm {π₀ : Measure Θ} {u : Θ → ℝ}
    (hu : MemLp u 2 π₀) :
    √(∫ θ, u θ ^ 2 ∂π₀) = (eLpNorm u 2 π₀).toReal := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    hu.aestronglyMeasurable, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      (hu.aestronglyMeasurable.pow 2)]
  congr 2
  refine lintegral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  rw [← ofReal_norm (u θ), Real.norm_eq_abs]
  norm_cast
  rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

private lemma integrable_and_integral_abs_covMisfitPotential_sub_le
    {π₀ : Measure Θ} [IsFiniteMeasure π₀] {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosDef)
    (y : EuclideanSpace ℝ ι) {G₁ G₂ : Θ → EuclideanSpace ℝ ι}
    (hG₁_meas : Measurable G₁) (hG₂_meas : Measurable G₂)
    (hG₁_L2 : MemLp G₁ 2 π₀) (hG₂_L2 : MemLp G₂ 2 π₀) :
    Integrable (fun θ ↦ |covMisfitPotential Γ y G₁ θ - covMisfitPotential Γ y G₂ θ|) π₀ ∧
      ∫ θ, |covMisfitPotential Γ y G₁ θ - covMisfitPotential Γ y G₂ θ| ∂π₀ ≤
        2⁻¹ * (eLpNorm (fun θ ↦ G₁ θ - G₂ θ) 2 π₀).toReal *
          (eLpNorm (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G₁ θ - G₂ θ)) 2 π₀).toReal := by
  let f : Θ → ℝ := fun θ ↦ ‖G₁ θ - G₂ θ‖
  let g : Θ → ℝ := fun θ ↦ ‖Γ⁻¹.toEuclideanLin (2 • y - G₁ θ - G₂ θ)‖
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    Γ⁻¹.toEuclideanLin.toContinuousLinearMap
  have hf_mem : MemLp f 2 π₀ := (hG₁_L2.sub hG₂_L2).norm
  have h2y_sub : MemLp (fun θ ↦ 2 • y - G₁ θ - G₂ θ) 2 π₀ :=
    ((memLp_const (2 • y)).sub hG₁_L2).sub hG₂_L2
  have hg_mem : MemLp g 2 π₀ := by
    refine (h2y_sub.norm.const_mul ‖T‖).mono
      (T.continuous.comp_aestronglyMeasurable h2y_sub.aestronglyMeasurable).norm
      (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
      (norm_nonneg _))]
    exact T.le_opNorm (2 • y - G₁ θ - G₂ θ)
  have hfg_int : Integrable (fun θ ↦ 2⁻¹ * (f θ * g θ)) π₀ :=
    (hf_mem.integrable_mul hg_mem).const_mul 2⁻¹
  have hΦ_meas : AEStronglyMeasurable
      (fun θ ↦ |covMisfitPotential Γ y G₁ θ - covMisfitPotential Γ y G₂ θ|) π₀ :=
    ((measurable_covMisfitPotential Γ y hG₁_meas).sub
      (measurable_covMisfitPotential Γ y hG₂_meas)).norm.aestronglyMeasurable
  have hΦ_int : Integrable
      (fun θ ↦ |covMisfitPotential Γ y G₁ θ - covMisfitPotential Γ y G₂ θ|) π₀ := by
    refine hfg_int.mono' hΦ_meas (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _), ← mul_assoc]
    exact abs_covMisfitPotential_sub_le hΓ y G₁ G₂ θ
  refine ⟨hΦ_int, ?_⟩
  have hcs : ∫ θ, f θ * g θ ∂π₀ ≤ (eLpNorm f 2 π₀).toReal * (eLpNorm g 2 π₀).toReal := by
    have h := Real.sqrt_le_sqrt
      (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf_mem hg_mem)
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _),
      sqrt_integral_sq_eq_toReal_eLpNorm hf_mem, sqrt_integral_sq_eq_toReal_eLpNorm hg_mem] at h
    exact (le_abs_self _).trans h
  have hf_norm : eLpNorm f 2 π₀ = eLpNorm (fun θ ↦ G₁ θ - G₂ θ) 2 π₀ :=
    eLpNorm_norm (fun θ ↦ G₁ θ - G₂ θ) (hG₁_L2.sub hG₂_L2).aestronglyMeasurable
  have hg_norm : eLpNorm g 2 π₀ =
      eLpNorm (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G₁ θ - G₂ θ)) 2 π₀ :=
    eLpNorm_norm (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G₁ θ - G₂ θ))
      (T.continuous.comp_aestronglyMeasurable h2y_sub.aestronglyMeasurable)
  calc ∫ θ, |covMisfitPotential Γ y G₁ θ - covMisfitPotential Γ y G₂ θ| ∂π₀
      ≤ ∫ θ, 2⁻¹ * (f θ * g θ) ∂π₀ := by
        refine integral_mono hΦ_int hfg_int fun θ ↦ ?_
        rw [← mul_assoc]
        exact abs_covMisfitPotential_sub_le hΓ y G₁ G₂ θ
    _ = 2⁻¹ * ∫ θ, f θ * g θ ∂π₀ := integral_const_mul _ _
    _ ≤ 2⁻¹ * ((eLpNorm f 2 π₀).toReal * (eLpNorm g 2 π₀).toReal) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = 2⁻¹ * (eLpNorm (fun θ ↦ G₁ θ - G₂ θ) 2 π₀).toReal *
          (eLpNorm (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G₁ θ - G₂ θ)) 2 π₀).toReal := by
        rw [hf_norm, hg_norm, mul_assoc]

/-- **Quantitative $L^2(\pi_0)$ stability of covariant partition functions**:
$|Z_{\pi_0}(\Gamma, y, G_1) - Z_{\pi_0}(\Gamma, y, G_2)| \le
\frac{1}{2} \|G_1 - G_2\|_{L^2(\pi_0)} \|\Gamma^{-1}(2y - G_1 - G_2)\|_{L^2(\pi_0)}$. -/
theorem abs_covPosteriorPartition_sub_le {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ ι)
    {G₁ G₂ : Θ → EuclideanSpace ℝ ι}
    (hG₁_meas : Measurable G₁) (hG₂_meas : Measurable G₂)
    (hG₁_L2 : MemLp G₁ 2 π₀) (hG₂_L2 : MemLp G₂ 2 π₀) :
    |covPosteriorPartition π₀ Γ y G₁ - covPosteriorPartition π₀ Γ y G₂| ≤
      2⁻¹ * (eLpNorm (fun θ ↦ G₁ θ - G₂ θ) 2 π₀).toReal *
        (eLpNorm (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G₁ θ - G₂ θ)) 2 π₀).toReal := by
  have hL₁ := integrable_covMisfitLikelihood (π₀ := π₀) hΓ y hG₁_meas
  have hL₂ := integrable_covMisfitLikelihood (π₀ := π₀) hΓ y hG₂_meas
  obtain ⟨hΦ_int, hΦ_le⟩ := integrable_and_integral_abs_covMisfitPotential_sub_le
    hΓ y hG₁_meas hG₂_meas hG₁_L2 hG₂_L2
  rw [covPosteriorPartition_eq_integral, covPosteriorPartition_eq_integral, ← integral_sub hL₁ hL₂]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hL₁.sub hL₂).abs hΦ_int fun θ ↦ ?_
    ).trans hΦ_le)
  exact abs_exp_neg_sub_exp_neg_le_cov (covMisfitPotential_nonneg hΓ y G₁ θ)
    (covMisfitPotential_nonneg hΓ y G₂ θ)

private lemma covPosterior_eq_withDensity {π₀ : Measure Θ} (Γ : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) (G : Θ → EuclideanSpace ℝ ι) :
    covPosterior π₀ Γ y G =
      π₀.withDensity (fun θ ↦ ENNReal.ofReal (covPosteriorDensity π₀ Γ y G θ)) := by
  ext s hs
  rw [covPosterior_apply π₀ Γ y G hs, withDensity_apply _ hs]

private lemma covPosterior_eq_withDensity_exp {π₀ : Measure Θ}
    {Γ : Matrix ι ι ℝ} (y : EuclideanSpace ℝ ι) (G : Θ → EuclideanSpace ℝ ι)
    (hZ_pos : 0 < covPosteriorPartition π₀ Γ y G) :
    covPosterior π₀ Γ y G =
      π₀.withDensity (fun θ ↦ ENNReal.ofReal
        (Real.exp (-covMisfitPotential Γ y G θ - Real.log (covPosteriorPartition π₀ Γ y G)))) := by
  rw [covPosterior_def, gibbsPosterior_def, weightedGibbsPosterior_def]
  refine withDensity_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, one_mul, ← gibbsPartition_def,
    ← covPosteriorPartition_def, Real.exp_sub, Real.exp_log hZ_pos, div_eq_inv_mul]

private lemma covPosterior_ac_iff_and_llr {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ ι)
    {G₁ G₂ : Θ → EuclideanSpace ℝ ι}
    (hG₁_meas : Measurable G₁) (hG₂_meas : Measurable G₂) :
    covPosterior π₀ Γ y G₁ ≪ covPosterior π₀ Γ y G₂ ∧
      llr (covPosterior π₀ Γ y G₁) (covPosterior π₀ Γ y G₂) =ᵐ[covPosterior π₀ Γ y G₁]
        fun θ ↦ Real.log (covPosteriorPartition π₀ Γ y G₂ / covPosteriorPartition π₀ Γ y G₁) +
          (covMisfitPotential Γ y G₂ θ - covMisfitPotential Γ y G₁ θ) := by
  let μ₁ := covPosterior π₀ Γ y G₁
  let μ₂ := covPosterior π₀ Γ y G₂
  let Z₁ := covPosteriorPartition π₀ Γ y G₁
  let Z₂ := covPosteriorPartition π₀ Γ y G₂
  have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_covPosterior hΓ y hG₁_meas
  have : IsProbabilityMeasure μ₂ := isProbabilityMeasure_covPosterior hΓ y hG₂_meas
  have hZ₁_pos : 0 < Z₁ := covPosteriorPartition_pos hΓ y hG₁_meas
  have hZ₂_pos : 0 < Z₂ := covPosteriorPartition_pos hΓ y hG₂_meas
  let f₁ : Θ → ℝ := fun θ ↦ -covMisfitPotential Γ y G₁ θ - Real.log Z₁
  let f₂ : Θ → ℝ := fun θ ↦ -covMisfitPotential Γ y G₂ θ - Real.log Z₂
  have hf₁_meas : Measurable f₁ := (measurable_covMisfitPotential Γ y hG₁_meas).neg.sub_const _
  have hf₂_meas : Measurable f₂ := (measurable_covMisfitPotential Γ y hG₂_meas).neg.sub_const _
  have hμ₁_eq : μ₁ = π₀.withDensity (fun θ ↦ ENNReal.ofReal (Real.exp (f₁ θ))) :=
    covPosterior_eq_withDensity_exp y G₁ hZ₁_pos
  have hμ₂_eq : μ₂ = π₀.withDensity (fun θ ↦ ENNReal.ofReal (Real.exp (f₂ θ))) :=
    covPosterior_eq_withDensity_exp y G₂ hZ₂_pos
  have hμ₁π₀ : μ₁ ≪ π₀ := hμ₁_eq ▸ withDensity_absolutelyContinuous _ _
  have hπ₀μ₂ : π₀ ≪ μ₂ := by
    rw [hμ₂_eq]
    exact withDensity_absolutelyContinuous' hf₂_meas.exp.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun θ ↦ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  have hμ₁μ₂ : μ₁ ≪ μ₂ := hμ₁π₀.trans hπ₀μ₂
  have hllr₁ : llr μ₁ π₀ =ᵐ[π₀] f₁ :=
    hμ₁_eq ▸ TauCeti.llr_withDensity_exp hf₁_meas.aemeasurable
  have hllr₂ : llr μ₂ π₀ =ᵐ[π₀] f₂ :=
    hμ₂_eq ▸ TauCeti.llr_withDensity_exp hf₂_meas.aemeasurable
  have hllr_inv : llr π₀ μ₂ =ᵐ[π₀] -llr μ₂ π₀ := by
    filter_upwards [neg_llr hπ₀μ₂] with θ h
    exact neg_eq_iff_eq_neg.mp h
  have hchain : llr μ₁ π₀ + llr π₀ μ₂ =ᵐ[μ₁] llr μ₁ μ₂ :=
    TauCeti.llr_add_llr hμ₁π₀ hμ₁μ₂
  refine ⟨hμ₁μ₂, ?_⟩
  filter_upwards [hchain.symm, hμ₁π₀.ae_eq hllr₁, hμ₁π₀.ae_eq hllr_inv, hμ₁π₀.ae_eq hllr₂]
    with θ hc h1 hi h2
  rw [hc, Pi.add_apply, h1, hi, Pi.neg_apply, h2]
  dsimp [f₁, f₂]
  rw [Real.log_div hZ₂_pos.ne' hZ₁_pos.ne']
  ring

/-- Finiteness of the Kullback–Leibler divergence between two covariant Gaussian-misfit posteriors
with $L^2(\pi_0)$-integrable forward maps. -/
theorem klDiv_covPosterior_ne_top {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ ι)
    {G₁ G₂ : Θ → EuclideanSpace ℝ ι}
    (hG₁_meas : Measurable G₁) (hG₂_meas : Measurable G₂)
    (hG₁_L2 : MemLp G₁ 2 π₀) (hG₂_L2 : MemLp G₂ 2 π₀) :
    klDiv (covPosterior π₀ Γ y G₁) (covPosterior π₀ Γ y G₂) ≠ ⊤ := by
  let μ₁ := covPosterior π₀ Γ y G₁
  have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_covPosterior hΓ y hG₁_meas
  have hZ₁_pos : 0 < covPosteriorPartition π₀ Γ y G₁ :=
    covPosteriorPartition_pos (π₀ := π₀) hΓ y hG₁_meas
  obtain ⟨hμ₁μ₂, hllr⟩ := covPosterior_ac_iff_and_llr (π₀ := π₀) hΓ y hG₁_meas hG₂_meas
  obtain ⟨hΦ_int, _⟩ := integrable_and_integral_abs_covMisfitPotential_sub_le
    hΓ y hG₁_meas hG₂_meas hG₁_L2 hG₂_L2
  have h_dens_int : Integrable (fun θ ↦ covPosteriorDensity π₀ Γ y G₁ θ *
      (Real.log (covPosteriorPartition π₀ Γ y G₂ / covPosteriorPartition π₀ Γ y G₁) +
        (covMisfitPotential Γ y G₂ θ - covMisfitPotential Γ y G₁ θ))) π₀ := by
    have h_bdd : Integrable (fun θ ↦ (covPosteriorPartition π₀ Γ y G₁)⁻¹ *
        (|Real.log (covPosteriorPartition π₀ Γ y G₂ / covPosteriorPartition π₀ Γ y G₁)| +
          |covMisfitPotential Γ y G₁ θ - covMisfitPotential Γ y G₂ θ|)) π₀ :=
      ((integrable_const _).add hΦ_int).const_mul _
    refine h_bdd.mono' ((measurable_covPosteriorDensity π₀ Γ y hG₁_meas).aestronglyMeasurable.mul
      (aestronglyMeasurable_const.add ((measurable_covMisfitPotential Γ y hG₂_meas).sub
        (measurable_covMisfitPotential Γ y hG₁_meas)).aestronglyMeasurable))
      (ae_of_all _ fun θ ↦ ?_)
    have hd_nn : 0 ≤ covPosteriorDensity π₀ Γ y G₁ θ := by
      rw [covPosteriorDensity_apply]
      exact mul_nonneg (inv_nonneg.mpr hZ₁_pos.le) (covMisfitLikelihood_pos Γ y G₁ θ).le
    have hd_le : covPosteriorDensity π₀ Γ y G₁ θ ≤ (covPosteriorPartition π₀ Γ y G₁)⁻¹ := by
      rw [covPosteriorDensity_apply]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hZ₁_pos.le)
        (covMisfitLikelihood_le_one hΓ y G₁ θ)
    have habs :
        |Real.log (covPosteriorPartition π₀ Γ y G₂ / covPosteriorPartition π₀ Γ y G₁) +
            (covMisfitPotential Γ y G₂ θ - covMisfitPotential Γ y G₁ θ)| ≤
          |Real.log (covPosteriorPartition π₀ Γ y G₂ / covPosteriorPartition π₀ Γ y G₁)| +
            |covMisfitPotential Γ y G₁ θ - covMisfitPotential Γ y G₂ θ| :=
      (abs_add_le _ _).trans (add_le_add_right (abs_sub_comm _ _).le _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hd_nn]
    exact mul_le_mul hd_le habs (abs_nonneg _) (inv_nonneg.mpr hZ₁_pos.le)
  have h_wd_int : Integrable (fun θ ↦
      Real.log (covPosteriorPartition π₀ Γ y G₂ / covPosteriorPartition π₀ Γ y G₁) +
        (covMisfitPotential Γ y G₂ θ - covMisfitPotential Γ y G₁ θ)) μ₁ := by
    dsimp only [μ₁]
    rw [covPosterior_eq_withDensity,
      TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
        (measurable_covPosteriorDensity π₀ Γ y hG₁_meas).aemeasurable
        (ae_of_all _ fun θ ↦ by
          rw [covPosteriorDensity_apply]
          exact mul_nonneg (inv_nonneg.mpr hZ₁_pos.le) (covMisfitLikelihood_pos Γ y G₁ θ).le)]
    simpa [smul_eq_mul] using h_dens_int
  exact klDiv_ne_top hμ₁μ₂ (h_wd_int.congr hllr.symm)

private lemma abs_log_div_le_of_inv_le {Z₁ Z₂ b : ℝ} (hZ₁ : 0 < Z₁) (hZ₂ : 0 < Z₂)
    (hb₁ : Z₁⁻¹ ≤ b) (hb₂ : Z₂⁻¹ ≤ b) :
    |Real.log (Z₂ / Z₁)| ≤ b * |Z₁ - Z₂| := by
  have h1 : Real.log (Z₂ / Z₁) ≤ b * |Z₁ - Z₂| := by
    calc Real.log (Z₂ / Z₁)
        ≤ Z₂ / Z₁ - 1 := Real.log_le_sub_one_of_pos (div_pos hZ₂ hZ₁)
      _ = Z₁⁻¹ * (Z₂ - Z₁) := by field_simp [hZ₁.ne']
      _ ≤ Z₁⁻¹ * |Z₁ - Z₂| :=
          mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact le_abs_self _)
            (inv_nonneg.mpr hZ₁.le)
      _ ≤ b * |Z₁ - Z₂| := mul_le_mul_of_nonneg_right hb₁ (abs_nonneg _)
  have h2 : -Real.log (Z₂ / Z₁) ≤ b * |Z₁ - Z₂| := by
    calc -Real.log (Z₂ / Z₁)
        = Real.log (Z₁ / Z₂) := (Real.log_inv (Z₂ / Z₁)).symm.trans (by rw [inv_div])
      _ ≤ Z₁ / Z₂ - 1 := Real.log_le_sub_one_of_pos (div_pos hZ₁ hZ₂)
      _ = Z₂⁻¹ * (Z₁ - Z₂) := by field_simp [hZ₂.ne']
      _ ≤ Z₂⁻¹ * |Z₁ - Z₂| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg.mpr hZ₂.le)
      _ ≤ b * |Z₁ - Z₂| := mul_le_mul_of_nonneg_right hb₂ (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- **Real-valued quantitative Kullback–Leibler stability** between covariant Gaussian-misfit
posteriors: under $L^2(\pi_0)$ bounds on the precision-weighted sum and inverse partition bounds
$Z_1^{-1}, Z_2^{-1} \le b_2$,
$\mathrm{KL}(\pi_1 \Vert \pi_2) \le \frac{3}{2} b_1 b_2 \|G_1 - G_2\|_{L^2(\pi_0)}$. -/
theorem toReal_klDiv_covPosterior_le_of_bounds {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ ι)
    {G₁ G₂ : Θ → EuclideanSpace ℝ ι}
    (hG₁_meas : Measurable G₁) (hG₂_meas : Measurable G₂)
    (hG₁_L2 : MemLp G₁ 2 π₀) (hG₂_L2 : MemLp G₂ 2 π₀)
    {b₁ b₂ : ℝ} (hb₁_nn : 0 ≤ b₁) (hb₂_nn : 0 ≤ b₂)
    (hb₁ : (eLpNorm (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G₁ θ - G₂ θ)) 2 π₀).toReal ≤ b₁)
    (hb₂₁ : (covPosteriorPartition π₀ Γ y G₁)⁻¹ ≤ b₂)
    (hb₂₂ : (covPosteriorPartition π₀ Γ y G₂)⁻¹ ≤ b₂) :
    (klDiv (covPosterior π₀ Γ y G₁) (covPosterior π₀ Γ y G₂)).toReal ≤
      (3 / 2 : ℝ) * b₁ * b₂ * (eLpNorm (fun θ ↦ G₁ θ - G₂ θ) 2 π₀).toReal := by
  let μ₁ := covPosterior π₀ Γ y G₁
  let μ₂ := covPosterior π₀ Γ y G₂
  let Z₁ := covPosteriorPartition π₀ Γ y G₁
  let Z₂ := covPosteriorPartition π₀ Γ y G₂
  have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_covPosterior hΓ y hG₁_meas
  have : IsProbabilityMeasure μ₂ := isProbabilityMeasure_covPosterior hΓ y hG₂_meas
  have hZ₁_pos : 0 < Z₁ := covPosteriorPartition_pos (π₀ := π₀) hΓ y hG₁_meas
  have hZ₂_pos : 0 < Z₂ := covPosteriorPartition_pos (π₀ := π₀) hΓ y hG₂_meas
  obtain ⟨hμ₁μ₂, hllr⟩ := covPosterior_ac_iff_and_llr (π₀ := π₀) hΓ y hG₁_meas hG₂_meas
  obtain ⟨hΦ_int, hΦ_le⟩ := integrable_and_integral_abs_covMisfitPotential_sub_le
    hΓ y hG₁_meas hG₂_meas hG₁_L2 hG₂_L2
  have hΦ_pi0_int : Integrable (fun θ ↦ covPosteriorDensity π₀ Γ y G₁ θ •
      (covMisfitPotential Γ y G₂ θ - covMisfitPotential Γ y G₁ θ)) π₀ := by
    refine (hΦ_int.const_mul Z₁⁻¹).mono'
      ((measurable_covPosteriorDensity π₀ Γ y hG₁_meas).aestronglyMeasurable.smul
        ((measurable_covMisfitPotential Γ y hG₂_meas).sub
          (measurable_covMisfitPotential Γ y hG₁_meas)).aestronglyMeasurable)
      (ae_of_all _ fun θ ↦ ?_)
    rw [smul_eq_mul, covPosteriorDensity_apply, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hZ₁_pos.le)
        (covMisfitLikelihood_pos Γ y G₁ θ).le), abs_sub_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (inv_nonneg.mpr hZ₁_pos.le) (covMisfitLikelihood_le_one hΓ y G₁ θ))
      (abs_nonneg _)
  have h_kl_eq : (klDiv μ₁ μ₂).toReal =
      Real.log (Z₂ / Z₁) +
        ∫ θ, (covMisfitPotential Γ y G₂ θ - covMisfitPotential Γ y G₁ θ) ∂μ₁ := by
    rw [toReal_klDiv_of_measure_eq hμ₁μ₂ (by rw [measure_univ, measure_univ]),
      integral_congr_ae hllr]
    have hΦ_μ₁ : Integrable (fun θ ↦ covMisfitPotential Γ y G₂ θ - covMisfitPotential Γ y G₁ θ)
        μ₁ := by
      dsimp only [μ₁]
      rw [covPosterior_eq_withDensity,
        TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
          (measurable_covPosteriorDensity π₀ Γ y hG₁_meas).aemeasurable
          (ae_of_all _ fun θ ↦ by
            rw [covPosteriorDensity_apply]
            exact mul_nonneg (inv_nonneg.mpr hZ₁_pos.le) (covMisfitLikelihood_pos Γ y G₁ θ).le)]
      exact hΦ_pi0_int
    rw [integral_add (integrable_const _) hΦ_μ₁, integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  have hZ_diff : |Z₁ - Z₂| ≤ 2⁻¹ * b₁ * (eLpNorm (fun θ ↦ G₁ θ - G₂ θ) 2 π₀).toReal := by
    calc |Z₁ - Z₂|
        ≤ 2⁻¹ * (eLpNorm (fun θ ↦ G₁ θ - G₂ θ) 2 π₀).toReal *
            (eLpNorm (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G₁ θ - G₂ θ)) 2 π₀).toReal :=
          abs_covPosteriorPartition_sub_le hΓ y hG₁_meas hG₂_meas hG₁_L2 hG₂_L2
      _ ≤ 2⁻¹ * (eLpNorm (fun θ ↦ G₁ θ - G₂ θ) 2 π₀).toReal * b₁ :=
          mul_le_mul_of_nonneg_left hb₁ (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
      _ = 2⁻¹ * b₁ * (eLpNorm (fun θ ↦ G₁ θ - G₂ θ) 2 π₀).toReal := by ring
  have hterm1 : Real.log (Z₂ / Z₁) ≤
      (1 / 2 : ℝ) * b₁ * b₂ * (eLpNorm (fun θ ↦ G₁ θ - G₂ θ) 2 π₀).toReal := by
    calc Real.log (Z₂ / Z₁)
        ≤ |Real.log (Z₂ / Z₁)| := le_abs_self _
      _ ≤ b₂ * |Z₁ - Z₂| := abs_log_div_le_of_inv_le hZ₁_pos hZ₂_pos hb₂₁ hb₂₂
      _ ≤ b₂ * (2⁻¹ * b₁ * (eLpNorm (fun θ ↦ G₁ θ - G₂ θ) 2 π₀).toReal) :=
          mul_le_mul_of_nonneg_left hZ_diff hb₂_nn
      _ = (1 / 2 : ℝ) * b₁ * b₂ * (eLpNorm (fun θ ↦ G₁ θ - G₂ θ) 2 π₀).toReal := by ring
  have hterm2 : ∫ θ, (covMisfitPotential Γ y G₂ θ - covMisfitPotential Γ y G₁ θ) ∂μ₁ ≤
      (1 / 2 : ℝ) * b₁ * b₂ * (eLpNorm (fun θ ↦ G₁ θ - G₂ θ) 2 π₀).toReal := by
    dsimp only [μ₁]
    rw [covPosterior_eq_withDensity,
      TauCeti.MeasureTheory.integral_withDensity_ofReal
        (measurable_covPosteriorDensity π₀ Γ y hG₁_meas).aemeasurable
        (ae_of_all _ fun θ ↦ by
          rw [covPosteriorDensity_apply]
          exact mul_nonneg (inv_nonneg.mpr hZ₁_pos.le) (covMisfitLikelihood_pos Γ y G₁ θ).le)]
    calc ∫ θ, covPosteriorDensity π₀ Γ y G₁ θ •
          (covMisfitPotential Γ y G₂ θ - covMisfitPotential Γ y G₁ θ) ∂π₀
        ≤ ∫ θ, b₂ * |covMisfitPotential Γ y G₁ θ - covMisfitPotential Γ y G₂ θ| ∂π₀ := by
          refine integral_mono hΦ_pi0_int (hΦ_int.const_mul b₂) fun θ ↦ ?_
          dsimp only
          rw [smul_eq_mul, covPosteriorDensity_apply]
          have hd_nn : 0 ≤ Z₁⁻¹ * covMisfitLikelihood Γ y G₁ θ :=
            mul_nonneg (inv_nonneg.mpr hZ₁_pos.le) (covMisfitLikelihood_pos Γ y G₁ θ).le
          have hd_le : Z₁⁻¹ * covMisfitLikelihood Γ y G₁ θ ≤ b₂ :=
            (mul_le_of_le_one_right (inv_nonneg.mpr hZ₁_pos.le)
              (covMisfitLikelihood_le_one hΓ y G₁ θ)).trans hb₂₁
          calc (Z₁⁻¹ * covMisfitLikelihood Γ y G₁ θ) *
                (covMisfitPotential Γ y G₂ θ - covMisfitPotential Γ y G₁ θ)
              ≤ (Z₁⁻¹ * covMisfitLikelihood Γ y G₁ θ) *
                  |covMisfitPotential Γ y G₁ θ - covMisfitPotential Γ y G₂ θ| := by
                rw [abs_sub_comm]
                exact mul_le_mul_of_nonneg_left (le_abs_self _) hd_nn
            _ ≤ b₂ * |covMisfitPotential Γ y G₁ θ - covMisfitPotential Γ y G₂ θ| :=
                mul_le_mul_of_nonneg_right hd_le (abs_nonneg _)
      _ = b₂ * ∫ θ, |covMisfitPotential Γ y G₁ θ - covMisfitPotential Γ y G₂ θ| ∂π₀ :=
          integral_const_mul _ _
      _ ≤ b₂ * (2⁻¹ * (eLpNorm (fun θ ↦ G₁ θ - G₂ θ) 2 π₀).toReal *
            (eLpNorm (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G₁ θ - G₂ θ)) 2 π₀).toReal) :=
          mul_le_mul_of_nonneg_left hΦ_le hb₂_nn
      _ ≤ b₂ * (2⁻¹ * (eLpNorm (fun θ ↦ G₁ θ - G₂ θ) 2 π₀).toReal * b₁) := by
          have hmul : 2⁻¹ * (eLpNorm (fun θ ↦ G₁ θ - G₂ θ) 2 π₀).toReal *
              (eLpNorm (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G₁ θ - G₂ θ)) 2 π₀).toReal ≤
              2⁻¹ * (eLpNorm (fun θ ↦ G₁ θ - G₂ θ) 2 π₀).toReal * b₁ :=
            mul_le_mul_of_nonneg_left hb₁ (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
          exact mul_le_mul_of_nonneg_left hmul hb₂_nn
      _ = (1 / 2 : ℝ) * b₁ * b₂ * (eLpNorm (fun θ ↦ G₁ θ - G₂ θ) 2 π₀).toReal := by ring
  have hprod_nn : 0 ≤ b₁ * b₂ * (eLpNorm (fun θ ↦ G₁ θ - G₂ θ) 2 π₀).toReal :=
    mul_nonneg (mul_nonneg hb₁_nn hb₂_nn) ENNReal.toReal_nonneg
  linarith

/-- **Quantitative Kullback–Leibler stability** (`ℝ≥0∞`-valued) between covariant Gaussian-misfit
posteriors: under $L^2(\pi_0)$ bounds on the precision-weighted sum and inverse partition bounds
$Z_1^{-1}, Z_2^{-1} \le b_2$,
`klDiv (covPosterior π₀ Γ y G₁) (covPosterior π₀ Γ y G₂) ≤
ENNReal.ofReal ((3 / 2 : ℝ) * b₁ * b₂ * (eLpNorm (fun θ ↦ G₁ θ - G₂ θ) 2 π₀).toReal)`. -/
theorem klDiv_covPosterior_le_of_bounds {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ ι)
    {G₁ G₂ : Θ → EuclideanSpace ℝ ι}
    (hG₁_meas : Measurable G₁) (hG₂_meas : Measurable G₂)
    (hG₁_L2 : MemLp G₁ 2 π₀) (hG₂_L2 : MemLp G₂ 2 π₀)
    {b₁ b₂ : ℝ} (hb₁_nn : 0 ≤ b₁) (hb₂_nn : 0 ≤ b₂)
    (hb₁ : (eLpNorm (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G₁ θ - G₂ θ)) 2 π₀).toReal ≤ b₁)
    (hb₂₁ : (covPosteriorPartition π₀ Γ y G₁)⁻¹ ≤ b₂)
    (hb₂₂ : (covPosteriorPartition π₀ Γ y G₂)⁻¹ ≤ b₂) :
    klDiv (covPosterior π₀ Γ y G₁) (covPosterior π₀ Γ y G₂) ≤
      ENNReal.ofReal ((3 / 2 : ℝ) * b₁ * b₂ * (eLpNorm (fun θ ↦ G₁ θ - G₂ θ) 2 π₀).toReal) := by
  rw [← ENNReal.ofReal_toReal (klDiv_covPosterior_ne_top hΓ y hG₁_meas hG₂_meas hG₁_L2 hG₂_L2)]
  exact ENNReal.ofReal_le_ofReal (toReal_klDiv_covPosterior_le_of_bounds hΓ y hG₁_meas hG₂_meas
    hG₁_L2 hG₂_L2 hb₁_nn hb₂_nn hb₁ hb₂₁ hb₂₂)

end KLStability

/-! ### Approximation convergence rates and prior-to-posterior KL bounds -/

section RatesAndPriorKL

variable {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι] [DecidableEq ι]

private lemma toReal_eLpNorm_inv_lin_sub_sub_le {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    (Γ : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) {u v : Θ → EuclideanSpace ℝ ι}
    (hu : MemLp u 2 π₀) (hv : MemLp v 2 π₀) :
    (eLpNorm (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - u θ - v θ)) 2 π₀).toReal ≤
      ‖(Γ⁻¹.toEuclideanLin.toContinuousLinearMap :
        EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)‖ *
        (‖2 • y‖ + (eLpNorm u 2 π₀).toReal + (eLpNorm v 2 π₀).toReal) := by
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    Γ⁻¹.toEuclideanLin.toContinuousLinearMap
  have h2y_mem : MemLp (fun _ : Θ ↦ 2 • y) 2 π₀ := memLp_const (2 • y)
  have h2y_sub_u : MemLp (fun θ ↦ 2 • y - u θ) 2 π₀ := h2y_mem.sub hu
  have h2y_sub_uv : MemLp (fun θ ↦ 2 • y - u θ - v θ) 2 π₀ := h2y_sub_u.sub hv
  have h1 : eLpNorm (fun θ ↦ T (2 • y - u θ - v θ)) 2 π₀ ≤
      ‖T‖₊ • eLpNorm (fun θ ↦ 2 • y - u θ - v θ) 2 π₀ :=
    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      (T.continuous.comp_aestronglyMeasurable h2y_sub_uv.aestronglyMeasurable)
      (ae_of_all _ fun θ ↦ T.le_opNNNorm (2 • y - u θ - v θ)) 2
  have h2 : eLpNorm (fun θ ↦ 2 • y - u θ - v θ) 2 π₀ ≤
      eLpNorm (fun _ : Θ ↦ 2 • y) 2 π₀ + eLpNorm u 2 π₀ + eLpNorm v 2 π₀ := by
    have ha : eLpNorm ((fun θ ↦ 2 • y - u θ) - v) 2 π₀ ≤
        eLpNorm (fun θ ↦ 2 • y - u θ) 2 π₀ + eLpNorm v 2 π₀ :=
      eLpNorm_sub_le one_le_two
    have hb : eLpNorm ((fun _ : Θ ↦ 2 • y) - u) 2 π₀ ≤
        eLpNorm (fun _ : Θ ↦ 2 • y) 2 π₀ + eLpNorm u 2 π₀ :=
      eLpNorm_sub_le one_le_two
    exact ha.trans (add_le_add_left hb (eLpNorm v 2 π₀))
  have h3 : (eLpNorm (fun _ : Θ ↦ 2 • y) 2 π₀).toReal ≤ ‖2 • y‖ := by
    rw [eLpNorm_const (2 • y) (by norm_num) (IsProbabilityMeasure.ne_zero π₀)]
    simp
  calc (eLpNorm (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - u θ - v θ)) 2 π₀).toReal
      ≤ (‖T‖₊ • eLpNorm (fun θ ↦ 2 • y - u θ - v θ) 2 π₀).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top h2y_sub_uv.eLpNorm_ne_top) h1
    _ = ‖T‖ * (eLpNorm (fun θ ↦ 2 • y - u θ - v θ) 2 π₀).toReal := by
        simp [ENNReal.smul_def]
    _ ≤ ‖T‖ * (eLpNorm (fun _ : Θ ↦ 2 • y) 2 π₀ + eLpNorm u 2 π₀ + eLpNorm v 2 π₀).toReal := by
        refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ?_ h2) (norm_nonneg T)
        exact ENNReal.add_ne_top.mpr
          ⟨ENNReal.add_ne_top.mpr ⟨h2y_mem.eLpNorm_ne_top, hu.eLpNorm_ne_top⟩, hv.eLpNorm_ne_top⟩
    _ = ‖T‖ * ((eLpNorm (fun _ : Θ ↦ 2 • y) 2 π₀).toReal +
          (eLpNorm u 2 π₀).toReal + (eLpNorm v 2 π₀).toReal) := by
        rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h2y_mem.eLpNorm_ne_top, hu.eLpNorm_ne_top⟩)
          hv.eLpNorm_ne_top,
          ENNReal.toReal_add h2y_mem.eLpNorm_ne_top hu.eLpNorm_ne_top]
    _ ≤ ‖T‖ * (‖2 • y‖ + (eLpNorm u 2 π₀).toReal + (eLpNorm v 2 π₀).toReal) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg T)
        linarith

/-- **Uniform $L^2(\pi_0)$ posterior KL convergence along forward-model approximations**:
whenever $G_\ell \to G$ in $L^2(\pi_0)$ at rate $\psi_\ell \to 0$, the partition functions
converge ($Z_{\pi_0}(\Gamma, y, G_\ell) \to Z_{\pi_0}(\Gamma, y, G)$) and there exist uniform
positive constants $b_1, b_2 > 0$ such that both the pairwise divergences
$\mathrm{KL}(\pi_{\ell_1} \Vert \pi_{\ell_2})$ and the approximation divergences
$\mathrm{KL}(\pi_\ell \Vert \pi)$ satisfy the linear $L^2(\pi_0)$ bound with constant
$\frac{3}{2} b_1 b_2$. -/
theorem exists_klDiv_covPosterior_le_of_tendsto {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ ι)
    {G : Θ → EuclideanSpace ℝ ι} (hG_meas : Measurable G) (hG_L2 : MemLp G 2 π₀)
    {G_seq : ℕ → Θ → EuclideanSpace ℝ ι}
    (hG_seq_meas : ∀ l, Measurable (G_seq l)) (hG_seq_L2 : ∀ l, MemLp (G_seq l) 2 π₀)
    {ψ : ℕ → ℝ} (hψ_bound : ∀ l, (eLpNorm (fun θ ↦ G θ - G_seq l θ) 2 π₀).toReal ≤ ψ l)
    (hψ_tendsto : Tendsto ψ atTop (𝓝 0)) :
    Tendsto (fun l ↦ covPosteriorPartition π₀ Γ y (G_seq l)) atTop
        (𝓝 (covPosteriorPartition π₀ Γ y G)) ∧
      ∃ b₁ > 0, ∃ b₂ > 0,
        (∀ l₁ l₂, klDiv (covPosterior π₀ Γ y (G_seq l₁)) (covPosterior π₀ Γ y (G_seq l₂)) ≤
          ENNReal.ofReal ((3 / 2 : ℝ) * b₁ * b₂ *
            (eLpNorm (fun θ ↦ G_seq l₁ θ - G_seq l₂ θ) 2 π₀).toReal)) ∧
        (∀ l, klDiv (covPosterior π₀ Γ y (G_seq l)) (covPosterior π₀ Γ y G) ≤
          ENNReal.ofReal ((3 / 2 : ℝ) * b₁ * b₂ *
            (eLpNorm (fun θ ↦ G_seq l θ - G θ) 2 π₀).toReal)) := by
  obtain ⟨Rψ, hRψ⟩ := (Metric.isBounded_range_of_tendsto ψ hψ_tendsto).subset_closedBall (0 : ℝ)
  let Mψ : ℝ := max Rψ 0
  have hMψ_nn : 0 ≤ Mψ := le_max_right _ _
  have hψ_le : ∀ l, ψ l ≤ Mψ := fun l ↦ by
    have hmem : ψ l ∈ Metric.closedBall (0 : ℝ) Rψ := hRψ (Set.mem_range_self l)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    exact (le_abs_self (ψ l)).trans (hmem.trans (le_max_left _ _))
  have hG_seq_norm_le : ∀ l, (eLpNorm (G_seq l) 2 π₀).toReal ≤
      (eLpNorm G 2 π₀).toReal + Mψ := fun l ↦ by
    have hsub_mem : MemLp (fun θ ↦ G θ - G_seq l θ) 2 π₀ := hG_L2.sub (hG_seq_L2 l)
    have htri : eLpNorm (G_seq l) 2 π₀ ≤
        eLpNorm G 2 π₀ + eLpNorm (fun θ ↦ G θ - G_seq l θ) 2 π₀ := by
      have heq : G_seq l = G - (fun θ ↦ G θ - G_seq l θ) := by ext θ; simp
      conv_lhs => rw [heq]
      exact eLpNorm_sub_le (f := G) (g := fun θ ↦ G θ - G_seq l θ) one_le_two
    have htr : (eLpNorm (G_seq l) 2 π₀).toReal ≤
        (eLpNorm G 2 π₀).toReal + (eLpNorm (fun θ ↦ G θ - G_seq l θ) 2 π₀).toReal := by
      rw [← ENNReal.toReal_add hG_L2.eLpNorm_ne_top hsub_mem.eLpNorm_ne_top]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨hG_L2.eLpNorm_ne_top, hsub_mem.eLpNorm_ne_top⟩) htri
    linarith [hψ_bound l, hψ_le l]
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    Γ⁻¹.toEuclideanLin.toContinuousLinearMap
  let b₁ : ℝ := ‖T‖ * (‖2 • y‖ + 2 * ((eLpNorm G 2 π₀).toReal + Mψ)) + 1
  have hb₁_pos : 0 < b₁ := by positivity
  have hb₁_seq_seq : ∀ l₁ l₂,
      (eLpNorm (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G_seq l₁ θ - G_seq l₂ θ)) 2 π₀).toReal ≤
        b₁ := fun l₁ l₂ ↦ by
    have h := toReal_eLpNorm_inv_lin_sub_sub_le Γ y (hG_seq_L2 l₁) (hG_seq_L2 l₂)
    have h1 := hG_seq_norm_le l₁
    have h2 := hG_seq_norm_le l₂
    have hT_nn : 0 ≤ ‖T‖ := norm_nonneg T
    dsimp [b₁]
    nlinarith
  have hb₁_seq_G : ∀ l,
      (eLpNorm (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G_seq l θ - G θ)) 2 π₀).toReal ≤
        b₁ := fun l ↦ by
    have h := toReal_eLpNorm_inv_lin_sub_sub_le Γ y (hG_seq_L2 l) hG_L2
    have h1 := hG_seq_norm_le l
    have hT_nn : 0 ≤ ‖T‖ := norm_nonneg T
    dsimp [b₁]
    nlinarith
  have hb₁_G_seq : ∀ l,
      (eLpNorm (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G θ - G_seq l θ)) 2 π₀).toReal ≤
        b₁ := fun l ↦ by
    have h := toReal_eLpNorm_inv_lin_sub_sub_le Γ y hG_L2 (hG_seq_L2 l)
    have h2 := hG_seq_norm_le l
    have hT_nn : 0 ≤ ‖T‖ := norm_nonneg T
    dsimp [b₁]
    nlinarith
  have hZ_lim : Tendsto (fun l ↦ covPosteriorPartition π₀ Γ y (G_seq l)) atTop
      (𝓝 (covPosteriorPartition π₀ Γ y G)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun l ↦ ?_)
      (by simpa using (hψ_tendsto.const_mul (2⁻¹ * b₁)))
    rw [Real.norm_eq_abs, abs_sub_comm]
    calc |covPosteriorPartition π₀ Γ y G - covPosteriorPartition π₀ Γ y (G_seq l)|
        ≤ 2⁻¹ * (eLpNorm (fun θ ↦ G θ - G_seq l θ) 2 π₀).toReal *
            (eLpNorm (fun θ ↦ Γ⁻¹.toEuclideanLin (2 • y - G θ - G_seq l θ)) 2 π₀).toReal :=
          abs_covPosteriorPartition_sub_le hΓ y hG_meas (hG_seq_meas l) hG_L2 (hG_seq_L2 l)
      _ ≤ 2⁻¹ * (eLpNorm (fun θ ↦ G θ - G_seq l θ) 2 π₀).toReal * b₁ :=
          mul_le_mul_of_nonneg_left (hb₁_G_seq l) (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
      _ ≤ 2⁻¹ * ψ l * b₁ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hψ_bound l) (by positivity))
            hb₁_pos.le
      _ = 2⁻¹ * b₁ * ψ l := by ring
  let Z := covPosteriorPartition π₀ Γ y G
  have hZ_pos : 0 < Z := covPosteriorPartition_pos (π₀ := π₀) hΓ y hG_meas
  obtain ⟨L, hL⟩ := Metric.tendsto_atTop.mp hZ_lim (Z / 2) (half_pos hZ_pos)
  let S : Finset ℕ := Finset.range (L + 1)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos L)⟩
  let z₀ : ℝ := min (Z / 2) (S.inf' hS_ne (fun l ↦ covPosteriorPartition π₀ Γ y (G_seq l)))
  have hz₀_pos : 0 < z₀ := by
    refine lt_min (half_pos hZ_pos) ((Finset.lt_inf'_iff hS_ne).mpr fun l _ ↦ ?_)
    exact covPosteriorPartition_pos (π₀ := π₀) hΓ y (hG_seq_meas l)
  have hz₀_le_Z : z₀ ≤ Z := (min_le_left _ _).trans (by linarith)
  have hz₀_le_seq : ∀ l, z₀ ≤ covPosteriorPartition π₀ Γ y (G_seq l) := by
    intro l
    rcases le_total L l with hLl | hlL
    · have hdist : |covPosteriorPartition π₀ Γ y (G_seq l) - Z| < Z / 2 :=
        Real.dist_eq (covPosteriorPartition π₀ Γ y (G_seq l)) Z ▸ hL l hLl
      exact (min_le_left _ _).trans
        (by linarith [neg_abs_le (covPosteriorPartition π₀ Γ y (G_seq l) - Z)])
    · exact (min_le_right _ _).trans
        (Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hlL)))
  let b₂ : ℝ := z₀⁻¹
  have hb₂_pos : 0 < b₂ := inv_pos.mpr hz₀_pos
  have hb₂_Z : Z⁻¹ ≤ b₂ := inv_anti₀ hz₀_pos hz₀_le_Z
  have hb₂_seq : ∀ l, (covPosteriorPartition π₀ Γ y (G_seq l))⁻¹ ≤ b₂ :=
    fun l ↦ inv_anti₀ hz₀_pos (hz₀_le_seq l)
  refine ⟨hZ_lim, b₁, hb₁_pos, b₂, hb₂_pos, fun l₁ l₂ ↦ ?_, fun l ↦ ?_⟩
  · exact klDiv_covPosterior_le_of_bounds hΓ y (hG_seq_meas l₁) (hG_seq_meas l₂)
      (hG_seq_L2 l₁) (hG_seq_L2 l₂) hb₁_pos.le hb₂_pos.le (hb₁_seq_seq l₁ l₂)
      (hb₂_seq l₁) (hb₂_seq l₂)
  · exact klDiv_covPosterior_le_of_bounds hΓ y (hG_seq_meas l) hG_meas
      (hG_seq_L2 l) hG_L2 hb₁_pos.le hb₂_pos.le (hb₁_seq_G l)
      (hb₂_seq l) hb₂_Z

private lemma integrable_covMisfitPotential {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ ι)
    {G : Θ → EuclideanSpace ℝ ι} (hG_meas : Measurable G) (hG_L2 : MemLp G 2 π₀) :
    Integrable (covMisfitPotential Γ y G) π₀ := by
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    Γ⁻¹.toEuclideanLin.toContinuousLinearMap
  have hsub_mem : MemLp (fun θ ↦ y - G θ) 2 π₀ := (memLp_const y).sub hG_L2
  have hsq_int : Integrable (fun θ ↦ ‖y - G θ‖ ^ 2) π₀ :=
    (memLp_two_iff_integrable_sq hsub_mem.norm.aestronglyMeasurable).mp hsub_mem.norm
  refine (hsq_int.const_mul (2⁻¹ * ‖T‖)).mono'
    (measurable_covMisfitPotential Γ y hG_meas).aestronglyMeasurable (ae_of_all _ fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (covMisfitPotential_nonneg hΓ y G θ), covMisfitPotential_apply]
  calc 2⁻¹ * ⟪y - G θ, Γ⁻¹.toEuclideanLin (y - G θ)⟫_ℝ
      ≤ 2⁻¹ * (‖y - G θ‖ * ‖T (y - G θ)‖) :=
        mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by positivity)
    _ ≤ 2⁻¹ * (‖y - G θ‖ * (‖T‖ * ‖y - G θ‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)) (by positivity)
    _ = 2⁻¹ * ‖T‖ * ‖y - G θ‖ ^ 2 := by ring

/-- Exact identity for the prior-to-posterior Kullback–Leibler divergence
$\mathrm{KL}(\pi_0 \Vert \pi^y) = \int_\Theta \Phi_{\Gamma, y, G}\,\mathrm{d}\pi_0 +
\log Z_{\pi_0}(\Gamma, y, G)$. -/
theorem klDiv_covPosterior_prior_eq {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ ι)
    {G : Θ → EuclideanSpace ℝ ι} (hG_meas : Measurable G) (hG_L2 : MemLp G 2 π₀) :
    klDiv π₀ (covPosterior π₀ Γ y G) =
      ENNReal.ofReal
        (∫ θ, covMisfitPotential Γ y G θ ∂π₀ + Real.log (covPosteriorPartition π₀ Γ y G)) := by
  let μ := covPosterior π₀ Γ y G
  let Z := covPosteriorPartition π₀ Γ y G
  have : IsProbabilityMeasure μ := isProbabilityMeasure_covPosterior hΓ y hG_meas
  have hZ_pos : 0 < Z := covPosteriorPartition_pos (π₀ := π₀) hΓ y hG_meas
  let f : Θ → ℝ := fun θ ↦ -covMisfitPotential Γ y G θ - Real.log Z
  have hf_meas : Measurable f := (measurable_covMisfitPotential Γ y hG_meas).neg.sub_const _
  have hμ_eq : μ = π₀.withDensity (fun θ ↦ ENNReal.ofReal (Real.exp (f θ))) :=
    covPosterior_eq_withDensity_exp y G hZ_pos
  have hμπ₀ : μ ≪ π₀ := hμ_eq ▸ withDensity_absolutelyContinuous _ _
  have hπ₀μ : π₀ ≪ μ := by
    rw [hμ_eq]
    exact withDensity_absolutelyContinuous' hf_meas.exp.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun θ ↦ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  have hllr_μ : llr μ π₀ =ᵐ[π₀] f :=
    hμ_eq ▸ TauCeti.llr_withDensity_exp hf_meas.aemeasurable
  have hllr_inv : llr π₀ μ =ᵐ[π₀] -llr μ π₀ := by
    filter_upwards [neg_llr hπ₀μ] with θ h
    exact neg_eq_iff_eq_neg.mp h
  have hllr : llr π₀ μ =ᵐ[π₀] fun θ ↦ covMisfitPotential Γ y G θ + Real.log Z := by
    filter_upwards [hllr_inv, hllr_μ] with θ hi h1
    rw [hi, Pi.neg_apply, h1]
    dsimp [f]
    ring
  have hΦ_int := integrable_covMisfitPotential hΓ y hG_meas hG_L2
  have h_llr_int : Integrable (llr π₀ μ) π₀ :=
    (hΦ_int.add (integrable_const (Real.log Z))).congr hllr.symm
  rw [klDiv_of_ac_of_integrable hπ₀μ h_llr_int, integral_congr_ae hllr,
    integral_add hΦ_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul,
    probReal_univ]
  congr 1
  ring

/-- Finiteness of the prior-to-posterior Kullback–Leibler divergence
`klDiv π₀ (covPosterior π₀ Γ y G)`. -/
theorem klDiv_covPosterior_prior_ne_top {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ ι)
    {G : Θ → EuclideanSpace ℝ ι} (hG_meas : Measurable G) (hG_L2 : MemLp G 2 π₀) :
    klDiv π₀ (covPosterior π₀ Γ y G) ≠ ⊤ := by
  rw [klDiv_covPosterior_prior_eq hΓ y hG_meas hG_L2]
  exact ENNReal.ofReal_ne_top

/-- Upper bound on the prior-to-posterior Kullback–Leibler divergence in terms of the prior
expected misfit and normalizing constant:
`klDiv π₀ (covPosterior π₀ Γ y G) ≤
ENNReal.ofReal (∫ θ, covMisfitPotential Γ y G θ ∂π₀ - Real.log (covPosteriorPartition π₀ Γ y G))`.
-/
theorem klDiv_covPosterior_prior_le {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ ι)
    {G : Θ → EuclideanSpace ℝ ι} (hG_meas : Measurable G) (hG_L2 : MemLp G 2 π₀) :
    klDiv π₀ (covPosterior π₀ Γ y G) ≤
      ENNReal.ofReal
        (∫ θ, covMisfitPotential Γ y G θ ∂π₀ - Real.log (covPosteriorPartition π₀ Γ y G)) := by
  rw [klDiv_covPosterior_prior_eq hΓ y hG_meas hG_L2]
  have hlog_nonpos : Real.log (covPosteriorPartition π₀ Γ y G) ≤ 0 :=
    Real.log_nonpos (covPosteriorPartition_pos (π₀ := π₀) hΓ y hG_meas).le
      (covPosteriorPartition_le_one (π₀ := π₀) hΓ y hG_meas)
  exact ENNReal.ofReal_le_ofReal (by linarith)

end RatesAndPriorKL

/-! ### Concrete 2D non-diagonal covariant Gaussian witness -/

section Witness

/-- **Concrete nontrivial witness on `EuclideanSpace ℝ (Fin 2)`**: with standard Gaussian prior
`π₀ = stdGaussian (EuclideanSpace ℝ (Fin 2))`, non-diagonal positive-definite $2 \times 2$
covariance matrix $\Gamma = \bigl(\begin{smallmatrix} 2 & 1 \\ 1 & 2 \end{smallmatrix}\bigr)$,
identity forward map $G(\theta) = \theta$, and linear approximants
$G_\ell(\theta) = (1 + (\ell + 1)^{-1})\theta$, for every observation $y \in \mathbb{R}^2$:
1. $\Gamma_{0, 1} \ne 0$ and $\Gamma$ is positive definite with minimum eigenvalue $\ge 1$;
2. `covPosterior π₀ Γ y G` is a probability measure with
   $0 < Z_{\pi_0}(\Gamma, y, G) \le 1$ and finite prior-to-posterior KL divergence;
3. $Z_{\pi_0}(\Gamma, y, G_\ell) \to Z_{\pi_0}(\Gamma, y, G)$ and there exists $C > 0$ such that
   $\mathrm{KL}(\pi_\ell \Vert \pi) \le \mathrm{ofReal}(C / (\ell + 1))$
   for all $\ell \in \mathbb{N}$ (hence $\mathrm{KL}(\pi_\ell \Vert \pi) \to 0$). -/
theorem exists_covPosterior_klDiv_rate_witness :
    let π₀ : Measure (EuclideanSpace ℝ (Fin 2)) := stdGaussian (EuclideanSpace ℝ (Fin 2))
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 1
    let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let G_seq : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun l θ ↦ (1 + ((l : ℝ) + 1)⁻¹) • θ
    ∃ (hΓ : Γ.PosDef),
      Γ 0 1 ≠ 0 ∧
      1 ≤ covMinEigenvalue hΓ ∧
      ∀ y : EuclideanSpace ℝ (Fin 2),
        IsProbabilityMeasure (covPosterior π₀ Γ y G) ∧
        0 < covPosteriorPartition π₀ Γ y G ∧
        covPosteriorPartition π₀ Γ y G ≤ 1 ∧
        klDiv π₀ (covPosterior π₀ Γ y G) ≠ ⊤ ∧
        Tendsto
          (fun l ↦ covPosteriorPartition π₀ Γ y (G_seq l))
          atTop
          (𝓝 (covPosteriorPartition π₀ Γ y G)) ∧
        ∃ (C : ℝ),
          0 < C ∧
          (∀ l : ℕ,
            klDiv (covPosterior π₀ Γ y (G_seq l)) (covPosterior π₀ Γ y G) ≤
              ENNReal.ofReal (C / ((l : ℝ) + 1))) ∧
          Tendsto
            (fun l ↦ klDiv (covPosterior π₀ Γ y (G_seq l)) (covPosterior π₀ Γ y G))
            atTop (𝓝 0) := by
  intro π₀ Γ G G_seq
  have hΓ_symm : Γ.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Γ]
  have hΓ_quad : ∀ x : Fin 2 → ℝ,
      dotProduct x (Γ *ᵥ x) = x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
    intro x
    simp [Γ, dotProduct, mulVec, Fin.sum_univ_two]
    ring
  have hΓ : Γ.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hΓ_symm fun x hx ↦ ?_
    change 0 < dotProduct (star x) (Γ *ᵥ x)
    rw [star_trivial, hΓ_quad]
    have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h
      apply hx
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    rcases hx01 with hx0 | hx1
    · positivity
    · positivity
  have hΓ_off : Γ 0 1 ≠ 0 := by simp [Γ]
  have hmin_eig : 1 ≤ covMinEigenvalue hΓ := by
    rw [covMinEigenvalue_def, Finset.le_inf'_iff]
    intro i _
    let v : EuclideanSpace ℝ (Fin 2) := hΓ.isHermitian.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hΓ.isHermitian.eigenvectorBasis.orthonormal.1 i
    have hv_sq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
      have hsq := EuclideanSpace.norm_sq_eq v
      rw [hv_norm, one_pow, Fin.sum_univ_two] at hsq
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      exact hsq.symm
    have heig_eq : hΓ.isHermitian.eigenvalues i = dotProduct v.ofLp (Γ *ᵥ v.ofLp) := by
      rw [hΓ.isHermitian.eigenvalues_eq i]
      simp [v, dotProduct]
    rw [heig_eq, hΓ_quad]
    nlinarith [sq_nonneg (v 0 + v 1)]
  refine ⟨hΓ, hΓ_off, hmin_eig, fun y ↦ ?_⟩
  have hG_meas : Measurable G := measurable_id
  have hG_L2 : MemLp G 2 π₀ := IsGaussian.memLp_two_id
  have hG_seq_meas : ∀ l, Measurable (G_seq l) := fun l ↦ by fun_prop
  have hG_seq_L2 : ∀ l, MemLp (G_seq l) 2 π₀ := by
    intro l
    change MemLp
      ((1 + ((l : ℝ) + 1)⁻¹) • (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) 2 π₀
    exact IsGaussian.memLp_two_id.const_smul _
  let c₀ : ℝ := (eLpNorm (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 π₀).toReal
  let ψ : ℕ → ℝ := fun l ↦ c₀ / ((l : ℝ) + 1)
  have hψ_bound : ∀ l, (eLpNorm (fun θ ↦ G θ - G_seq l θ) 2 π₀).toReal ≤ ψ l := by
    intro l
    have heq : (fun θ ↦ G θ - G_seq l θ) =
        (-(((l : ℝ) + 1)⁻¹)) • (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
      funext θ
      dsimp [G, G_seq]
      rw [add_smul, one_smul, neg_smul, sub_add_cancel_left]
    rw [heq, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity : 0 < ((l : ℝ) + 1)⁻¹), mul_comm]
    rfl
  have hψ_tendsto : Tendsto ψ atTop (𝓝 0) := by
    simpa [ψ, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c₀)
  obtain ⟨hZ_lim, b₁, hb₁_pos, b₂, hb₂_pos, _, hkl_seq⟩ :=
    exists_klDiv_covPosterior_le_of_tendsto (π₀ := π₀) hΓ y hG_meas hG_L2
      hG_seq_meas hG_seq_L2 hψ_bound hψ_tendsto
  let C : ℝ := (3 / 2 : ℝ) * b₁ * b₂ * c₀ + 1
  have hC_pos : 0 < C := by positivity
  have hkl_bound : ∀ l : ℕ,
      klDiv (covPosterior π₀ Γ y (G_seq l)) (covPosterior π₀ Γ y G) ≤
        ENNReal.ofReal (C / ((l : ℝ) + 1)) := by
    intro l
    refine (hkl_seq l).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : (eLpNorm (fun θ ↦ G_seq l θ - G θ) 2 π₀).toReal ≤ c₀ / ((l : ℝ) + 1) := by
      have hneg : (fun θ ↦ G_seq l θ - G θ) = -(fun θ ↦ G θ - G_seq l θ) := by
        funext θ; simp
      rw [hneg, eLpNorm_neg]
      exact hψ_bound l
    have h2 : (3 / 2 : ℝ) * b₁ * b₂ * (eLpNorm (fun θ ↦ G_seq l θ - G θ) 2 π₀).toReal ≤
        (3 / 2 : ℝ) * b₁ * b₂ * (c₀ / ((l : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (3 / 2 : ℝ) * b₁ * b₂ * (c₀ / ((l : ℝ) + 1)) ≤ C / ((l : ℝ) + 1) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (by dsimp [C]; linarith) (by positivity)
    exact h2.trans h3
  have hkl_tendsto :
      Tendsto (fun l ↦ klDiv (covPosterior π₀ Γ y (G_seq l)) (covPosterior π₀ Γ y G))
        atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ ↦ bot_le) hkl_bound
    have h_zero : (0 : ℝ≥0∞) = ENNReal.ofReal 0 := by simp
    rw [h_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (by simpa [div_eq_mul_inv] using
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C))
  exact ⟨isProbabilityMeasure_covPosterior hΓ y hG_meas,
    covPosteriorPartition_pos hΓ y hG_meas,
    covPosteriorPartition_le_one hΓ y hG_meas,
    klDiv_covPosterior_prior_ne_top hΓ y hG_meas hG_L2,
    hZ_lim, C, hC_pos, hkl_bound, hkl_tendsto⟩

end Witness

end ProbabilityTheory
