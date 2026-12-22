module

public import PaperLib.Probability.MonteCarlo.Leapfrog.Hamiltonian
public import PaperLib.Probability.MonteCarlo.MetropolisHastings

import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Underdamped Langevin Dynamics: Phase-Space Gibbs Factorization and Generator Stationarity

Reusable theory of underdamped (kinetic) Langevin dynamics on Euclidean phase space
`EuclideanSpace ℝ ι × EuclideanSpace ℝ ι`, covering kinetic Boltzmann–Gibbs product factorization
and position marginalization, harmonic/flat-potential normalizability witnesses, and the
infinitesimal kinetic Langevin generator with its conservative Liouville + velocity OU decomposition
and formal Boltzmann–Gibbs stationarity.

See `PaperLib.Probability.Diffusion.UnderdampedLangevinEuler` for the dyadic time grid,
pathwise Euler–Maruyama trajectories, and standard versus position-regularized Markov kernels.

## Main declarations

* `ProbabilityTheory.positionGibbsDensity`, `ProbabilityTheory.underdampedGibbsDensity`,
  `ProbabilityTheory.positionGibbsMeasure`, `ProbabilityTheory.underdampedGibbsMeasure`,
  `ProbabilityTheory.underdampedGibbsDensity_eq_mul`,
  `ProbabilityTheory.integral_positionGibbsDensity_pos`,
  `ProbabilityTheory.integral_underdampedGibbsDensity_pos`,
  `ProbabilityTheory.isProbabilityMeasure_positionGibbsMeasure`,
  `ProbabilityTheory.integrable_underdampedGibbsDensity`,
  `ProbabilityTheory.isProbabilityMeasure_underdampedGibbsMeasure`,
  `ProbabilityTheory.underdampedGibbsMeasure_eq_prod`,
  `ProbabilityTheory.fst_underdampedGibbsMeasure`,
  `ProbabilityTheory.snd_underdampedGibbsMeasure`,
  `ProbabilityTheory.integrable_fst_underdampedGibbsMeasure_iff`,
  `ProbabilityTheory.integral_fst_underdampedGibbsMeasure`,
  `ProbabilityTheory.integrable_positionGibbsDensity_hmcHarmonicPotential`,
  `ProbabilityTheory.positionGibbsMeasure_hmcHarmonicPotential`,
  `ProbabilityTheory.underdampedGibbsMeasure_hmcHarmonicPotential`,
  `ProbabilityTheory.not_integrable_positionGibbsDensity_zero`.
* `ProbabilityTheory.velocityLaplacian`, `ProbabilityTheory.hamiltonianLiouvilleOp`,
  `ProbabilityTheory.velocityOUGenerator`, `ProbabilityTheory.underdampedGenerator`,
  `ProbabilityTheory.underdampedGenerator_eq_inner_gradient`,
  `ProbabilityTheory.underdampedGenerator_neg_gradient_eq_add`,
  `ProbabilityTheory.integral_hamiltonianLiouvilleOp_mul_underdampedGibbsDensity`,
  `ProbabilityTheory.integral_velocityOUGenerator_fiber_eq_zero`,
  `ProbabilityTheory.integral_velocityOUGenerator_mul_underdampedGibbsDensity`,
  `ProbabilityTheory.integral_underdampedGenerator_withDensity_eq_zero`,
  `ProbabilityTheory.integral_underdampedGenerator_underdampedGibbsMeasure_eq_zero`.

## References

* Hamza Ruzayqat, Neil K. Chada, Ajay Jasra, *Unbiased Estimation Using Underdamped Langevin
  Dynamics*, arXiv:2206.07202 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal MatrixOrder RealInnerProductSpace Gradient ContDiff

namespace ProbabilityTheory

/-! ### 1. Phase-Space Boltzmann–Gibbs Measure, Factorization, and Marginalization -/

section PositionGibbsBasic

variable {ι : Type*}

/-- Unnormalized position Boltzmann–Gibbs density
$\tilde{\rho}_{U, \kappa, \sigma}(x) = \exp\bigl(-(2 \kappa / \sigma^2) U(x)\bigr)$. -/
noncomputable def positionGibbsDensity (U : EuclideanSpace ℝ ι → ℝ) (κ σ : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (-(2 * κ / σ ^ 2) * U x)

theorem positionGibbsDensity_def (U : EuclideanSpace ℝ ι → ℝ) (κ σ : ℝ)
    (x : EuclideanSpace ℝ ι) :
    positionGibbsDensity U κ σ x = Real.exp (-(2 * κ / σ ^ 2) * U x) := rfl

theorem positionGibbsDensity_pos (U : EuclideanSpace ℝ ι → ℝ) (κ σ : ℝ)
    (x : EuclideanSpace ℝ ι) : 0 < positionGibbsDensity U κ σ x := by
  rw [positionGibbsDensity_def]; positivity

theorem positionGibbsDensity_nonneg (U : EuclideanSpace ℝ ι → ℝ) (κ σ : ℝ)
    (x : EuclideanSpace ℝ ι) : 0 ≤ positionGibbsDensity U κ σ x :=
  (positionGibbsDensity_pos U κ σ x).le

@[simp, grind =]
theorem positionGibbsDensity_zero_potential (κ σ : ℝ) (x : EuclideanSpace ℝ ι) :
    positionGibbsDensity 0 κ σ x = 1 := by simp [positionGibbsDensity_def]

end PositionGibbsBasic

section GibbsDefinitions

variable {ι : Type*} [Fintype ι]

/-- Unnormalized kinetic Boltzmann–Gibbs density
$\rho_{U, \kappa, \sigma}(x, v) = \exp\bigl(-\kappa (2 U(x) + \|v\|^2) / \sigma^2\bigr)$. -/
noncomputable def underdampedGibbsDensity (U : EuclideanSpace ℝ ι → ℝ) (κ σ : ℝ)
    (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (-κ * (2 * U p.1 + ‖p.2‖ ^ 2) / σ ^ 2)

theorem underdampedGibbsDensity_def (U : EuclideanSpace ℝ ι → ℝ) (κ σ : ℝ)
    (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    underdampedGibbsDensity U κ σ p = Real.exp (-κ * (2 * U p.1 + ‖p.2‖ ^ 2) / σ ^ 2) := rfl

/-- Normalized position Boltzmann–Gibbs measure on $\ell^2(\iota)$. -/
noncomputable def positionGibbsMeasure (U : EuclideanSpace ℝ ι → ℝ) (κ σ : ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (positionGibbsDensity U κ σ x))

theorem positionGibbsMeasure_def (U : EuclideanSpace ℝ ι → ℝ) (κ σ : ℝ) :
    positionGibbsMeasure U κ σ =
      normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (positionGibbsDensity U κ σ x)) :=
  rfl

/-- Normalized kinetic Boltzmann–Gibbs measure on $\ell^2(\iota) \times \ell^2(\iota)$. -/
noncomputable def underdampedGibbsMeasure (U : EuclideanSpace ℝ ι → ℝ) (κ σ : ℝ) :
    Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  normalizedDensityMeasure volume (fun p ↦ ENNReal.ofReal (underdampedGibbsDensity U κ σ p))

theorem underdampedGibbsMeasure_def (U : EuclideanSpace ℝ ι → ℝ) (κ σ : ℝ) :
    underdampedGibbsMeasure U κ σ =
      normalizedDensityMeasure volume
        (fun p ↦ ENNReal.ofReal (underdampedGibbsDensity U κ σ p)) := rfl

theorem underdampedGibbsDensity_pos (U : EuclideanSpace ℝ ι → ℝ) (κ σ : ℝ)
    (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    0 < underdampedGibbsDensity U κ σ p := by rw [underdampedGibbsDensity_def]; positivity

theorem underdampedGibbsDensity_nonneg (U : EuclideanSpace ℝ ι → ℝ) (κ σ : ℝ)
    (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    0 ≤ underdampedGibbsDensity U κ σ p := (underdampedGibbsDensity_pos U κ σ p).le

@[simp, grind =]
theorem underdampedGibbsDensity_neg_snd (U : EuclideanSpace ℝ ι → ℝ) (κ σ : ℝ)
    (x v : EuclideanSpace ℝ ι) :
    underdampedGibbsDensity U κ σ (x, -v) = underdampedGibbsDensity U κ σ (x, v) := by
  simp [underdampedGibbsDensity_def]

@[simp, grind =]
theorem underdampedGibbsDensity_zero_snd (U : EuclideanSpace ℝ ι → ℝ) (κ σ : ℝ)
    (x : EuclideanSpace ℝ ι) :
    underdampedGibbsDensity U κ σ (x, 0) = positionGibbsDensity U κ σ x := by
  rw [underdampedGibbsDensity_def, positionGibbsDensity_def]; congr 1; rw [norm_zero]; ring

/-- Exact pointwise factorization $\rho_{U, \kappa, \sigma}(x, v) =
\tilde{\rho}_{U, \kappa, \sigma}(x)\,\exp(-\kappa \|v\|^2 / \sigma^2)$. -/
theorem underdampedGibbsDensity_eq_mul (U : EuclideanSpace ℝ ι → ℝ) (κ σ : ℝ)
    (x v : EuclideanSpace ℝ ι) :
    underdampedGibbsDensity U κ σ (x, v) =
      positionGibbsDensity U κ σ x * Real.exp (-κ * ‖v‖ ^ 2 / σ ^ 2) := by
  rw [underdampedGibbsDensity_def, positionGibbsDensity_def, ← Real.exp_add]; congr 1; ring

@[simp, grind =]
theorem positionGibbsMeasure_apply (U : EuclideanSpace ℝ ι → ℝ) (κ σ : ℝ)
    {s : Set (EuclideanSpace ℝ ι)} (hs : MeasurableSet s) :
    positionGibbsMeasure U κ σ s =
      (∫⁻ x, ENNReal.ofReal (positionGibbsDensity U κ σ x))⁻¹ *
        ∫⁻ x in s, ENNReal.ofReal (positionGibbsDensity U κ σ x) :=
  normalizedDensityMeasure_apply _ _ hs

@[simp, grind =]
theorem underdampedGibbsMeasure_apply (U : EuclideanSpace ℝ ι → ℝ) (κ σ : ℝ)
    {s : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} (hs : MeasurableSet s) :
    underdampedGibbsMeasure U κ σ s =
      (∫⁻ p, ENNReal.ofReal (underdampedGibbsDensity U κ σ p))⁻¹ *
        ∫⁻ p in s, ENNReal.ofReal (underdampedGibbsDensity U κ σ p) :=
  normalizedDensityMeasure_apply _ _ hs

private lemma lintegral_ofReal_pos_and_ne_top_of_integrable {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [Nonempty α] {μ : Measure α}
    [μ.IsOpenPosMeasure] {f : α → ℝ} (hf_int : Integrable f μ) (hf_pos : ∀ x, 0 < f x) :
    (0 < ∫ x, f x ∂μ) ∧ (0 < ∫⁻ x, ENNReal.ofReal (f x) ∂μ) ∧
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ ≠ ⊤) := by
  have hsupp : Function.support f = univ := by ext x; simp [(hf_pos x).ne']
  have hint_pos : 0 < ∫ x, f x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x ↦ (hf_pos x).le) hf_int, hsupp]
    exact isOpen_univ.measure_pos μ univ_nonempty
  have hlint_eq : (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal = ∫ x, f x ∂μ :=
    (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ (hf_pos x).le)
      hf_int.aestronglyMeasurable).symm
  have hlint_ne_top : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≠ ⊤ := by
    have hnorm : (fun x ↦ ENNReal.ofReal (f x)) = fun x ↦ ‖f x‖ₑ :=
      funext fun x ↦ (Real.eNorm_eq_ofReal (hf_pos x).le).symm
    rw [hnorm]; exact hf_int.2.ne
  have hlint_pos : 0 < ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
    by_contra! hle
    rw [nonpos_iff_eq_zero.mp hle, ENNReal.toReal_zero] at hlint_eq; linarith
  exact ⟨hint_pos, hlint_pos, hlint_ne_top⟩

/-- Whenever `positionGibbsDensity` is Lebesgue integrable, its partition integral is positive. -/
theorem integral_positionGibbsDensity_pos {U : EuclideanSpace ℝ ι → ℝ} {κ σ : ℝ}
    (hU : Integrable (positionGibbsDensity U κ σ) volume) :
    0 < ∫ x, positionGibbsDensity U κ σ x :=
  (lintegral_ofReal_pos_and_ne_top_of_integrable hU (positionGibbsDensity_pos U κ σ)).1

/-- Whenever `underdampedGibbsDensity` is Lebesgue integrable, its partition integral is positive.
-/
theorem integral_underdampedGibbsDensity_pos {U : EuclideanSpace ℝ ι → ℝ} {κ σ : ℝ}
    (hU : Integrable (underdampedGibbsDensity U κ σ) volume) :
    0 < ∫ p, underdampedGibbsDensity U κ σ p :=
  (lintegral_ofReal_pos_and_ne_top_of_integrable hU (underdampedGibbsDensity_pos U κ σ)).1

/-- Whenever `positionGibbsDensity` is Lebesgue integrable, `positionGibbsMeasure` is a probability
measure. -/
theorem isProbabilityMeasure_positionGibbsMeasure {U : EuclideanSpace ℝ ι → ℝ} {κ σ : ℝ}
    (hU : Integrable (positionGibbsDensity U κ σ) volume) :
    IsProbabilityMeasure (positionGibbsMeasure U κ σ) := by
  obtain ⟨_, hpos, htop⟩ :=
    lintegral_ofReal_pos_and_ne_top_of_integrable hU (positionGibbsDensity_pos U κ σ)
  exact isProbabilityMeasure_normalizedDensityMeasure hpos htop

end GibbsDefinitions

section GibbsFactorization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma exp_vel_eq_const_mul_multivariateGaussianPDFReal {κ σ : ℝ}
    (hκ : 0 < κ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : EuclideanSpace ℝ ι,
      Real.exp (-κ * ‖v‖ ^ 2 / σ ^ 2) = C * TauCeti.Probability.multivariateGaussianPDFReal 0
        ((σ ^ 2 / (2 * κ)) • (1 : Matrix ι ι ℝ)) v := by
  let S : Matrix ι ι ℝ := (σ ^ 2 / (2 * κ)) • (1 : Matrix ι ι ℝ)
  have hc_pos : 0 < σ ^ 2 / (2 * κ) := by positivity
  have hS : S.PosDef := Matrix.PosDef.one.smul hc_pos
  have hdet : 0 < S.det := hS.det_pos
  let Z : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hZ : 0 < Z := by positivity
  refine ⟨Z⁻¹, inv_pos.mpr hZ, fun v ↦ ?_⟩
  have hSinv : S⁻¹ = (2 * κ / σ ^ 2) • (1 : Matrix ι ι ℝ) := by
    refine Matrix.inv_eq_right_inv ?_; dsimp only [S]
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, div_mul_div_cancel₀ (by positivity),
      div_self (by positivity), one_smul]
  have hlin : ∀ w : EuclideanSpace ℝ ι,
      ((2 * κ / σ ^ 2) • (1 : Matrix ι ι ℝ)).toEuclideanLin w = (2 * κ / σ ^ 2) • w :=
    fun w ↦ by ext i; simp
  have hquad : -⟪v - 0, S⁻¹.toEuclideanLin (v - 0)⟫ / 2 = -κ * ‖v‖ ^ 2 / σ ^ 2 := by
    rw [sub_zero, hSinv, hlin, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  rw [congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def 0 S) v, hquad]
  change Real.exp (-κ * ‖v‖ ^ 2 / σ ^ 2) = Z⁻¹ * (Z * Real.exp (-κ * ‖v‖ ^ 2 / σ ^ 2))
  rw [inv_mul_cancel_left₀ hZ.ne']

omit [DecidableEq ι] in
private lemma integrable_exp_vel {κ σ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) :
    Integrable (fun v : EuclideanSpace ℝ ι ↦ Real.exp (-κ * ‖v‖ ^ 2 / σ ^ 2)) volume := by
  classical
  let S : Matrix ι ι ℝ := (σ ^ 2 / (2 * κ)) • (1 : Matrix ι ι ℝ)
  have hS : S.PosDef := Matrix.PosDef.one.smul (by positivity)
  obtain ⟨C, _, hC_eq⟩ := exp_vel_eq_const_mul_multivariateGaussianPDFReal (ι := ι) hκ hσ
  have hpdf_int : Integrable (TauCeti.Probability.multivariateGaussianPDFReal 0 S) volume := by
    have hwd := TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0
    have hfin : ∫⁻ v, TauCeti.Probability.multivariateGaussianPDF 0 S v < ⊤ := by
      have h1 : (multivariateGaussian 0 S) univ = 1 := measure_univ
      rw [hwd, withDensity_apply _ .univ, Measure.restrict_univ] at h1
      rw [h1]; exact ENNReal.one_lt_top
    refine ⟨(TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 S).aestronglyMeasurable,
      ?_⟩
    rw [hasFiniteIntegral_def]
    have hnorm : (fun v ↦ ‖TauCeti.Probability.multivariateGaussianPDFReal 0 S v‖ₑ) =
        TauCeti.Probability.multivariateGaussianPDF 0 S := funext fun v ↦ by
      rw [Real.eNorm_eq_ofReal (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 S v)]
      exact (congrFun (TauCeti.Probability.multivariateGaussianPDF_def 0 S) v).symm
    rwa [hnorm]
  simp_rw [hC_eq]; exact hpdf_int.const_mul C

omit [DecidableEq ι] in
/-- If `positionGibbsDensity` is Lebesgue integrable and $\kappa, \sigma > 0$, then
`underdampedGibbsDensity` is Lebesgue integrable on phase space. -/
theorem integrable_underdampedGibbsDensity {U : EuclideanSpace ℝ ι → ℝ} {κ σ : ℝ}
    (hκ : 0 < κ) (hσ : 0 < σ) (hU : Integrable (positionGibbsDensity U κ σ) volume) :
    Integrable (underdampedGibbsDensity U κ σ) volume := by
  rw [Measure.volume_eq_prod]
  have hmul : underdampedGibbsDensity U κ σ =
      fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        positionGibbsDensity U κ σ p.1 * Real.exp (-κ * ‖p.2‖ ^ 2 / σ ^ 2) :=
    funext fun p ↦ underdampedGibbsDensity_eq_mul U κ σ p.1 p.2
  rw [hmul]; exact hU.mul_prod (integrable_exp_vel hκ hσ)

omit [DecidableEq ι] in
/-- Whenever $\kappa, \sigma > 0$ and `positionGibbsDensity` is Lebesgue integrable,
`underdampedGibbsMeasure` is a probability measure. -/
theorem isProbabilityMeasure_underdampedGibbsMeasure {U : EuclideanSpace ℝ ι → ℝ} {κ σ : ℝ}
    (hκ : 0 < κ) (hσ : 0 < σ) (hU : Integrable (positionGibbsDensity U κ σ) volume) :
    IsProbabilityMeasure (underdampedGibbsMeasure U κ σ) := by
  obtain ⟨_, hpos, htop⟩ := lintegral_ofReal_pos_and_ne_top_of_integrable
    (integrable_underdampedGibbsDensity hκ hσ hU) (underdampedGibbsDensity_pos U κ σ)
  exact isProbabilityMeasure_normalizedDensityMeasure hpos htop

/-- **Exact Phase-Space Boltzmann–Gibbs Product Factorization Theorem**: for $\kappa > 0$,
$\sigma > 0$, and Lebesgue-integrable position Gibbs density, `underdampedGibbsMeasure` factors as
the product of `positionGibbsMeasure` and $\mathcal{N}(0, (\sigma^2 / (2\kappa)) I)$. -/
theorem underdampedGibbsMeasure_eq_prod {U : EuclideanSpace ℝ ι → ℝ} {κ σ : ℝ}
    (hκ : 0 < κ) (hσ : 0 < σ) (hU : Integrable (positionGibbsDensity U κ σ) volume) :
    underdampedGibbsMeasure U κ σ =
      (positionGibbsMeasure U κ σ).prod
        (multivariateGaussian 0 ((σ ^ 2 / (2 * κ)) • (1 : Matrix ι ι ℝ))) := by
  let S : Matrix ι ι ℝ := (σ ^ 2 / (2 * κ)) • (1 : Matrix ι ι ℝ)
  have hS : S.PosDef := Matrix.PosDef.one.smul (by positivity)
  obtain ⟨C, hC_pos, hC_eq⟩ := exp_vel_eq_const_mul_multivariateGaussianPDFReal (ι := ι) hκ hσ
  let p₁ : EuclideanSpace ℝ ι → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (positionGibbsDensity U κ σ x)
  let q₂ : EuclideanSpace ℝ ι → ℝ≥0∞ := TauCeti.Probability.multivariateGaussianPDF 0 S
  have hp₁_ae : AEMeasurable p₁ volume := hU.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hq₂_meas : Measurable q₂ := TauCeti.Probability.measurable_multivariateGaussianPDF 0 S
  have hwd_S : multivariateGaussian 0 S = volume.withDensity q₂ :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0
  have hq₂_int : ∫⁻ v, q₂ v = 1 := by
    have h1 : (multivariateGaussian 0 S) univ = 1 := measure_univ
    rwa [hwd_S, withDensity_apply _ .univ, Measure.restrict_univ] at h1
  have hvel_enn : ∀ v, ENNReal.ofReal (Real.exp (-κ * ‖v‖ ^ 2 / σ ^ 2)) =
      ENNReal.ofReal C * q₂ v := fun v ↦ by
    rw [hC_eq v, ENNReal.ofReal_mul hC_pos.le]
    exact congrArg (ENNReal.ofReal C * ·)
      (congrFun (TauCeti.Probability.multivariateGaussianPDF_def 0 S) v).symm
  have hp_prod : ∀ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      ENNReal.ofReal (underdampedGibbsDensity U κ σ z) =
        ENNReal.ofReal C * (p₁ z.1 * q₂ z.2) := fun z ↦ by
    rw [underdampedGibbsDensity_eq_mul, ENNReal.ofReal_mul (positionGibbsDensity_nonneg U κ σ z.1),
      hvel_enn z.2]
    ring
  have hZ_tot : ∫⁻ z, ENNReal.ofReal (underdampedGibbsDensity U κ σ z) =
      ENNReal.ofReal C * ∫⁻ x, p₁ x := by
    simp_rw [hp_prod]
    rw [Measure.volume_eq_prod, lintegral_const_mul'' _ (by fun_prop),
      lintegral_prod_mul hp₁_ae hq₂_meas.aemeasurable, hq₂_int, mul_one]
  have hC_ne0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC_pos).ne'
  have hC_top : ENNReal.ofReal C ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [underdampedGibbsMeasure_def, normalizedDensityMeasure_def, hZ_tot,
    positionGibbsMeasure_def, normalizedDensityMeasure_def, hwd_S]
  have : SigmaFinite (volume.withDensity p₁) :=
    SigmaFinite.withDensity_ofReal (μ := (volume : Measure (EuclideanSpace ℝ ι))) _
  have : IsFiniteMeasure (volume.withDensity q₂) :=
    ⟨by rw [withDensity_apply _ .univ, Measure.restrict_univ, hq₂_int]; exact ENNReal.one_lt_top⟩
  rw [Measure.prod_smul_left, prod_withDensity₀ hp₁_ae hq₂_meas.aemeasurable,
    ← Measure.volume_eq_prod]
  have hwd_c : volume.withDensity (fun z ↦ ENNReal.ofReal (underdampedGibbsDensity U κ σ z)) =
      ENNReal.ofReal C • volume.withDensity (fun z ↦ p₁ z.1 * q₂ z.2) := by
    have hfun : (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ENNReal.ofReal (underdampedGibbsDensity U κ σ z)) =
        ENNReal.ofReal C • fun z ↦ p₁ z.1 * q₂ z.2 := funext hp_prod
    rw [hfun, withDensity_smul' _ _ hC_top]
  rw [hwd_c, smul_smul, ENNReal.mul_inv (Or.inl hC_ne0) (Or.inl hC_top),
    mul_comm (ENNReal.ofReal C)⁻¹, mul_assoc, ENNReal.inv_mul_cancel hC_ne0 hC_top, mul_one]

omit [DecidableEq ι] in
@[simp]
theorem fst_underdampedGibbsMeasure {U : EuclideanSpace ℝ ι → ℝ} {κ σ : ℝ}
    (hκ : 0 < κ) (hσ : 0 < σ) (hU : Integrable (positionGibbsDensity U κ σ) volume) :
    (underdampedGibbsMeasure U κ σ).fst = positionGibbsMeasure U κ σ := by
  classical
  have : IsProbabilityMeasure (multivariateGaussian (0 : EuclideanSpace ℝ ι)
      ((σ ^ 2 / (2 * κ)) • (1 : Matrix ι ι ℝ))) := inferInstance
  rw [underdampedGibbsMeasure_eq_prod hκ hσ hU, Measure.fst_prod]

@[simp]
theorem snd_underdampedGibbsMeasure {U : EuclideanSpace ℝ ι → ℝ} {κ σ : ℝ}
    (hκ : 0 < κ) (hσ : 0 < σ) (hU : Integrable (positionGibbsDensity U κ σ) volume) :
    (underdampedGibbsMeasure U κ σ).snd =
      multivariateGaussian 0 ((σ ^ 2 / (2 * κ)) • (1 : Matrix ι ι ℝ)) := by
  have : IsProbabilityMeasure (positionGibbsMeasure U κ σ) :=
    isProbabilityMeasure_positionGibbsMeasure hU
  rw [underdampedGibbsMeasure_eq_prod hκ hσ hU, Measure.snd_prod]

omit [DecidableEq ι] in
/-- Position observable integrability characterization: $p \mapsto \Psi(p_1)$ is integrable under
`underdampedGibbsMeasure U κ σ` if and only if $\Psi$ is integrable under
`positionGibbsMeasure U κ σ`. -/
theorem integrable_fst_underdampedGibbsMeasure_iff {U : EuclideanSpace ℝ ι → ℝ} {κ σ : ℝ}
    (hκ : 0 < κ) (hσ : 0 < σ) (hU : Integrable (positionGibbsDensity U κ σ) volume)
    (Ψ : EuclideanSpace ℝ ι → ℝ) :
    Integrable (fun p ↦ Ψ p.1) (underdampedGibbsMeasure U κ σ) ↔
      Integrable Ψ (positionGibbsMeasure U κ σ) := by
  classical
  have : IsProbabilityMeasure (positionGibbsMeasure U κ σ) :=
    isProbabilityMeasure_positionGibbsMeasure hU
  rw [underdampedGibbsMeasure_eq_prod hκ hσ hU]
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ ι) ((σ ^ 2 / (2 * κ)) • (1 : Matrix ι ι ℝ))
  constructor
  · intro h
    obtain ⟨_, hv⟩ := (h.prod_left_ae (μ := positionGibbsMeasure U κ σ) (ν := ν)).exists
    exact hv
  · intro h; simpa only [mul_one] using h.mul_prod (integrable_const (1 : ℝ) (μ := ν))

omit [DecidableEq ι] in
/-- **Position Marginal Expectation Identity**: for $\kappa > 0$, $\sigma > 0$, Lebesgue-integrable
position Gibbs density, and any observable $\Psi : \ell^2(\iota) \to \mathbb{R}$,
$\int \Psi(x)\,\mathrm{d}\pi(x, v) = \int \Psi(x)\,\mathrm{d}\tilde{\pi}(x)$. -/
theorem integral_fst_underdampedGibbsMeasure {U : EuclideanSpace ℝ ι → ℝ} {κ σ : ℝ}
    (hκ : 0 < κ) (hσ : 0 < σ) (hU : Integrable (positionGibbsDensity U κ σ) volume)
    (Ψ : EuclideanSpace ℝ ι → ℝ) :
    ∫ p, Ψ p.1 ∂(underdampedGibbsMeasure U κ σ) = ∫ x, Ψ x ∂(positionGibbsMeasure U κ σ) := by
  by_cases hΨ : Integrable Ψ (positionGibbsMeasure U κ σ)
  · have hfst : (underdampedGibbsMeasure U κ σ).map Prod.fst = positionGibbsMeasure U κ σ :=
      fst_underdampedGibbsMeasure hκ hσ hU
    rw [← hfst] at hΨ ⊢
    exact (integral_map measurable_fst.aemeasurable hΨ.aestronglyMeasurable).symm
  · have hΨ' : ¬ Integrable (fun p ↦ Ψ p.1) (underdampedGibbsMeasure U κ σ) := by
      rwa [integrable_fst_underdampedGibbsMeasure_iff hκ hσ hU]
    rw [integral_undef hΨ', integral_undef hΨ]

omit [DecidableEq ι] in
/-- Non-vacuity witness: for `hmcHarmonicPotential` and $\kappa, \sigma > 0$,
`positionGibbsDensity hmcHarmonicPotential κ σ` is Lebesgue integrable on `EuclideanSpace ℝ ι`. -/
theorem integrable_positionGibbsDensity_hmcHarmonicPotential {κ σ : ℝ}
    (hκ : 0 < κ) (hσ : 0 < σ) :
    Integrable (positionGibbsDensity (ι := ι) hmcHarmonicPotential κ σ) volume := by
  have heq : positionGibbsDensity (ι := ι) hmcHarmonicPotential κ σ =
      fun x ↦ Real.exp (-κ * ‖x‖ ^ 2 / σ ^ 2) := by
    ext x; rw [positionGibbsDensity_def, hmcHarmonicPotential_def]; congr 1; ring
  rw [heq]; exact integrable_exp_vel hκ hσ

/-- For `hmcHarmonicPotential` and $\kappa, \sigma > 0$, `positionGibbsMeasure` coincides with
$\mathcal{N}(0, (\sigma^2 / (2\kappa)) I)$. -/
theorem positionGibbsMeasure_hmcHarmonicPotential {κ σ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) :
    positionGibbsMeasure (ι := ι) hmcHarmonicPotential κ σ =
      multivariateGaussian 0 ((σ ^ 2 / (2 * κ)) • (1 : Matrix ι ι ℝ)) := by
  let S : Matrix ι ι ℝ := (σ ^ 2 / (2 * κ)) • (1 : Matrix ι ι ℝ)
  have hS : S.PosDef := Matrix.PosDef.one.smul (by positivity)
  obtain ⟨C, hC_pos, hC_eq⟩ := exp_vel_eq_const_mul_multivariateGaussianPDFReal (ι := ι) hκ hσ
  let q := TauCeti.Probability.multivariateGaussianPDF 0 S
  have hdens : ∀ x, ENNReal.ofReal (positionGibbsDensity hmcHarmonicPotential κ σ x) =
      ENNReal.ofReal C * q x := fun x ↦ by
    have hx : positionGibbsDensity hmcHarmonicPotential κ σ x =
        Real.exp (-κ * ‖x‖ ^ 2 / σ ^ 2) := by
      rw [positionGibbsDensity_def, hmcHarmonicPotential_def]; congr 1; ring
    rw [hx, hC_eq x, ENNReal.ofReal_mul hC_pos.le]
    exact congrArg (ENNReal.ofReal C * ·)
      (congrFun (TauCeti.Probability.multivariateGaussianPDF_def 0 S) x).symm
  have hwd_S : multivariateGaussian 0 S = volume.withDensity q :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0
  have hq_int : ∫⁻ x, q x = 1 := by
    have h1 : (multivariateGaussian 0 S) univ = 1 := measure_univ
    rwa [hwd_S, withDensity_apply _ .univ, Measure.restrict_univ] at h1
  have hC_ne0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC_pos).ne'
  have hC_top : ENNReal.ofReal C ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfun : (fun x ↦ ENNReal.ofReal (positionGibbsDensity hmcHarmonicPotential κ σ x)) =
      fun x ↦ ENNReal.ofReal C * q x := funext hdens
  rw [positionGibbsMeasure_def, normalizedDensityMeasure_def, hwd_S, hfun,
    lintegral_const_mul _ (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S),
    hq_int, mul_one]
  have hfun2 : (fun x ↦ ENNReal.ofReal C * q x) = ENNReal.ofReal C • q := rfl
  rw [hfun2, withDensity_smul' _ _ hC_top, smul_smul, ENNReal.inv_mul_cancel hC_ne0 hC_top,
    one_smul]

/-- For `hmcHarmonicPotential` and $\kappa, \sigma > 0$, `underdampedGibbsMeasure` factors as the
product of two copies of $\mathcal{N}(0, (\sigma^2 / (2\kappa)) I)$. -/
theorem underdampedGibbsMeasure_hmcHarmonicPotential {κ σ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) :
    underdampedGibbsMeasure (ι := ι) hmcHarmonicPotential κ σ =
      (multivariateGaussian 0 ((σ ^ 2 / (2 * κ)) • (1 : Matrix ι ι ℝ))).prod
        (multivariateGaussian 0 ((σ ^ 2 / (2 * κ)) • (1 : Matrix ι ι ℝ))) := by
  rw [underdampedGibbsMeasure_eq_prod hκ hσ
    (integrable_positionGibbsDensity_hmcHarmonicPotential hκ hσ),
    positionGibbsMeasure_hmcHarmonicPotential hκ hσ]

omit [DecidableEq ι] in
/-- Non-tautology / normalizability sharpness witness: on any nonempty `EuclideanSpace ℝ ι`, the
flat potential $U = 0$ fails Lebesgue integrability of `positionGibbsDensity 0 κ σ`. -/
theorem not_integrable_positionGibbsDensity_zero [Nonempty ι] (κ σ : ℝ) :
    ¬ Integrable (positionGibbsDensity (0 : EuclideanSpace ℝ ι → ℝ) κ σ) volume := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have : Nontrivial (EuclideanSpace ℝ ι) :=
    ⟨0, EuclideanSpace.single i₀ 1, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i₀) h; simp at h0⟩
  have heq : positionGibbsDensity (0 : EuclideanSpace ℝ ι → ℝ) κ σ = fun _ ↦ (1 : ℝ) :=
    funext (positionGibbsDensity_zero_potential κ σ)
  rw [heq, integrable_const_iff]
  simp [isFiniteMeasure_iff, measure_univ_of_isAddLeftInvariant]

end GibbsFactorization

/-! ### 2. Infinitesimal Underdamped Langevin Generator and Formal Gibbs Stationarity -/

section GeneratorAndStationarity

variable {ι : Type*} [Fintype ι]

/-- Velocity Laplacian $(\Delta_v f)(x, v) = \sum_{i \in \iota} \partial_{v_i}^2 f(x, v)$ on
$\ell^2(\iota) \times \ell^2(\iota)$. -/
noncomputable def velocityLaplacian (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ)
    (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℝ :=
  ∑ i : ι, fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ f (p.1, z)) w (EuclideanSpace.basisFun ι ℝ i))
    p.2 (EuclideanSpace.basisFun ι ℝ i)

theorem velocityLaplacian_def (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ)
    (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    velocityLaplacian f p =
      ∑ i : ι, fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ f (p.1, z)) w (EuclideanSpace.basisFun ι ℝ i))
        p.2 (EuclideanSpace.basisFun ι ℝ i) := rfl

/-- Antisymmetric Hamiltonian Liouville operator
$(\mathcal{L}_{\mathrm{ham}, U} f)(x, v) = D_x f(x, v)(v) - D_v f(x, v)(\nabla U(x))$. -/
noncomputable def hamiltonianLiouvilleOp (U : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ)
    (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℝ :=
  fderiv ℝ (fun x ↦ f (x, p.2)) p.1 p.2 -
    fderiv ℝ (fun v ↦ f (p.1, v)) p.2 (gradient U p.1)

theorem hamiltonianLiouvilleOp_def (U : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ)
    (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    hamiltonianLiouvilleOp U f p =
      fderiv ℝ (fun x ↦ f (x, p.2)) p.1 p.2 -
        fderiv ℝ (fun v ↦ f (p.1, v)) p.2 (gradient U p.1) := rfl

/-- Symmetric velocity Ornstein–Uhlenbeck generator
$(\mathcal{L}_{\mathrm{OU}, \kappa, \sigma} f)(x, v) = -\kappa\,D_v f(x, v)(v) +
(\sigma^2 / 2)(\Delta_v f)(x, v)$. -/
noncomputable def velocityOUGenerator (κ σ : ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ)
    (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℝ :=
  -κ * fderiv ℝ (fun v ↦ f (p.1, v)) p.2 p.2 + (σ ^ 2 / 2) * velocityLaplacian f p

theorem velocityOUGenerator_def (κ σ : ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ)
    (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    velocityOUGenerator κ σ f p =
      -κ * fderiv ℝ (fun v ↦ f (p.1, v)) p.2 p.2 + (σ ^ 2 / 2) * velocityLaplacian f p := rfl

/-- Infinitesimal kinetic (underdamped) Langevin generator
$(\mathcal{L}_{b, \kappa, \sigma} f)(x, v) = D_x f(x, v)(v) + D_v f(x, v)(b(x) - \kappa v) +
(\sigma^2 / 2)(\Delta_v f)(x, v)$. -/
noncomputable def underdampedGenerator (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (κ σ : ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ)
    (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℝ :=
  fderiv ℝ (fun x ↦ f (x, p.2)) p.1 p.2 +
    fderiv ℝ (fun v ↦ f (p.1, v)) p.2 (b p.1 - κ • p.2) +
    (σ ^ 2 / 2) * velocityLaplacian f p

theorem underdampedGenerator_def (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (κ σ : ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ)
    (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    underdampedGenerator b κ σ f p =
      fderiv ℝ (fun x ↦ f (x, p.2)) p.1 p.2 +
        fderiv ℝ (fun v ↦ f (p.1, v)) p.2 (b p.1 - κ • p.2) +
        (σ ^ 2 / 2) * velocityLaplacian f p := rfl

theorem underdampedGenerator_const (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (κ σ c : ℝ)
    (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    underdampedGenerator b κ σ (fun _ ↦ c) p = 0 := by
  simp [underdampedGenerator_def, velocityLaplacian_def]

/-- Gradient inner-product representation of `ProbabilityTheory.underdampedGenerator` whenever $f$
is partially Fréchet differentiable at $(x, v)$. -/
theorem underdampedGenerator_eq_inner_gradient
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (κ σ : ℝ)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ} {x v : EuclideanSpace ℝ ι}
    (hfx : DifferentiableAt ℝ (fun y ↦ f (y, v)) x)
    (hfv : DifferentiableAt ℝ (fun w ↦ f (x, w)) v) :
    underdampedGenerator b κ σ f (x, v) =
      ⟪v, gradient (fun y ↦ f (y, v)) x⟫ +
        ⟪b x - κ • v, gradient (fun w ↦ f (x, w)) v⟫ +
        (σ ^ 2 / 2) * velocityLaplacian f (x, v) := by
  rw [underdampedGenerator_def]
  have hx := hfx.hasGradientAt.hasFDerivAt.fderiv
  have hv := hfv.hasGradientAt.hasFDerivAt.fderiv
  dsimp only
  rw [hx, hv, InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
    real_inner_comm (gradient (fun y ↦ f (y, v)) x) v,
    real_inner_comm (gradient (fun w ↦ f (x, w)) v)]

/-- **Conservative Generator Splitting**: for conservative drift $b = -\nabla U$,
`ProbabilityTheory.underdampedGenerator` splits pointwise into
`ProbabilityTheory.hamiltonianLiouvilleOp` plus `ProbabilityTheory.velocityOUGenerator`. -/
theorem underdampedGenerator_neg_gradient_eq_add
    (U : EuclideanSpace ℝ ι → ℝ) (κ σ : ℝ) (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ)
    (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    underdampedGenerator (- fun x ↦ gradient U x) κ σ f p =
      hamiltonianLiouvilleOp U f p + velocityOUGenerator κ σ f p := by
  rw [underdampedGenerator_def, hamiltonianLiouvilleOp_def, velocityOUGenerator_def]
  simp only [Pi.neg_apply, map_sub, map_neg, map_smul, smul_eq_mul]; ring

private lemma hasFDerivAt_underdampedGibbsDensity_fst {U : EuclideanSpace ℝ ι → ℝ} {κ σ : ℝ}
    {x : EuclideanSpace ℝ ι} (hU : DifferentiableAt ℝ U x) (v : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun y ↦ underdampedGibbsDensity U κ σ (y, v))
      (((-2 * κ / σ ^ 2) * underdampedGibbsDensity U κ σ (x, v)) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (gradient U x)) x := by
  have h1 : HasFDerivAt (fun y ↦ -κ * (2 * U y + ‖v‖ ^ 2) / σ ^ 2)
      ((-2 * κ / σ ^ 2) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (gradient U x)) x :=
    ((hU.hasGradientAt.hasFDerivAt.const_mul (-2 * κ / σ ^ 2)).add_const
      (-κ * ‖v‖ ^ 2 / σ ^ 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by dsimp only; ring)
  have hexp := h1.exp
  have hfun : (fun y ↦ Real.exp (-κ * (2 * U y + ‖v‖ ^ 2) / σ ^ 2)) =
      fun y ↦ underdampedGibbsDensity U κ σ (y, v) := rfl
  rw [hfun] at hexp
  refine hexp.congr_fderiv ?_
  ext h; simp only [smul_apply, smul_eq_mul]; rw [underdampedGibbsDensity_def]; ring

private lemma hasFDerivAt_underdampedGibbsDensity_snd (U : EuclideanSpace ℝ ι → ℝ) (κ σ : ℝ)
    (x v : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun w ↦ underdampedGibbsDensity U κ σ (x, w))
      (((-2 * κ / σ ^ 2) * underdampedGibbsDensity U κ σ (x, v)) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) v) v := by
  have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) v) v :=
    hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_hmcHarmonicPotential v)
  have h1 : HasFDerivAt (fun w ↦ -κ * (2 * U x + ‖w‖ ^ 2) / σ ^ 2)
      ((-2 * κ / σ ^ 2) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) v) v :=
    ((hsq.const_mul (-2 * κ / σ ^ 2)).add_const (-2 * κ * U x / σ ^ 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hexp := h1.exp
  have hfun : (fun w ↦ Real.exp (-κ * (2 * U x + ‖w‖ ^ 2) / σ ^ 2)) =
      fun w ↦ underdampedGibbsDensity U κ σ (x, w) := rfl
  rw [hfun] at hexp
  refine hexp.congr_fderiv ?_
  ext h; simp only [smul_apply, smul_eq_mul]; rw [underdampedGibbsDensity_def]; ring

private lemma contDiff_underdampedGibbsDensity_fst {U : EuclideanSpace ℝ ι → ℝ}
    (hU : ContDiff ℝ 1 U) (κ σ : ℝ) (v : EuclideanSpace ℝ ι) :
    ContDiff ℝ 1 (fun x ↦ underdampedGibbsDensity U κ σ (x, v)) := by
  have hfun : (fun x ↦ underdampedGibbsDensity U κ σ (x, v)) =
      fun x ↦ Real.exp ((-κ / σ ^ 2) * (2 * U x + ‖v‖ ^ 2)) := by
    ext x; rw [underdampedGibbsDensity_def]; congr 1; ring
  rw [hfun]; exact (contDiff_const.mul ((contDiff_const.mul hU).add contDiff_const)).exp

private lemma contDiff_underdampedGibbsDensity_snd (U : EuclideanSpace ℝ ι → ℝ) (κ σ : ℝ)
    (x : EuclideanSpace ℝ ι) :
    ContDiff ℝ 1 (fun v ↦ underdampedGibbsDensity U κ σ (x, v)) := by
  have hfun : (fun v ↦ underdampedGibbsDensity U κ σ (x, v)) =
      fun v ↦ Real.exp ((-κ / σ ^ 2) * (2 * U x + ‖v‖ ^ 2)) := by
    ext v; rw [underdampedGibbsDensity_def]; congr 1; ring
  rw [hfun]
  exact (contDiff_const.mul (contDiff_const.add ((contDiff_norm_sq ℝ).of_le le_top))).exp

end GeneratorAndStationarity

section GeneratorIntegrals

private lemma fderiv_fst_eq_joint {ι : Type*} [Finite ι]
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    {x v : EuclideanSpace ℝ ι} (hf : DifferentiableAt ℝ f (x, v)) (h : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun y ↦ f (y, v)) x h = fderiv ℝ f (x, v) (h, 0) := by
  have : Fintype ι := Fintype.ofFinite ι
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ (y, v))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)) x :=
    hasFDerivAt_prodMk_left x v
  exact congrArg (fun (L : EuclideanSpace ℝ ι →L[ℝ] ℝ) ↦ L h)
    (hf.hasFDerivAt.comp x h1).fderiv

private lemma fderiv_snd_eq_joint {ι : Type*} [Finite ι]
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    {x v : EuclideanSpace ℝ ι} (hf : DifferentiableAt ℝ f (x, v)) (h : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun w ↦ f (x, w)) v h = fderiv ℝ f (x, v) (0, h) := by
  have : Fintype ι := Fintype.ofFinite ι
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ ι ↦ (x, w))
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)) v :=
    hasFDerivAt_prodMk_right x v
  exact congrArg (fun (L : EuclideanSpace ℝ ι →L[ℝ] ℝ) ↦ L h)
    (hf.hasFDerivAt.comp v h1).fderiv

variable {ι : Type*} [Fintype ι]

private lemma continuous_underdampedGibbsDensity {U : EuclideanSpace ℝ ι → ℝ}
    (hU : Continuous U) (κ σ : ℝ) : Continuous (underdampedGibbsDensity U κ σ) := by
  have hfun : underdampedGibbsDensity U κ σ =
      fun p ↦ Real.exp (-κ * (2 * U p.1 + ‖p.2‖ ^ 2) / σ ^ 2) := rfl
  rw [hfun]; fun_prop

private lemma continuous_gradient_of_contDiff {U : EuclideanSpace ℝ ι → ℝ}
    (hU : ContDiff ℝ 1 U) : Continuous (gradient U) := by
  have hUd : Differentiable ℝ U := hU.differentiable one_ne_zero
  have heq : gradient U = fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm
      (fderiv ℝ U x) := funext fun x ↦ (hUd x).hasGradientAt.gradient
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.continuous.comp
    (hU.continuous_fderiv one_ne_zero)

private lemma integrable_of_support_subset_compact {α : Type*} [TopologicalSpace α] [T2Space α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    {g : α → ℝ} {K : Set α} (hg : Continuous g) (hK : IsCompact K)
    (hsub : ∀ x, g x ≠ 0 → x ∈ K) : Integrable g μ :=
  hg.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ hsub x hx)

private lemma integrable_hamiltonianLiouvilleOp_mul_underdampedGibbsDensity
    {U : EuclideanSpace ℝ ι → ℝ} (hU : ContDiff ℝ 1 U) (κ σ : ℝ)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) :
    Integrable (fun p ↦ hamiltonianLiouvilleOp U f p * underdampedGibbsDensity U κ σ p) volume := by
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hdf : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hgradU : Continuous (gradient U) := continuous_gradient_of_contDiff hU
  have hφ : Continuous (underdampedGibbsDensity U κ σ) :=
    continuous_underdampedGibbsDensity hU.continuous κ σ
  have heq : (fun p ↦ hamiltonianLiouvilleOp U f p * underdampedGibbsDensity U κ σ p) =
      fun p ↦ (fderiv ℝ f p (p.2, 0) - fderiv ℝ f p (0, gradient U p.1)) *
        underdampedGibbsDensity U κ σ p := by
    ext p; rw [hamiltonianLiouvilleOp_def, fderiv_fst_eq_joint (hfd p) p.2,
      fderiv_snd_eq_joint (hfd p) (gradient U p.1)]
  rw [heq]
  exact integrable_of_support_subset_compact
    ((((hdf.clm_apply (continuous_snd.prodMk continuous_const)).sub
      (hdf.clm_apply (continuous_const.prodMk (hgradU.comp continuous_fst))))).mul hφ) hfc
    fun p hp ↦ by_contra fun hnot ↦ hp (by simp [fderiv_of_notMem_tsupport ℝ hnot])

/-- **Phase-Space Liouville Stationarity**: for $U \in C^1$ and $f \in C^1_c$, the Hamiltonian
Liouville action on $f$ integrates to zero against `underdampedGibbsDensity U κ σ`. -/
theorem integral_hamiltonianLiouvilleOp_mul_underdampedGibbsDensity
    {U : EuclideanSpace ℝ ι → ℝ} (hU : ContDiff ℝ 1 U) (κ σ : ℝ)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) :
    ∫ p, hamiltonianLiouvilleOp U f p * underdampedGibbsDensity U κ σ p = 0 := by
  let φ := underdampedGibbsDensity U κ σ
  have hUd : Differentiable ℝ U := hU.differentiable one_ne_zero
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hφ_cont : Continuous φ := continuous_underdampedGibbsDensity hU.continuous κ σ
  have hgradU_cont : Continuous (gradient U) := continuous_gradient_of_contDiff hU
  have hdf_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  let A : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ :=
    fun p ↦ fderiv ℝ (fun x ↦ f (x, p.2)) p.1 p.2 * φ p
  let B : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ :=
    fun p ↦ fderiv ℝ (fun v ↦ f (p.1, v)) p.2 (gradient U p.1) * φ p
  let M : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ :=
    fun p ↦ (2 * κ / σ ^ 2) * ⟪gradient U p.1, p.2⟫ * f p * φ p
  have hsupp_df : ∀ p, fderiv ℝ f p ≠ 0 → p ∈ tsupport f :=
    fun p hp ↦ by_contra fun hnot ↦ hp (fderiv_of_notMem_tsupport ℝ hnot)
  have hA_int : Integrable A volume := by
    have hA_eq : A = fun p ↦ fderiv ℝ f p (p.2, 0) * φ p :=
      funext fun p ↦ congrArg (· * φ p) (fderiv_fst_eq_joint (hfd p) p.2)
    rw [hA_eq]
    exact integrable_of_support_subset_compact
      ((hdf_cont.clm_apply (continuous_snd.prodMk continuous_const)).mul hφ_cont) hfc
      fun p hp ↦ hsupp_df p fun h0 ↦ hp (by simp [h0])
  have hB_int : Integrable B volume := by
    have hB_eq : B = fun p ↦ fderiv ℝ f p (0, gradient U p.1) * φ p :=
      funext fun p ↦ congrArg (· * φ p) (fderiv_snd_eq_joint (hfd p) (gradient U p.1))
    rw [hB_eq]
    exact integrable_of_support_subset_compact
      ((hdf_cont.clm_apply (continuous_const.prodMk (hgradU_cont.comp continuous_fst))).mul
        hφ_cont) hfc fun p hp ↦ hsupp_df p fun h0 ↦ hp (by simp [h0])
  have hM_int : Integrable M volume :=
    integrable_of_support_subset_compact (by dsimp only [M]; fun_prop) hfc
      fun p hp ↦ subset_tsupport f fun h0 ↦ hp (by simp [M, h0])
  have hA_slice : ∀ v : EuclideanSpace ℝ ι, ∫ x, A (x, v) = ∫ x, M (x, v) := fun v ↦ by
    let g : EuclideanSpace ℝ ι → ℝ := fun x ↦ f (x, v) * φ (x, v)
    have hg_cd : ContDiff ℝ 1 g :=
      (hf.comp (contDiff_id.prodMk contDiff_const)).mul
        (contDiff_underdampedGibbsDensity_fst hU κ σ v)
    have hg_cs : HasCompactSupport g :=
      HasCompactSupport.of_support_subset_isCompact (hfc.image continuous_fst) fun x hx ↦
        ⟨(x, v), subset_tsupport f fun h0 ↦ hx (by simp [g, h0]), rfl⟩
    have hzero := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
      (μ := volume) hg_cd hg_cs v
    have hderiv : ∀ x, fderiv ℝ g x v = A (x, v) - M (x, v) := fun x ↦ by
      have hf1 : DifferentiableAt ℝ (fun y ↦ f (y, v)) x :=
        (hfd (x, v)).comp x (differentiableAt_id.prodMk (differentiableAt_const v))
      have happ := congrArg (fun L ↦ L v)
        (hf1.hasFDerivAt.mul
          (hasFDerivAt_underdampedGibbsDensity_fst (κ := κ) (σ := σ) (hUd x) v)).fderiv
      simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul] at happ
      change fderiv ℝ ((fun y ↦ f (y, v)) * fun y ↦ φ (y, v)) x v = A (x, v) - M (x, v)
      rw [happ]; dsimp only [A, M, φ]; ring
    simp_rw [hderiv] at hzero
    have hAx : Integrable (fun x ↦ A (x, v)) volume := by
      have heq : (fun x ↦ A (x, v)) = fun x ↦ fderiv ℝ f (x, v) (v, 0) * φ (x, v) :=
        funext fun x ↦ congrArg (· * φ (x, v)) (fderiv_fst_eq_joint (hfd (x, v)) v)
      rw [heq]
      exact integrable_of_support_subset_compact
        (((hdf_cont.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const).mul
          (hφ_cont.comp (continuous_id.prodMk continuous_const)))
        (hfc.image continuous_fst) fun x hx ↦ ⟨(x, v), hsupp_df _ fun h0 ↦ hx (by simp [h0]), rfl⟩
    have hMx : Integrable (fun x ↦ M (x, v)) volume :=
      integrable_of_support_subset_compact (by dsimp only [M]; fun_prop)
        (hfc.image continuous_fst) fun x hx ↦
          ⟨(x, v), subset_tsupport f fun h0 ↦ hx (by simp [M, h0]), rfl⟩
    rw [integral_sub hAx hMx] at hzero; exact sub_eq_zero.mp hzero
  have hB_slice : ∀ x : EuclideanSpace ℝ ι, ∫ v, B (x, v) = ∫ v, M (x, v) := fun x ↦ by
    let h : EuclideanSpace ℝ ι → ℝ := fun v ↦ f (x, v) * φ (x, v)
    have hh_cd : ContDiff ℝ 1 h :=
      (hf.comp (contDiff_const.prodMk contDiff_id)).mul
        (contDiff_underdampedGibbsDensity_snd U κ σ x)
    have hh_cs : HasCompactSupport h :=
      HasCompactSupport.of_support_subset_isCompact (hfc.image continuous_snd) fun v hv ↦
        ⟨(x, v), subset_tsupport f fun h0 ↦ hv (by simp [h, h0]), rfl⟩
    have hzero := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
      (μ := volume) hh_cd hh_cs (gradient U x)
    have hderiv : ∀ v, fderiv ℝ h v (gradient U x) = B (x, v) - M (x, v) := fun v ↦ by
      have hf1 : DifferentiableAt ℝ (fun w ↦ f (x, w)) v :=
        (hfd (x, v)).comp v ((differentiableAt_const x).prodMk differentiableAt_id)
      have happ := congrArg (fun L ↦ L (gradient U x))
        (hf1.hasFDerivAt.mul (hasFDerivAt_underdampedGibbsDensity_snd U κ σ x v)).fderiv
      simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul] at happ
      change fderiv ℝ ((fun w ↦ f (x, w)) * fun w ↦ φ (x, w)) v (gradient U x) =
        B (x, v) - M (x, v)
      rw [happ]; dsimp only [B, M, φ]; rw [real_inner_comm v (gradient U x)]; ring
    simp_rw [hderiv] at hzero
    have hBv : Integrable (fun v ↦ B (x, v)) volume := by
      have heq : (fun v ↦ B (x, v)) = fun v ↦ fderiv ℝ f (x, v) (0, gradient U x) * φ (x, v) :=
        funext fun v ↦ congrArg (· * φ (x, v)) (fderiv_snd_eq_joint (hfd (x, v)) (gradient U x))
      rw [heq]
      exact integrable_of_support_subset_compact
        (((hdf_cont.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const).mul
          (hφ_cont.comp (continuous_const.prodMk continuous_id)))
        (hfc.image continuous_snd) fun v hv ↦ ⟨(x, v), hsupp_df _ fun h0 ↦ hv (by simp [h0]), rfl⟩
    have hMv : Integrable (fun v ↦ M (x, v)) volume :=
      integrable_of_support_subset_compact (by dsimp only [M]; fun_prop)
        (hfc.image continuous_snd) fun v hv ↦
          ⟨(x, v), subset_tsupport f fun h0 ↦ hv (by simp [M, h0]), rfl⟩
    rw [integral_sub hBv hMv] at hzero; exact sub_eq_zero.mp hzero
  have hsub : (fun p ↦ hamiltonianLiouvilleOp U f p * φ p) = fun p ↦ A p - B p := by
    ext p; rw [hamiltonianLiouvilleOp_def]; ring
  rw [hsub, integral_sub hA_int hB_int]
  have hIA : ∫ p, A p = ∫ p, M p := by
    rw [Measure.volume_eq_prod] at hA_int hM_int ⊢
    rw [integral_prod_symm _ hA_int, integral_prod_symm _ hM_int]
    exact integral_congr_ae (ae_of_all _ hA_slice)
  have hIB : ∫ p, B p = ∫ p, M p := by
    rw [Measure.volume_eq_prod] at hB_int hM_int ⊢
    rw [integral_prod _ hB_int, integral_prod _ hM_int]
    exact integral_congr_ae (ae_of_all _ hB_slice)
  rw [hIA, hIB, sub_self]

/-- **Fiberwise Velocity Ornstein–Uhlenbeck Stationarity**: for $\sigma \neq 0$ and $f \in C^2_c$,
at every fixed position $x \in \ell^2(\iota)$, the velocity integral of
`velocityOUGenerator κ σ f (x, v) * underdampedGibbsDensity U κ σ (x, v)` vanishes. -/
theorem integral_velocityOUGenerator_fiber_eq_zero
    (U : EuclideanSpace ℝ ι → ℝ) (κ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) (x : EuclideanSpace ℝ ι) :
    ∫ v, velocityOUGenerator κ σ f (x, v) * underdampedGibbsDensity U κ σ (x, v) = 0 := by
  let φ := fun v : EuclideanSpace ℝ ι ↦ underdampedGibbsDensity U κ σ (x, v)
  have hφ_cd : ContDiff ℝ 1 φ := contDiff_underdampedGibbsDensity_snd U κ σ x
  have hfx_cd2 : ContDiff ℝ 2 (fun v ↦ f (x, v)) :=
    hf.comp (contDiff_const.prodMk contDiff_id)
  have hfx_cs : HasCompactSupport (fun v ↦ f (x, v)) :=
    HasCompactSupport.of_support_subset_isCompact (hfc.image continuous_snd) fun v hv ↦
      ⟨(x, v), subset_tsupport f hv, rfl⟩
  let e := EuclideanSpace.basisFun ι ℝ
  let ψ : ι → EuclideanSpace ℝ ι → ℝ :=
    fun i v ↦ (σ ^ 2 / 2) * fderiv ℝ (fun z ↦ f (x, z)) v (e i) * φ v
  have hψ_cd : ∀ i, ContDiff ℝ 1 (ψ i) := fun i ↦
    ((contDiff_const.mul ((hfx_cd2.fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiff_const))).mul hφ_cd
  have hψ_cs : ∀ i, HasCompactSupport (ψ i) := fun i ↦
    HasCompactSupport.of_support_subset_isCompact hfx_cs fun v hv ↦
      by_contra fun hnot ↦ hv (by simp [ψ, fderiv_of_notMem_tsupport ℝ hnot])
  have hpoint : ∀ v : EuclideanSpace ℝ ι,
      velocityOUGenerator κ σ f (x, v) * φ v = ∑ i : ι, fderiv ℝ (ψ i) v (e i) := fun v ↦ by
    have hsum_dir : ∑ i : ι, fderiv ℝ (ψ i) v (e i) =
        ∑ i : ι, ((σ ^ 2 / 2) * fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ f (x, z)) w (e i)) v (e i) -
          κ * (v i) * fderiv ℝ (fun z ↦ f (x, z)) v (e i)) * φ v := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hd1 : DifferentiableAt ℝ (fun w ↦ (σ ^ 2 / 2) * fderiv ℝ (fun z ↦ f (x, z)) w (e i)) v :=
        (((hfx_cd2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero v).clm_apply
          (differentiableAt_const (e i))).const_mul (σ ^ 2 / 2)
      have happ := congrArg (fun L ↦ L (e i))
        (hd1.hasFDerivAt.mul (hasFDerivAt_underdampedGibbsDensity_snd U κ σ x v)).fderiv
      simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul] at happ
      have hψ_eq : ψ i = (fun w ↦ (σ ^ 2 / 2) * fderiv ℝ (fun z ↦ f (x, z)) w (e i)) * φ := rfl
      have hrw : fderiv ℝ (fun w ↦ (σ ^ 2 / 2) * fderiv ℝ (fun z ↦ f (x, z)) w (e i)) v (e i) =
          (σ ^ 2 / 2) * fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ f (x, z)) w (e i)) v (e i) := by
        rw [fderiv_const_mul (((hfx_cd2.fderiv_right (m := 1) (by norm_num)).differentiable
          one_ne_zero v).clm_apply (differentiableAt_const (e i))), smul_apply, smul_eq_mul]
      rw [hψ_eq, happ, hrw, EuclideanSpace.inner_basisFun_real]
      have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
      dsimp only [φ]; field_simp [hσ2]; ring
    rw [hsum_dir, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hv_lin : ∑ i : ι, κ * v i * fderiv ℝ (fun z ↦ f (x, z)) v (e i) =
        κ * fderiv ℝ (fun z ↦ f (x, z)) v v := by
      have hv_repr : ∑ i : ι, v i • e i = v := e.sum_repr v
      calc ∑ i : ι, κ * v i * fderiv ℝ (fun z ↦ f (x, z)) v (e i)
          = κ * ∑ i : ι, fderiv ℝ (fun z ↦ f (x, z)) v (v i • e i) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_smul, smul_eq_mul]; ring
        _ = κ * fderiv ℝ (fun z ↦ f (x, z)) v (∑ i : ι, v i • e i) := by rw [map_sum]
        _ = κ * fderiv ℝ (fun z ↦ f (x, z)) v v := by rw [hv_repr]
    rw [hv_lin, velocityOUGenerator_def, velocityLaplacian_def]; dsimp only [e]; ring
  rw [funext hpoint, integral_finsetSum _ fun i _ ↦
    TauCeti.integrable_fderiv_apply_of_hasCompactSupport (hψ_cd i) (hψ_cs i) (e i)]
  exact Finset.sum_eq_zero fun i _ ↦
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hψ_cd i) (hψ_cs i) (e i)

omit [Fintype ι] in
private lemma continuous_sum_univ {α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integrable_velocityOUGenerator_mul_underdampedGibbsDensity
    {U : EuclideanSpace ℝ ι → ℝ} (hU : Continuous U) (κ σ : ℝ)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) :
    Integrable (fun p ↦ velocityOUGenerator κ σ f p * underdampedGibbsDensity U κ σ p) volume := by
  have hφ_cont : Continuous (underdampedGibbsDensity U κ σ) :=
    continuous_underdampedGibbsDensity hU κ σ
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hdf1_cont : Continuous (fderiv ℝ f) := hf.of_le one_le_two |>.continuous_fderiv one_ne_zero
  have hdf2_cont : Continuous (fderiv ℝ (fderiv ℝ f)) := hf1.continuous_fderiv one_ne_zero
  have hf_diff : Differentiable ℝ f := hf.of_le one_le_two |>.differentiable one_ne_zero
  have hf1_diff : Differentiable ℝ (fderiv ℝ f) := hf1.differentiable one_ne_zero
  let e := EuclideanSpace.basisFun ι ℝ
  have hlap_eq : ∀ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      velocityLaplacian f p = ∑ i : ι, fderiv ℝ (fderiv ℝ f) p (0, e i) (0, e i) := fun p ↦ by
    rw [velocityLaplacian_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : (fun w ↦ fderiv ℝ (fun z ↦ f (p.1, z)) w (e i)) =
        fun w ↦ fderiv ℝ f (p.1, w) (0, e i) :=
      funext fun w ↦ fderiv_snd_eq_joint (hf_diff (p.1, w)) (e i)
    rw [hinner]
    have hcomp : HasFDerivAt (fun w ↦ fderiv ℝ f (p.1, w))
        ((fderiv ℝ (fderiv ℝ f) p).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))) p.2 :=
      (hf1_diff p).hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
    simpa using congrArg (fun L ↦ L (e i)) (hcomp.clm_apply (hasFDerivAt_const (0, e i) p.2)).fderiv
  have heq : (fun p ↦ velocityOUGenerator κ σ f p * underdampedGibbsDensity U κ σ p) =
      fun p ↦ (-κ * fderiv ℝ f p (0, p.2) +
        (σ ^ 2 / 2) * ∑ i : ι, fderiv ℝ (fderiv ℝ f) p (0, e i) (0, e i)) *
          underdampedGibbsDensity U κ σ p := by
    ext p; rw [velocityOUGenerator_def, fderiv_snd_eq_joint (hf_diff p) p.2, hlap_eq p]
  rw [heq]
  have hcont_sum : Continuous fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ∑ i : ι, fderiv ℝ (fderiv ℝ f) p (0, e i) (0, e i) :=
    continuous_sum_univ Finset.univ fun i _ ↦
      (hdf2_cont.clm_apply continuous_const).clm_apply continuous_const
  refine integrable_of_support_subset_compact
    ((((continuous_const.mul (hdf1_cont.clm_apply (continuous_const.prodMk continuous_snd))).add
      (continuous_const.mul hcont_sum))).mul hφ_cont) hfc fun p hp ↦ by_contra fun hnot ↦ hp ?_
  have h0_1 : fderiv ℝ f p = 0 := fderiv_of_notMem_tsupport ℝ hnot
  have h0_2 : fderiv ℝ (fderiv ℝ f) p = 0 :=
    fderiv_of_notMem_tsupport ℝ fun hmem ↦ hnot (tsupport_fderiv_subset ℝ hmem)
  simp [h0_1, h0_2]

/-- **Phase-Space Velocity Ornstein–Uhlenbeck Stationarity**: for continuous $U$, $\sigma \neq 0$,
and $f \in C^2_c$, `velocityOUGenerator κ σ f` integrates to zero against `underdampedGibbsDensity`.
-/
theorem integral_velocityOUGenerator_mul_underdampedGibbsDensity
    {U : EuclideanSpace ℝ ι → ℝ} (hU : Continuous U) (κ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) :
    ∫ p, velocityOUGenerator κ σ f p * underdampedGibbsDensity U κ σ p = 0 := by
  have hint := integrable_velocityOUGenerator_mul_underdampedGibbsDensity hU κ σ hf hfc
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod _ hint]
  simp_rw [integral_velocityOUGenerator_fiber_eq_zero U κ hσ hf hfc, integral_zero]

/-- **Infinitesimal Boltzmann–Gibbs Invariance (Unnormalized Weighted Measure)**: for any
$\kappa \in \mathbb{R}$, $\sigma \neq 0$, $U \in C^1(\ell^2(\iota))$, and
$f \in C^2_c(\ell^2(\iota) \times \ell^2(\iota))$, the kinetic Langevin generator with conservative
drift $b = -\nabla U$ has expectation zero against
`Measure.volume.withDensity (fun p ↦ ENNReal.ofReal (underdampedGibbsDensity U κ σ p))`. -/
theorem integral_underdampedGenerator_withDensity_eq_zero
    {U : EuclideanSpace ℝ ι → ℝ} (κ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (hU : ContDiff ℝ 1 U) {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    ∫ p, underdampedGenerator (- fun x ↦ gradient U x) κ σ f p
      ∂(volume.withDensity (fun p ↦ ENNReal.ofReal (underdampedGibbsDensity U κ σ p))) = 0 := by
  let φ := underdampedGibbsDensity U κ σ
  let w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (φ p)
  have hw_meas : Measurable w :=
    (continuous_underdampedGibbsDensity hU.continuous κ σ).measurable.ennreal_ofReal
  have hw_lt_top : ∀ᵐ p ∂volume, w p < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hw_meas hw_lt_top]
  have htoReal : ∀ p, (w p).toReal • underdampedGenerator (- fun x ↦ gradient U x) κ σ f p =
      (hamiltonianLiouvilleOp U f p * φ p) + (velocityOUGenerator κ σ f p * φ p) := fun p ↦ by
    dsimp only [w, φ]
    rw [ENNReal.toReal_ofReal (underdampedGibbsDensity_nonneg U κ σ p), smul_eq_mul,
      underdampedGenerator_neg_gradient_eq_add]; ring
  simp_rw [htoReal]
  have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  rw [integral_add
      (integrable_hamiltonianLiouvilleOp_mul_underdampedGibbsDensity hU κ σ hf1 hfc)
      (integrable_velocityOUGenerator_mul_underdampedGibbsDensity hU.continuous κ σ hf hfc),
    integral_hamiltonianLiouvilleOp_mul_underdampedGibbsDensity hU κ σ hf1 hfc,
    integral_velocityOUGenerator_mul_underdampedGibbsDensity hU.continuous κ hσ hf hfc, add_zero]

/-- **Infinitesimal Boltzmann–Gibbs Invariance (Normalized Measure)**: for any
$\kappa \in \mathbb{R}$, $\sigma \neq 0$, $U \in C^1(\ell^2(\iota))$, and
$f \in C^2_c(\ell^2(\iota) \times \ell^2(\iota))$, the kinetic Langevin generator with conservative
drift $b = -\nabla U$ has expectation zero under `underdampedGibbsMeasure U κ σ`. -/
theorem integral_underdampedGenerator_underdampedGibbsMeasure_eq_zero
    {U : EuclideanSpace ℝ ι → ℝ} (κ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (hU : ContDiff ℝ 1 U) {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    ∫ p, underdampedGenerator (- fun x ↦ gradient U x) κ σ f p
      ∂(underdampedGibbsMeasure U κ σ) = 0 := by
  rw [underdampedGibbsMeasure_def, normalizedDensityMeasure_def, integral_smul_measure,
    integral_underdampedGenerator_withDensity_eq_zero κ hσ hU hf hfc, smul_zero]

end GeneratorIntegrals

end ProbabilityTheory

