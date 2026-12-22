module

public import PaperLib.Statistics.Bayesian.GibbsPosterior
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Bayesian Posteriors under Measurable Observations and General Gaussian Noise

Bayesian posterior well-posedness, posterior Markov kernels, regular conditional distribution
identification, conjugate identity-channel Gaussian updates, and anisotropic discontinuous
observation witnesses for additive finite-dimensional Gaussian noise $Z = h(Y_0) + W_1$ with
$W_1 \sim \mathcal{N}(0, R)$. Unlike `HilbertInverse`, no topology, continuity of the forward map
$h$, open-positivity of the prior $\pi_0$, or isotropy of the noise covariance $R$ is assumed.

## Main declarations

* `ProbabilityTheory.anisotropicGaussianPotential`,
  `ProbabilityTheory.anisotropicGaussianLikelihood`: anisotropic Gaussian negative log-likelihood
  potential $\Phi_{R, h, z}(y) = \frac{1}{2}\langle z - h(y), R^{-1}(z - h(y))\rangle$ and
  likelihood $L_{R, h, z}(y) = \exp(-\Phi_{R, h, z}(y))$, with nonnegativity for positive
  semidefinite $R$, isotropic reduction $R = \sigma^2 I_\kappa$, joint measurability, and
  $\pi_0$-integrability.
* `ProbabilityTheory.gibbsPartition_anisotropicGaussianPotential_pos`,
  `ProbabilityTheory.gibbsPartition_anisotropicGaussianPotential_le_one`,
  `ProbabilityTheory.isProbabilityMeasure_gibbsPosterior_anisotropicGaussianPotential`:
  unconditional well-posedness $0 < Z_{\pi_0}(\Phi_{R, h, z}) \le 1$ and probability-measure
  normalization of `gibbsPosterior` for any probability prior $\pi_0$, measurable forward map $h$,
  and positive semidefinite $R$ without open-positivity or continuity hypotheses.
* `ProbabilityTheory.anisotropicGibbsPosteriorKernel`,
  `ProbabilityTheory.isMarkovKernel_anisotropicGibbsPosteriorKernel`: posterior Markov kernel
  $z \mapsto \mu_{\Phi_{R, h, z}}$ from $\mathbb{R}^\kappa$ to $E$.
* `ProbabilityTheory.condDistrib_eq_anisotropicGibbsPosteriorKernel`: on any standard Borel space
  $E$, for independent $Y_0 \sim \pi_0$ and $W_1 \sim \mathcal{N}(0, R)$ with $R \succ 0$ and
  measurable $h : E \to \mathbb{R}^\kappa$, the regular conditional distribution
  `condDistrib Y₀ (fun ω ↦ h (Y₀ ω) + W₁ ω) P` coincides almost surely with
  `anisotropicGibbsPosteriorKernel`.
* `ProbabilityTheory.gibbsPosterior_anisotropicGaussianPotential_id_gaussian_obs`,
  `ProbabilityTheory.gibbsPosterior_anisotropicGaussianPotential_id_gaussian`: exact conjugate
  Gaussian posterior under standard Gaussian prior and unit-covariance identity observation.
* `ProbabilityTheory.exists_fin_two_anisotropicGaussian_condDistrib_witness`: concrete
  two-dimensional anisotropic witness with $R = \mathrm{diag}(1, 4)$, non-open-positive prior
  $\mathrm{Leb}|_{[0, 1]}$, and discontinuous threshold forward map.

## References

* Anant A. Joshi, Amirhossein Taghvaei, Prashant G. Mehta, *Error Analysis of Sampling
  Algorithms for Approximating Stochastic Optimal Control*, arXiv:2504.02198 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Anisotropic Gaussian potentials and likelihoods -/

section PotentialAndLikelihood

variable {E κ : Type*} [Fintype κ] [DecidableEq κ]

private lemma toEuclideanLin_one_apply (v : EuclideanSpace ℝ κ) :
    (1 : Matrix κ κ ℝ).toEuclideanLin v = v := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]; rfl

private lemma continuous_anisotropicQuad (R : Matrix κ κ ℝ) :
    Continuous (fun x : EuclideanSpace ℝ κ ↦ 2⁻¹ * ⟪x, R⁻¹.toEuclideanLin x⟫) := by
  have hlin : Continuous (fun x : EuclideanSpace ℝ κ ↦ R⁻¹.toEuclideanLin x) := by
    simpa only [← Matrix.toEuclideanCLM_apply] using
      (Matrix.toEuclideanCLM (𝕜 := ℝ) R⁻¹).continuous
  exact continuous_const.mul (continuous_id.inner hlin)

/-- The anisotropic Gaussian negative log-likelihood potential
$\Phi_{R, h, z}(y) = \frac{1}{2}\langle z - h(y), R^{-1}(z - h(y)) \rangle$ associated with
noise covariance `R`, forward map `h : E → EuclideanSpace ℝ κ`, and observation `z`. -/
noncomputable def anisotropicGaussianPotential (R : Matrix κ κ ℝ)
    (h : E → EuclideanSpace ℝ κ) (z : EuclideanSpace ℝ κ) (y : E) : ℝ :=
  2⁻¹ * ⟪z - h y, R⁻¹.toEuclideanLin (z - h y)⟫

/-- Unfolding equation for `ProbabilityTheory.anisotropicGaussianPotential`. -/
theorem anisotropicGaussianPotential_def (R : Matrix κ κ ℝ)
    (h : E → EuclideanSpace ℝ κ) (z : EuclideanSpace ℝ κ) :
    anisotropicGaussianPotential R h z =
      fun y ↦ 2⁻¹ * ⟪z - h y, R⁻¹.toEuclideanLin (z - h y)⟫ := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.anisotropicGaussianPotential`. -/
@[simp, grind =]
theorem anisotropicGaussianPotential_apply (R : Matrix κ κ ℝ)
    (h : E → EuclideanSpace ℝ κ) (z : EuclideanSpace ℝ κ) (y : E) :
    anisotropicGaussianPotential R h z y =
      2⁻¹ * ⟪z - h y, R⁻¹.toEuclideanLin (z - h y)⟫ := by rfl

/-- Nonnegativity of `ProbabilityTheory.anisotropicGaussianPotential` when `R` is positive
semidefinite. -/
theorem anisotropicGaussianPotential_nonneg {R : Matrix κ κ ℝ} (hR : R.PosSemidef)
    (h : E → EuclideanSpace ℝ κ) (z : EuclideanSpace ℝ κ) (y : E) :
    0 ≤ anisotropicGaussianPotential R h z y := by
  rw [anisotropicGaussianPotential_apply]
  have hnn : 0 ≤ ⟪z - h y, R⁻¹.toEuclideanLin (z - h y)⟫ :=
    (Matrix.isPositive_toEuclideanLin_iff.mpr hR.inv).inner_nonneg_right (z - h y)
  positivity

/-- Unit-covariance specialization of `ProbabilityTheory.anisotropicGaussianPotential`. -/
theorem anisotropicGaussianPotential_one (h : E → EuclideanSpace ℝ κ)
    (z : EuclideanSpace ℝ κ) (y : E) :
    anisotropicGaussianPotential (1 : Matrix κ κ ℝ) h z y = ‖z - h y‖ ^ 2 / 2 := by
  rw [anisotropicGaussianPotential_apply, inv_one, toEuclideanLin_one_apply,
    real_inner_self_eq_norm_sq]
  ring

/-- Isotropic specialization of `ProbabilityTheory.anisotropicGaussianPotential` for `R = σ² • 1`
with `σ ≠ 0`. -/
theorem anisotropicGaussianPotential_smul_one {σ : ℝ} (hσ : σ ≠ 0)
    (h : E → EuclideanSpace ℝ κ) (z : EuclideanSpace ℝ κ) (y : E) :
    anisotropicGaussianPotential (σ ^ 2 • (1 : Matrix κ κ ℝ)) h z y =
      ‖z - h y‖ ^ 2 / (2 * σ ^ 2) := by
  have hinv : (σ ^ 2 • (1 : Matrix κ κ ℝ))⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix κ κ ℝ) := by
    simpa [Units.smul_def] using Matrix.inv_smul' (1 : Matrix κ κ ℝ)
      (Units.mk0 (σ ^ 2) (pow_ne_zero 2 hσ)) (by simp : IsUnit (1 : Matrix κ κ ℝ).det)
  rw [anisotropicGaussianPotential_apply, hinv, map_smul, LinearMap.smul_apply,
    toEuclideanLin_one_apply, inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hσ]

/-- The unnormalized anisotropic Gaussian likelihood
$L_{R, h, z}(y) = \exp(-\Phi_{R, h, z}(y))$. -/
noncomputable def anisotropicGaussianLikelihood (R : Matrix κ κ ℝ)
    (h : E → EuclideanSpace ℝ κ) (z : EuclideanSpace ℝ κ) (y : E) : ℝ :=
  Real.exp (-anisotropicGaussianPotential R h z y)

/-- Unfolding equation for `ProbabilityTheory.anisotropicGaussianLikelihood`. -/
theorem anisotropicGaussianLikelihood_def (R : Matrix κ κ ℝ)
    (h : E → EuclideanSpace ℝ κ) (z : EuclideanSpace ℝ κ) :
    anisotropicGaussianLikelihood R h z =
      fun y ↦ Real.exp (-anisotropicGaussianPotential R h z y) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.anisotropicGaussianLikelihood`. -/
@[simp, grind =]
theorem anisotropicGaussianLikelihood_apply (R : Matrix κ κ ℝ)
    (h : E → EuclideanSpace ℝ κ) (z : EuclideanSpace ℝ κ) (y : E) :
    anisotropicGaussianLikelihood R h z y =
      Real.exp (-anisotropicGaussianPotential R h z y) := by rfl

/-- Bridge expressing `Real.exp (-anisotropicGaussianPotential R h z y)` as
`anisotropicGaussianLikelihood R h z y`. -/
@[grind =]
theorem exp_neg_anisotropicGaussianPotential (R : Matrix κ κ ℝ)
    (h : E → EuclideanSpace ℝ κ) (z : EuclideanSpace ℝ κ) (y : E) :
    Real.exp (-anisotropicGaussianPotential R h z y) =
      anisotropicGaussianLikelihood R h z y := by rfl

/-- Strict positivity of `ProbabilityTheory.anisotropicGaussianLikelihood`. -/
theorem anisotropicGaussianLikelihood_pos (R : Matrix κ κ ℝ)
    (h : E → EuclideanSpace ℝ κ) (z : EuclideanSpace ℝ κ) (y : E) :
    0 < anisotropicGaussianLikelihood R h z y :=
  Real.exp_pos _

/-- Upper bound `anisotropicGaussianLikelihood R h z y ≤ 1` when `R` is positive semidefinite. -/
theorem anisotropicGaussianLikelihood_le_one {R : Matrix κ κ ℝ} (hR : R.PosSemidef)
    (h : E → EuclideanSpace ℝ κ) (z : EuclideanSpace ℝ κ) (y : E) :
    anisotropicGaussianLikelihood R h z y ≤ 1 := by
  rw [anisotropicGaussianLikelihood_apply, Real.exp_le_one_iff, neg_nonpos]
  exact anisotropicGaussianPotential_nonneg hR h z y

section Measurability

variable [MeasurableSpace E]

/-- Measurability of `ProbabilityTheory.anisotropicGaussianPotential` for a measurable forward map
`h`. -/
@[fun_prop]
theorem measurable_anisotropicGaussianPotential (R : Matrix κ κ ℝ)
    {h : E → EuclideanSpace ℝ κ} (hh : Measurable h) (z : EuclideanSpace ℝ κ) :
    Measurable (anisotropicGaussianPotential R h z) := by
  rw [anisotropicGaussianPotential_def]
  exact (continuous_anisotropicQuad R).measurable.comp (measurable_const.sub hh)

/-- Joint measurability of `ProbabilityTheory.anisotropicGaussianPotential` in `(z, y)` for a
measurable forward map `h`. -/
theorem measurable_uncurry_anisotropicGaussianPotential (R : Matrix κ κ ℝ)
    {h : E → EuclideanSpace ℝ κ} (hh : Measurable h) :
    Measurable (fun p : EuclideanSpace ℝ κ × E ↦ anisotropicGaussianPotential R h p.1 p.2) := by
  simp_rw [anisotropicGaussianPotential_apply]
  exact (continuous_anisotropicQuad R).measurable.comp (measurable_fst.sub (hh.comp measurable_snd))

/-- Measurability of `ProbabilityTheory.anisotropicGaussianLikelihood` for a measurable forward
map `h`. -/
@[fun_prop]
theorem measurable_anisotropicGaussianLikelihood (R : Matrix κ κ ℝ)
    {h : E → EuclideanSpace ℝ κ} (hh : Measurable h) (z : EuclideanSpace ℝ κ) :
    Measurable (anisotropicGaussianLikelihood R h z) := by
  rw [anisotropicGaussianLikelihood_def]
  exact Real.continuous_exp.measurable.comp
    (measurable_anisotropicGaussianPotential R hh z).neg

/-- Joint measurability of `ProbabilityTheory.anisotropicGaussianLikelihood` in `(z, y)` for a
measurable forward map `h`. -/
theorem measurable_uncurry_anisotropicGaussianLikelihood (R : Matrix κ κ ℝ)
    {h : E → EuclideanSpace ℝ κ} (hh : Measurable h) :
    Measurable (fun p : EuclideanSpace ℝ κ × E ↦ anisotropicGaussianLikelihood R h p.1 p.2) := by
  simp_rw [anisotropicGaussianLikelihood_apply]
  exact Real.continuous_exp.measurable.comp
    (measurable_uncurry_anisotropicGaussianPotential R hh).neg

/-- Integrability of `ProbabilityTheory.anisotropicGaussianLikelihood` under any finite prior
measure `π₀` when `R` is positive semidefinite and `h` is measurable. -/
theorem integrable_anisotropicGaussianLikelihood {π₀ : Measure E} [IsFiniteMeasure π₀]
    {R : Matrix κ κ ℝ} (hR : R.PosSemidef) {h : E → EuclideanSpace ℝ κ} (hh : Measurable h)
    (z : EuclideanSpace ℝ κ) :
    Integrable (anisotropicGaussianLikelihood R h z) π₀ := by
  refine (integrable_const (1 : ℝ)).mono'
    (measurable_anisotropicGaussianLikelihood R hh z).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (anisotropicGaussianLikelihood_pos R h z y).le]
  exact anisotropicGaussianLikelihood_le_one hR h z y

end Measurability

end PotentialAndLikelihood

/-! ### Unconditional well-posedness and posterior Markov kernel -/

section WellPosednessAndKernel

variable {E κ : Type*} [MeasurableSpace E] [Fintype κ] [DecidableEq κ]

/-- **Unconditional partition positivity**: for any probability prior `π₀`, positive semidefinite
covariance `R`, and measurable forward map `h`, `0 < gibbsPartition π₀
(anisotropicGaussianPotential R h z)` without open-positivity or continuity assumptions. -/
theorem gibbsPartition_anisotropicGaussianPotential_pos {π₀ : Measure E} [IsProbabilityMeasure π₀]
    {R : Matrix κ κ ℝ} (hR : R.PosSemidef) {h : E → EuclideanSpace ℝ κ} (hh : Measurable h)
    (z : EuclideanSpace ℝ κ) :
    0 < gibbsPartition π₀ (anisotropicGaussianPotential R h z) :=
  gibbsPartition_pos <| by
    simpa only [exp_neg_anisotropicGaussianPotential] using
      integrable_anisotropicGaussianLikelihood (π₀ := π₀) hR hh z

/-- Upper bound `gibbsPartition π₀ (anisotropicGaussianPotential R h z) ≤ 1` for any probability
prior `π₀`, positive semidefinite `R`, and measurable `h`. -/
theorem gibbsPartition_anisotropicGaussianPotential_le_one {π₀ : Measure E}
    [IsProbabilityMeasure π₀] {R : Matrix κ κ ℝ} (hR : R.PosSemidef)
    {h : E → EuclideanSpace ℝ κ} (hh : Measurable h) (z : EuclideanSpace ℝ κ) :
    gibbsPartition π₀ (anisotropicGaussianPotential R h z) ≤ 1 := by
  rw [gibbsPartition_eq_integral]
  have hL : Integrable (fun y ↦ Real.exp (-anisotropicGaussianPotential R h z y)) π₀ := by
    simpa only [exp_neg_anisotropicGaussianPotential] using
      integrable_anisotropicGaussianLikelihood (π₀ := π₀) hR hh z
  calc ∫ y, Real.exp (-anisotropicGaussianPotential R h z y) ∂π₀
      ≤ ∫ _, (1 : ℝ) ∂π₀ := integral_mono hL (integrable_const 1) fun y ↦ by
          rw [exp_neg_anisotropicGaussianPotential]
          exact anisotropicGaussianLikelihood_le_one hR h z y
    _ = 1 := by simp

/-- **Unconditional well-posedness of the Bayesian posterior**: for any probability prior `π₀`,
positive semidefinite `R`, and measurable `h`, `gibbsPosterior π₀ (anisotropicGaussianPotential R
h z)` is a probability measure. -/
theorem isProbabilityMeasure_gibbsPosterior_anisotropicGaussianPotential {π₀ : Measure E}
    [IsProbabilityMeasure π₀] {R : Matrix κ κ ℝ} (hR : R.PosSemidef)
    {h : E → EuclideanSpace ℝ κ} (hh : Measurable h) (z : EuclideanSpace ℝ κ) :
    IsProbabilityMeasure (gibbsPosterior π₀ (anisotropicGaussianPotential R h z)) :=
  isProbabilityMeasure_gibbsPosterior <| by
    simpa only [exp_neg_anisotropicGaussianPotential] using
      integrable_anisotropicGaussianLikelihood (π₀ := π₀) hR hh z

/-- Measurability of the partition function `z ↦ gibbsPartition π₀
(anisotropicGaussianPotential R h z)` for a measurable forward map `h`. -/
theorem measurable_gibbsPartition_anisotropicGaussianPotential (π₀ : Measure E)
    [IsProbabilityMeasure π₀] (R : Matrix κ κ ℝ) {h : E → EuclideanSpace ℝ κ}
    (hh : Measurable h) :
    Measurable (fun z : EuclideanSpace ℝ κ ↦
      gibbsPartition π₀ (anisotropicGaussianPotential R h z)) := by
  have hZeq : (fun z : EuclideanSpace ℝ κ ↦
        gibbsPartition π₀ (anisotropicGaussianPotential R h z)) =
      fun z ↦ (∫⁻ y, ENNReal.ofReal (anisotropicGaussianLikelihood R h z y) ∂π₀).toReal := by
    ext z
    rw [gibbsPartition_eq_integral]
    simp_rw [exp_neg_anisotropicGaussianPotential]
    exact integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun y ↦ (anisotropicGaussianLikelihood_pos R h z y).le)
      (measurable_anisotropicGaussianLikelihood R hh z).aestronglyMeasurable
  rw [hZeq]
  exact (measurable_uncurry_anisotropicGaussianLikelihood R hh).ennreal_ofReal.lintegral_prod_right'
    |>.ennreal_toReal

/-- The Bayesian posterior Markov kernel `z ↦ gibbsPosterior π₀ (anisotropicGaussianPotential R h
z)` for an arbitrary probability prior `π₀`, positive semidefinite covariance `R`, and measurable
forward map `h : E → EuclideanSpace ℝ κ`. -/
noncomputable def anisotropicGibbsPosteriorKernel (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {R : Matrix κ κ ℝ} (hR : R.PosSemidef) {h : E → EuclideanSpace ℝ κ} (hh : Measurable h) :
    Kernel (EuclideanSpace ℝ κ) E where
  toFun z := gibbsPosterior π₀ (anisotropicGaussianPotential R h z)
  measurable' := Measure.measurable_measure.mpr fun s hs ↦ by
    have heq : (fun z ↦ gibbsPosterior π₀ (anisotropicGaussianPotential R h z) s) =
        fun z ↦ ENNReal.ofReal (gibbsPartition π₀ (anisotropicGaussianPotential R h z))⁻¹ *
          ∫⁻ y in s, ENNReal.ofReal (anisotropicGaussianLikelihood R h z y) ∂π₀ := by
      ext z
      have hZ_pos := gibbsPartition_anisotropicGaussianPotential_pos (π₀ := π₀) hR hh z
      rw [gibbsPosterior_apply π₀ _ hs, ← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun hs fun y _ ↦ ?_
      rw [gibbsDensity_apply, exp_neg_anisotropicGaussianPotential,
        ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le)]
    rw [heq]
    exact ((measurable_gibbsPartition_anisotropicGaussianPotential π₀ R hh).inv.ennreal_ofReal).mul
      (measurable_uncurry_anisotropicGaussianLikelihood R hh).ennreal_ofReal.lintegral_prod_right'

/-- Pointwise evaluation of `ProbabilityTheory.anisotropicGibbsPosteriorKernel`. -/
@[simp, grind =]
theorem anisotropicGibbsPosteriorKernel_apply (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {R : Matrix κ κ ℝ} (hR : R.PosSemidef) {h : E → EuclideanSpace ℝ κ} (hh : Measurable h)
    (z : EuclideanSpace ℝ κ) :
    anisotropicGibbsPosteriorKernel π₀ hR hh z =
      gibbsPosterior π₀ (anisotropicGaussianPotential R h z) := by rfl

/-- `ProbabilityTheory.anisotropicGibbsPosteriorKernel` is a Markov kernel. -/
instance isMarkovKernel_anisotropicGibbsPosteriorKernel (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {R : Matrix κ κ ℝ} (hR : R.PosSemidef) {h : E → EuclideanSpace ℝ κ} (hh : Measurable h) :
    IsMarkovKernel (anisotropicGibbsPosteriorKernel π₀ hR hh) :=
  ⟨fun z ↦ isProbabilityMeasure_gibbsPosterior_anisotropicGaussianPotential hR hh z⟩

end WellPosednessAndKernel

/-! ### Regular conditional distribution identification -/

section CondDistribBridge

/-- **Regular conditional distribution under measurable observations and general Gaussian noise**:
on any standard Borel space `E` carrying a probability prior `π₀`, given independent measurable
random elements `Y₀ : Ω → E` (law `π₀`) and `W₁ : Ω → EuclideanSpace ℝ κ` (law
`multivariateGaussian 0 R` with positive-definite covariance `R`) and any measurable forward map
`h : E → EuclideanSpace ℝ κ`, the regular conditional distribution of `Y₀` given `h ∘ Y₀ + W₁`
coincides `(P.map (fun ω ↦ h (Y₀ ω) + W₁ ω))`-almost surely with
`anisotropicGibbsPosteriorKernel π₀ hR.posSemidef hh`. -/
theorem condDistrib_eq_anisotropicGibbsPosteriorKernel
    {E κ : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    [Fintype κ] [DecidableEq κ]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {π₀ : Measure E} [IsProbabilityMeasure π₀]
    {R : Matrix κ κ ℝ} (hR : R.PosDef)
    {h : E → EuclideanSpace ℝ κ} (hh : Measurable h)
    {Y₀ : Ω → E} {W₁ : Ω → EuclideanSpace ℝ κ}
    (hY_meas : Measurable Y₀) (hW_meas : Measurable W₁)
    (hY_law : P.map Y₀ = π₀) (hW_law : P.map W₁ = multivariateGaussian 0 R)
    (hindep : IndepFun Y₀ W₁ P) :
    condDistrib Y₀ (fun ω ↦ h (Y₀ ω) + W₁ ω) P =ᵐ[P.map (fun ω ↦ h (Y₀ ω) + W₁ ω)]
      anisotropicGibbsPosteriorKernel π₀ hR.posSemidef hh := by
  let Z : Ω → EuclideanSpace ℝ κ := fun ω ↦ h (Y₀ ω) + W₁ ω
  have hZ_meas : Measurable Z := (hh.comp hY_meas).add hW_meas
  let c : ℝ := (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * R.det ^ (-(1 : ℝ) / 2)
  have hdet : 0 < R.det := hR.det_pos
  have hc_pos : 0 < c := by positivity
  have hnoise_wd : multivariateGaussian (0 : EuclideanSpace ℝ κ) R =
      volume.withDensity (fun w ↦
        ENNReal.ofReal (c * Real.exp (-(2⁻¹ * ⟪w, R⁻¹.toEuclideanLin w⟫)))) := by
    rw [multivariateGaussian_eq_withDensity hR 0]
    refine withDensity_congr_ae (ae_of_all _ fun w ↦ ?_)
    rw [multivariateGaussianPDF_def]
    dsimp only
    rw [multivariateGaussianPDFReal_def]
    dsimp only
    rw [sub_zero, show -⟪w, R⁻¹.toEuclideanLin w⟫ / 2 =
      -(2⁻¹ * ⟪w, R⁻¹.toEuclideanLin w⟫) by ring]
  have hpair_prod : P.map (fun ω ↦ (Y₀ ω, W₁ ω)) =
      π₀.prod (multivariateGaussian 0 R) := by
    rw [hindep.map_prod_eq_prod_map_map hY_meas.aemeasurable hW_meas.aemeasurable, hY_law, hW_law]
  have hjoint_m : Measurable (fun p : EuclideanSpace ℝ κ × E ↦
      ENNReal.ofReal (c * anisotropicGaussianLikelihood R h p.1 p.2)) :=
    (measurable_const.mul (measurable_uncurry_anisotropicGaussianLikelihood R hh)).ennreal_ofReal
  have hjoint_eq : P.map (fun ω ↦ (Z ω, Y₀ ω)) =
      (volume.prod π₀).withDensity (fun p : EuclideanSpace ℝ κ × E ↦
        ENNReal.ofReal (c * anisotropicGaussianLikelihood R h p.1 p.2)) := by
    let φ : E × EuclideanSpace ℝ κ → EuclideanSpace ℝ κ × E := fun p ↦ (h p.1 + p.2, p.1)
    have hφ_meas : Measurable φ :=
      ((hh.comp measurable_fst).add measurable_snd).prodMk measurable_fst
    have hmap_comp : P.map (fun ω ↦ (Z ω, Y₀ ω)) =
        (π₀.prod (multivariateGaussian 0 R)).map φ := by
      rw [← hpair_prod, Measure.map_map hφ_meas (hY_meas.prodMk hW_meas)]; rfl
    rw [hmap_comp]
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply hφ_meas hA, Measure.prod_apply (hφ_meas hA),
      withDensity_apply _ hA, ← lintegral_indicator hA,
      lintegral_prod_symm' _ (hjoint_m.indicator hA)]
    refine lintegral_congr fun y ↦ ?_
    have hslice : MeasurableSet {w : EuclideanSpace ℝ κ | (h y + w, y) ∈ A} :=
      hA.preimage ((measurable_const.add measurable_id).prodMk measurable_const)
    have hpre_eq : Prod.mk y ⁻¹' (φ ⁻¹' A) = {w | (h y + w, y) ∈ A} := rfl
    rw [hpre_eq, hnoise_wd, withDensity_apply _ hslice, ← lintegral_indicator hslice]
    have hshift := lintegral_add_left_eq_self (μ := (volume : Measure (EuclideanSpace ℝ κ)))
      (fun z ↦ A.indicator (fun p : EuclideanSpace ℝ κ × E ↦
        ENNReal.ofReal (c * anisotropicGaussianLikelihood R h p.1 p.2)) (z, y)) (h y)
    refine Eq.trans ?_ hshift
    refine lintegral_congr fun w ↦ ?_
    by_cases hmem : (h y + w, y) ∈ A
    · have h1 : w ∈ {w | (h y + w, y) ∈ A} := hmem
      simp only [Set.indicator_of_mem h1, Set.indicator_of_mem hmem,
        anisotropicGaussianLikelihood_apply, anisotropicGaussianPotential_apply,
        add_sub_cancel_left]
    · have h1 : w ∉ {w | (h y + w, y) ∈ A} := hmem
      simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem hmem]
  have hZ_wd : P.map Z =
      volume.withDensity (fun z ↦
        ENNReal.ofReal (c * gibbsPartition π₀ (anisotropicGaussianPotential R h z))) := by
    have hZ_fst : P.map Z = (P.map (fun ω ↦ (Z ω, Y₀ ω))).fst := by
      ext s hs
      rw [Measure.fst_apply hs, Measure.map_apply hZ_meas hs,
        Measure.map_apply (hZ_meas.prodMk hY_meas) (measurable_fst hs)]; rfl
    rw [hZ_fst, hjoint_eq]
    refine Measure.ext fun s hs ↦ ?_
    have hpre_prod : (Prod.fst : EuclideanSpace ℝ κ × E → EuclideanSpace ℝ κ) ⁻¹' s = s ×ˢ univ :=
      by ext p; simp
    rw [Measure.fst_apply hs, hpre_prod, withDensity_apply _ (hs.prod MeasurableSet.univ),
      withDensity_apply _ hs, setLIntegral_prod _ hjoint_m.aemeasurable]
    refine setLIntegral_congr_fun hs fun z _ ↦ ?_
    rw [setLIntegral_univ]
    have hpart_eq : c * gibbsPartition π₀ (anisotropicGaussianPotential R h z) =
        ∫ y, c * anisotropicGaussianLikelihood R h z y ∂π₀ := by
      rw [gibbsPartition_eq_integral, integral_const_mul]
      simp_rw [exp_neg_anisotropicGaussianPotential]
    rw [hpart_eq, ofReal_integral_eq_lintegral_ofReal
      ((integrable_anisotropicGaussianLikelihood hR.posSemidef hh z).const_mul c)
      (ae_of_all _ fun y ↦ mul_nonneg hc_pos.le (anisotropicGaussianLikelihood_pos R h z y).le)]
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hZ_meas hY_meas ?_
  rw [hjoint_eq, hZ_wd]
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.compProd_apply hA, withDensity_apply _ hA, ← lintegral_indicator hA,
    lintegral_prod _ (hjoint_m.indicator hA).aemeasurable]
  have hf_meas : Measurable (fun z : EuclideanSpace ℝ κ ↦
      anisotropicGibbsPosteriorKernel π₀ hR.posSemidef hh z (Prod.mk z ⁻¹' A)) :=
    Kernel.measurable_kernel_prodMk_left hA
  have hpart_meas := measurable_gibbsPartition_anisotropicGaussianPotential π₀ R hh
  have hdens_meas : Measurable (fun z : EuclideanSpace ℝ κ ↦
      ENNReal.ofReal (c * gibbsPartition π₀ (anisotropicGaussianPotential R h z))) :=
    (measurable_const.mul hpart_meas).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hdens_meas hf_meas]
  refine lintegral_congr fun z ↦ ?_
  have hpart_pos := gibbsPartition_anisotropicGaussianPotential_pos (π₀ := π₀) hR.posSemidef hh z
  have hsliceA : MeasurableSet (Prod.mk z ⁻¹' A) :=
    hA.preimage (measurable_const.prodMk measurable_id)
  dsimp only [Pi.mul_apply]
  rw [anisotropicGibbsPosteriorKernel_apply, gibbsPosterior_apply π₀ _ hsliceA,
    ← lintegral_const_mul _ (by fun_prop), ← lintegral_indicator hsliceA]
  refine lintegral_congr fun y ↦ ?_
  by_cases hmem : (z, y) ∈ A
  · have h1 : y ∈ Prod.mk z ⁻¹' A := hmem
    simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem h1, gibbsDensity_apply,
      exp_neg_anisotropicGaussianPotential,
      ← ENNReal.ofReal_mul (mul_nonneg hc_pos.le hpart_pos.le)]
    congr 1; field_simp [hpart_pos.ne']
  · have h1 : y ∉ Prod.mk z ⁻¹' A := hmem
    simp only [Set.indicator_of_notMem hmem, Set.indicator_of_notMem h1]

end CondDistribBridge

/-! ### Conjugate Gaussian specialization and anisotropic discontinuous witness -/

section ConjugateAndWitness

/-- **Conjugate linear-Gaussian update (general observation `z`)**: with prior
`multivariateGaussian x₀ 1`, identity observation `h = id`, and unit noise covariance `1`, the
Gibbs posterior given `z` equals `multivariateGaussian ((2⁻¹ : ℝ) • (x₀ + z)) ((2⁻¹ : ℝ) • 1)`.
-/
theorem gibbsPosterior_anisotropicGaussianPotential_id_gaussian_obs
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x₀ z : EuclideanSpace ℝ ι) :
    gibbsPosterior (multivariateGaussian x₀ (1 : Matrix ι ι ℝ))
        (anisotropicGaussianPotential (1 : Matrix ι ι ℝ) id z) =
      multivariateGaussian ((2⁻¹ : ℝ) • (x₀ + z)) ((2⁻¹ : ℝ) • (1 : Matrix ι ι ℝ)) := by
  let π₀ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian x₀ (1 : Matrix ι ι ℝ)
  let Φ : EuclideanSpace ℝ ι → ℝ := anisotropicGaussianPotential (1 : Matrix ι ι ℝ) id z
  let μ_post : EuclideanSpace ℝ ι := (2⁻¹ : ℝ) • (x₀ + z)
  let S_post : Matrix ι ι ℝ := (2⁻¹ : ℝ) • (1 : Matrix ι ι ℝ)
  have hS1 : (1 : Matrix ι ι ℝ).PosDef := Matrix.PosDef.one
  have hS_post : S_post.PosDef := hS1.smul (by positivity)
  have hS_post_inv : S_post⁻¹ = (2 : ℝ) • (1 : Matrix ι ι ℝ) := by
    have h := Matrix.inv_smul' (1 : Matrix ι ι ℝ) (Units.mk0 (2⁻¹ : ℝ) (by positivity))
      (by simp : IsUnit (1 : Matrix ι ι ℝ).det)
    simpa [S_post, Units.smul_def] using h
  have hΦ_meas : Measurable Φ :=
    measurable_anisotropicGaussianPotential (1 : Matrix ι ι ℝ) measurable_id z
  have : IsProbabilityMeasure (gibbsPosterior π₀ Φ) :=
    isProbabilityMeasure_gibbsPosterior_anisotropicGaussianPotential hS1.posSemidef measurable_id z
  have hZ_pos : 0 < gibbsPartition π₀ Φ :=
    gibbsPartition_anisotropicGaussianPotential_pos hS1.posSemidef measurable_id z
  let c₁ : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2)
  let c₂ : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S_post.det ^ (-(1 : ℝ) / 2)
  have hdet_pos : 0 < S_post.det := hS_post.det_pos
  have hc₂_pos : 0 < c₂ := by positivity
  let α : ℝ := (gibbsPartition π₀ Φ)⁻¹ * c₁ * Real.exp (-(4⁻¹ * ‖x₀ - z‖ ^ 2)) / c₂
  have hα_nn : 0 ≤ α := by positivity
  have hquad : ∀ x : EuclideanSpace ℝ ι,
      -(‖x - x₀‖ ^ 2 / 2) + -(‖z - x‖ ^ 2 / 2) =
        -(4⁻¹ * ‖x₀ - z‖ ^ 2) + -‖x - μ_post‖ ^ 2 := fun x ↦ by
    have h1 : ‖x - x₀‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, x₀⟫ + ‖x₀‖ ^ 2 := norm_sub_sq_real x x₀
    have h2 : ‖z - x‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, z⟫ + ‖z‖ ^ 2 := by
      rw [norm_sub_rev z x]; exact norm_sub_sq_real x z
    have h3 : ‖x - μ_post‖ ^ 2 =
        ‖x‖ ^ 2 - (⟪x, x₀⟫ + ⟪x, z⟫) +
          4⁻¹ * (‖x₀‖ ^ 2 + 2 * ⟪x₀, z⟫ + ‖z‖ ^ 2) := by
      rw [norm_sub_sq_real x μ_post]
      simp only [μ_post, inner_smul_right, inner_add_right, norm_smul, Real.norm_of_nonneg
        (by positivity : (0 : ℝ) ≤ 2⁻¹), mul_pow, norm_add_sq_real]
      ring
    have h4 : ‖x₀ - z‖ ^ 2 = ‖x₀‖ ^ 2 - 2 * ⟪x₀, z⟫ + ‖z‖ ^ 2 := norm_sub_sq_real x₀ z
    linarith
  have hdens_eq : ∀ x : EuclideanSpace ℝ ι,
      multivariateGaussianPDF x₀ (1 : Matrix ι ι ℝ) x *
          ENNReal.ofReal (gibbsDensity π₀ Φ x) =
        ENNReal.ofReal α * multivariateGaussianPDF μ_post S_post x := fun x ↦ by
    have hp_nn : 0 ≤ multivariateGaussianPDFReal x₀ (1 : Matrix ι ι ℝ) x :=
      multivariateGaussianPDFReal_nonneg _ _ _
    have hg_nn : 0 ≤ gibbsDensity π₀ Φ x := by
      rw [gibbsDensity_apply]
      exact mul_nonneg (inv_nonneg.mpr hZ_pos.le) (Real.exp_nonneg _)
    have hq_nn : 0 ≤ multivariateGaussianPDFReal μ_post S_post x :=
      multivariateGaussianPDFReal_nonneg _ _ _
    rw [multivariateGaussianPDF_def, multivariateGaussianPDF_def]
    dsimp only
    rw [← ENNReal.ofReal_mul hp_nn, ← ENNReal.ofReal_mul hα_nn]
    congr 1
    have hpdf1 : multivariateGaussianPDFReal x₀ (1 : Matrix ι ι ℝ) x =
        c₁ * Real.exp (-(‖x - x₀‖ ^ 2 / 2)) := by
      rw [multivariateGaussianPDFReal_def]
      dsimp only [c₁]
      rw [Matrix.det_one, Real.one_rpow, mul_one, inv_one, toEuclideanLin_one_apply,
        real_inner_self_eq_norm_sq,
        show -(Fintype.card ι : ℝ) / 2 = -((Fintype.card ι : ℝ) / 2) by ring,
        show -‖x - x₀‖ ^ 2 / 2 = -(‖x - x₀‖ ^ 2 / 2) by ring]
    have hpdf2 : multivariateGaussianPDFReal μ_post S_post x =
        c₂ * Real.exp (-‖x - μ_post‖ ^ 2) := by
      rw [multivariateGaussianPDFReal_def]
      dsimp only
      rw [hS_post_inv, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, inner_smul_right,
        real_inner_self_eq_norm_sq]
      congr 2
      ring
    have hgd : gibbsDensity π₀ Φ x =
        (gibbsPartition π₀ Φ)⁻¹ * Real.exp (-(‖z - x‖ ^ 2 / 2)) := by
      rw [gibbsDensity_apply]
      simp only [Φ, anisotropicGaussianPotential_one, id_eq]
    rw [hpdf1, hgd, hpdf2]
    calc c₁ * Real.exp (-(‖x - x₀‖ ^ 2 / 2)) *
          ((gibbsPartition π₀ Φ)⁻¹ * Real.exp (-(‖z - x‖ ^ 2 / 2)))
        = (gibbsPartition π₀ Φ)⁻¹ * c₁ *
            (Real.exp (-(‖x - x₀‖ ^ 2 / 2)) * Real.exp (-(‖z - x‖ ^ 2 / 2))) := by ring
      _ = (gibbsPartition π₀ Φ)⁻¹ * c₁ *
            (Real.exp (-(4⁻¹ * ‖x₀ - z‖ ^ 2)) * Real.exp (-‖x - μ_post‖ ^ 2)) := by
          rw [← Real.exp_add, ← Real.exp_add, hquad x]
      _ = α * (c₂ * Real.exp (-‖x - μ_post‖ ^ 2)) := by
          dsimp [α]; field_simp [hc₂_pos.ne']
  have hπ₀_wd : π₀ = volume.withDensity (multivariateGaussianPDF x₀ (1 : Matrix ι ι ℝ)) :=
    multivariateGaussian_eq_withDensity hS1 x₀
  have hmeas_eq :
      gibbsPosterior π₀ Φ = ENNReal.ofReal α • multivariateGaussian μ_post S_post := by
    rw [gibbsPosterior_def, weightedGibbsPosterior_def]
    simp_rw [← gibbsDensity_def]
    calc π₀.withDensity (fun x ↦ ENNReal.ofReal (gibbsDensity π₀ Φ x))
        = (volume.withDensity (multivariateGaussianPDF x₀ (1 : Matrix ι ι ℝ))).withDensity
            (fun x ↦ ENNReal.ofReal (gibbsDensity π₀ Φ x)) := by
          congr 1
      _ = volume.withDensity (fun x ↦
            multivariateGaussianPDF x₀ (1 : Matrix ι ι ℝ) x *
              ENNReal.ofReal (gibbsDensity π₀ Φ x)) :=
          (withDensity_mul _ (measurable_multivariateGaussianPDF _ _)
            (measurable_gibbsDensity π₀ hΦ_meas).ennreal_ofReal).symm
      _ = volume.withDensity
            (fun x ↦ ENNReal.ofReal α * multivariateGaussianPDF μ_post S_post x) :=
          withDensity_congr_ae (ae_of_all _ fun x ↦ hdens_eq x)
      _ = ENNReal.ofReal α • multivariateGaussian μ_post S_post := by
          rw [multivariateGaussian_eq_withDensity hS_post μ_post]
          ext s hs
          rw [withDensity_apply _ hs, smul_apply, withDensity_apply _ hs, smul_eq_mul,
            lintegral_const_mul _ (measurable_multivariateGaussianPDF μ_post S_post)]
  have huniv : ENNReal.ofReal α = 1 := by
    have h1 := congrArg (fun μ : Measure (EuclideanSpace ℝ ι) ↦ μ univ) hmeas_eq
    simpa only [measure_univ, smul_apply, smul_eq_mul, mul_one] using h1.symm
  rw [hmeas_eq, huniv, one_smul]

/-- **Conjugate identity-observation Gaussian update at zero observation**:
`gibbsPosterior (multivariateGaussian x₀ 1) (anisotropicGaussianPotential 1 id 0) =
multivariateGaussian ((2⁻¹ : ℝ) • x₀) ((2⁻¹ : ℝ) • 1)`. -/
theorem gibbsPosterior_anisotropicGaussianPotential_id_gaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x₀ : EuclideanSpace ℝ ι) :
    gibbsPosterior (multivariateGaussian x₀ (1 : Matrix ι ι ℝ))
        (anisotropicGaussianPotential (1 : Matrix ι ι ℝ) id 0) =
      multivariateGaussian ((2⁻¹ : ℝ) • x₀) ((2⁻¹ : ℝ) • (1 : Matrix ι ι ℝ)) := by
  simpa using gibbsPosterior_anisotropicGaussianPotential_id_gaussian_obs x₀ 0

/-- **Concrete `Fin 2` anisotropic discontinuous witness**: with compactly supported prior
`π₀ = volume.restrict (Icc 0 1)` (which fails `IsOpenPosMeasure`), anisotropic covariance
`R = Matrix.diagonal ![1, 4]` (`R 0 0 ≠ R 1 1`), and discontinuous threshold forward map
`h θ = ![if θ ≤ 1 / 2 then 0 else 1, θ]` (which fails `Continuous`):
1. The potential reduces explicitly to `(z 0 - (if θ ≤ 1 / 2 then 0 else 1)) ^ 2 / 2 +
   (z 1 - θ) ^ 2 / 8`;
2. Every posterior `gibbsPosterior π₀ (anisotropicGaussianPotential R h z)` is well-posed as a
   probability measure with `0 < gibbsPartition ≤ 1`;
3. On the product space `(ℝ × EuclideanSpace ℝ (Fin 2), π₀.prod (multivariateGaussian 0 R))`,
   `condDistrib Prod.fst (fun p ↦ h p.1 + p.2) P` agrees almost surely with
   `anisotropicGibbsPosteriorKernel π₀ hR.posSemidef hh`. -/
theorem exists_fin_two_anisotropicGaussian_condDistrib_witness :
    let π₀ : Measure ℝ := (volume : Measure ℝ).restrict (Icc 0 1)
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let h : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun θ ↦ WithLp.toLp 2 ![if θ ≤ 1 / 2 then (0 : ℝ) else 1, θ]
    let P : Measure (ℝ × EuclideanSpace ℝ (Fin 2)) := π₀.prod (multivariateGaussian 0 R)
    ¬ π₀.IsOpenPosMeasure ∧
    R 0 0 ≠ R 1 1 ∧
    ¬ Continuous h ∧
    (∀ z θ, anisotropicGaussianPotential R h z θ =
      (z 0 - (if θ ≤ 1 / 2 then (0 : ℝ) else 1)) ^ 2 / 2 + (z 1 - θ) ^ 2 / 8) ∧
    ∃ (_ : IsProbabilityMeasure π₀) (hR : R.PosDef) (hh : Measurable h),
      (∀ z, 0 < gibbsPartition π₀ (anisotropicGaussianPotential R h z) ∧
        gibbsPartition π₀ (anisotropicGaussianPotential R h z) ≤ 1 ∧
        IsProbabilityMeasure (gibbsPosterior π₀ (anisotropicGaussianPotential R h z))) ∧
      condDistrib Prod.fst (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ h p.1 + p.2) P =ᵐ[
        P.map (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ h p.1 + p.2)]
        anisotropicGibbsPosteriorKernel π₀ hR.posSemidef hh := by
  intro π₀ R h P
  have hπ₀ : IsProbabilityMeasure π₀ := ⟨by simp [π₀, Real.volume_Icc]⟩
  have hR : R.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have h_not_open : ¬ π₀.IsOpenPosMeasure := by
    intro hopen
    have hpos : π₀ (Ioo (2 : ℝ) 3) ≠ 0 :=
      IsOpen.measure_ne_zero π₀ isOpen_Ioo ⟨(5 / 2 : ℝ), by norm_num⟩
    have hzero : π₀ (Ioo (2 : ℝ) 3) = 0 := by
      rw [Measure.restrict_apply isOpen_Ioo.measurableSet]
      have hempty : Ioo (2 : ℝ) 3 ∩ Icc 0 1 = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_Ioo, mem_Icc, mem_empty_iff_false, iff_false, not_and]
        rintro ⟨_, _⟩ _ _
        linarith
      rw [hempty, measure_empty]
    exact hpos hzero
  have h_aniso : R 0 0 ≠ R 1 1 := by simp [R]
  have h_not_cont : ¬ Continuous h := by
    intro hc
    have hc0 : Continuous (fun θ : ℝ ↦ h θ 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp hc
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hc0.continuousAt (x := 1 / 2))
      (1 / 2) (by norm_num)
    let θ₀ : ℝ := 1 / 2 + min (δ / 2) 1
    have hdist : dist θ₀ (1 / 2) < δ := by
      rw [Real.dist_eq, show θ₀ - 1 / 2 = min (δ / 2) 1 by ring,
        abs_of_pos (lt_min (by positivity) zero_lt_one)]
      exact (min_le_left _ _).trans_lt (by linarith)
    have hval := hδ hdist
    have hgt : ¬ θ₀ ≤ 1 / 2 := by
      have : 0 < min (δ / 2) 1 := lt_min (by positivity) zero_lt_one
      dsimp [θ₀]
      linarith
    simp only [h, Matrix.cons_val_zero, le_refl, ↓reduceIte, hgt,
      Real.dist_eq, sub_zero, abs_one] at hval
    norm_num at hval
  have hh : Measurable h := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ ?_)
    fin_cases i
    · exact Measurable.ite (measurableSet_le measurable_id measurable_const)
        measurable_const measurable_const
    · exact measurable_id
  have hpot : ∀ z θ, anisotropicGaussianPotential R h z θ =
      (z 0 - (if θ ≤ 1 / 2 then (0 : ℝ) else 1)) ^ 2 / 2 + (z 1 - θ) ^ 2 / 8 := by
    intro z θ
    have hinvR : R⁻¹ = Matrix.diagonal ![1, (4 : ℝ)⁻¹] :=
      Matrix.inv_eq_right_inv (by
        rw [show R = Matrix.diagonal ![1, 4] from rfl, Matrix.diagonal_mul_diagonal]
        ext i j; fin_cases i <;> fin_cases j <;> norm_num)
    rw [anisotropicGaussianPotential_apply, hinvR]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, PiLp.sub_apply, h]
    ring
  refine ⟨h_not_open, h_aniso, h_not_cont, hpot, hπ₀, hR, hh, fun z ↦
    ⟨gibbsPartition_anisotropicGaussianPotential_pos hR.posSemidef hh z,
     gibbsPartition_anisotropicGaussianPotential_le_one hR.posSemidef hh z,
     isProbabilityMeasure_gibbsPosterior_anisotropicGaussianPotential hR.posSemidef hh z⟩, ?_⟩
  have hindep : IndepFun (Prod.fst : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
      (Prod.snd : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) P :=
    indepFun_prod measurable_id measurable_id
  have hfst_law : P.map Prod.fst = π₀ := by
    simp [P, Measure.map_fst_prod]
  have hsnd_law : P.map Prod.snd = multivariateGaussian 0 R := by
    simp [P, Measure.map_snd_prod]
  exact condDistrib_eq_anisotropicGibbsPosteriorKernel hR hh measurable_fst measurable_snd
    hfst_law hsnd_law hindep

end ConjugateAndWitness

end ProbabilityTheory
