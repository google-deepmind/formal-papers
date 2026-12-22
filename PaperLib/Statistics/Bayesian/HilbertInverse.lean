module

public import PaperLib.Statistics.Bayesian.GibbsStability
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.CondDistrib

import PaperLib.Statistics.Bayesian.NormalInverseGamma
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Non-Lipschitz Bayesian Inverse Problems in Banach and Hilbert Spaces

Well-posedness, moment existence, regular conditional distribution identification, weak posterior
convergence, Bochner mean norm convergence, operator-norm covariance convergence, and
polynomial-growth quantitative convergence rates for Gaussian-misfit Bayesian inverse problems on
normed and Hilbert spaces without assuming Lipschitz continuity of the forward map.

## Main declarations

* `ProbabilityTheory.gaussianMisfitPotential`, `ProbabilityTheory.gaussianMisfitLikelihood`:
  Gaussian-misfit potential $\Phi_{\sigma, G, y}(\theta) = \|y - G(\theta)\|^2 / (2\sigma^2)$ and
  likelihood $L_{\sigma, G, y}(\theta) = \exp(-\Phi_{\sigma, G, y}(\theta))$ on normed spaces,
  bridging directly to `ProbabilityTheory.gibbsPartition`, `ProbabilityTheory.gibbsDensity`, and
  `ProbabilityTheory.gibbsPosterior`.
* `ProbabilityTheory.gibbsPartition_gaussianMisfitPotential_pos`,
  `ProbabilityTheory.gibbsPartition_gaussianMisfitPotential_le_one`,
  `ProbabilityTheory.isProbabilityMeasure_gibbsPosterior_gaussianMisfitPotential`: well-posedness of
  the Bayesian posterior under mere continuity of $G$ (without Lipschitz continuity) and an
  open-positive probability prior $\pi_0$.
* `ProbabilityTheory.integrable_of_polyBound_gibbsPosterior_gaussianMisfitPotential`,
  `ProbabilityTheory.memLp_two_id_gibbsPosterior_gaussianMisfitPotential`,
  `ProbabilityTheory.inner_integral_id_gibbsPosterior_gaussianMisfitPotential`,
  `ProbabilityTheory.covarianceBilin_gibbsPosterior_gaussianMisfitPotential_apply`: integrability
  of polynomially bounded observables, $L^2$ integrability of the identity, Bochner posterior mean
  characterization, and centered posterior covariance bilinear form representation.
* `ProbabilityTheory.gibbsPosteriorKernel`,
  `ProbabilityTheory.condDistrib_eq_gibbsPosteriorKernel`: finite-dimensional observation bridge
  showing that for $Y = G(\Theta) + E_{\mathrm{noise}}$ with $\Theta \sim \pi_0$ independent of
  $E_{\mathrm{noise}} \sim \mathcal{N}(0, \sigma^2 I)$, the regular conditional distribution of
  $\Theta$ given $Y$ equals `gibbsPosterior π₀ (gaussianMisfitPotential σ G y)` almost surely.
* `ProbabilityTheory.exists_pos_le_gibbsPartition_gaussianMisfitPotential`,
  `ProbabilityTheory.tendsto_gibbsPartition_gaussianMisfitPotential`,
  `ProbabilityTheory.tendsto_integral_gibbsPosterior_gaussianMisfitPotential`,
  `ProbabilityTheory.tendsto_probabilityMeasure_gibbsPosterior_gaussianMisfitPotential`,
  `ProbabilityTheory.tendsto_integral_id_gibbsPosterior_gaussianMisfitPotential`,
  `ProbabilityTheory.tendsto_covarianceBilinDual_gibbsPosterior_gaussianMisfitPotential`,
  `ProbabilityTheory.tendsto_covarianceBilin_gibbsPosterior_gaussianMisfitPotential`,
  `ProbabilityTheory.tendsto_continuousLinearMapOfBilin_gibbsPosterior_gaussianMisfitPotential`:
  non-Lipschitz stability of partition functions, polynomially bounded expectations, weak
  convergence of posterior probability measures, norm convergence of posterior means, and
  operator-norm convergence of posterior covariance forms and Riesz-represented operators.
* `ProbabilityTheory.exists_polyRate_integral_gibbsPosterior_gaussianMisfitPotential`:
  quantitative convergence rate $|\mathbb{E}_{\pi_n^{y_n}}[h] - \mathbb{E}_{\pi^y}[h]| \le
  C''(\|y - y_n\| + \psi_n)$ under polynomial growth of $G, G_n$ and polynomial-weighted forward
  approximation error $\|G_n(\theta) - G(\theta)\| \le C \psi_n \|\theta\|^q$.
* `ProbabilityTheory.exists_nonLipschitz_sqrt_abs_inverseProblem_witness`: concrete nontrivial
  witness on $\mathbb{R}$ with standard Gaussian prior and non-Lipschitz continuous forward map
  $G(\theta) = \sqrt{|\theta|}$.

## References

* Heiko Gimperlein, Michael Oberguggenberger, *A pedestrian's approach to Bayesian methods for
  inverse problems*, arXiv:2610.18468 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Gaussian-misfit potentials and likelihoods -/

section Defs

variable {E F : Type*} [SeminormedAddCommGroup F]

/-- The Gaussian-misfit negative log-likelihood potential
$\Phi_{\sigma, G, y}(\theta) = \|y - G(\theta)\|^2 / (2 \sigma^2)$ associated with noise level
`σ`, forward map `G : E → F`, and observation `y : F`. -/
noncomputable def gaussianMisfitPotential (σ : ℝ) (G : E → F) (y : F) (θ : E) : ℝ :=
  ‖y - G θ‖ ^ 2 / (2 * σ ^ 2)

/-- Unfolding equation for `ProbabilityTheory.gaussianMisfitPotential`. -/
theorem gaussianMisfitPotential_def (σ : ℝ) (G : E → F) (y : F) :
    gaussianMisfitPotential σ G y = fun θ ↦ ‖y - G θ‖ ^ 2 / (2 * σ ^ 2) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.gaussianMisfitPotential`. -/
@[simp, grind =]
theorem gaussianMisfitPotential_apply (σ : ℝ) (G : E → F) (y : F) (θ : E) :
    gaussianMisfitPotential σ G y θ = ‖y - G θ‖ ^ 2 / (2 * σ ^ 2) := by rfl

/-- Nonnegativity of `ProbabilityTheory.gaussianMisfitPotential`. -/
theorem gaussianMisfitPotential_nonneg (σ : ℝ) (G : E → F) (y : F) (θ : E) :
    0 ≤ gaussianMisfitPotential σ G y θ := by
  rw [gaussianMisfitPotential_apply]; positivity

/-- The unnormalized Gaussian-misfit likelihood
$L_{\sigma, G, y}(\theta) = \exp(-\|y - G(\theta)\|^2 / (2 \sigma^2))$. -/
noncomputable def gaussianMisfitLikelihood (σ : ℝ) (G : E → F) (y : F) (θ : E) : ℝ :=
  Real.exp (-‖y - G θ‖ ^ 2 / (2 * σ ^ 2))

/-- Unfolding equation for `ProbabilityTheory.gaussianMisfitLikelihood`. -/
theorem gaussianMisfitLikelihood_def (σ : ℝ) (G : E → F) (y : F) :
    gaussianMisfitLikelihood σ G y = fun θ ↦ Real.exp (-‖y - G θ‖ ^ 2 / (2 * σ ^ 2)) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.gaussianMisfitLikelihood`. -/
@[simp, grind =]
theorem gaussianMisfitLikelihood_apply (σ : ℝ) (G : E → F) (y : F) (θ : E) :
    gaussianMisfitLikelihood σ G y θ = Real.exp (-‖y - G θ‖ ^ 2 / (2 * σ ^ 2)) := by rfl

/-- Bridge expressing `gaussianMisfitLikelihood` as `exp (- gaussianMisfitPotential σ G y θ)`. -/
@[grind =]
theorem exp_neg_gaussianMisfitPotential (σ : ℝ) (G : E → F) (y : F) (θ : E) :
    Real.exp (-gaussianMisfitPotential σ G y θ) = gaussianMisfitLikelihood σ G y θ := by
  rw [gaussianMisfitPotential_apply, gaussianMisfitLikelihood_apply, neg_div]

/-- Positivity of `ProbabilityTheory.gaussianMisfitLikelihood`. -/
theorem gaussianMisfitLikelihood_pos (σ : ℝ) (G : E → F) (y : F) (θ : E) :
    0 < gaussianMisfitLikelihood σ G y θ := Real.exp_pos _

/-- Upper bound `gaussianMisfitLikelihood σ G y θ ≤ 1`. -/
theorem gaussianMisfitLikelihood_le_one (σ : ℝ) (G : E → F) (y : F) (θ : E) :
    gaussianMisfitLikelihood σ G y θ ≤ 1 := by
  rw [← exp_neg_gaussianMisfitPotential]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (gaussianMisfitPotential_nonneg σ G y θ))

/-- Continuity of `ProbabilityTheory.gaussianMisfitPotential` for a continuous forward map `G`. -/
@[fun_prop]
theorem continuous_gaussianMisfitPotential [TopologicalSpace E] (σ : ℝ) {G : E → F}
    (hG : Continuous G) (y : F) : Continuous (gaussianMisfitPotential σ G y) := by
  rw [gaussianMisfitPotential_def]; fun_prop

/-- Continuity of `ProbabilityTheory.gaussianMisfitLikelihood` for a continuous forward map `G`. -/
@[fun_prop]
theorem continuous_gaussianMisfitLikelihood [TopologicalSpace E] (σ : ℝ) {G : E → F}
    (hG : Continuous G) (y : F) : Continuous (gaussianMisfitLikelihood σ G y) := by
  rw [gaussianMisfitLikelihood_def]; fun_prop

/-- Measurability of `ProbabilityTheory.gaussianMisfitPotential` for a measurable forward map
`G`. -/
@[fun_prop]
theorem measurable_gaussianMisfitPotential [MeasurableSpace E] [MeasurableSpace F] [BorelSpace F]
    (σ : ℝ) {G : E → F} (hG : Measurable G) (y : F) :
    Measurable (gaussianMisfitPotential σ G y) := by
  rw [gaussianMisfitPotential_def]; fun_prop

/-- Measurability of `ProbabilityTheory.gaussianMisfitLikelihood` for a measurable forward map
`G`. -/
@[fun_prop]
theorem measurable_gaussianMisfitLikelihood [MeasurableSpace E] [MeasurableSpace F] [BorelSpace F]
    (σ : ℝ) {G : E → F} (hG : Measurable G) (y : F) :
    Measurable (gaussianMisfitLikelihood σ G y) := by
  rw [gaussianMisfitLikelihood_def]; fun_prop

/-- Bridge connecting `gaussianMisfitPotential` on `EuclideanSpace ℝ ι` to
`ProbabilityTheory.quadMisfitPotential`. -/
theorem gaussianMisfitPotential_euclideanSpace_eq_quadMisfitPotential {ι : Type*} [Fintype ι]
    (σ : ℝ) (G : E → EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ ι) (θ : E) :
    gaussianMisfitPotential σ G y θ =
      quadMisfitPotential (fun _ ↦ (2 * σ ^ 2)⁻¹) (fun j ↦ y j) (fun θ' j ↦ G θ' j) θ := by
  rw [gaussianMisfitPotential_apply, quadMisfitPotential_apply, EuclideanSpace.norm_sq_eq]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; ring

end Defs

/-! ### Private analytic helpers -/

section PrivateHelpers

private lemma rpow_le_one_add_pow_ceil {x q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) :
    x ^ q ≤ 1 + x ^ Nat.ceil q := by
  by_cases h1 : x ≤ 1
  · exact (Real.rpow_le_one hx h1 hq).trans (by linarith [pow_nonneg hx (Nat.ceil q)])
  · push Not at h1
    have hle := Real.rpow_le_rpow_of_exponent_le h1.le (Nat.le_ceil q)
    rw [Real.rpow_natCast] at hle; linarith

private lemma rpow_add_nonneg {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    x ^ (a + b) = x ^ a * x ^ b := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h0 | hpos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0]
  · exact Real.rpow_add' hx hpos.ne'

private lemma abs_exp_neg_sub_exp_neg_le_abs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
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

private lemma integrable_rpow_norm_of_memLp_nat {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {π₀ : Measure E} [IsFiniteMeasure π₀]
    (h_mom : ∀ k : ℕ, Integrable (fun θ : E ↦ ‖θ‖ ^ k) π₀) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun θ : E ↦ ‖θ‖ ^ p) π₀ := by
  refine ((integrable_const (1 : ℝ)).add (h_mom (Nat.ceil p))).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with θ
  rw [Pi.add_apply, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact rpow_le_one_add_pow_ceil (norm_nonneg θ) hp

private lemma gibbsDensity_nonneg_and_le_inv {E : Type*} [MeasurableSpace E]
    {π₀ : Measure E} {Φ : E → ℝ} (hΦ_nn : ∀ θ, 0 ≤ Φ θ) (hZ : 0 < gibbsPartition π₀ Φ) (θ : E) :
    0 ≤ gibbsDensity π₀ Φ θ ∧ gibbsDensity π₀ Φ θ ≤ (gibbsPartition π₀ Φ)⁻¹ := by
  rw [gibbsDensity_apply]
  exact ⟨mul_nonneg (inv_nonneg.mpr hZ.le) (Real.exp_nonneg _),
    mul_le_of_le_one_right (inv_nonneg.mpr hZ.le)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hΦ_nn θ)))⟩

private lemma integrable_gibbsDensity_smul {E : Type*} [MeasurableSpace E]
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {π₀ : Measure E} {Φ : E → ℝ} (hΦ_meas : Measurable Φ)
    (hΦ_nn : ∀ θ, 0 ≤ Φ θ) (hZ_pos : 0 < gibbsPartition π₀ Φ)
    {h : E → S} (hh : Integrable h π₀) :
    Integrable (fun θ ↦ gibbsDensity π₀ Φ θ • h θ) π₀ := by
  refine (hh.norm.const_mul (gibbsPartition π₀ Φ)⁻¹).mono'
    ((measurable_gibbsDensity π₀ hΦ_meas).aestronglyMeasurable.smul hh.aestronglyMeasurable) ?_
  filter_upwards with θ
  obtain ⟨h0, hle⟩ := gibbsDensity_nonneg_and_le_inv (π₀ := π₀) hΦ_nn hZ_pos θ
  rw [norm_smul, Real.norm_of_nonneg h0]
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

private lemma integrable_gibbsPosterior_of_integrable {E : Type*} [MeasurableSpace E]
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {π₀ : Measure E} {Φ : E → ℝ} (hΦ_meas : Measurable Φ)
    (hΦ_nn : ∀ θ, 0 ≤ Φ θ) (hZ_pos : 0 < gibbsPartition π₀ Φ)
    {h : E → S} (hh : Integrable h π₀) :
    Integrable h (gibbsPosterior π₀ Φ) := by
  rw [gibbsPosterior_def, weightedGibbsPosterior_def]
  have hd_meas : Measurable (fun θ ↦ ENNReal.ofReal (weightedGibbsDensity π₀ (fun _ ↦ 1) Φ θ)) :=
    by fun_prop
  rw [integrable_withDensity_iff_integrable_smul' hd_meas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (integrable_gibbsDensity_smul hΦ_meas hΦ_nn hZ_pos hh).congr (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  obtain ⟨h0, _⟩ := gibbsDensity_nonneg_and_le_inv (π₀ := π₀) hΦ_nn hZ_pos θ
  rw [← gibbsDensity_def, ENNReal.toReal_ofReal h0]

private lemma integral_gibbsPosterior_eq_integral_density_smul {E : Type*} [MeasurableSpace E]
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {π₀ : Measure E} {Φ : E → ℝ} (hΦ_meas : Measurable Φ)
    (hΦ_nn : ∀ θ, 0 ≤ Φ θ) (hZ_pos : 0 < gibbsPartition π₀ Φ) (h : E → S) :
    ∫ θ, h θ ∂(gibbsPosterior π₀ Φ) = ∫ θ, gibbsDensity π₀ Φ θ • h θ ∂π₀ := by
  have hd_meas : Measurable (fun θ ↦ ENNReal.ofReal (weightedGibbsDensity π₀ (fun _ ↦ 1) Φ θ)) :=
    by fun_prop
  rw [gibbsPosterior_def, weightedGibbsPosterior_def,
    integral_withDensity_eq_integral_toReal_smul hd_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  obtain ⟨h0, _⟩ := gibbsDensity_nonneg_and_le_inv (π₀ := π₀) hΦ_nn hZ_pos θ
  rw [← gibbsDensity_def, ENNReal.toReal_ofReal h0]

end PrivateHelpers

/-! ### Well-posedness and moments without Lipschitz continuity -/

section LikelihoodAndPartitionUpper

variable {E F : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [SeminormedAddCommGroup F]

/-- Integrability of the Gaussian-misfit likelihood under any finite Borel prior when `G` is
continuous. -/
theorem integrable_gaussianMisfitLikelihood {π₀ : Measure E} [IsFiniteMeasure π₀]
    (σ : ℝ) {G : E → F} (hG : Continuous G) (y : F) :
    Integrable (gaussianMisfitLikelihood σ G y) π₀ := by
  refine (integrable_const (1 : ℝ)).mono'
    (continuous_gaussianMisfitLikelihood σ hG y).aestronglyMeasurable ?_
  filter_upwards with θ
  rw [Real.norm_of_nonneg (gaussianMisfitLikelihood_pos σ G y θ).le]
  exact gaussianMisfitLikelihood_le_one σ G y θ

/-- Upper bound `gibbsPartition π₀ (gaussianMisfitPotential σ G y) ≤ 1` for a probability prior
`π₀`. -/
theorem gibbsPartition_gaussianMisfitPotential_le_one {π₀ : Measure E} [IsProbabilityMeasure π₀]
    (σ : ℝ) {G : E → F} (hG : Continuous G) (y : F) :
    gibbsPartition π₀ (gaussianMisfitPotential σ G y) ≤ 1 := by
  rw [gibbsPartition_eq_integral]
  have hL : Integrable (fun θ ↦ Real.exp (-gaussianMisfitPotential σ G y θ)) π₀ := by
    simpa only [exp_neg_gaussianMisfitPotential] using
      integrable_gaussianMisfitLikelihood (π₀ := π₀) σ hG y
  calc ∫ θ, Real.exp (-gaussianMisfitPotential σ G y θ) ∂π₀
      ≤ ∫ _, (1 : ℝ) ∂π₀ := integral_mono hL (integrable_const 1) fun θ ↦ by
          rw [exp_neg_gaussianMisfitPotential]; exact gaussianMisfitLikelihood_le_one σ G y θ
    _ = 1 := by simp

/-- **Well-posedness of the Bayesian posterior without Lipschitz continuity**: under any
probability prior `π₀` and continuous forward map `G`,
`gibbsPosterior π₀ (gaussianMisfitPotential σ G y)` is a probability measure. -/
theorem isProbabilityMeasure_gibbsPosterior_gaussianMisfitPotential {π₀ : Measure E}
    [IsProbabilityMeasure π₀]
    (σ : ℝ) {G : E → F} (hG : Continuous G) (y : F) :
    IsProbabilityMeasure (gibbsPosterior π₀ (gaussianMisfitPotential σ G y)) :=
  isProbabilityMeasure_gibbsPosterior <| by
    simpa only [exp_neg_gaussianMisfitPotential] using
      integrable_gaussianMisfitLikelihood (π₀ := π₀) σ hG y

/-- **Partition function convergence without Lipschitz continuity**: under pointwise convergence
`G_n θ → G θ` and `y_n → y`, the normalizing constants satisfy `Z_n(y_n) → Z(y)`. -/
theorem tendsto_gibbsPartition_gaussianMisfitPotential
    {π₀ : Measure E} [IsFiniteMeasure π₀]
    (σ : ℝ) {G : E → F} {G_n : ℕ → E → F} (hGn : ∀ n, Continuous (G_n n))
    {y : F} {y_n : ℕ → F}
    (hG_lim : ∀ θ, Tendsto (fun n ↦ G_n n θ) atTop (𝓝 (G θ)))
    (hy : Tendsto y_n atTop (𝓝 y)) :
    Tendsto (fun n ↦ gibbsPartition π₀ (gaussianMisfitPotential σ (G_n n) (y_n n))) atTop
      (𝓝 (gibbsPartition π₀ (gaussianMisfitPotential σ G y))) := by
  simp_rw [gibbsPartition_eq_integral, exp_neg_gaussianMisfitPotential]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ (continuous_gaussianMisfitLikelihood σ (hGn n) (y_n n)).aestronglyMeasurable)
    (integrable_const 1)
    (fun n ↦ ae_of_all _ fun θ ↦ by
      rw [Real.norm_of_nonneg (gaussianMisfitLikelihood_pos _ _ _ _).le]
      exact gaussianMisfitLikelihood_le_one _ _ _ _)
    (ae_of_all _ fun θ ↦ ?_)
  simp only [gaussianMisfitLikelihood_apply]
  exact Real.continuous_exp.continuousAt.tendsto.comp
    ((((((hy.sub (hG_lim θ)).norm).pow 2).neg).div_const (2 * σ ^ 2)))

end LikelihoodAndPartitionUpper

section WellPosednessAndMoments

variable {E F : Type*} [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [SeminormedAddCommGroup F]

/-- **Well-posedness lower bound (without Lipschitz continuity)**: for a continuous forward map
`G : E → F`, an open-positive probability prior `π₀`, and nonzero noise `σ ≠ 0`, the normalizing
constant `gibbsPartition π₀ (gaussianMisfitPotential σ G y)` is strictly positive. -/
theorem gibbsPartition_gaussianMisfitPotential_pos {π₀ : Measure E}
    [IsProbabilityMeasure π₀] [π₀.IsOpenPosMeasure]
    {σ : ℝ} (hσ : σ ≠ 0) {G : E → F} (hG : Continuous G) (y : F) :
    0 < gibbsPartition π₀ (gaussianMisfitPotential σ G y) := by
  have hL : Integrable (fun θ ↦ Real.exp (-gaussianMisfitPotential σ G y θ)) π₀ := by
    simpa only [exp_neg_gaussianMisfitPotential] using
      integrable_gaussianMisfitLikelihood (π₀ := π₀) σ hG y
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hG.continuousAt 1 zero_lt_one
  have hball_pos : 0 < π₀.real (Metric.ball 0 r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos π₀ 0 hr_pos).ne' (measure_ne_top π₀ _)
  let M₀ : ℝ := (‖y - G 0‖ + 1) ^ 2 / (2 * σ ^ 2)
  have hΦ_le : ∀ θ ∈ Metric.ball (0 : E) r, gaussianMisfitPotential σ G y θ ≤ M₀ := fun θ hθ ↦ by
    have hG_dist : ‖G θ - G 0‖ < 1 := by simpa [dist_eq_norm] using hr (by simpa using hθ)
    have hnorm : ‖y - G θ‖ ≤ ‖y - G 0‖ + 1 := by
      calc ‖y - G θ‖ = ‖(y - G 0) - (G θ - G 0)‖ := by abel_nf
        _ ≤ ‖y - G 0‖ + ‖G θ - G 0‖ := norm_sub_le _ _
        _ ≤ ‖y - G 0‖ + 1 := by linarith
    rw [gaussianMisfitPotential_apply]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (by positivity)
  exact lt_of_lt_of_le (mul_pos hball_pos (Real.exp_pos _))
    (measureReal_mul_exp_neg_le_gibbsPartition hL Metric.isOpen_ball.measurableSet hΦ_le)

/-- Integrability of any polynomially bounded measurable observable `h : E → ℝ` under the
Gaussian-misfit posterior when the prior has finite polynomial moments. -/
theorem integrable_of_polyBound_gibbsPosterior_gaussianMisfitPotential {π₀ : Measure E}
    [IsProbabilityMeasure π₀] [π₀.IsOpenPosMeasure]
    {σ : ℝ} (hσ : σ ≠ 0) {G : E → F} (hG : Continuous G) (y : F)
    {h : E → ℝ} {c p : ℝ} (hp : 0 ≤ p)
    (hh_meas : Measurable h) (hh_bdd : ∀ θ, |h θ| ≤ c * (1 + ‖θ‖ ^ p))
    (h_mom : ∀ k : ℕ, Integrable (fun θ : E ↦ ‖θ‖ ^ k) π₀) :
    Integrable h (gibbsPosterior π₀ (gaussianMisfitPotential σ G y)) := by
  have hZ_pos := gibbsPartition_gaussianMisfitPotential_pos (π₀ := π₀) hσ hG y
  have hdom : Integrable (fun θ : E ↦ c * (1 + ‖θ‖ ^ p)) π₀ :=
    ((integrable_const (1 : ℝ)).add (integrable_rpow_norm_of_memLp_nat h_mom hp)).const_mul c
  have hh_int : Integrable h π₀ :=
    hdom.mono' hh_meas.aestronglyMeasurable
      (ae_of_all _ fun θ ↦ (Real.norm_eq_abs _).trans_le (hh_bdd θ))
  exact integrable_gibbsPosterior_of_integrable
    (continuous_gaussianMisfitPotential σ hG y).measurable
    (gaussianMisfitPotential_nonneg σ G y) hZ_pos hh_int

/-- Every finite prior polynomial moment `MemLp id p π₀` transfers to the Gaussian-misfit
posterior; in particular `MemLp id 2` holds under the posterior. -/
theorem memLp_id_gibbsPosterior_gaussianMisfitPotential {π₀ : Measure E}
    [IsProbabilityMeasure π₀] [π₀.IsOpenPosMeasure]
    {σ : ℝ} (hσ : σ ≠ 0) {G : E → F} (hG : Continuous G) (y : F)
    {p : ℝ≥0∞} (hp : MemLp id p π₀) :
    MemLp id p (gibbsPosterior π₀ (gaussianMisfitPotential σ G y)) := by
  have hZ_pos := gibbsPartition_gaussianMisfitPotential_pos (π₀ := π₀) hσ hG y
  have hle : gibbsPosterior π₀ (gaussianMisfitPotential σ G y) ≤
      ENNReal.ofReal (gibbsPartition π₀ (gaussianMisfitPotential σ G y))⁻¹ • π₀ := by
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    rw [gibbsPosterior_def, weightedGibbsPosterior_def, smul_apply, smul_eq_mul,
      withDensity_apply _ hs, ← setLIntegral_const]
    refine setLIntegral_mono' hs fun θ _ ↦ ENNReal.ofReal_le_ofReal ?_
    rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, one_mul, ← gibbsPartition_def,
      exp_neg_gaussianMisfitPotential]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hZ_pos.le)
      (gaussianMisfitLikelihood_le_one σ G y θ)
  exact (hp.smul_measure ENNReal.ofReal_ne_top).mono_measure hle

/-- Specialization: `MemLp id 2` holds for the Gaussian-misfit posterior whenever `MemLp id 2 π₀`
(automatic for `[IsGaussian π₀]` via Fernique's theorem). -/
theorem memLp_two_id_gibbsPosterior_gaussianMisfitPotential {π₀ : Measure E}
    [IsProbabilityMeasure π₀] [π₀.IsOpenPosMeasure]
    {σ : ℝ} (hσ : σ ≠ 0) {G : E → F} (hG : Continuous G) (y : F)
    (h2 : MemLp id 2 π₀) :
    MemLp id 2 (gibbsPosterior π₀ (gaussianMisfitPotential σ G y)) :=
  memLp_id_gibbsPosterior_gaussianMisfitPotential hσ hG y h2

/-- Gaussian prior specialization: any open-positive Gaussian prior on a second-countable Banach
space induces finite moments of all finite orders under the Gaussian-misfit posterior. -/
theorem memLp_id_gibbsPosterior_gaussianMisfitPotential_of_isGaussian
    [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    {π₀ : Measure E} [IsGaussian π₀] [π₀.IsOpenPosMeasure]
    {σ : ℝ} (hσ : σ ≠ 0) {G : E → F} (hG : Continuous G) (y : F)
    (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp id p (gibbsPosterior π₀ (gaussianMisfitPotential σ G y)) :=
  memLp_id_gibbsPosterior_gaussianMisfitPotential hσ hG y (IsGaussian.memLp_id π₀ p hp)

/-- Characterization of the Bochner posterior mean on a real Hilbert space: for every test vector
`f : H`, `⟪m, f⟫ = ∫ θ, ⟪θ, f⟫ ∂π^y`. -/
theorem inner_integral_id_gibbsPosterior_gaussianMisfitPotential
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {π₀ : Measure H} [IsProbabilityMeasure π₀] [π₀.IsOpenPosMeasure]
    {σ : ℝ} (hσ : σ ≠ 0) {G : H → F} (hG : Continuous G) (y : F)
    (h1 : MemLp id 1 π₀) (f : H) :
    ⟪(gibbsPosterior π₀ (gaussianMisfitPotential σ G y))[id], f⟫ =
      ∫ θ, ⟪θ, f⟫ ∂(gibbsPosterior π₀ (gaussianMisfitPotential σ G y)) := by
  have : IsProbabilityMeasure (gibbsPosterior π₀ (gaussianMisfitPotential σ G y)) :=
    isProbabilityMeasure_gibbsPosterior_gaussianMisfitPotential σ hG y
  have hid : Integrable id (gibbsPosterior π₀ (gaussianMisfitPotential σ G y)) :=
    (memLp_id_gibbsPosterior_gaussianMisfitPotential hσ hG y h1).integrable le_rfl
  rw [real_inner_comm, ← integral_inner hid f]
  exact integral_congr_ae (ae_of_all _ fun θ ↦ real_inner_comm θ f)

/-- Characterization of the centered posterior covariance bilinear form on a real Hilbert space. -/
theorem covarianceBilin_gibbsPosterior_gaussianMisfitPotential_apply
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {π₀ : Measure H} [IsProbabilityMeasure π₀] [π₀.IsOpenPosMeasure]
    {σ : ℝ} (hσ : σ ≠ 0) {G : H → F} (hG : Continuous G) (y : F)
    (h2 : MemLp id 2 π₀) (f g : H) :
    covarianceBilin (gibbsPosterior π₀ (gaussianMisfitPotential σ G y)) f g =
      ∫ θ, ⟪θ - (gibbsPosterior π₀ (gaussianMisfitPotential σ G y))[id], f⟫ *
        ⟪θ - (gibbsPosterior π₀ (gaussianMisfitPotential σ G y))[id], g⟫
        ∂(gibbsPosterior π₀ (gaussianMisfitPotential σ G y)) := by
  let πy := gibbsPosterior π₀ (gaussianMisfitPotential σ G y)
  have : IsProbabilityMeasure πy :=
    isProbabilityMeasure_gibbsPosterior_gaussianMisfitPotential σ hG y
  rw [covarianceBilin_apply (memLp_two_id_gibbsPosterior_gaussianMisfitPotential hσ hG y h2)]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  rw [real_inner_comm (θ - πy[id]) f, real_inner_comm (θ - πy[id]) g]

end WellPosednessAndMoments

/-! ### Finite-dimensional observation conditional-distribution bridge -/

section CondDistribBridge

variable {E κ : Type*} [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [Fintype κ]

private lemma measurable_uncurry_gaussianMisfitLikelihood (σ : ℝ)
    {G : E → EuclideanSpace ℝ κ} (hG : Continuous G) :
    Measurable (fun p : EuclideanSpace ℝ κ × E ↦ gaussianMisfitLikelihood σ G p.1 p.2) :=
  (Real.continuous_exp.comp (((continuous_norm.comp
    (continuous_fst.sub (hG.comp continuous_snd))).pow 2).neg.div_const (2 * σ ^ 2))).measurable

private lemma measurable_gibbsPartition_gaussianMisfitPotential
    (π₀ : Measure E) [IsProbabilityMeasure π₀] (σ : ℝ)
    {G : E → EuclideanSpace ℝ κ} (hG : Continuous G) :
    Measurable (fun y : EuclideanSpace ℝ κ ↦
      gibbsPartition π₀ (gaussianMisfitPotential σ G y)) := by
  have hZeq : (fun y : EuclideanSpace ℝ κ ↦ gibbsPartition π₀ (gaussianMisfitPotential σ G y)) =
      fun y ↦ (∫⁻ θ, ENNReal.ofReal (gaussianMisfitLikelihood σ G y θ) ∂π₀).toReal := by
    ext y; rw [gibbsPartition_eq_integral]; simp_rw [exp_neg_gaussianMisfitPotential]
    exact integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun θ ↦ (gaussianMisfitLikelihood_pos σ G y θ).le)
      (continuous_gaussianMisfitLikelihood σ hG y).aestronglyMeasurable
  rw [hZeq]
  exact (measurable_uncurry_gaussianMisfitLikelihood σ hG).ennreal_ofReal.lintegral_prod_right'
    |>.ennreal_toReal

/-- The Bayesian posterior Markov kernel `y ↦ gibbsPosterior π₀ (gaussianMisfitPotential σ G y)`
for a continuous forward map `G : E → EuclideanSpace ℝ κ`, open-positive probability prior `π₀`,
and nonzero noise standard deviation `σ ≠ 0`. -/
noncomputable def gibbsPosteriorKernel (π₀ : Measure E) [IsProbabilityMeasure π₀]
    [π₀.IsOpenPosMeasure] {σ : ℝ} (hσ : σ ≠ 0) {G : E → EuclideanSpace ℝ κ} (hG : Continuous G) :
    Kernel (EuclideanSpace ℝ κ) E where
  toFun y := gibbsPosterior π₀ (gaussianMisfitPotential σ G y)
  measurable' := Measure.measurable_measure.mpr fun s hs ↦ by
    have heq : (fun y ↦ gibbsPosterior π₀ (gaussianMisfitPotential σ G y) s) =
        fun y ↦ ENNReal.ofReal (gibbsPartition π₀ (gaussianMisfitPotential σ G y))⁻¹ *
          ∫⁻ θ in s, ENNReal.ofReal (gaussianMisfitLikelihood σ G y θ) ∂π₀ := by
      ext y
      have hZ_pos := gibbsPartition_gaussianMisfitPotential_pos (π₀ := π₀) hσ hG y
      rw [gibbsPosterior_apply π₀ _ hs, ← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun hs fun θ _ ↦ ?_
      rw [gibbsDensity_apply, exp_neg_gaussianMisfitPotential,
        ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le)]
    rw [heq]
    exact ((measurable_gibbsPartition_gaussianMisfitPotential π₀ σ hG).inv.ennreal_ofReal).mul
      (measurable_uncurry_gaussianMisfitLikelihood σ hG).ennreal_ofReal.lintegral_prod_right'

/-- Pointwise evaluation of `ProbabilityTheory.gibbsPosteriorKernel`. -/
@[simp, grind =]
theorem gibbsPosteriorKernel_apply (π₀ : Measure E) [IsProbabilityMeasure π₀]
    [π₀.IsOpenPosMeasure] {σ : ℝ} (hσ : σ ≠ 0) {G : E → EuclideanSpace ℝ κ} (hG : Continuous G)
    (y : EuclideanSpace ℝ κ) :
    gibbsPosteriorKernel π₀ hσ hG y = gibbsPosterior π₀ (gaussianMisfitPotential σ G y) := by rfl

/-- `ProbabilityTheory.gibbsPosteriorKernel` is a Markov kernel. -/
instance isMarkovKernel_gibbsPosteriorKernel (π₀ : Measure E) [IsProbabilityMeasure π₀]
    [π₀.IsOpenPosMeasure] {σ : ℝ} (hσ : σ ≠ 0) {G : E → EuclideanSpace ℝ κ} (hG : Continuous G) :
    IsMarkovKernel (gibbsPosteriorKernel π₀ hσ hG) :=
  ⟨fun y ↦ isProbabilityMeasure_gibbsPosterior_gaussianMisfitPotential σ hG y⟩

/-- **Regular conditional distribution identification (finite-dimensional Gaussian noise)**:
on a probability space `(Ω, P)` with independent random variables `Θ : Ω → E` (law `π₀`,
open-positive) and `E_noise : Ω → EuclideanSpace ℝ κ` (isotropic Gaussian
`multivariateGaussian 0 (σ ^ 2 • 1)` with `0 < σ`), for a continuous forward map `G` and
`Y = G ∘ Θ + E_noise`, the regular conditional distribution `condDistrib Θ Y P` coincides
`P.map Y`-almost surely with `gibbsPosteriorKernel π₀ hσ.ne' hG`. -/
theorem condDistrib_eq_gibbsPosteriorKernel [StandardBorelSpace E] [DecidableEq κ]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {π₀ : Measure E} [IsProbabilityMeasure π₀] [π₀.IsOpenPosMeasure]
    {σ : ℝ} (hσ : 0 < σ) {G : E → EuclideanSpace ℝ κ} (hG : Continuous G)
    {Θ : Ω → E} {E_noise : Ω → EuclideanSpace ℝ κ}
    (hΘ_meas : Measurable Θ) (hE_meas : Measurable E_noise) (hΘ_law : P.map Θ = π₀)
    (hE_law : P.map E_noise = multivariateGaussian 0 (σ ^ 2 • (1 : Matrix κ κ ℝ)))
    (hindep : IndepFun Θ E_noise P) :
    condDistrib Θ (fun ω ↦ G (Θ ω) + E_noise ω) P =ᵐ[P.map (fun ω ↦ G (Θ ω) + E_noise ω)]
      gibbsPosteriorKernel π₀ hσ.ne' hG := by
  have : Nonempty E := nonempty_of_isProbabilityMeasure π₀
  let Y : Ω → EuclideanSpace ℝ κ := fun ω ↦ G (Θ ω) + E_noise ω
  have hY_meas : Measurable Y := (hG.measurable.comp hΘ_meas).add hE_meas
  let c : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(Fintype.card κ : ℝ) / 2)
  have hc_pos : 0 < c := by positivity
  have hS_pd : (σ ^ 2 • (1 : Matrix κ κ ℝ)).PosDef := Matrix.PosDef.one.smul (by positivity)
  have hnoise_wd : multivariateGaussian (0 : EuclideanSpace ℝ κ) (σ ^ 2 • (1 : Matrix κ κ ℝ)) =
      volume.withDensity (fun e ↦ ENNReal.ofReal (c * Real.exp (-‖e‖ ^ 2 / (2 * σ ^ 2)))) := by
    rw [multivariateGaussian_eq_withDensity hS_pd 0]
    refine withDensity_congr_ae (ae_of_all _ fun e ↦ ?_)
    rw [multivariateGaussianPDF_def]; dsimp only
    rw [multivariateGaussianPDFReal_smul_one 0 (by positivity) e, sub_zero]
  have hpair_prod : P.map (fun ω ↦ (Θ ω, E_noise ω)) =
      π₀.prod (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix κ κ ℝ))) := by
    rw [hindep.map_prod_eq_prod_map_map hΘ_meas.aemeasurable hE_meas.aemeasurable, hΘ_law, hE_law]
  have hjoint_m : Measurable (fun p : EuclideanSpace ℝ κ × E ↦
      ENNReal.ofReal (c * gaussianMisfitLikelihood σ G p.1 p.2)) :=
    (measurable_const.mul (measurable_uncurry_gaussianMisfitLikelihood σ hG)).ennreal_ofReal
  have hjoint_eq : P.map (fun ω ↦ (Y ω, Θ ω)) =
      (volume.prod π₀).withDensity (fun p : EuclideanSpace ℝ κ × E ↦
        ENNReal.ofReal (c * gaussianMisfitLikelihood σ G p.1 p.2)) := by
    let φ : E × EuclideanSpace ℝ κ → EuclideanSpace ℝ κ × E := fun p ↦ (G p.1 + p.2, p.1)
    have hφ_meas : Measurable φ :=
      ((hG.measurable.comp measurable_fst).add measurable_snd).prodMk measurable_fst
    have hmap_comp : P.map (fun ω ↦ (Y ω, Θ ω)) =
        (π₀.prod (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix κ κ ℝ)))).map φ := by
      rw [← hpair_prod, Measure.map_map hφ_meas (hΘ_meas.prodMk hE_meas)]; rfl
    rw [hmap_comp]
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply hφ_meas hA, Measure.prod_apply (hφ_meas hA),
      withDensity_apply _ hA, ← lintegral_indicator hA,
      lintegral_prod_symm' _ (hjoint_m.indicator hA)]
    refine lintegral_congr fun θ ↦ ?_
    have hslice : MeasurableSet {e : EuclideanSpace ℝ κ | (G θ + e, θ) ∈ A} :=
      hA.preimage ((measurable_const.add measurable_id).prodMk measurable_const)
    have hpre_eq : Prod.mk θ ⁻¹' (φ ⁻¹' A) = {e | (G θ + e, θ) ∈ A} := rfl
    rw [hpre_eq, hnoise_wd, withDensity_apply _ hslice, ← lintegral_indicator hslice]
    have hshift := lintegral_add_left_eq_self (μ := (volume : Measure (EuclideanSpace ℝ κ)))
      (fun y ↦ A.indicator (fun p : EuclideanSpace ℝ κ × E ↦
        ENNReal.ofReal (c * gaussianMisfitLikelihood σ G p.1 p.2)) (y, θ)) (G θ)
    refine Eq.trans ?_ hshift
    refine lintegral_congr fun e ↦ ?_
    by_cases hmem : (G θ + e, θ) ∈ A
    · have h1 : e ∈ {e | (G θ + e, θ) ∈ A} := hmem
      simp only [Set.indicator_of_mem h1, Set.indicator_of_mem hmem,
        gaussianMisfitLikelihood_apply, add_sub_cancel_left]
    · have h1 : e ∉ {e | (G θ + e, θ) ∈ A} := hmem
      simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem hmem]
  have hY_wd : P.map Y =
      volume.withDensity (fun y ↦
        ENNReal.ofReal (c * gibbsPartition π₀ (gaussianMisfitPotential σ G y))) := by
    have hY_fst : P.map Y = (P.map (fun ω ↦ (Y ω, Θ ω))).fst := by
      ext s hs
      rw [Measure.fst_apply hs, Measure.map_apply hY_meas hs,
        Measure.map_apply (hY_meas.prodMk hΘ_meas) (measurable_fst hs)]; rfl
    rw [hY_fst, hjoint_eq]
    refine Measure.ext fun s hs ↦ ?_
    have hpre_prod : (Prod.fst : EuclideanSpace ℝ κ × E → EuclideanSpace ℝ κ) ⁻¹' s = s ×ˢ univ :=
      by ext p; simp
    rw [Measure.fst_apply hs, hpre_prod, withDensity_apply _ (hs.prod MeasurableSet.univ),
      withDensity_apply _ hs, setLIntegral_prod _ hjoint_m.aemeasurable]
    refine setLIntegral_congr_fun hs fun y _ ↦ ?_
    rw [setLIntegral_univ]
    have hZ_eq : c * gibbsPartition π₀ (gaussianMisfitPotential σ G y) =
        ∫ θ, c * gaussianMisfitLikelihood σ G y θ ∂π₀ := by
      rw [gibbsPartition_eq_integral, integral_const_mul]
      simp_rw [exp_neg_gaussianMisfitPotential]
    rw [hZ_eq, ofReal_integral_eq_lintegral_ofReal
      ((integrable_gaussianMisfitLikelihood σ hG y).const_mul c)
      (ae_of_all _ fun θ ↦ mul_nonneg hc_pos.le (gaussianMisfitLikelihood_pos σ G y θ).le)]
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hY_meas hΘ_meas ?_
  rw [hjoint_eq, hY_wd]
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.compProd_apply hA, withDensity_apply _ hA, ← lintegral_indicator hA,
    lintegral_prod _ (hjoint_m.indicator hA).aemeasurable]
  have hf_meas : Measurable (fun y : EuclideanSpace ℝ κ ↦
      gibbsPosteriorKernel π₀ hσ.ne' hG y (Prod.mk y ⁻¹' A)) :=
    Kernel.measurable_kernel_prodMk_left hA
  have hZ_meas := measurable_gibbsPartition_gaussianMisfitPotential π₀ σ hG
  have hdens_meas : Measurable (fun y : EuclideanSpace ℝ κ ↦
      ENNReal.ofReal (c * gibbsPartition π₀ (gaussianMisfitPotential σ G y))) :=
    (measurable_const.mul hZ_meas).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hdens_meas hf_meas]
  refine lintegral_congr fun y ↦ ?_
  have hZ_pos := gibbsPartition_gaussianMisfitPotential_pos (π₀ := π₀) hσ.ne' hG y
  have hsliceA : MeasurableSet (Prod.mk y ⁻¹' A) :=
    hA.preimage (measurable_const.prodMk measurable_id)
  dsimp only [Pi.mul_apply]
  rw [gibbsPosteriorKernel_apply, gibbsPosterior_apply π₀ _ hsliceA,
    ← lintegral_const_mul _ (by fun_prop), ← lintegral_indicator hsliceA]
  refine lintegral_congr fun θ ↦ ?_
  by_cases hmem : (y, θ) ∈ A
  · have h1 : θ ∈ Prod.mk y ⁻¹' A := hmem
    simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem h1, gibbsDensity_apply,
      exp_neg_gaussianMisfitPotential, ← ENNReal.ofReal_mul (mul_nonneg hc_pos.le hZ_pos.le)]
    congr 1; field_simp [hZ_pos.ne']
  · have h1 : θ ∉ Prod.mk y ⁻¹' A := hmem
    simp only [Set.indicator_of_notMem hmem, Set.indicator_of_notMem h1]

end CondDistribBridge

/-! ### Non-Lipschitz weak stability, mean norm convergence, and covariance convergence -/

section NonLipschitzStability

variable {E F : Type*} [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [SeminormedAddCommGroup F]

/-- **Uniform positive lower bound on partition functions**: under pointwise convergence
`y_n → y` and a uniform local ball bound `(A2)` on `G` and `G_n`, the normalizing constants
`Z_n(y_n)` and `Z(y)` are uniformly bounded below by a strictly positive constant `a > 0`. -/
theorem exists_pos_le_gibbsPartition_gaussianMisfitPotential
    {π₀ : Measure E} [IsProbabilityMeasure π₀] [π₀.IsOpenPosMeasure] {σ : ℝ} (hσ : σ ≠ 0)
    {G : E → F} {G_n : ℕ → E → F} (hG : Continuous G) (hGn : ∀ n, Continuous (G_n n))
    {y : F} {y_n : ℕ → F} (hy : Tendsto y_n atTop (𝓝 y))
    (h_ball : ∃ r > 0, ∃ K : ℝ,
      (∀ θ ∈ Metric.ball (0 : E) r, ‖G θ‖ ≤ K) ∧
      ∀ n, ∀ θ ∈ Metric.ball (0 : E) r, ‖G_n n θ‖ ≤ K) :
    ∃ a > 0, a ≤ gibbsPartition π₀ (gaussianMisfitPotential σ G y) ∧
      ∀ n, a ≤ gibbsPartition π₀ (gaussianMisfitPotential σ (G_n n) (y_n n)) := by
  obtain ⟨r, hr_pos, K, hG_ball, hGn_ball⟩ := h_ball
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto y_n hy).subset_closedBall (0 : F)
  have hy_n_le : ∀ n, ‖y_n n‖ ≤ R := fun n ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR (Set.mem_range_self n)
  let M : ℝ := max ‖y‖ R
  have hM_y : ‖y‖ ≤ M := le_max_left _ _
  have hM_yn : ∀ n, ‖y_n n‖ ≤ M := fun n ↦ (hy_n_le n).trans (le_max_right _ _)
  let M₀ : ℝ := (M + K) ^ 2 / (2 * σ ^ 2)
  have hball_pos : 0 < π₀.real (Metric.ball (0 : E) r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos π₀ 0 hr_pos).ne' (measure_ne_top π₀ _)
  refine ⟨π₀.real (Metric.ball 0 r) * Real.exp (-M₀), mul_pos hball_pos (Real.exp_pos _), ?_, ?_⟩
  · have hL : Integrable (fun θ ↦ Real.exp (-gaussianMisfitPotential σ G y θ)) π₀ := by
      simpa only [exp_neg_gaussianMisfitPotential] using
        integrable_gaussianMisfitLikelihood (π₀ := π₀) σ hG y
    refine measureReal_mul_exp_neg_le_gibbsPartition hL Metric.isOpen_ball.measurableSet
      fun θ hθ ↦ ?_
    rw [gaussianMisfitPotential_apply]
    have hnorm : ‖y - G θ‖ ≤ M + K :=
      (norm_sub_le y (G θ)).trans (add_le_add hM_y (hG_ball θ hθ))
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (by positivity)
  · intro n
    have hLn : Integrable (fun θ ↦ Real.exp (-gaussianMisfitPotential σ (G_n n) (y_n n) θ)) π₀ := by
      simpa only [exp_neg_gaussianMisfitPotential] using
        integrable_gaussianMisfitLikelihood (π₀ := π₀) σ (hGn n) (y_n n)
    refine measureReal_mul_exp_neg_le_gibbsPartition hLn Metric.isOpen_ball.measurableSet
      fun θ hθ ↦ ?_
    rw [gaussianMisfitPotential_apply]
    have hnorm : ‖y_n n - G_n n θ‖ ≤ M + K :=
      (norm_sub_le (y_n n) (G_n n θ)).trans (add_le_add (hM_yn n) (hGn_ball n θ hθ))
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (by positivity)

private lemma tendsto_integral_norm_mul_density_sub
    {π₀ : Measure E} [IsProbabilityMeasure π₀] [π₀.IsOpenPosMeasure] {σ : ℝ} (hσ : σ ≠ 0)
    {G : E → F} {G_n : ℕ → E → F} (hG : Continuous G) (hGn : ∀ n, Continuous (G_n n))
    {y : F} {y_n : ℕ → F} (hG_lim : ∀ θ, Tendsto (fun n ↦ G_n n θ) atTop (𝓝 (G θ)))
    (hy : Tendsto y_n atTop (𝓝 y))
    (h_ball : ∃ r > 0, ∃ K : ℝ,
      (∀ θ ∈ Metric.ball (0 : E) r, ‖G θ‖ ≤ K) ∧
      ∀ n, ∀ θ ∈ Metric.ball (0 : E) r, ‖G_n n θ‖ ≤ K)
    {g : E → ℝ} (hg_nn : ∀ θ, 0 ≤ g θ) (hg_int : Integrable g π₀) :
    Tendsto (fun n ↦ ∫ θ, g θ *
        |gibbsDensity π₀ (gaussianMisfitPotential σ (G_n n) (y_n n)) θ -
          gibbsDensity π₀ (gaussianMisfitPotential σ G y) θ| ∂π₀) atTop (𝓝 0) := by
  obtain ⟨a, ha_pos, ha_Z, ha_Zn⟩ :=
    exists_pos_le_gibbsPartition_gaussianMisfitPotential (π₀ := π₀) hσ hG hGn hy h_ball
  have hZ_lim := tendsto_gibbsPartition_gaussianMisfitPotential (π₀ := π₀) σ hGn hG_lim hy
  have h_pt : ∀ θ, Tendsto (fun n ↦ g θ *
      |gibbsDensity π₀ (gaussianMisfitPotential σ (G_n n) (y_n n)) θ -
        gibbsDensity π₀ (gaussianMisfitPotential σ G y) θ|) atTop (𝓝 0) := fun θ ↦ by
    have hL_lim : Tendsto (fun n ↦ gaussianMisfitLikelihood σ (G_n n) (y_n n) θ) atTop
        (𝓝 (gaussianMisfitLikelihood σ G y θ)) :=
      Real.continuous_exp.continuousAt.tendsto.comp
        ((((((hy.sub (hG_lim θ)).norm).pow 2).neg).div_const (2 * σ ^ 2)))
    have hd_lim : Tendsto (fun n ↦ gibbsDensity π₀ (gaussianMisfitPotential σ (G_n n) (y_n n)) θ)
        atTop (𝓝 (gibbsDensity π₀ (gaussianMisfitPotential σ G y) θ)) := by
      simp_rw [gibbsDensity_apply, exp_neg_gaussianMisfitPotential]
      exact (hZ_lim.inv₀ (lt_of_lt_of_le ha_pos ha_Z).ne').mul hL_lim
    have hsub := ((hd_lim.sub
      (tendsto_const_nhds (x := gibbsDensity π₀ (gaussianMisfitPotential σ G y) θ))).norm).const_mul
      (g θ)
    simpa only [Real.norm_eq_abs, sub_self, abs_zero, mul_zero] using hsub
  have h0 : (0 : ℝ) = ∫ _ : E, (0 : ℝ) ∂π₀ := by simp
  rw [h0]
  refine tendsto_integral_of_dominated_convergence (fun θ ↦ (2 * a⁻¹) * g θ)
    (fun n ↦ hg_int.aestronglyMeasurable.mul
      (((measurable_gibbsDensity π₀
          (continuous_gaussianMisfitPotential σ (hGn n) (y_n n)).measurable).sub
        (measurable_gibbsDensity π₀
          (continuous_gaussianMisfitPotential σ hG y).measurable)).norm).aestronglyMeasurable)
    (hg_int.const_mul (2 * a⁻¹)) (fun n ↦ ae_of_all _ fun θ ↦ ?_) (ae_of_all _ h_pt)
  rw [Real.norm_of_nonneg (mul_nonneg (hg_nn θ) (abs_nonneg _))]
  obtain ⟨hdn_nn, hdn_le⟩ := gibbsDensity_nonneg_and_le_inv
    (gaussianMisfitPotential_nonneg σ (G_n n) (y_n n)) (lt_of_lt_of_le ha_pos (ha_Zn n)) θ
  obtain ⟨hd_nn, hd_le⟩ := gibbsDensity_nonneg_and_le_inv
    (gaussianMisfitPotential_nonneg σ G y) (lt_of_lt_of_le ha_pos ha_Z) θ
  have hdn_a : gibbsDensity π₀ (gaussianMisfitPotential σ (G_n n) (y_n n)) θ ≤ a⁻¹ :=
    hdn_le.trans (inv_anti₀ ha_pos (ha_Zn n))
  have hd_a : gibbsDensity π₀ (gaussianMisfitPotential σ G y) θ ≤ a⁻¹ :=
    hd_le.trans (inv_anti₀ ha_pos ha_Z)
  have habs : |gibbsDensity π₀ (gaussianMisfitPotential σ (G_n n) (y_n n)) θ -
      gibbsDensity π₀ (gaussianMisfitPotential σ G y) θ| ≤ 2 * a⁻¹ :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  calc g θ * |gibbsDensity π₀ (gaussianMisfitPotential σ (G_n n) (y_n n)) θ -
        gibbsDensity π₀ (gaussianMisfitPotential σ G y) θ|
      ≤ g θ * (2 * a⁻¹) := mul_le_mul_of_nonneg_left habs (hg_nn θ)
    _ = 2 * a⁻¹ * g θ := mul_comm _ _

/-- **Posterior expectation convergence for any prior-integrable Banach-valued observable**
(without Lipschitz continuity). -/
theorem tendsto_integral_gibbsPosterior_gaussianMisfitPotential_of_integrable
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {π₀ : Measure E} [IsProbabilityMeasure π₀] [π₀.IsOpenPosMeasure] {σ : ℝ} (hσ : σ ≠ 0)
    {G : E → F} {G_n : ℕ → E → F} (hG : Continuous G) (hGn : ∀ n, Continuous (G_n n))
    {y : F} {y_n : ℕ → F} (hG_lim : ∀ θ, Tendsto (fun n ↦ G_n n θ) atTop (𝓝 (G θ)))
    (hy : Tendsto y_n atTop (𝓝 y))
    (h_ball : ∃ r > 0, ∃ K : ℝ,
      (∀ θ ∈ Metric.ball (0 : E) r, ‖G θ‖ ≤ K) ∧
      ∀ n, ∀ θ ∈ Metric.ball (0 : E) r, ‖G_n n θ‖ ≤ K)
    {h : E → S} (hh : Integrable h π₀) :
    Tendsto (fun n ↦ ∫ θ, h θ ∂(gibbsPosterior π₀ (gaussianMisfitPotential σ (G_n n) (y_n n))))
      atTop (𝓝 (∫ θ, h θ ∂(gibbsPosterior π₀ (gaussianMisfitPotential σ G y)))) := by
  have hZ_pos := gibbsPartition_gaussianMisfitPotential_pos (π₀ := π₀) hσ hG y
  have hZn_pos : ∀ n, 0 < gibbsPartition π₀ (gaussianMisfitPotential σ (G_n n) (y_n n)) :=
    fun n ↦ gibbsPartition_gaussianMisfitPotential_pos (π₀ := π₀) hσ (hGn n) (y_n n)
  have hlim_zero := tendsto_integral_norm_mul_density_sub (π₀ := π₀) hσ hG hGn hG_lim hy h_ball
    (fun θ ↦ norm_nonneg (h θ)) hh.norm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim_zero
  rw [integral_gibbsPosterior_eq_integral_density_smul
      (continuous_gaussianMisfitPotential σ (hGn n) (y_n n)).measurable
      (gaussianMisfitPotential_nonneg _ _ _) (hZn_pos n),
    integral_gibbsPosterior_eq_integral_density_smul
      (continuous_gaussianMisfitPotential σ hG y).measurable
      (gaussianMisfitPotential_nonneg _ _ _) hZ_pos,
    ← integral_sub
      (integrable_gibbsDensity_smul
        (continuous_gaussianMisfitPotential σ (hGn n) (y_n n)).measurable
        (gaussianMisfitPotential_nonneg _ _ _) (hZn_pos n) hh)
      (integrable_gibbsDensity_smul
        (continuous_gaussianMisfitPotential σ hG y).measurable
        (gaussianMisfitPotential_nonneg _ _ _) hZ_pos hh)]
  calc ‖∫ θ, gibbsDensity π₀ (gaussianMisfitPotential σ (G_n n) (y_n n)) θ • h θ -
          gibbsDensity π₀ (gaussianMisfitPotential σ G y) θ • h θ ∂π₀‖
      ≤ ∫ θ, ‖gibbsDensity π₀ (gaussianMisfitPotential σ (G_n n) (y_n n)) θ • h θ -
          gibbsDensity π₀ (gaussianMisfitPotential σ G y) θ • h θ‖ ∂π₀ :=
        norm_integral_le_integral_norm _
    _ = ∫ θ, ‖h θ‖ * |gibbsDensity π₀ (gaussianMisfitPotential σ (G_n n) (y_n n)) θ -
          gibbsDensity π₀ (gaussianMisfitPotential σ G y) θ| ∂π₀ := by
        refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
        dsimp only; rw [← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]

/-- **Posterior expectation convergence for polynomially bounded measurable observables**
(without Lipschitz continuity). -/
theorem tendsto_integral_gibbsPosterior_gaussianMisfitPotential
    {π₀ : Measure E} [IsProbabilityMeasure π₀] [π₀.IsOpenPosMeasure] {σ : ℝ} (hσ : σ ≠ 0)
    {G : E → F} {G_n : ℕ → E → F} (hG : Continuous G) (hGn : ∀ n, Continuous (G_n n))
    {y : F} {y_n : ℕ → F} (hG_lim : ∀ θ, Tendsto (fun n ↦ G_n n θ) atTop (𝓝 (G θ)))
    (hy : Tendsto y_n atTop (𝓝 y))
    (h_ball : ∃ r > 0, ∃ K : ℝ,
      (∀ θ ∈ Metric.ball (0 : E) r, ‖G θ‖ ≤ K) ∧
      ∀ n, ∀ θ ∈ Metric.ball (0 : E) r, ‖G_n n θ‖ ≤ K)
    {h : E → ℝ} {c p : ℝ} (hp : 0 ≤ p)
    (hh_meas : Measurable h) (hh_bdd : ∀ θ, |h θ| ≤ c * (1 + ‖θ‖ ^ p))
    (h_mom : ∀ k : ℕ, Integrable (fun θ : E ↦ ‖θ‖ ^ k) π₀) :
    Tendsto (fun n ↦ ∫ θ, h θ ∂(gibbsPosterior π₀ (gaussianMisfitPotential σ (G_n n) (y_n n))))
      atTop (𝓝 (∫ θ, h θ ∂(gibbsPosterior π₀ (gaussianMisfitPotential σ G y)))) := by
  have hdom : Integrable (fun θ : E ↦ c * (1 + ‖θ‖ ^ p)) π₀ :=
    ((integrable_const (1 : ℝ)).add (integrable_rpow_norm_of_memLp_nat h_mom hp)).const_mul c
  have hh_int : Integrable h π₀ :=
    hdom.mono' hh_meas.aestronglyMeasurable
      (ae_of_all _ fun θ ↦ (Real.norm_eq_abs _).trans_le (hh_bdd θ))
  exact tendsto_integral_gibbsPosterior_gaussianMisfitPotential_of_integrable
    hσ hG hGn hG_lim hy h_ball hh_int

/-- **Weak convergence of posterior probability measures without Lipschitz continuity**: under
pointwise convergence `G_n → G`, `y_n → y`, and uniform local ball bound `(A2)`, the sequence of
posterior probability measures converges weakly in `ProbabilityMeasure E`. -/
theorem tendsto_probabilityMeasure_gibbsPosterior_gaussianMisfitPotential
    {π₀ : Measure E} [IsProbabilityMeasure π₀] [π₀.IsOpenPosMeasure] {σ : ℝ} (hσ : σ ≠ 0)
    {G : E → F} {G_n : ℕ → E → F} (hG : Continuous G) (hGn : ∀ n, Continuous (G_n n))
    {y : F} {y_n : ℕ → F} (hG_lim : ∀ θ, Tendsto (fun n ↦ G_n n θ) atTop (𝓝 (G θ)))
    (hy : Tendsto y_n atTop (𝓝 y))
    (h_ball : ∃ r > 0, ∃ K : ℝ,
      (∀ θ ∈ Metric.ball (0 : E) r, ‖G θ‖ ≤ K) ∧
      ∀ n, ∀ θ ∈ Metric.ball (0 : E) r, ‖G_n n θ‖ ≤ K) :
    let μn : ℕ → ProbabilityMeasure E := fun n ↦
      ⟨gibbsPosterior π₀ (gaussianMisfitPotential σ (G_n n) (y_n n)),
        isProbabilityMeasure_gibbsPosterior_gaussianMisfitPotential σ (hGn n) (y_n n)⟩
    let μ : ProbabilityMeasure E :=
      ⟨gibbsPosterior π₀ (gaussianMisfitPotential σ G y),
        isProbabilityMeasure_gibbsPosterior_gaussianMisfitPotential σ hG y⟩
    Tendsto μn atTop (𝓝 μ) := by
  intro μn μ
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  exact fun f ↦ tendsto_integral_gibbsPosterior_gaussianMisfitPotential_of_integrable
    hσ hG hGn hG_lim hy h_ball (f.integrable π₀)

/-- **Norm convergence of Bochner posterior means without Lipschitz continuity**: assuming
`Integrable id π₀`, the posterior means converge in the strong norm topology of `E`. -/
theorem tendsto_integral_id_gibbsPosterior_gaussianMisfitPotential [NormedSpace ℝ E]
    {π₀ : Measure E} [IsProbabilityMeasure π₀] [π₀.IsOpenPosMeasure] {σ : ℝ} (hσ : σ ≠ 0)
    {G : E → F} {G_n : ℕ → E → F} (hG : Continuous G) (hGn : ∀ n, Continuous (G_n n))
    {y : F} {y_n : ℕ → F} (hG_lim : ∀ θ, Tendsto (fun n ↦ G_n n θ) atTop (𝓝 (G θ)))
    (hy : Tendsto y_n atTop (𝓝 y))
    (h_ball : ∃ r > 0, ∃ K : ℝ,
      (∀ θ ∈ Metric.ball (0 : E) r, ‖G θ‖ ≤ K) ∧
      ∀ n, ∀ θ ∈ Metric.ball (0 : E) r, ‖G_n n θ‖ ≤ K)
    (h1 : Integrable id π₀) :
    Tendsto (fun n ↦ (gibbsPosterior π₀ (gaussianMisfitPotential σ (G_n n) (y_n n)))[id])
      atTop (𝓝 ((gibbsPosterior π₀ (gaussianMisfitPotential σ G y))[id])) :=
  tendsto_integral_gibbsPosterior_gaussianMisfitPotential_of_integrable
    hσ hG hGn hG_lim hy h_ball h1

private lemma covarianceBilinDual_eq_integral_mul_sub [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ) (L₁ L₂ : StrongDual ℝ E) :
    covarianceBilinDual μ L₁ L₂ = (∫ θ, L₁ θ * L₂ θ ∂μ) - L₁ (μ[id]) * L₂ (μ[id]) := by
  rw [covarianceBilinDual_apply hμ2]
  have hL₁_int : Integrable (fun θ ↦ L₁ θ) μ := L₁.integrable_comp (hμ2.integrable one_le_two)
  have hL₂_int : Integrable (fun θ ↦ L₂ θ) μ := L₂.integrable_comp (hμ2.integrable one_le_two)
  have hL₁L₂_int : Integrable (fun θ ↦ L₁ θ * L₂ θ) μ :=
    (L₁.comp_memLp' hμ2).integrable_mul (L₂.comp_memLp' hμ2)
  have h1_int : Integrable (fun θ ↦ L₁ θ * L₂ θ - L₁ θ * μ[L₂]) μ :=
    hL₁L₂_int.sub (hL₁_int.mul_const (μ[L₂]))
  have h2_int : Integrable (fun θ ↦ μ[L₁] * L₂ θ - μ[L₁] * μ[L₂]) μ :=
    (hL₂_int.const_mul (μ[L₁])).sub (integrable_const (μ[L₁] * μ[L₂]))
  have hrew : (∫ θ, (L₁ θ - μ[L₁]) * (L₂ θ - μ[L₂]) ∂μ) =
      ∫ θ, ((L₁ θ * L₂ θ - L₁ θ * μ[L₂]) - (μ[L₁] * L₂ θ - μ[L₁] * μ[L₂])) ∂μ :=
    integral_congr_ae (ae_of_all _ fun θ ↦ by dsimp only; ring)
  rw [hrew, integral_sub h1_int h2_int,
    integral_sub hL₁L₂_int (hL₁_int.mul_const _),
    integral_sub (hL₂_int.const_mul _) (integrable_const _),
    integral_mul_const, integral_const_mul, integral_const,
    L₁.integral_comp_id_comm (hμ2.integrable one_le_two),
    L₂.integral_comp_id_comm (hμ2.integrable one_le_two)]
  simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, id_eq]
  ring

/-- **Operator-norm convergence of centered dual covariance bilinear forms on a Banach space**:
assuming `MemLp id 2 π₀`, `‖covarianceBilinDual π_n^{y_n} - covarianceBilinDual π^y‖ → 0`. -/
theorem tendsto_covarianceBilinDual_gibbsPosterior_gaussianMisfitPotential
    [NormedSpace ℝ E] [CompleteSpace E]
    {π₀ : Measure E} [IsProbabilityMeasure π₀] [π₀.IsOpenPosMeasure] {σ : ℝ} (hσ : σ ≠ 0)
    {G : E → F} {G_n : ℕ → E → F} (hG : Continuous G) (hGn : ∀ n, Continuous (G_n n))
    {y : F} {y_n : ℕ → F} (hG_lim : ∀ θ, Tendsto (fun n ↦ G_n n θ) atTop (𝓝 (G θ)))
    (hy : Tendsto y_n atTop (𝓝 y))
    (h_ball : ∃ r > 0, ∃ K : ℝ,
      (∀ θ ∈ Metric.ball (0 : E) r, ‖G θ‖ ≤ K) ∧
      ∀ n, ∀ θ ∈ Metric.ball (0 : E) r, ‖G_n n θ‖ ≤ K)
    (h2 : MemLp id 2 π₀) :
    Tendsto
      (fun n ↦ covarianceBilinDual (gibbsPosterior π₀ (gaussianMisfitPotential σ (G_n n) (y_n n))))
      atTop (𝓝 (covarianceBilinDual (gibbsPosterior π₀ (gaussianMisfitPotential σ G y)))) := by
  let πy := gibbsPosterior π₀ (gaussianMisfitPotential σ G y)
  let πn : ℕ → Measure E := fun n ↦ gibbsPosterior π₀ (gaussianMisfitPotential σ (G_n n) (y_n n))
  have : IsProbabilityMeasure πy :=
    isProbabilityMeasure_gibbsPosterior_gaussianMisfitPotential σ hG y
  have : ∀ n, IsProbabilityMeasure (πn n) := fun n ↦
    isProbabilityMeasure_gibbsPosterior_gaussianMisfitPotential σ (hGn n) (y_n n)
  have h2_πy : MemLp id 2 πy := memLp_two_id_gibbsPosterior_gaussianMisfitPotential hσ hG y h2
  have h2_πn : ∀ n, MemLp id 2 (πn n) := fun n ↦
    memLp_two_id_gibbsPosterior_gaussianMisfitPotential hσ (hGn n) (y_n n) h2
  have hZ_pos := gibbsPartition_gaussianMisfitPotential_pos (π₀ := π₀) hσ hG y
  have hZn_pos : ∀ n, 0 < gibbsPartition π₀ (gaussianMisfitPotential σ (G_n n) (y_n n)) :=
    fun n ↦ gibbsPartition_gaussianMisfitPotential_pos (π₀ := π₀) hσ (hGn n) (y_n n)
  have hnorm2_int : Integrable (fun θ : E ↦ ‖θ‖ ^ 2) π₀ := h2.integrable_norm_pow two_ne_zero
  have hm_lim : Tendsto (fun n ↦ (πn n)[id]) atTop (𝓝 (πy[id])) :=
    tendsto_integral_id_gibbsPosterior_gaussianMisfitPotential
      hσ hG hGn hG_lim hy h_ball (h2.integrable one_le_two)
  have hI_lim : Tendsto (fun n ↦ ∫ θ, ‖θ‖ ^ 2 *
      |gibbsDensity π₀ (gaussianMisfitPotential σ (G_n n) (y_n n)) θ -
        gibbsDensity π₀ (gaussianMisfitPotential σ G y) θ| ∂π₀) atTop (𝓝 0) :=
    tendsto_integral_norm_mul_density_sub hσ hG hGn hG_lim hy h_ball
      (fun _ ↦ sq_nonneg _) hnorm2_int
  have hB_lim : Tendsto (fun n ↦
      (∫ θ, ‖θ‖ ^ 2 *
        |gibbsDensity π₀ (gaussianMisfitPotential σ (G_n n) (y_n n)) θ -
          gibbsDensity π₀ (gaussianMisfitPotential σ G y) θ| ∂π₀) +
      ‖(πn n)[id] - πy[id]‖ * (‖(πn n)[id]‖ + ‖πy[id]‖)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ ‖(πn n)[id] - πy[id]‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hm_lim
    have h2' : Tendsto (fun n ↦ ‖(πn n)[id]‖ + ‖πy[id]‖) atTop (𝓝 (‖πy[id]‖ + ‖πy[id]‖)) :=
      hm_lim.norm.add tendsto_const_nhds
    simpa only [zero_mul, add_zero] using hI_lim.add (h1.mul h2')
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hB_lim
  refine ContinuousLinearMap.opNorm_le_bound₂ _
    (add_nonneg (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (abs_nonneg _))
      (mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))))
    fun L₁ L₂ ↦ ?_
  rw [sub_apply, sub_apply, Real.norm_eq_abs,
    covarianceBilinDual_eq_integral_mul_sub (πn n) (h2_πn n),
    covarianceBilinDual_eq_integral_mul_sub πy h2_πy]
  set mn : E := (πn n)[id]
  set m : E := πy[id]
  have hsplit : ((∫ θ, L₁ θ * L₂ θ ∂πn n) - L₁ mn * L₂ mn) -
      ((∫ θ, L₁ θ * L₂ θ ∂πy) - L₁ m * L₂ m) =
      ((∫ θ, L₁ θ * L₂ θ ∂πn n) - (∫ θ, L₁ θ * L₂ θ ∂πy)) -
      (L₁ (mn - m) * L₂ mn + L₁ m * L₂ (mn - m)) := by
    rw [map_sub, map_sub]; ring
  rw [hsplit]
  have hL₁L₂_π₀ : Integrable (fun θ ↦ L₁ θ * L₂ θ) π₀ :=
    (L₁.comp_memLp' h2).integrable_mul (L₂.comp_memLp' h2)
  have hterm1_le : |(∫ θ, L₁ θ * L₂ θ ∂πn n) - (∫ θ, L₁ θ * L₂ θ ∂πy)| ≤
      (∫ θ, ‖θ‖ ^ 2 *
        |gibbsDensity π₀ (gaussianMisfitPotential σ (G_n n) (y_n n)) θ -
          gibbsDensity π₀ (gaussianMisfitPotential σ G y) θ| ∂π₀) * ‖L₁‖ * ‖L₂‖ := by
    rw [integral_gibbsPosterior_eq_integral_density_smul
        (continuous_gaussianMisfitPotential σ (hGn n) (y_n n)).measurable
        (gaussianMisfitPotential_nonneg _ _ _) (hZn_pos n),
      integral_gibbsPosterior_eq_integral_density_smul
        (continuous_gaussianMisfitPotential σ hG y).measurable
        (gaussianMisfitPotential_nonneg _ _ _) hZ_pos]
    have hi_n := integrable_gibbsDensity_smul
      (continuous_gaussianMisfitPotential σ (hGn n) (y_n n)).measurable
      (gaussianMisfitPotential_nonneg _ _ _) (hZn_pos n) hL₁L₂_π₀
    have hi_y := integrable_gibbsDensity_smul
      (continuous_gaussianMisfitPotential σ hG y).measurable
      (gaussianMisfitPotential_nonneg _ _ _) hZ_pos hL₁L₂_π₀
    rw [← integral_sub hi_n hi_y]
    have hd_meas : Measurable (fun θ ↦
        |gibbsDensity π₀ (gaussianMisfitPotential σ (G_n n) (y_n n)) θ -
          gibbsDensity π₀ (gaussianMisfitPotential σ G y) θ|) :=
      ((measurable_gibbsDensity π₀
          (continuous_gaussianMisfitPotential σ (hGn n) (y_n n)).measurable).sub
        (measurable_gibbsDensity π₀
          (continuous_gaussianMisfitPotential σ hG y).measurable)).norm
    have hdom_int : Integrable (fun θ ↦ ‖θ‖ ^ 2 *
        |gibbsDensity π₀ (gaussianMisfitPotential σ (G_n n) (y_n n)) θ -
          gibbsDensity π₀ (gaussianMisfitPotential σ G y) θ|) π₀ := by
      refine (hnorm2_int.const_mul
        ((gibbsPartition π₀ (gaussianMisfitPotential σ (G_n n) (y_n n)))⁻¹ +
          (gibbsPartition π₀ (gaussianMisfitPotential σ G y))⁻¹)).mono'
        (hnorm2_int.aestronglyMeasurable.mul hd_meas.aestronglyMeasurable) ?_
      filter_upwards with θ
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _)), mul_comm]
      obtain ⟨h1nn, h1le⟩ := gibbsDensity_nonneg_and_le_inv
        (gaussianMisfitPotential_nonneg σ (G_n n) (y_n n)) (hZn_pos n) θ
      obtain ⟨h2nn, h2le⟩ := gibbsDensity_nonneg_and_le_inv
        (gaussianMisfitPotential_nonneg σ G y) hZ_pos θ
      exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (sq_nonneg _)
    calc |∫ θ, gibbsDensity π₀ (gaussianMisfitPotential σ (G_n n) (y_n n)) θ • (L₁ θ * L₂ θ) -
            gibbsDensity π₀ (gaussianMisfitPotential σ G y) θ • (L₁ θ * L₂ θ) ∂π₀|
        ≤ ∫ θ, |gibbsDensity π₀ (gaussianMisfitPotential σ (G_n n) (y_n n)) θ • (L₁ θ * L₂ θ) -
            gibbsDensity π₀ (gaussianMisfitPotential σ G y) θ • (L₁ θ * L₂ θ)| ∂π₀ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ θ, (‖θ‖ ^ 2 *
            |gibbsDensity π₀ (gaussianMisfitPotential σ (G_n n) (y_n n)) θ -
              gibbsDensity π₀ (gaussianMisfitPotential σ G y) θ|) * (‖L₁‖ * ‖L₂‖) ∂π₀ := by
          refine integral_mono (hi_n.sub hi_y).abs (hdom_int.mul_const _) fun θ ↦ ?_
          dsimp only [smul_eq_mul]
          rw [← sub_mul, abs_mul, abs_mul]
          have hL1 : |L₁ θ| ≤ ‖L₁‖ * ‖θ‖ := by simpa [Real.norm_eq_abs] using L₁.le_opNorm θ
          have hL2 : |L₂ θ| ≤ ‖L₂‖ * ‖θ‖ := by simpa [Real.norm_eq_abs] using L₂.le_opNorm θ
          have hprod : |L₁ θ| * |L₂ θ| ≤ ‖θ‖ ^ 2 * (‖L₁‖ * ‖L₂‖) :=
            (mul_le_mul hL1 hL2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
          exact (mul_le_mul_of_nonneg_left hprod (abs_nonneg _)).trans_eq (by ring)
      _ = (∫ θ, ‖θ‖ ^ 2 *
            |gibbsDensity π₀ (gaussianMisfitPotential σ (G_n n) (y_n n)) θ -
              gibbsDensity π₀ (gaussianMisfitPotential σ G y) θ| ∂π₀) * ‖L₁‖ * ‖L₂‖ := by
          rw [integral_mul_const, mul_assoc]
  have hterm2_le : |L₁ (mn - m) * L₂ mn + L₁ m * L₂ (mn - m)| ≤
      (‖mn - m‖ * (‖mn‖ + ‖m‖)) * ‖L₁‖ * ‖L₂‖ := by
    have h1 : |L₁ (mn - m)| * |L₂ mn| ≤ (‖L₁‖ * ‖mn - m‖) * (‖L₂‖ * ‖mn‖) :=
      mul_le_mul (by simpa [Real.norm_eq_abs] using L₁.le_opNorm (mn - m))
        (by simpa [Real.norm_eq_abs] using L₂.le_opNorm mn) (abs_nonneg _) (by positivity)
    have h2' : |L₁ m| * |L₂ (mn - m)| ≤ (‖L₁‖ * ‖m‖) * (‖L₂‖ * ‖mn - m‖) :=
      mul_le_mul (by simpa [Real.norm_eq_abs] using L₁.le_opNorm m)
        (by simpa [Real.norm_eq_abs] using L₂.le_opNorm (mn - m)) (abs_nonneg _) (by positivity)
    have habs_sum : |L₁ (mn - m) * L₂ mn + L₁ m * L₂ (mn - m)| ≤
        |L₁ (mn - m)| * |L₂ mn| + |L₁ m| * |L₂ (mn - m)| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
    exact (habs_sum.trans (add_le_add h1 h2')).trans_eq (by ring)
  exact (abs_sub _ _).trans ((add_le_add hterm1_le hterm2_le).trans_eq (by ring))

/-- **Operator-norm convergence of centered covariance bilinear forms on a real Hilbert space**:
assuming `MemLp id 2 π₀`, `‖covarianceBilin π_n^{y_n} - covarianceBilin π^y‖ → 0`. -/
theorem tendsto_covarianceBilin_gibbsPosterior_gaussianMisfitPotential
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {π₀ : Measure H} [IsProbabilityMeasure π₀] [π₀.IsOpenPosMeasure] {σ : ℝ} (hσ : σ ≠ 0)
    {G : H → F} {G_n : ℕ → H → F} (hG : Continuous G) (hGn : ∀ n, Continuous (G_n n))
    {y : F} {y_n : ℕ → F} (hG_lim : ∀ θ, Tendsto (fun n ↦ G_n n θ) atTop (𝓝 (G θ)))
    (hy : Tendsto y_n atTop (𝓝 y))
    (h_ball : ∃ r > 0, ∃ K : ℝ,
      (∀ θ ∈ Metric.ball (0 : H) r, ‖G θ‖ ≤ K) ∧
      ∀ n, ∀ θ ∈ Metric.ball (0 : H) r, ‖G_n n θ‖ ≤ K)
    (h2 : MemLp id 2 π₀) :
    Tendsto
      (fun n ↦ covarianceBilin (gibbsPosterior π₀ (gaussianMisfitPotential σ (G_n n) (y_n n))))
      atTop (𝓝 (covarianceBilin (gibbsPosterior π₀ (gaussianMisfitPotential σ G y)))) := by
  have hdual := tendsto_covarianceBilinDual_gibbsPosterior_gaussianMisfitPotential
    hσ hG hGn hG_lim hy h_ball h2
  rw [tendsto_iff_norm_sub_tendsto_zero] at hdual ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdual
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg _) fun u v ↦ ?_
  rw [sub_apply, sub_apply, covarianceBilin_eq_covarianceBilinDual,
    covarianceBilin_eq_covarianceBilinDual]
  have hle :=
    (covarianceBilinDual (gibbsPosterior π₀ (gaussianMisfitPotential σ (G_n n) (y_n n))) -
      covarianceBilinDual (gibbsPosterior π₀ (gaussianMisfitPotential σ G y))).le_opNorm₂
      (toDualMap ℝ H u) (toDualMap ℝ H v)
  simpa only [sub_apply, LinearIsometry.norm_map] using hle

/-- **Operator-norm convergence of Riesz-represented centered covariance operators on a real
Hilbert space**: assuming `MemLp id 2 π₀`,
`‖continuousLinearMapOfBilin (covarianceBilin π_n^{y_n}) -
  continuousLinearMapOfBilin (covarianceBilin π^y)‖ → 0`. -/
theorem tendsto_continuousLinearMapOfBilin_gibbsPosterior_gaussianMisfitPotential
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {π₀ : Measure H} [IsProbabilityMeasure π₀] [π₀.IsOpenPosMeasure] {σ : ℝ} (hσ : σ ≠ 0)
    {G : H → F} {G_n : ℕ → H → F} (hG : Continuous G) (hGn : ∀ n, Continuous (G_n n))
    {y : F} {y_n : ℕ → F} (hG_lim : ∀ θ, Tendsto (fun n ↦ G_n n θ) atTop (𝓝 (G θ)))
    (hy : Tendsto y_n atTop (𝓝 y))
    (h_ball : ∃ r > 0, ∃ K : ℝ,
      (∀ θ ∈ Metric.ball (0 : H) r, ‖G θ‖ ≤ K) ∧
      ∀ n, ∀ θ ∈ Metric.ball (0 : H) r, ‖G_n n θ‖ ≤ K)
    (h2 : MemLp id 2 π₀) :
    Tendsto
      (fun n ↦ continuousLinearMapOfBilin
        (covarianceBilin (gibbsPosterior π₀ (gaussianMisfitPotential σ (G_n n) (y_n n)))))
      atTop
      (𝓝 (continuousLinearMapOfBilin
        (covarianceBilin (gibbsPosterior π₀ (gaussianMisfitPotential σ G y))))) := by
  have hbilin := tendsto_covarianceBilin_gibbsPosterior_gaussianMisfitPotential
    hσ hG hGn hG_lim hy h_ball h2
  rw [tendsto_iff_norm_sub_tendsto_zero] at hbilin ⊢
  refine hbilin.congr fun n ↦ ?_
  have hcomp :
      continuousLinearMapOfBilin
          (covarianceBilin (gibbsPosterior π₀ (gaussianMisfitPotential σ (G_n n) (y_n n)))) -
        continuousLinearMapOfBilin
          (covarianceBilin (gibbsPosterior π₀ (gaussianMisfitPotential σ G y))) =
      (toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (covarianceBilin (gibbsPosterior π₀ (gaussianMisfitPotential σ (G_n n) (y_n n))) -
          covarianceBilin (gibbsPosterior π₀ (gaussianMisfitPotential σ G y))) := by
    ext x; simp [continuousLinearMapOfBilin]
  rw [hcomp]
  exact ((toDual ℝ H).symm.toLinearIsometry.norm_toContinuousLinearMap_comp).symm

end NonLipschitzStability

/-! ### Polynomial-growth quantitative convergence rates -/

section PolynomialConvergenceRates

variable {E F : Type*} [NormedAddCommGroup E] [SeminormedAddCommGroup F]

private lemma abs_gaussianMisfitLikelihood_sub_le_of_polyGrow
    {σ : ℝ} (hσ : σ ≠ 0) {G G' : E → F} {y y' : F} {M C q ψn : ℝ}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hψn : 0 ≤ ψn) (hy : ‖y‖ ≤ M) (hy' : ‖y'‖ ≤ M)
    (hG : ∀ θ, ‖G θ‖ ≤ C * (1 + ‖θ‖ ^ q)) (hG' : ∀ θ, ‖G' θ‖ ≤ C * (1 + ‖θ‖ ^ q))
    (herr : ∀ θ, ‖G' θ - G θ‖ ≤ C * ψn * ‖θ‖ ^ q) (θ : E) :
    |gaussianMisfitLikelihood σ G' y' θ - gaussianMisfitLikelihood σ G y θ| ≤
      ((2 * M + 2 * C) * max 1 C / (2 * σ ^ 2)) *
        ((1 + ‖θ‖ ^ q) * (1 + ‖θ‖ ^ q)) * (‖y - y'‖ + ψn) := by
  rw [← exp_neg_gaussianMisfitPotential, ← exp_neg_gaussianMisfitPotential]
  refine (abs_exp_neg_sub_exp_neg_le_abs
    (gaussianMisfitPotential_nonneg _ _ _ _) (gaussianMisfitPotential_nonneg _ _ _ _)).trans ?_
  rw [gaussianMisfitPotential_apply, gaussianMisfitPotential_apply, ← sub_div, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * σ ^ 2),
    show |‖y' - G' θ‖ ^ 2 - ‖y - G θ‖ ^ 2| =
      (‖y' - G' θ‖ + ‖y - G θ‖) * |‖y' - G' θ‖ - ‖y - G θ‖| by
      rw [← abs_of_nonneg (add_nonneg (norm_nonneg (y' - G' θ)) (norm_nonneg (y - G θ))),
        ← abs_mul]; congr 1; ring]
  have h1le : (1 : ℝ) ≤ 1 + ‖θ‖ ^ q := by linarith [Real.rpow_nonneg (norm_nonneg θ) q]
  have hsum_le : ‖y' - G' θ‖ + ‖y - G θ‖ ≤ (2 * M + 2 * C) * (1 + ‖θ‖ ^ q) := by
    have h1 := (norm_sub_le y' (G' θ)).trans (add_le_add hy' (hG' θ))
    have h2 := (norm_sub_le y (G θ)).trans (add_le_add hy (hG θ))
    nlinarith
  have hdiff_le : |‖y' - G' θ‖ - ‖y - G θ‖| ≤
      max 1 C * (1 + ‖θ‖ ^ q) * (‖y - y'‖ + ψn) := by
    have htri : |‖y' - G' θ‖ - ‖y - G θ‖| ≤ ‖y - y'‖ + ‖G' θ - G θ‖ :=
      (abs_norm_sub_norm_le _ _).trans
        ((by rw [show (y' - G' θ) - (y - G θ) = -(y - y') - (G' θ - G θ) by abel] :
          ‖(y' - G' θ) - (y - G θ)‖ = ‖-(y - y') - (G' θ - G θ)‖).trans_le
          ((norm_sub_le _ _).trans_eq (by rw [norm_neg])))
    have hpart1 : ‖y - y'‖ ≤ max 1 C * (1 + ‖θ‖ ^ q) * ‖y - y'‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (by nlinarith [le_max_left (1 : ℝ) C])
    have hpart2 : ‖G' θ - G θ‖ ≤ max 1 C * (1 + ‖θ‖ ^ q) * ψn :=
      (herr θ).trans ((by ring : C * ψn * ‖θ‖ ^ q = (C * ‖θ‖ ^ q) * ψn).trans_le
        (mul_le_mul_of_nonneg_right
          (mul_le_mul (le_max_right 1 C) (by linarith)
            (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)) hψn))
    linarith
  have hprod := mul_le_mul hsum_le hdiff_le (abs_nonneg _) (by positivity)
  exact (div_le_div_of_nonneg_right hprod (by positivity)).trans_eq (by ring)

variable [MeasurableSpace E] [BorelSpace E]

/-- **Quantitative convergence rate under polynomial growth (without Lipschitz continuity)**:
under a probability prior `π₀` with finite polynomial moments and full open support, continuous
forward maps `G, G_n` satisfying polynomial growth `‖G θ‖ ≤ C * (1 + ‖θ‖ ^ q)`,
`‖G_n n θ‖ ≤ C * (1 + ‖θ‖ ^ q)` and approximation error `‖G_n n θ - G θ‖ ≤ C * ψ n * ‖θ‖ ^ q`,
convergent data `y_n → y`, and a polynomially bounded Borel observable
`|h θ| ≤ c * (1 + ‖θ‖ ^ p)`, there exists `C'' > 0` such that
`|∫ h ∂π_n^{y_n} - ∫ h ∂π^y| ≤ C'' * (‖y - y_n‖ + ψ n)` for all `n`. -/
theorem exists_polyRate_integral_gibbsPosterior_gaussianMisfitPotential
    {π₀ : Measure E} [IsProbabilityMeasure π₀] [π₀.IsOpenPosMeasure] {σ : ℝ} (hσ : σ ≠ 0)
    {G : E → F} {G_n : ℕ → E → F} (hG : Continuous G) (hGn : ∀ n, Continuous (G_n n))
    {y : F} {y_n : ℕ → F} (hy : Tendsto y_n atTop (𝓝 y))
    {C q : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q) {ψ : ℕ → ℝ} (hψ : ∀ n, 0 ≤ ψ n)
    (hG_grow : ∀ θ, ‖G θ‖ ≤ C * (1 + ‖θ‖ ^ q))
    (hGn_grow : ∀ n θ, ‖G_n n θ‖ ≤ C * (1 + ‖θ‖ ^ q))
    (h_err : ∀ n θ, ‖G_n n θ - G θ‖ ≤ C * ψ n * ‖θ‖ ^ q)
    {h : E → ℝ} {c p : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hh_meas : Measurable h) (hh_bdd : ∀ θ, |h θ| ≤ c * (1 + ‖θ‖ ^ p))
    (h_mom : ∀ k : ℕ, Integrable (fun θ : E ↦ ‖θ‖ ^ k) π₀) :
    ∃ C'' > 0, ∀ n,
      |∫ θ, h θ ∂(gibbsPosterior π₀ (gaussianMisfitPotential σ (G_n n) (y_n n))) -
        ∫ θ, h θ ∂(gibbsPosterior π₀ (gaussianMisfitPotential σ G y))| ≤
        C'' * (‖y - y_n n‖ + ψ n) := by
  have h_ball : ∃ r > 0, ∃ K : ℝ,
      (∀ θ ∈ Metric.ball (0 : E) r, ‖G θ‖ ≤ K) ∧
      ∀ n, ∀ θ ∈ Metric.ball (0 : E) r, ‖G_n n θ‖ ≤ K := by
    refine ⟨1, zero_lt_one, 2 * C, fun θ hθ ↦ ?_, fun n θ hθ ↦ ?_⟩
    · have hlt : ‖θ‖ ≤ 1 := by simpa [dist_zero_right] using (Metric.mem_ball.mp hθ).le
      nlinarith [hG_grow θ, Real.rpow_le_one (norm_nonneg θ) hlt hq]
    · have hlt : ‖θ‖ ≤ 1 := by simpa [dist_zero_right] using (Metric.mem_ball.mp hθ).le
      nlinarith [hGn_grow n θ, Real.rpow_le_one (norm_nonneg θ) hlt hq]
  obtain ⟨a, ha_pos, ha_Z, ha_Zn⟩ :=
    exists_pos_le_gibbsPartition_gaussianMisfitPotential (π₀ := π₀) hσ hG hGn hy h_ball
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto y_n hy).subset_closedBall (0 : F)
  have hy_n_le : ∀ n, ‖y_n n‖ ≤ R := fun n ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR (Set.mem_range_self n)
  let M : ℝ := max ‖y‖ R
  have hM_nn : 0 ≤ M := (norm_nonneg y).trans (le_max_left _ _)
  let K₁ : ℝ := (2 * M + 2 * C) * max 1 C / (2 * σ ^ 2)
  have hK₁_nn : 0 ≤ K₁ := by positivity
  let W : E → ℝ := fun θ ↦ (1 + ‖θ‖ ^ q) * (1 + ‖θ‖ ^ q)
  have hW_nn : ∀ θ, 0 ≤ W θ := fun θ ↦ by dsimp [W]; positivity
  have hW_int : Integrable W π₀ := by
    have heq : W = fun θ ↦ 1 + 2 * ‖θ‖ ^ q + ‖θ‖ ^ (q + q) := by
      ext θ; dsimp [W]; rw [rpow_add_nonneg (norm_nonneg θ) hq hq]; ring
    rw [heq]
    exact ((integrable_const 1).add
      ((integrable_rpow_norm_of_memLp_nat h_mom hq).const_mul 2)).add
      (integrable_rpow_norm_of_memLp_nat h_mom (add_nonneg hq hq))
  have hH_int : Integrable (fun θ ↦ c * (1 + ‖θ‖ ^ p)) π₀ :=
    ((integrable_const 1).add (integrable_rpow_norm_of_memLp_nat h_mom hp)).const_mul c
  have hHW_int : Integrable (fun θ ↦ (c * (1 + ‖θ‖ ^ p)) * W θ) π₀ := by
    have heq : (fun θ : E ↦ (c * (1 + ‖θ‖ ^ p)) * W θ) = fun θ ↦
        c * ((1 + 2 * ‖θ‖ ^ q + ‖θ‖ ^ (q + q)) +
          (‖θ‖ ^ p + 2 * ‖θ‖ ^ (p + q) + ‖θ‖ ^ (p + (q + q)))) := by
      ext θ; dsimp [W]
      rw [rpow_add_nonneg (norm_nonneg θ) hq hq, rpow_add_nonneg (norm_nonneg θ) hp hq,
        rpow_add_nonneg (norm_nonneg θ) hp (add_nonneg hq hq),
        rpow_add_nonneg (norm_nonneg θ) hq hq]; ring
    rw [heq]
    exact ((((integrable_const 1).add
          ((integrable_rpow_norm_of_memLp_nat h_mom hq).const_mul 2)).add
        (integrable_rpow_norm_of_memLp_nat h_mom (add_nonneg hq hq))).add
      (((integrable_rpow_norm_of_memLp_nat h_mom hp).add
        ((integrable_rpow_norm_of_memLp_nat h_mom (add_nonneg hp hq)).const_mul 2)).add
        (integrable_rpow_norm_of_memLp_nat h_mom (add_nonneg hp (add_nonneg hq hq))))).const_mul c
  have hL_diff : ∀ n θ,
      |gaussianMisfitLikelihood σ (G_n n) (y_n n) θ - gaussianMisfitLikelihood σ G y θ| ≤
        K₁ * W θ * (‖y - y_n n‖ + ψ n) := fun n θ ↦
    abs_gaussianMisfitLikelihood_sub_le_of_polyGrow hσ hM_nn hC (hψ n) (le_max_left _ _)
      ((hy_n_le n).trans (le_max_right _ _)) hG_grow (hGn_grow n) (h_err n) θ
  let I_W : ℝ := ∫ θ, W θ ∂π₀
  let I_H : ℝ := ∫ θ, c * (1 + ‖θ‖ ^ p) ∂π₀
  let I_HW : ℝ := ∫ θ, (c * (1 + ‖θ‖ ^ p)) * W θ ∂π₀
  have hI_W_nn : 0 ≤ I_W := integral_nonneg hW_nn
  have hI_H_nn : 0 ≤ I_H := integral_nonneg fun _ ↦
    mul_nonneg hc (add_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg _) _))
  have hI_HW_nn : 0 ≤ I_HW := integral_nonneg fun θ ↦
    mul_nonneg (mul_nonneg hc (add_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg _) _)))
      (hW_nn θ)
  let C'' : ℝ := a⁻¹ * K₁ * I_HW + a⁻¹ ^ 2 * K₁ * I_W * I_H + 1
  refine ⟨C'', by positivity, fun n ↦ ?_⟩
  have hZ_pos : 0 < gibbsPartition π₀ (gaussianMisfitPotential σ G y) := lt_of_lt_of_le ha_pos ha_Z
  have hZn_pos : 0 < gibbsPartition π₀ (gaussianMisfitPotential σ (G_n n) (y_n n)) :=
    lt_of_lt_of_le ha_pos (ha_Zn n)
  have hL_int := integrable_gaussianMisfitLikelihood (π₀ := π₀) σ hG y
  have hLn_int := integrable_gaussianMisfitLikelihood (π₀ := π₀) σ (hGn n) (y_n n)
  have hnonneg_eps : 0 ≤ ‖y - y_n n‖ + ψ n := add_nonneg (norm_nonneg _) (hψ n)
  have hZ_diff : |gibbsPartition π₀ (gaussianMisfitPotential σ (G_n n) (y_n n)) -
      gibbsPartition π₀ (gaussianMisfitPotential σ G y)| ≤ K₁ * I_W * (‖y - y_n n‖ + ψ n) := by
    rw [gibbsPartition_eq_integral, gibbsPartition_eq_integral]
    simp_rw [exp_neg_gaussianMisfitPotential]
    rw [← integral_sub hLn_int hL_int]
    exact abs_integral_le_integral_abs.trans
      ((integral_mono (hLn_int.sub hL_int).abs ((hW_int.const_mul K₁).mul_const _)
        (hL_diff n)).trans_eq (by rw [integral_mul_const, integral_const_mul]))
  have hLh_gen : ∀ {G' : E → F} (hG' : Continuous G') (y' : F),
      Integrable (fun θ ↦ gaussianMisfitLikelihood σ G' y' θ * h θ) π₀ := fun hG' y' ↦ by
    refine hH_int.mono'
      ((continuous_gaussianMisfitLikelihood σ hG' y').aestronglyMeasurable.mul
        hh_meas.aestronglyMeasurable) (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianMisfitLikelihood_pos _ _ _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (gaussianMisfitLikelihood_le_one _ _ _ _)).trans
      (hh_bdd θ)
  have hLh_int := hLh_gen hG y
  have hLnh_int := hLh_gen (hGn n) (y_n n)
  have hN_diff : |∫ θ, gaussianMisfitLikelihood σ (G_n n) (y_n n) θ * h θ ∂π₀ -
      ∫ θ, gaussianMisfitLikelihood σ G y θ * h θ ∂π₀| ≤ K₁ * I_HW * (‖y - y_n n‖ + ψ n) := by
    rw [← integral_sub hLnh_int hLh_int]
    refine abs_integral_le_integral_abs.trans
      ((integral_mono (hLnh_int.sub hLh_int).abs ((hHW_int.const_mul K₁).mul_const _) fun θ ↦ ?_
        ).trans_eq (by rw [integral_mul_const, integral_const_mul]))
    simp only [Pi.sub_apply, ← sub_mul, abs_mul]
    have hKW_nn : 0 ≤ K₁ * W θ * (‖y - y_n n‖ + ψ n) :=
      mul_nonneg (mul_nonneg hK₁_nn (hW_nn θ)) hnonneg_eps
    exact (mul_le_mul (hL_diff n θ) (hh_bdd θ) (abs_nonneg _) hKW_nn).trans_eq (by ring)
  have hN_bdd : |∫ θ, gaussianMisfitLikelihood σ G y θ * h θ ∂π₀| ≤ I_H :=
    abs_integral_le_integral_abs.trans (integral_mono hLh_int.abs hH_int fun θ ↦ by
      dsimp only; rw [abs_mul, abs_of_pos (gaussianMisfitLikelihood_pos _ _ _ _)]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (gaussianMisfitLikelihood_le_one _ _ _ _)).trans (hh_bdd θ))
  have hpost_eq : ∀ {G' : E → F} {y' : F} (hG' : Continuous G'),
      0 < gibbsPartition π₀ (gaussianMisfitPotential σ G' y') →
      ∫ θ, h θ ∂(gibbsPosterior π₀ (gaussianMisfitPotential σ G' y')) =
        (gibbsPartition π₀ (gaussianMisfitPotential σ G' y'))⁻¹ *
          ∫ θ, gaussianMisfitLikelihood σ G' y' θ * h θ ∂π₀ := fun hG' hZ' ↦ by
    rw [integral_gibbsPosterior_eq_integral_density_smul
      (continuous_gaussianMisfitPotential σ hG' _).measurable
      (gaussianMisfitPotential_nonneg _ _ _) hZ']
    simp_rw [smul_eq_mul, gibbsDensity_apply, exp_neg_gaussianMisfitPotential, mul_assoc]
    rw [integral_const_mul]
  rw [hpost_eq (hGn n) hZn_pos, hpost_eq hG hZ_pos]
  set Zn := gibbsPartition π₀ (gaussianMisfitPotential σ (G_n n) (y_n n))
  set Z := gibbsPartition π₀ (gaussianMisfitPotential σ G y)
  set Nn := ∫ θ, gaussianMisfitLikelihood σ (G_n n) (y_n n) θ * h θ ∂π₀
  set N := ∫ θ, gaussianMisfitLikelihood σ G y θ * h θ ∂π₀
  rw [show Zn⁻¹ * Nn - Z⁻¹ * N = Zn⁻¹ * (Nn - N) + (Zn⁻¹ - Z⁻¹) * N by ring]
  have hinv_diff : |Zn⁻¹ - Z⁻¹| ≤ a⁻¹ ^ 2 * |Zn - Z| := by
    rw [show Zn⁻¹ - Z⁻¹ = (Z - Zn) / (Zn * Z) by field_simp [hZn_pos.ne', hZ_pos.ne'],
      abs_div, abs_sub_comm Z Zn, abs_of_pos (mul_pos hZn_pos hZ_pos), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [inv_pow, sq]
    exact inv_anti₀ (mul_pos ha_pos ha_pos) (mul_le_mul (ha_Zn n) ha_Z ha_pos.le hZn_pos.le)
  have hterm1 : |Zn⁻¹ * (Nn - N)| ≤ a⁻¹ * (K₁ * I_HW * (‖y - y_n n‖ + ψ n)) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hZn_pos)]
    exact mul_le_mul (inv_anti₀ ha_pos (ha_Zn n)) hN_diff (abs_nonneg _) (inv_nonneg.mpr ha_pos.le)
  have hZ_diff_a : |Zn⁻¹ - Z⁻¹| ≤ a⁻¹ ^ 2 * (K₁ * I_W * (‖y - y_n n‖ + ψ n)) :=
    hinv_diff.trans (mul_le_mul_of_nonneg_left hZ_diff (sq_nonneg _))
  have hterm2 : |(Zn⁻¹ - Z⁻¹) * N| ≤ a⁻¹ ^ 2 * (K₁ * I_W * (‖y - y_n n‖ + ψ n)) * I_H := by
    rw [abs_mul]
    exact mul_le_mul hZ_diff_a hN_bdd (abs_nonneg _)
      (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hK₁_nn hI_W_nn) hnonneg_eps))
  exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans (by dsimp [C'']; nlinarith))

end PolynomialConvergenceRates

/-! ### Non-vacuity and non-Lipschitz witness -/

section NonLipschitzWitness

/-- **Concrete nontrivial non-Lipschitz witness on `ℝ`**: with standard Gaussian prior
`π₀ = gaussianReal 0 1`, noise level `σ = 1`, forward map `G(θ) = √|θ|` (which is continuous and
sublinear, hence well-posed and polynomially bounded, but **not locally Lipschitz at `0`**), and
approximants `G_n(θ) = √(|θ| + 1 / (n + 1))` with `y_n = 1 / (n + 1) → 0`:
1. `G` fails every local Lipschitz condition at `0`;
2. `gibbsPosterior π₀ (gaussianMisfitPotential 1 G 0)` is a probability measure with strictly
   positive partition function `≤ 1`;
3. `π_n^{y_n}` has posterior means converging to the limiting mean and Riesz-represented posterior
   covariance operators converging in operator norm. -/
theorem exists_nonLipschitz_sqrt_abs_inverseProblem_witness :
    ∃ (G : ℝ → ℝ) (G_n : ℕ → ℝ → ℝ) (y_n : ℕ → ℝ),
      G = (fun θ ↦ √|θ|) ∧
      (∀ L : ℝ≥0, ∀ δ > 0, ∃ θ ∈ Metric.ball (0 : ℝ) δ, (L : ℝ) * |θ - 0| < |G θ - G 0|) ∧
      0 < gibbsPartition (gaussianReal 0 1) (gaussianMisfitPotential 1 G 0) ∧
      gibbsPartition (gaussianReal 0 1) (gaussianMisfitPotential 1 G 0) ≤ 1 ∧
      IsProbabilityMeasure (gibbsPosterior (gaussianReal 0 1) (gaussianMisfitPotential 1 G 0)) ∧
      Tendsto
        (fun n ↦
          (gibbsPosterior (gaussianReal 0 1) (gaussianMisfitPotential 1 (G_n n) (y_n n)))[id])
        atTop (𝓝 ((gibbsPosterior (gaussianReal 0 1) (gaussianMisfitPotential 1 G 0))[id])) ∧
      Tendsto
        (fun n ↦ continuousLinearMapOfBilin
          (covarianceBilin
            (gibbsPosterior (gaussianReal 0 1) (gaussianMisfitPotential 1 (G_n n) (y_n n)))))
        atTop
        (𝓝 (continuousLinearMapOfBilin
          (covarianceBilin
            (gibbsPosterior (gaussianReal 0 1) (gaussianMisfitPotential 1 G 0))))) := by
  let π₀ : Measure ℝ := gaussianReal 0 1
  let G : ℝ → ℝ := fun θ ↦ √|θ|
  let G_n : ℕ → ℝ → ℝ := fun n θ ↦ √(|θ| + 1 / ((n : ℝ) + 1))
  let y_n : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have : π₀.IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' (μ := 0) (v := 1) one_ne_zero).isOpenPosMeasure
  have hG_cont : Continuous G := by fun_prop
  have hGn_cont : ∀ n, Continuous (G_n n) := fun n ↦ by fun_prop
  have hy_lim : Tendsto y_n atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hG_lim : ∀ θ : ℝ, Tendsto (fun n ↦ G_n n θ) atTop (𝓝 (G θ)) := fun θ ↦ by
    have h1 : Tendsto (fun n : ℕ ↦ |θ| + 1 / ((n : ℝ) + 1)) atTop (𝓝 (|θ| + 0)) :=
      tendsto_const_nhds.add hy_lim
    rw [add_zero] at h1
    exact Real.continuous_sqrt.continuousAt.tendsto.comp h1
  have h_ball : ∃ r > 0, ∃ K : ℝ,
      (∀ θ ∈ Metric.ball (0 : ℝ) r, ‖G θ‖ ≤ K) ∧
      ∀ n, ∀ θ ∈ Metric.ball (0 : ℝ) r, ‖G_n n θ‖ ≤ K := by
    refine ⟨1, zero_lt_one, √2, fun θ hθ ↦ ?_, fun n θ hθ ↦ ?_⟩
    · have hθ1 : |θ| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hθ
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (by linarith)
    · have hθ1 : |θ| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hθ
      have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (by linarith)
  have hnot_lip : ∀ L : ℝ≥0, ∀ δ > 0,
      ∃ θ ∈ Metric.ball (0 : ℝ) δ, (L : ℝ) * |θ - 0| < |G θ - G 0| := by
    intro L δ hδ
    let θ : ℝ := min (δ / 2) (1 / (((L : ℝ) + 1) ^ 2))
    have hθ_pos : 0 < θ := lt_min (by positivity) (by positivity)
    refine ⟨θ, ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
      exact (min_le_left _ _).trans_lt (by linarith)
    · have hL1_pos : 0 < (L : ℝ) + 1 := by positivity
      have h1 : √θ ≤ 1 / ((L : ℝ) + 1) :=
        (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq
          (by rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hL1_pos.le])
      have hsqrt_lt : (L : ℝ) * √θ < 1 := by
        calc (L : ℝ) * √θ ≤ (L : ℝ) * (1 / ((L : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left h1 L.coe_nonneg
          _ = (L : ℝ) / ((L : ℝ) + 1) := mul_one_div _ _
          _ < 1 := (div_lt_one hL1_pos).mpr (lt_add_one _)
      simp only [G, sub_zero, abs_zero, Real.sqrt_zero, abs_of_pos hθ_pos,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      calc (L : ℝ) * θ = ((L : ℝ) * √θ) * √θ := by rw [mul_assoc, Real.mul_self_sqrt hθ_pos.le]
        _ < 1 * √θ := mul_lt_mul_of_pos_right hsqrt_lt (Real.sqrt_pos.mpr hθ_pos)
        _ = √θ := one_mul _
  exact ⟨G, G_n, y_n, rfl, hnot_lip,
    gibbsPartition_gaussianMisfitPotential_pos (π₀ := π₀) one_ne_zero hG_cont 0,
    gibbsPartition_gaussianMisfitPotential_le_one (π₀ := π₀) 1 hG_cont 0,
    isProbabilityMeasure_gibbsPosterior_gaussianMisfitPotential (π₀ := π₀) 1 hG_cont 0,
    tendsto_integral_id_gibbsPosterior_gaussianMisfitPotential
      (π₀ := π₀) one_ne_zero hG_cont hGn_cont hG_lim hy_lim h_ball IsGaussian.integrable_id,
    tendsto_continuousLinearMapOfBilin_gibbsPosterior_gaussianMisfitPotential
      (π₀ := π₀) one_ne_zero hG_cont hGn_cont hG_lim hy_lim h_ball IsGaussian.memLp_two_id⟩

end NonLipschitzWitness

end ProbabilityTheory
