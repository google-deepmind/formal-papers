/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Filtering.KalmanRecursion
public import TauCeti.Probability.Distributions.Gaussian.Density

import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Sum.Real

/-!
# Chapman–Kolmogorov Propagation, Block-Marginal Bayes Commutation, and Bayes–Kalman Exactness

Continuous-state Bayesian density filtering on Lebesgue and finite-dimensional Euclidean spaces:
1. **Chapman–Kolmogorov Lebesgue Density Propagation**: `chapmanKolmogorovDensity`,
   `additiveGaussianKernel` (`IsMarkovKernel`), exact `Measure.bind` / `withDensity` propagation,
   convolution factorization, and affine-Gaussian measure pushforward.
2. **Continuous Bayes Posterior Density and Block-Marginal Commutation**: `continuousBayesEvidence`,
   `continuousBayesPosterior`, unit-mass normalization, `IsProbabilityMeasure` and measurable-set
   Bayes identities, volume preservation of `EuclideanSpace.sumEquivProd`, `blockMarginalDensity₁`,
   and commutation of Bayes updating with block marginalization for first-block likelihoods.
3. **Exact Linear-Gaussian Bayes–Kalman Posterior Density Theorem**: `kalmanUpdatedMean`,
   Weinstein–Aronszajn determinant factorization, Mahalanobis completion of squares, exact
   pointwise Gaussian product identity `multivariateGaussianPDFReal_mul_linear`, closed-form
   Gaussian evidence and posterior densities, affine-Gaussian Chapman–Kolmogorov propagation,
   Loewner covariance reduction `posSemidef_sub_kalmanMeasUpdateCov`, and `Fin 2` benchmarks.

## Main declarations

- `PaperLib.ProbabilityTheory.chapmanKolmogorovDensity`,
  `PaperLib.ProbabilityTheory.additiveGaussianKernel`,
  `PaperLib.ProbabilityTheory.instIsMarkovKernelAdditiveGaussianKernel`,
  `PaperLib.ProbabilityTheory.withDensity_bind_additiveGaussianKernel`,
  `PaperLib.ProbabilityTheory.bind_additiveGaussianKernel_eq_withDensity`,
  `PaperLib.ProbabilityTheory.bind_additiveGaussianKernel_eq_map_conv`,
  `PaperLib.ProbabilityTheory.bind_additiveGaussianKernel_affine_multivariateGaussian`.
- `PaperLib.ProbabilityTheory.continuousBayesEvidence`,
  `PaperLib.ProbabilityTheory.continuousBayesPosterior`,
  `PaperLib.ProbabilityTheory.continuousBayesPosterior_nonneg`,
  `PaperLib.ProbabilityTheory.integral_continuousBayesPosterior_eq_one`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_withDensity_continuousBayesPosterior`,
  `PaperLib.ProbabilityTheory.setIntegral_mul_eq_continuousBayesEvidence_mul_posterior`,
  `PaperLib.ProbabilityTheory.measureReal_withDensity_continuousBayesPosterior`,
  `PaperLib.ProbabilityTheory.blockMarginalDensity₁`,
  `PaperLib.ProbabilityTheory.measurePreserving_sumEquivProd`,
  `PaperLib.ProbabilityTheory.measurePreserving_sumEquivProd_symm`,
  `PaperLib.ProbabilityTheory.map_fst_withDensity_eq_withDensity_blockMarginalDensity₁`,
  `PaperLib.ProbabilityTheory.continuousBayesEvidence_eq_blockMarginalDensity₁`,
  `PaperLib.ProbabilityTheory.blockMarginalDensity₁_continuousBayesPosterior`.
- `PaperLib.ProbabilityTheory.kalmanUpdatedMean`,
  `PaperLib.ProbabilityTheory.det_kalmanInnovCov_mul_det_kalmanMeasUpdateCov`,
  `PaperLib.ProbabilityTheory.kalman_mahalanobis_completion_of_squares`,
  `PaperLib.ProbabilityTheory.multivariateGaussianPDFReal_mul_linear`,
  `PaperLib.ProbabilityTheory.continuousBayesEvidence_multivariateGaussian_linear`,
  `PaperLib.ProbabilityTheory.continuousBayesPosterior_multivariateGaussian_linear`,
  `PaperLib.ProbabilityTheory.chapmanKolmogorovDensity_multivariateGaussian_affine`,
  `PaperLib.ProbabilityTheory.posSemidef_sub_kalmanMeasUpdateCov`,
  `PaperLib.ProbabilityTheory.exists_coupled_kalman_bayes_exactness_fin_two`,
  `PaperLib.ProbabilityTheory.exists_coupled_blockMarginal_commutation_fin_two`,
  `PaperLib.ProbabilityTheory.exists_not_posSemidef_sub_kalmanMeasUpdateCov_fin_two`,
  `PaperLib.ProbabilityTheory.exists_not_integral_continuousBayesPosterior_eq_one_fin_two`.

## References

- A. Bain and D. Crisan, *Fundamentals of Stochastic Filtering*, Springer, 2008.
  DOI: `10.1007/978-0-387-76896-0`.
- A. Doucet, S. Godsill, and C. Andrieu, "On sequential Monte Carlo sampling methods for Bayesian
  filtering", *Statistics and Computing* 10(3), 197–208, 2000. DOI: `10.1023/a:1008935410038`.
- M. S. Arulampalam, S. R. Maskell, N. Gordon, and T. C. Clapp, "A tutorial on particle filters for
  online nonlinear/non-Gaussian Bayesian tracking", *IEEE Transactions on Signal Processing* 50(2),
  174–188, 2002. DOI: `10.1109/78.978374`.
- A. S. Stordal, H. A. Karlsen, G. Nævdal, H. J. Skaug, and B. Vallès, "Bridging the ensemble
  Kalman filter and particle filters: the adaptive Gaussian mixture filter", *Computational
  Geosciences* 15(2), 293–305, 2010. DOI: `10.1007/s10596-010-9207-1`.
* Xuezhi Wang, Wenchao Li, Bill Moran, Brant C. Gibson, Liam T. Hall, et al., *Quantum diamond
  magnetometry for navigation in GNSS denied environments*, arXiv:2302.06187 (2023) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section

open Matrix MeasureTheory Real _root_.ProbabilityTheory
open TauCeti.MeasureTheory (measureReal_withDensity_ofReal)
open TauCeti.Probability (multivariateGaussianPDFReal multivariateGaussianPDF
  multivariateGaussianPDFReal_def multivariateGaussianPDF_def multivariateGaussianPDFReal_pos
  multivariateGaussianPDFReal_nonneg measurable_multivariateGaussianPDFReal
  measurable_multivariateGaussianPDF multivariateGaussian_eq_withDensity
  integrable_multivariateGaussianPDFReal integral_multivariateGaussianPDFReal_eq_one
  map_affine_multivariateGaussian multivariateGaussian_conv_multivariateGaussian)
open scoped ENNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 1. Chapman–Kolmogorov Lebesgue Density Propagation and Additive-Gaussian Kernels -/

section ChapmanKolmogorovOperator
variable {E F : Type*} [MeasureSpace E]
/-- Chapman–Kolmogorov integral density propagation operator
$(\mathcal{P}_K p)(x') = \int_E K(x, x')\,p(x)\,d\mathrm{vol}(x)$ on a measure space $E$. -/
def chapmanKolmogorovDensity (p : E → ℝ) (K : E → F → ℝ) (x' : F) : ℝ :=
  ∫ x, K x x' * p x ∂volume

/-- Definitional unfolding of `chapmanKolmogorovDensity p K`. -/
lemma chapmanKolmogorovDensity_def (p : E → ℝ) (K : E → F → ℝ) :
    chapmanKolmogorovDensity p K = fun x' ↦ ∫ x, K x x' * p x ∂volume := by rfl

@[simp, grind =] lemma chapmanKolmogorovDensity_apply (p : E → ℝ) (K : E → F → ℝ) (x' : F) :
    chapmanKolmogorovDensity p K x' = ∫ x, K x x' * p x ∂volume := by rfl

/-- Pointwise nonnegativity of `chapmanKolmogorovDensity p K` for nonnegative $p$ and $K$. -/
theorem chapmanKolmogorovDensity_nonneg {p : E → ℝ} {K : E → F → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hK : ∀ x x', 0 ≤ K x x') (x' : F) :
    0 ≤ chapmanKolmogorovDensity p K x' :=
  integral_nonneg fun x ↦ mul_nonneg (hK x x') (hp x)

/-- Scalar homogeneity of `chapmanKolmogorovDensity` in the input density. -/
theorem chapmanKolmogorovDensity_smul_left (c : ℝ) (p : E → ℝ) (K : E → F → ℝ) (x' : F) :
    chapmanKolmogorovDensity (fun x ↦ c * p x) K x' = c * chapmanKolmogorovDensity p K x' := by
  simp only [chapmanKolmogorovDensity_apply, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ by ring)

/-- Additivity of `chapmanKolmogorovDensity` in the input density under integrability at $x'$. -/
theorem chapmanKolmogorovDensity_add_left {p₁ p₂ : E → ℝ} {K : E → F → ℝ} {x' : F}
    (h₁ : Integrable (fun x ↦ K x x' * p₁ x) volume)
    (h₂ : Integrable (fun x ↦ K x x' * p₂ x) volume) :
    chapmanKolmogorovDensity (fun x ↦ p₁ x + p₂ x) K x' =
      chapmanKolmogorovDensity p₁ K x' + chapmanKolmogorovDensity p₂ K x' := by
  simp only [chapmanKolmogorovDensity_apply, mul_add]; exact integral_add h₁ h₂
end ChapmanKolmogorovOperator

section AdditiveGaussianKernel
variable {E : Type*} [MeasurableSpace E] {κ : Type*} [Fintype κ] [DecidableEq κ]
/-- Additive-Gaussian Markov transition kernel $x \mapsto \mathcal{N}(f(x), Q)$ from $E$ into
`EuclideanSpace ℝ κ` associated with a measurable drift map $f$ and covariance parameter $Q$. -/
def additiveGaussianKernel (f : E → EuclideanSpace ℝ κ) (hf : Measurable f)
    (Q : Matrix κ κ ℝ) : Kernel E (EuclideanSpace ℝ κ) where
  toFun x := multivariateGaussian (f x) Q
  measurable' := measurable_multivariateGaussian.comp (hf.prodMk measurable_const)

/-- Definitional function coercion of `additiveGaussianKernel f hf Q`. -/
lemma additiveGaussianKernel_coe_def (f : E → EuclideanSpace ℝ κ) (hf : Measurable f)
    (Q : Matrix κ κ ℝ) :
    ⇑(additiveGaussianKernel f hf Q) = fun x ↦ multivariateGaussian (f x) Q := by rfl

@[simp, grind =] lemma additiveGaussianKernel_apply (f : E → EuclideanSpace ℝ κ) (hf : Measurable f)
    (Q : Matrix κ κ ℝ) (x : E) :
    additiveGaussianKernel f hf Q x = multivariateGaussian (f x) Q := by rfl

/-- `additiveGaussianKernel f hf Q` is a Markov kernel for every measurable $f$ and matrix $Q$. -/
instance instIsMarkovKernelAdditiveGaussianKernel (f : E → EuclideanSpace ℝ κ) (hf : Measurable f)
    (Q : Matrix κ κ ℝ) : IsMarkovKernel (additiveGaussianKernel f hf Q) :=
  ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure (multivariateGaussian (f x) Q))⟩

/-- A multivariate Gaussian density with positive-definite covariance $Q$ is uniformly bounded
above by $(2\pi)^{-|\kappa|/2} (\det Q)^{-1/2}$. -/
theorem multivariateGaussianPDFReal_le_const {Q : Matrix κ κ ℝ} (hQ : Q.PosDef)
    (m y : EuclideanSpace ℝ κ) : multivariateGaussianPDFReal m Q y ≤
      (2 * π) ^ (-(Fintype.card κ : ℝ) / 2) * Q.det ^ (-(1 : ℝ) / 2) := by
  rw [multivariateGaussianPDFReal_def]; set z : EuclideanSpace ℝ κ := y - m
  have hquad : 0 ≤ ⟪z, Q⁻¹.toEuclideanLin z⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin,
      star_trivial, dotProduct_comm]
    simpa only [star_trivial] using hQ.inv.posSemidef.dotProduct_mulVec_nonneg z.ofLp
  have hexp : exp (-⟪z, Q⁻¹.toEuclideanLin z⟫ / 2) ≤ 1 := by
    rw [← exp_zero]; exact exp_le_exp.mpr (by linarith)
  exact mul_le_of_le_one_right
    (mul_nonneg (rpow_nonneg (by positivity) _) (rpow_nonneg hQ.det_pos.le _)) hexp

private lemma measurable_uncurry_gaussianPDFReal_comp (f : E → EuclideanSpace ℝ κ)
    (hf : Measurable f) (Q : Matrix κ κ ℝ) :
    Measurable fun q : E × EuclideanSpace ℝ κ ↦ multivariateGaussianPDFReal (f q.1) Q q.2 := by
  have hrew : (fun q : E × EuclideanSpace ℝ κ ↦ multivariateGaussianPDFReal (f q.1) Q q.2) =
      fun q ↦ (2 * π) ^ (-(Fintype.card κ : ℝ) / 2) * Q.det ^ (-(1 : ℝ) / 2) *
        exp (-⟪q.2 - f q.1, Q⁻¹.toEuclideanLin (q.2 - f q.1)⟫ / 2) :=
    funext fun q ↦ congrFun (multivariateGaussianPDFReal_def (f q.1) Q) q.2
  rw [hrew]
  have hsub : Measurable fun q : E × EuclideanSpace ℝ κ ↦ q.2 - f q.1 :=
    measurable_snd.sub (hf.comp measurable_fst)
  have hlin : Measurable fun q : E × EuclideanSpace ℝ κ ↦ Q⁻¹.toEuclideanLin (q.2 - f q.1) :=
    Q⁻¹.toEuclideanLin.toContinuousLinearMap.measurable.comp hsub
  exact measurable_const.mul
    (((Continuous.measurable2 continuous_inner hsub hlin).neg.div_const 2).exp)

/-- Pushing any measure $\mu$ forward through `additiveGaussianKernel f hf Q` equals the
convolution `(μ.map f) ∗ multivariateGaussian 0 Q`. -/
theorem bind_additiveGaussianKernel_eq_map_conv (μ : Measure E) (f : E → EuclideanSpace ℝ κ)
    (hf : Measurable f) (Q : Matrix κ κ ℝ) :
    μ.bind (additiveGaussianKernel f hf Q) = (μ.map f) ∗ multivariateGaussian 0 Q := by
  have hshift : ∀ y : EuclideanSpace ℝ κ,
      multivariateGaussian y Q = (multivariateGaussian 0 Q).map (fun z ↦ y + z) := fun y ↦ by
    simp only [multivariateGaussian]; rw [Measure.map_map (by fun_prop) (by fun_prop)]
    exact congrArg (Measure.map · (stdGaussian (EuclideanSpace ℝ κ))) (funext fun z ↦ by simp)
  have hadd_meas : Measurable fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ ↦ p.1 + p.2 :=
    measurable_fst.add measurable_snd
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.conv,
    Measure.map_apply hadd_meas hs, Measure.prod_apply (hadd_meas hs),
    lintegral_map (measurable_measure_prodMk_left (hadd_meas hs)) hf]
  refine lintegral_congr fun x ↦ ?_
  rw [additiveGaussianKernel_apply, hshift (f x), Measure.map_apply (by fun_prop) hs]; rfl
end AdditiveGaussianKernel

section ChapmanKolmogorovIntegrand
variable {E : Type*} [MeasureSpace E] {κ : Type*} [Fintype κ] [DecidableEq κ]
/-- When $p$ is integrable on $E$, $f$ is measurable, and $Q \succ 0$, the integrand
$x \mapsto \mathcal{N}(y; f(x), Q)\,p(x)$ is Bochner-integrable for every $y$. -/
theorem integrable_chapmanKolmogorov_gaussian_mul {p : E → ℝ} (hp_int : Integrable p volume)
    {f : E → EuclideanSpace ℝ κ} (hf : Measurable f) {Q : Matrix κ κ ℝ} (hQ : Q.PosDef)
    (y : EuclideanSpace ℝ κ) :
    Integrable (fun x ↦ multivariateGaussianPDFReal (f x) Q y * p x) volume := by
  set C : ℝ := (2 * π) ^ (-(Fintype.card κ : ℝ) / 2) * Q.det ^ (-(1 : ℝ) / 2)
  have hmeas_k : Measurable fun x ↦ multivariateGaussianPDFReal (f x) Q y :=
    (measurable_uncurry_gaussianPDFReal_comp f hf Q).comp (measurable_id.prodMk measurable_const)
  refine (hp_int.norm.const_mul C).mono'
    (hmeas_k.aestronglyMeasurable.mul hp_int.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (multivariateGaussianPDFReal_nonneg (f x) Q y),
    ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (multivariateGaussianPDFReal_le_const hQ (f x) y)
    (norm_nonneg (p x))

private lemma integrable_prod_chapmanKolmogorov_gaussian {p : E → ℝ} (hp_nonneg : ∀ x, 0 ≤ p x)
    (hp_int : Integrable p volume) {f : E → EuclideanSpace ℝ κ} (hf : Measurable f)
    {Q : Matrix κ κ ℝ} (hQ : Q.PosDef) :
    Integrable (fun q : E × EuclideanSpace ℝ κ ↦ multivariateGaussianPDFReal (f q.1) Q q.2 * p q.1)
      ((volume : Measure E).prod volume) := by
  have hk : AEStronglyMeasurable
      (fun q : E × EuclideanSpace ℝ κ ↦ multivariateGaussianPDFReal (f q.1) Q q.2)
      ((volume : Measure E).prod volume) :=
    (measurable_uncurry_gaussianPDFReal_comp f hf Q).aestronglyMeasurable
  have hp_fst : AEStronglyMeasurable (fun q : E × EuclideanSpace ℝ κ ↦ p q.1)
      ((volume : Measure E).prod volume) :=
    hp_int.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hmul : AEStronglyMeasurable
      (fun q : E × EuclideanSpace ℝ κ ↦ multivariateGaussianPDFReal (f q.1) Q q.2 * p q.1)
      ((volume : Measure E).prod volume) := hk.mul hp_fst
  rw [integrable_prod_iff hmul]
  refine ⟨.of_forall fun x ↦ (integrable_multivariateGaussianPDFReal hQ (f x)).mul_const (p x), ?_⟩
  have hnorm : ∀ x : E, ∫ y, ‖multivariateGaussianPDFReal (f x) Q y * p x‖ ∂volume = p x := by
    intro x
    have hpt : (fun y ↦ ‖multivariateGaussianPDFReal (f x) Q y * p x‖) =
        fun y ↦ p x * multivariateGaussianPDFReal (f x) Q y := funext fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (multivariateGaussianPDFReal_nonneg (f x) Q y) (hp_nonneg x)), mul_comm]
    rw [hpt, integral_const_mul, integral_multivariateGaussianPDFReal_eq_one hQ (f x), mul_one]
  simpa only [hnorm] using hp_int
end ChapmanKolmogorovIntegrand

section ChapmanKolmogorovMeasureBridge
variable {E : Type*} [MeasureSpace E] [SigmaFinite (volume : Measure E)]
  {κ : Type*} [Fintype κ] [DecidableEq κ]
/-- **Measure-Theoretic Chapman–Kolmogorov Pushforward Theorem**: pushing
`volume.withDensity (ENNReal.ofReal ∘ p)` (with $p \ge 0$ integrable) through
`additiveGaussianKernel f hf Q` for $Q \succ 0$ produces `volume.withDensity` of the
Chapman–Kolmogorov density `chapmanKolmogorovDensity p (fun x y ↦ N(y; f(x), Q))`. -/
theorem withDensity_bind_additiveGaussianKernel {p : E → ℝ} (hp_nonneg : ∀ x, 0 ≤ p x)
    (hp_int : Integrable p volume) {f : E → EuclideanSpace ℝ κ} (hf : Measurable f)
    {Q : Matrix κ κ ℝ} (hQ : Q.PosDef) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (p x)).bind (additiveGaussianKernel f hf Q) =
      volume.withDensity fun y ↦ ENNReal.ofReal
        (chapmanKolmogorovDensity p (fun x y' ↦ multivariateGaussianPDFReal (f x) Q y') y) := by
  ext s hs
  have hp_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (p x)) volume :=
    hp_int.aemeasurable.ennreal_ofReal
  have hκs_meas := Kernel.measurable_coe (additiveGaussianKernel f hf Q) hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_withDensity_eq_lintegral_mul₀ hp_meas hκs_meas.aemeasurable, withDensity_apply _ hs]
  have hinner_eq : ∫⁻ x, ((fun x ↦ ENNReal.ofReal (p x)) *
      fun x ↦ additiveGaussianKernel f hf Q x s) x ∂volume =
      ∫⁻ x, ∫⁻ y in s, ENNReal.ofReal
        (multivariateGaussianPDFReal (f x) Q y * p x) ∂volume ∂volume := by
    refine lintegral_congr fun x ↦ ?_; dsimp only [Pi.mul_apply]
    rw [additiveGaussianKernel_apply, multivariateGaussian_eq_withDensity hQ,
      withDensity_apply _ hs, ← lintegral_const_mul _ (measurable_multivariateGaussianPDF (f x) Q)]
    refine lintegral_congr fun y ↦ ?_
    rw [multivariateGaussianPDF_def, ← ENNReal.ofReal_mul (hp_nonneg x), mul_comm]
  have hjoint : AEMeasurable
      (Function.uncurry fun x y ↦ ENNReal.ofReal (multivariateGaussianPDFReal (f x) Q y * p x))
      ((volume : Measure E).prod (volume.restrict s)) := by
    have hk : AEMeasurable
        (fun q : E × EuclideanSpace ℝ κ ↦ multivariateGaussianPDFReal (f q.1) Q q.2)
        ((volume : Measure E).prod (volume.restrict s)) :=
      (measurable_uncurry_gaussianPDFReal_comp f hf Q).aemeasurable
    exact (hk.mul (hp_int.aemeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst)).ennreal_ofReal
  rw [hinner_eq, lintegral_lintegral_swap hjoint]
  refine lintegral_congr fun y ↦ ?_
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_chapmanKolmogorov_gaussian_mul hp_int hf hQ y)
    (.of_forall fun x ↦ mul_nonneg (multivariateGaussianPDFReal_nonneg (f x) Q y) (hp_nonneg x)),
    chapmanKolmogorovDensity_apply]

/-- Named-measure variant of `withDensity_bind_additiveGaussianKernel` for
`μ = volume.withDensity (ENNReal.ofReal ∘ p)`. -/
theorem bind_additiveGaussianKernel_eq_withDensity {μ : Measure E} {p : E → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (p x)) (hp_nonneg : ∀ x, 0 ≤ p x)
    (hp_int : Integrable p volume) {f : E → EuclideanSpace ℝ κ} (hf : Measurable f)
    {Q : Matrix κ κ ℝ} (hQ : Q.PosDef) : μ.bind (additiveGaussianKernel f hf Q) =
      volume.withDensity fun y ↦ ENNReal.ofReal
        (chapmanKolmogorovDensity p (fun x y' ↦ multivariateGaussianPDFReal (f x) Q y') y) := by
  rw [hμ]; exact withDensity_bind_additiveGaussianKernel hp_nonneg hp_int hf hQ

/-- Bochner integrability of the Chapman–Kolmogorov propagated density under $Q \succ 0$. -/
theorem integrable_chapmanKolmogorovDensity_gaussian {p : E → ℝ} (hp_nonneg : ∀ x, 0 ≤ p x)
    (hp_int : Integrable p volume) {f : E → EuclideanSpace ℝ κ} (hf : Measurable f)
    {Q : Matrix κ κ ℝ} (hQ : Q.PosDef) :
    Integrable (chapmanKolmogorovDensity p (fun x y ↦ multivariateGaussianPDFReal (f x) Q y))
      volume :=
  (integrable_prod_chapmanKolmogorov_gaussian hp_nonneg hp_int hf hQ).integral_prod_right

/-- Mass-conservation identity $\int (\mathcal{P}_K p)(y)\,dy = \int p(x)\,dx$ for
Chapman–Kolmogorov propagation under an additive-Gaussian kernel with $Q \succ 0$. -/
theorem integral_chapmanKolmogorovDensity_gaussian {p : E → ℝ} (hp_nonneg : ∀ x, 0 ≤ p x)
    (hp_int : Integrable p volume) {f : E → EuclideanSpace ℝ κ} (hf : Measurable f)
    {Q : Matrix κ κ ℝ} (hQ : Q.PosDef) :
    ∫ y, chapmanKolmogorovDensity p (fun x y' ↦ multivariateGaussianPDFReal (f x) Q y') y ∂volume =
      ∫ x, p x ∂volume := by
  rw [show (∫ y, chapmanKolmogorovDensity p
      (fun x y' ↦ multivariateGaussianPDFReal (f x) Q y') y ∂volume) =
      ∫ x, ∫ y, multivariateGaussianPDFReal (f x) Q y * p x ∂volume ∂volume from
    (integral_integral_swap
      (integrable_prod_chapmanKolmogorov_gaussian hp_nonneg hp_int hf hQ)).symm]
  refine integral_congr_ae (.of_forall fun x ↦ ?_); simp_rw [mul_comm _ (p x)]
  rw [integral_const_mul, integral_multivariateGaussianPDFReal_eq_one hQ (f x), mul_one]
end ChapmanKolmogorovMeasureBridge

section AffineGaussianPushforward
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
/-- **Exact Affine-Gaussian Measure Pushforward**: pushing `multivariateGaussian m P` forward
through `additiveGaussianKernel (fun x ↦ F.toEuclideanLin x + u) hf Q` for $P, Q \succeq 0$ yields
`multivariateGaussian (F.toEuclideanLin m + u) (F * P * Fᵀ + Q)`, including singular $P$ or $Q$. -/
theorem bind_additiveGaussianKernel_affine_multivariateGaussian (m : EuclideanSpace ℝ ι)
    {P : Matrix ι ι ℝ} (hP : P.PosSemidef) (F : Matrix κ ι ℝ) (u : EuclideanSpace ℝ κ)
    (hf : Measurable fun x : EuclideanSpace ℝ ι ↦ F.toEuclideanLin x + u)
    {Q : Matrix κ κ ℝ} (hQ : Q.PosSemidef) :
    (multivariateGaussian m P).bind
        (additiveGaussianKernel (fun x ↦ F.toEuclideanLin x + u) hf Q) =
      multivariateGaussian (F.toEuclideanLin m + u) (F * P * Fᵀ + Q) := by
  have hFPF : (F * P * Fᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP.mul_mul_conjTranspose_same F
  rw [bind_additiveGaussianKernel_eq_map_conv, map_affine_multivariateGaussian m hP F u,
    multivariateGaussian_conv_multivariateGaussian _ 0 hFPF hQ, add_zero]
end AffineGaussianPushforward

/-! ### 2. Continuous Bayes Posterior Density and Block-Marginal Commutation -/

section ContinuousBayes
variable {E : Type*} [MeasureSpace E]
/-- Continuous Bayes marginal evidence $Z(p, L) = \int_E L(x)\,p(x)\,d\mathrm{vol}(x)$. -/
def continuousBayesEvidence (p L : E → ℝ) : ℝ := ∫ x, L x * p x ∂volume

/-- Definitional unfolding of `continuousBayesEvidence p L`. -/
lemma continuousBayesEvidence_def (p L : E → ℝ) :
    continuousBayesEvidence p L = ∫ x, L x * p x ∂volume := by rfl

/-- Nonnegativity of `continuousBayesEvidence p L` when $p \ge 0$ and $L \ge 0$ pointwise. -/
theorem continuousBayesEvidence_nonneg {p L : E → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hL : ∀ x, 0 ≤ L x) : 0 ≤ continuousBayesEvidence p L :=
  integral_nonneg fun x ↦ mul_nonneg (hL x) (hp x)

/-- Scaling the likelihood $L$ by $c$ scales `continuousBayesEvidence p L` by $c$. -/
theorem continuousBayesEvidence_const_mul (c : ℝ) (p L : E → ℝ) :
    continuousBayesEvidence p (fun x ↦ c * L x) = c * continuousBayesEvidence p L := by
  simp only [continuousBayesEvidence_def, mul_assoc, integral_const_mul]

/-- Positive evidence `0 < continuousBayesEvidence p L` forces integrability of $L \cdot p$. -/
theorem integrable_mul_of_continuousBayesEvidence_pos {p L : E → ℝ}
    (hEv : 0 < continuousBayesEvidence p L) : Integrable (fun x ↦ L x * p x) volume :=
  Integrable.of_integral_ne_zero hEv.ne'

/-- Normalized continuous Bayes posterior density $p^+(x) = (L(x)\,p(x)) / Z(p, L)$. -/
def continuousBayesPosterior (p L : E → ℝ) (x : E) : ℝ :=
  (L x * p x) / continuousBayesEvidence p L

/-- Definitional unfolding of `continuousBayesPosterior p L`. -/
lemma continuousBayesPosterior_def (p L : E → ℝ) :
    continuousBayesPosterior p L = fun x ↦ (L x * p x) / continuousBayesEvidence p L := by rfl

@[simp, grind =] lemma continuousBayesPosterior_apply (p L : E → ℝ) (x : E) :
    continuousBayesPosterior p L x = (L x * p x) / continuousBayesEvidence p L := by rfl

/-- Scale-invariance of `continuousBayesPosterior` under positive likelihood scaling $c > 0$. -/
theorem continuousBayesPosterior_const_mul {c : ℝ} (hc : 0 < c) (p L : E → ℝ) (x : E) :
    continuousBayesPosterior p (fun y ↦ c * L y) x = continuousBayesPosterior p L x := by
  rw [continuousBayesPosterior_apply, continuousBayesPosterior_apply,
    continuousBayesEvidence_const_mul, mul_assoc, mul_div_mul_left _ _ hc.ne']

/-- Pointwise nonnegativity of `continuousBayesPosterior p L` when $p \ge 0$ and $L \ge 0$. -/
theorem continuousBayesPosterior_nonneg {p L : E → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hL : ∀ x, 0 ≤ L x) (x : E) : 0 ≤ continuousBayesPosterior p L x :=
  div_nonneg (mul_nonneg (hL x) (hp x)) (continuousBayesEvidence_nonneg hp hL)

/-- Bochner integrability of `continuousBayesPosterior p L` from integrability of $L \cdot p$. -/
theorem integrable_continuousBayesPosterior {p L : E → ℝ}
    (hInt : Integrable (fun x ↦ L x * p x) volume) :
    Integrable (continuousBayesPosterior p L) volume :=
  hInt.div_const (continuousBayesEvidence p L)

/-- Bochner integrability of `continuousBayesPosterior p L` from positive marginal evidence. -/
theorem integrable_continuousBayesPosterior_of_pos {p L : E → ℝ}
    (hEv : 0 < continuousBayesEvidence p L) : Integrable (continuousBayesPosterior p L) volume :=
  integrable_continuousBayesPosterior (integrable_mul_of_continuousBayesEvidence_pos hEv)

/-- Unit-mass normalization $\int_E p^+(x)\,d\mathrm{vol}(x) = 1$ when
`0 < continuousBayesEvidence p L`. -/
theorem integral_continuousBayesPosterior_eq_one {p L : E → ℝ}
    (hEv : 0 < continuousBayesEvidence p L) : ∫ x, continuousBayesPosterior p L x ∂volume = 1 := by
  simp only [continuousBayesPosterior_apply, integral_div]; exact div_self hEv.ne'

/-- When $p, L \ge 0$ and `0 < continuousBayesEvidence p L`, `volume.withDensity` of
`continuousBayesPosterior p L` is an `IsProbabilityMeasure`. -/
theorem isProbabilityMeasure_withDensity_continuousBayesPosterior {p L : E → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hL : ∀ x, 0 ≤ L x) (hEv : 0 < continuousBayesEvidence p L) :
    IsProbabilityMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (continuousBayesPosterior p L x)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_continuousBayesPosterior_of_pos hEv)
      (.of_forall (continuousBayesPosterior_nonneg hp hL)),
    integral_continuousBayesPosterior_eq_one hEv, ENNReal.ofReal_one]

/-- Set-integral Bayes identity
$\int_A L(x)\,p(x)\,d\mathrm{vol}(x) = Z(p, L) \int_A p^+(x)\,d\mathrm{vol}(x)$ whenever
`0 < continuousBayesEvidence p L`. -/
theorem setIntegral_mul_eq_continuousBayesEvidence_mul_posterior {p L : E → ℝ}
    (hEv : 0 < continuousBayesEvidence p L) (A : Set E) : ∫ x in A, L x * p x ∂volume =
      continuousBayesEvidence p L * ∫ x in A, continuousBayesPosterior p L x ∂volume := by
  simp only [continuousBayesPosterior_apply, integral_div]; exact (mul_div_cancel₀ _ hEv.ne').symm

/-- For measurable $A \subseteq E$, the posterior probability mass of $A$ under
`volume.withDensity` equals $(\int_A L(x)\,p(x)\,d\mathrm{vol}(x)) / Z(p, L)$. -/
theorem measureReal_withDensity_continuousBayesPosterior {p L : E → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hL : ∀ x, 0 ≤ L x) (hEv : 0 < continuousBayesEvidence p L)
    {A : Set E} (hA : MeasurableSet A) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (continuousBayesPosterior p L x)).real A =
      (∫ x in A, L x * p x ∂volume) / continuousBayesEvidence p L := by
  rw [measureReal_withDensity_ofReal (.of_forall (continuousBayesPosterior_nonneg hp hL))
    hA.nullMeasurableSet
    (integrable_continuousBayesPosterior_of_pos hEv).integrableOn.aemeasurable]
  simp only [continuousBayesPosterior_apply, integral_div]
end ContinuousBayes

section BlockMarginalCommutation
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
/-- First-block marginal density
$p_1(x_1) = \int_{\mathbb{R}^{\iota_2}} p(\Phi^{-1}(x_1, x_2))\,dx_2$ along
`EuclideanSpace.sumEquivProd`. -/
def blockMarginalDensity₁ (p : EuclideanSpace ℝ (ι₁ ⊕ ι₂) → ℝ) (x₁ : EuclideanSpace ℝ ι₁) : ℝ :=
  ∫ x₂ : EuclideanSpace ℝ ι₂, p (EuclideanSpace.sumEquivProd.symm (x₁, x₂)) ∂volume

/-- Definitional unfolding of `blockMarginalDensity₁ p`. -/
lemma blockMarginalDensity₁_def (p : EuclideanSpace ℝ (ι₁ ⊕ ι₂) → ℝ) : blockMarginalDensity₁ p =
    fun x₁ ↦ ∫ x₂ : EuclideanSpace ℝ ι₂, p (EuclideanSpace.sumEquivProd.symm (x₁, x₂)) ∂volume := by
  rfl

@[simp, grind =] lemma blockMarginalDensity₁_apply (p : EuclideanSpace ℝ (ι₁ ⊕ ι₂) → ℝ)
    (x₁ : EuclideanSpace ℝ ι₁) : blockMarginalDensity₁ p x₁ =
      ∫ x₂ : EuclideanSpace ℝ ι₂, p (EuclideanSpace.sumEquivProd.symm (x₁, x₂)) ∂volume := by rfl

/-- Nonnegativity of `blockMarginalDensity₁ p` when $p \ge 0$ pointwise. -/
theorem blockMarginalDensity₁_nonneg {p : EuclideanSpace ℝ (ι₁ ⊕ ι₂) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (x₁ : EuclideanSpace ℝ ι₁) : 0 ≤ blockMarginalDensity₁ p x₁ :=
  integral_nonneg fun x₂ ↦ hp (EuclideanSpace.sumEquivProd.symm (x₁, x₂))

/-- `EuclideanSpace.sumEquivProd` preserves Lebesgue measure between `EuclideanSpace ℝ (ι₁ ⊕ ι₂)`
and `EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂`. -/
theorem measurePreserving_sumEquivProd :
    MeasurePreserving (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι₁) (κ := ι₂))
      volume (volume.prod volume) :=
  (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ ι₁) (EuclideanSpace ℝ ι₂)).comp
    (LinearIsometryEquiv.measurePreserving
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : ι₁ ⊕ ι₂ ↦ ℝ)))

/-- `EuclideanSpace.sumEquivProd.symm` preserves Lebesgue measure from
`EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂` onto `EuclideanSpace ℝ (ι₁ ⊕ ι₂)`. -/
theorem measurePreserving_sumEquivProd_symm :
    MeasurePreserving (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι₁) (κ := ι₂)).symm
      (volume.prod volume) volume :=
  measurePreserving_sumEquivProd.symm
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι₁) (κ := ι₂)).toHomeomorph.toMeasurableEquiv

private lemma integrable_comp_sumEquivProd_symm {g : EuclideanSpace ℝ (ι₁ ⊕ ι₂) → ℝ}
    (hg : Integrable g volume) :
    Integrable (fun z : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ ↦
      g (EuclideanSpace.sumEquivProd.symm z)) (volume.prod volume) := by
  let e := (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι₁) (κ := ι₂)).toHomeomorph.toMeasurableEquiv
  exact (measurePreserving_sumEquivProd_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hg

private lemma integral_comp_sumEquivProd_symm (g : EuclideanSpace ℝ (ι₁ ⊕ ι₂) → ℝ) :
    ∫ z : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂,
      g (EuclideanSpace.sumEquivProd.symm z) ∂(volume.prod volume) = ∫ x, g x ∂volume := by
  let e := (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι₁) (κ := ι₂)).toHomeomorph.toMeasurableEquiv
  exact measurePreserving_sumEquivProd_symm.integral_comp e.symm.measurableEmbedding g

/-- Bochner integrability of `blockMarginalDensity₁ p` when $p$ is integrable. -/
theorem integrable_blockMarginalDensity₁ {p : EuclideanSpace ℝ (ι₁ ⊕ ι₂) → ℝ}
    (hp : Integrable p volume) : Integrable (blockMarginalDensity₁ p) volume :=
  (integrable_comp_sumEquivProd_symm hp).integral_prod_left

/-- Total-mass conservation $\int p_1(x_1)\,dx_1 = \int p(x)\,dx$ under block marginalization. -/
theorem integral_blockMarginalDensity₁ {p : EuclideanSpace ℝ (ι₁ ⊕ ι₂) → ℝ}
    (hp : Integrable p volume) : ∫ x₁, blockMarginalDensity₁ p x₁ ∂volume = ∫ x, p x ∂volume :=
  (integral_prod _ (integrable_comp_sumEquivProd_symm hp)).symm.trans
    (integral_comp_sumEquivProd_symm p)

/-- Pushing `volume.withDensity (ENNReal.ofReal ∘ p)` forward along `x ↦ (sumEquivProd x).1`
yields `volume.withDensity` of `blockMarginalDensity₁ p`. -/
theorem map_fst_withDensity_eq_withDensity_blockMarginalDensity₁
    {p : EuclideanSpace ℝ (ι₁ ⊕ ι₂) → ℝ} (hp_nonneg : ∀ x, 0 ≤ p x)
    (hp_int : Integrable p volume) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (p x)).map
        (fun x ↦ (EuclideanSpace.sumEquivProd x).1) =
      volume.withDensity fun x₁ ↦ ENNReal.ofReal (blockMarginalDensity₁ p x₁) := by
  let e := (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι₁) (κ := ι₂)).toHomeomorph.toMeasurableEquiv
  have he_map : (volume : Measure (EuclideanSpace ℝ (ι₁ ⊕ ι₂))).map e = volume.prod volume :=
    measurePreserving_sumEquivProd.map_eq
  have hcomp : (fun x : EuclideanSpace ℝ (ι₁ ⊕ ι₂) ↦ (EuclideanSpace.sumEquivProd x).1) =
      Prod.fst ∘ ⇑e := rfl
  rw [hcomp, ← Measure.map_map measurable_fst e.measurable, e.map_withDensity, he_map]
  have hp_prod := integrable_comp_sumEquivProd_symm hp_int
  ext A hA
  rw [Measure.map_apply measurable_fst hA, withDensity_apply _ (measurable_fst hA),
    withDensity_apply _ hA]
  have hpre : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set (EuclideanSpace ℝ ι₂)) := by
    ext ⟨x₁, x₂⟩; simp
  have hmeas_rest : AEMeasurable (fun z : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ ↦
      ENNReal.ofReal (p (e.symm z))) ((volume.restrict A).prod volume) := by
    have h := hp_prod.aemeasurable.ennreal_ofReal.restrict
      (s := A ×ˢ (Set.univ : Set (EuclideanSpace ℝ ι₂)))
    rwa [← Measure.prod_restrict, Measure.restrict_univ] at h
  rw [hpre, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hmeas_rest]
  refine lintegral_congr_ae ((ae_restrict_of_ae hp_prod.prod_right_ae).mono fun x₁ hx₁ ↦ ?_)
  change ∫⁻ y : EuclideanSpace ℝ ι₂,
    ENNReal.ofReal (p (EuclideanSpace.sumEquivProd.symm (x₁, y))) ∂volume = _
  rw [← ofReal_integral_eq_lintegral_ofReal hx₁
    (.of_forall fun x₂ ↦ hp_nonneg (EuclideanSpace.sumEquivProd.symm (x₁, x₂)))]; rfl

/-- **Block-Marginal Bayes Evidence Identity**: when $L$ factors through the first block via $L_1$
and $x \mapsto L(x)\,p(x)$ is integrable, the joint evidence equals the first-block marginal
evidence `continuousBayesEvidence (blockMarginalDensity₁ p) L₁`. -/
theorem continuousBayesEvidence_eq_blockMarginalDensity₁
    {p L : EuclideanSpace ℝ (ι₁ ⊕ ι₂) → ℝ} {L₁ : EuclideanSpace ℝ ι₁ → ℝ}
    (hL : ∀ x₁ x₂, L (EuclideanSpace.sumEquivProd.symm (x₁, x₂)) = L₁ x₁)
    (hInt : Integrable (fun x ↦ L x * p x) volume) :
    continuousBayesEvidence p L = continuousBayesEvidence (blockMarginalDensity₁ p) L₁ := by
  calc
    continuousBayesEvidence p L
      = ∫ z, L (EuclideanSpace.sumEquivProd.symm z) * p (EuclideanSpace.sumEquivProd.symm z)
          ∂(volume.prod volume) := (integral_comp_sumEquivProd_symm (fun x ↦ L x * p x)).symm
    _ = ∫ x₁, ∫ x₂, L (EuclideanSpace.sumEquivProd.symm (x₁, x₂)) *
          p (EuclideanSpace.sumEquivProd.symm (x₁, x₂)) ∂volume ∂volume :=
      integral_prod _ (integrable_comp_sumEquivProd_symm hInt)
    _ = continuousBayesEvidence (blockMarginalDensity₁ p) L₁ := by
      rw [continuousBayesEvidence_def]
      refine integral_congr_ae (.of_forall fun x₁ ↦ ?_); dsimp only
      simp_rw [hL x₁]; rw [integral_const_mul, blockMarginalDensity₁_apply]

/-- **Block-Marginal Bayes Posterior Commutation**: when $L$ factors through the first block via
$L_1$ and $x \mapsto L(x)\,p(x)$ is integrable, marginalizing the joint Bayes posterior over the
second block coincides everywhere with the Bayes posterior of `blockMarginalDensity₁ p`. -/
theorem blockMarginalDensity₁_continuousBayesPosterior
    {p L : EuclideanSpace ℝ (ι₁ ⊕ ι₂) → ℝ} {L₁ : EuclideanSpace ℝ ι₁ → ℝ}
    (hL : ∀ x₁ x₂, L (EuclideanSpace.sumEquivProd.symm (x₁, x₂)) = L₁ x₁)
    (hInt : Integrable (fun x ↦ L x * p x) volume) (x₁ : EuclideanSpace ℝ ι₁) :
    blockMarginalDensity₁ (continuousBayesPosterior p L) x₁ =
      continuousBayesPosterior (blockMarginalDensity₁ p) L₁ x₁ := by
  rw [blockMarginalDensity₁_apply, continuousBayesPosterior_apply,
    ← continuousBayesEvidence_eq_blockMarginalDensity₁ hL hInt]
  simp only [continuousBayesPosterior_apply, integral_div, hL x₁, integral_const_mul,
    blockMarginalDensity₁_apply]
end BlockMarginalCommutation

/-! ### 3. Exact Linear-Gaussian Bayes–Kalman Posterior Density Theorem -/

section InnovPrecisionIdentity
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
/-- Innovation-precision decomposition
$R_e(H, R, P)^{-1} + K^*(H, R, P)^\top H^\top R^{-1} = R^{-1}$ for $P \succeq 0$ and $R \succ 0$. -/
theorem inv_kalmanInnovCov_add_transpose_gain_mul (H : Matrix κ ι ℝ)
    {R : Matrix κ κ ℝ} {P : Matrix ι ι ℝ} (hP : P.PosSemidef) (hR : R.PosDef) :
    (kalmanInnovCov H R P)⁻¹ + (kalmanFilterGain H R P)ᵀ * Hᵀ * R⁻¹ = R⁻¹ := by
  set S := kalmanInnovCov H R P
  have hS : S.PosDef := posDef_kalmanInnovCov H hP hR
  have hKT : (kalmanFilterGain H R P)ᵀ = S⁻¹ * H * P := by
    rw [kalmanFilterGain_eq_mul_inv_kalmanInnovCov, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hS.inv.isHermitian.isSymm.eq, hP.isHermitian.isSymm.eq,
      ← Matrix.mul_assoc]
  have hRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R (R.isUnit_iff_isUnit_det.mp hR.isUnit)
  have hSinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (S.isUnit_iff_isUnit_det.mp hS.isUnit)
  calc
    S⁻¹ + (kalmanFilterGain H R P)ᵀ * Hᵀ * R⁻¹
      = S⁻¹ * (R * R⁻¹) + S⁻¹ * (H * P * Hᵀ) * R⁻¹ := by
        rw [hRinv, Matrix.mul_one, hKT]; simp only [Matrix.mul_assoc]
    _ = S⁻¹ * (R + H * P * Hᵀ) * R⁻¹ := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = (S⁻¹ * S) * R⁻¹ := by rw [show R + H * P * Hᵀ = S from add_comm R (H * P * Hᵀ)]
    _ = R⁻¹ := by rw [hSinv, Matrix.one_mul]
end InnovPrecisionIdentity

section LinearGaussianExactness
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
/-- Measurement-updated Kalman posterior mean vector
$m^+(y) = m + K^*(H, R, P)\,(y - H m)$ in `EuclideanSpace ℝ ι`. -/
def kalmanUpdatedMean (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ) (P : Matrix ι ι ℝ)
    (m : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  m + (kalmanFilterGain H R P).toEuclideanLin (y - H.toEuclideanLin m)

/-- Definitional unfolding of `kalmanUpdatedMean H R P m`. -/
lemma kalmanUpdatedMean_def (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ) (P : Matrix ι ι ℝ)
    (m : EuclideanSpace ℝ ι) : kalmanUpdatedMean H R P m =
      fun y ↦ m + (kalmanFilterGain H R P).toEuclideanLin (y - H.toEuclideanLin m) := by rfl

@[simp, grind =] lemma kalmanUpdatedMean_apply (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ)
    (P : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    kalmanUpdatedMean H R P m y =
      m + (kalmanFilterGain H R P).toEuclideanLin (y - H.toEuclideanLin m) := by rfl

/-- **Weinstein–Aronszajn / Schur Determinant Factorization** for the Kalman measurement update:
$\det(H P H^\top + R)\,\det(\mathcal{U}(H, R, P)) = \det(R)\,\det(P)$ for $P, R \succ 0$. -/
theorem det_kalmanInnovCov_mul_det_kalmanMeasUpdateCov (H : Matrix κ ι ℝ)
    {R : Matrix κ κ ℝ} {P : Matrix ι ι ℝ} (hP : P.PosDef) (hR : R.PosDef) :
    (kalmanInnovCov H R P).det * (kalmanMeasUpdateCov H R P).det = R.det * P.det := by
  set Pplus := kalmanMeasUpdateCov H R P
  have hPplus : Pplus.PosDef := posDef_kalmanMeasUpdateCov_of_posDef H hP hR
  have hPinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P (P.isUnit_iff_isUnit_det.mp hP.isUnit)
  have hRinv : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R (R.isUnit_iff_isUnit_det.mp hR.isUnit)
  have hPplus_inv : Pplus * Pplus⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Pplus (Pplus.isUnit_iff_isUnit_det.mp hPplus.isUnit)
  have hmulP : Pplus⁻¹ * P = 1 + (Hᵀ * R⁻¹) * (H * P) := by
    rw [inv_kalmanMeasUpdateCov_eq_precision H hP hR, Matrix.add_mul, hPinv]
    simp only [Matrix.mul_assoc]
  have hmulR : (1 + (H * P) * (Hᵀ * R⁻¹)) * R = kalmanInnovCov H R P := by
    rw [Matrix.add_mul, Matrix.one_mul, kalmanInnovCov_def, add_comm]; congr 1
    calc
      H * P * (Hᵀ * R⁻¹) * R = H * P * Hᵀ * (R⁻¹ * R) := by simp only [Matrix.mul_assoc]
      _ = H * P * Hᵀ := by rw [hRinv, Matrix.mul_one]
  have hdetS : (kalmanInnovCov H R P).det = Pplus⁻¹.det * P.det * R.det := by
    rw [← hmulR, Matrix.det_mul, Matrix.det_one_add_mul_comm (H * P) (Hᵀ * R⁻¹), ← hmulP,
      Matrix.det_mul]
  have hdet_cancel : Pplus.det * Pplus⁻¹.det = 1 := by
    rw [← Matrix.det_mul, hPplus_inv, Matrix.det_one]
  calc
    (kalmanInnovCov H R P).det * Pplus.det
      = (Pplus.det * Pplus⁻¹.det) * (R.det * P.det) := by rw [hdetS]; ring
    _ = R.det * P.det := by rw [hdet_cancel, one_mul]

/-- Precision-gain cancellation $(P^+)^{-1} K^*(H, R, P) = H^\top R^{-1}$ for $P, R \succ 0$. -/
theorem inv_kalmanMeasUpdateCov_mul_kalmanFilterGain (H : Matrix κ ι ℝ)
    {R : Matrix κ κ ℝ} {P : Matrix ι ι ℝ} (hP : P.PosDef) (hR : R.PosDef) :
    (kalmanMeasUpdateCov H R P)⁻¹ * kalmanFilterGain H R P = Hᵀ * R⁻¹ := by
  set Pplus := kalmanMeasUpdateCov H R P
  have hPplus : Pplus.PosDef := posDef_kalmanMeasUpdateCov_of_posDef H hP hR
  have hinv : Pplus⁻¹ * Pplus = 1 :=
    Matrix.nonsing_inv_mul Pplus (Pplus.isUnit_iff_isUnit_det.mp hPplus.isUnit)
  rw [kalmanFilterGain_eq_mul_inv H hP.posSemidef hR]
  calc
    Pplus⁻¹ * (Pplus * Hᵀ * R⁻¹) = (Pplus⁻¹ * Pplus) * (Hᵀ * R⁻¹) := by
      simp only [Matrix.mul_assoc]
    _ = Hᵀ * R⁻¹ := by rw [hinv, Matrix.one_mul]

private lemma inner_toEuclideanLin_symm_sub {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℝ} (hM : M.IsSymm) (a b : EuclideanSpace ℝ d) :
    ⟪a - b, M.toEuclideanLin (a - b)⟫ =
      ⟪a, M.toEuclideanLin a⟫ - 2 * ⟪a, M.toEuclideanLin b⟫ + ⟪b, M.toEuclideanLin b⟫ := by
  have hadj : ⟪b, M.toEuclideanLin a⟫ = ⟪a, M.toEuclideanLin b⟫ := by
    calc
      ⟪b, M.toEuclideanLin a⟫ = ⟪Mᵀ.toEuclideanLin b, a⟫ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial M,
          Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
      _ = ⟪a, M.toEuclideanLin b⟫ := by rw [hM.eq, real_inner_comm]
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hadj]; ring

private lemma inner_transpose_toEuclideanLin {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix β α ℝ) (u : EuclideanSpace ℝ α)
    (v : EuclideanSpace ℝ β) : ⟪A.toEuclideanLin u, v⟫ = ⟪u, Aᵀ.toEuclideanLin v⟫ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma toEuclideanLin_mul_apply {α β γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix γ β ℝ) (B : Matrix β α ℝ) (v : EuclideanSpace ℝ α) :
    A.toEuclideanLin (B.toEuclideanLin v) = (A * B).toEuclideanLin v := by
  ext i; simp [Matrix.ofLp_toLpLin, Matrix.mulVec_mulVec]

/-- **Mahalanobis Quadratic-Form Completion of Squares** for linear-Gaussian Bayes–Kalman updates:
$\langle y - H x, R^{-1}(y - H x)\rangle + \langle x - m, P^{-1}(x - m)\rangle =
\langle y - H m, R_e^{-1}(y - H m)\rangle + \langle x - m^+, (P^+)^{-1}(x - m^+)\rangle$. -/
theorem kalman_mahalanobis_completion_of_squares (H : Matrix κ ι ℝ)
    {R : Matrix κ κ ℝ} {P : Matrix ι ι ℝ} (hP : P.PosDef) (hR : R.PosDef)
    (m x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    ⟪y - H.toEuclideanLin x, R⁻¹.toEuclideanLin (y - H.toEuclideanLin x)⟫ +
        ⟪x - m, P⁻¹.toEuclideanLin (x - m)⟫ =
      ⟪y - H.toEuclideanLin m,
          (kalmanInnovCov H R P)⁻¹.toEuclideanLin (y - H.toEuclideanLin m)⟫ +
        ⟪x - kalmanUpdatedMean H R P m y,
          (kalmanMeasUpdateCov H R P)⁻¹.toEuclideanLin (x - kalmanUpdatedMean H R P m y)⟫ := by
  set δ : EuclideanSpace ℝ ι := x - m
  set e : EuclideanSpace ℝ κ := y - H.toEuclideanLin m
  set K := kalmanFilterGain H R P
  set S := kalmanInnovCov H R P
  set Pplus := kalmanMeasUpdateCov H R P
  have hPplus : Pplus.PosDef := posDef_kalmanMeasUpdateCov_of_posDef H hP hR
  have hy_sub : y - H.toEuclideanLin x = e - H.toEuclideanLin δ := by
    dsimp only [e, δ]; rw [map_sub]; abel
  have hx_sub : x - kalmanUpdatedMean H R P m y = δ - K.toEuclideanLin e := by
    rw [kalmanUpdatedMean_apply]; dsimp only [δ, e, K]; abel
  have hcross : ⟪e, R⁻¹.toEuclideanLin (H.toEuclideanLin δ)⟫ =
      ⟪δ, (Hᵀ * R⁻¹).toEuclideanLin e⟫ := by
    rw [toEuclideanLin_mul_apply R⁻¹ H δ, real_inner_comm,
      inner_transpose_toEuclideanLin (R⁻¹ * H) δ e, Matrix.transpose_mul,
      hR.inv.isHermitian.isSymm.eq]
  have hLHS : ⟪y - H.toEuclideanLin x, R⁻¹.toEuclideanLin (y - H.toEuclideanLin x)⟫ +
      ⟪δ, P⁻¹.toEuclideanLin δ⟫ =
      ⟪e, R⁻¹.toEuclideanLin e⟫ - 2 * ⟪δ, (Hᵀ * R⁻¹).toEuclideanLin e⟫ +
        ⟪δ, Pplus⁻¹.toEuclideanLin δ⟫ := by
    rw [hy_sub, inner_toEuclideanLin_symm_sub hR.inv.isHermitian.isSymm e (H.toEuclideanLin δ),
      hcross, inner_transpose_toEuclideanLin H δ (R⁻¹.toEuclideanLin (H.toEuclideanLin δ)),
      toEuclideanLin_mul_apply R⁻¹ H δ, toEuclideanLin_mul_apply Hᵀ (R⁻¹ * H) δ,
      ← Matrix.mul_assoc Hᵀ R⁻¹ H, inv_kalmanMeasUpdateCov_eq_precision H hP hR,
      map_add, LinearMap.add_apply, inner_add_right]
    ring
  have hRHS : ⟪e, S⁻¹.toEuclideanLin e⟫ +
      ⟪x - kalmanUpdatedMean H R P m y, Pplus⁻¹.toEuclideanLin (x - kalmanUpdatedMean H R P m y)⟫ =
      ⟪e, R⁻¹.toEuclideanLin e⟫ - 2 * ⟪δ, (Hᵀ * R⁻¹).toEuclideanLin e⟫ +
        ⟪δ, Pplus⁻¹.toEuclideanLin δ⟫ := by
    have hPplusK : Pplus⁻¹.toEuclideanLin (K.toEuclideanLin e) = (Hᵀ * R⁻¹).toEuclideanLin e := by
      rw [toEuclideanLin_mul_apply Pplus⁻¹ K e,
        inv_kalmanMeasUpdateCov_mul_kalmanFilterGain H hP hR]
    have hKe : ⟪K.toEuclideanLin e, (Hᵀ * R⁻¹).toEuclideanLin e⟫ =
        ⟪e, (Kᵀ * Hᵀ * R⁻¹).toEuclideanLin e⟫ := by
      rw [inner_transpose_toEuclideanLin K e ((Hᵀ * R⁻¹).toEuclideanLin e),
        toEuclideanLin_mul_apply Kᵀ (Hᵀ * R⁻¹) e, Matrix.mul_assoc Kᵀ Hᵀ R⁻¹]
    have he_sum : ⟪e, S⁻¹.toEuclideanLin e⟫ + ⟪e, (Kᵀ * Hᵀ * R⁻¹).toEuclideanLin e⟫ =
        ⟪e, R⁻¹.toEuclideanLin e⟫ := by
      rw [← inner_add_right, ← LinearMap.add_apply, ← map_add,
        inv_kalmanInnovCov_add_transpose_gain_mul H hP.posSemidef hR]
    rw [hx_sub, inner_toEuclideanLin_symm_sub hPplus.inv.isHermitian.isSymm δ (K.toEuclideanLin e),
      hPplusK, hKe]
    linarith [he_sum]
  exact hLHS.trans hRHS.symm

/-- **Exact Pointwise Gaussian Product Identity**: for $P, R \succ 0$, the product
$\mathcal{N}(y; H x, R)\,\mathcal{N}(x; m, P)$ factors identically at every $(x, y)$ into
$\mathcal{N}(y; H m, H P H^\top + R)\,\mathcal{N}(x; m^+(y), \mathcal{U}(H, R, P))$. -/
theorem multivariateGaussianPDFReal_mul_linear (H : Matrix κ ι ℝ)
    {R : Matrix κ κ ℝ} {P : Matrix ι ι ℝ} (hP : P.PosDef) (hR : R.PosDef)
    (m x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    multivariateGaussianPDFReal (H.toEuclideanLin x) R y * multivariateGaussianPDFReal m P x =
      multivariateGaussianPDFReal (H.toEuclideanLin m) (kalmanInnovCov H R P) y *
        multivariateGaussianPDFReal (kalmanUpdatedMean H R P m y)
          (kalmanMeasUpdateCov H R P) x := by
  have hS : (kalmanInnovCov H R P).PosDef := posDef_kalmanInnovCov H hP.posSemidef hR
  have hPplus : (kalmanMeasUpdateCov H R P).PosDef := posDef_kalmanMeasUpdateCov_of_posDef H hP hR
  have hdet_rpow : R.det ^ (-(1 : ℝ) / 2) * P.det ^ (-(1 : ℝ) / 2) =
      (kalmanInnovCov H R P).det ^ (-(1 : ℝ) / 2) *
        (kalmanMeasUpdateCov H R P).det ^ (-(1 : ℝ) / 2) := by
    rw [← mul_rpow hR.det_pos.le hP.det_pos.le, ← mul_rpow hS.det_pos.le hPplus.det_pos.le,
      det_kalmanInnovCov_mul_det_kalmanMeasUpdateCov H hP hR]
  set q₁ : ℝ := ⟪y - H.toEuclideanLin x, R⁻¹.toEuclideanLin (y - H.toEuclideanLin x)⟫
  set q₂ : ℝ := ⟪x - m, P⁻¹.toEuclideanLin (x - m)⟫
  set q₃ : ℝ := ⟪y - H.toEuclideanLin m,
    (kalmanInnovCov H R P)⁻¹.toEuclideanLin (y - H.toEuclideanLin m)⟫
  set q₄ : ℝ := ⟪x - kalmanUpdatedMean H R P m y,
    (kalmanMeasUpdateCov H R P)⁻¹.toEuclideanLin (x - kalmanUpdatedMean H R P m y)⟫
  have hexp : exp (-q₁ / 2) * exp (-q₂ / 2) = exp (-q₃ / 2) * exp (-q₄ / 2) := by
    rw [← exp_add, ← exp_add]; congr 1
    linarith [kalman_mahalanobis_completion_of_squares H hP hR m x y]
  simp only [multivariateGaussianPDFReal_def]
  change ((2 * π) ^ (-(Fintype.card κ : ℝ) / 2) * R.det ^ (-(1 : ℝ) / 2) * exp (-q₁ / 2)) *
      ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * P.det ^ (-(1 : ℝ) / 2) * exp (-q₂ / 2)) =
    ((2 * π) ^ (-(Fintype.card κ : ℝ) / 2) * (kalmanInnovCov H R P).det ^ (-(1 : ℝ) / 2) *
      exp (-q₃ / 2)) *
    ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * (kalmanMeasUpdateCov H R P).det ^ (-(1 : ℝ) / 2) *
      exp (-q₄ / 2))
  calc
    _ = ((2 * π) ^ (-(Fintype.card κ : ℝ) / 2) * (2 * π) ^ (-(Fintype.card ι : ℝ) / 2)) *
          (R.det ^ (-(1 : ℝ) / 2) * P.det ^ (-(1 : ℝ) / 2)) *
          (exp (-q₁ / 2) * exp (-q₂ / 2)) := by ring
    _ = ((2 * π) ^ (-(Fintype.card κ : ℝ) / 2) * (2 * π) ^ (-(Fintype.card ι : ℝ) / 2)) *
          ((kalmanInnovCov H R P).det ^ (-(1 : ℝ) / 2) *
            (kalmanMeasUpdateCov H R P).det ^ (-(1 : ℝ) / 2)) *
          (exp (-q₃ / 2) * exp (-q₄ / 2)) := by rw [hdet_rpow, hexp]
    _ = _ := by ring

/-- **Closed-Form Linear-Gaussian Bayes Evidence**: for $P, R \succ 0$, the marginal evidence of
$\mathcal{N}(m, P)$ under $x \mapsto \mathcal{N}(y; H x, R)$ equals
$\mathcal{N}(y; H m, H P H^\top + R)$ at every $y$. -/
theorem continuousBayesEvidence_multivariateGaussian_linear (H : Matrix κ ι ℝ)
    {R : Matrix κ κ ℝ} {P : Matrix ι ι ℝ} (hP : P.PosDef) (hR : R.PosDef)
    (m : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    continuousBayesEvidence (multivariateGaussianPDFReal m P)
        (fun x ↦ multivariateGaussianPDFReal (H.toEuclideanLin x) R y) =
      multivariateGaussianPDFReal (H.toEuclideanLin m) (kalmanInnovCov H R P) y := by
  have hPplus : (kalmanMeasUpdateCov H R P).PosDef := posDef_kalmanMeasUpdateCov_of_posDef H hP hR
  rw [continuousBayesEvidence_def]; simp_rw [multivariateGaussianPDFReal_mul_linear H hP hR m _ y]
  rw [integral_const_mul,
    integral_multivariateGaussianPDFReal_eq_one hPplus (kalmanUpdatedMean H R P m y), mul_one]

/-- Strict positivity of the linear-Gaussian marginal Bayes evidence at every measurement $y$. -/
theorem continuousBayesEvidence_multivariateGaussian_linear_pos (H : Matrix κ ι ℝ)
    {R : Matrix κ κ ℝ} {P : Matrix ι ι ℝ} (hP : P.PosDef) (hR : R.PosDef)
    (m : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    0 < continuousBayesEvidence (multivariateGaussianPDFReal m P)
        (fun x ↦ multivariateGaussianPDFReal (H.toEuclideanLin x) R y) := by
  rw [continuousBayesEvidence_multivariateGaussian_linear H hP hR m y]
  exact multivariateGaussianPDFReal_pos (det_kalmanInnovCov_pos H hP.posSemidef hR) _ y

/-- **Exact Linear-Gaussian Bayes–Kalman Posterior Density Theorem**: for $P, R \succ 0$, the
continuous Bayes posterior density of $\mathcal{N}(m, P)$ under $x \mapsto \mathcal{N}(y; H x, R)$
equals $\mathcal{N}(x; m^+(y), \mathcal{U}(H, R, P))$ pointwise for every $x$ and $y$. -/
theorem continuousBayesPosterior_multivariateGaussian_linear (H : Matrix κ ι ℝ)
    {R : Matrix κ κ ℝ} {P : Matrix ι ι ℝ} (hP : P.PosDef) (hR : R.PosDef)
    (m x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    continuousBayesPosterior (multivariateGaussianPDFReal m P)
        (fun x' ↦ multivariateGaussianPDFReal (H.toEuclideanLin x') R y) x =
      multivariateGaussianPDFReal (kalmanUpdatedMean H R P m y) (kalmanMeasUpdateCov H R P) x := by
  have hpos := multivariateGaussianPDFReal_pos
    (det_kalmanInnovCov_pos H hP.posSemidef hR) (H.toEuclideanLin m) y
  rw [continuousBayesPosterior_apply, continuousBayesEvidence_multivariateGaussian_linear H hP hR m,
    multivariateGaussianPDFReal_mul_linear H hP hR m x y, mul_div_cancel_left₀ _ hpos.ne']

/-- Measure-level Bayes–Kalman posterior identity: Lebesgue measure weighted by the continuous
Bayes posterior density equals
`multivariateGaussian (kalmanUpdatedMean H R P m y) (kalmanMeasUpdateCov H R P)`. -/
theorem withDensity_continuousBayesPosterior_multivariateGaussian_linear (H : Matrix κ ι ℝ)
    {R : Matrix κ κ ℝ} {P : Matrix ι ι ℝ} (hP : P.PosDef) (hR : R.PosDef)
    (m : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    (volume.withDensity fun x ↦ ENNReal.ofReal
        (continuousBayesPosterior (multivariateGaussianPDFReal m P)
          (fun x' ↦ multivariateGaussianPDFReal (H.toEuclideanLin x') R y) x)) =
      multivariateGaussian (kalmanUpdatedMean H R P m y) (kalmanMeasUpdateCov H R P) := by
  have hPplus : (kalmanMeasUpdateCov H R P).PosDef := posDef_kalmanMeasUpdateCov_of_posDef H hP hR
  simp_rw [continuousBayesPosterior_multivariateGaussian_linear H hP hR m _ y]
  rw [multivariateGaussian_eq_withDensity hPplus, multivariateGaussianPDF_def]

/-- **Pointwise Affine-Gaussian Chapman–Kolmogorov Density Identity**: for $P, Q \succ 0$,
`chapmanKolmogorovDensity` propagates $\mathcal{N}(m, P)$ through
$(x, y) \mapsto \mathcal{N}(y; F x + u, Q)$ to $\mathcal{N}(y; F m + u, F P F^\top + Q)$. -/
theorem chapmanKolmogorovDensity_multivariateGaussian_affine (F : Matrix κ ι ℝ)
    (u : EuclideanSpace ℝ κ) {P : Matrix ι ι ℝ} {Q : Matrix κ κ ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) (m : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    chapmanKolmogorovDensity (multivariateGaussianPDFReal m P)
        (fun x y' ↦ multivariateGaussianPDFReal (F.toEuclideanLin x + u) Q y') y =
      multivariateGaussianPDFReal (F.toEuclideanLin m + u) (F * P * Fᵀ + Q) y := by
  have hshift : ∀ z : EuclideanSpace ℝ κ, ∀ S : Matrix κ κ ℝ,
      multivariateGaussianPDFReal (z + u) S y = multivariateGaussianPDFReal z S (y - u) :=
    fun z S ↦ by simp only [multivariateGaussianPDFReal_def, sub_add_eq_sub_sub_swap]
  rw [chapmanKolmogorovDensity_apply]; simp_rw [hshift (F.toEuclideanLin _) Q]
  rw [← continuousBayesEvidence_def,
    continuousBayesEvidence_multivariateGaussian_linear F hP hQ m (y - u),
    kalmanInnovCov_def, ← hshift (F.toEuclideanLin m) (F * P * Fᵀ + Q)]

/-- **Loewner Covariance Reduction** in the Kalman measurement update: for $P \succeq 0$ and
$R \succ 0$, the covariance reduction $P - \mathcal{U}(H, R, P)$ is positive semidefinite. -/
theorem posSemidef_sub_kalmanMeasUpdateCov (H : Matrix κ ι ℝ)
    {R : Matrix κ κ ℝ} {P : Matrix ι ι ℝ} (hP : P.PosSemidef) (hR : R.PosDef) :
    (P - kalmanMeasUpdateCov H R P).PosSemidef := by
  have hsub : P - kalmanMeasUpdateCov H R P =
      kalmanFilterGain H R P * kalmanInnovCov H R P * (kalmanFilterGain H R P)ᵀ := by
    rw [kalmanMeasUpdateCov_eq_sub_quad H hP hR, sub_sub_cancel]
  rw [hsub]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posDef_kalmanInnovCov H hP hR).posSemidef.mul_mul_conjTranspose_same (kalmanFilterGain H R P)
end LinearGaussianExactness

/-! ### 4. Concrete Non-Degenerate `Fin 2` Positive and Negative Sharpness Benchmarks -/

section FinTwoBenchmarks
private def finTwoCoupledPriorCov : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1

private lemma posDef_finTwoCoupledPriorCov : finTwoCoupledPriorCov.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [finTwoCoupledPriorCov], fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h; exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  have hquad : star x ⬝ᵥ finTwoCoupledPriorCov *ᵥ x = x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, finTwoCoupledPriorCov,
      Matrix.of_apply, Fin.isValue]; norm_num; ring
  rw [hquad]
  rcases hne with h0 | h1
  · have hpos : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0; positivity
  · have hpos : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1; positivity

/-- Positive `Fin 2` benchmark: an off-diagonally coupled SPD prior covariance $P$ on `Fin 2`,
observation matrix $H$, SPD noise covariance $R$, mean $m$, and measurement $y$ simultaneously
realizing positive Bayes evidence, exact Bayes–Kalman posterior density, Loewner covariance
reduction, and strict nonzero covariance decrease $P - \mathcal{U}(H, R, P) \ne 0$. -/
theorem exists_coupled_kalman_bayes_exactness_fin_two :
    ∃ (P H R : Matrix (Fin 2) (Fin 2) ℝ) (m y : EuclideanSpace ℝ (Fin 2)),
      P.PosDef ∧ R.PosDef ∧ P 0 1 ≠ 0 ∧
      0 < continuousBayesEvidence (multivariateGaussianPDFReal m P)
        (fun x ↦ multivariateGaussianPDFReal (H.toEuclideanLin x) R y) ∧
      (∀ x, continuousBayesPosterior (multivariateGaussianPDFReal m P)
          (fun x' ↦ multivariateGaussianPDFReal (H.toEuclideanLin x') R y) x =
        multivariateGaussianPDFReal (kalmanUpdatedMean H R P m y) (kalmanMeasUpdateCov H R P) x) ∧
      (P - kalmanMeasUpdateCov H R P).PosSemidef ∧
      P - kalmanMeasUpdateCov H R P ≠ 0 := by
  let P := finTwoCoupledPriorCov; let H : Matrix (Fin 2) (Fin 2) ℝ := 1
  let R : Matrix (Fin 2) (Fin 2) ℝ := 1
  let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  have hP : P.PosDef := posDef_finTwoCoupledPriorCov; have hR : R.PosDef := Matrix.PosDef.one
  refine ⟨P, H, R, m, y, hP, hR, by simp [P, finTwoCoupledPriorCov],
    continuousBayesEvidence_multivariateGaussian_linear_pos H hP hR m y,
    fun x ↦ continuousBayesPosterior_multivariateGaussian_linear H hP hR m x y,
    posSemidef_sub_kalmanMeasUpdateCov H hP.posSemidef hR, ?_⟩
  intro hzero
  have hsub : P - kalmanMeasUpdateCov H R P = kalmanFilterGain H R P * P := by
    simp [H, kalmanMeasUpdateCov_eq_sub]
  rw [hsub] at hzero
  have hK : kalmanFilterGain H R P = 0 := by
    have hmul := congrArg (· * P⁻¹) hzero
    simpa [Matrix.zero_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv P (P.isUnit_iff_isUnit_det.mp hP.isUnit)] using hmul
  have hP0 : P = 0 := by
    have hKS := kalmanFilterGain_mul_kalmanInnovCov H (isUnit_kalmanInnovCov H hP.posSemidef hR)
    simpa [H, hK] using hKS.symm
  have hP00 : P 0 0 = 0 := by rw [hP0]; rfl
  simp [P, finTwoCoupledPriorCov] at hP00

/-- Positive `Fin 2 ⊕ Fin 2` benchmark: on 4-dimensional `EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)`, a
positive-definite Gaussian joint prior density $p$ and first-block Gaussian likelihood $L$ realize
positive evidence and exact block-marginal Bayes commutation at every $x_1 \in \mathbb{R}^2$. -/
theorem exists_coupled_blockMarginal_commutation_fin_two :
    ∃ (p L : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → ℝ) (L₁ : EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ x, 0 < p x) ∧ (∀ x, 0 < L x) ∧
      (∀ x₁ x₂, L (EuclideanSpace.sumEquivProd.symm (x₁, x₂)) = L₁ x₁) ∧
      0 < continuousBayesEvidence p L ∧
      continuousBayesEvidence p L = continuousBayesEvidence (blockMarginalDensity₁ p) L₁ ∧
      ∀ x₁, blockMarginalDensity₁ (continuousBayesPosterior p L) x₁ =
        continuousBayesPosterior (blockMarginalDensity₁ p) L₁ x₁ := by
  let Pjoint : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := 1
  have hPj : Pjoint.PosDef := Matrix.PosDef.one
  let p := multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) Pjoint
  let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let L₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x₁ ↦
    multivariateGaussianPDFReal x₁ finTwoCoupledPriorCov y₀
  let Hproj : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.of fun i s ↦ match s with | Sum.inl j => if i = j then 1 else 0 | Sum.inr _ => 0
  have hHproj : ∀ x₁ x₂ : EuclideanSpace ℝ (Fin 2),
      Hproj.toEuclideanLin (EuclideanSpace.sumEquivProd.symm (x₁, x₂)) = x₁ := fun x₁ x₂ ↦ by
    ext i; simp [Hproj, Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, EuclideanSpace.sumEquivProd]
  let L : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → ℝ := fun x ↦
    multivariateGaussianPDFReal (Hproj.toEuclideanLin x) finTwoCoupledPriorCov y₀
  have hL_fac : ∀ x₁ x₂, L (EuclideanSpace.sumEquivProd.symm (x₁, x₂)) = L₁ x₁ := fun x₁ x₂ ↦ by
    simp only [L, L₁, hHproj x₁ x₂]
  have hEv_pos : 0 < continuousBayesEvidence p L :=
    continuousBayesEvidence_multivariateGaussian_linear_pos Hproj hPj posDef_finTwoCoupledPriorCov
      0 y₀
  have hInt := integrable_mul_of_continuousBayesEvidence_pos hEv_pos
  exact ⟨p, L, L₁, fun x ↦ multivariateGaussianPDFReal_pos hPj.det_pos 0 x,
    fun x ↦ multivariateGaussianPDFReal_pos posDef_finTwoCoupledPriorCov.det_pos _ y₀,
    hL_fac, hEv_pos, continuousBayesEvidence_eq_blockMarginalDensity₁ hL_fac hInt,
    blockMarginalDensity₁_continuousBayesPosterior hL_fac hInt⟩

/-- Negative sharpness benchmark on `Fin 2`: dropping positive definiteness of $R$ (even when
$P \succ 0$ and both $R$ and $H P H^\top + R$ are symmetric and invertible) refutes Loewner
covariance reduction `(P - kalmanMeasUpdateCov H R P).PosSemidef`. -/
theorem exists_not_posSemidef_sub_kalmanMeasUpdateCov_fin_two :
    ∃ (P H R : Matrix (Fin 2) (Fin 2) ℝ),
      P.PosDef ∧ R.IsSymm ∧ IsUnit R ∧ IsUnit (kalmanInnovCov H R P) ∧
      ¬ (P - kalmanMeasUpdateCov H R P).PosSemidef := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := 1; let H : Matrix (Fin 2) (Fin 2) ℝ := 1
  let R : Matrix (Fin 2) (Fin 2) ℝ := (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hInnov : kalmanInnovCov H R P = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, H, R] <;> norm_num
  have hR_unit : IsUnit R := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : R.det = 4 := by rw [Matrix.det_fin_two]; simp [R]; norm_num
    rw [hdet]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hneg_inv : (-(1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = -(1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    Matrix.inv_eq_left_inv (by simp)
  have hInnov_unit : IsUnit (kalmanInnovCov H R P) := by
    rw [hInnov, Matrix.isUnit_iff_isUnit_det]
    have hdet1 : (-(1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 1 := by simp [Matrix.det_neg]
    rw [hdet1]; exact isUnit_one
  refine ⟨P, H, R, Matrix.PosDef.one,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [R], hR_unit, hInnov_unit, ?_⟩
  intro hpsd
  have hsub : P - kalmanMeasUpdateCov H R P = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [kalmanMeasUpdateCov_eq_sub, sub_sub_cancel, kalmanFilterGain_eq_mul_inv_kalmanInnovCov,
      hInnov, hneg_inv]; simp [P, H]
  rw [hsub] at hpsd
  have hnn := hpsd.dotProduct_mulVec_nonneg (![1, 0] : Fin 2 → ℝ)
  simp [Fin.sum_univ_two, dotProduct, Matrix.mulVec] at hnn; linarith

/-- Negative sharpness benchmark on `Fin 2`: omitting `0 < continuousBayesEvidence p L` allows a
positive-definite Gaussian prior density $p$ and nonnegative likelihood $L \equiv 0$ with
`∫ x, continuousBayesPosterior p L x ∂volume ≠ 1`. -/
theorem exists_not_integral_continuousBayesPosterior_eq_one_fin_two :
    ∃ (p L : EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ x, 0 < p x) ∧ Integrable p volume ∧ (∀ x, 0 ≤ L x) ∧
      Integrable (fun x ↦ L x * p x) volume ∧
      ∫ x, continuousBayesPosterior p L x ∂volume ≠ 1 := by
  let p := multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin 2)) finTwoCoupledPriorCov
  refine ⟨p, 0, fun x ↦ multivariateGaussianPDFReal_pos posDef_finTwoCoupledPriorCov.det_pos 0 x,
    integrable_multivariateGaussianPDFReal posDef_finTwoCoupledPriorCov 0,
    fun _ ↦ le_rfl, by simp, ?_⟩
  simp [continuousBayesPosterior_apply]
end FinTwoBenchmarks

end PaperLib.ProbabilityTheory
