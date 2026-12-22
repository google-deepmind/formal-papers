module

public import PaperLib.Probability.HypoellipticDiffusion.ObservableGrowth
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Gaussian Reference Measures, Relative Entropy, and Stein–Fisher Bounds

This module develops homogeneous Gaussian product reference densities and measures on
finite-coordinate Euclidean spaces, Kullback–Leibler relative entropy and Kipnis–Landim variational
inequalities, coordinate and tilted Fisher information functionals, and multivariate Gaussian Stein
integration-by-parts and Stein–Fisher covariance bounds.

## Main declarations

- `ProbabilityTheory.gaussianRefDensity`, `ProbabilityTheory.gaussianRefMeasure`,
  `ProbabilityTheory.gaussianRefRatio`, `ProbabilityTheory.relativeEntropy`,
  `ProbabilityTheory.coordFisherInfo`, `ProbabilityTheory.tiltedCoordFisherInfo`: homogeneous
  Gaussian product densities, measures, likelihood ratios, relative entropy, and coordinate / tilted
  Fisher information functionals.
- `ProbabilityTheory.klDiv_withDensity_eq_ofReal_relativeEntropy`,
  `ProbabilityTheory.relativeEntropy_eq_zero_iff_ae_eq_one`,
  `ProbabilityTheory.integral_le_inv_mul_log_integral_exp_add_relativeEntropy`,
  `ProbabilityTheory.integral_halfSumSq_mul_le_of_relativeEntropy`: Kullback–Leibler divergence
  identification, strict positivity characterization, Kipnis–Landim variational inequality, and
  Gaussian quadratic-energy bound.
- `ProbabilityTheory.integral_eval_mul_eq_mul_integral_coordPartial_gaussianRefMeasure`,
  `ProbabilityTheory.integrable_and_integral_coordOrnsteinUhlenbeck_eq_zero`,
  `ProbabilityTheory.integrable_and_integral_rotation_eq_zero`,
  `ProbabilityTheory.abs_integral_eval_mul_le_coordFisherInfo`,
  `ProbabilityTheory.abs_integral_eval_mul_le_tiltedFisherInfo`: multivariate Gaussian Stein
  integration by parts, Ornstein–Uhlenbeck and antisymmetric rotation annihilation, and coordinate /
  tilted Stein–Fisher covariance bounds.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal

namespace ProbabilityTheory

section GaussianReferenceEntropyAndFisher

/-- Homogeneous zero-mean Gaussian product density $g_T(x) = \prod_{i \in \iota} \frac{1}{\sqrt{2\pi
T}} \exp(-x_i^2 / (2T))$ on $\iota \to \mathbb{R}$ at variance $T \in \mathbb{R}_{\ge 0}$. -/
noncomputable def gaussianRefDensity (ι : Type*) [Fintype ι] (T : ℝ≥0) (x : ι → ℝ) : ℝ :=
  ∏ i : ι, gaussianPDFReal 0 T (x i)

/-- Pointwise evaluation of `ProbabilityTheory.gaussianRefDensity`. -/
@[simp, grind =] lemma gaussianRefDensity_apply (ι : Type*) [Fintype ι] (T : ℝ≥0) (x : ι → ℝ) :
    gaussianRefDensity ι T x = ∏ i : ι, gaussianPDFReal 0 T (x i) := rfl

/-- Function-level definitional equation for `ProbabilityTheory.gaussianRefDensity`. -/
lemma gaussianRefDensity_def (ι : Type*) [Fintype ι] (T : ℝ≥0) :
    gaussianRefDensity ι T = fun x ↦ ∏ i : ι, gaussianPDFReal 0 T (x i) := rfl

/-- Strict positivity $g_T(x) > 0$ of `ProbabilityTheory.gaussianRefDensity` when $T \ne 0$. -/
theorem gaussianRefDensity_pos {ι : Type*} [Fintype ι] {T : ℝ≥0} (hT : T ≠ 0) (x : ι → ℝ) :
    0 < gaussianRefDensity ι T x := Finset.prod_pos fun i _ ↦ gaussianPDFReal_pos 0 T (x i) hT

/-- Nonnegativity $0 \le g_T(x)$ of `ProbabilityTheory.gaussianRefDensity`. -/
theorem gaussianRefDensity_nonneg {ι : Type*} [Fintype ι] (T : ℝ≥0) (x : ι → ℝ) :
    0 ≤ gaussianRefDensity ι T x := Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg 0 T (x i)

/-- Smoothness $g_T \in C^\infty(\iota \to \mathbb{R})$ of `ProbabilityTheory.gaussianRefDensity`
for every variance $T \in \mathbb{R}_{\ge 0}$. -/
theorem contDiff_gaussianRefDensity {ι : Type*} [Fintype ι] (T : ℝ≥0) :
    ContDiff ℝ ∞ (gaussianRefDensity ι T) :=
  contDiff_prod fun i _ ↦
    (TauCeti.Probability.contDiff_gaussianPDFReal 0 T).comp (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i)

/-- Gibbs–Boltzmann representation $g_T(x) = (2\pi T)^{-|\iota|/2} \exp(-\mathcal{Q}(x) / T)$ of
`ProbabilityTheory.gaussianRefDensity` for $T \ne 0$. -/
theorem gaussianRefDensity_eq_exp_halfSumSq {ι : Type*} [Fintype ι] {T : ℝ≥0} (hT : T ≠ 0)
    (x : ι → ℝ) : gaussianRefDensity ι T x =
      (2 * Real.pi * (T : ℝ)) ^ (-(Fintype.card ι : ℝ) / 2) *
        Real.exp (-halfSumSq x / (T : ℝ)) := by
  have hT_pos : 0 < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT)
  have hA_pos : 0 < 2 * Real.pi * (T : ℝ) := by positivity
  rw [gaussianRefDensity_apply]; simp_rw [gaussianPDFReal, sub_zero]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]; congr 1
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hA_pos.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hA_pos.le]; congr 1; ring
  · congr 1; rw [halfSumSq_apply]
    have hsum : (∑ i : ι, -(x i) ^ 2 / (2 * (T : ℝ))) =
        (-(1 / (2 * (T : ℝ)))) * ∑ i : ι, (x i) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]; ring

/-- Homogeneous zero-mean Gaussian product reference measure $\nu_T = \bigotimes_{i \in \iota}
\mathcal{N}(0, T)$ on $\iota \to \mathbb{R}$. -/
noncomputable def gaussianRefMeasure (ι : Type*) [Fintype ι] (T : ℝ≥0) : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι ↦ gaussianReal 0 T

/-- Definitional equation for `ProbabilityTheory.gaussianRefMeasure` as a product measure. -/
@[grind =] lemma gaussianRefMeasure_def (ι : Type*) [Fintype ι] (T : ℝ≥0) :
    gaussianRefMeasure ι T = Measure.pi fun _ : ι ↦ gaussianReal 0 T := rfl

/-- The homogeneous Gaussian product measure $\nu_T$ is a probability measure on $\iota \to
\mathbb{R}$. -/
instance instIsProbabilityMeasureGaussianRefMeasure (ι : Type*) [Fintype ι] (T : ℝ≥0) :
    IsProbabilityMeasure (gaussianRefMeasure ι T) := by
  rw [gaussianRefMeasure_def]; infer_instance

/-- Under $\nu_T$, each coordinate evaluation $x \mapsto x_i$ has law $\mathcal{N}(0, T)$. -/
theorem hasLaw_eval_gaussianRefMeasure {ι : Type*} [Fintype ι] (T : ℝ≥0) (i : ι) :
    HasLaw (fun x : ι → ℝ ↦ x i) (gaussianReal 0 T) (gaussianRefMeasure ι T) where
  aemeasurable := (measurable_pi_apply i).aemeasurable
  map_eq := by
    simpa [gaussianRefMeasure_def] using
      (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 T) i).map_eq

/-- Zero mean $\int x_i \, d\nu_T(x) = 0$ of every coordinate under $\nu_T$. -/
@[simp] theorem integral_eval_gaussianRefMeasure {ι : Type*} [Fintype ι] (T : ℝ≥0) (i : ι) :
    ∫ x, x i ∂(gaussianRefMeasure ι T) = 0 := by
  have hlaw := hasLaw_eval_gaussianRefMeasure T i
  have hm := integral_map hlaw.aemeasurable measurable_id.aestronglyMeasurable
  rw [hlaw.map_eq] at hm; exact hm.symm.trans (by simp)

/-- Second moment $\int x_i^2 \, d\nu_T(x) = T$ of every coordinate under $\nu_T$. -/
@[simp] theorem integral_eval_sq_gaussianRefMeasure {ι : Type*} [Fintype ι] (T : ℝ≥0) (i : ι) :
    ∫ x, (x i) ^ 2 ∂(gaussianRefMeasure ι T) = T := by
  have hlaw := hasLaw_eval_gaussianRefMeasure T i
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := T)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  have hm := integral_map hlaw.aemeasurable (continuous_pow 2).aestronglyMeasurable
  rw [hlaw.map_eq] at hm; exact hm.symm.trans (by simpa using hvar)

/-- Every a.e.-strongly measurable polynomial-growth function on $\iota \to \mathbb{R}$ is
integrable with respect to `ProbabilityTheory.gaussianRefMeasure`. -/
theorem integrable_gaussianRefMeasure_of_aestronglyMeasurable_of_hasPolynomialGrowth
    {ι : Type*} [Fintype ι] (T : ℝ≥0) {F : (ι → ℝ) → ℝ}
    (hF_meas : AEStronglyMeasurable F (gaussianRefMeasure ι T))
    (hF_poly : HasPolynomialGrowth F) : Integrable F (gaussianRefMeasure ι T) := by
  rw [hasPolynomialGrowth_iff] at hF_poly
  obtain ⟨C, k, _, hb⟩ := hF_poly
  let μ := gaussianRefMeasure ι T
  have hcoord : ∀ i : ι, MemLp (fun x : ι → ℝ ↦ x i) k μ := fun i ↦
    (memLp_id_gaussianReal' (μ := 0) (v := T) k (ENNReal.natCast_ne_top k)).comp_measurePreserving
      (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 T) i)
  have hsum := memLp_finsetSum Finset.univ fun i _ ↦ (hcoord i).norm
  have hpow : Integrable (fun x : ι → ℝ ↦ ‖x‖ ^ k) μ := by
    refine hsum.integrable_norm_pow'.mono' (continuous_norm.pow k).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) k),
      Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg (x i))]
    exact pow_le_pow_left₀ (norm_nonneg x) ((pi_norm_le_iff_of_nonneg
      (Finset.sum_nonneg fun i _ ↦ norm_nonneg (x i))).mpr fun i ↦
        Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j)) (Finset.mem_univ i)) k
  exact (((integrable_const (1 : ℝ)).add hpow).const_mul C).mono' hF_meas (ae_of_all _ hb)

/-- Every Borel measurable polynomial-growth function on $\iota \to \mathbb{R}$ is integrable with
respect to `ProbabilityTheory.gaussianRefMeasure`. -/
theorem integrable_gaussianRefMeasure_of_measurable_of_hasPolynomialGrowth {ι : Type*} [Fintype ι]
    (T : ℝ≥0) {F : (ι → ℝ) → ℝ} (hF_meas : Measurable F) (hF_poly : HasPolynomialGrowth F) :
    Integrable F (gaussianRefMeasure ι T) :=
  integrable_gaussianRefMeasure_of_aestronglyMeasurable_of_hasPolynomialGrowth T
    hF_meas.aestronglyMeasurable hF_poly

/-- Every continuous polynomial-growth observable on $\iota \to \mathbb{R}$ is integrable with
respect to `ProbabilityTheory.gaussianRefMeasure`. -/
theorem integrable_gaussianRefMeasure_of_hasPolynomialGrowth {ι : Type*} [Fintype ι]
    (T : ℝ≥0) {F : (ι → ℝ) → ℝ} (hF_cont : Continuous F) (hF_poly : HasPolynomialGrowth F) :
    Integrable F (gaussianRefMeasure ι T) :=
  integrable_gaussianRefMeasure_of_aestronglyMeasurable_of_hasPolynomialGrowth T
    hF_cont.aestronglyMeasurable hF_poly

/-- Expectation $\int \mathcal{Q}(x) \, d\nu_T(x) = \frac{1}{2} |\iota| T$ of
`ProbabilityTheory.halfSumSq` under `ProbabilityTheory.gaussianRefMeasure`. -/
theorem integral_halfSumSq_gaussianRefMeasure {ι : Type*} [Fintype ι] (T : ℝ≥0) :
    ∫ x, halfSumSq x ∂(gaussianRefMeasure ι T) = (1 / 2 : ℝ) * ((Fintype.card ι : ℝ) * T) := by
  rw [halfSumSq_def, integral_const_mul,
    integral_finsetSum Finset.univ (fun i _ ↦ integrable_gaussianRefMeasure_of_hasPolynomialGrowth
      T (isAdmissibleObservable_eval_sq i).contDiff.continuous
        (isAdmissibleObservable_eval_sq i).hasPolynomialGrowth)]
  simp_rw [integral_eval_sq_gaussianRefMeasure]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Explicit Lebesgue density representation $\nu_T = g_T(x) \, dx$ of
`ProbabilityTheory.gaussianRefMeasure` when $T \ne 0$. -/
theorem gaussianRefMeasure_eq_withDensity {ι : Type*} [Fintype ι] {T : ℝ≥0} (hT : T ≠ 0) :
    gaussianRefMeasure ι T =
      (volume : Measure (ι → ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal (gaussianRefDensity ι T x)) := by
  rw [gaussianRefMeasure_def]; simp_rw [gaussianReal_of_var_ne_zero 0 hT]
  have hsf : SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 T)) := by
    rw [← gaussianReal_of_var_ne_zero 0 hT]; infer_instance
  have : ∀ _ : ι, SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 T)) := fun _ ↦ hsf
  rw [TauCeti.pi_withDensity (fun _ : ι ↦ (volume : Measure ℝ))
    (fun _ ↦ measurable_gaussianPDF 0 T)]
  change _ = (volume : Measure (ι → ℝ)).withDensity _; congr 1 with x
  rw [gaussianRefDensity_apply, ENNReal.ofReal_prod_of_nonneg fun i _ ↦
    gaussianPDFReal_nonneg 0 T (x i)]; rfl

/-- Likelihood ratio $h_{T_-, T_+}(x) = g_{T_-}(x) / g_{T_+}(x)$ between homogeneous Gaussian
product reference densities at temperatures $T_-$ and $T_+$. -/
noncomputable def gaussianRefRatio (ι : Type*) [Fintype ι] (TMinus TPlus : ℝ≥0) (x : ι → ℝ) : ℝ :=
  gaussianRefDensity ι TMinus x / gaussianRefDensity ι TPlus x

/-- Pointwise evaluation of `ProbabilityTheory.gaussianRefRatio`. -/
@[simp, grind =]
lemma gaussianRefRatio_apply (ι : Type*) [Fintype ι] (TMinus TPlus : ℝ≥0) (x : ι → ℝ) :
    gaussianRefRatio ι TMinus TPlus x =
      gaussianRefDensity ι TMinus x / gaussianRefDensity ι TPlus x := rfl

/-- Function-level definitional equation for `ProbabilityTheory.gaussianRefRatio`. -/
lemma gaussianRefRatio_def (ι : Type*) [Fintype ι] (TMinus TPlus : ℝ≥0) :
    gaussianRefRatio ι TMinus TPlus =
      fun x ↦ gaussianRefDensity ι TMinus x / gaussianRefDensity ι TPlus x := rfl

/-- Strict positivity of `ProbabilityTheory.gaussianRefRatio` when $T_- \ne 0$ and $T_+ \ne 0$. -/
theorem gaussianRefRatio_pos {ι : Type*} [Fintype ι] {TMinus TPlus : ℝ≥0}
    (hTm : TMinus ≠ 0) (hTp : TPlus ≠ 0) (x : ι → ℝ) : 0 < gaussianRefRatio ι TMinus TPlus x :=
  div_pos (gaussianRefDensity_pos hTm x) (gaussianRefDensity_pos hTp x)

/-- Smoothness $h_{T_-, T_+} \in C^\infty(\iota \to \mathbb{R})$ of
`ProbabilityTheory.gaussianRefRatio` when $T_+ \ne 0$. -/
theorem contDiff_gaussianRefRatio {ι : Type*} [Fintype ι] (TMinus : ℝ≥0) {TPlus : ℝ≥0}
    (hTp : TPlus ≠ 0) : ContDiff ℝ ∞ (gaussianRefRatio ι TMinus TPlus) :=
  (contDiff_gaussianRefDensity TMinus).div (contDiff_gaussianRefDensity TPlus) fun x ↦
    (gaussianRefDensity_pos hTp x).ne'

private lemma measurable_ofReal_gaussianRefDensity {ι : Type*} [Fintype ι] (T : ℝ≥0) :
    Measurable (fun x : ι → ℝ ↦ ENNReal.ofReal (gaussianRefDensity ι T x)) :=
  (contDiff_gaussianRefDensity T).continuous.measurable.ennreal_ofReal

private lemma toReal_ofReal_gaussianRefDensity_eq_mul_ratio {ι : Type*} [Fintype ι]
    (TMinus : ℝ≥0) {TPlus : ℝ≥0} (hTp : TPlus ≠ 0) (x : ι → ℝ) :
    (ENNReal.ofReal (gaussianRefDensity ι TMinus x)).toReal =
      gaussianRefRatio ι TMinus TPlus x *
        (ENNReal.ofReal (gaussianRefDensity ι TPlus x)).toReal := by
  rw [ENNReal.toReal_ofReal (gaussianRefDensity_nonneg TMinus x),
    ENNReal.toReal_ofReal (gaussianRefDensity_nonneg TPlus x), gaussianRefRatio_apply]
  exact (div_mul_cancel₀ _ (gaussianRefDensity_pos hTp x).ne').symm

/-- Change-of-reference-measure identity $\int G \, d\nu_{T_-} = \int G \, h_{T_-, T_+} \,
d\nu_{T_+}$ between Gaussian product reference measures at positive temperatures $T_- \ne 0$ and
$T_+ \ne 0$. -/
theorem integral_gaussianRefMeasure_eq_integral_mul_ratio {ι : Type*} [Fintype ι]
    {TMinus TPlus : ℝ≥0} (hTm : TMinus ≠ 0) (hTp : TPlus ≠ 0) (G : (ι → ℝ) → ℝ) :
    ∫ x, G x ∂(gaussianRefMeasure ι TMinus) =
      ∫ x, G x * gaussianRefRatio ι TMinus TPlus x ∂(gaussianRefMeasure ι TPlus) := by
  rw [gaussianRefMeasure_eq_withDensity hTm, gaussianRefMeasure_eq_withDensity hTp,
    integral_withDensity_eq_integral_toReal_smul (measurable_ofReal_gaussianRefDensity TMinus)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (measurable_ofReal_gaussianRefDensity TPlus)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  rw [toReal_ofReal_gaussianRefDensity_eq_mul_ratio TMinus hTp x, smul_eq_mul, smul_eq_mul]; ring

/-- Integrability transfer $\int |G| \, d\nu_{T_-} < \infty \iff \int |G \, h_{T_-, T_+}| \,
d\nu_{T_+} < \infty$ between Gaussian product reference measures at positive temperatures. -/
theorem integrable_gaussianRefMeasure_iff_mul_ratio {ι : Type*} [Fintype ι]
    {TMinus TPlus : ℝ≥0} (hTm : TMinus ≠ 0) (hTp : TPlus ≠ 0) (G : (ι → ℝ) → ℝ) :
    Integrable G (gaussianRefMeasure ι TMinus) ↔
      Integrable (fun x ↦ G x * gaussianRefRatio ι TMinus TPlus x)
        (gaussianRefMeasure ι TPlus) := by
  rw [gaussianRefMeasure_eq_withDensity hTm, gaussianRefMeasure_eq_withDensity hTp,
    integrable_withDensity_iff (measurable_ofReal_gaussianRefDensity TMinus)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integrable_withDensity_iff (measurable_ofReal_gaussianRefDensity TPlus)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [toReal_ofReal_gaussianRefDensity_eq_mul_ratio TMinus hTp x, mul_assoc]

/-- Relative entropy (Kullback–Leibler functional) $H_\nu(f) = \int f \log f \, d\nu$ of a density
$f : \Omega \to \mathbb{R}$ with respect to a reference measure $\nu$. -/
noncomputable def relativeEntropy {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (f : Ω → ℝ) : ℝ :=
  ∫ x, f x * Real.log (f x) ∂ν

/-- Evaluation of `ProbabilityTheory.relativeEntropy` at a density `f`. -/
@[grind =] lemma relativeEntropy_apply {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (f : Ω → ℝ) :
    relativeEntropy ν f = ∫ x, f x * Real.log (f x) ∂ν := rfl

/-- Function-level definitional equation for `ProbabilityTheory.relativeEntropy`. -/
lemma relativeEntropy_def {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) :
    relativeEntropy ν = fun f ↦ ∫ x, f x * Real.log (f x) ∂ν := rfl

/-- The constant unit density $f \equiv 1$ has zero relative entropy under any measure $\nu$. -/
@[simp] lemma relativeEntropy_one {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) :
    relativeEntropy ν (fun _ ↦ 1) = 0 := by simp [relativeEntropy_apply]

private lemma integrable_of_integral_eq_one {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {f : Ω → ℝ} (hf_mass : ∫ x, f x ∂ν = 1) : Integrable f ν := by
  by_contra hni; rw [integral_undef hni] at hf_mass; exact zero_ne_one hf_mass

/-- Identification of `InformationTheory.klDiv` for a `withDensity` probability measure with
`ENNReal.ofReal` of `ProbabilityTheory.relativeEntropy` for any $\nu$-almost everywhere nonnegative
unit-mass density $f$. -/
theorem klDiv_withDensity_eq_ofReal_relativeEntropy {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {f : Ω → ℝ}
    (hf_nn : 0 ≤ᵐ[ν] f) (hflog_int : Integrable (fun x ↦ f x * Real.log (f x)) ν)
    (hf_mass : ∫ x, f x ∂ν = 1) :
    InformationTheory.klDiv (ν.withDensity (fun x ↦ ENNReal.ofReal (f x))) ν =
      ENNReal.ofReal (relativeEntropy ν f) := by
  have hf_int : Integrable f ν := integrable_of_integral_eq_one hf_mass
  let μ : Measure Ω := ν.withDensity (fun x ↦ ENNReal.ofReal (f x))
  have : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn, hf_mass, ENNReal.ofReal_one]⟩
  have hμν : μ ≪ ν := withDensity_absolutelyContinuous ν _
  have hrn : (fun x ↦ (μ.rnDeriv ν x).toReal) =ᵐ[ν] f := by
    filter_upwards [Measure.rnDeriv_withDensity₀ ν hf_int.aemeasurable.ennreal_ofReal,
      hf_nn] with x hx hfx
    rw [hx, ENNReal.toReal_ofReal hfx]
  have hkl_rn : (fun x ↦ InformationTheory.klFun (μ.rnDeriv ν x).toReal) =ᵐ[ν]
      fun x ↦ InformationTheory.klFun (f x) :=
    hrn.mono fun _ hx ↦ congrArg InformationTheory.klFun hx
  have hklf_int : Integrable (fun x ↦ InformationTheory.klFun (f x)) ν :=
    (hflog_int.add (integrable_const 1)).sub hf_int
  have hllr_int : Integrable (llr μ ν) μ :=
    (InformationTheory.integrable_klFun_rnDeriv_iff hμν).mp (hklf_int.congr hkl_rn.symm)
  rw [InformationTheory.klDiv_eq_integral_klFun, ite_eq_left ⟨hμν, hllr_int⟩,
    integral_congr_ae hkl_rn]; congr 1; simp_rw [InformationTheory.klFun_apply]
  have hsub := integral_sub (hflog_int.add (integrable_const (1 : ℝ))) hf_int
  have hadd := integral_add hflog_int (integrable_const (1 : ℝ))
  dsimp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
  rw [hsub, hadd, integral_const, probReal_univ, smul_eq_mul, one_mul, hf_mass,
    add_sub_cancel_right, relativeEntropy_apply]

/-- Nonnegativity $0 \le H_\nu(f)$ of `ProbabilityTheory.relativeEntropy` for any $\nu$-almost
everywhere nonnegative unit-mass density $f$ with $\int f \, d\nu = 1$ and $f \log f \in L^1(\nu)$
under a probability measure $\nu$. -/
theorem relativeEntropy_nonneg_of_integral_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {f : Ω → ℝ}
    (hf_nn : 0 ≤ᵐ[ν] f) (hflog_int : Integrable (fun x ↦ f x * Real.log (f x)) ν)
    (hf_mass : ∫ x, f x ∂ν = 1) : 0 ≤ relativeEntropy ν f := by
  have hf_int : Integrable f ν := integrable_of_integral_eq_one hf_mass
  have hpt : (fun x ↦ f x - 1) ≤ᵐ[ν] fun x ↦ f x * Real.log (f x) := hf_nn.mono fun x hfx ↦ by
    rcases eq_or_lt_of_le (hfx : 0 ≤ f x) with h0 | hpos
    · simp [← h0]
    · have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos); rw [Real.log_inv] at hlog
      have hm := mul_le_mul_of_nonneg_left (neg_le.mp hlog) hpos.le
      have hsub : f x * -((f x)⁻¹ - 1) = f x - 1 := by
        rw [neg_sub, mul_sub, mul_one, mul_inv_cancel₀ hpos.ne']
      linarith
  have hle : ∫ x, (f x - 1) ∂ν ≤ ∫ x, f x * Real.log (f x) ∂ν :=
    integral_mono_ae (hf_int.sub (integrable_const 1)) hflog_int hpt
  rwa [integral_sub hf_int (integrable_const 1), hf_mass, integral_const, probReal_univ,
    smul_eq_mul, one_mul, sub_self] at hle

/-- Strict positivity characterization of `ProbabilityTheory.relativeEntropy`: for a $\nu$-almost
everywhere nonnegative unit-mass density $f$ under a probability measure $\nu$, $H_\nu(f) = 0$ if
and only if $f = 1$ $\nu$-almost everywhere. -/
theorem relativeEntropy_eq_zero_iff_ae_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {f : Ω → ℝ}
    (hf_nn : 0 ≤ᵐ[ν] f) (hflog_int : Integrable (fun x ↦ f x * Real.log (f x)) ν)
    (hf_mass : ∫ x, f x ∂ν = 1) : relativeEntropy ν f = 0 ↔ f =ᵐ[ν] 1 := by
  refine ⟨fun h0 ↦ ?_, fun hae ↦ ?_⟩
  · have hf_int : Integrable f ν := integrable_of_integral_eq_one hf_mass
    let μ : Measure Ω := ν.withDensity (fun x ↦ ENNReal.ofReal (f x))
    have : IsProbabilityMeasure μ := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn, hf_mass, ENNReal.ofReal_one]⟩
    have hkl : InformationTheory.klDiv μ ν = 0 := by
      rw [klDiv_withDensity_eq_ofReal_relativeEntropy hf_nn hflog_int hf_mass, h0,
        ENNReal.ofReal_zero]
    have hμ_eq : ν.withDensity (fun x ↦ ENNReal.ofReal (f x)) =
        ν.withDensity (fun _ ↦ (1 : ℝ≥0∞)) := by
      change μ = ν.withDensity 1; rw [withDensity_one]
      exact InformationTheory.klDiv_eq_zero_iff.mp hkl
    have hae_enn :=
      (withDensity_eq_iff_of_sigmaFinite hf_int.aemeasurable.ennreal_ofReal
        (aemeasurable_const : AEMeasurable (fun _ : Ω ↦ (1 : ℝ≥0∞)) ν)).mp hμ_eq
    filter_upwards [hae_enn, hf_nn] with x hx hfx; rw [← ENNReal.ofReal_one] at hx
    exact (ENNReal.ofReal_eq_ofReal_iff hfx zero_le_one).mp hx
  · have hcongr : (fun x ↦ f x * Real.log (f x)) =ᵐ[ν] fun _ ↦ (0 : ℝ) :=
      hae.mono fun x hx ↦ by simp [hx]
    rw [relativeEntropy_apply, integral_congr_ae hcongr, integral_zero]

private lemma mul_le_exp_add_mul_log_sub {u v : ℝ} (hv : 0 ≤ v) :
    u * v ≤ Real.exp u + v * Real.log v - v := by
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · simp only [mul_zero, Real.log_zero, add_zero, sub_zero]; exact (Real.exp_pos u).le
  · have h := Real.add_one_le_exp (u - Real.log v)
    rw [Real.exp_sub, Real.exp_log hv_pos] at h; have hm := mul_le_mul_of_nonneg_right h hv_pos.le
    rw [add_mul, sub_mul, div_mul_cancel₀ _ hv_pos.ne', one_mul] at hm; linarith

/-- Kipnis–Landim variational relative-entropy inequality: for any probability measure $\nu$,
$\nu$-almost everywhere nonnegative unit-mass density $f$ with $\int f \, d\nu = 1$, observable $W :
\Omega \to \mathbb{R}$, and parameter $\alpha > 0$, assuming integrability of $W f$, $\exp(\alpha
W)$, and $f \log f$ under $\nu$, $\int W f \, d\nu \le \alpha^{-1} \bigl(\log \int \exp(\alpha W) \,
d\nu + H_\nu(f)\bigr)$. -/
theorem integral_le_inv_mul_log_integral_exp_add_relativeEntropy {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {f W : Ω → ℝ} {α : ℝ} (hα : 0 < α)
    (hf_nn : 0 ≤ᵐ[ν] f) (hf_mass : ∫ x, f x ∂ν = 1) (hWf_int : Integrable (fun x ↦ W x * f x) ν)
    (hexp_int : Integrable (fun x ↦ Real.exp (α * W x)) ν)
    (hflog_int : Integrable (fun x ↦ f x * Real.log (f x)) ν) : ∫ x, W x * f x ∂ν ≤
      α⁻¹ * (Real.log (∫ x, Real.exp (α * W x) ∂ν) + relativeEntropy ν f) := by
  have hf_int : Integrable f ν := integrable_of_integral_eq_one hf_mass
  set Z : ℝ := ∫ x, Real.exp (α * W x) ∂ν
  have hZ_pos : 0 < Z := integral_exp_pos hexp_int
  have hpt : (fun x ↦ (α * W x - Real.log Z) * f x) ≤ᵐ[ν]
      fun x ↦ Real.exp (α * W x) / Z + f x * Real.log (f x) - f x := hf_nn.mono fun x hfx ↦ by
    have hm := mul_le_exp_add_mul_log_sub (u := α * W x - Real.log Z) hfx
    rwa [Real.exp_sub, Real.exp_log hZ_pos] at hm
  have hlin : (fun x ↦ (α * W x - Real.log Z) * f x) =
      fun x ↦ α * (W x * f x) - Real.log Z * f x := by ext x; ring
  have hleft_int : Integrable (fun x ↦ (α * W x - Real.log Z) * f x) ν := by
    rw [hlin]; exact (hWf_int.const_mul α).sub (hf_int.const_mul (Real.log Z))
  have hright_int : Integrable (fun x ↦ Real.exp (α * W x) / Z + f x * Real.log (f x) - f x) ν :=
    ((hexp_int.div_const Z).add hflog_int).sub hf_int
  have hmono := integral_mono_ae hleft_int hright_int hpt
  have hleft_eq : ∫ x, (α * W x - Real.log Z) * f x ∂ν = α * (∫ x, W x * f x ∂ν) - Real.log Z := by
    rw [hlin, integral_sub (hWf_int.const_mul α) (hf_int.const_mul (Real.log Z)),
      integral_const_mul, integral_const_mul, hf_mass, mul_one]
  have hright_eq : ∫ x, (Real.exp (α * W x) / Z + f x * Real.log (f x) - f x) ∂ν =
      relativeEntropy ν f := by
    have hs := integral_sub ((hexp_int.div_const Z).add hflog_int) hf_int
    have ha := integral_add (hexp_int.div_const Z) hflog_int
    dsimp only [Pi.sub_apply, Pi.add_apply] at hs ha
    rw [hs, ha, integral_div, div_self hZ_pos.ne', relativeEntropy_apply, hf_mass]; ring
  rw [hleft_eq, hright_eq] at hmono
  have hm := mul_le_mul_of_nonneg_left
    (show α * ∫ x, W x * f x ∂ν ≤ Real.log Z + relativeEntropy ν f by linarith)
    (inv_nonneg.mpr hα.le)
  rwa [inv_mul_cancel_left₀ hα.ne'] at hm

private lemma integrable_and_integral_exp_sq_gaussianReal {T : ℝ≥0} (hT : T ≠ 0) :
    Integrable (fun u : ℝ ↦ Real.exp ((4 * (T : ℝ))⁻¹ * u ^ 2)) (gaussianReal 0 T) ∧
      ∫ u : ℝ, Real.exp ((4 * (T : ℝ))⁻¹ * u ^ 2) ∂(gaussianReal 0 T) = Real.sqrt 2 := by
  have hT_pos : 0 < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT)
  let b : ℝ := (4 * (T : ℝ))⁻¹; have hb : 0 < b := by positivity
  rw [gaussianReal_of_var_ne_zero 0 hT]; have hm := measurable_gaussianPDF 0 T
  have hlt : ∀ᵐ u ∂(volume : Measure ℝ), gaussianPDF 0 T u < ⊤ :=
    ae_of_all _ fun _ ↦ gaussianPDF_lt_top
  let c : ℝ := (Real.sqrt (2 * Real.pi * T))⁻¹
  have hprod : ∀ u : ℝ, gaussianPDFReal 0 T u * Real.exp (b * u ^ 2) =
      c * Real.exp (-b * u ^ 2) := fun u ↦ by
    dsimp only [c, b]; rw [gaussianPDFReal, sub_zero, mul_assoc, ← Real.exp_add]
    congr 1; congr 1; field_simp; ring
  constructor
  · rw [integrable_withDensity_iff hm hlt]
    have hbase : Integrable (fun u : ℝ ↦ c * Real.exp (-b * u ^ 2)) volume :=
      (integrable_exp_neg_mul_sq hb).const_mul c
    exact hbase.congr (ae_of_all _ fun u ↦ by
      dsimp only; rw [toReal_gaussianPDF, mul_comm (Real.exp _), hprod u])
  · rw [integral_withDensity_eq_integral_toReal_smul hm hlt]
    have heq : (fun u : ℝ ↦ (gaussianPDF 0 T u).toReal • Real.exp (b * u ^ 2)) =
        fun u : ℝ ↦ c * Real.exp (-b * u ^ 2) := by
      ext u; rw [toReal_gaussianPDF, smul_eq_mul, hprod u]
    rw [heq, integral_const_mul, integral_gaussian b]; dsimp only [c, b]
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]; congr 1; field_simp; ring

/-- Gaussian quadratic-energy relative-entropy bound: for any finite index type $\iota$, positive
temperature $T \ne 0$, and $\nu_T$-almost everywhere nonnegative unit-mass density $f$ relative to
$\nu_T = \bigotimes_{i \in \iota} \mathcal{N}(0, T)$, $\int \mathcal{Q}(x) f(x) \, d\nu_T(x) \le T
|\iota| \log 2 + 2 T H_{\nu_T}(f)$. -/
theorem integral_halfSumSq_mul_le_of_relativeEntropy {ι : Type*} [Fintype ι] {T : ℝ≥0}
    (hT : T ≠ 0) {f : (ι → ℝ) → ℝ} (hf_nn : 0 ≤ᵐ[gaussianRefMeasure ι T] f)
    (hf_mass : ∫ x, f x ∂(gaussianRefMeasure ι T) = 1)
    (hQf_int : Integrable (fun x ↦ halfSumSq x * f x) (gaussianRefMeasure ι T))
    (hflog_int : Integrable (fun x ↦ f x * Real.log (f x)) (gaussianRefMeasure ι T)) :
    ∫ x, halfSumSq x * f x ∂(gaussianRefMeasure ι T) ≤
      (T : ℝ) * (Fintype.card ι : ℝ) * Real.log 2 +
        2 * (T : ℝ) * relativeEntropy (gaussianRefMeasure ι T) f := by
  have hT_pos : 0 < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT)
  let α : ℝ := (2 * (T : ℝ))⁻¹; have hα_pos : 0 < α := by positivity
  have hα2 : α * (1 / 2 : ℝ) = (4 * (T : ℝ))⁻¹ := by dsimp only [α]; ring
  obtain ⟨h1d_int, h1d_eq⟩ := integrable_and_integral_exp_sq_gaussianReal hT
  have hexp_eq : (fun x : ι → ℝ ↦ Real.exp (α * halfSumSq x)) =
      fun x : ι → ℝ ↦ ∏ i : ι, Real.exp ((4 * (T : ℝ))⁻¹ * (x i) ^ 2) := by
    ext x; rw [halfSumSq_apply, ← mul_assoc, hα2, Finset.mul_sum, Real.exp_sum]
  have hexp_int : Integrable (fun x : ι → ℝ ↦ Real.exp (α * halfSumSq x))
      (gaussianRefMeasure ι T) := by
    rw [hexp_eq, gaussianRefMeasure_def]; exact Integrable.fintype_prod fun _ ↦ h1d_int
  have hexp_val : ∫ x : ι → ℝ, Real.exp (α * halfSumSq x) ∂(gaussianRefMeasure ι T) =
      (Real.sqrt 2) ^ Fintype.card ι := by
    rw [hexp_eq, gaussianRefMeasure_def, integral_fintype_prod_eq_prod
      (μ := fun _ : ι ↦ gaussianReal 0 T)
      (f := fun _ : ι ↦ fun u : ℝ ↦ Real.exp ((4 * (T : ℝ))⁻¹ * u ^ 2))]
    simp_rw [h1d_eq]; simp only [Finset.prod_const, Finset.card_univ]
  have hkl := integral_le_inv_mul_log_integral_exp_add_relativeEntropy hα_pos hf_nn
    hf_mass hQf_int hexp_int hflog_int
  rw [hexp_val, Real.log_pow, Real.log_sqrt zero_le_two,
    show α⁻¹ = 2 * (T : ℝ) by dsimp only [α]; rw [inv_inv]] at hkl
  linarith

/-- Coordinate Fisher information $\mathcal{I}_{i, \nu}(f) = \int \frac{(\partial_i f)^2}{f} \,
d\nu$ along coordinate $i \in \iota$. -/
noncomputable def coordFisherInfo {ι : Type*} [DecidableEq ι] (i : ι)
    (ν : Measure (ι → ℝ)) (f : (ι → ℝ) → ℝ) : ℝ := ∫ x, (coordPartial i f x) ^ 2 / f x ∂ν

/-- Evaluation of `ProbabilityTheory.coordFisherInfo` at a density `f`. -/
@[grind =] lemma coordFisherInfo_apply {ι : Type*} [DecidableEq ι] (i : ι)
    (ν : Measure (ι → ℝ)) (f : (ι → ℝ) → ℝ) :
    coordFisherInfo i ν f = ∫ x, (coordPartial i f x) ^ 2 / f x ∂ν := rfl

/-- Function-level definitional equation for `ProbabilityTheory.coordFisherInfo`. -/
lemma coordFisherInfo_def {ι : Type*} [DecidableEq ι] (i : ι) (ν : Measure (ι → ℝ)) :
    coordFisherInfo i ν = fun f ↦ ∫ x, (coordPartial i f x) ^ 2 / f x ∂ν := rfl

/-- Every constant function has vanishing coordinate Fisher information. -/
@[simp] lemma coordFisherInfo_const {ι : Type*} [DecidableEq ι] (i : ι)
    (ν : Measure (ι → ℝ)) (c : ℝ) : coordFisherInfo i ν (fun _ ↦ c) = 0 := by
  simp [coordFisherInfo_apply]

/-- The identically zero density has vanishing coordinate Fisher information. -/
@[simp, grind =] lemma coordFisherInfo_zero {ι : Type*} [DecidableEq ι] (i : ι)
    (ν : Measure (ι → ℝ)) : coordFisherInfo i ν 0 = 0 := by simp [coordFisherInfo_apply]

/-- Coordinate Fisher information with respect to the zero measure vanishes identically. -/
@[simp] lemma coordFisherInfo_zero_measure {ι : Type*} [DecidableEq ι] (i : ι)
    (f : (ι → ℝ) → ℝ) : coordFisherInfo i 0 f = 0 := by simp [coordFisherInfo_apply]

/-- Nonnegativity of `ProbabilityTheory.coordFisherInfo` for nonnegative densities $f \ge 0$. -/
theorem coordFisherInfo_nonneg {ι : Type*} [DecidableEq ι] (i : ι)
    (ν : Measure (ι → ℝ)) {f : (ι → ℝ) → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ coordFisherInfo i ν f :=
  integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) (hf x)

/-- Tilted coordinate Fisher information $\mathcal{I}_{i, T_-, T_+}(f) = \int \frac{(\partial_i (f /
h_{T_-, T_+}))^2}{f / h_{T_-, T_+}} \, d\nu_{T_-}$ measuring thermal dissipation at temperature
$T_-$ of a density $f$ specified relative to $\nu_{T_+}$. -/
noncomputable def tiltedCoordFisherInfo {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (TMinus TPlus : ℝ≥0) (f : (ι → ℝ) → ℝ) : ℝ :=
  coordFisherInfo i (gaussianRefMeasure ι TMinus)
    (fun x ↦ f x / gaussianRefRatio ι TMinus TPlus x)

/-- Evaluation of `ProbabilityTheory.tiltedCoordFisherInfo` at a density `f`. -/
@[simp, grind =] lemma tiltedCoordFisherInfo_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (TMinus TPlus : ℝ≥0) (f : (ι → ℝ) → ℝ) : tiltedCoordFisherInfo i TMinus TPlus f =
      coordFisherInfo i (gaussianRefMeasure ι TMinus)
        (fun x ↦ f x / gaussianRefRatio ι TMinus TPlus x) := rfl

/-- Function-level definitional equation for `ProbabilityTheory.tiltedCoordFisherInfo`. -/
lemma tiltedCoordFisherInfo_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (TMinus TPlus : ℝ≥0) : tiltedCoordFisherInfo i TMinus TPlus = fun f ↦
      coordFisherInfo i (gaussianRefMeasure ι TMinus)
        (fun x ↦ f x / gaussianRefRatio ι TMinus TPlus x) := rfl

/-- Nonnegativity of `ProbabilityTheory.tiltedCoordFisherInfo` for nonnegative densities $f \ge 0$.
-/
theorem tiltedCoordFisherInfo_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (TMinus TPlus : ℝ≥0) {f : (ι → ℝ) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ tiltedCoordFisherInfo i TMinus TPlus f :=
  coordFisherInfo_nonneg i _ fun x ↦ div_nonneg (hf x)
    (div_nonneg (gaussianRefDensity_nonneg TMinus x) (gaussianRefDensity_nonneg TPlus x))

end GaussianReferenceEntropyAndFisher

section GaussianSteinAndFisherBounds

private lemma integral_eval_mul_eq_mul_integral_coordPartial_fin {m : ℕ} (i : Fin m) (T : ℝ≥0)
    {F : (Fin m → ℝ) → ℝ}
    (hF_diff : ∀ x : Fin m → ℝ, Differentiable ℝ (fun t : ℝ ↦ F (Function.update x i t)))
    (hi1 : Integrable (coordPartial i F) (gaussianRefMeasure (Fin m) T))
    (hi2 : Integrable (fun x : Fin m → ℝ ↦ x i * F x) (gaussianRefMeasure (Fin m) T)) :
    ∫ x, x i * F x ∂(gaussianRefMeasure (Fin m) T) =
      (T : ℝ) * ∫ x, coordPartial i F x ∂(gaussianRefMeasure (Fin m) T) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [gaussianRefMeasure_def] at hi1 hi2 ⊢; let μ := fun _ : Fin (n + 1) ↦ gaussianReal 0 T
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
    have hmp : MeasurePreserving e
        ((gaussianReal 0 T).prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 T)) (Measure.pi μ) :=
      (measurePreserving_piFinSuccAbove μ i).symm
    have he_upd : ∀ (t : ℝ) (z : Fin n → ℝ) (s : ℝ),
        Function.update (e (t, z)) i s = e (s, z) := fun t z s ↦ by
      ext j; simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      by_cases hj : j = i
      · subst hj; simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; simp [Fin.succAbove_ne]
    have he_i : ∀ (t : ℝ) (z : Fin n → ℝ), e (t, z) i = t := fun t z ↦ by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    rw [← hmp.integral_comp', ← hmp.integral_comp']
    have hp1 : Integrable (fun p ↦ coordPartial i F (e p)) _ :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hi1
    have hp2 : Integrable (fun p ↦ e p i * F (e p)) _ :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hi2
    rw [integral_prod_symm _ hp2, integral_prod_symm _ hp1, ← integral_const_mul]
    refine integral_congr_ae ?_; filter_upwards [hp1.prod_left_ae, hp2.prod_left_ae] with z hz1 hz2
    have hcp : ∀ t : ℝ, coordPartial i F (e (t, z)) = deriv (fun s ↦ F (e (s, z))) t := fun t ↦ by
      simp only [coordPartial_eq_deriv_update, he_i]; congr 1; ext s; rw [he_upd]
    simp_rw [hcp, he_i] at hz1 hz2 ⊢
    have hdiff : Differentiable ℝ (fun s ↦ F (e (s, z))) := by
      rw [show (fun s ↦ F (e (s, z))) = fun s ↦ F (Function.update (e (0, z)) i s) from
        funext fun _ ↦ by rw [he_upd]]
      exact hF_diff (e (0, z))
    simpa only [sub_zero] using
      TauCeti.Probability.integral_sub_mul_eq_mul_integral_deriv_gaussianReal 0 T
        (fun s ↦ F (e (s, z))) hdiff (by simpa only [sub_zero] using hz2) hz1

private lemma coordPartial_piCongrLeft {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']
    (e : ι' ≃ ι) (i' : ι') (F : (ι → ℝ) → ℝ) (y : ι' → ℝ) :
    coordPartial i' (fun z : ι' → ℝ ↦ F (e.piCongrLeft (fun _ ↦ ℝ) z)) y =
      coordPartial (e i') F (e.piCongrLeft (fun _ ↦ ℝ) y) := by
  simp only [coordPartial_eq_deriv_update]
  have h1 : e.piCongrLeft (fun _ ↦ ℝ) y (e i') = y i' := by simp
  rw [h1]; congr 1; ext t; congr 1; ext j
  obtain ⟨k, rfl⟩ := e.surjective j
  by_cases hk : k = i'
  · subst hk; simp
  · simp [hk, e.injective.ne hk]

/-- Coordinate Gaussian Stein integration-by-parts identity $\int x_i F(x) \, d\nu_T(x) = T \int
\partial_i F(x) \, d\nu_T(x)$ on $\iota \to \mathbb{R}$, valid for every variance $T \in
\mathbb{R}_{\ge 0}$ (including $T = 0$). -/
theorem integral_eval_mul_eq_mul_integral_coordPartial_gaussianRefMeasure
    {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (T : ℝ≥0) {F : (ι → ℝ) → ℝ}
    (hF_diff : ∀ x : ι → ℝ, Differentiable ℝ (fun t : ℝ ↦ F (Function.update x i t)))
    (hi1 : Integrable (coordPartial i F) (gaussianRefMeasure ι T))
    (hi2 : Integrable (fun x : ι → ℝ ↦ x i * F x) (gaussianRefMeasure ι T)) :
    ∫ x, x i * F x ∂(gaussianRefMeasure ι T) =
      (T : ℝ) * ∫ x, coordPartial i F x ∂(gaussianRefMeasure ι T) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let em := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e
  have hmp : MeasurePreserving em (gaussianRefMeasure (Fin (Fintype.card ι)) T)
      (gaussianRefMeasure ι T) := measurePreserving_piCongrLeft (fun _ : ι ↦ gaussianReal 0 T) e
  let i' : Fin (Fintype.card ι) := e.symm i; have hei' : e i' = i := e.apply_symm_apply i
  rw [← hmp.integral_comp', ← hmp.integral_comp']
  have hem_coe : ∀ y, em y = e.piCongrLeft (fun _ ↦ ℝ) y := fun _ ↦ rfl
  have hcp_eq : (fun y ↦ coordPartial i F (em y)) = coordPartial i' (fun y ↦ F (em y)) :=
    funext fun y ↦ by simp only [hem_coe, ← hei']; exact (coordPartial_piCongrLeft e i' F y).symm
  have hmul_eq : (fun y ↦ em y i * F (em y)) = fun y ↦ y i' * F (em y) :=
    funext fun y ↦ by simp [hem_coe, ← hei']
  have hf1 : Integrable (coordPartial i' (fun y ↦ F (em y)))
      (gaussianRefMeasure (Fin (Fintype.card ι)) T) := by
    rw [← hcp_eq]; exact (hmp.integrable_comp_emb em.measurableEmbedding).mpr hi1
  have hf2 : Integrable (fun y ↦ y i' * F (em y))
      (gaussianRefMeasure (Fin (Fintype.card ι)) T) := by
    rw [← hmul_eq]; exact (hmp.integrable_comp_emb em.measurableEmbedding).mpr hi2
  have hdiff' : ∀ y : Fin (Fintype.card ι) → ℝ,
      Differentiable ℝ (fun t : ℝ ↦ F (em (Function.update y i' t))) := fun y ↦ by
    have hfun : (fun t : ℝ ↦ F (em (Function.update y i' t))) =
        fun t : ℝ ↦ F (Function.update (em y) i t) := funext fun t ↦ congrArg F <| funext fun j ↦ by
      obtain ⟨k, rfl⟩ := e.surjective j
      by_cases hk : k = i'
      · subst hk; simp [hem_coe, ← hei']
      · simp [hem_coe, hk, ← hei', e.injective.ne hk]
    rw [hfun]; exact hF_diff (em y)
  simp_rw [hcp_eq, hmul_eq]
  exact integral_eval_mul_eq_mul_integral_coordPartial_fin i' T hdiff' hf1 hf2

/-- Divided coordinate Gaussian Stein identity $\int \partial_i F(x) \, d\nu_T(x) = T^{-1} \int x_i
F(x) \, d\nu_T(x)$ for $T \ne 0$. -/
theorem integral_coordPartial_gaussianRefMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) {T : ℝ≥0} (hT : T ≠ 0) {F : (ι → ℝ) → ℝ}
    (hF_diff : ∀ x : ι → ℝ, Differentiable ℝ (fun t : ℝ ↦ F (Function.update x i t)))
    (hi1 : Integrable (coordPartial i F) (gaussianRefMeasure ι T))
    (hi2 : Integrable (fun x : ι → ℝ ↦ x i * F x) (gaussianRefMeasure ι T)) :
    ∫ x, coordPartial i F x ∂(gaussianRefMeasure ι T) =
      (T : ℝ)⁻¹ * ∫ x, x i * F x ∂(gaussianRefMeasure ι T) := by
  rw [integral_eval_mul_eq_mul_integral_coordPartial_gaussianRefMeasure i T hF_diff hi1 hi2,
    inv_mul_cancel_left₀ (NNReal.coe_ne_zero.mpr hT)]

/-- Divided coordinate Gaussian Stein identity for globally differentiable observables when $T \ne
0$. -/
theorem integral_coordPartial_of_differentiable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) {T : ℝ≥0} (hT : T ≠ 0) {F : (ι → ℝ) → ℝ} (hF_diff : Differentiable ℝ F)
    (hi1 : Integrable (coordPartial i F) (gaussianRefMeasure ι T))
    (hi2 : Integrable (fun x : ι → ℝ ↦ x i * F x) (gaussianRefMeasure ι T)) :
    ∫ x, coordPartial i F x ∂(gaussianRefMeasure ι T) =
      (T : ℝ)⁻¹ * ∫ x, x i * F x ∂(gaussianRefMeasure ι T) :=
  integral_coordPartial_gaussianRefMeasure i hT
    (fun x ↦ hF_diff.comp (differentiable_update_coord x i)) hi1 hi2

/-- Every admissible observable $F \in \mathcal{P}^\infty(\iota \to \mathbb{R})$ has integrable
Ornstein–Uhlenbeck action $\mathcal{O}_{i, T} F$ with zero expectation under $\nu_T$, for all $T \in
\mathbb{R}_{\ge 0}$. -/
theorem integrable_and_integral_coordOrnsteinUhlenbeck_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] (i : ι) (T : ℝ≥0) {F : (ι → ℝ) → ℝ} (hF : IsAdmissibleObservable F) :
    Integrable (coordOrnsteinUhlenbeck i T F) (gaussianRefMeasure ι T) ∧
      ∫ x, coordOrnsteinUhlenbeck i T F x ∂(gaussianRefMeasure ι T) = 0 := by
  obtain ⟨hc1, hp1, hc2, hp2⟩ := hF.coordPartial_contDiff_and_poly i
  have hi2 := integrable_gaussianRefMeasure_of_hasPolynomialGrowth T hc2.continuous hp2
  have hmul := integrable_gaussianRefMeasure_of_hasPolynomialGrowth T
    ((continuous_apply i).fun_mul hc1.continuous) (hp1.eval_mul i)
  refine ⟨coordOrnsteinUhlenbeck_def i (T : ℝ) F ▸ (hi2.const_mul (T : ℝ)).sub hmul, ?_⟩
  rw [coordOrnsteinUhlenbeck_def, integral_sub (hi2.const_mul (T : ℝ)) hmul, integral_const_mul,
    integral_eval_mul_eq_mul_integral_coordPartial_gaussianRefMeasure i T
      (fun x ↦ (hc1.differentiable (by simp)).comp (differentiable_update_coord x i)) hi2 hmul,
    sub_self]

/-- Antisymmetric two-coordinate rotation annihilation under `ProbabilityTheory.gaussianRefMeasure`:
for distinct coordinates $j \ne i$, every $T \in \mathbb{R}_{\ge 0}$, and every admissible
observable $F$, $x \mapsto x_j \partial_i F(x) - x_i \partial_j F(x)$ is $\nu_T$-integrable with
zero expectation. -/
theorem integrable_and_integral_rotation_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : j ≠ i) (T : ℝ≥0) {F : (ι → ℝ) → ℝ} (hF : IsAdmissibleObservable F) :
    Integrable (fun x : ι → ℝ ↦ x j * coordPartial i F x - x i * coordPartial j F x)
      (gaussianRefMeasure ι T) ∧
      ∫ x, (x j * coordPartial i F x - x i * coordPartial j F x)
        ∂(gaussianRefMeasure ι T) = 0 := by
  obtain ⟨hci, hpi, _, _⟩ := hF.coordPartial_contDiff_and_poly i
  obtain ⟨hcj, hpj, _, _⟩ := hF.coordPartial_contDiff_and_poly j
  have hi_ij := integrable_gaussianRefMeasure_of_hasPolynomialGrowth T
    ((continuous_apply j).fun_mul hci.continuous) (hpi.eval_mul j)
  have hi_ji := integrable_gaussianRefMeasure_of_hasPolynomialGrowth T
    ((continuous_apply i).fun_mul hcj.continuous) (hpj.eval_mul i)
  refine ⟨hi_ij.sub hi_ji, ?_⟩
  rcases eq_or_ne T 0 with rfl | hT
  · have hae_zero : ∀ k : ι, ∀ᵐ x ∂(gaussianRefMeasure ι 0), x k = 0 := fun k ↦
      ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x : ι → ℝ ↦ sq_nonneg (x k))
        (integrable_gaussianRefMeasure_of_hasPolynomialGrowth 0
          (isAdmissibleObservable_eval_sq k).contDiff.continuous
          (isAdmissibleObservable_eval_sq k).hasPolynomialGrowth)).mp (by simp)).mono
        fun _ hx ↦ pow_eq_zero_iff two_ne_zero |>.mp hx
    have hcongr : (fun x : ι → ℝ ↦ x j * coordPartial i F x - x i * coordPartial j F x) =ᵐ[
        gaussianRefMeasure ι 0] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hae_zero j, hae_zero i] with x hxj hxi; simp [hxj, hxi]
    rw [integral_congr_ae hcongr, integral_zero]
  · have hstein : ∀ {a b : ι}, b ≠ a →
        ∫ x, x b * coordPartial a F x ∂(gaussianRefMeasure ι T) =
          (T : ℝ)⁻¹ * ∫ x, x a * (x b * F x) ∂(gaussianRefMeasure ι T) := fun {a b} hba ↦ by
      obtain ⟨hca, hpa, _, _⟩ := hF.coordPartial_contDiff_and_poly a
      have hdF : Differentiable ℝ F := hF.contDiff.differentiable (by simp)
      have hbaF_int := integrable_gaussianRefMeasure_of_hasPolynomialGrowth T
        ((continuous_apply b).mul hca.continuous) (hpa.eval_mul b)
      have habF_int := integrable_gaussianRefMeasure_of_hasPolynomialGrowth T
        ((continuous_apply a).mul ((continuous_apply b).mul hF.contDiff.continuous))
        ((hF.hasPolynomialGrowth.eval_mul b).eval_mul a)
      have hcp : coordPartial a (fun x : ι → ℝ ↦ x b * F x) = fun x ↦ x b * coordPartial a F x :=
        coordPartial_mul_of_left_zero a (fun _ ↦ by simp [Function.update_of_ne hba])
          (fun x ↦ hdF.comp (differentiable_update_coord x a))
          (fun _ ↦ by simp [coordPartial_eval, hba])
      have hibp := integral_coordPartial_of_differentiable a hT
        ((differentiable_apply b).fun_mul hdF) (by rwa [hcp]) habF_int
      rwa [hcp] at hibp
    rw [integral_sub hi_ij hi_ji, hstein hij, hstein hij.symm,
      integral_congr_ae (ae_of_all _ fun x ↦ mul_left_comm (x i) (x j) (F x)), sub_self]

/-- Integrability of a product $g h$ from integrability of $g^2 f$ and $h^2 / f$ against a strictly
positive weight $f > 0$. -/
theorem integrable_mul_of_integrable_sq_mul_and_div {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    {g h f : Ω → ℝ} (hf_pos : ∀ x, 0 < f x)
    (hg_meas : AEStronglyMeasurable g ν) (hh_meas : AEStronglyMeasurable h ν)
    (hg2 : Integrable (fun x ↦ (g x) ^ 2 * f x) ν) (hh2 : Integrable (fun x ↦ (h x) ^ 2 / f x) ν) :
    Integrable (fun x ↦ g x * h x) ν := by
  refine ((hg2.add hh2).const_mul (1 / 2 : ℝ)).mono' (hg_meas.mul hh_meas) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hf0 : 0 < f x := hf_pos x; have hsf0 : Real.sqrt (f x) ≠ 0 := (Real.sqrt_pos.mpr hf0).ne'
  have hsq : 0 ≤ (|g x| * Real.sqrt (f x) - |h x| / Real.sqrt (f x)) ^ 2 := sq_nonneg _
  have hexp : (|g x| * Real.sqrt (f x) - |h x| / Real.sqrt (f x)) ^ 2 =
      (g x) ^ 2 * f x + (h x) ^ 2 / f x - 2 * (|g x| * |h x|) := by
    calc (|g x| * Real.sqrt (f x) - |h x| / Real.sqrt (f x)) ^ 2
        = |g x| ^ 2 * (Real.sqrt (f x)) ^ 2 + |h x| ^ 2 / (Real.sqrt (f x)) ^ 2 -
            2 * ((Real.sqrt (f x) / Real.sqrt (f x)) * (|g x| * |h x|)) := by ring
      _ = (g x) ^ 2 * f x + (h x) ^ 2 / f x - 2 * (|g x| * |h x|) := by
          rw [Real.sq_sqrt hf0.le, sq_abs, sq_abs, div_self hsf0, one_mul]
  dsimp only [Pi.add_apply]; linarith

/-- Density-weighted Cauchy–Schwarz inequality against a strictly positive density $f > 0$:
$\bigl|\int g h \, d\nu\bigr| \le \sqrt{\int g^2 f \, d\nu}\, \sqrt{\int (h^2 / f) \, d\nu}$. -/
theorem abs_integral_mul_le_sqrt_mul_sqrt_density {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    {g h f : Ω → ℝ} (hf_pos : ∀ x, 0 < f x)
    (hg_meas : AEStronglyMeasurable g ν) (hh_meas : AEStronglyMeasurable h ν)
    (hg2 : Integrable (fun x ↦ (g x) ^ 2 * f x) ν) (hh2 : Integrable (fun x ↦ (h x) ^ 2 / f x) ν) :
    |∫ x, g x * h x ∂ν| ≤
      Real.sqrt (∫ x, (g x) ^ 2 * f x ∂ν) * Real.sqrt (∫ x, (h x) ^ 2 / f x ∂ν) := by
  have hgh_int : Integrable (fun x ↦ g x * h x) ν :=
    integrable_mul_of_integrable_sq_mul_and_div ν hf_pos hg_meas hh_meas hg2 hh2
  have hA_nn := integral_nonneg (μ := ν) fun x ↦ mul_nonneg (sq_nonneg (g x)) (hf_pos x).le
  have hD_nn := integral_nonneg (μ := ν) fun x ↦ div_nonneg (sq_nonneg (h x)) (hf_pos x).le
  by_cases hD0 : (∫ x, (h x) ^ 2 / f x ∂ν) = 0
  · rw [hD0, Real.sqrt_zero, mul_zero, integral_congr_ae (g := fun _ ↦ (0 : ℝ))
      (((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x ↦ div_nonneg (sq_nonneg _)
        (hf_pos x).le) hh2).mp hD0).mono fun x hx ↦ by
        have hh0 := (div_eq_zero_iff.mp (hx : (h x) ^ 2 / f x = 0)).resolve_right (hf_pos x).ne'
        simp [pow_eq_zero_iff two_ne_zero |>.mp hh0]), integral_zero, abs_zero]
  · have hD_pos : 0 < ∫ x, (h x) ^ 2 / f x ∂ν := lt_of_le_of_ne hD_nn (Ne.symm hD0)
    by_cases hA0 : (∫ x, (g x) ^ 2 * f x ∂ν) = 0
    · rw [hA0, Real.sqrt_zero, zero_mul, integral_congr_ae (g := fun _ ↦ (0 : ℝ))
        (((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _)
          (hf_pos x).le) hg2).mp hA0).mono fun x hx ↦ by
          have hg0 := (mul_eq_zero.mp (hx : (g x) ^ 2 * f x = 0)).resolve_right (hf_pos x).ne'
          simp [pow_eq_zero_iff two_ne_zero |>.mp hg0]), integral_zero, abs_zero]
    · have hA_pos : 0 < ∫ x, (g x) ^ 2 * f x ∂ν := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      set A := ∫ x, (g x) ^ 2 * f x ∂ν; set D := ∫ x, (h x) ^ 2 / f x ∂ν
      set t : ℝ := Real.sqrt (D / A)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hD_pos hA_pos)
      have hpt : ∀ x, |g x * h x| ≤
          (t / 2) * ((g x) ^ 2 * f x) + (t⁻¹ / 2) * ((h x) ^ 2 / f x) := fun x ↦ by
        have hf0 : 0 < f x := hf_pos x; have hsf : 0 < Real.sqrt (f x) := Real.sqrt_pos.mpr hf0
        have hsq : 0 ≤ (Real.sqrt t * (|g x| * Real.sqrt (f x)) -
            (Real.sqrt t)⁻¹ * (|h x| / Real.sqrt (f x))) ^ 2 := sq_nonneg _
        have hexp : (Real.sqrt t * (|g x| * Real.sqrt (f x)) -
            (Real.sqrt t)⁻¹ * (|h x| / Real.sqrt (f x))) ^ 2 =
            t * ((g x) ^ 2 * f x) + t⁻¹ * ((h x) ^ 2 / f x) - 2 * |g x * h x| := by
          have hst0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
          have hsf0 : Real.sqrt (f x) ≠ 0 := hsf.ne'; rw [abs_mul]
          calc (Real.sqrt t * (|g x| * Real.sqrt (f x)) -
                (Real.sqrt t)⁻¹ * (|h x| / Real.sqrt (f x))) ^ 2
              = (Real.sqrt t) ^ 2 * (|g x| ^ 2 * (Real.sqrt (f x)) ^ 2) +
                ((Real.sqrt t) ^ 2)⁻¹ * (|h x| ^ 2 / (Real.sqrt (f x)) ^ 2) -
                2 * ((Real.sqrt t * (Real.sqrt t)⁻¹) *
                  ((Real.sqrt (f x) / Real.sqrt (f x)) * (|g x| * |h x|))) := by ring
            _ = t * ((g x) ^ 2 * f x) + t⁻¹ * ((h x) ^ 2 / f x) - 2 * (|g x| * |h x|) := by
                rw [Real.sq_sqrt ht_pos.le, Real.sq_sqrt hf0.le, sq_abs, sq_abs,
                  mul_inv_cancel₀ hst0, div_self hsf0]; ring
        linarith
      have hdom : Integrable (fun x ↦
          (t / 2) * ((g x) ^ 2 * f x) + (t⁻¹ / 2) * ((h x) ^ 2 / f x)) ν :=
        (hg2.const_mul (t / 2)).add (hh2.const_mul (t⁻¹ / 2))
      calc |∫ x, g x * h x ∂ν| ≤ ∫ x, |g x * h x| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ x, ((t / 2) * ((g x) ^ 2 * f x) + (t⁻¹ / 2) * ((h x) ^ 2 / f x)) ∂ν :=
            integral_mono hgh_int.abs hdom hpt
        _ = (t / 2) * A + (t⁻¹ / 2) * D := by
            rw [integral_add (hg2.const_mul _) (hh2.const_mul _),
              integral_const_mul, integral_const_mul]
        _ = Real.sqrt A * Real.sqrt D := by
            rw [show t = Real.sqrt D / Real.sqrt A from Real.sqrt_div hD_nn A]
            have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
            have hsD : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
            field_simp; rw [Real.sq_sqrt hA_nn, Real.sq_sqrt hD_nn]; ring

/-- Coordinate Stein–Fisher covariance bound from a coordinate Stein integration-by-parts hypothesis
on $G q$: for any differentiable $G$ with $\partial_i G = 0$ and differentiable strictly positive
density $q > 0$ under `ProbabilityTheory.gaussianRefMeasure`, $\bigl|\int x_i G(x) q(x) \,
d\nu_T(x)\bigr| \le T \sqrt{\int G(x)^2 q(x) \, d\nu_T(x)}\, \sqrt{\mathcal{I}_{i, \nu_T}(q)}$. -/
theorem abs_integral_eval_mul_le_coordFisherInfo_of_stein {ι : Type*} [Fintype ι]
    [DecidableEq ι] (i : ι) (T : ℝ≥0) {G q : (ι → ℝ) → ℝ}
    (hG_diff : Differentiable ℝ G) (hq_diff : Differentiable ℝ q)
    (hq_pos : ∀ x, 0 < q x) (hG_indep : ∀ x, coordPartial i G x = 0)
    (hstein : ∫ x, x i * G x * q x ∂(gaussianRefMeasure ι T) =
      (T : ℝ) * ∫ x, coordPartial i (fun y ↦ G y * q y) x ∂(gaussianRefMeasure ι T))
    (hG2q_int : Integrable (fun x ↦ (G x) ^ 2 * q x) (gaussianRefMeasure ι T))
    (hfish_int : Integrable (fun x ↦ (coordPartial i q x) ^ 2 / q x) (gaussianRefMeasure ι T)) :
    |∫ x, x i * G x * q x ∂(gaussianRefMeasure ι T)| ≤
      (T : ℝ) * Real.sqrt (∫ x, (G x) ^ 2 * q x ∂(gaussianRefMeasure ι T)) *
        Real.sqrt (coordFisherInfo i (gaussianRefMeasure ι T) q) := by
  have hdq_meas : AEStronglyMeasurable (coordPartial i q) (gaussianRefMeasure ι T) :=
    (funext fun x ↦ (hq_diff x).lineDeriv_eq_fderiv :
      coordPartial i q = fun x ↦ fderiv ℝ q x (Pi.single i 1)) ▸
      (measurable_fderiv_apply_const ℝ q (Pi.single i 1)).aestronglyMeasurable
  have hcp_prod := coordPartial_mul_of_left_zero i
    (fun x ↦ hG_diff.comp (differentiable_update_coord x i))
    (fun x ↦ hq_diff.comp (differentiable_update_coord x i)) hG_indep
  rw [hstein, hcp_prod, abs_mul, abs_of_nonneg (NNReal.coe_nonneg T), coordFisherInfo_apply,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (abs_integral_mul_le_sqrt_mul_sqrt_density _ hq_pos
      hG_diff.continuous.aestronglyMeasurable hdq_meas hG2q_int hfish_int)
    (NNReal.coe_nonneg T)

private lemma stein_mul_of_integrable {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (T : ℝ≥0)
    {G q : (ι → ℝ) → ℝ} (hG_diff : Differentiable ℝ G) (hq_diff : Differentiable ℝ q)
    (hq_pos : ∀ x, 0 < q x) (hG_indep : ∀ x, coordPartial i G x = 0)
    (hxGq_int : Integrable (fun x ↦ x i * G x * q x) (gaussianRefMeasure ι T))
    (hG2q_int : Integrable (fun x ↦ (G x) ^ 2 * q x) (gaussianRefMeasure ι T))
    (hfish_int : Integrable (fun x ↦ (coordPartial i q x) ^ 2 / q x) (gaussianRefMeasure ι T)) :
    ∫ x, x i * G x * q x ∂(gaussianRefMeasure ι T) =
      (T : ℝ) * ∫ x, coordPartial i (fun y ↦ G y * q y) x ∂(gaussianRefMeasure ι T) := by
  have hdq_meas : AEStronglyMeasurable (coordPartial i q) (gaussianRefMeasure ι T) :=
    (funext fun x ↦ (hq_diff x).lineDeriv_eq_fderiv :
      coordPartial i q = fun x ↦ fderiv ℝ q x (Pi.single i 1)) ▸
      (measurable_fderiv_apply_const ℝ q (Pi.single i 1)).aestronglyMeasurable
  have hG_upd : ∀ x : ι → ℝ, Differentiable ℝ (fun u ↦ G (Function.update x i u)) :=
    fun x ↦ hG_diff.comp (differentiable_update_coord x i)
  have hq_upd : ∀ x : ι → ℝ, Differentiable ℝ (fun u ↦ q (Function.update x i u)) :=
    fun x ↦ hq_diff.comp (differentiable_update_coord x i)
  have hi1 : Integrable (coordPartial i (fun y ↦ G y * q y)) (gaussianRefMeasure ι T) :=
    (coordPartial_mul_of_left_zero i hG_upd hq_upd hG_indep).symm ▸
      integrable_mul_of_integrable_sq_mul_and_div _ hq_pos hG_diff.continuous.aestronglyMeasurable
        hdq_meas hG2q_int hfish_int
  have hi2 : Integrable (fun x : ι → ℝ ↦ x i * (G x * q x)) (gaussianRefMeasure ι T) :=
    hxGq_int.congr (ae_of_all _ fun _ ↦ mul_assoc _ _ _)
  exact (integral_congr_ae (ae_of_all _ fun _ ↦ mul_assoc _ _ _)).trans
    (integral_eval_mul_eq_mul_integral_coordPartial_gaussianRefMeasure i T
      (fun x ↦ (hG_upd x).mul (hq_upd x)) hi1 hi2)

/-- Coordinate Stein–Fisher covariance bound for any differentiable strictly positive density $q >
0$ under `ProbabilityTheory.gaussianRefMeasure` (for all $T \in \mathbb{R}_{\ge 0}$): if $\partial_i
G = 0$ and $x_i G q \in L^1(\nu_T)$, then $\bigl|\int x_i G(x) q(x) \, d\nu_T(x)\bigr| \le T
\sqrt{\int G(x)^2 q(x) \, d\nu_T(x)}\, \sqrt{\mathcal{I}_{i, \nu_T}(q)}$. -/
theorem abs_integral_eval_mul_le_coordFisherInfo {ι : Type*} [Fintype ι]
    [DecidableEq ι] (i : ι) (T : ℝ≥0) {G q : (ι → ℝ) → ℝ}
    (hG_diff : Differentiable ℝ G) (hq_diff : Differentiable ℝ q)
    (hq_pos : ∀ x, 0 < q x) (hG_indep : ∀ x, coordPartial i G x = 0)
    (hxGq_int : Integrable (fun x ↦ x i * G x * q x) (gaussianRefMeasure ι T))
    (hG2q_int : Integrable (fun x ↦ (G x) ^ 2 * q x) (gaussianRefMeasure ι T))
    (hfish_int : Integrable (fun x ↦ (coordPartial i q x) ^ 2 / q x) (gaussianRefMeasure ι T)) :
    |∫ x, x i * G x * q x ∂(gaussianRefMeasure ι T)| ≤
      (T : ℝ) * Real.sqrt (∫ x, (G x) ^ 2 * q x ∂(gaussianRefMeasure ι T)) *
        Real.sqrt (coordFisherInfo i (gaussianRefMeasure ι T) q) :=
  abs_integral_eval_mul_le_coordFisherInfo_of_stein i T hG_diff hq_diff hq_pos hG_indep
    (stein_mul_of_integrable i T hG_diff hq_diff hq_pos hG_indep hxGq_int hG2q_int hfish_int)
    hG2q_int hfish_int

/-- Tilted Stein–Fisher covariance bound from a coordinate Stein integration-by-parts hypothesis on
$G (f / h_{T_-, T_+})$ under $\nu_{T_-}$: for smooth $G$ with $\partial_{i_-} G = 0$ and smooth
strictly positive density $f > 0$ relative to $\nu_{T_+}$, $\bigl|\int x_{i_-} G(x) f(x) \,
d\nu_{T_+}(x)\bigr| \le T_- \sqrt{\int G(x)^2 f(x) \, d\nu_{T_+}(x)}\, \sqrt{\mathcal{I}_{i_-, T_-,
T_+}(f)}$. -/
theorem abs_integral_eval_mul_le_tiltedFisherInfo_of_stein {ι : Type*} [Fintype ι]
    [DecidableEq ι] (iMinus : ι) {TMinus TPlus : ℝ≥0} (hTm : TMinus ≠ 0) (hTp : TPlus ≠ 0)
    {G f : (ι → ℝ) → ℝ} (hG_smooth : ContDiff ℝ ∞ G) (hf_smooth : ContDiff ℝ ∞ f)
    (hf_pos : ∀ x, 0 < f x) (hG_indep : ∀ x, coordPartial iMinus G x = 0)
    (hstein : ∫ x, x iMinus * G x * (f x / gaussianRefRatio ι TMinus TPlus x)
        ∂(gaussianRefMeasure ι TMinus) =
      (TMinus : ℝ) * ∫ x, coordPartial iMinus
        (fun y ↦ G y * (f y / gaussianRefRatio ι TMinus TPlus y)) x
        ∂(gaussianRefMeasure ι TMinus))
    (hG2f_int : Integrable (fun x ↦ (G x) ^ 2 * f x) (gaussianRefMeasure ι TPlus))
    (hfish_int : Integrable (fun x ↦
      (coordPartial iMinus (fun y ↦ f y / gaussianRefRatio ι TMinus TPlus y) x) ^ 2 /
        (f x / gaussianRefRatio ι TMinus TPlus x))
      (gaussianRefMeasure ι TMinus)) :
    |∫ x, x iMinus * G x * f x ∂(gaussianRefMeasure ι TPlus)| ≤
      (TMinus : ℝ) * Real.sqrt (∫ x, (G x) ^ 2 * f x ∂(gaussianRefMeasure ι TPlus)) *
        Real.sqrt (tiltedCoordFisherInfo iMinus TMinus TPlus f) := by
  let q : (ι → ℝ) → ℝ := fun x ↦ f x / gaussianRefRatio ι TMinus TPlus x
  have hq_pos : ∀ x, 0 < q x := fun x ↦ div_pos (hf_pos x) (gaussianRefRatio_pos hTm hTp x)
  have hq_smooth : ContDiff ℝ ∞ q :=
    hf_smooth.div (contDiff_gaussianRefRatio TMinus hTp)
      fun x ↦ (gaussianRefRatio_pos hTm hTp x).ne'
  have hmul_ratio : ∀ (H : (ι → ℝ) → ℝ) (x : ι → ℝ),
      H x * q x * gaussianRefRatio ι TMinus TPlus x = H x * f x := fun H x ↦ by
    dsimp only [q]; rw [mul_assoc, div_mul_cancel₀ _ (gaussianRefRatio_pos hTm hTp x).ne']
  have hG2q_int_m := (integrable_gaussianRefMeasure_iff_mul_ratio hTm hTp _).mpr
    (hG2f_int.congr (ae_of_all _ fun x ↦ (hmul_ratio (fun y ↦ (G y) ^ 2) x).symm))
  have hxG_eq : ∫ x, x iMinus * G x * f x ∂(gaussianRefMeasure ι TPlus) =
      ∫ x, x iMinus * G x * q x ∂(gaussianRefMeasure ι TMinus) :=
    (integral_congr_ae (ae_of_all _ fun x ↦ (hmul_ratio (fun y ↦ y iMinus * G y) x).symm)).trans
      (integral_gaussianRefMeasure_eq_integral_mul_ratio hTm hTp _).symm
  have hG2_eq : ∫ x, (G x) ^ 2 * f x ∂(gaussianRefMeasure ι TPlus) =
      ∫ x, (G x) ^ 2 * q x ∂(gaussianRefMeasure ι TMinus) :=
    (integral_congr_ae (ae_of_all _ fun x ↦ (hmul_ratio (fun y ↦ (G y) ^ 2) x).symm)).trans
      (integral_gaussianRefMeasure_eq_integral_mul_ratio hTm hTp _).symm
  rw [hxG_eq, hG2_eq, tiltedCoordFisherInfo_apply]
  exact abs_integral_eval_mul_le_coordFisherInfo_of_stein iMinus TMinus
    (hG_smooth.differentiable (by simp)) (hq_smooth.differentiable (by simp))
    hq_pos hG_indep hstein hG2q_int_m hfish_int

/-- Tilted Stein–Fisher covariance bound for any smooth strictly positive density $f > 0$ relative
to $\nu_{T_+}$: if $\partial_{i_-} G = 0$ and $x_{i_-} G f \in L^1(\nu_{T_+})$, then $\bigl|\int
x_{i_-} G(x) f(x) \, d\nu_{T_+}(x)\bigr| \le T_- \sqrt{\int G(x)^2 f(x) \, d\nu_{T_+}(x)}\,
\sqrt{\mathcal{I}_{i_-, T_-, T_+}(f)}$. -/
theorem abs_integral_eval_mul_le_tiltedFisherInfo {ι : Type*} [Fintype ι]
    [DecidableEq ι] (iMinus : ι) {TMinus TPlus : ℝ≥0} (hTm : TMinus ≠ 0) (hTp : TPlus ≠ 0)
    {G f : (ι → ℝ) → ℝ} (hG_smooth : ContDiff ℝ ∞ G) (hf_smooth : ContDiff ℝ ∞ f)
    (hf_pos : ∀ x, 0 < f x) (hG_indep : ∀ x, coordPartial iMinus G x = 0)
    (hxGf_int : Integrable (fun x ↦ x iMinus * G x * f x) (gaussianRefMeasure ι TPlus))
    (hG2f_int : Integrable (fun x ↦ (G x) ^ 2 * f x) (gaussianRefMeasure ι TPlus))
    (hfish_int : Integrable (fun x ↦
      (coordPartial iMinus (fun y ↦ f y / gaussianRefRatio ι TMinus TPlus y) x) ^ 2 /
        (f x / gaussianRefRatio ι TMinus TPlus x))
      (gaussianRefMeasure ι TMinus)) :
    |∫ x, x iMinus * G x * f x ∂(gaussianRefMeasure ι TPlus)| ≤
      (TMinus : ℝ) * Real.sqrt (∫ x, (G x) ^ 2 * f x ∂(gaussianRefMeasure ι TPlus)) *
        Real.sqrt (tiltedCoordFisherInfo iMinus TMinus TPlus f) := by
  let q : (ι → ℝ) → ℝ := fun x ↦ f x / gaussianRefRatio ι TMinus TPlus x
  have hq_pos : ∀ x, 0 < q x := fun x ↦ div_pos (hf_pos x) (gaussianRefRatio_pos hTm hTp x)
  have hq_diff : Differentiable ℝ q :=
    (hf_smooth.div (contDiff_gaussianRefRatio TMinus hTp)
      fun x ↦ (gaussianRefRatio_pos hTm hTp x).ne').differentiable (by simp)
  have hmul_ratio : ∀ (H : (ι → ℝ) → ℝ) (x : ι → ℝ),
      H x * q x * gaussianRefRatio ι TMinus TPlus x = H x * f x := fun H x ↦ by
    dsimp only [q]; rw [mul_assoc, div_mul_cancel₀ _ (gaussianRefRatio_pos hTm hTp x).ne']
  have hxGq_int_m := (integrable_gaussianRefMeasure_iff_mul_ratio hTm hTp _).mpr
    (hxGf_int.congr (ae_of_all _ fun x ↦ (hmul_ratio (fun y ↦ y iMinus * G y) x).symm))
  have hG2q_int_m := (integrable_gaussianRefMeasure_iff_mul_ratio hTm hTp _).mpr
    (hG2f_int.congr (ae_of_all _ fun x ↦ (hmul_ratio (fun y ↦ (G y) ^ 2) x).symm))
  exact abs_integral_eval_mul_le_tiltedFisherInfo_of_stein iMinus hTm hTp hG_smooth hf_smooth
    hf_pos hG_indep
    (stein_mul_of_integrable iMinus TMinus (hG_smooth.differentiable (by simp)) hq_diff hq_pos
      hG_indep hxGq_int_m hG2q_int_m hfish_int) hG2f_int hfish_int

end GaussianSteinAndFisherBounds

end ProbabilityTheory
