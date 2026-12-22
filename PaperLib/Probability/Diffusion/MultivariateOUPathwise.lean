module

public import PaperLib.Analysis.Calculus.CubicTaylor
public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.Diffusion.MartingaleProblem
public import PaperLib.Probability.Diffusion.MultivariateOrnsteinUhlenbeck
public import PaperLib.Probability.MarkovProcess.FeynmanKac.DiscountedPotential
public import PaperLib.Probability.MarkovProcess.FellerStrongMarkov

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckCovariance
import PaperLib.Probability.MarkovProcess.ErgodicAveraging
import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic
import PaperLib.Probability.StochasticIntegration.WienerIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Distributions.Gaussian.Continuity
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.Filtration
import TauCeti.Probability.Independence.Sup
import TauCeti.Probability.Process.TimeAverage

/-!
# Pathwise Multivariate Ornstein–Uhlenbeck Diffusions

This module constructs Doob's pathwise integration-by-parts representation of the multivariate
affine Ornstein–Uhlenbeck SDE
$$\mathrm{d}X_t = (-M X_t + b)\,\mathrm{d}t + \sigma_0\,\mathrm{d}W_t$$
on `EuclideanSpace ℝ ι`, proves the initial condition, path continuity, affine separation from the
deterministic mean flow, the pathwise integral equation, global uniqueness without Lipschitz
hypotheses, the pathwise time-shift cocycle identity, and strong filtration adaptedness under
standard Lean axioms.

## Main declarations

* `ProbabilityTheory.multivariateOUPathwise`, `ProbabilityTheory.multivariateOUPathwise_def`,
  `ProbabilityTheory.multivariateOUPathwise_apply`, `ProbabilityTheory.multivariateOUPathwise_zero`:
  pathwise Duhamel/integration-by-parts construction and initial value.
* `ProbabilityTheory.continuous_multivariateOUPathwise`,
  `ProbabilityTheory.multivariateOUPathwise_sub_mean`,
  `ProbabilityTheory.multivariateOUPathwise_eq_add_initial`: sample-path continuity and affine
  initial-state decomposition.
* `ProbabilityTheory.multivariateOUPathwise_eq_integral`,
  `ProbabilityTheory.eq_multivariateOUPathwise_of_integral_eq`,
  `ProbabilityTheory.existsUnique_continuous_multivariateOU_integral_eq`: pathwise integral
  equation and global uniqueness of continuous solutions.
* `ProbabilityTheory.multivariateOUPathwise_add`,
  `ProbabilityTheory.stronglyAdapted_multivariateOUPathwise`: pathwise time-shift cocycle and
  strong filtration adaptedness.

## References

* Sriram Nagaraj, *Joint Lyapunov Certificates for K-Agent Generative AI Governance: Stochastic
  Stability, Emergent Ensemble Risk, and Zero-Knowledge Governance Attestation*,
  arXiv:2608.09087 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

/-- Rational normed-algebra structure on continuous linear endomorphisms. -/
local instance instNormedAlgebraRatEuclideanCLMPathwise {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] : NormedAlgebra ℚ (E →L[ℝ] E) :=
  NormedAlgebra.restrictScalars ℚ ℝ _

/-! ### 1. Pathwise representation, integral equation, uniqueness, and adaptedness -/

section PathwiseSDE

private lemma commute_smul_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (s t : ℝ) : Commute (s • A) (t • A) := by
  change (s • A) * (t • A) = (t • A) * (s • A)
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm s t]

private lemma exp_add_smul_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (s t : ℝ) :
    NormedSpace.exp ((s + t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp (t • A) := by
  rw [add_smul]; exact NormedSpace.exp_add_of_commute (commute_smul_clm A s t)

private lemma exp_neg_smul_mul_exp_smul_clm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (A : E →L[ℝ] E) (s : ℝ) :
    NormedSpace.exp (-s • A) * NormedSpace.exp (s • A) = 1 := by
  rw [← exp_add_smul_clm, neg_add_cancel, zero_smul, NormedSpace.exp_zero]

private lemma hasDerivAt_exp_smul_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (c t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((c * u) • A))
      ((c • A) * NormedSpace.exp ((c * t) • A)) t := by
  have h := hasDerivAt_exp_smul_const' (c • A) t
  simp only [smul_smul, mul_comm _ c] at h; exact h

private lemma continuous_exp_smul_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (c : ℝ) :
    Continuous fun t : ℝ ↦ NormedSpace.exp ((c * t) • A) :=
  NormedSpace.exp_continuous.comp ((continuous_const.mul continuous_id).smul continuous_const)

private lemma exp_neg_sub_smul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (r s : ℝ) (v : E) :
    NormedSpace.exp (-(r - s) • A) v =
      NormedSpace.exp (-r • A) (NormedSpace.exp (s • A) v) := by
  rw [show -(r - s) = -r + s by ring, exp_add_smul_clm, ContinuousLinearMap.mul_def]
  rfl

private lemma wVec_continuous {ι Ω : Type*} {W : ι → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : ∀ i, Continuous (fun t ↦ W i t ω)) :
    Continuous fun t : ℝ≥0 ↦
      (WithLp.toLp 2 fun i ↦ W i t ω - W i 0 ω : EuclideanSpace ℝ ι) :=
  (PiLp.continuous_toLp 2 fun _ : ι ↦ ℝ).comp
    (continuous_pi fun i ↦ (hcont i).sub continuous_const)

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]

/-- Doob's pathwise multivariate Ornstein–Uhlenbeck process solving
$\mathrm{d}X_t = (-M X_t + b)\,\mathrm{d}t + \sigma_0\,\mathrm{d}W_t$ from initial state $x_0$
for an arbitrary coordinate driving process
$W : \iota \to \mathbb{R}_{\ge 0} \to \Omega \to \mathbb{R}$. -/
noncomputable def multivariateOUPathwise (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) (W : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ ι :=
  let wVec : ℝ≥0 → EuclideanSpace ℝ ι := fun s ↦ WithLp.toLp 2 fun i ↦ W i s ω - W i 0 ω
  let A := toEuclideanCLM (𝕜 := ℝ) M
  multivariateOUMean M b (t : ℝ) x₀ + σ₀ • wVec t -
    σ₀ • (A (∫ s in (0 : ℝ)..(t : ℝ), NormedSpace.exp (-((t : ℝ) - s) • A) (wVec s.toNNReal)))

/-- Definitional function equality for `ProbabilityTheory.multivariateOUPathwise`. -/
theorem multivariateOUPathwise_def (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) (W : ι → ℝ≥0 → Ω → ℝ) :
    multivariateOUPathwise M b σ₀ x₀ W = fun (t : ℝ≥0) (ω : Ω) ↦
      let wVec : ℝ≥0 → EuclideanSpace ℝ ι := fun s ↦ WithLp.toLp 2 fun i ↦ W i s ω - W i 0 ω
      let A := toEuclideanCLM (𝕜 := ℝ) M
      multivariateOUMean M b (t : ℝ) x₀ + σ₀ • wVec t -
        σ₀ • (A (∫ s in (0 : ℝ)..(t : ℝ),
          NormedSpace.exp (-((t : ℝ) - s) • A) (wVec s.toNNReal))) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.multivariateOUPathwise`. -/
@[simp, grind =]
theorem multivariateOUPathwise_apply (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) (W : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    multivariateOUPathwise M b σ₀ x₀ W t ω =
      let wVec : ℝ≥0 → EuclideanSpace ℝ ι := fun s ↦ WithLp.toLp 2 fun i ↦ W i s ω - W i 0 ω
      let A := toEuclideanCLM (𝕜 := ℝ) M
      multivariateOUMean M b (t : ℝ) x₀ + σ₀ • wVec t -
        σ₀ • (A (∫ s in (0 : ℝ)..(t : ℝ),
          NormedSpace.exp (-((t : ℝ) - s) • A) (wVec s.toNNReal))) := by rfl

/-- Initial condition $X_0(\omega) = x_0$ for `ProbabilityTheory.multivariateOUPathwise`. -/
theorem multivariateOUPathwise_zero (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) (W : ι → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    multivariateOUPathwise M b σ₀ x₀ W 0 ω = x₀ := by
  ext i; simp [multivariateOUPathwise_apply]

/-- Factoring the time-dependent propagator out of the pathwise OU integral representation. -/
private lemma multivariateOUPathwise_eq_exp_integral (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) {W : ι → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : ∀ i, Continuous (fun t ↦ W i t ω)) (t : ℝ≥0) :
    multivariateOUPathwise M b σ₀ x₀ W t ω =
      let wVec : ℝ≥0 → EuclideanSpace ℝ ι := fun s ↦ WithLp.toLp 2 fun i ↦ W i s ω - W i 0 ω
      let A := toEuclideanCLM (𝕜 := ℝ) M
      multivariateOUMean M b (t : ℝ) x₀ + σ₀ • wVec t -
        σ₀ • (A (NormedSpace.exp (-(t : ℝ) • A)
          (∫ s in (0 : ℝ)..(t : ℝ), NormedSpace.exp (s • A) (wVec s.toNNReal)))) := by
  let wVec : ℝ≥0 → EuclideanSpace ℝ ι := fun s ↦ WithLp.toLp 2 fun i ↦ W i s ω - W i 0 ω
  let A := toEuclideanCLM (𝕜 := ℝ) M
  have hw_cont : Continuous fun s : ℝ ↦ wVec s.toNNReal :=
    (wVec_continuous hcont).comp continuous_real_toNNReal
  have hexp_cont : Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) := by
    simpa only [one_mul] using continuous_exp_smul_clm A 1
  have hint : IntervalIntegrable (fun s : ℝ ↦ NormedSpace.exp (s • A) (wVec s.toNNReal))
      volume 0 (t : ℝ) := (hexp_cont.clm_apply hw_cont).intervalIntegrable 0 (t : ℝ)
  have hcomm := (NormedSpace.exp (-(t : ℝ) • A)).intervalIntegral_comp_comm hint
  simp_rw [← exp_neg_sub_smul_eq A (t : ℝ) _ (wVec _)] at hcomm
  rw [multivariateOUPathwise_apply]; dsimp only; rw [hcomm]

/-- Sample-path continuity of `ProbabilityTheory.multivariateOUPathwise` when each coordinate of
the driving process $W$ has continuous paths. -/
theorem continuous_multivariateOUPathwise (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) {W : ι → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : ∀ i, Continuous (fun t ↦ W i t ω)) :
    Continuous (fun t : ℝ≥0 ↦ multivariateOUPathwise M b σ₀ x₀ W t ω) := by
  let wVec : ℝ≥0 → EuclideanSpace ℝ ι := fun s ↦ WithLp.toLp 2 fun i ↦ W i s ω - W i 0 ω
  let A := toEuclideanCLM (𝕜 := ℝ) M
  have hweq : (fun t : ℝ≥0 ↦ multivariateOUPathwise M b σ₀ x₀ W t ω) = fun t : ℝ≥0 ↦
      multivariateOUMean M b (t : ℝ) x₀ + σ₀ • wVec t -
        σ₀ • (A (NormedSpace.exp (-(t : ℝ) • A)
          (∫ s in (0 : ℝ)..(t : ℝ), NormedSpace.exp (s • A) (wVec s.toNNReal)))) :=
    funext (multivariateOUPathwise_eq_exp_integral M b σ₀ x₀ hcont)
  rw [hweq]
  have hw_cont : Continuous wVec := wVec_continuous hcont
  have hexp_neg : Continuous fun r : ℝ ↦ NormedSpace.exp (-r • A) := by
    simpa only [neg_one_mul] using continuous_exp_smul_clm A (-1)
  have hexp_pos : Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) := by
    simpa only [one_mul] using continuous_exp_smul_clm A 1
  have hcb : Continuous fun s : ℝ ↦ NormedSpace.exp (-s • A) b :=
    hexp_neg.clm_apply continuous_const
  have hm_cont : Continuous fun r : ℝ ↦ multivariateOUMean M b r x₀ := by
    simp_rw [multivariateOUMean_apply]
    have hm1 : Continuous fun r : ℝ ↦ NormedSpace.exp (-r • A) x₀ :=
      hexp_neg.clm_apply continuous_const
    have hm2 : Continuous fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, NormedSpace.exp (-s • A) b :=
      intervalIntegral.continuous_primitive (fun a b ↦ hcb.intervalIntegrable a b) 0
    exact hm1.add hm2
  have hg_cont : Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) (wVec s.toNNReal) :=
    hexp_pos.clm_apply (hw_cont.comp continuous_real_toNNReal)
  have hint_cont : Continuous fun r : ℝ ↦
      ∫ s in (0 : ℝ)..r, NormedSpace.exp (s • A) (wVec s.toNNReal) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.intervalIntegrable a b) 0
  exact ((hm_cont.comp NNReal.continuous_coe).add
      ((continuous_const (y := σ₀)).smul hw_cont)).sub
    ((continuous_const (y := σ₀)).smul (A.continuous.comp
      ((hexp_neg.comp NNReal.continuous_coe).clm_apply
        (hint_cont.comp NNReal.continuous_coe))))

/-- Affine dependence on initial state: `X(x₀, W) t - m(t, x₀) = X(0, W) t - m(t, 0)`. -/
theorem multivariateOUPathwise_sub_mean (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) (W : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    multivariateOUPathwise M b σ₀ x₀ W t ω - multivariateOUMean M b (t : ℝ) x₀ =
      multivariateOUPathwise M 0 σ₀ 0 W t ω := by
  simp only [multivariateOUPathwise_apply, multivariateOUMean_apply, map_zero,
    intervalIntegral.integral_zero, add_zero, zero_add]
  abel

/-- Separating the deterministic propagator flow from the centered noise integral. -/
theorem multivariateOUPathwise_eq_add_initial (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) (W : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    multivariateOUPathwise M b σ₀ x₀ W t ω =
      NormedSpace.exp (-(t : ℝ) • toEuclideanCLM (𝕜 := ℝ) M) x₀ +
        multivariateOUPathwise M b σ₀ 0 W t ω := by
  simp only [multivariateOUPathwise_apply, multivariateOUMean_apply, map_zero, zero_add]
  abel

/-- **Pathwise multivariate OU integral equation**: for continuous driving paths,
$X_t = x_0 + \int_0^t (-M X_s + b)\,\mathrm{d}s + \sigma_0 (W_t - W_0)$. -/
theorem multivariateOUPathwise_eq_integral (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) {W : ι → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : ∀ i, Continuous (fun t ↦ W i t ω)) (t : ℝ≥0) :
    multivariateOUPathwise M b σ₀ x₀ W t ω =
      x₀ + (∫ s in (0 : ℝ)..(t : ℝ),
        (-M.toEuclideanLin (multivariateOUPathwise M b σ₀ x₀ W s.toNNReal ω) + b)) +
        σ₀ • (WithLp.toLp 2 fun i ↦ W i t ω - W i 0 ω) := by
  let wVec : ℝ≥0 → EuclideanSpace ℝ ι := fun s ↦ WithLp.toLp 2 fun i ↦ W i s ω - W i 0 ω
  let A := toEuclideanCLM (𝕜 := ℝ) M
  let X : ℝ≥0 → EuclideanSpace ℝ ι := fun s ↦ multivariateOUPathwise M b σ₀ x₀ W s ω
  let I : ℝ → EuclideanSpace ℝ ι := fun r ↦
    ∫ s in (0 : ℝ)..r, NormedSpace.exp (s • A) (wVec s.toNNReal)
  let J : ℝ → EuclideanSpace ℝ ι := fun r ↦ NormedSpace.exp (-r • A) (I r)
  let H : ℝ → EuclideanSpace ℝ ι := fun r ↦ multivariateOUMean M b r x₀ - σ₀ • A (J r)
  have hw_cont : Continuous fun s : ℝ ↦ wVec s.toNNReal :=
    (wVec_continuous hcont).comp continuous_real_toNNReal
  have hexp_pos : Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) := by
    simpa only [one_mul] using continuous_exp_smul_clm A 1
  have hg_cont : Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) (wVec s.toNNReal) :=
    hexp_pos.clm_apply hw_cont
  have hd_I (r : ℝ) : HasDerivAt I (NormedSpace.exp (r • A) (wVec r.toNNReal)) r :=
    (intervalIntegral.integral_hasStrictDerivAt_right (hg_cont.intervalIntegrable 0 r)
      (hg_cont.stronglyMeasurableAtFilter volume _) hg_cont.continuousAt).hasDerivAt
  have hd_J (r : ℝ) : HasDerivAt J ((-A) (J r) + wVec r.toNNReal) r := by
    have hexp_d : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (-u • A))
        ((-A) * NormedSpace.exp (-r • A)) r := by
      simpa only [neg_one_mul, neg_one_smul] using hasDerivAt_exp_smul_clm A (-1) r
    refine (hexp_d.clm_apply (hd_I r)).congr_deriv ?_
    change ((-A) * NormedSpace.exp (-r • A)) (I r) +
        NormedSpace.exp (-r • A) (NormedSpace.exp (r • A) (wVec r.toNNReal)) =
      (-A) (J r) + wVec r.toNNReal
    congr 1
    rw [← mul_apply_eq_comp, exp_neg_smul_mul_exp_smul_clm, one_apply_eq_self]
  have hd_H (r : ℝ) : HasDerivAt H (-A (H r) + b - σ₀ • A (wVec r.toNNReal)) r := by
    have hm : HasDerivAt (fun u ↦ multivariateOUMean M b u x₀)
        (-A (multivariateOUMean M b r x₀) + b) r := by
      refine (hasDerivAt_multivariateOUMean M b r x₀).congr_deriv ?_
      rw [← toEuclideanCLM_apply (𝕜 := ℝ) M]
    refine (hm.sub ((A.hasFDerivAt.comp_hasDerivAt r (hd_J r)).const_smul σ₀)).congr_deriv ?_
    dsimp only [H]
    rw [map_add, neg_apply, map_neg, map_sub, map_smul, smul_add, smul_neg]
    abel
  have hX_cont : Continuous X := continuous_multivariateOUPathwise M b σ₀ x₀ hcont
  have hH_eq (s : ℝ) (hs : 0 ≤ s) : H s = X s.toNNReal - σ₀ • wVec s.toNNReal := by
    have hs_eq : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs
    dsimp only [H, J, I, X]
    rw [multivariateOUPathwise_eq_exp_integral M b σ₀ x₀ hcont, hs_eq]
    dsimp only [wVec, A]; abel
  have hd_H_eq (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) (t : ℝ)) :
      HasDerivAt H (-M.toEuclideanLin (X s.toNNReal) + b) s := by
    rw [uIcc_of_le t.coe_nonneg] at hs
    refine (hd_H s).congr_deriv ?_
    rw [hH_eq s hs.1, ← toEuclideanCLM_apply (𝕜 := ℝ) M]
    change -A (X s.toNNReal - σ₀ • wVec s.toNNReal) + b - σ₀ • A (wVec s.toNNReal) =
      -A (X s.toNNReal) + b
    rw [map_sub, map_smul]; abel
  have hint_X : IntervalIntegrable (fun s : ℝ ↦ -M.toEuclideanLin (X s.toNNReal) + b)
      volume 0 (t : ℝ) := by
    have heq : (fun s : ℝ ↦ -M.toEuclideanLin (X s.toNNReal) + b) =
        fun s : ℝ ↦ (-A) (X s.toNNReal) + b :=
      funext fun s ↦ by rw [← toEuclideanCLM_apply (𝕜 := ℝ) M]; rfl
    rw [heq]
    exact (((-A).continuous.comp (hX_cont.comp continuous_real_toNNReal)).add
      continuous_const).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_H_eq hint_X
  have hH0 : H 0 = x₀ := by simp [H, J, I]
  have hHt : H (t : ℝ) = X t - σ₀ • wVec t := by
    simpa [Real.toNNReal_coe] using hH_eq (t : ℝ) t.coe_nonneg
  rw [hHt, hH0] at hftc
  calc X t = x₀ + (X t - σ₀ • wVec t - x₀) + σ₀ • wVec t := by abel
    _ = x₀ + (∫ s in (0 : ℝ)..(t : ℝ), -M.toEuclideanLin (X s.toNNReal) + b) +
          σ₀ • wVec t := by rw [← hftc]

/-- **Global pathwise uniqueness for the multivariate OU integral equation** via the
integrating-factor method (requiring no Lipschitz/Grönwall hypothesis). -/
theorem eq_multivariateOUPathwise_of_integral_eq (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) {W : ι → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : ∀ i, Continuous (fun t ↦ W i t ω))
    {Y : ℝ≥0 → EuclideanSpace ℝ ι} (hY_cont : Continuous Y)
    (hY_int : ∀ t : ℝ≥0, Y t = x₀ + (∫ s in (0 : ℝ)..(t : ℝ),
      (-M.toEuclideanLin (Y s.toNNReal) + b)) +
      σ₀ • (WithLp.toLp 2 fun i ↦ W i t ω - W i 0 ω)) (t : ℝ≥0) :
    Y t = multivariateOUPathwise M b σ₀ x₀ W t ω := by
  let A := toEuclideanCLM (𝕜 := ℝ) M
  let X : ℝ≥0 → EuclideanSpace ℝ ι := fun s ↦ multivariateOUPathwise M b σ₀ x₀ W s ω
  let D : ℝ≥0 → EuclideanSpace ℝ ι := fun s ↦ Y s - X s
  have hX_cont : Continuous X := continuous_multivariateOUPathwise M b σ₀ x₀ hcont
  have hD_cont : Continuous D := hY_cont.sub hX_cont
  have hint_fn {Z : ℝ≥0 → EuclideanSpace ℝ ι} (hZ : Continuous Z) (r : ℝ) :
      IntervalIntegrable (fun s : ℝ ↦ -M.toEuclideanLin (Z s.toNNReal) + b) volume 0 r := by
    have heq : (fun s : ℝ ↦ -M.toEuclideanLin (Z s.toNNReal) + b) =
        fun s : ℝ ↦ (-A) (Z s.toNNReal) + b :=
      funext fun s ↦ by rw [← toEuclideanCLM_apply (𝕜 := ℝ) M]; rfl
    rw [heq]
    exact (((-A).continuous.comp (hZ.comp continuous_real_toNNReal)).add
      continuous_const).intervalIntegrable 0 r
  have hD_eq (s : ℝ≥0) : D s = (-A) (∫ u in (0 : ℝ)..(s : ℝ), D u.toNNReal) := by
    have hD_int_eq : ∫ u in (0 : ℝ)..(s : ℝ), (-A) (D u.toNNReal) =
        (∫ u in (0 : ℝ)..(s : ℝ), (-M.toEuclideanLin (Y u.toNNReal) + b)) -
          ∫ u in (0 : ℝ)..(s : ℝ), (-M.toEuclideanLin (X u.toNNReal) + b) := by
      rw [← intervalIntegral.integral_sub (hint_fn hY_cont s) (hint_fn hX_cont s)]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp only [D]; rw [← toEuclideanCLM_apply (𝕜 := ℝ) M]
      change (-A) (Y u.toNNReal - X u.toNNReal) = -A (Y u.toNNReal) + b - (-A (X u.toNNReal) + b)
      rw [neg_apply, map_sub]; abel
    have hX_eq := multivariateOUPathwise_eq_integral M b σ₀ x₀ hcont s
    have hDc_s : IntervalIntegrable (fun u : ℝ ↦ D u.toNNReal) volume 0 s :=
      (hD_cont.comp continuous_real_toNNReal).intervalIntegrable (μ := volume) 0 s
    have hcomm := (-A).intervalIntegral_comp_comm hDc_s
    rw [← hcomm, hD_int_eq]
    dsimp only [D, X]; rw [hY_int s, hX_eq]; abel
  let I : ℝ → EuclideanSpace ℝ ι := fun r ↦ ∫ u in (0 : ℝ)..r, D u.toNNReal
  let G : ℝ → EuclideanSpace ℝ ι := fun r ↦ NormedSpace.exp (r • A) (I r)
  have hDc : Continuous fun u : ℝ ↦ D u.toNNReal := hD_cont.comp continuous_real_toNNReal
  have hd_I (r : ℝ) : HasDerivAt I (D r.toNNReal) r :=
    (intervalIntegral.integral_hasStrictDerivAt_right (hDc.intervalIntegrable 0 r)
      (hDc.stronglyMeasurableAtFilter volume _) hDc.continuousAt).hasDerivAt
  have hd_G_nonneg (r : ℝ) (hr : 0 ≤ r) : HasDerivAt G 0 r := by
    have hexp_d : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A))
        (A * NormedSpace.exp (r • A)) r := by
      simpa only [one_mul, one_smul] using hasDerivAt_exp_smul_clm A 1 r
    refine (hexp_d.clm_apply (hd_I r)).congr_deriv ?_
    rw [hD_eq r.toNNReal, Real.coe_toNNReal r hr]
    have hc : Commute A (r • A) := by
      change A * (r • A) = (r • A) * A; rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    change (A * NormedSpace.exp (r • A)) (I r) +
      NormedSpace.exp (r • A) ((-A) (I r)) = 0
    rw [mul_apply_eq_comp, neg_apply, map_neg,
      ← mul_apply_eq_comp, hc.exp_right.eq, mul_apply_eq_comp]
    abel
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr ↦ hd_G_nonneg r (by rw [uIcc_of_le t.coe_nonneg] at hr; exact hr.1))
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  have hGt : G (t : ℝ) = 0 := by
    have hG0 : G 0 = 0 := by simp [G, I]
    rw [hG0, sub_zero] at hftc; exact hftc.symm
  have hI_t : I (t : ℝ) = 0 := by
    have hinv := congrArg (fun v ↦ NormedSpace.exp (-(t : ℝ) • A) v) hGt
    dsimp only [G] at hinv
    rw [map_zero, ← mul_apply_eq_comp,
      exp_neg_smul_mul_exp_smul_clm, one_apply_eq_self] at hinv
    exact hinv
  have hD_t : D t = 0 := by
    rw [hD_eq t, show ∫ u in (0 : ℝ)..(t : ℝ), D u.toNNReal = I t from rfl, hI_t, map_zero]
  exact sub_eq_zero.mp hD_t

/-- Existence and uniqueness of continuous solutions to the pathwise multivariate OU integral
equation for any continuous driving trajectory. -/
theorem existsUnique_continuous_multivariateOU_integral_eq (M : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (σ₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) {W : ι → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : ∀ i, Continuous (fun t ↦ W i t ω)) :
    ∃! Y : ℝ≥0 → EuclideanSpace ℝ ι, Continuous Y ∧
      ∀ t : ℝ≥0, Y t = x₀ + (∫ s in (0 : ℝ)..(t : ℝ),
        (-M.toEuclideanLin (Y s.toNNReal) + b)) +
        σ₀ • (WithLp.toLp 2 fun i ↦ W i t ω - W i 0 ω) :=
  ⟨fun t ↦ multivariateOUPathwise M b σ₀ x₀ W t ω,
    ⟨continuous_multivariateOUPathwise M b σ₀ x₀ hcont,
      multivariateOUPathwise_eq_integral M b σ₀ x₀ hcont⟩,
    fun _ ⟨hYc, hYi⟩ ↦
      funext (eq_multivariateOUPathwise_of_integral_eq M b σ₀ x₀ hcont hYc hYi)⟩

/-- **Pathwise time-shift cocycle identity**: for continuous driving paths,
$X_{s+r}(x_0, W) = X_r(X_s(x_0, W), W(\cdot + s) - W(s))$. -/
theorem multivariateOUPathwise_add (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) {W : ι → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : ∀ i, Continuous (fun t ↦ W i t ω)) (s r : ℝ≥0) :
    multivariateOUPathwise M b σ₀ x₀ W (s + r) ω =
      multivariateOUPathwise M b σ₀ (multivariateOUPathwise M b σ₀ x₀ W s ω)
        (fun i u ω' ↦ W i (s + u) ω' - W i s ω') r ω := by
  let A := toEuclideanCLM (𝕜 := ℝ) M
  let X := fun u ↦ multivariateOUPathwise M b σ₀ x₀ W u ω
  let Ws : ι → ℝ≥0 → Ω → ℝ := fun i u ω' ↦ W i (s + u) ω' - W i s ω'
  have hs_cont : Continuous (fun u ↦ X (s + u)) :=
    (continuous_multivariateOUPathwise M b σ₀ x₀ hcont).comp (continuous_const.add continuous_id)
  have hWs_cont : ∀ i, Continuous (fun u ↦ Ws i u ω) :=
    fun i ↦ ((hcont i).comp (continuous_const.add continuous_id)).sub continuous_const
  refine eq_multivariateOUPathwise_of_integral_eq M b σ₀ (X s) hWs_cont hs_cont (fun u ↦ ?_) r
  have hint_fun : Continuous fun v : ℝ ↦ -M.toEuclideanLin (X v.toNNReal) + b := by
    have heq : (fun v : ℝ ↦ -M.toEuclideanLin (X v.toNNReal) + b) =
        fun v : ℝ ↦ (-A) (X v.toNNReal) + b :=
      funext fun v ↦ by rw [← toEuclideanCLM_apply (𝕜 := ℝ) M]; rfl
    rw [heq]
    exact ((-A).continuous.comp
      ((continuous_multivariateOUPathwise M b σ₀ x₀ hcont).comp
        continuous_real_toNNReal)).add continuous_const
  have h1 := multivariateOUPathwise_eq_integral M b σ₀ x₀ hcont (s + u)
  have h2 := multivariateOUPathwise_eq_integral M b σ₀ x₀ hcont s
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint_fun.intervalIntegrable (μ := volume) 0 s)
    (hint_fun.intervalIntegrable (μ := volume) s ((s + u : ℝ≥0) : ℝ))
  have hshift : ∫ v in (0 : ℝ)..(u : ℝ), (-M.toEuclideanLin (X (s + v.toNNReal)) + b) =
      ∫ v in (s : ℝ)..((s + u : ℝ≥0) : ℝ), (-M.toEuclideanLin (X v.toNNReal) + b) := by
    have hc := intervalIntegral.integral_comp_add_right
      (fun v : ℝ ↦ -M.toEuclideanLin (X v.toNNReal) + b) (s : ℝ) (a := (0 : ℝ)) (b := (u : ℝ))
    rw [zero_add, add_comm (u : ℝ) (s : ℝ), ← NNReal.coe_add] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le u.coe_nonneg] at hv
    refine congrArg (fun q ↦ -M.toEuclideanLin (X q) + b) (NNReal.eq ?_)
    simp [Real.coe_toNNReal v hv.1, Real.coe_toNNReal (v + s) (add_nonneg hv.1 s.coe_nonneg),
      add_comm]
  have hvec : (WithLp.toLp 2 fun i ↦ W i (s + u) ω - W i 0 ω : EuclideanSpace ℝ ι) -
      (WithLp.toLp 2 fun i ↦ W i s ω - W i 0 ω : EuclideanSpace ℝ ι) =
      WithLp.toLp 2 fun i ↦ Ws i u ω - Ws i 0 ω := by
    ext i; dsimp only [Ws]; simp
  calc X (s + u) = X s + (X (s + u) - X s) := by abel
    _ = X s + ((∫ v in (0 : ℝ)..(u : ℝ), (-M.toEuclideanLin (X (s + v.toNNReal)) + b)) +
          σ₀ • ((WithLp.toLp 2 fun i ↦ W i (s + u) ω - W i 0 ω) -
            (WithLp.toLp 2 fun i ↦ W i s ω - W i 0 ω))) := by
        congr 1; dsimp only [X]; rw [h1, h2, ← hsplit, hshift, smul_sub]; abel
    _ = X s + (∫ v in (0 : ℝ)..(u : ℝ), (-M.toEuclideanLin (X (s + v.toNNReal)) + b)) +
          σ₀ • (WithLp.toLp 2 fun i ↦ Ws i u ω - Ws i 0 ω) := by
        rw [hvec]; abel

/-- **Filtration adaptedness**: if each coordinate $W_i$ is strongly $\mathcal{F}$-adapted and
every trajectory is continuous, then `multivariateOUPathwise` is strongly $\mathcal{F}$-adapted. -/
theorem stronglyAdapted_multivariateOUPathwise {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) {W : ι → ℝ≥0 → Ω → ℝ}
    (hadp : ∀ i, StronglyAdapted ℱ (W i)) (hcont : ∀ ω i, Continuous (fun t ↦ W i t ω)) :
    StronglyAdapted ℱ (multivariateOUPathwise M b σ₀ x₀ W) := by
  let A := toEuclideanCLM (𝕜 := ℝ) M
  let wVec : ℝ≥0 → Ω → EuclideanSpace ℝ ι :=
    fun s ω ↦ WithLp.toLp 2 fun i ↦ W i s ω - W i 0 ω
  have hw_adp : StronglyAdapted ℱ wVec := fun t ↦ by
    let : MeasurableSpace Ω := ℱ t
    have hsm (i : ι) : StronglyMeasurable[ℱ t] (fun ω ↦ W i t ω - W i 0 ω) :=
      (hadp i t).sub ((hadp i 0).mono (ℱ.mono (zero_le (a := t))))
    exact (PiLp.continuous_toLp 2 fun _ : ι ↦ ℝ).comp_stronglyMeasurable
      (measurable_pi_iff.mpr fun i ↦ (hsm i).measurable).stronglyMeasurable
  have hw_cont : ∀ ω, Continuous (fun t ↦ wVec t ω) := fun ω ↦ wVec_continuous (hcont ω)
  have hw_prog : IsStronglyProgressive ℱ wVec :=
    hw_adp.isStronglyProgressive_of_continuous hw_cont
  have hexp_pos : Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) := by
    simpa only [one_mul] using continuous_exp_smul_clm A 1
  have hexp_prog : IsStronglyProgressive ℱ
      (fun s ω ↦ NormedSpace.exp ((s : ℝ) • A) (wVec s ω)) := fun t ↦ by
    let : MeasurableSpace Ω := ℱ t
    have hc : Continuous (fun p : Iic t × EuclideanSpace ℝ ι ↦
        NormedSpace.exp ((p.1.val : ℝ) • A) p.2) :=
      (hexp_pos.comp (NNReal.continuous_coe.comp
        (continuous_subtypeVal.comp continuous_fst))).clm_apply continuous_snd
    exact hc.comp_stronglyMeasurable (measurable_fst.stronglyMeasurable.prodMk (hw_prog t))
  have hint_adp := hexp_prog.stronglyAdapted_timeIntegral
  intro t
  have heq : multivariateOUPathwise M b σ₀ x₀ W t = fun ω ↦
      multivariateOUMean M b (t : ℝ) x₀ + σ₀ • wVec t ω -
        σ₀ • (A (NormedSpace.exp (-(t : ℝ) • A)
          (∫ s in (0 : ℝ)..(t : ℝ), NormedSpace.exp ((s.toNNReal : ℝ) • A)
            (wVec s.toNNReal ω)))) :=
    funext fun ω ↦ by
      rw [multivariateOUPathwise_eq_exp_integral M b σ₀ x₀ (hcont ω) t]
      dsimp only [wVec, A]
      congr 4; refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le t.coe_nonneg] at hs
      rw [Real.coe_toNNReal s hs.1]
  rw [heq]
  let : MeasurableSpace Ω := ℱ t
  exact (stronglyMeasurable_const.add ((hw_adp t).const_smul σ₀)).sub
    (((A.comp (NormedSpace.exp (-(t : ℝ) • A))).continuous.comp_stronglyMeasurable
      (hint_adp t)).const_smul σ₀)

end PathwiseSDE

end ProbabilityTheory
