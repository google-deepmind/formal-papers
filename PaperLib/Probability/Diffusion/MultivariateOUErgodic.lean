module

public import PaperLib.Probability.Diffusion.MultivariateOULaw
public import PaperLib.Probability.Diffusion.MultivariateOUStationary
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.Probability.MarkovProcess.ErgodicAveraging
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Stationary Path-Space Measure, Ergodicity, and Birkhoff Theorem for OU Diffusions

This module constructs the stationary path-space law of the multivariate affine Ornstein–Uhlenbeck
diffusion
$$\mathrm{d}X_t = (-M X_t + b)\,\mathrm{d}t + \sigma_0\,\mathrm{d}W_t$$
on $C(\mathbb{R}_{\ge 0}, \mathbb{R}^\iota)$ and establishes its stationarity, shift invariance,
shift ergodicity, and continuous-time Birkhoff ergodic theorem from arbitrary initial states under
Hurwitz stability and standard Lean axioms.

## Main declarations

* `ProbabilityTheory.multivariateOUStationaryPathLaw`,
  `ProbabilityTheory.multivariateOUStationaryPathLaw_def`,
  `ProbabilityTheory.instIsProbabilityMeasureMultivariateOUStationaryPathLaw`,
  `ProbabilityTheory.hasLaw_eval_multivariateOUStationaryPathLaw`: stationary path-space
  probability measure obtained by binding `multivariateOUStationaryMeasure M b σ₀` with
  `multivariateOUPathLaw M b σ₀`, and its time-$t$ stationary Gaussian marginals.
* `ProbabilityTheory.measurePreserving_pathShift_multivariateOUStationaryPathLaw`,
  `ProbabilityTheory.ergodic_pathShift_multivariateOUStationaryPathLaw`: measure preservation and
  ergodicity of the unit-time path shift `pathShift 1` under
  `multivariateOUStationaryPathLaw M b σ₀` (covering both $\sigma_0 = 0$ and $\sigma_0 \ne 0$ via
  Pinsker's inequality and $\pi$-$\lambda$ factorization).
* `ProbabilityTheory.ae_tendsto_timeAvg_multivariateOUPathLaw`,
  `TauCeti.Probability.IsBrownianVector.ae_tendsto_timeAvg_multivariateOUPathwise`: continuous-time
  Birkhoff ergodic convergence $T^{-1} \int_0^T f(X_t)\,\mathrm{d}t \to \int f\,\mathrm{d}\pi$
  almost surely from every initial point $x_0 \in \mathbb{R}^\iota$ for quadratic-Lipschitz
  observables via synchronous coupling.

## References

* Sriram Nagaraj, *Joint Lyapunov Certificates for K-Agent Generative AI Governance: Stochastic
  Stability, Emergent Ensemble Risk, and Zero-Knowledge Governance Attestation*,
  arXiv:2608.09087 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Matrix TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

section ErgodicAndBirkhoff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma toEuclideanCLM_exp_neg_smul (M : Matrix ι ι ℝ) (s : ℝ) :
    open scoped Matrix.Norms.L2Operator in
    toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (s • (-M))) =
      NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M) := by
  open scoped Matrix.Norms.L2Operator in
  let instRatMat : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  have hmap := NormedSpace.map_exp (toEuclideanCLM (n := ι) (𝕜 := ℝ))
    (Matrix.continuous_toEuclideanCLM (ι := ι) (𝕜 := ℝ)) (s • (-M))
  rw [map_smul, map_neg] at hmap
  rw [hmap, smul_neg, ← neg_smul]

private lemma continuous_parametric_intervalIntegral {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {G : X → ℝ → E}
    (hG : Continuous (Function.uncurry G)) :
    Continuous (fun p : X × ℝ ↦ ∫ s in (0 : ℝ)..p.2, G p.1 s) := by
  rw [continuous_iff_continuousAt]; rintro ⟨x₀, t₀⟩; rw [Metric.continuousAt_iff']; intro ε hε
  let a : ℝ := min 0 (t₀ - 1); let M₀ : ℝ := max 0 (t₀ + 1)
  have hden : 0 < M₀ - a + 1 := by
    linarith [min_le_left (0 : ℝ) (t₀ - 1), le_max_left (0 : ℝ) (t₀ + 1)]
  let η : ℝ := ε / (2 * (M₀ - a + 1)); have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨V, W, hV, _, hx₀V, hIW, hVW⟩ := generalized_tube_lemma (s := {x₀}) (t := Icc a M₀)
    isCompact_singleton isCompact_Icc (isOpen_lt ((hG.comp (continuous_fst.prodMk
      continuous_snd)).dist (hG.comp ((continuous_const (y := x₀)).prodMk continuous_snd)))
      continuous_const)
    fun ⟨x, s⟩ ⟨hx, _⟩ ↦ by rw [mem_singleton_iff] at hx; subst hx; simpa using hη
  have hGx₀ : Continuous (G x₀) := hG.comp (continuous_const.prodMk continuous_id)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp
    ((intervalIntegral.continuous_primitive (μ := volume)
      (fun u v ↦ hGx₀.intervalIntegrable u v) 0).continuousAt (x := t₀)) (ε / 2) (half_pos hε)
  rw [nhds_prod_eq]
  refine Filter.mem_of_superset (Filter.prod_mem_prod (hV.mem_nhds (hx₀V rfl))
    (Metric.ball_mem_nhds t₀ (lt_min one_pos hδ₀_pos))) ?_
  rintro ⟨x, t⟩ ⟨hxV, ht_ball⟩; rw [Metric.mem_ball, Real.dist_eq] at ht_ball
  rcases abs_lt.mp (lt_of_lt_of_le ht_ball (min_le_left _ _)) with ⟨_, _⟩
  have ht_len : |t - 0| ≤ M₀ - a := by
    dsimp only [M₀, a]; rw [sub_zero, abs_le]
    exact ⟨by linarith [min_le_right (0 : ℝ) (t₀ - 1), le_max_left (0 : ℝ) (t₀ + 1)],
      by linarith [le_max_right (0 : ℝ) (t₀ + 1), min_le_left (0 : ℝ) (t₀ - 1)]⟩
  have hGx : Continuous (G x) := hG.comp (continuous_const.prodMk continuous_id)
  have h1 : dist (∫ s in (0 : ℝ)..t, G x s) (∫ s in (0 : ℝ)..t, G x₀ s) < ε / 2 := by
    rw [dist_eq_norm, ← intervalIntegral.integral_sub (hGx.intervalIntegrable _ _)
      (hGx₀.intervalIntegrable _ _)]
    refine ((intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_).trans
      (mul_le_mul_of_nonneg_left ht_len hη.le)).trans_lt
      ((mul_lt_mul_of_pos_left (lt_add_one _) hη).trans_eq
        (by dsimp only [η]; have hne := hden.ne'; field_simp))
    have hsub : uIcc (0 : ℝ) t ⊆ Icc a M₀ := fun u hu ↦ by
      rcases mem_uIcc.mp hu with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · exact ⟨(min_le_left _ _).trans h0, h1.trans (le_max_of_le_right (by linarith))⟩
      · exact ⟨(min_le_right _ _ |>.trans (by linarith)).trans h1, h0.trans (le_max_left _ _)⟩
    have hmem : (x, s) ∈ V ×ˢ W := ⟨hxV, hIW (hsub (uIoc_subset_uIcc hs))⟩
    exact ((dist_eq_norm _ _).symm.trans_lt (hVW hmem)).le
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add h1 (hδ₀ (lt_of_lt_of_le ht_ball (min_le_right _ _)))).trans_eq (add_halves ε))

/-- Stationary path-space law of the multivariate affine Ornstein–Uhlenbeck diffusion, obtained
by starting `multivariateOUPathLaw M b σ₀` from `multivariateOUStationaryMeasure M b σ₀`. -/
def multivariateOUStationaryPathLaw (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) : Measure C(ℝ≥0, EuclideanSpace ℝ ι) :=
  (multivariateOUStationaryMeasure M b σ₀).bind (multivariateOUPathLaw M b σ₀)

/-- Definitional equality for `ProbabilityTheory.multivariateOUStationaryPathLaw`. -/
theorem multivariateOUStationaryPathLaw_def (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) :
    multivariateOUStationaryPathLaw M b σ₀ =
      (multivariateOUStationaryMeasure M b σ₀).bind (multivariateOUPathLaw M b σ₀) := by
  unfold multivariateOUStationaryPathLaw; rfl

/-- `multivariateOUStationaryPathLaw M b σ₀` is a probability measure. -/
instance instIsProbabilityMeasureMultivariateOUStationaryPathLaw (M : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (σ₀ : ℝ) :
    IsProbabilityMeasure (multivariateOUStationaryPathLaw M b σ₀) :=
  ⟨by
    have hm := (isFellerPathLawFamily_multivariateOUPathLaw M b σ₀).measurable
    rw [multivariateOUStationaryPathLaw_def, Measure.bind_apply .univ hm.aemeasurable]
    simp⟩

/-- Under `multivariateOUStationaryPathLaw M b σ₀`, every time-$t$ marginal
$\gamma \mapsto \gamma(t)$ has the stationary Gaussian law
`multivariateOUStationaryMeasure M b σ₀` when $-M$ is Hurwitz stable. -/
theorem hasLaw_eval_multivariateOUStationaryPathLaw {M : Matrix ι ι ℝ}
    (hM : (-M).IsHurwitzStable) (b : EuclideanSpace ℝ ι) (σ₀ : ℝ) (t : ℝ≥0) :
    HasLaw (fun γ : C(ℝ≥0, EuclideanSpace ℝ ι) ↦ γ t)
      (multivariateOUStationaryMeasure M b σ₀)
      (multivariateOUStationaryPathLaw M b σ₀) := by
  refine ⟨(ContinuousMap.measurable_eval t).aemeasurable, ?_⟩
  rw [multivariateOUStationaryPathLaw_def,
    Measure.map_bind (isFellerPathLawFamily_multivariateOUPathLaw M b σ₀).measurable.aemeasurable
      (ContinuousMap.measurable_eval t).aemeasurable,
    show (fun x ↦ (multivariateOUPathLaw M b σ₀ x).map
        (fun γ : C(ℝ≥0, EuclideanSpace ℝ ι) ↦ γ t)) = multivariateOUKernel M b σ₀ t from
      funext fun x ↦ (hasLaw_eval_multivariateOUPathLaw M b σ₀ x t).map_eq]
  exact invariant_multivariateOUKernel hM b σ₀ t.coe_nonneg

private lemma map_pathShift_multivariateOUPathLaw (M : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (σ₀ : ℝ) (s : ℝ≥0) (x₀ : EuclideanSpace ℝ ι) :
    (multivariateOUPathLaw M b σ₀ x₀).map (pathShift s) =
      (multivariateOUKernel M b σ₀ s x₀).bind (multivariateOUPathLaw M b σ₀) := by
  have hm := (isFellerPathLawFamily_multivariateOUPathLaw (ι := ι) M b σ₀).measurable
  have hP := isMarkovPathLawFamily_multivariateOUPathLaw (ι := ι) M b σ₀
  have : IsProbabilityMeasure ((multivariateOUKernel M b σ₀ s x₀).bind
      (multivariateOUPathLaw M b σ₀)) :=
    ⟨by rw [Measure.bind_apply .univ hm.aemeasurable]; simp⟩
  refine Measure.ext fun B hB ↦ ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ B) (measure_ne_top _ B)]
  change ((multivariateOUPathLaw M b σ₀ x₀).map (pathShift s)).real B =
    ((multivariateOUKernel M b σ₀ s x₀).bind (multivariateOUPathLaw M b σ₀)).real B
  rw [Measure.bind_apply_real hm.aemeasurable hB (Eventually.of_forall fun _ ↦ measure_ne_top _ B),
    measureReal_def, Measure.map_apply (measurable_pathShift s) hB, ← measureReal_def,
    ← integral_indicator_one (hB.preimage (measurable_pathShift s)),
    show (pathShift s ⁻¹' B).indicator (1 : C(ℝ≥0, EuclideanSpace ℝ ι) → ℝ) =
      fun γ ↦ (1 : ℝ) * B.indicator (1 : C(ℝ≥0, EuclideanSpace ℝ ι) → ℝ) (pathShift s γ) from
      funext fun γ ↦ by by_cases h : pathShift s γ ∈ B <;> simp [Set.indicator, h],
    hP.markov_integral s x₀ (G := fun _ ↦ (1 : ℝ))
      (H := B.indicator (1 : C(ℝ≥0, EuclideanSpace ℝ ι) → ℝ)) (M₁ := 1) (M₂ := 1)
      measurable_const (measurable_const.indicator hB) (fun _ ↦ abs_one.le)
      (fun γ ↦ by by_cases h : γ ∈ B <;> simp [Set.indicator, h])]
  simp_rw [one_mul, integral_indicator_one hB]
  have him := integral_map (μ := multivariateOUPathLaw M b σ₀ x₀)
    (f := fun y ↦ (multivariateOUPathLaw M b σ₀ y).real B)
    (ContinuousMap.measurable_eval s).aemeasurable
    (ENNReal.measurable_toReal.comp ((Measure.measurable_coe hB).comp hm)).aestronglyMeasurable
  rw [(hasLaw_eval_multivariateOUPathLaw M b σ₀ x₀ s).map_eq] at him; exact him.symm

/-- When $-M$ is Hurwitz stable, the unit-time path shift `pathShift 1` preserves
`multivariateOUStationaryPathLaw M b σ₀`. -/
theorem measurePreserving_pathShift_multivariateOUStationaryPathLaw
    {M : Matrix ι ι ℝ} (hM : (-M).IsHurwitzStable) (b : EuclideanSpace ℝ ι) (σ₀ : ℝ) :
    MeasurePreserving (pathShift (1 : ℝ≥0))
      (multivariateOUStationaryPathLaw M b σ₀)
      (multivariateOUStationaryPathLaw M b σ₀) := by
  refine ⟨measurable_pathShift 1, ?_⟩
  have hm := (isFellerPathLawFamily_multivariateOUPathLaw (ι := ι) M b σ₀).measurable
  rw [multivariateOUStationaryPathLaw_def,
    Measure.map_bind hm.aemeasurable (measurable_pathShift 1).aemeasurable]
  simp_rw [map_pathShift_multivariateOUPathLaw]
  rw [← Measure.bind_bind (multivariateOUKernel M b σ₀ ((1 : ℝ≥0) : ℝ)).measurable.aemeasurable
      hm.aemeasurable]
  have hinv := invariant_multivariateOUKernel hM b σ₀ (zero_le_one : (0 : ℝ) ≤ 1)
  rw [Kernel.Invariant, ← NNReal.coe_one] at hinv
  exact congrArg (Measure.bind · (multivariateOUPathLaw M b σ₀)) hinv

private lemma tvDist_multivariateOUKernel_tendsto_zero {M : Matrix ι ι ℝ}
    (hM : (-M).IsHurwitzStable) (b : EuclideanSpace ℝ ι) {σ₀ : ℝ} (hσ : σ₀ ≠ 0)
    (x₁ x₂ : EuclideanSpace ℝ ι) :
    Tendsto (fun n : ℕ ↦
      tvDist (multivariateOUKernel M b σ₀ n x₁) (multivariateOUKernel M b σ₀ n x₂))
      atTop (𝓝 0) := by
  let S_inf := multivariateOUStationaryCov M σ₀
  have hS_inv_tend : Tendsto (fun n : ℕ ↦ (multivariateOUCov M σ₀ n)⁻¹) atTop (𝓝 S_inf⁻¹) := by
    have hcont : ContinuousAt (fun S : Matrix ι ι ℝ ↦ S⁻¹) S_inf := by
      simp_rw [Matrix.inv_def, Ring.inverse_eq_inv']
      exact (continuous_id.matrix_det.continuousAt.inv₀
        (posDef_multivariateOUStationaryCov hM hσ).det_pos.ne').smul
        continuous_id.matrix_adjugate.continuousAt
    exact hcont.tendsto.comp ((tendsto_multivariateOUCov hM σ₀).comp tendsto_natCast_atTop_atTop)
  let v : ℕ → EuclideanSpace ℝ ι := fun n ↦
    multivariateOUMean M b n x₂ - multivariateOUMean M b n x₁
  have hv_real : Tendsto (fun t : ℝ ↦
      multivariateOUMean M b t x₂ - multivariateOUMean M b t x₁) atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_multivariateOUMean hM b x₂).sub (tendsto_multivariateOUMean hM b x₁)
  have hv_tend : Tendsto v atTop (𝓝 0) := hv_real.comp tendsto_natCast_atTop_atTop
  let q : ℕ → ℝ := fun n ↦ ⟪v n, (multivariateOUCov M σ₀ n)⁻¹.toEuclideanLin (v n)⟫_ℝ
  have hq_tend : Tendsto q atTop (𝓝 0) := by
    have hlin : Continuous fun p : EuclideanSpace ℝ ι × Matrix ι ι ℝ ↦
        ⟪p.1, toEuclideanCLM (𝕜 := ℝ) p.2 p.1⟫_ℝ := continuous_fst.inner
      ((Matrix.continuous_toEuclideanCLM.comp continuous_snd).clm_apply continuous_fst)
    have hprod : Tendsto (fun n : ℕ ↦ (v n, (multivariateOUCov M σ₀ n)⁻¹)) atTop
        (𝓝 (0, S_inf⁻¹)) := by
      rw [nhds_prod_eq]; exact hv_tend.prodMk hS_inv_tend
    have hlim := ((hlin.continuousAt (x := (0, S_inf⁻¹))).tendsto.comp hprod).congr fun _ ↦ rfl
    rwa [inner_zero_left] at hlim
  have hsq_tend : Tendsto (fun n : ℕ ↦
      tvDist (multivariateOUKernel M b σ₀ n x₁) (multivariateOUKernel M b σ₀ n x₂) ^ 2)
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ hq_tend
    filter_upwards [eventually_ge_atTop 1] with n _
    have hn_pos : (0 : ℝ) < n := by positivity
    have hSn_pd := posDef_multivariateOUCov_of_pos M hσ hn_pos
    rw [multivariateOUKernel_of_nonneg M b σ₀ hn_pos.le x₁,
      multivariateOUKernel_of_nonneg M b σ₀ hn_pos.le x₂]
    have hfin := InformationTheory.klDiv_multivariateGaussian_ne_top
      (m₁ := multivariateOUMean M b n x₁) (m₂ := multivariateOUMean M b n x₂) hSn_pd hSn_pd
    have hofReal : ENNReal.ofReal (tvDist (multivariateGaussian (multivariateOUMean M b n x₁)
          (multivariateOUCov M σ₀ n)) (multivariateGaussian (multivariateOUMean M b n x₂)
          (multivariateOUCov M σ₀ n)) ^ 2) ≤ ENNReal.ofReal (2 * (InformationTheory.klDiv
          (multivariateGaussian (multivariateOUMean M b n x₁) (multivariateOUCov M σ₀ n))
          (multivariateGaussian (multivariateOUMean M b n x₂)
            (multivariateOUCov M σ₀ n))).toReal) := by
      rw [ENNReal.ofReal_pow tvDist_nonneg, MeasureTheory.ofReal_tvDist,
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hfin]
      exact TauCeti.etvDist_sq_le_two_mul_klDiv
    have hle := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg zero_le_two ENNReal.toReal_nonneg)).mp hofReal
    rw [InformationTheory.toReal_klDiv_multivariateGaussian_same_cov _ _ hSn_pd] at hle
    simpa [q, v, mul_assoc] using hle
  simpa [Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend).congr
    fun _ ↦ Real.sqrt_sq tvDist_nonneg

private lemma pathShift_one_iterate {S : Type*} [TopologicalSpace S] (n : ℕ)
    (γ : C(ℝ≥0, S)) : (pathShift (1 : ℝ≥0))^[n] γ = pathShift (n : ℝ≥0) γ := by
  induction n with
  | zero => simp [pathShift_zero]
  | succ n ih => rw [Function.iterate_succ_apply', ih, pathShift_add, add_comm, Nat.cast_succ]

/-- When $-M$ is Hurwitz stable, the unit-time path shift `pathShift 1` is ergodic with respect
to `multivariateOUStationaryPathLaw M b σ₀`. -/
theorem ergodic_pathShift_multivariateOUStationaryPathLaw
    {M : Matrix ι ι ℝ} (hM : (-M).IsHurwitzStable) (b : EuclideanSpace ℝ ι) (σ₀ : ℝ) :
    Ergodic (pathShift (1 : ℝ≥0)) (multivariateOUStationaryPathLaw M b σ₀) := by
  have hm := (isFellerPathLawFamily_multivariateOUPathLaw (ι := ι) M b σ₀).measurable
  refine Ergodic.of_preimage_eq
    (measurePreserving_pathShift_multivariateOUStationaryPathLaw hM b σ₀) fun A hA hinv ↦ ?_
  by_cases hσ : σ₀ = 0
  · subst hσ; let μ := multivariateOUStationaryMean M b
    have hpath : multivariateOUPathMap (ι := ι) M b 0 μ = fun _ ↦ ContinuousMap.const ℝ≥0 μ :=
      funext fun ω ↦ by
        ext t i; simp only [multivariateOUPathMap_apply, multivariateOUPathwise_apply, zero_smul,
          add_zero, sub_zero, ContinuousMap.const_apply]
        exact congrArg (fun v : EuclideanSpace ℝ ι ↦ v i)
          (multivariateOUMean_multivariateOUStationaryMean hM b (t : ℝ))
    have hP : multivariateOUStationaryPathLaw M b 0 =
        Measure.dirac (ContinuousMap.const ℝ≥0 μ) := by
      rw [multivariateOUStationaryPathLaw_def, multivariateOUStationaryMeasure_def,
        multivariateOUStationaryCov_zero_vol, multivariateGaussian_zero_right,
        Measure.dirac_bind hm, multivariateOUPathLaw_def,
        hpath, Measure.map_const, measure_univ, one_smul]
    rw [hP, Filter.eventuallyEmptyOrUniv_iff]
    by_cases hc : ContinuousMap.const ℝ≥0 μ ∈ A
    · exact Or.inl (ae_iff.mpr (by
        rw [show {a | a ∉ A} = Aᶜ from rfl, Measure.dirac_apply' _ hA.compl]; simp [hc]))
    · exact Or.inr (ae_iff.mpr (by
        rw [show {a | ¬ a ∉ A} = A from by ext; simp, Measure.dirac_apply' _ hA]; simp [hc]))
  · let P := multivariateOUPathLaw (ι := ι) M b σ₀
    let P_π := multivariateOUStationaryPathLaw M b σ₀
    have hP_markov := isMarkovPathLawFamily_multivariateOUPathLaw (ι := ι) M b σ₀
    let h : EuclideanSpace ℝ ι → ℝ := fun x ↦ (P x).real A
    have hh_meas : Measurable h :=
      ENNReal.measurable_toReal.comp ((Measure.measurable_coe hA).comp hm)
    have hh_bdd (x : EuclideanSpace ℝ ι) : |h x| ≤ 1 := by
      rw [abs_of_nonneg measureReal_nonneg, measureReal_def]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    have hinv_n (n : ℕ) : pathShift (n : ℝ≥0) ⁻¹' A = A := by
      induction n with
      | zero => ext γ; simp [pathShift_zero]
      | succ n ih =>
        ext γ; simp only [mem_preimage, Nat.cast_succ, add_comm (n : ℝ≥0) 1, ← pathShift_add]
        rw [← mem_preimage (f := pathShift 1), hinv, ← mem_preimage (f := pathShift n), ih]
    have hh_int (n : ℕ) (x : EuclideanSpace ℝ ι) :
        h x = ∫ y, h y ∂(multivariateOUKernel M b σ₀ (n : ℝ) x) := by
      have h1 : (P x).real A = ((P x).map (pathShift (n : ℝ≥0))).real A := by
        simp only [measureReal_def, Measure.map_apply (measurable_pathShift _) hA, hinv_n n]
      dsimp only [h, P]; rw [h1, map_pathShift_multivariateOUPathLaw,
        Measure.bind_apply_real hm.aemeasurable hA (Eventually.of_forall fun _ ↦
          measure_ne_top _ A)]; simp only [NNReal.coe_natCast]
    have hh_eq (x : EuclideanSpace ℝ ι) : h x = P_π.real A := by
      have hh_const (x₁ x₂ : EuclideanSpace ℝ ι) : h x₁ = h x₂ :=
        sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds
          (tvDist_multivariateOUKernel_tendsto_zero hM b hσ x₁ x₂)
          (Eventually.of_forall fun n ↦ by
            rw [hh_int n x₁, hh_int n x₂]
            simpa using abs_integral_sub_le_mul_tvDist zero_le_one hh_meas hh_bdd)))
      dsimp only [P_π]; rw [multivariateOUStationaryPathLaw_def, Measure.bind_apply_real
        hm.aemeasurable hA (Eventually.of_forall fun _ ↦ measure_ne_top _ A)]
      simp_rw [show ∀ y, (multivariateOUPathLaw M b σ₀ y).real A = h x from fun y ↦ hh_const y x]
      rw [integral_const, probReal_univ, one_smul]
    let 𝒮 : Set (Set C(ℝ≥0, EuclideanSpace ℝ ι)) :=
      {S | ∃ n : ℕ, MeasurableSet[MeasurableSpace.comap (pathStop (n : ℝ≥0)) inferInstance] S}
    have h𝒮_pi : IsPiSystem 𝒮 := fun S₁ ⟨n₁, hS₁⟩ S₂ ⟨n₂, hS₂⟩ _ ↦ by
      obtain ⟨T₁, hT₁, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS₁
      obtain ⟨T₂, hT₂, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS₂
      refine ⟨max n₁ n₂, MeasurableSpace.measurableSet_comap.mpr
        ⟨pathStop (n₁ : ℝ≥0) ⁻¹' T₁ ∩ pathStop (n₂ : ℝ≥0) ⁻¹' T₂,
          (hT₁.preimage (measurable_pathStop _)).inter (hT₂.preimage (measurable_pathStop _)),
          by ext γ; simp only [mem_preimage, mem_inter_iff, pathStop_pathStop,
            min_eq_left (Nat.cast_le.mpr (le_max_left n₁ n₂)),
            min_eq_left (Nat.cast_le.mpr (le_max_right n₁ n₂))]⟩⟩
    have h𝒮_gen : (inferInstance : MeasurableSpace C(ℝ≥0, EuclideanSpace ℝ ι)) =
        MeasurableSpace.generateFrom 𝒮 := by
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun S ⟨_, hS⟩ ↦
        let ⟨T, hT, hEq⟩ := MeasurableSpace.measurableSet_comap.mp hS
        hEq ▸ hT.preimage (measurable_pathStop _))
      rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval_of_dense dense_univ]
      refine iSup_le fun t S hS ↦ ?_
      obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
      refine MeasurableSpace.measurableSet_generateFrom ⟨⌈(t.val : ℝ)⌉₊,
        MeasurableSpace.measurableSet_comap.mpr ⟨(fun γ ↦ γ t.val) ⁻¹' B,
          hB.preimage (ContinuousMap.measurable_eval t.val), by ext γ; simp [mem_preimage,
            pathStop_apply, min_eq_left (by exact_mod_cast Nat.le_ceil (t.val : ℝ) :
              t.val ≤ (⌈(t.val : ℝ)⌉₊ : ℝ≥0))]⟩⟩
    have hsplit : ∀ S, MeasurableSet S → P_π.real (S ∩ A) = P_π.real S * P_π.real A := by
      refine MeasurableSpace.induction_on_inter h𝒮_gen h𝒮_pi (by simp) (fun S hS ↦ ?_)
        (fun S hSm hC ↦ ?_) (fun f hdisj hf_meas hfC ↦ ?_)
      · obtain ⟨n, hSn⟩ := hS; obtain ⟨T, hT, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hSn
        have hSm := hT.preimage (measurable_pathStop (n : ℝ≥0) (S := EuclideanSpace ℝ ι))
        dsimp only [P_π]; rw [multivariateOUStationaryPathLaw_def,
          Measure.bind_apply_real hm.aemeasurable (hSm.inter hA)
            (Eventually.of_forall fun _ ↦ measure_ne_top _ _),
          Measure.bind_apply_real hm.aemeasurable hSm
            (Eventually.of_forall fun _ ↦ measure_ne_top _ _), ← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
        rw [← integral_indicator_one (hSm.inter hA), ← integral_indicator_one hSm,
          ← integral_mul_const,
          show ((pathStop (n : ℝ≥0) ⁻¹' T) ∩ A).indicator
              (1 : C(ℝ≥0, EuclideanSpace ℝ ι) → ℝ) =
            fun γ ↦ T.indicator (1 : C(ℝ≥0, EuclideanSpace ℝ ι) → ℝ) (pathStop (n : ℝ≥0) γ) *
              A.indicator (1 : C(ℝ≥0, EuclideanSpace ℝ ι) → ℝ) (pathShift (n : ℝ≥0) γ) from
            funext fun γ ↦ by
              have hiff : pathShift (n : ℝ≥0) γ ∈ A ↔ γ ∈ A := by
                rw [← mem_preimage (f := pathShift _), hinv_n n]
              by_cases h1 : pathStop (n : ℝ≥0) γ ∈ T <;>
                by_cases h2 : γ ∈ A <;> simp [Set.indicator, h1, h2, hiff],
          hP_markov.markov_integral (n : ℝ≥0) x
            (G := T.indicator (1 : C(ℝ≥0, EuclideanSpace ℝ ι) → ℝ))
            (H := A.indicator (1 : C(ℝ≥0, EuclideanSpace ℝ ι) → ℝ)) (M₁ := 1) (M₂ := 1)
            (measurable_const.indicator hT) (measurable_const.indicator hA)
            (fun γ ↦ by by_cases h1 : γ ∈ T <;> simp [Set.indicator, h1])
            (fun γ ↦ by by_cases h2 : γ ∈ A <;> simp [Set.indicator, h2])]
        refine integral_congr_ae (Eventually.of_forall fun γ ↦ ?_); dsimp only
        rw [integral_indicator_one hA]
        change T.indicator 1 (pathStop (n : ℝ≥0) γ) * h (γ (n : ℝ≥0)) = _
        rw [hh_eq]; dsimp only [P_π]; rw [multivariateOUStationaryPathLaw_def]
        by_cases h1 : pathStop (n : ℝ≥0) γ ∈ T <;> simp [Set.indicator, h1]
      · have hadd := measureReal_union (μ := P_π) (s₁ := S ∩ A) (s₂ := Sᶜ ∩ A)
          (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1 h1.1) (hSm.compl.inter hA)
        rw [show (S ∩ A) ∪ (Sᶜ ∩ A) = A by ext γ; by_cases hγ : γ ∈ S <;> simp [hγ]] at hadd
        rw [show P_π.real (Sᶜ ∩ A) = P_π.real A - P_π.real (S ∩ A) by linarith,
          hC, measureReal_compl hSm, probReal_univ]; ring
      · have hdisjA : Pairwise (Function.onFun Disjoint fun i ↦ f i ∩ A) :=
          fun i j hij ↦ (hdisj hij).mono inter_subset_left inter_subset_left
        rw [iUnion_inter, measureReal_def, measure_iUnion hdisjA (fun i ↦ (hf_meas i).inter hA),
          ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _)]
        simp_rw [← measureReal_def, hfC]; rw [tsum_mul_right]; congr 1
        rw [measureReal_def, measure_iUnion hdisj hf_meas,
          ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _)]; rfl
    have hsq := hsplit A hA; rw [inter_self] at hsq
    rw [Filter.eventuallyEmptyOrUniv_iff]
    rcases (mul_eq_zero.mp (by linarith : P_π.real A * (P_π.real A - 1) = 0)).imp
        id sub_eq_zero.mp with h0 | h1
    · refine Or.inr (ae_iff.mpr ?_); rw [show {a | ¬ a ∉ A} = A from by ext; simp]
      simpa [measureReal_def, ENNReal.toReal_eq_zero_iff, measure_ne_top] using h0
    · have hc : P_π.real Aᶜ = 0 := by rw [measureReal_compl hA, probReal_univ, h1, sub_self]
      refine Or.inl (ae_iff.mpr ?_); rw [show {a | a ∉ A} = Aᶜ from rfl]
      simpa [measureReal_def, ENNReal.toReal_eq_zero_iff, measure_ne_top] using hc

private def unitInt (f : EuclideanSpace ℝ ι → ℝ) (η : C(ℝ≥0, EuclideanSpace ℝ ι)) : ℝ :=
  ∫ s in (0 : ℝ)..(1 : ℝ), f (η s.toNNReal)

omit [Fintype ι] [DecidableEq ι] in
private lemma continuous_comp_nnreal {f : EuclideanSpace ℝ ι → ℝ} (hf : Continuous f)
    (γ : C(ℝ≥0, EuclideanSpace ℝ ι)) : Continuous fun t : ℝ ↦ f (γ t.toNNReal) :=
  hf.comp (γ.continuous.comp continuous_real_toNNReal)

private def goodPathSet (f : EuclideanSpace ℝ ι → ℝ) (L : ℝ) :
    Set C(ℝ≥0, EuclideanSpace ℝ ι) :=
  {γ | Tendsto (fun n ↦ birkhoffAverage ℝ (pathShift (1 : ℝ≥0)) (unitInt (ι := ι) f) n γ)
    atTop (𝓝 L)}

omit [Fintype ι] [DecidableEq ι] in
private lemma measurableSet_goodPathSet {f : EuclideanSpace ℝ ι → ℝ} (hf : Continuous f)
    (L : ℝ) : MeasurableSet (goodPathSet (ι := ι) f L) := by
  have hG_cont : Continuous (unitInt (ι := ι) f) := (continuous_parametric_intervalIntegral
    (G := fun (η : C(ℝ≥0, EuclideanSpace ℝ ι)) (s : ℝ) ↦ f (η s.toNNReal))
    (hf.comp (continuous_eval.comp (continuous_fst.prodMk
      (continuous_real_toNNReal.comp continuous_snd))))).comp
    (continuous_id.prodMk (continuous_const (y := (1 : ℝ))))
  have hshift_cont (k : ℕ) : Continuous ((pathShift (1 : ℝ≥0))^[k] :
      C(ℝ≥0, EuclideanSpace ℝ ι) → C(ℝ≥0, EuclideanSpace ℝ ι)) := by
    induction k with
    | zero => exact continuous_id
    | succ k ih => simpa [Function.iterate_succ'] using ih.comp (continuous_pathShift 1)
  have hsum_cont (n : ℕ) : Continuous (birkhoffSum (pathShift (1 : ℝ≥0)) (unitInt f) n) := by
    induction n with
    | zero => rw [birkhoffSum_zero]; exact continuous_zero
    | succ n ih => simpa only [birkhoffSum_succ] using ih.add (hG_cont.comp (hshift_cont n))
  have heq : goodPathSet (ι := ι) f L = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ (n : ℕ) (_ : N ≤ n),
      {γ | dist (birkhoffAverage ℝ (pathShift (1 : ℝ≥0)) (unitInt f) n γ) L <
        ((k : ℝ) + 1)⁻¹} := by
    ext γ; simp only [goodPathSet, mem_ofPred_eq, mem_iInter, mem_iUnion, Metric.tendsto_atTop]
    exact ⟨fun h k ↦ let ⟨N, hN⟩ := h ((k : ℝ) + 1)⁻¹ (by positivity); ⟨N, fun n hn ↦ hN n hn⟩,
      fun h ε hε ↦ let ⟨k, hk⟩ := exists_nat_one_div_lt hε; let ⟨N, hN⟩ := h k
        ⟨N, fun n hn ↦ (hN n hn).trans (by simpa [one_div] using hk)⟩⟩
  rw [heq]; exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      (Metric.isOpen_ball.preimage ((continuous_const (y := (n : ℝ)⁻¹)).smul
        (hsum_cont n))).measurableSet

omit [Fintype ι] [DecidableEq ι] in
private lemma integral_shift_unitInt (g : EuclideanSpace ℝ ι → ℝ)
    (γ : C(ℝ≥0, EuclideanSpace ℝ ι)) (m : ℕ) :
    ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), g (γ t.toNNReal) =
      unitInt (ι := ι) g ((pathShift (1 : ℝ≥0))^[m] γ) := by
  dsimp only [unitInt]
  have hshift := intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ g (γ u.toNNReal)) (m : ℝ)
    (a := (0 : ℝ)) (b := (1 : ℝ))
  rw [zero_add, add_comm (1 : ℝ) m, ← Nat.cast_succ] at hshift; rw [← hshift]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le zero_le_one] at hs; rw [pathShift_one_iterate, pathShift_apply]
  congr 2; ext; simp [Real.coe_toNNReal s hs.1,
    Real.coe_toNNReal (s + m) (add_nonneg hs.1 (Nat.cast_nonneg m))]

omit [Fintype ι] [DecidableEq ι] in
private lemma integral_zero_nat_eq_birkhoffSum {f : EuclideanSpace ℝ ι → ℝ} (hf : Continuous f)
    (γ : C(ℝ≥0, EuclideanSpace ℝ ι)) (m : ℕ) :
    ∫ t in (0 : ℝ)..(m : ℝ), f (γ t.toNNReal) =
      birkhoffSum (pathShift (1 : ℝ≥0)) (unitInt (ι := ι) f) m γ := by
  induction m with
  | zero => simp [birkhoffSum_zero_apply]
  | succ m ih =>
    have hfγ := continuous_comp_nnreal hf γ
    rw [← intervalIntegral.integral_add_adjacent_intervals (hfγ.intervalIntegrable 0 m)
      (hfγ.intervalIntegrable m ((m + 1 : ℕ) : ℝ)), ih, integral_shift_unitInt f γ m,
      birkhoffSum_succ_apply]

omit [Fintype ι] [DecidableEq ι] in
private lemma birkhoffAvg_unitInt {f : EuclideanSpace ℝ ι → ℝ} (hf : Continuous f)
    (γ : C(ℝ≥0, EuclideanSpace ℝ ι)) (n : ℕ) :
    birkhoffAverage ℝ (pathShift (1 : ℝ≥0)) (unitInt (ι := ι) f) n γ =
      (n : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(n : ℝ), f (γ t.toNNReal) := by
  simp [birkhoffAverage, integral_zero_nat_eq_birkhoffSum hf]

omit [Fintype ι] [DecidableEq ι] in
private lemma tendsto_timeAvg_of_mem_goodPathSet {f : EuclideanSpace ℝ ι → ℝ} (hf : Continuous f)
    {μf μabs : ℝ} {γ : C(ℝ≥0, EuclideanSpace ℝ ι)}
    (hγf : γ ∈ goodPathSet (ι := ι) f μf)
    (hγa : γ ∈ goodPathSet (ι := ι) (fun y ↦ |f y|) μabs) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, f (γ t.toNNReal)) atTop (𝓝 μf) := by
  have hfγ := continuous_comp_nnreal hf γ
  have hSplit : ∀ᶠ T : ℝ in atTop, ((⌊T⌋₊ : ℝ) / T) * birkhoffAverage ℝ (pathShift (1 : ℝ≥0))
        (unitInt f) ⌊T⌋₊ γ + T⁻¹ * ∫ t in (⌊T⌋₊ : ℝ)..T, f (γ t.toNNReal) =
      T⁻¹ * ∫ t in (0 : ℝ)..T, f (γ t.toNNReal) :=
    eventually_ge_atTop (1 : ℝ) |>.mono fun T hT ↦ by
      have hn_pos : (0 : ℝ) < ⌊T⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hT
      rw [birkhoffAvg_unitInt hf, div_eq_mul_inv, mul_right_comm _ T⁻¹,
        ← mul_assoc (⌊T⌋₊ : ℝ) (⌊T⌋₊ : ℝ)⁻¹, mul_inv_cancel₀ hn_pos.ne', one_mul,
        mul_comm _ T⁻¹, ← mul_add, intervalIntegral.integral_add_adjacent_intervals
          (hfγ.intervalIntegrable 0 ⌊T⌋₊) (hfγ.intervalIntegrable ⌊T⌋₊ T)]
  have h1 : Tendsto (fun T : ℝ ↦ ((⌊T⌋₊ : ℝ) / T) *
      birkhoffAverage ℝ (pathShift (1 : ℝ≥0)) (unitInt f) ⌊T⌋₊ γ) atTop (𝓝 μf) := by
    simpa [one_mul] using tendsto_nat_floor_div_atTop.mul (hγf.comp tendsto_nat_floor_atTop)
  have htail_nat : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * unitInt (fun y ↦ |f y|) ((pathShift (1 : ℝ≥0))^[n] γ)) atTop (𝓝 0) := by
    have hsucc : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ)).add tendsto_inv_atTop_nhds_zero_nat).congr'
        (eventually_ge_atTop 1 |>.mono fun n hn ↦ by
          have : (n : ℝ) ≠ 0 := by positivity
          field_simp)
    have hdiff := (hsucc.mul (hγa.comp (tendsto_add_atTop_nat 1))).sub hγa
    rw [one_mul, sub_self] at hdiff
    refine hdiff.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [Function.comp_apply]
    simp only [birkhoffAverage, birkhoffSum_succ_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp; ring
  have h2 : Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (⌊T⌋₊ : ℝ)..T, f (γ t.toNNReal)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (htail_nat.comp tendsto_nat_floor_atTop)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hlo : (⌊T⌋₊ : ℝ) ≤ T := Nat.floor_le (by linarith)
    have hn_pos : (0 : ℝ) < ⌊T⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hT
    have hT_pos : 0 < T := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hT_pos.le)]
    calc T⁻¹ * |∫ t in (⌊T⌋₊ : ℝ)..T, f (γ t.toNNReal)|
        ≤ (⌊T⌋₊ : ℝ)⁻¹ * ∫ t in (⌊T⌋₊ : ℝ)..T, |f (γ t.toNNReal)| := by
          gcongr; exact intervalIntegral.abs_integral_le_integral_abs hlo
      _ ≤ (⌊T⌋₊ : ℝ)⁻¹ * ∫ t in (⌊T⌋₊ : ℝ)..((⌊T⌋₊ + 1 : ℕ) : ℝ), |f (γ t.toNNReal)| := by
          gcongr; exact intervalIntegral.integral_mono_interval le_rfl hlo
            (by exact_mod_cast (Nat.lt_floor_add_one T).le) (Eventually.of_forall fun _ ↦
              abs_nonneg _) ((continuous_comp_nnreal hf.abs γ).intervalIntegrable _ _)
      _ = (⌊T⌋₊ : ℝ)⁻¹ * unitInt (fun y ↦ |f y|) ((pathShift (1 : ℝ≥0))^[⌊T⌋₊] γ) := by
          rw [integral_shift_unitInt (fun y ↦ |f y|) γ ⌊T⌋₊]
  simpa using (h1.add h2).congr' hSplit

private lemma ae_mem_goodPathSet_stationary {M : Matrix ι ι ℝ} (hM : (-M).IsHurwitzStable)
    (b : EuclideanSpace ℝ ι) (σ₀ : ℝ) {f : EuclideanSpace ℝ ι → ℝ} (hf : Continuous f)
    (hf_bdd : ∃ C ≥ 0, ∀ y : EuclideanSpace ℝ ι, |f y| ≤ C * (1 + ‖y‖ ^ 2)) :
    ∀ᵐ γ ∂(multivariateOUStationaryPathLaw M b σ₀),
      γ ∈ goodPathSet (ι := ι) f (∫ y, f y ∂(multivariateOUStationaryMeasure M b σ₀)) := by
  let π := multivariateOUStationaryMeasure M b σ₀
  let P_π := multivariateOUStationaryPathLaw M b σ₀; obtain ⟨C, _, hfb⟩ := hf_bdd
  have hnorm2_int : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) π := by
    dsimp only [π]; rw [multivariateOUStationaryMeasure_def]
    exact (IsGaussian.memLp_id _ 2 (by norm_num)).integrable_norm_pow'
  have hf_int : Integrable f π := Integrable.mono'
    (((integrable_const (1 : ℝ)).add hnorm2_int).const_mul C) hf.aestronglyMeasurable
    (Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hfb y)
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  have hlaw (s : ℝ) := hasLaw_eval_multivariateOUStationaryPathLaw hM b σ₀ s.toNNReal
  have hmap_int {g : EuclideanSpace ℝ ι → ℝ} (hg : Continuous g) (s : ℝ) :
      ∫ γ, g (γ s.toNNReal) ∂P_π = ∫ y, g y ∂π := by
    dsimp only [π, P_π]; rw [← (hlaw s).map_eq, integral_map
      (ContinuousMap.measurable_eval s.toNNReal).aemeasurable hg.aestronglyMeasurable]
  have hF_meas : Measurable (Function.uncurry fun (γ : C(ℝ≥0, EuclideanSpace ℝ ι)) (s : ℝ) ↦
      f (γ s.toNNReal)) := hf.measurable.comp (continuous_eval.comp (continuous_fst.prodMk
    (continuous_real_toNNReal.comp continuous_snd))).measurable
  have hF_int : Integrable (Function.uncurry fun (γ : C(ℝ≥0, EuclideanSpace ℝ ι)) (s : ℝ) ↦
      f (γ s.toNNReal)) (P_π.prod ν) := by
    rw [integrable_prod_iff' hF_meas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun s ↦ ?_, ?_⟩
    · dsimp only [π, P_π] at hf_int ⊢
      change Integrable (f ∘ fun γ : C(ℝ≥0, EuclideanSpace ℝ ι) ↦ γ s.toNNReal) _
      rw [← integrable_map_measure hf.aestronglyMeasurable
        (ContinuousMap.measurable_eval s.toNNReal).aemeasurable]
      simpa only [(hlaw s).map_eq] using hf_int
    · simp only [Function.uncurry_apply_pair]
      simp_rw [show ∀ s : ℝ, ∫ γ, ‖f (γ s.toNNReal)‖ ∂P_π = ∫ y, ‖f y‖ ∂π from
        fun s ↦ hmap_int hf.norm s]; exact integrable_const _
  have hG_eq : unitInt (ι := ι) f = fun γ ↦ ∫ s, f (γ s.toNNReal) ∂ν :=
    funext fun γ ↦ by dsimp [unitInt, ν]; rw [intervalIntegral.integral_of_le zero_le_one]
  have hG_int : Integrable (unitInt (ι := ι) f) P_π := by
    rw [hG_eq]; exact hF_int.integral_prod_left
  have hG_exp : ∫ γ, unitInt (ι := ι) f γ ∂P_π = ∫ y, f y ∂π := by
    have hs := integral_prod_symm _ hF_int; have hp := integral_prod _ hF_int
    simp only [Function.uncurry_apply_pair] at hs hp
    rw [hG_eq]; dsimp only; rw [← hp, hs]; simp_rw [hmap_int hf, integral_const, probReal_univ,
      one_smul]
  have h_erg := (ergodic_pathShift_multivariateOUStationaryPathLaw hM b σ₀
    ).ae_tendsto_birkhoffAverage_integral hG_int
  dsimp only [P_π, π] at h_erg hG_exp; rwa [hG_exp] at h_erg

omit [DecidableEq ι] in
private lemma quadBound_of_quadLip {f : EuclideanSpace ℝ ι → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf_lip : ∀ y z : EuclideanSpace ℝ ι, |f y - f z| ≤ C * (1 + ‖y‖ + ‖z‖) * ‖y - z‖) :
    ∃ C' ≥ 0, ∀ y : EuclideanSpace ℝ ι, |f y| ≤ C' * (1 + ‖y‖ ^ 2) := by
  refine ⟨|f 0| + 2 * C, by positivity, fun y ↦ ?_⟩
  have h0 := hf_lip y 0; rw [norm_zero, add_zero, sub_zero] at h0
  have h1 : |f y| ≤ |f 0| + C * (1 + ‖y‖) * ‖y‖ := by
    linarith [abs_sub_abs_le_abs_sub (f y) (f 0)]
  have h2 : (1 + ‖y‖) * ‖y‖ ≤ 2 * (1 + ‖y‖ ^ 2) := by nlinarith [norm_nonneg y]
  calc |f y| ≤ |f 0| + C * (2 * (1 + ‖y‖ ^ 2)) := by nlinarith [hC, h1, h2]
    _ ≤ (|f 0| + 2 * C) * (1 + ‖y‖ ^ 2) := by nlinarith [sq_nonneg ‖y‖, abs_nonneg (f 0)]

omit [DecidableEq ι] in
private lemma tendsto_goodPathSet_of_coupled {γ₀ γ₁ : C(ℝ≥0, EuclideanSpace ℝ ι)}
    {g : EuclideanSpace ℝ ι → ℝ} (hg_cont : Continuous g) {C R₀ α L0 Lg : ℝ}
    (hC : 0 ≤ C) (hR₀ : 0 ≤ R₀) (hα : 0 < α)
    (hg_lip : ∀ y z : EuclideanSpace ℝ ι, |g y - g z| ≤ C * (1 + ‖y‖ + ‖z‖) * ‖y - z‖)
    (hdiff : ∀ t : ℝ≥0, ‖γ₀ t - γ₁ t‖ ≤ R₀ * Real.exp (-α * (t : ℝ)))
    (h1 : γ₁ ∈ goodPathSet (ι := ι) g Lg)
    (hL0 : γ₁ ∈ goodPathSet (ι := ι) (fun y ↦ ‖y‖ ^ 2) L0) :
    γ₀ ∈ goodPathSet (ι := ι) g Lg := by
  have hpt (t : ℝ≥0) : |g (γ₀ t) - g (γ₁ t)| ≤
      C * (2 + R₀ + ‖γ₁ t‖ ^ 2) * (R₀ * Real.exp (-α * (t : ℝ))) := by
    have hdu : ‖γ₀ t - γ₁ t‖ ≤ R₀ := (hdiff t).trans (mul_le_of_le_one_right hR₀
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le)
        t.coe_nonneg)))
    have h2x : 2 * ‖γ₁ t‖ ≤ 1 + ‖γ₁ t‖ ^ 2 := by nlinarith [sq_nonneg (‖γ₁ t‖ - 1)]
    have htri : ‖γ₀ t‖ ≤ ‖γ₁ t‖ + R₀ := (norm_add_le (γ₁ t) (γ₀ t - γ₁ t)).trans'
      (by rw [add_sub_cancel]) |>.trans (by linarith)
    exact (hg_lip (γ₀ t) (γ₁ t)).trans (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC)
      (hdiff t) (norm_nonneg _) (mul_nonneg hC (by nlinarith [hR₀, sq_nonneg ‖γ₁ t‖])))
  have hdiff_tend : Tendsto (fun n : ℕ ↦
      |birkhoffAverage ℝ (pathShift (1 : ℝ≥0)) (unitInt g) n γ₀ -
        birkhoffAverage ℝ (pathShift (1 : ℝ≥0)) (unitInt g) n γ₁|) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let B₀ : ℝ := C * R₀ * (2 + R₀ + (L0 + 1))
    have hL0_nn : 0 ≤ L0 := ge_of_tendsto hL0 (Eventually.of_forall fun n ↦ by
      dsimp [birkhoffAverage, birkhoffSum, unitInt]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦
        intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _))
    have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
    have hexp_t : Tendsto (fun m : ℕ ↦ B₀ * Real.exp (-α * (m : ℝ))) atTop (𝓝 0) := by
      simpa only [neg_mul, mul_zero, Function.comp_apply] using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)
          tendsto_natCast_atTop_atTop)).const_mul B₀
    obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp hexp_t) (ε / 4) (by linarith)
    let M₀ : ℕ := max M₁ 1
    have hM₀_exp : B₀ * Real.exp (-α * (M₀ : ℝ)) < ε / 4 := by
      have hd := hM₁ M₀ (le_max_left _ _)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hB₀ (Real.exp_pos _).le)] at hd
    let I₀ : ℝ := ∫ t in (0 : ℝ)..(M₀ : ℝ), |g (γ₀ t.toNNReal) - g (γ₁ t.toNNReal)|
    obtain ⟨N1, hN1⟩ := exists_nat_gt (2 * I₀ / ε)
    obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp hL0) 1 one_pos
    refine ⟨max (max M₀ N1) N2, fun n hn ↦ ?_⟩
    have hnM : M₀ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
    have hn1 : N1 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
    have hn2 : N2 ≤ n := (le_max_right _ _).trans hn
    have hn_pos : (0 : ℝ) < n := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right M₁ 1).trans hnM))
    have hg0c := continuous_comp_nnreal hg_cont γ₀
    have hg1c := continuous_comp_nnreal hg_cont γ₁
    have hdiff_c : Continuous fun t : ℝ ↦ |g (γ₀ t.toNNReal) - g (γ₁ t.toNNReal)| :=
      (hg0c.sub hg1c).abs
    have hnorm2_c : Continuous fun t : ℝ ↦ ‖γ₁ t.toNNReal‖ ^ 2 :=
      continuous_comp_nnreal (f := fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2)
        (continuous_norm.pow 2) γ₁
    let K₀ : ℝ := C * R₀ * Real.exp (-α * (M₀ : ℝ))
    let ψ : ℝ → ℝ := fun t ↦ 2 + R₀ + ‖γ₁ t.toNNReal‖ ^ 2
    have hdom_c : Continuous fun t : ℝ ↦ K₀ * ψ t :=
      continuous_const.mul (continuous_const.add hnorm2_c)
    have hbound_tail : ∫ t in (M₀ : ℝ)..(n : ℝ), |g (γ₀ t.toNNReal) - g (γ₁ t.toNNReal)| ≤
        K₀ * ∫ t in (0 : ℝ)..(n : ℝ), ψ t := by
      have hpt_on : ∀ t ∈ Icc (M₀ : ℝ) n,
          |g (γ₀ t.toNNReal) - g (γ₁ t.toNNReal)| ≤ K₀ * ψ t := fun t ht ↦ by
        have hex : Real.exp (-α * (t.toNNReal : ℝ)) ≤ Real.exp (-α * (M₀ : ℝ)) :=
          Real.exp_le_exp.mpr (by
            rw [Real.coe_toNNReal t ((Nat.cast_nonneg M₀).trans ht.1)]; nlinarith [ht.1, hα])
        refine (hpt t.toNNReal).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          hex hR₀) (mul_nonneg hC (by positivity))).trans_eq ?_)
        dsimp [K₀, ψ]; ring
      exact (intervalIntegral.integral_mono_on (Nat.cast_le.mpr hnM)
          (hdiff_c.intervalIntegrable _ _) (hdom_c.intervalIntegrable _ _) hpt_on).trans
        ((intervalIntegral.integral_mono_interval (Nat.cast_nonneg _) (Nat.cast_le.mpr hnM)
          le_rfl (Eventually.of_forall fun t ↦ by dsimp [K₀, ψ]; positivity)
          (hdom_c.intervalIntegrable _ _)).trans_eq (intervalIntegral.integral_const_mul _ _))
    have hint_2n : (n : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(n : ℝ), ψ t ≤ 2 + R₀ + (L0 + 1) := by
      have hsum_int : ∫ t in (0 : ℝ)..(n : ℝ), ψ t =
          (2 + R₀) * (n : ℝ) + ∫ t in (0 : ℝ)..(n : ℝ), ‖γ₁ t.toNNReal‖ ^ 2 := by
        dsimp only [ψ]; rw [intervalIntegral.integral_add (intervalIntegrable_const :
          IntervalIntegrable (fun _ : ℝ ↦ 2 + R₀) volume 0 n) (hnorm2_c.intervalIntegrable 0 n)]
        simp [intervalIntegral.integral_const]; ring
      rw [hsum_int, mul_add, show (n : ℝ)⁻¹ * ((2 + R₀) * (n : ℝ)) = 2 + R₀ by field_simp,
        ← birkhoffAvg_unitInt (f := fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2)
          (continuous_norm.pow 2) γ₁ n]
      linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hN2 n hn2)).2]
    have hI₀_lt : (n : ℝ)⁻¹ * I₀ < ε / 2 := (inv_mul_lt_iff₀ hn_pos).mpr (by
      have hlt : 2 * I₀ / ε < n := lt_of_lt_of_le hN1 (by exact_mod_cast hn1)
      calc I₀ = (ε / 2) * (2 * I₀ / ε) := by field_simp
        _ < (ε / 2) * n := mul_lt_mul_of_pos_left hlt (half_pos hε)
        _ = n * (ε / 2) := mul_comm _ _)
    rw [Real.dist_eq, sub_zero, abs_abs, birkhoffAvg_unitInt hg_cont γ₀ n,
      birkhoffAvg_unitInt hg_cont γ₁ n, ← mul_sub, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hn_pos.le),
      ← intervalIntegral.integral_sub (hg0c.intervalIntegrable _ _) (hg1c.intervalIntegrable _ _)]
    calc (n : ℝ)⁻¹ * |∫ t in (0 : ℝ)..(n : ℝ), (g (γ₀ t.toNNReal) - g (γ₁ t.toNNReal))|
        ≤ (n : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(n : ℝ), |g (γ₀ t.toNNReal) - g (γ₁ t.toNNReal)| := by
          gcongr; exact intervalIntegral.abs_integral_le_integral_abs (Nat.cast_nonneg n)
      _ = (n : ℝ)⁻¹ * I₀ + (n : ℝ)⁻¹ *
            ∫ t in (M₀ : ℝ)..(n : ℝ), |g (γ₀ t.toNNReal) - g (γ₁ t.toNNReal)| := by
          dsimp only [I₀]; rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals
            (hdiff_c.intervalIntegrable 0 M₀) (hdiff_c.intervalIntegrable M₀ n)]
      _ ≤ (n : ℝ)⁻¹ * I₀ + K₀ * ((n : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(n : ℝ), ψ t) := by
          have := mul_le_mul_of_nonneg_left hbound_tail (inv_nonneg.mpr hn_pos.le); linarith
      _ ≤ (n : ℝ)⁻¹ * I₀ + B₀ * Real.exp (-α * (M₀ : ℝ)) :=
          add_le_add le_rfl ((mul_le_mul_of_nonneg_left hint_2n
            (by dsimp [K₀]; positivity)).trans_eq (by dsimp [B₀, K₀]; ring))
      _ < ε / 2 + ε / 4 := add_lt_add hI₀_lt hM₀_exp
      _ < ε := by linarith
  have h0_sub : Tendsto (fun n : ℕ ↦
      birkhoffAverage ℝ (pathShift (1 : ℝ≥0)) (unitInt g) n γ₀ -
        birkhoffAverage ℝ (pathShift (1 : ℝ≥0)) (unitInt g) n γ₁) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hdiff_tend)
  have hsum := (h0_sub.add h1).congr fun n ↦ sub_add_cancel _ _
  rw [zero_add] at hsum
  exact hsum

private lemma ae_mem_goodPathSet_multivariateOUPathLaw {M : Matrix ι ι ℝ}
    (hM : (-M).IsHurwitzStable) (b : EuclideanSpace ℝ ι) (σ₀ : ℝ)
    {f : EuclideanSpace ℝ ι → ℝ} (hf_cont : Continuous f)
    (hf_lip : ∃ C ≥ 0, ∀ y z : EuclideanSpace ℝ ι, |f y - f z| ≤ C * (1 + ‖y‖ + ‖z‖) * ‖y - z‖)
    (x₀ : EuclideanSpace ℝ ι) :
    ∀ᵐ γ ∂(multivariateOUPathLaw M b σ₀ x₀),
      γ ∈ goodPathSet (ι := ι) f (∫ y, f y ∂(multivariateOUStationaryMeasure M b σ₀)) ∩
        goodPathSet (ι := ι) (fun y ↦ |f y|)
          (∫ y, |f y| ∂(multivariateOUStationaryMeasure M b σ₀)) := by
  have hm := (isFellerPathLawFamily_multivariateOUPathLaw (ι := ι) M b σ₀).measurable
  obtain ⟨C, hC, hflip⟩ := hf_lip
  let π := multivariateOUStationaryMeasure M b σ₀
  let μf := ∫ y, f y ∂π; let μabs := ∫ y, |f y| ∂π
  let μn2 := ∫ y : EuclideanSpace ℝ ι, ‖y‖ ^ 2 ∂π
  let S : Set C(ℝ≥0, EuclideanSpace ℝ ι) :=
    goodPathSet f μf ∩ goodPathSet (fun y ↦ |f y|) μabs ∩ goodPathSet (fun y ↦ ‖y‖ ^ 2) μn2
  have hS_meas : MeasurableSet S := ((measurableSet_goodPathSet hf_cont μf).inter
    (measurableSet_goodPathSet hf_cont.abs μabs)).inter
    (measurableSet_goodPathSet (continuous_norm.pow 2) μn2)
  have hS_stat : ∀ᵐ γ ∂(multivariateOUStationaryPathLaw M b σ₀), γ ∈ S := by
    filter_upwards [ae_mem_goodPathSet_stationary hM b σ₀ hf_cont (quadBound_of_quadLip hC hflip),
      ae_mem_goodPathSet_stationary hM b σ₀ hf_cont.abs (quadBound_of_quadLip hC
        fun y z ↦ (abs_abs_sub_abs_le_abs_sub _ _).trans (hflip y z)),
      ae_mem_goodPathSet_stationary hM b σ₀ (continuous_norm.pow 2)
        ⟨1, zero_le_one, fun y ↦ by simp [abs_of_nonneg (sq_nonneg ‖y‖)]⟩] with γ h1 h2 h3
    exact ⟨⟨h1, h2⟩, h3⟩
  have hex_x : ∃ x₁ : EuclideanSpace ℝ ι, ∀ᵐ γ ∂(multivariateOUPathLaw M b σ₀ x₁), γ ∈ S := by
    have h0 : (multivariateOUStationaryPathLaw M b σ₀) Sᶜ = 0 := ae_iff.mp hS_stat
    rw [multivariateOUStationaryPathLaw_def,
      Measure.bind_apply hS_meas.compl hm.aemeasurable,
      lintegral_eq_zero_iff (f := fun x ↦ multivariateOUPathLaw M b σ₀ x Sᶜ)
        ((Measure.measurable_coe hS_meas.compl).comp hm)] at h0
    obtain ⟨x, hx⟩ := h0.exists; exact ⟨x, ae_iff.mpr hx⟩
  obtain ⟨x₁, hx₁⟩ := hex_x
  have hx₁_ω : ∀ᵐ ω ∂(canonicalWienerFamilyMeasure ι),
      multivariateOUPathMap M b σ₀ x₁ ω ∈ S :=
    (ae_map_iff (measurable_multivariateOUPathMap M b σ₀ x₁).aemeasurable hS_meas).mp
      (by rwa [← multivariateOUPathLaw_def])
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨K, α, hK, hα, hexp_bd⟩ := hM.exists_l2_opNorm_exp_smul_le
  have hdiff_bd (ω : ι → C(ℝ≥0, ℝ)) (t : ℝ≥0) :
      ‖multivariateOUPathMap M b σ₀ x₀ ω t - multivariateOUPathMap M b σ₀ x₁ ω t‖ ≤
        (K * ‖x₀ - x₁‖) * Real.exp (-α * (t : ℝ)) := by
    open scoped Matrix.Norms.L2Operator in
    rw [multivariateOUPathMap_apply, multivariateOUPathMap_apply,
      multivariateOUPathwise_eq_add_initial M b σ₀ x₀,
      multivariateOUPathwise_eq_add_initial M b σ₀ x₁,
      add_sub_add_right_eq_sub, ← map_sub, ← toEuclideanCLM_exp_neg_smul M (t : ℝ)]
    open scoped Matrix.Norms.L2Operator in
    have h1' := ContinuousLinearMap.le_opNorm
      (toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((t : ℝ) • (-M)))) (x₀ - x₁)
    open scoped Matrix.Norms.L2Operator in
    rw [Matrix.l2_opNorm_toEuclideanCLM] at h1'
    exact h1'.trans (by nlinarith [hexp_bd (t : ℝ) t.coe_nonneg, norm_nonneg (x₀ - x₁)])
  have hx₀_ω : ∀ᵐ ω ∂(canonicalWienerFamilyMeasure ι),
      multivariateOUPathMap M b σ₀ x₀ ω ∈
        goodPathSet (ι := ι) f μf ∩ goodPathSet (ι := ι) (fun y ↦ |f y|) μabs := by
    filter_upwards [hx₁_ω] with ω hω
    exact ⟨tendsto_goodPathSet_of_coupled hf_cont hC (mul_nonneg hK.le (norm_nonneg _)) hα hflip
        (hdiff_bd ω) hω.1.1 hω.2,
      tendsto_goodPathSet_of_coupled hf_cont.abs hC (mul_nonneg hK.le (norm_nonneg _)) hα
        (fun y z ↦ (abs_abs_sub_abs_le_abs_sub (f y) (f z)).trans (hflip y z))
        (hdiff_bd ω) hω.1.2 hω.2⟩
  rw [multivariateOUPathLaw_def]
  exact (ae_map_iff (measurable_multivariateOUPathMap M b σ₀ x₀).aemeasurable
    ((measurableSet_goodPathSet hf_cont μf).inter
      (measurableSet_goodPathSet hf_cont.abs μabs))).mpr hx₀_ω

/-- **Continuous-time Birkhoff ergodic theorem for Ornstein–Uhlenbeck paths**: when $-M$ is
Hurwitz stable, for every continuous observable $f : \mathbb{R}^\iota \to \mathbb{R}$ with
quadratic-Lipschitz growth and every initial point $x_0 \in \mathbb{R}^\iota$, the continuous-time
averages $T^{-1} \int_0^T f(\gamma(t))\,\mathrm{d}t$ converge almost surely under
`multivariateOUPathLaw M b σ₀ x₀` to the stationary expectation $\int f\,\mathrm{d}\pi$. -/
theorem ae_tendsto_timeAvg_multivariateOUPathLaw {M : Matrix ι ι ℝ}
    (hM : (-M).IsHurwitzStable) (b : EuclideanSpace ℝ ι) (σ₀ : ℝ)
    {f : EuclideanSpace ℝ ι → ℝ} (hf_cont : Continuous f)
    (hf_lip : ∃ C ≥ 0, ∀ y z : EuclideanSpace ℝ ι,
      |f y - f z| ≤ C * (1 + ‖y‖ + ‖z‖) * ‖y - z‖)
    (x₀ : EuclideanSpace ℝ ι) :
    ∀ᵐ γ ∂(multivariateOUPathLaw M b σ₀ x₀),
      Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, f (γ t.toNNReal))
        atTop (𝓝 (∫ y, f y ∂(multivariateOUStationaryMeasure M b σ₀))) := by
  filter_upwards [ae_mem_goodPathSet_multivariateOUPathLaw hM b σ₀ hf_cont hf_lip x₀] with γ hγ
  exact tendsto_timeAvg_of_mem_goodPathSet hf_cont hγ.1 hγ.2

end ErgodicAndBirkhoff

end ProbabilityTheory

namespace TauCeti.Probability

/-- **Pathwise continuous-time Birkhoff ergodic theorem**: for any independent Brownian motion `W`
on `(Ω, Q)` and Hurwitz-stable drift $-M$, the pathwise OU time averages
$T^{-1} \int_0^T f(X_t(\omega))\,\mathrm{d}t$ converge $Q$-almost surely to the stationary
expectation $\int f\,\mathrm{d}\pi$ for every initial condition $x_0 \in \mathbb{R}^\iota$. -/
theorem IsBrownianVector.ae_tendsto_timeAvg_multivariateOUPathwise
    {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} {W : ι → ℝ≥0 → Ω → ℝ} (hW : IsBrownianVector W Q)
    {M : Matrix ι ι ℝ} (hM : (-M).IsHurwitzStable) (b : EuclideanSpace ℝ ι) (σ₀ : ℝ)
    {f : EuclideanSpace ℝ ι → ℝ} (hf_cont : Continuous f)
    (hf_lip : ∃ C ≥ 0, ∀ y z : EuclideanSpace ℝ ι,
      |f y - f z| ≤ C * (1 + ‖y‖ + ‖z‖) * ‖y - z‖)
    (x₀ : EuclideanSpace ℝ ι) :
    ∀ᵐ ω ∂Q, Tendsto (fun T : ℝ ↦ T⁻¹ *
        ∫ t in (0 : ℝ)..T, f (multivariateOUPathwise M b σ₀ x₀ W t.toNNReal ω))
      atTop (𝓝 (∫ y, f y ∂(multivariateOUStationaryMeasure M b σ₀))) := by
  obtain ⟨X, hX_law, hX_ae⟩ := hW.exists_path_hasLaw_multivariateOUPathLaw M b σ₀ x₀
  have hX_good : ∀ᵐ ω ∂Q, X ω ∈
      goodPathSet (ι := ι) f (∫ y, f y ∂(multivariateOUStationaryMeasure M b σ₀)) ∩
        goodPathSet (ι := ι) (fun y ↦ |f y|)
          (∫ y, |f y| ∂(multivariateOUStationaryMeasure M b σ₀)) := by
    have h1 := ae_mem_goodPathSet_multivariateOUPathLaw hM b σ₀ hf_cont hf_lip x₀
    rw [← hX_law.map_eq] at h1
    exact (ae_map_iff hX_law.aemeasurable
      ((measurableSet_goodPathSet hf_cont _).inter (measurableSet_goodPathSet hf_cont.abs _))).mp
      h1
  filter_upwards [hX_good, hX_ae] with ω hω heq
  refine (tendsto_timeAvg_of_mem_goodPathSet hf_cont hω.1 hω.2).congr fun T ↦ ?_
  congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by rw [heq t.toNNReal]

end TauCeti.Probability
