/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.MarkovChain.Contractive.Ergodicity
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Probability.Moments.Variance

/-!
# Second-Moment Identities and Variance Persistence for Contractive Markov Chains

This module develops second-moment balance identities, stationary and transient variance bounds,
and quadratic-growth expectation convergence under `2`-Wasserstein convergence for additive-noise
Markov chains `X_{t+1} = \Delta(X_t) + Z_t` on separable real Hilbert spaces.

## Main declarations

- `ProbabilityTheory.Kernel.integral_norm_sq_additiveNoiseKernel`,
  `ProbabilityTheory.Kernel.integral_norm_sq_comp_additiveNoiseKernel`, and
  `ProbabilityTheory.Kernel.integral_norm_sq_invariant_additiveNoiseKernel`: one-step,
  mixture, and stationary second-moment balance identities.
- `ProbabilityTheory.Kernel.integral_norm_sq_stationaryAdditiveNoiseMeasure_ge`,
  `ProbabilityTheory.Kernel.integral_norm_sq_stationaryAdditiveNoiseMeasure_le`, and
  `ProbabilityTheory.Kernel.integral_norm_sq_stationaryAdditiveNoiseMeasure_ge_of_coercive`:
  stationary variance sandwich `V_\nu \le \mathbb{E}_\mu[\|x\|^2] \le V_\nu / (1 - \alpha^2)`
  and coercive lower bound `V_\nu / (1 - \beta^2)`.
- `ProbabilityTheory.Kernel.integral_norm_sq_kernelPow_comp_le`: transient second-moment bound
  `\mathbb{E}_{\rho_0 \kappa^t}[\|x\|^2] \le \alpha^{2t} \mathbb{E}_{\rho_0}[\|x\|^2] +`
  `V_\nu / (1 - \alpha^2)`.
- `ProbabilityTheory.Kernel.integrable_norm_sq_of_hasFiniteMoment`,
  `ProbabilityTheory.Kernel.integrable_comp_norm_sq_of_lipschitzWith`,
  `ProbabilityTheory.Kernel.integrable_of_quadratic_lipschitz`,
  `ProbabilityTheory.Kernel.tendsto_integral_of_tendsto_wassersteinEDist_two`, and
  `ProbabilityTheory.Kernel.tendsto_integral_of_tendsto_wassersteinSpace_two`: integrability
  and expectation convergence of quadratically Lipschitz functionals along `W_2`-convergent
  sequences.
- `ProbabilityTheory.Kernel.witness_halfContraction_gaussian_stationary_secondMoment` and
  `ProbabilityTheory.Kernel.witness_zeroDrift_gaussian_stationary_secondMoment`: exact `4 / 3`
  vs `1` stationary variance witnesses for 1D Gaussian chains.

## References

* Mostafa Haghir Chehreghani, *Persistent Gaussian Perturbations Prevent Oversmoothing in
  Recurrent Graph Neural Networks*, arXiv:2607.28185 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.Kernel

section NormIntegrability

variable {H : Type*} [NormedAddCommGroup H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H]

/-- Under a finite measure with finite second moment on a separable normed space, the squared
norm `x ↦ ‖x‖^2` is integrable. -/
theorem integrable_norm_sq_of_hasFiniteMoment {μ : Measure H} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    Integrable (fun x : H ↦ ‖x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 hμ.memLp_id

/-- Under a finite measure with finite second moment, `x ↦ ‖\Delta x‖^2` is integrable whenever
`\Delta : H → H` is Lipschitz. -/
theorem integrable_comp_norm_sq_of_lipschitzWith {Δ : H → H} {L : ℝ≥0}
    (hLip : LipschitzWith L Δ) {μ : Measure H} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    Integrable (fun x : H ↦ ‖Δ x‖ ^ 2) μ := by
  have hdom : Integrable (fun x : H ↦ 2 * ‖Δ 0‖ ^ 2 + 2 * (L : ℝ) ^ 2 * ‖x‖ ^ 2) μ :=
    (integrable_const _).add ((integrable_norm_sq_of_hasFiniteMoment hμ).const_mul _)
  refine hdom.mono' (hLip.continuous.norm.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have htri : ‖Δ x‖ ≤ ‖Δ 0‖ + (L : ℝ) * ‖x‖ := by
    calc ‖Δ x‖ = ‖Δ 0 + (Δ x - Δ 0)‖ := by rw [add_sub_cancel]
      _ ≤ ‖Δ 0‖ + ‖Δ x - Δ 0‖ := norm_add_le _ _
      _ ≤ ‖Δ 0‖ + (L : ℝ) * ‖x‖ := by
        gcongr
        simpa [dist_eq_norm] using hLip.dist_le_mul x 0
  have hsq : ‖Δ x‖ ^ 2 ≤ (‖Δ 0‖ + (L : ℝ) * ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖Δ 0‖ - (L : ℝ) * ‖x‖)]

/-- Every measurable real-valued function with quadratic Lipschitz growth
`|f x - f y| \le C (‖x‖ + ‖y‖) ‖x - y‖` is integrable against every law in
`TauCeti.WassersteinSpace 2 H`. -/
theorem integrable_of_quadratic_lipschitz {f : H → ℝ} (hf : Measurable f)
    {C : ℝ} (hquad : ∀ x y : H, |f x - f y| ≤ C * (‖x‖ + ‖y‖) * ‖x - y‖)
    (ρ : TauCeti.WassersteinSpace 2 H) :
    Integrable f ((ρ : ProbabilityMeasure H) : Measure H) := by
  let μ : Measure H := ((ρ : ProbabilityMeasure H) : Measure H)
  have hdom : Integrable (fun x : H ↦ |f 0| + C * ‖x‖ ^ 2) μ :=
    (integrable_const _).add ((integrable_norm_sq_of_hasFiniteMoment ρ.hasFiniteMoment).const_mul C)
  refine hdom.mono' hf.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have htri : |f x| ≤ |f 0| + |f x - f 0| := by
    simpa [add_sub_cancel] using abs_add_le (f 0) (f x - f 0)
  have h0 : |f x - f 0| ≤ C * ‖x‖ ^ 2 := by
    have h := hquad x 0
    simp only [norm_zero, add_zero, sub_zero] at h
    simpa [sq, mul_assoc] using h
  linarith

/-- Convergence in `2`-Wasserstein extended distance implies convergence of expectations for every
measurable functional `f : H → ℝ` satisfying `|f x - f y| \le C (‖x‖ + ‖y‖) ‖x - y‖`. -/
theorem tendsto_integral_of_tendsto_wassersteinEDist_two [CompleteSpace H]
    {ι : Type*} {L : Filter ι}
    {μs : ι → TauCeti.WassersteinSpace 2 H} {μ : TauCeti.WassersteinSpace 2 H}
    (htend : Tendsto
      (fun i ↦ TauCeti.wassersteinEDist 2
        ((μs i : ProbabilityMeasure H) : Measure H) ((μ : ProbabilityMeasure H) : Measure H))
      L (nhds 0))
    {f : H → ℝ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hquad : ∀ x y : H, |f x - f y| ≤ C * (‖x‖ + ‖y‖) * ‖x - y‖) :
    Tendsto (fun i ↦ ∫ x, f x ∂((μs i : ProbabilityMeasure H) : Measure H)) L
      (nhds (∫ x, f x ∂((μ : ProbabilityMeasure H) : Measure H))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := ∫ y, ‖y‖ ^ 2 ∂((μ : ProbabilityMeasure H) : Measure H)
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ sq_nonneg _
  let δ : ℝ := ε / (8 * (C + 1) * (M + 1))
  have hδ : 0 < δ := by positivity
  let K : ℝ := C * (1 + 1 / (4 * δ))
  have hK : 0 ≤ K := by positivity
  let w : ι → ℝ := fun i ↦
    (TauCeti.wassersteinEDist 2
      ((μs i : ProbabilityMeasure H) : Measure H)
      ((μ : ProbabilityMeasure H) : Measure H)).toReal
  have hw0 : Tendsto w L (nhds 0) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend
  have hK_tend : Tendsto (fun i ↦ K * w i ^ 2) L (nhds 0) := by
    simpa using (tendsto_const_nhds.mul (hw0.pow 2))
  have hlt_top : ∀ᶠ i in L,
      TauCeti.wassersteinEDist 2
        ((μs i : ProbabilityMeasure H) : Measure H)
        ((μ : ProbabilityMeasure H) : Measure H) < ⊤ :=
    htend.eventually (gt_mem_nhds ENNReal.zero_lt_top)
  refine ((hK_tend.eventually (gt_mem_nhds (half_pos hε))).and hlt_top).mono ?_
  rintro i ⟨hi, hitop⟩
  let μi : Measure H := ((μs i : ProbabilityMeasure H) : Measure H)
  let μ₀ : Measure H := ((μ : ProbabilityMeasure H) : Measure H)
  obtain ⟨π, hπ, heLp⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    (p := 2) two_ne_zero (by norm_num) μi μ₀ ⟨_, TauCeti.isCoupling_prod μi μ₀⟩
  have hprobπ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hfst_mom : TauCeti.HasFiniteMoment 2 π.fst := by
    rw [hπ.fst_eq]
    exact (μs i).hasFiniteMoment
  have hsnd_mom : TauCeti.HasFiniteMoment 2 π.snd := by
    rw [hπ.snd_eq]
    exact μ.hasFiniteMoment
  have hsub_int : Integrable (fun z : H × H ↦ ‖z.1 - z.2‖ ^ 2) π :=
    TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment hfst_mom hsnd_mom
  have hsnd_sq_int : Integrable (fun z : H × H ↦ ‖z.2‖ ^ 2) π :=
    hπ.integrable_comp_snd (integrable_norm_sq_of_hasFiniteMoment μ.hasFiniteMoment)
  have hf1_int : Integrable (fun z : H × H ↦ f z.1) π :=
    hπ.integrable_comp_fst (integrable_of_quadratic_lipschitz hf hquad (μs i))
  have hf2_int : Integrable (fun z : H × H ↦ f z.2) π :=
    hπ.integrable_comp_snd (integrable_of_quadratic_lipschitz hf hquad μ)
  have hsub_eq : ∫ z : H × H, ‖z.1 - z.2‖ ^ 2 ∂π = w i ^ 2 := by
    have h1 : ENNReal.ofReal (∫ z : H × H, ‖z.1 - z.2‖ ^ 2 ∂π) =
        ENNReal.ofReal (w i ^ 2) := by
      rw [← TauCeti.lintegral_edist_sq_eq_ofReal_integral hsub_int]
      have h2 : ∫⁻ z : H × H, edist z.1 z.2 ^ 2 ∂π =
          eLpNorm (fun z : H × H ↦ edist z.1 z.2) 2 π ^ (2 : ℝ) := by
        simpa using (eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero
          measurable_edist.aestronglyMeasurable).symm
      rw [h2, heLp, ENNReal.ofReal_pow ENNReal.toReal_nonneg 2, ENNReal.ofReal_toReal hitop.ne]
      simp [μi, μ₀]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
      (sq_nonneg _)).1 h1
  have hpw : ∀ z : H × H, |f z.1 - f z.2| ≤ 4 * C * δ * ‖z.2‖ ^ 2 + K * ‖z.1 - z.2‖ ^ 2 :=
    fun z ↦ by
      have htri : ‖z.1‖ ≤ ‖z.2‖ + ‖z.1 - z.2‖ := by
        simpa [add_sub_cancel] using norm_add_le z.2 (z.1 - z.2)
      have hyoung : 2 * ‖z.2‖ * ‖z.1 - z.2‖ ≤
          4 * δ * ‖z.2‖ ^ 2 + 1 / (4 * δ) * ‖z.1 - z.2‖ ^ 2 := by
        have hsq : 0 ≤ (4 * δ * ‖z.2‖ - ‖z.1 - z.2‖) ^ 2 := sq_nonneg _
        have h4δ : 0 < 4 * δ := by positivity
        rw [← sub_nonneg]
        have hid : 4 * δ * ‖z.2‖ ^ 2 + 1 / (4 * δ) * ‖z.1 - z.2‖ ^ 2 -
            2 * ‖z.2‖ * ‖z.1 - z.2‖ =
            (4 * δ * ‖z.2‖ - ‖z.1 - z.2‖) ^ 2 / (4 * δ) := by
          field_simp [h4δ.ne']
          ring
        rw [hid]
        exact div_nonneg hsq h4δ.le
      have hquadz : |f z.1 - f z.2| ≤
          C * (2 * ‖z.2‖ * ‖z.1 - z.2‖ + ‖z.1 - z.2‖ ^ 2) := by
        calc |f z.1 - f z.2| ≤ C * (‖z.1‖ + ‖z.2‖) * ‖z.1 - z.2‖ := hquad z.1 z.2
          _ ≤ C * ((‖z.2‖ + ‖z.1 - z.2‖) + ‖z.2‖) * ‖z.1 - z.2‖ := by
            gcongr
          _ = C * (2 * ‖z.2‖ * ‖z.1 - z.2‖ + ‖z.1 - z.2‖ ^ 2) := by ring
      calc |f z.1 - f z.2| ≤ C * (2 * ‖z.2‖ * ‖z.1 - z.2‖ + ‖z.1 - z.2‖ ^ 2) := hquadz
        _ ≤ C * (4 * δ * ‖z.2‖ ^ 2 + 1 / (4 * δ) * ‖z.1 - z.2‖ ^ 2 + ‖z.1 - z.2‖ ^ 2) := by
          gcongr
        _ = 4 * C * δ * ‖z.2‖ ^ 2 + K * ‖z.1 - z.2‖ ^ 2 := by
          simp only [K]
          ring
  have hint_diff :
      |∫ x, f x ∂μi - ∫ y, f y ∂μ₀| ≤ 4 * C * δ * M + K * w i ^ 2 := by
    have hsub_f : ∫ x, f x ∂μi - ∫ y, f y ∂μ₀ = ∫ z : H × H, (f z.1 - f z.2) ∂π := by
      rw [integral_sub hf1_int hf2_int, hπ.integral_comp_fst hf.aestronglyMeasurable,
        hπ.integral_comp_snd hf.aestronglyMeasurable]
    rw [hsub_f]
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono (hf1_int.sub hf2_int).abs
      ((hsnd_sq_int.const_mul (4 * C * δ)).add (hsub_int.const_mul K)) hpw).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (hsnd_sq_int.const_mul (4 * C * δ)) (hsub_int.const_mul K),
      integral_const_mul, integral_const_mul,
      hπ.integral_comp_snd (measurable_norm.pow_const 2).aestronglyMeasurable, hsub_eq]
  have hfirst : 4 * C * δ * M < ε / 2 := by
    have hden : 0 < 8 * (C + 1) * (M + 1) := by positivity
    have hnum : 4 * C * ε * M < 4 * ε * (C + 1) * (M + 1) := by nlinarith
    calc 4 * C * δ * M = (4 * C * ε * M) / (8 * (C + 1) * (M + 1)) := by
          simp only [δ]
          ring
      _ < (4 * ε * (C + 1) * (M + 1)) / (8 * (C + 1) * (M + 1)) :=
        div_lt_div_of_pos_right hnum hden
      _ = ε / 2 := by
        field_simp
        ring
  rw [Real.dist_eq]
  linarith

/-- Convergence in `TauCeti.WassersteinSpace 2 H` implies convergence of expectations for every
measurable functional `f : H → ℝ` satisfying `|f x - f y| \le C (‖x‖ + ‖y‖) ‖x - y‖`. -/
theorem tendsto_integral_of_tendsto_wassersteinSpace_two [CompleteSpace H]
    {ι : Type*} {L : Filter ι} {μs : ι → TauCeti.WassersteinSpace 2 H}
    {μ : TauCeti.WassersteinSpace 2 H} (htend : Tendsto μs L (nhds μ))
    {f : H → ℝ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hquad : ∀ x y : H, |f x - f y| ≤ C * (‖x‖ + ‖y‖) * ‖x - y‖) :
    Tendsto (fun i ↦ ∫ x, f x ∂((μs i : ProbabilityMeasure H) : Measure H)) L
      (nhds (∫ x, f x ∂((μ : ProbabilityMeasure H) : Measure H))) := by
  refine tendsto_integral_of_tendsto_wassersteinEDist_two ?_ hf hC hquad
  simpa [TauCeti.WassersteinSpace.edist_def] using
    (tendsto_iff_edist_tendsto_0.mp htend)

private lemma hasFiniteMoment_step_additiveNoise [CompleteSpace H]
    (Δ : H → H) (hΔ : Measurable Δ) {L : ℝ≥0} (hLip : LipschitzWith L Δ)
    (ν : Measure H) [IsProbabilityMeasure ν] (hν : TauCeti.HasFiniteMoment 2 ν)
    (ρ : Measure H) [IsProbabilityMeasure ρ] (hρ : TauCeti.HasFiniteMoment 2 ρ) :
    TauCeti.HasFiniteMoment 2 (((additiveNoiseKernel Δ hΔ ν)) ∘ₘ ρ) := by
  let ρW : TauCeti.WassersteinSpace 2 H := TauCeti.WassersteinSpace.mk ⟨ρ, inferInstance⟩ hρ
  let nextW : TauCeti.WassersteinSpace 2 H :=
    TauCeti.WassersteinSpace.comp ρW (additiveNoiseKernel Δ hΔ ν)
      (wassersteinEDist_additiveNoiseKernel_le hΔ hLip ν)
      ⟨0, hasFiniteMoment_additiveNoiseKernel hΔ hν 0⟩
  have h := nextW.hasFiniteMoment
  have hcomp_eq : ((nextW : ProbabilityMeasure H) : Measure H) =
      ((additiveNoiseKernel Δ hΔ ν)) ∘ₘ ρ := by
    rw [TauCeti.WassersteinSpace.toMeasure_comp]
    congr 1
    exact congrArg (fun x : ProbabilityMeasure H ↦ (x : Measure H))
      (TauCeti.WassersteinSpace.coe_mk ⟨ρ, inferInstance⟩ hρ)
  rwa [hcomp_eq] at h

private lemma hasFiniteMoment_additiveNoise_kernelPow_comp [CompleteSpace H]
    (Δ : H → H) (hΔ : Measurable Δ) {L : ℝ≥0} (hLip : LipschitzWith L Δ)
    (ν : Measure H) [IsProbabilityMeasure ν] (hν : TauCeti.HasFiniteMoment 2 ν)
    (ρ₀ : TauCeti.WassersteinSpace 2 H) (t : ℕ) :
    TauCeti.HasFiniteMoment 2
      (((additiveNoiseKernel Δ hΔ ν ^ t : Kernel H H)) ∘ₘ
        ((ρ₀ : ProbabilityMeasure H) : Measure H)) := by
  induction t with
  | zero =>
    rw [pow_zero]
    change TauCeti.HasFiniteMoment 2 (Kernel.id ∘ₘ ((ρ₀ : ProbabilityMeasure H) : Measure H))
    simpa [Measure.id_comp] using ρ₀.hasFiniteMoment
  | succ t ih =>
    rw [add_comm, Kernel.pow_add, pow_one, ← Measure.comp_assoc]
    exact hasFiniteMoment_step_additiveNoise Δ hΔ hLip ν hν _ ih

end NormIntegrability

section SecondMomentIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- One-step second-moment identity for the additive-noise transition kernel when the noise has
finite second moment and zero mean. -/
theorem integral_norm_sq_additiveNoiseKernel (Δ : H → H) (hΔ : Measurable Δ)
    (ν : Measure H) [IsProbabilityMeasure ν] (hν : TauCeti.HasFiniteMoment 2 ν)
    (hmean : ∫ z, z ∂ν = 0) (x : H) :
    ∫ y, ‖y‖ ^ 2 ∂(additiveNoiseKernel Δ hΔ ν x) = ‖Δ x‖ ^ 2 + ∫ z, ‖z‖ ^ 2 ∂ν := by
  have hmap : AEMeasurable (fun z : H ↦ Δ x + z) ν :=
    (measurable_const.add measurable_id).aemeasurable
  rw [additiveNoiseKernel_apply, integral_map hmap (by fun_prop)]
  have hexp : ∀ z : H, ‖Δ x + z‖ ^ 2 = ‖Δ x‖ ^ 2 + 2 * inner ℝ (Δ x) z + ‖z‖ ^ 2 :=
    fun z ↦ norm_add_sq_real (Δ x) z
  simp_rw [hexp]
  have hid : Integrable (fun z : H ↦ z) ν := hν.memLp_id.integrable one_le_two
  have h1 : Integrable (fun _ : H ↦ ‖Δ x‖ ^ 2) ν := integrable_const _
  have h2 : Integrable (fun z : H ↦ 2 * inner ℝ (Δ x) z) ν :=
    ((innerSL ℝ (Δ x)).integrable_comp hid).const_mul 2
  have h12 : Integrable (fun z : H ↦ ‖Δ x‖ ^ 2 + 2 * inner ℝ (Δ x) z) ν := h1.add h2
  have h3 : Integrable (fun z : H ↦ ‖z‖ ^ 2) ν := integrable_norm_sq_of_hasFiniteMoment hν
  rw [integral_add h12 h3, integral_add h1 h2, integral_const, smul_eq_mul, Measure.real_def,
    measure_univ, ENNReal.toReal_one, one_mul, integral_const_mul]
  have hcomm : ∫ z, inner ℝ (Δ x) z ∂ν = inner ℝ (Δ x) (∫ z, z ∂ν) := by
    change ∫ z, (innerSL ℝ (Δ x)) z ∂ν = (innerSL ℝ (Δ x)) (∫ z, z ∂ν)
    exact (innerSL ℝ (Δ x)).integral_comp_comm hid
  rw [hcomm, hmean, inner_zero_right, mul_zero, add_zero]

/-- Mixture second-moment identity: pushing a finite-second-moment law `\rho` through
`additiveNoiseKernel \Delta h\Delta \nu` adds the noise variance to `\int ‖\Delta x‖^2 d\rho`. -/
theorem integral_norm_sq_comp_additiveNoiseKernel (Δ : H → H) (hΔ : Measurable Δ)
    {L : ℝ≥0} (hLip : LipschitzWith L Δ) (ν : Measure H) [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) (hmean : ∫ z, z ∂ν = 0)
    (ρ : Measure H) [IsProbabilityMeasure ρ] (hρ : TauCeti.HasFiniteMoment 2 ρ) :
    ∫ y, ‖y‖ ^ 2 ∂(((additiveNoiseKernel Δ hΔ ν)) ∘ₘ ρ) =
      (∫ x, ‖Δ x‖ ^ 2 ∂ρ) + ∫ z, ‖z‖ ^ 2 ∂ν := by
  have hcomp : TauCeti.HasFiniteMoment 2 (((additiveNoiseKernel Δ hΔ ν)) ∘ₘ ρ) :=
    hasFiniteMoment_step_additiveNoise Δ hΔ hLip ν hν ρ hρ
  have hint_comp : Integrable (fun y : H ↦ ‖y‖ ^ 2) (((additiveNoiseKernel Δ hΔ ν)) ∘ₘ ρ) :=
    integrable_norm_sq_of_hasFiniteMoment hcomp
  have hcomp_eq :
      ∫ y, ‖y‖ ^ 2 ∂(((additiveNoiseKernel Δ hΔ ν)) ∘ₘ ρ) =
        ∫ x, (∫ y, ‖y‖ ^ 2 ∂(additiveNoiseKernel Δ hΔ ν x)) ∂ρ := by
    rw [Measure.comp_eq_comp_const_apply]
    have hint' :
        Integrable (fun y : H ↦ ‖y‖ ^ 2)
          ((additiveNoiseKernel Δ hΔ ν ∘ₖ Kernel.const Unit ρ) ()) := by
      rw [← Measure.comp_eq_comp_const_apply]
      exact hint_comp
    simpa [Kernel.const_apply] using Kernel.integral_comp hint'
  rw [hcomp_eq]
  simp_rw [integral_norm_sq_additiveNoiseKernel Δ hΔ ν hν hmean]
  rw [integral_add (integrable_comp_norm_sq_of_lipschitzWith hLip hρ) (integrable_const _),
    integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]

/-- Stationary second-moment balance identity: for any invariant probability measure `\rho` with
finite second moment, `\int ‖x‖^2 d\rho = \int ‖\Delta x‖^2 d\rho + \int ‖z‖^2 d\nu`. -/
theorem integral_norm_sq_invariant_additiveNoiseKernel (Δ : H → H) (hΔ : Measurable Δ)
    {L : ℝ≥0} (hLip : LipschitzWith L Δ) (ν : Measure H) [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) (hmean : ∫ z, z ∂ν = 0)
    (ρ : Measure H) [IsProbabilityMeasure ρ] (hρ : TauCeti.HasFiniteMoment 2 ρ)
    (hinv : Kernel.Invariant (additiveNoiseKernel Δ hΔ ν) ρ) :
    ∫ x, ‖x‖ ^ 2 ∂ρ = (∫ x, ‖Δ x‖ ^ 2 ∂ρ) + ∫ z, ‖z‖ ^ 2 ∂ν := by
  conv_lhs => rw [← hinv.def]
  exact integral_norm_sq_comp_additiveNoiseKernel Δ hΔ hLip ν hν hmean ρ hρ

end SecondMomentIdentities

section VariancePersistence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

private lemma stationaryAdditiveNoiseMeasure_secondMoment_eq
    (Δ : H → H) (hΔ : Measurable Δ) {α : ℝ≥0} (hα : α < 1) (hLip : LipschitzWith α Δ)
    (ν : Measure H) [IsProbabilityMeasure ν] (hν : TauCeti.HasFiniteMoment 2 ν)
    (hmean : ∫ z, z ∂ν = 0) :
    let μ := ((stationaryAdditiveNoiseMeasure (p := 2) (by norm_num)
      Δ hΔ hα hLip ν hν : ProbabilityMeasure H) : Measure H)
    ∫ x, ‖x‖ ^ 2 ∂μ = (∫ x, ‖Δ x‖ ^ 2 ∂μ) + ∫ z, ‖z‖ ^ 2 ∂ν := by
  let μW := stationaryAdditiveNoiseMeasure (p := 2) (by norm_num) Δ hΔ hα hLip ν hν
  exact integral_norm_sq_invariant_additiveNoiseKernel Δ hΔ hLip ν hν hmean
    ((μW : ProbabilityMeasure H) : Measure H) μW.hasFiniteMoment
    (stationaryAdditiveNoiseMeasure_invariant (p := 2) (by norm_num) Δ hΔ hα hLip ν hν)

/-- Stationary variance lower bound: `\int ‖z‖^2 d\nu \le \int ‖x‖^2 d\mu` for the unique
stationary distribution `\mu` of a contractive additive-noise kernel with zero-mean noise. -/
theorem integral_norm_sq_stationaryAdditiveNoiseMeasure_ge
    (Δ : H → H) (hΔ : Measurable Δ) {α : ℝ≥0} (hα : α < 1) (hLip : LipschitzWith α Δ)
    (ν : Measure H) [IsProbabilityMeasure ν] (hν : TauCeti.HasFiniteMoment 2 ν)
    (hmean : ∫ z, z ∂ν = 0) :
    ∫ z, ‖z‖ ^ 2 ∂ν ≤
      ∫ x, ‖x‖ ^ 2 ∂((stationaryAdditiveNoiseMeasure (p := 2) (by norm_num)
        Δ hΔ hα hLip ν hν : ProbabilityMeasure H) : Measure H) := by
  have hid := stationaryAdditiveNoiseMeasure_secondMoment_eq Δ hΔ hα hLip ν hν hmean
  dsimp only at hid
  have hnonneg : 0 ≤ ∫ x, ‖Δ x‖ ^ 2 ∂((stationaryAdditiveNoiseMeasure (p := 2) (by norm_num)
      Δ hΔ hα hLip ν hν : ProbabilityMeasure H) : Measure H) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- Stationary variance upper bound: when `\Delta 0 = 0`, the stationary second moment satisfies
`\int ‖x‖^2 d\mu \le (\int ‖z‖^2 d\nu) / (1 - \alpha^2)`. -/
theorem integral_norm_sq_stationaryAdditiveNoiseMeasure_le
    (Δ : H → H) (hΔ : Measurable Δ) {α : ℝ≥0} (hα : α < 1) (hLip : LipschitzWith α Δ)
    (h0 : Δ 0 = 0) (ν : Measure H) [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) (hmean : ∫ z, z ∂ν = 0) :
    ∫ x, ‖x‖ ^ 2 ∂((stationaryAdditiveNoiseMeasure (p := 2) (by norm_num)
        Δ hΔ hα hLip ν hν : ProbabilityMeasure H) : Measure H) ≤
      (∫ z, ‖z‖ ^ 2 ∂ν) / (1 - (α : ℝ) ^ 2) := by
  let μW := stationaryAdditiveNoiseMeasure (p := 2) (by norm_num) Δ hΔ hα hLip ν hν
  let μ : Measure H := ((μW : ProbabilityMeasure H) : Measure H)
  have hid : ∫ x, ‖x‖ ^ 2 ∂μ = (∫ x, ‖Δ x‖ ^ 2 ∂μ) + ∫ z, ‖z‖ ^ 2 ∂ν :=
    stationaryAdditiveNoiseMeasure_secondMoment_eq Δ hΔ hα hLip ν hν hmean
  have hcontr : ∫ x, ‖Δ x‖ ^ 2 ∂μ ≤ (α : ℝ) ^ 2 * ∫ x, ‖x‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_comp_norm_sq_of_lipschitzWith hLip μW.hasFiniteMoment)
      ((integrable_norm_sq_of_hasFiniteMoment μW.hasFiniteMoment).const_mul ((α : ℝ) ^ 2))
      fun x ↦ ?_
    have hnx : ‖Δ x‖ ≤ (α : ℝ) * ‖x‖ := by
      simpa [h0, dist_eq_norm] using hLip.dist_le_mul x 0
    calc ‖Δ x‖ ^ 2 ≤ ((α : ℝ) * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnx 2
      _ = (α : ℝ) ^ 2 * ‖x‖ ^ 2 := by ring
  have hα_lt : (α : ℝ) < 1 := hα
  have hα_nn : 0 ≤ (α : ℝ) := NNReal.coe_nonneg α
  have hdenom : 0 < 1 - (α : ℝ) ^ 2 := by nlinarith
  change ∫ x, ‖x‖ ^ 2 ∂μ ≤ (∫ z, ‖z‖ ^ 2 ∂ν) / (1 - (α : ℝ) ^ 2)
  rw [le_div_iff₀ hdenom]
  linarith

/-- Coercive stationary variance lower bound: if `\beta ‖x‖ \le ‖\Delta x‖` for some `\beta < 1`,
then `(\int ‖z‖^2 d\nu) / (1 - \beta^2) \le \int ‖x‖^2 d\mu`. -/
theorem integral_norm_sq_stationaryAdditiveNoiseMeasure_ge_of_coercive
    (Δ : H → H) (hΔ : Measurable Δ) {α : ℝ≥0} (hα : α < 1) (hLip : LipschitzWith α Δ)
    {β : ℝ≥0} (hβ : β < 1) (hcoerc : ∀ x : H, (β : ℝ) * ‖x‖ ≤ ‖Δ x‖)
    (ν : Measure H) [IsProbabilityMeasure ν] (hν : TauCeti.HasFiniteMoment 2 ν)
    (hmean : ∫ z, z ∂ν = 0) :
    (∫ z, ‖z‖ ^ 2 ∂ν) / (1 - (β : ℝ) ^ 2) ≤
      ∫ x, ‖x‖ ^ 2 ∂((stationaryAdditiveNoiseMeasure (p := 2) (by norm_num)
        Δ hΔ hα hLip ν hν : ProbabilityMeasure H) : Measure H) := by
  let μW := stationaryAdditiveNoiseMeasure (p := 2) (by norm_num) Δ hΔ hα hLip ν hν
  let μ : Measure H := ((μW : ProbabilityMeasure H) : Measure H)
  have hid : ∫ x, ‖x‖ ^ 2 ∂μ = (∫ x, ‖Δ x‖ ^ 2 ∂μ) + ∫ z, ‖z‖ ^ 2 ∂ν :=
    stationaryAdditiveNoiseMeasure_secondMoment_eq Δ hΔ hα hLip ν hν hmean
  have hlb : (β : ℝ) ^ 2 * ∫ x, ‖x‖ ^ 2 ∂μ ≤ ∫ x, ‖Δ x‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono
      ((integrable_norm_sq_of_hasFiniteMoment μW.hasFiniteMoment).const_mul ((β : ℝ) ^ 2))
      (integrable_comp_norm_sq_of_lipschitzWith hLip μW.hasFiniteMoment) fun x ↦ ?_
    have hnn : 0 ≤ (β : ℝ) * ‖x‖ := mul_nonneg (NNReal.coe_nonneg β) (norm_nonneg x)
    calc (β : ℝ) ^ 2 * ‖x‖ ^ 2 = ((β : ℝ) * ‖x‖) ^ 2 := by ring
      _ ≤ ‖Δ x‖ ^ 2 := pow_le_pow_left₀ hnn (hcoerc x) 2
  have hβ_lt : (β : ℝ) < 1 := hβ
  have hβ_nn : 0 ≤ (β : ℝ) := NNReal.coe_nonneg β
  have hdenom : 0 < 1 - (β : ℝ) ^ 2 := by nlinarith
  change (∫ z, ‖z‖ ^ 2 ∂ν) / (1 - (β : ℝ) ^ 2) ≤ ∫ x, ‖x‖ ^ 2 ∂μ
  rw [div_le_iff₀ hdenom]
  linarith

/-- Transient second-moment bound: starting from `\rho_0 \in \mathcal{P}_2(H)`, the `t`-step
second moment satisfies
`\mathbb{E}_{\rho_0 \kappa^t}[\|x\|^2] \le \alpha^{2t} \mathbb{E}_{\rho_0}[\|x\|^2] +`
`V_\nu / (1 - \alpha^2)`. -/
theorem integral_norm_sq_kernelPow_comp_le
    (Δ : H → H) (hΔ : Measurable Δ) {α : ℝ≥0} (hα : α < 1) (hLip : LipschitzWith α Δ)
    (h0 : Δ 0 = 0) (ν : Measure H) [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) (hmean : ∫ z, z ∂ν = 0)
    (ρ₀ : TauCeti.WassersteinSpace 2 H) (t : ℕ) :
    ∫ x, ‖x‖ ^ 2 ∂(((additiveNoiseKernel Δ hΔ ν ^ t : Kernel H H)) ∘ₘ
        ((ρ₀ : ProbabilityMeasure H) : Measure H)) ≤
      (α : ℝ) ^ (2 * t) *
        (∫ x, ‖x‖ ^ 2 ∂((ρ₀ : ProbabilityMeasure H) : Measure H)) +
        (∫ z, ‖z‖ ^ 2 ∂ν) / (1 - (α : ℝ) ^ 2) := by
  let κ := additiveNoiseKernel Δ hΔ ν
  let M₀ := ∫ x, ‖x‖ ^ 2 ∂((ρ₀ : ProbabilityMeasure H) : Measure H)
  let V := ∫ z, ‖z‖ ^ 2 ∂ν
  have hV : 0 ≤ V := integral_nonneg fun _ ↦ sq_nonneg _
  have hα_lt : (α : ℝ) < 1 := hα
  have hα_nn : 0 ≤ (α : ℝ) := NNReal.coe_nonneg α
  have hdenom : 0 < 1 - (α : ℝ) ^ 2 := by nlinarith
  have hstep : ∀ n : ℕ,
      ∫ x, ‖x‖ ^ 2 ∂(((κ ^ (n + 1) : Kernel H H)) ∘ₘ
          ((ρ₀ : ProbabilityMeasure H) : Measure H)) ≤
        (α : ℝ) ^ 2 *
          (∫ x, ‖x‖ ^ 2 ∂(((κ ^ n : Kernel H H)) ∘ₘ
            ((ρ₀ : ProbabilityMeasure H) : Measure H))) + V := by
    intro n
    have hmn := hasFiniteMoment_additiveNoise_kernelPow_comp Δ hΔ hLip ν hν ρ₀ n
    rw [add_comm, Kernel.pow_add, pow_one, ← Measure.comp_assoc,
      integral_norm_sq_comp_additiveNoiseKernel Δ hΔ hLip ν hν hmean _ hmn]
    have hcontr :
        (∫ x, ‖Δ x‖ ^ 2 ∂(((κ ^ n : Kernel H H)) ∘ₘ
          ((ρ₀ : ProbabilityMeasure H) : Measure H))) ≤
        (α : ℝ) ^ 2 *
          (∫ x, ‖x‖ ^ 2 ∂(((κ ^ n : Kernel H H)) ∘ₘ
            ((ρ₀ : ProbabilityMeasure H) : Measure H))) := by
      rw [← integral_const_mul]
      refine integral_mono (integrable_comp_norm_sq_of_lipschitzWith hLip hmn)
        ((integrable_norm_sq_of_hasFiniteMoment hmn).const_mul ((α : ℝ) ^ 2)) fun x ↦ ?_
      have hnx : ‖Δ x‖ ≤ (α : ℝ) * ‖x‖ := by
        simpa [h0, dist_eq_norm] using hLip.dist_le_mul x 0
      calc ‖Δ x‖ ^ 2 ≤ ((α : ℝ) * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnx 2
        _ = (α : ℝ) ^ 2 * ‖x‖ ^ 2 := by ring
    exact add_le_add hcontr le_rfl
  induction t with
  | zero =>
    rw [pow_zero, mul_zero, pow_zero, one_mul]
    change ∫ x, ‖x‖ ^ 2 ∂(Kernel.id ∘ₘ ((ρ₀ : ProbabilityMeasure H) : Measure H)) ≤ M₀ + V / _
    rw [Measure.id_comp]
    exact le_add_of_nonneg_right (div_nonneg hV hdenom.le)
  | succ t ih =>
    have hrec := (hstep t).trans
      (add_le_add (mul_le_mul_of_nonneg_left ih (sq_nonneg (α : ℝ))) le_rfl)
    have hbound : (α : ℝ) ^ 2 * (V / (1 - (α : ℝ) ^ 2)) + V = V / (1 - (α : ℝ) ^ 2) := by
      field_simp [hdenom.ne']
      ring
    calc ∫ x, ‖x‖ ^ 2 ∂(((κ ^ (t + 1) : Kernel H H)) ∘ₘ
            ((ρ₀ : ProbabilityMeasure H) : Measure H))
        ≤ (α : ℝ) ^ 2 * ((α : ℝ) ^ (2 * t) * M₀ + V / (1 - (α : ℝ) ^ 2)) + V := hrec
      _ = (α : ℝ) ^ (2 * (t + 1)) * M₀ + ((α : ℝ) ^ 2 * (V / (1 - (α : ℝ) ^ 2)) + V) := by
        rw [show 2 * (t + 1) = 2 + 2 * t by omega, _root_.pow_add (α : ℝ) 2 (2 * t)]
        ring
      _ = (α : ℝ) ^ (2 * (t + 1)) * M₀ + V / (1 - (α : ℝ) ^ 2) := by rw [hbound]

end VariancePersistence

section SecondMomentWitnesses

/-- Concrete 1D Gaussian stationary-variance witness: for `X_{t+1} = (1 / 2) X_t + Z_t` with
`Z_t \sim \mathcal{N}(0, 1)`, the stationary second moment equals `4 / 3`. -/
theorem witness_halfContraction_gaussian_stationary_secondMoment :
    let Δ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x
    have hΔ : Measurable Δ := by fun_prop
    have hα : (1 / 2 : ℝ≥0) < 1 := by norm_num
    have hLip : LipschitzWith (1 / 2 : ℝ≥0) Δ :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simp [Δ, Real.dist_eq, ← mul_sub, abs_mul]
    have hν : TauCeti.HasFiniteMoment 2 (gaussianReal 0 1) :=
      (TauCeti.hasFiniteMoment_def (p := 2) (ν := gaussianReal 0 1)).2
        ⟨0, by simpa [edist_dist, dist_zero_left, Real.eNorm_eq_ofReal_abs] using
          (memLp_id_gaussianReal' 2 (by norm_num) : MemLp id 2 (gaussianReal 0 1)).eNorm⟩
    ∫ x : ℝ, ‖x‖ ^ 2 ∂((stationaryAdditiveNoiseMeasure (p := 2) (by norm_num)
      Δ hΔ hα hLip (gaussianReal 0 1) hν : ProbabilityMeasure ℝ) : Measure ℝ) = 4 / 3 := by
  intro Δ hΔ hα hLip hν
  let μW := stationaryAdditiveNoiseMeasure (p := 2) (by norm_num) Δ hΔ hα hLip (gaussianReal 0 1) hν
  let μ : Measure ℝ := ((μW : ProbabilityMeasure ℝ) : Measure ℝ)
  have hmean : ∫ z : ℝ, z ∂(gaussianReal 0 1) = 0 := by simp
  have hV : ∫ z : ℝ, ‖z‖ ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hmem : MemLp (fun z : ℝ ↦ z) 2 (gaussianReal 0 1) :=
      memLp_id_gaussianReal' 2 (by norm_num)
    have hvar : Var[fun z : ℝ ↦ z; gaussianReal 0 1] = 1 := by simp
    rw [variance_eq_integral hmem.aemeasurable] at hvar
    simpa [Real.norm_eq_abs, sq_abs] using hvar
  have hinv := integral_norm_sq_invariant_additiveNoiseKernel Δ hΔ hLip (gaussianReal 0 1) hν
    hmean μ μW.hasFiniteMoment
    (stationaryAdditiveNoiseMeasure_invariant (p := 2) (by norm_num) Δ hΔ hα hLip
      (gaussianReal 0 1) hν)
  have hlin : ∫ x : ℝ, ‖Δ x‖ ^ 2 ∂μ = (1 / 4 : ℝ) * ∫ x : ℝ, ‖x‖ ^ 2 ∂μ := by
    have heq : (fun x : ℝ ↦ ‖Δ x‖ ^ 2) = fun x : ℝ ↦ (1 / 4 : ℝ) * ‖x‖ ^ 2 := by
      ext x
      simp only [Δ, Real.norm_eq_abs, sq_abs]
      ring
    rw [heq, integral_const_mul]
  change ∫ x : ℝ, ‖x‖ ^ 2 ∂μ = 4 / 3
  linarith

/-- Sharpness witness for the lower bound `V_\nu`: for the zero-drift Gaussian chain
`X_{t+1} = Z_t` with `Z_t \sim \mathcal{N}(0, 1)`, the stationary second moment equals `1 = V_\nu`.
-/
theorem witness_zeroDrift_gaussian_stationary_secondMoment :
    let Δ : ℝ → ℝ := fun _ ↦ 0
    have hΔ : Measurable Δ := measurable_const
    have hα : (1 / 2 : ℝ≥0) < 1 := by norm_num
    have hLip : LipschitzWith (1 / 2 : ℝ≥0) Δ :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by simp [Δ]
    have hν : TauCeti.HasFiniteMoment 2 (gaussianReal 0 1) :=
      (TauCeti.hasFiniteMoment_def (p := 2) (ν := gaussianReal 0 1)).2
        ⟨0, by simpa [edist_dist, dist_zero_left, Real.eNorm_eq_ofReal_abs] using
          (memLp_id_gaussianReal' 2 (by norm_num) : MemLp id 2 (gaussianReal 0 1)).eNorm⟩
    ∫ x : ℝ, ‖x‖ ^ 2 ∂((stationaryAdditiveNoiseMeasure (p := 2) (by norm_num)
      Δ hΔ hα hLip (gaussianReal 0 1) hν : ProbabilityMeasure ℝ) : Measure ℝ) = 1 := by
  intro Δ hΔ hα hLip hν
  let μW := stationaryAdditiveNoiseMeasure (p := 2) (by norm_num) Δ hΔ hα hLip (gaussianReal 0 1) hν
  let μ : Measure ℝ := ((μW : ProbabilityMeasure ℝ) : Measure ℝ)
  have hmean : ∫ z : ℝ, z ∂(gaussianReal 0 1) = 0 := by simp
  have hV : ∫ z : ℝ, ‖z‖ ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hmem : MemLp (fun z : ℝ ↦ z) 2 (gaussianReal 0 1) :=
      memLp_id_gaussianReal' 2 (by norm_num)
    have hvar : Var[fun z : ℝ ↦ z; gaussianReal 0 1] = 1 := by simp
    rw [variance_eq_integral hmem.aemeasurable] at hvar
    simpa [Real.norm_eq_abs, sq_abs] using hvar
  have hinv := integral_norm_sq_invariant_additiveNoiseKernel Δ hΔ hLip (gaussianReal 0 1) hν
    hmean μ μW.hasFiniteMoment
    (stationaryAdditiveNoiseMeasure_invariant (p := 2) (by norm_num) Δ hΔ hα hLip
      (gaussianReal 0 1) hν)
  have hzero : ∫ x : ℝ, ‖Δ x‖ ^ 2 ∂μ = 0 := by simp [Δ]
  change ∫ x : ℝ, ‖x‖ ^ 2 ∂μ = 1
  linarith

end SecondMomentWitnesses

end ProbabilityTheory.Kernel
