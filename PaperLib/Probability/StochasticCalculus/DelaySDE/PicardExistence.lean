module

public import PaperLib.Probability.StochasticCalculus.DelaySDE.Basic

import PaperLib.Probability.StochasticCalculus.DelaySupremumL2
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Probability.BorelCantelli

/-!
# Global Strong Existence for Bounded Globally Lipschitz Delay SDEs

This module proves global strong existence by Picard iteration for finite-dimensional
(`EuclideanSpace ℝ d`) stochastic differential delay equations driven by a finite family of
independent continuous filtered Brownian motions under global Lipschitz continuity and uniform
coefficient boundedness, requiring no initial `L²` moment assumption on the initial path `ξ`.

## Main declarations

* `ProbabilityTheory.exists_isMultiBrownianDelaySDESolution_of_lipschitzBound`

## References

* Guangqiang Lan, Qi Liu, *Mean square exponential stability of numerical methods for stochastic
  differential delay equations*, arXiv:2306.12116 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

section PrivatePicardHelpers

private lemma integral_Iic_eq_Ioc_delay {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Set.Iic t, f s ∂nnvolume = ∫ s in Set.Ioc 0 t, f s ∂nnvolume := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private noncomputable def picardDelayStep {d κ Ω : Type*} [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : κ → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    {τ : ℝ≥0} (τf : ℝ≥0 → ℝ) (ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d))
    (b : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d)
    (σ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d)
    (Yn : ℝ≥0 → Ω → EuclideanSpace ℝ d) : ℝ≥0 → Ω → EuclideanSpace ℝ d :=
  fun t ω ↦ WithLp.toLp 2 fun j : d ↦
    (ξ ω (clampDelayTime τ 0)).ofLp j +
      (∫ s in Set.Ioc 0 t,
        (b (predictableLeftSample Yn s ω) (delayPredictableSample τf ξ Yn s ω)).ofLp j
          ∂nnvolume) +
      indepMultiIto hB (fun k s ω' ↦
        (σ (predictableLeftSample Yn s ω') (delayPredictableSample τf ξ Yn s ω') k).ofLp j) t ω

private noncomputable def picardDelayIter {d κ Ω : Type*} [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : κ → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    {τ : ℝ≥0} (τf : ℝ≥0 → ℝ) (ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d))
    (b : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d)
    (σ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d) :
    ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ d
  | 0 => fun _ ω ↦ ξ ω (clampDelayTime τ 0)
  | n + 1 => picardDelayStep hB τf ξ b σ (picardDelayIter hB τf ξ b σ n)

private lemma picardDelayIter_succ_apply {d κ Ω : Type*} [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : κ → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    {τ : ℝ≥0} (τf : ℝ≥0 → ℝ) (ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d))
    (b : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d)
    (σ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d)
    (n : ℕ) (t : ℝ≥0) (ω : Ω) (j : d) :
    (picardDelayIter hB τf ξ b σ (n + 1) t ω).ofLp j =
      (ξ ω (clampDelayTime τ 0)).ofLp j +
        (∫ s in Set.Ioc 0 t,
          (b (predictableLeftSample (picardDelayIter hB τf ξ b σ n) s ω)
            (delayPredictableSample τf ξ (picardDelayIter hB τf ξ b σ n) s ω)).ofLp j
            ∂nnvolume) +
        indepMultiIto hB (fun k s ω' ↦
          (σ (predictableLeftSample (picardDelayIter hB τf ξ b σ n) s ω')
            (delayPredictableSample τf ξ (picardDelayIter hB τf ξ b σ n) s ω') k).ofLp j)
          t ω :=
  rfl

private lemma brownianIntegrable_of_isStronglyPredictable_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {φ : ℝ≥0 → Ω → ℝ}
    (hφ : IsStronglyPredictable ℱ φ) (M : ℝ) (hbd : ∀ s ω, ‖φ s ω‖ ≤ M) :
    BrownianIntegrable ℱ P φ := by
  refine ⟨hφ, fun T ↦ ?_⟩
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
  exact MemLp.of_bound (hφ.mono ℱ.predictable_le_prod).aestronglyMeasurable M
    (.of_forall fun p ↦ hbd p.1 p.2)

private lemma delay_coeff_brownianIntegrable_of_bound {d κ Ω : Type*} [Fintype d] [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf_meas : Measurable τf) (hτf_nonneg : ∀ s, 0 ≤ τf s)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d)}
    (hξ_meas : StronglyMeasurable[ℱ 0] ξ)
    {L M : ℝ}
    {b : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d}
    {σ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d}
    (hcoeff : IsMultiLipschitzBoundDelaySDECoeff L M b σ)
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ d} (hY_ad : Adapted ℱ Y) :
    (∀ j, BrownianIntegrable ℱ P (fun s ω ↦
      (b (predictableLeftSample Y s ω) (delayPredictableSample τf ξ Y s ω)).ofLp j)) ∧
    (∀ k j, BrownianIntegrable ℱ P (fun s ω ↦
      (σ (predictableLeftSample Y s ω) (delayPredictableSample τf ξ Y s ω) k).ofLp j)) := by
  have ⟨_, hM, _, _, hbd_b, hbd_σ⟩ := isMultiLipschitzBoundDelaySDECoeff_iff.mp hcoeff
  have hlip := hcoeff.isMultiLipschitzDelaySDECoeff
  have hpredX := isStronglyPredictable_predictableLeftSample fun t ↦ (hY_ad t).stronglyMeasurable
  have hpredD := isStronglyPredictable_delayPredictableSample hτf_meas hτf_nonneg hξ_meas hY_ad
  refine ⟨fun j ↦ ?_, fun k j ↦ ?_⟩
  · refine brownianIntegrable_of_isStronglyPredictable_bdd ?_ M fun s ω ↦ ?_
    · let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact ((PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp
        hlip.continuous_drift).stronglyMeasurable.comp_measurable
        (hpredX.measurable.prodMk hpredD.measurable)
    · rw [Real.norm_eq_abs]
      exact (PiLp.norm_apply_le _ j).trans (hbd_b _ _)
  · refine brownianIntegrable_of_isStronglyPredictable_bdd ?_ M fun s ω ↦ ?_
    · let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact ((PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp
        (hlip.continuous_diffusion k)).stronglyMeasurable.comp_measurable
        (hpredX.measurable.prodMk hpredD.measurable)
    · have hk2 : ‖σ (predictableLeftSample Y s ω)
          (delayPredictableSample τf ξ Y s ω) k‖ ^ 2 ≤ M ^ 2 :=
        (Finset.single_le_sum (f := fun k' ↦ ‖σ (predictableLeftSample Y s ω)
          (delayPredictableSample τf ξ Y s ω) k'‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans (hbd_σ _ _)
      have hk_le : ‖σ (predictableLeftSample Y s ω)
          (delayPredictableSample τf ξ Y s ω) k‖ ≤ M := by
        rw [← abs_of_nonneg (norm_nonneg _), ← abs_of_nonneg hM]
        exact sq_le_sq.mp hk2
      rw [Real.norm_eq_abs]
      exact (PiLp.norm_apply_le _ j).trans hk_le

private lemma integrableOn_Ioc_bounded_of_isStronglyPredictable {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {φ : ℝ≥0 → Ω → ℝ} (hφ : IsStronglyPredictable ℱ φ) {M : ℝ}
    (hbd : ∀ s ω, ‖φ s ω‖ ≤ M) (ω : Ω) (T : ℝ≥0) :
    IntegrableOn (fun s ↦ φ s ω) (Set.Ioc 0 T) nnvolume := by
  have hm : Measurable (fun s ↦ φ s ω) :=
    (hφ.mono ℱ.predictable_le_prod).measurable.comp (measurable_id.prodMk measurable_const)
  have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  exact ⟨hm.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := M) (.of_forall fun s ↦ hbd s ω)⟩

private lemma picardDelayStep_props {d κ Ω : Type*} [Fintype d] [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : κ → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf_meas : Measurable τf) (hτf_nonneg : ∀ s, 0 ≤ τf s)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d)}
    (hξ_meas : StronglyMeasurable[ℱ 0] ξ)
    {L M : ℝ}
    {b : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d}
    {σ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d}
    (hcoeff : IsMultiLipschitzBoundDelaySDECoeff L M b σ)
    {Yn : ℝ≥0 → Ω → EuclideanSpace ℝ d}
    (hb_n : ∀ j, BrownianIntegrable ℱ P (fun s ω ↦
      (b (predictableLeftSample Yn s ω) (delayPredictableSample τf ξ Yn s ω)).ofLp j))
    (hσ_n : ∀ k j, BrownianIntegrable ℱ P (fun s ω ↦
      (σ (predictableLeftSample Yn s ω) (delayPredictableSample τf ξ Yn s ω) k).ofLp j)) :
    IsStronglyPredictable ℱ (picardDelayStep hB τf ξ b σ Yn) ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ picardDelayStep hB τf ξ b σ Yn t ω)) ∧
      (∀ j, BrownianIntegrable ℱ P (fun s ω ↦
        (b (predictableLeftSample (picardDelayStep hB τf ξ b σ Yn) s ω)
          (delayPredictableSample τf ξ (picardDelayStep hB τf ξ b σ Yn) s ω)).ofLp j)) ∧
      (∀ k j, BrownianIntegrable ℱ P (fun s ω ↦
        (σ (predictableLeftSample (picardDelayStep hB τf ξ b σ Yn) s ω)
          (delayPredictableSample τf ξ (picardDelayStep hB τf ξ b σ Yn) s ω) k).ofLp j)) := by
  have := hB.isProbabilityMeasure
  have ⟨_, _, _, _, hbd_b, _⟩ := isMultiLipschitzBoundDelaySDECoeff_iff.mp hcoeff
  have hξ0_sm : StronglyMeasurable[ℱ 0] (fun ω ↦ ξ ω (clampDelayTime τ 0)) :=
    ((ContinuousMap.measurable_eval (clampDelayTime τ 0)).comp
      hξ_meas.measurable).stronglyMeasurable
  have hp_succ : IsStronglyPredictable ℱ (picardDelayStep hB τf ξ b σ Yn) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hξp : IsStronglyPredictable ℱ (fun _ ω ↦ ξ ω (clampDelayTime τ 0)) :=
      StronglyAdapted.isStronglyPredictable_of_continuous
        (fun t ↦ hξ0_sm.mono (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ t))) fun _ ↦ continuous_const
    have hcoord (j : d) : IsStronglyPredictable ℱ (fun t ω ↦
        (picardDelayStep hB τf ξ b σ Yn t ω).ofLp j) :=
      (((PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).stronglyMeasurable.comp_measurable
          hξp.measurable).add
        (isStronglyPredictable_integral_Ioc (hb_n j).isStronglyPredictable)).add
        (hB.isStronglyPredictable_indepMultiIto hcB fun k ↦ hσ_n k j)
    exact (PiLp.continuous_toLp 2 (fun _ : d ↦ ℝ)).stronglyMeasurable.comp_measurable
      (measurable_pi_iff.mpr fun j ↦ (hcoord j).measurable)
  have hc_succ : ∀ᵐ ω ∂P, Continuous (fun t ↦ picardDelayStep hB τf ξ b σ Yn t ω) := by
    have hb_int (j : d) (ω : Ω) (T : ℝ≥0) :
        IntegrableOn (fun s ↦
          (b (predictableLeftSample Yn s ω) (delayPredictableSample τf ξ Yn s ω)).ofLp j)
          (Set.Ioc 0 T) nnvolume :=
      integrableOn_Ioc_bounded_of_isStronglyPredictable (hb_n j).isStronglyPredictable
        (fun s ω' ↦ (PiLp.norm_apply_le _ j).trans (hbd_b _ _)) ω T
    filter_upwards [ae_all_iff.mpr fun j : d ↦
      hB.ae_continuous_indepMultiIto hcB fun k ↦ hσ_n k j] with ω hω
    refine (PiLp.continuous_toLp 2 (fun _ : d ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
    exact (continuous_const.add (continuous_integral_Ioc_of_forall_integrable
      (hb_int j ω))).add (hω j)
  exact ⟨hp_succ, hc_succ, delay_coeff_brownianIntegrable_of_bound hτf_meas hτf_nonneg
    hξ_meas hcoeff fun t ↦ (hp_succ.stronglyAdapted t).measurable⟩

private lemma picardDelayIter_props {d κ Ω : Type*} [Fintype d] [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : κ → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf_meas : Measurable τf) (hτf_nonneg : ∀ s, 0 ≤ τf s)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d)}
    (hξ_meas : StronglyMeasurable[ℱ 0] ξ)
    {L M : ℝ}
    {b : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d}
    {σ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d}
    (hcoeff : IsMultiLipschitzBoundDelaySDECoeff L M b σ) (n : ℕ) :
    IsStronglyPredictable ℱ (picardDelayIter hB τf ξ b σ n) ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ picardDelayIter hB τf ξ b σ n t ω)) ∧
      (∀ j, BrownianIntegrable ℱ P (fun s ω ↦
        (b (predictableLeftSample (picardDelayIter hB τf ξ b σ n) s ω)
          (delayPredictableSample τf ξ (picardDelayIter hB τf ξ b σ n) s ω)).ofLp j)) ∧
      (∀ k j, BrownianIntegrable ℱ P (fun s ω ↦
        (σ (predictableLeftSample (picardDelayIter hB τf ξ b σ n) s ω)
          (delayPredictableSample τf ξ (picardDelayIter hB τf ξ b σ n) s ω) k).ofLp j)) := by
  have := hB.isProbabilityMeasure
  have hξ0_sm : StronglyMeasurable[ℱ 0] (fun ω ↦ ξ ω (clampDelayTime τ 0)) :=
    ((ContinuousMap.measurable_eval (clampDelayTime τ 0)).comp
      hξ_meas.measurable).stronglyMeasurable
  induction n with
  | zero =>
      have hp0 : IsStronglyPredictable ℱ (picardDelayIter hB τf ξ b σ 0) :=
        StronglyAdapted.isStronglyPredictable_of_continuous
          (fun t ↦ hξ0_sm.mono (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ t))) fun _ ↦ continuous_const
      refine ⟨hp0, .of_forall fun _ ↦ continuous_const,
        delay_coeff_brownianIntegrable_of_bound hτf_meas hτf_nonneg hξ_meas hcoeff
          fun t ↦ (hp0.stronglyAdapted t).measurable⟩
  | succ n ih =>
      exact picardDelayStep_props hB hcB hτf_meas hτf_nonneg hξ_meas hcoeff ih.2.2.1 ih.2.2.2

private lemma picard_coeff_diff_lip_bound {d κ Ω : Type*} [Fintype d] [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {τ : ℝ≥0} {τf : ℝ≥0 → ℝ}
    (hτf_nonneg : ∀ s, 0 ≤ τf s)
    (ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d))
    {L : ℝ} {b : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d}
    {σ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d}
    (hlip : IsMultiLipschitzDelaySDECoeff L b σ)
    {U V : ℝ≥0 → Ω → EuclideanSpace ℝ d}
    (hcU : ∀ᵐ ω ∂P, Continuous (fun s ↦ U s ω))
    (hcV : ∀ᵐ ω ∂P, Continuous (fun s ↦ V s ω)) (t : ℝ≥0) :
    (∀ᵐ ω ∂P, ∀ s ≤ t,
      ∑ j : d, ((b (predictableLeftSample U s ω) (delayPredictableSample τf ξ U s ω)).ofLp j -
        (b (predictableLeftSample V s ω) (delayPredictableSample τf ξ V s ω)).ofLp j) ^ 2 ≤
          4 * L ^ 2 * ∑ j : d,
            runningSupDelay (fun r ω' ↦ (U r ω' - V r ω').ofLp j) s ω ^ 2) ∧
    (∀ᵐ ω ∂P, ∀ s ≤ t,
      ∑ j : d, ∑ k : κ,
        ((σ (predictableLeftSample U s ω) (delayPredictableSample τf ξ U s ω) k).ofLp j -
          (σ (predictableLeftSample V s ω) (delayPredictableSample τf ξ V s ω) k).ofLp j) ^ 2 ≤
          4 * L ^ 2 * ∑ j : d,
            runningSupDelay (fun r ω' ↦ (U r ω' - V r ω').ofLp j) s ω ^ 2) := by
  have ⟨_, hlip_b, hlip_σ⟩ := isMultiLipschitzDelaySDECoeff_iff.mp hlip
  refine ⟨?_, ?_⟩
  · filter_upwards [hcU, hcV] with ω hc1 hc0 s _
    have h1 : ∑ j : d,
        ((b (predictableLeftSample U s ω) (delayPredictableSample τf ξ U s ω)).ofLp j -
          (b (predictableLeftSample V s ω) (delayPredictableSample τf ξ V s ω)).ofLp j) ^ 2 =
        ‖b (predictableLeftSample U s ω) (delayPredictableSample τf ξ U s ω) -
          b (predictableLeftSample V s ω) (delayPredictableSample τf ξ V s ω)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]; rfl
    rw [h1]
    have hlb := pow_le_pow_left₀ (norm_nonneg _)
      (hlip_b (predictableLeftSample U s ω) (delayPredictableSample τf ξ U s ω)
        (predictableLeftSample V s ω) (delayPredictableSample τf ξ V s ω)) 2
    rw [mul_pow] at hlb
    exact (hlb.trans (mul_le_mul_of_nonneg_left
      (delay_diff_sq_sum_le hτf_nonneg ξ hc1 hc0 s) (sq_nonneg L))).trans_eq (by ring)
  · filter_upwards [hcU, hcV] with ω hc1 hc0 s _
    have h1 : ∑ j : d, ∑ k : κ,
        ((σ (predictableLeftSample U s ω) (delayPredictableSample τf ξ U s ω) k).ofLp j -
          (σ (predictableLeftSample V s ω) (delayPredictableSample τf ξ V s ω) k).ofLp j) ^ 2 =
        ∑ k : κ, ‖σ (predictableLeftSample U s ω) (delayPredictableSample τf ξ U s ω) k -
          σ (predictableLeftSample V s ω) (delayPredictableSample τf ξ V s ω) k‖ ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]; rfl
    rw [h1]
    have hls := hlip_σ (predictableLeftSample U s ω) (delayPredictableSample τf ξ U s ω)
      (predictableLeftSample V s ω) (delayPredictableSample τf ξ V s ω)
    rw [mul_pow] at hls
    exact (hls.trans (mul_le_mul_of_nonneg_left
      (delay_diff_sq_sum_le hτf_nonneg ξ hc1 hc0 s) (sq_nonneg L))).trans_eq (by ring)

end PrivatePicardHelpers

namespace ProbabilityTheory

section LipschitzDelayExistence

/-- **Global strong existence for bounded globally Lipschitz delay SDEs**: under
`IsMultiLipschitzBoundDelaySDECoeff L M b σ`, measurable nonnegative delay `τf`, and
`ℱ 0`-strongly measurable initial path `ξ`, Picard iteration produces a strongly `ℱ`-predictable
strong solution `X` of the multi-Brownian delay SDE (requiring no `L²` moment assumption on `ξ`). -/
theorem exists_isMultiBrownianDelaySDESolution_of_lipschitzBound
    {d κ Ω : Type*} [Fintype d] [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : κ → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf_meas : Measurable τf) (hτf_nonneg : ∀ s, 0 ≤ τf s)
    (ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d))
    (hξ_meas : StronglyMeasurable[ℱ 0] ξ)
    {L M : ℝ}
    {b : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d}
    {σ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d}
    (hcoeff : IsMultiLipschitzBoundDelaySDECoeff L M b σ) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ d,
      IsStronglyPredictable ℱ X ∧
        IsMultiBrownianDelaySDESolution hB τf ξ b σ X := by
  classical
  have := hB.isProbabilityMeasure
  let Y := picardDelayIter hB τf ξ b σ
  have hY_props (n : ℕ) := picardDelayIter_props hB hcB hτf_meas hτf_nonneg hξ_meas hcoeff n
  let Z : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ d := fun n t ω ↦ Y (n + 1) t ω - Y n t ω
  have hZ_sa (n : ℕ) : StronglyAdapted ℱ (Z n) := fun t ↦
    ((hY_props (n + 1)).1.stronglyAdapted t).sub ((hY_props n).1.stronglyAdapted t)
  have hZ_cont (n : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z n t ω) := by
    filter_upwards [(hY_props (n + 1)).2.1, (hY_props n).2.1] with ω h1 h2
    exact h1.sub h2
  let β_n (n : ℕ) (j : d) (s : ℝ≥0) (ω : Ω) : ℝ :=
    match n with
    | 0 => (b (predictableLeftSample (Y 0) s ω) (delayPredictableSample τf ξ (Y 0) s ω)).ofLp j
    | k + 1 =>
        (b (predictableLeftSample (Y (k + 1)) s ω)
          (delayPredictableSample τf ξ (Y (k + 1)) s ω)).ofLp j -
        (b (predictableLeftSample (Y k) s ω) (delayPredictableSample τf ξ (Y k) s ω)).ofLp j
  let γ_n (n : ℕ) (k : κ) (j : d) (s : ℝ≥0) (ω : Ω) : ℝ :=
    match n with
    | 0 => (σ (predictableLeftSample (Y 0) s ω) (delayPredictableSample τf ξ (Y 0) s ω) k).ofLp j
    | m + 1 =>
        (σ (predictableLeftSample (Y (m + 1)) s ω)
          (delayPredictableSample τf ξ (Y (m + 1)) s ω) k).ofLp j -
        (σ (predictableLeftSample (Y m) s ω) (delayPredictableSample τf ξ (Y m) s ω) k).ofLp j
  have hβ_bi (n : ℕ) (j : d) : BrownianIntegrable ℱ P (β_n n j) := by
    cases n with
    | zero => exact (hY_props 0).2.2.1 j
    | succ k => exact ((hY_props (k + 1)).2.2.1 j).sub ((hY_props k).2.2.1 j)
  have hγ_bi (n : ℕ) (k : κ) (j : d) : BrownianIntegrable ℱ P (γ_n n k j) := by
    cases n with
    | zero => exact (hY_props 0).2.2.2 k j
    | succ m => exact ((hY_props (m + 1)).2.2.2 k j).sub ((hY_props m).2.2.2 k j)
  have hZ_eq (n : ℕ) (j : d) : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      (Z n s ω).ofLp j = (∫ u in Set.Ioc 0 s, β_n n j u ω ∂nnvolume) +
        indepMultiIto hB (fun k ↦ γ_n n k j) s ω := by
    cases n with
    | zero =>
        refine .of_forall fun ω s ↦ ?_
        dsimp only [Z, Y, β_n, γ_n]
        rw [PiLp.sub_apply, picardDelayIter_succ_apply]
        change ((ξ ω (clampDelayTime τ 0)).ofLp j + _ + _) -
          (ξ ω (clampDelayTime τ 0)).ofLp j = _
        ring
    | succ m =>
        have hbi1 := (hY_props (m + 1)).2.2.1 j
        have hbi0 := (hY_props m).2.2.1 j
        have hind_sub := hB.indepMultiIto_sub_indist_delay hcB
          (fun k ↦ (hY_props (m + 1)).2.2.2 k j) (fun k ↦ (hY_props m).2.2.2 k j)
        filter_upwards [hind_sub, hbi1.locallyBrownianIntegrable.ae_integrableOn,
          hbi0.locallyBrownianIntegrable.ae_integrableOn] with ω hI hint1 hint0 s
        have hsub_ito :
            indepMultiIto hB (fun k ↦ γ_n (m + 1) k j) s ω =
              indepMultiIto hB (fun k s ω' ↦
                (σ (predictableLeftSample (picardDelayIter hB τf ξ b σ (m + 1)) s ω')
                  (delayPredictableSample τf ξ
                    (picardDelayIter hB τf ξ b σ (m + 1)) s ω') k).ofLp j) s ω -
              indepMultiIto hB (fun k s ω' ↦
                (σ (predictableLeftSample (picardDelayIter hB τf ξ b σ m) s ω')
                  (delayPredictableSample τf ξ
                    (picardDelayIter hB τf ξ b σ m) s ω') k).ofLp j) s ω := hI s
        have hsub_drift :
            ∫ u in Set.Ioc 0 s, β_n (m + 1) j u ω ∂nnvolume =
              (∫ u in Set.Ioc 0 s,
                (b (predictableLeftSample (picardDelayIter hB τf ξ b σ (m + 1)) u ω)
                  (delayPredictableSample τf ξ
                    (picardDelayIter hB τf ξ b σ (m + 1)) u ω)).ofLp j ∂nnvolume) -
              ∫ u in Set.Ioc 0 s,
                (b (predictableLeftSample (picardDelayIter hB τf ξ b σ m) u ω)
                  (delayPredictableSample τf ξ
                    (picardDelayIter hB τf ξ b σ m) u ω)).ofLp j ∂nnvolume := by
          dsimp only [β_n, Y]
          exact integral_sub (hint1 s) (hint0 s)
        change (Y (m + 2) s ω).ofLp j - (Y (m + 1) s ω).ofLp j =
          (∫ u in Set.Ioc 0 s, β_n (m + 1) j u ω ∂nnvolume) +
            indepMultiIto hB (fun k ↦ γ_n (m + 1) k j) s ω
        rw [hsub_ito, hsub_drift]
        dsimp only [Y]
        rw [picardDelayIter_succ_apply, picardDelayIter_succ_apply]
        ring
  have hZ_lp (n : ℕ) (t : ℝ≥0) (j : d) :
      MemLp (fun ω ↦ runningSupDelay (fun u ω' ↦ (Z n u ω').ofLp j) t ω) 2 P :=
    (memLp_and_integral_sq_runningSupDelay_ito_le hB hcB
      (fun s ↦ (PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp_stronglyMeasurable (hZ_sa n s))
      ((hZ_cont n).mono fun _ hc ↦ (PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp hc)
      (hβ_bi n j) (fun k ↦ hγ_bi n k j) (hZ_eq n j) t).1
  let errSq : ℕ → ℝ → ℝ := fun n r ↦
    ∑ j : d, ∫ ω, runningSupDelay (fun u ω' ↦ (Z n u ω').ofLp j) r.toNNReal ω ^ 2 ∂P
  have herr_bound (T : ℝ≥0) (n : ℕ) (t : ℝ≥0) (ht : t ≤ T) :
      errSq n (t : ℝ) ≤ ((8 * (T : ℝ) + 32) * L ^ 2 * (t : ℝ)) ^ n / (n.factorial : ℝ) *
        ((2 * (T : ℝ) ^ 2 + 8 * (T : ℝ)) * M ^ 2) := by
    have ⟨_, _, _, _, hbd_b, hbd_σ⟩ := isMultiLipschitzBoundDelaySDECoeff_iff.mp hcoeff
    have h0_bd (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) (T : ℝ)) :
        errSq 0 r ≤ (2 * (T : ℝ) ^ 2 + 8 * (T : ℝ)) * M ^ 2 := by
      let u := r.toNNReal
      have huT : u ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hres (j : d) := (memLp_and_integral_sq_runningSupDelay_ito_le hB hcB
        (fun s ↦ (PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp_stronglyMeasurable (hZ_sa 0 s))
        ((hZ_cont 0).mono fun _ hc ↦ (PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp hc)
        (hβ_bi 0 j) (fun k ↦ hγ_bi 0 k j) (hZ_eq 0 j) u).2
      have hβ0_int (j : d) :
          Integrable (fun p : ℝ≥0 × Ω ↦ (β_n 0 j p.1 p.2) ^ 2) ((timeMeasure u).prod P) :=
        ((hβ_bi 0 j).memLp_timeMeasure u).integrable_sq
      have hγ0_int (k : κ) (j : d) :
          Integrable (fun p : ℝ≥0 × Ω ↦ (γ_n 0 k j p.1 p.2) ^ 2) ((timeMeasure u).prod P) :=
        ((hγ_bi 0 k j).memLp_timeMeasure u).integrable_sq
      have hmeas_univ : ((timeMeasure u).prod P).real Set.univ = (u : ℝ) := by
        rw [measureReal_def, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ (μ := P),
          mul_one, timeMeasure_def, Measure.restrict_apply_univ, ← nnvolume_def, nnvolume_Ioc,
          tsub_zero, ENNReal.coe_toReal]
      have hsum_b : ∑ j : d, ∫ p, (β_n 0 j p.1 p.2) ^ 2 ∂((timeMeasure u).prod P) ≤
          (u : ℝ) * M ^ 2 := by
        rw [← integral_finsetSum Finset.univ fun j _ ↦ hβ0_int j]
        calc ∫ p, (∑ j : d, (β_n 0 j p.1 p.2) ^ 2) ∂((timeMeasure u).prod P)
            ≤ ∫ _ : ℝ≥0 × Ω, M ^ 2 ∂((timeMeasure u).prod P) := by
              refine integral_mono (integrable_finsetSum Finset.univ fun j _ ↦ hβ0_int j)
                (integrable_const _) fun p ↦ ?_
              have heq : ∑ j : d, (β_n 0 j p.1 p.2) ^ 2 =
                  ‖b (predictableLeftSample (Y 0) p.1 p.2)
                    (delayPredictableSample τf ξ (Y 0) p.1 p.2)‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq]
                exact Finset.sum_congr rfl fun j _ ↦ (sq_abs _).symm
              rw [heq]
              exact pow_le_pow_left₀ (norm_nonneg _) (hbd_b _ _) 2
          _ = (u : ℝ) * M ^ 2 := by rw [integral_const, smul_eq_mul, hmeas_univ]
      have hsum_g : ∑ j : d, ∑ k : κ, ∫ p, (γ_n 0 k j p.1 p.2) ^ 2 ∂((timeMeasure u).prod P) ≤
          (u : ℝ) * M ^ 2 := by
        simp_rw [← integral_finsetSum Finset.univ fun k _ ↦ hγ0_int k _]
        rw [← integral_finsetSum Finset.univ fun j _ ↦
          integrable_finsetSum Finset.univ fun k _ ↦ hγ0_int k j]
        calc ∫ p, (∑ j : d, ∑ k : κ, (γ_n 0 k j p.1 p.2) ^ 2) ∂((timeMeasure u).prod P)
            ≤ ∫ _ : ℝ≥0 × Ω, M ^ 2 ∂((timeMeasure u).prod P) := by
              refine integral_mono (integrable_finsetSum Finset.univ fun j _ ↦
                integrable_finsetSum Finset.univ fun k _ ↦ hγ0_int k j)
                (integrable_const _) fun p ↦ ?_
              rw [Finset.sum_comm]
              have heq : ∑ k : κ, ∑ j : d, (γ_n 0 k j p.1 p.2) ^ 2 =
                  ∑ k : κ, ‖σ (predictableLeftSample (Y 0) p.1 p.2)
                    (delayPredictableSample τf ξ (Y 0) p.1 p.2) k‖ ^ 2 :=
                Finset.sum_congr rfl fun k _ ↦ by
                  rw [EuclideanSpace.norm_sq_eq]
                  exact Finset.sum_congr rfl fun j _ ↦ (sq_abs _).symm
              rw [heq]; exact hbd_σ _ _
          _ = (u : ℝ) * M ^ 2 := by rw [integral_const, smul_eq_mul, hmeas_univ]
      have hsum0 : errSq 0 r ≤
          2 * (u : ℝ) * ∑ j : d, ∫ p, (β_n 0 j p.1 p.2) ^ 2 ∂((timeMeasure u).prod P) +
            8 * ∑ j : d, ∑ k : κ, ∫ p, (γ_n 0 k j p.1 p.2) ^ 2 ∂((timeMeasure u).prod P) := by
        calc errSq 0 r
            ≤ ∑ j : d, (2 * (u : ℝ) * ∫ p, (β_n 0 j p.1 p.2) ^ 2 ∂((timeMeasure u).prod P) +
                8 * ∑ k : κ, ∫ p, (γ_n 0 k j p.1 p.2) ^ 2 ∂((timeMeasure u).prod P)) :=
              Finset.sum_le_sum fun j _ ↦ hres j
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hu_le : (u : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr huT
      have hu_nn : 0 ≤ (u : ℝ) := u.coe_nonneg
      have hM2_nn : 0 ≤ M ^ 2 := sq_nonneg M
      have hu2_le : (u : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 := pow_le_pow_left₀ hu_nn hu_le 2
      calc errSq 0 r
          ≤ 2 * (u : ℝ) * ((u : ℝ) * M ^ 2) + 8 * ((u : ℝ) * M ^ 2) := by
            nlinarith [hsum0, hsum_b, hsum_g]
        _ = (2 * (u : ℝ) ^ 2 + 8 * (u : ℝ)) * M ^ 2 := by ring
        _ ≤ (2 * (T : ℝ) ^ 2 + 8 * (T : ℝ)) * M ^ 2 := by
            exact mul_le_mul_of_nonneg_right (by linarith) hM2_nn
    have hstep (m : ℕ) (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) (T : ℝ)) :
        errSq (m + 1) r ≤ (8 * (T : ℝ) + 32) * L ^ 2 * ∫ s in Set.Ioc (0 : ℝ) r, errSq m s := by
      let u := r.toNNReal
      have huT : u ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
      obtain ⟨hb_bd, hg_bd⟩ := picard_coeff_diff_lip_bound hτf_nonneg ξ
        hcoeff.isMultiLipschitzDelaySDECoeff (hY_props (m + 1)).2.1 (hY_props m).2.1 u
      have hvec := (memLp_and_integral_sq_sum_runningSupDelay_le hB hcB huT
        (hZ_sa m) (hZ_cont m) (hZ_lp m u) (hZ_sa (m + 1)) (hZ_cont (m + 1))
        (hβ_bi (m + 1)) (hγ_bi (m + 1)) (hZ_eq (m + 1)) hb_bd hg_bd).2
      dsimp only [errSq]
      rw [Real.coe_toNNReal r hr.1] at hvec
      exact hvec
    have hiter := iterated_integral_bound_delay (f := errSq) (T := (T : ℝ))
      (C := (8 * (T : ℝ) + 32) * L ^ 2) (B := (2 * (T : ℝ) ^ 2 + 8 * (T : ℝ)) * M ^ 2)
      (by positivity)
      (fun m r _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      h0_bd hstep n (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
    simpa only [Real.toNNReal_coe] using hiter
  have hbc (N : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      ∀ u ≤ (N : ℝ≥0), ‖Y (n + 1) u ω - Y n u ω‖ ≤ (1 / 2 : ℝ) ^ n := by
    let T : ℝ≥0 := (N : ℝ≥0)
    let C_T : ℝ := (8 * (T : ℝ) + 32) * L ^ 2
    let B_T : ℝ := (2 * (T : ℝ) ^ 2 + 8 * (T : ℝ)) * M ^ 2
    let S_n (n : ℕ) (ω : Ω) : ℝ :=
      ∑ j : d, runningSupDelay (fun u ω' ↦ (Z n u ω').ofLp j) T ω ^ 2
    have hS_int (n : ℕ) : Integrable (S_n n) P :=
      integrable_finsetSum Finset.univ fun j _ ↦ (hZ_lp n T j).integrable_sq
    let A (n : ℕ) : Set Ω := {ω | (1 / 4 : ℝ) ^ n ≤ S_n n ω}
    have hA_meas (n : ℕ) : P (A n) ≤
        ENNReal.ofReal (B_T * ((4 * C_T * (T : ℝ)) ^ n / (n.factorial : ℝ))) := by
      have hmk := mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hS_int n) ((1 / 4 : ℝ) ^ n)
      have hle_real : P.real (A n) ≤ 4 ^ n * ∫ ω, S_n n ω ∂P := by
        have hdiv := (le_div_iff₀' (by positivity : (0 : ℝ) < (1 / 4 : ℝ) ^ n)).mpr hmk
        refine hdiv.trans_eq ?_
        rw [one_div, inv_pow, div_inv_eq_mul, mul_comm]
      have hS_bd : ∫ ω, S_n n ω ∂P ≤ (C_T * (T : ℝ)) ^ n / (n.factorial : ℝ) * B_T := by
        simpa only [S_n, errSq, Real.toNNReal_coe,
          integral_finsetSum Finset.univ fun j _ ↦ (hZ_lp n T j).integrable_sq] using
          herr_bound T n T le_rfl
      have hbd2 : 4 ^ n * ∫ ω, S_n n ω ∂P ≤
          B_T * ((4 * C_T * (T : ℝ)) ^ n / (n.factorial : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hS_bd (by positivity : (0 : ℝ) ≤ 4 ^ n)
        refine hmul.trans_eq ?_
        rw [mul_pow C_T (T : ℝ) n, mul_pow (4 * C_T) (T : ℝ) n, mul_pow 4 C_T n]
        ring
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hle_real.trans hbd2)
    have htsum_ne_top : (∑' n : ℕ, P (A n)) ≠ ∞ := by
      have hs : Summable (fun n : ℕ ↦ B_T * ((4 * C_T * (T : ℝ)) ^ n / (n.factorial : ℝ))) :=
        (Real.summable_pow_div_factorial (4 * C_T * (T : ℝ))).mul_left B_T
      have hts : (∑' n : ℕ,
          ENNReal.ofReal (B_T * ((4 * C_T * (T : ℝ)) ^ n / (n.factorial : ℝ)))) ≠ ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top hts (tsum_le_tsum hA_meas)
    filter_upwards [ae_eventually_notMem htsum_ne_top,
      ae_all_iff.mpr fun n ↦ hZ_cont n] with ω hnot hcont
    refine hnot.mono fun n hn u hu ↦ ?_
    have hlt : S_n n ω < (1 / 4 : ℝ) ^ n := lt_of_not_ge hn
    have hnorm_sq : ‖Y (n + 1) u ω - Y n u ω‖ ^ 2 ≤ S_n n ω := by
      change ‖Z n u ω‖ ^ 2 ≤ _
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_le_runningSupDelay (Z := fun r ω' ↦ (Z n r ω').ofLp j)
          ((PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp (hcont n)) hu) 2
    have hsq_le : ‖Y (n + 1) u ω - Y n u ω‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ n) ^ 2 := by
      have hpow : ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 4 : ℝ) ^ n := by
        rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
      linarith
    rw [← abs_of_nonneg (norm_nonneg _),
      ← abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)]
    exact sq_le_sq.mp hsq_le
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ d := fun t ω ↦ limUnder atTop (fun n ↦ Y n t ω)
  have hX_pred : IsStronglyPredictable ℱ X := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact MeasureTheory.StronglyMeasurable.limUnder fun n ↦ (hY_props n).1
  have hX_ad : Adapted ℱ X := fun t ↦ (hX_pred.stronglyAdapted t).measurable
  have hX_unif : ∀ᵐ ω ∂P, ∀ N : ℕ,
      TendstoUniformlyOn (fun n t ↦ Y n t ω) (fun t ↦ X t ω) atTop (Set.Iic (N : ℝ≥0)) := by
    filter_upwards [ae_all_iff.mpr hbc] with ω hbcω N
    have hs := tendstoUniformlyOn_tsum_nat_eventually
      (f := fun n t ↦ Y (n + 1) t ω - Y n t ω) (s := Set.Iic (N : ℝ≥0))
      (summable_geometric_of_lt_one (by positivity) (by norm_num)) (hbcω N)
    have hconst : TendstoUniformlyOn (fun (_ : ℕ) t ↦ Y 0 t ω)
        (fun t ↦ Y 0 t ω) atTop (Set.Iic (N : ℝ≥0)) :=
      fun _ hV ↦ .of_forall fun _ _ _ ↦ refl_mem_uniformity hV
    have ht : TendstoUniformlyOn (fun n t ↦ Y n t ω)
        (fun t ↦ (∑' n, (Y (n + 1) t ω - Y n t ω)) + Y 0 t ω)
        atTop (Set.Iic (N : ℝ≥0)) := by
      have htel (n : ℕ) (t : ℝ≥0) :
          ∑ k ∈ Finset.range n, (Y (k + 1) t ω - Y k t ω) = Y n t ω - Y 0 t ω :=
        Finset.sum_range_sub (fun k ↦ Y k t ω) n
      simpa only [Pi.add_def, htel, sub_add_cancel] using hs.add hconst
    exact ht.congr_right fun t ht' ↦ (ht.tendsto_at ht').limUnder_eq.symm
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := by
    filter_upwards [hX_unif, ae_all_iff.mpr fun n ↦ (hY_props n).2.1] with ω hunif hcY
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt t
    exact ((hunif N).continuousOn (.of_forall fun n ↦ (hcY n).continuousOn) t
      hN.le).continuousAt (Iic_mem_nhds hN)
  have hX_zero : ∀ᵐ ω ∂P, X 0 ω = ξ ω (clampDelayTime τ 0) := by
    have hY0_ae (n : ℕ) (j : d) :
        indepMultiIto hB (fun k s ω' ↦
          (σ (predictableLeftSample (Y n) s ω')
            (delayPredictableSample τf ξ (Y n) s ω') k).ofLp j) 0 =ᵐ[P] 0 :=
      hB.indepMultiIto_zero_time_ae_eq hcB fun k ↦ (hY_props n).2.2.2 k j
    filter_upwards [hX_unif,
      ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun j ↦ hY0_ae n j] with ω hunif hI0
    have hY0 (n : ℕ) : Y n 0 ω = ξ ω (clampDelayTime τ 0) := by
      cases n with
      | zero => rfl
      | succ n =>
          ext j
          have h0 : indepMultiIto hB (fun k s ω' ↦
              (σ (predictableLeftSample (Y n) s ω')
                (delayPredictableSample τf ξ (Y n) s ω') k).ofLp j) 0 ω = 0 := hI0 n j
          rw [show (Y (n + 1) 0 ω).ofLp j = _ from picardDelayIter_succ_apply hB τf ξ b σ n 0 ω j,
            h0, Set.Ioc_self, setIntegral_empty, add_zero, add_zero]
    exact tendsto_nhds_unique ((hunif 0).tendsto_at (Set.mem_Iic.mpr (by simp)))
      (tendsto_const_nhds.congr fun n ↦ (hY0 n).symm)
  have hlip := hcoeff.isMultiLipschitzDelaySDECoeff
  have hX_bi := delay_coeff_brownianIntegrable_of_bound (P := P) hτf_meas hτf_nonneg
    hξ_meas hcoeff hX_ad
  have hb_int (j : d) (T : ℝ≥0) : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦
      (b (X s ω) (extendedDelayPath (ξ ω) (fun r ↦ X r ω) ((s : ℝ) - τf s))).ofLp j)
      (Set.Iic T) nnvolume :=
    hX_cont.mono fun ω hcX ↦ integrableOn_delay_comp (F := fun x y ↦ (b x y).ofLp j)
      hτf_meas hτf_nonneg (ξ ω) hcX
      ((PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp hlip.continuous_drift) T
  have heq_all (j : d) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (X t ω).ofLp j = (ξ ω (clampDelayTime τ 0)).ofLp j +
        multiLocalItoIntegral hB (fun k s ω' ↦
          (σ (predictableLeftSample X s ω') (delayPredictableSample τf ξ X s ω') k).ofLp j) t ω +
        ∫ s in Set.Iic t,
          (b (X s ω) (extendedDelayPath (ξ ω) (fun r ↦ X r ω) ((s : ℝ) - τf s))).ofLp j
            ∂nnvolume := by
    let σX : κ → ℝ≥0 → Ω → ℝ := fun k s ω' ↦
      (σ (predictableLeftSample X s ω') (delayPredictableSample τf ξ X s ω') k).ofLp j
    let RHS : ℝ≥0 → Ω → ℝ := fun t ω ↦
      (ξ ω (clampDelayTime τ 0)).ofLp j + multiLocalItoIntegral hB σX t ω +
        ∫ s in Set.Iic t,
          (b (X s ω) (extendedDelayPath (ξ ω) (fun r ↦ X r ω) ((s : ℝ) - τf s))).ofLp j
            ∂nnvolume
    have hLHS_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ (X t ω).ofLp j) :=
      hX_cont.mono fun _ hc ↦ (PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp hc
    have hRHS_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ RHS t ω) := by
      filter_upwards [hX_cont, hB.ae_continuous_multiLocalItoIntegral hcB
        fun k ↦ (hX_bi.2 k j).locallyBrownianIntegrable] with ω hcX hcM
      have hint_all (T : ℝ≥0) : IntegrableOn (fun s ↦
          (b (X s ω) (extendedDelayPath (ξ ω) (fun r ↦ X r ω) ((s : ℝ) - τf s))).ofLp j)
          (Set.Ioc 0 T) nnvolume :=
        (integrableOn_delay_comp (F := fun x y ↦ (b x y).ofLp j)
          hτf_meas hτf_nonneg (ξ ω) hcX
          ((PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp hlip.continuous_drift) T).mono_set
          Set.Ioc_subset_Iic_self
      have hcI : Continuous (fun t ↦ ∫ s in Set.Iic t,
          (b (X s ω) (extendedDelayPath (ξ ω) (fun r ↦ X r ω) ((s : ℝ) - τf s))).ofLp j
            ∂nnvolume) := by
        simp_rw [integral_Iic_eq_Ioc_delay]
        exact continuous_integral_Ioc_of_forall_integrable hint_all
      exact (continuous_const.add hcM).add hcI
    refine (indist_iff_forall_ae_eq hLHS_cont hRHS_cont).mpr fun t ↦ ?_
    let σ_n (n : ℕ) (k : κ) (s : ℝ≥0) (ω' : Ω) : ℝ :=
      (σ (predictableLeftSample (Y n) s ω')
        (delayPredictableSample τf ξ (Y n) s ω') k).ofLp j
    let I_n (n : ℕ) (ω : Ω) : ℝ := indepMultiIto hB (σ_n n) t ω
    let I_X (ω : Ω) : ℝ := indepMultiIto hB σX t ω
    have hY_cont (n : ℕ) : ∀ᵐ ω ∂P, Continuous (fun u ↦ Y n u ω) := (hY_props n).2.1
    have hY_bi_b (n : ℕ) : BrownianIntegrable ℱ P (fun s ω ↦
        (b (predictableLeftSample (Y n) s ω)
          (delayPredictableSample τf ξ (Y n) s ω)).ofLp j) :=
      (hY_props n).2.2.1 j
    have hY_bi_σ (n : ℕ) (k : κ) : BrownianIntegrable ℱ P (σ_n n k) :=
      (hY_props n).2.2.2 k j
    have hsq_tend : Tendsto (fun n ↦ ∫ ω, (I_n n ω - I_X ω) ^ 2 ∂P) atTop (𝓝 0) := by
      have htm : timeMeasure t = nnvolume.restrict (Set.Ioc 0 t) := by
        rw [timeMeasure_def, nnvolume_def]
      have heq_int (n : ℕ) : ∫ ω, (I_n n ω - I_X ω) ^ 2 ∂P =
          ∑ k : κ, ∫ p, (σ_n n k p.1 p.2 - σX k p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
        have hsub : indepMultiIto hB (fun k ↦ σ_n n k - σX k) t =ᵐ[P]
            indepMultiIto hB (σ_n n) t - indepMultiIto hB σX t :=
          (hB.indepMultiIto_sub_indist_delay hcB (hY_bi_σ n) (fun k ↦ hX_bi.2 k j)).ae_eq_eval t
        have hcon : (fun ω ↦ (I_n n ω - I_X ω) ^ 2) =ᵐ[P]
            fun ω ↦ (indepMultiIto hB (fun k ↦ σ_n n k - σX k) t ω) ^ 2 :=
          hsub.mono fun ω hω ↦ by dsimp only [I_n, I_X]; rw [hω]; rfl
        rw [integral_congr_ae hcon,
          hB.integral_sq_indepMultiIto hcB (fun k ↦ (hY_bi_σ n k).sub (hX_bi.2 k j)) t]
        simp_rw [multiItoQuadVar_apply, itoQuadVar_apply, Pi.sub_apply]
        have hk_sq (k : κ) : Integrable (fun p : ℝ≥0 × Ω ↦
            (σ_n n k p.1 p.2 - σX k p.1 p.2) ^ 2) ((timeMeasure t).prod P) :=
          ((hY_bi_σ n k).sub (hX_bi.2 k j)).memLp_timeMeasure t |>.integrable_sq
        have hk_int (k : κ) : Integrable (fun ω ↦
            ∫ s in Set.Ioc 0 t, (σ_n n k s ω - σX k s ω) ^ 2 ∂nnvolume) P := by
          have hir := (hk_sq k).integral_prod_right
          rwa [htm] at hir
        rw [integral_finsetSum Finset.univ fun k _ ↦ hk_int k]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        calc ∫ ω, ∫ s in Set.Ioc 0 t, (σ_n n k s ω - σX k s ω) ^ 2 ∂nnvolume ∂P
            = ∫ ω, ∫ s, (σ_n n k s ω - σX k s ω) ^ 2 ∂(timeMeasure t) ∂P := by
                simp_rw [htm]
          _ = ∫ p, (σ_n n k p.1 p.2 - σX k p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) :=
                (integral_prod_symm _ (hk_sq k)).symm
      simp_rw [heq_int]
      have hk_lim (k : κ) : Tendsto (fun n ↦
          ∫ p, (σ_n n k p.1 p.2 - σX k p.1 p.2) ^ 2 ∂((timeMeasure t).prod P)) atTop (𝓝 0) := by
        rw [← integral_zero (μ := (timeMeasure t).prod P) (ℝ≥0 × Ω) ℝ]
        have ⟨_, hM_nn, _, _, _, hbd_σ⟩ := isMultiLipschitzBoundDelaySDECoeff_iff.mp hcoeff
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * M) ^ 2)
          (fun n ↦ (((hY_bi_σ n k).sub (hX_bi.2 k j)).memLp_timeMeasure
            t).integrable_sq.aestronglyMeasurable)
          (integrable_const _) (fun n ↦ .of_forall fun p ↦ ?_) ?_
        · have hb_col (U : ℝ≥0 → Ω → EuclideanSpace ℝ d) :
              ‖σ (predictableLeftSample U p.1 p.2)
                (delayPredictableSample τf ξ U p.1 p.2) k‖ ≤ M := by
            have hk2 : ‖σ (predictableLeftSample U p.1 p.2)
                  (delayPredictableSample τf ξ U p.1 p.2) k‖ ^ 2 ≤ M ^ 2 :=
              (Finset.single_le_sum (f := fun k' ↦ ‖σ (predictableLeftSample U p.1 p.2)
                (delayPredictableSample τf ξ U p.1 p.2) k'‖ ^ 2)
                (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans (hbd_σ _ _)
            rw [← abs_of_nonneg (norm_nonneg _), ← abs_of_nonneg hM_nn]
            exact sq_le_sq.mp hk2
          have h1 : |σ_n n k p.1 p.2| ≤ M := (PiLp.norm_apply_le _ j).trans (hb_col (Y n))
          have h2 : |σX k p.1 p.2| ≤ M := (PiLp.norm_apply_le _ j).trans (hb_col X)
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (by linarith [abs_sub (σ_n n k p.1 p.2) (σX k p.1 p.2)]) 2
        · filter_upwards [Measure.quasiMeasurePreserving_snd.ae
            ((ae_all_iff.mpr hY_cont).and (hX_cont.and hX_unif))]
            with ⟨s, ω⟩ ⟨hcY, hcX, hunif⟩
          obtain ⟨Ns, hNs⟩ := exists_nat_ge s
          have htend_s : Tendsto (fun n ↦ Y n s ω) atTop (𝓝 (X s ω)) :=
            (hunif Ns).tendsto_at hNs
          have ht_left : Tendsto (fun n ↦ predictableLeftSample (Y n) s ω) atTop
              (𝓝 (predictableLeftSample X s ω)) := by
            have heq_n (n : ℕ) : predictableLeftSample (Y n) s ω = Y n s ω :=
              predictableLeftSample_eq_of_continuous (hcY n) s
            simp_rw [heq_n, predictableLeftSample_eq_of_continuous hcX s]
            exact htend_s
          have ht_del : Tendsto (fun n ↦ delayPredictableSample τf ξ (Y n) s ω) atTop
              (𝓝 (delayPredictableSample τf ξ X s ω)) := by
            by_cases hs : (s : ℝ) - τf s ≤ 0
            · simp only [delayPredictableSample_apply, hs, ↓reduceIte]
              exact tendsto_const_nhds
            · simp only [delayPredictableSample_apply, hs, ↓reduceIte]
              have heq_n (n : ℕ) :
                  predictableLeftSample (Y n) (((s : ℝ) - τf s).toNNReal) ω =
                    Y n (((s : ℝ) - τf s).toNNReal) ω :=
                predictableLeftSample_eq_of_continuous (hcY n) _
              simp_rw [heq_n, predictableLeftSample_eq_of_continuous hcX _]
              obtain ⟨Nr, hNr⟩ := exists_nat_ge ((s : ℝ) - τf s).toNNReal
              exact (hunif Nr).tendsto_at hNr
          have hcont_σ : Continuous (fun q : EuclideanSpace ℝ d × EuclideanSpace ℝ d ↦
              (σ q.1 q.2 k).ofLp j) :=
            (PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp (hlip.continuous_diffusion k)
          have hpt := (hcont_σ.continuousAt (x := (predictableLeftSample X s ω,
            delayPredictableSample τf ξ X s ω))).tendsto.comp (ht_left.prodMk_nhds ht_del)
          dsimp only [σ_n, σX]
          simpa only [Function.comp_apply, sub_self, zero_pow two_ne_zero] using
            ((hpt.sub_const ((σ (predictableLeftSample X s ω)
              (delayPredictableSample τf ξ X s ω) k).ofLp j)).pow 2)
      have hsum_lim : ∀ S : Finset κ, Tendsto (fun n ↦
          ∑ k ∈ S, ∫ p, (σ_n n k p.1 p.2 - σX k p.1 p.2) ^ 2 ∂((timeMeasure t).prod P))
          atTop (𝓝 0) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
        | insert a S ha ih =>
          simp_rw [Finset.sum_insert ha]
          simpa only [zero_add] using (hk_lim a).add ih
      exact hsum_lim Finset.univ
    have htm : TendstoInMeasure P I_n atTop I_X :=
      tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
        (tendsto_eLpNorm_two_zero_of_tendsto_integral_sq
          (fun n ↦ (hB.memLp_indepMultiIto hcB (hY_bi_σ n) t).sub
            (hB.memLp_indepMultiIto hcB (fun k ↦ hX_bi.2 k j) t)) hsq_tend)
    obtain ⟨φ, hφ, hI_subseq⟩ := htm.exists_seq_tendsto_ae
    filter_upwards [ae_all_iff.mpr hY_cont, hX_cont, hX_unif, hI_subseq,
      (hB.multiLocalItoIntegral_eq_indepMultiIto_indist hcB fun k ↦ hX_bi.2 k j).ae_eq_eval t]
      with ω hcY hcX hunif hI_lim hloc_eq
    obtain ⟨Nt, hNt⟩ := exists_nat_gt t
    have hdrift_lim : Tendsto (fun n ↦ ∫ s in Set.Ioc 0 t,
        (b (predictableLeftSample (Y n) s ω) (delayPredictableSample τf ξ (Y n) s ω)).ofLp j
          ∂nnvolume) atTop
        (𝓝 (∫ s in Set.Iic t,
          (b (X s ω) (extendedDelayPath (ξ ω) (fun r ↦ X r ω) ((s : ℝ) - τf s))).ofLp j
            ∂nnvolume)) := by
      rw [integral_Iic_eq_Ioc_delay]
      have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 t)) :=
        ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
      have hbd_b := (isMultiLipschitzBoundDelaySDECoeff_iff.mp hcoeff).2.2.2.2.1
      let F_n (n : ℕ) (s : ℝ≥0) : ℝ :=
        (b (predictableLeftSample (Y n) s ω) (delayPredictableSample τf ξ (Y n) s ω)).ofLp j
      let f_lim (s : ℝ≥0) : ℝ :=
        (b (X s ω) (extendedDelayPath (ξ ω) (fun r ↦ X r ω) ((s : ℝ) - τf s))).ofLp j
      refine tendsto_integral_of_dominated_convergence (F := F_n) (f := f_lim)
        (fun _ ↦ M) (fun n ↦ ?_) (integrable_const M) (fun n ↦ .of_forall fun s ↦ ?_) ?_
      · exact (((hY_bi_b n).isStronglyPredictable.mono
          ℱ.predictable_le_prod).measurable.comp (measurable_id.prodMk measurable_const))
          |>.aestronglyMeasurable
      · rw [Real.norm_eq_abs]
        exact (PiLp.norm_apply_le _ j).trans (hbd_b _ _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hcont_b : Continuous (fun q : EuclideanSpace ℝ d × EuclideanSpace ℝ d ↦
            (b q.1 q.2).ofLp j) :=
          (PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp hlip.continuous_drift
        have ht_left : Tendsto (fun n ↦ predictableLeftSample (Y n) s ω) atTop (𝓝 (X s ω)) := by
          have heq_n (n : ℕ) : predictableLeftSample (Y n) s ω = Y n s ω :=
            predictableLeftSample_eq_of_continuous (hcY n) s
          simp_rw [heq_n]
          exact (hunif Nt).tendsto_at (hs.2.trans hNt.le)
        have ht_del : Tendsto (fun n ↦ delayPredictableSample τf ξ (Y n) s ω) atTop
            (𝓝 (extendedDelayPath (ξ ω) (fun r ↦ X r ω) ((s : ℝ) - τf s))) := by
          rw [← delayPredictableSample_eq_of_continuous hcX s]
          by_cases hs0 : (s : ℝ) - τf s ≤ 0
          · simp only [delayPredictableSample_apply, hs0, ↓reduceIte]; exact tendsto_const_nhds
          · simp only [delayPredictableSample_apply, hs0, ↓reduceIte]
            have heq_n (n : ℕ) :
                predictableLeftSample (Y n) (((s : ℝ) - τf s).toNNReal) ω =
                  Y n (((s : ℝ) - τf s).toNNReal) ω :=
              predictableLeftSample_eq_of_continuous (hcY n) _
            simp_rw [heq_n, predictableLeftSample_eq_of_continuous hcX _]
            have hs_le : (s : ℝ) ≤ t := NNReal.coe_le_coe.mpr hs.2
            have hrNt : ((s : ℝ) - τf s).toNNReal ≤ (Nt : ℝ≥0) :=
              (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hτf_nonneg s, hs_le])).trans hNt.le
            exact (hunif Nt).tendsto_at hrNt
        exact (hcont_b.continuousAt (x := (X s ω,
          extendedDelayPath (ξ ω) (fun r ↦ X r ω) ((s : ℝ) - τf s)))).tendsto.comp
          (ht_left.prodMk_nhds ht_del)
    have hLHS_lim : Tendsto (fun m ↦ (Y (φ m + 1) t ω).ofLp j) atTop (𝓝 ((X t ω).ofLp j)) :=
      ((PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).continuousAt (x := X t ω)).tendsto.comp
        (((hunif Nt).tendsto_at hNt.le).comp
          ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop))
    have hRHS_lim : Tendsto (fun m ↦ (Y (φ m + 1) t ω).ofLp j) atTop (𝓝 (RHS t ω)) := by
      have heq_m (m : ℕ) : (Y (φ m + 1) t ω).ofLp j =
          (ξ ω (clampDelayTime τ 0)).ofLp j + I_n (φ m) ω +
            ∫ s in Set.Ioc 0 t, (b (predictableLeftSample (Y (φ m)) s ω)
              (delayPredictableSample τf ξ (Y (φ m)) s ω)).ofLp j ∂nnvolume := by
        dsimp only [Y, I_n, σ_n]
        rw [picardDelayIter_succ_apply]
        ring
      simp_rw [heq_m]
      have hloc_eq' : multiLocalItoIntegral hB σX t ω = I_X ω := hloc_eq
      rw [show RHS t ω = (ξ ω (clampDelayTime τ 0)).ofLp j + I_X ω +
          ∫ s in Set.Iic t, (b (X s ω)
            (extendedDelayPath (ξ ω) (fun r ↦ X r ω) ((s : ℝ) - τf s))).ofLp j ∂nnvolume by
        dsimp only [RHS]; rw [hloc_eq']]
      exact (tendsto_const_nhds.add hI_lim).add (hdrift_lim.comp hφ.tendsto_atTop)
    exact tendsto_nhds_unique hLHS_lim hRHS_lim
  exact ⟨X, hX_pred, isMultiBrownianDelaySDESolution_iff.mpr ⟨hX_ad, hX_cont, hX_zero,
    fun k j ↦ (hX_bi.2 k j).locallyBrownianIntegrable, hb_int, heq_all⟩⟩

end LipschitzDelayExistence

end ProbabilityTheory

end
end
