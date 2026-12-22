module

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import PaperLib.Probability.FunctionalLimit.Donsker
public import TauCeti.Probability.Distributions.FoldedNormal.Basic
public import TauCeti.Probability.Distributions.InverseGaussian.Basic
public import TauCeti.Probability.Distributions.Levy.Basic

import TauCeti.Probability.Distributions.FoldedNormal.Moments
import TauCeti.Probability.Distributions.InverseGaussian.Moments
import TauCeti.Probability.Distributions.Levy.Cdf
import TauCeti.Probability.Distributions.Levy.Transforms
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Lévy and Inverse Gaussian Hitting Laws and Bachelier's Reflection Law

This module derives the exact first-passage and running-maximum laws of real Brownian motion and
positively drifted Brownian motion from the general drifted exponential stopping Laplace transform:

1. **Lévy first-passage law and Désiré André reflection**: at drift `μ = 0`, the finite-part
   first-passage time `τ^W_a` (`a > 0`) has law `levyMeasure 0 (a^2)` and satisfies
   `P {τ^W_a ≤ T} = P {a ≤ |W T|} = 2 * P {a ≤ W T}`.
2. **Inverse Gaussian hitting law under positive drift**: for `μ > 0` and `a > 0`, the finite-part
   first-passage time `τ^μ_a` has law `inverseGaussianMeasure (a / μ) (a^2)`, with mean `a / μ`
   and variance `a / μ^3`.
3. **Bachelier's reflection law and half-normal running maximum**: for `T > 0`,
   `P {a ≤ processRunningMax W T} = P {a ≤ |W T|} = 2 * P {a ≤ W T}` (`a ≥ 0`), so
   `processRunningMax W T` has law `foldedNormalMeasure 0 √T` and expectation `√(2 * T / π)`.
4. **Domain-authentic witness**: `exists_gluedWiener_reflection_hitting_witness` simultaneously
   realizes all drift regimes (`μ = 0, 1, -1`) and running-maximum expectation on
   `stdWienerInfinitePi`.

## Main declarations

* `TauCeti.Probability.IsFilteredPreBrownianReal.hasLaw_levelPassageTime_levyMeasure`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.measure_levelPassageTime_le_eq_abs`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.measure_levelPassageTime_le_eq_two_mul`.
* `IsFilteredPreBrownianReal.hasLaw_levelPassageTime_driftedBrownian_inverseGaussianMeasure`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.integral_levelPassageTime_driftedBrownian`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.variance_levelPassageTime_driftedBrownian`.
* `TauCeti.Probability.IsFilteredPreBrownianReal.measure_le_processRunningMax_eq_abs`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.measure_le_processRunningMax_eq_two_mul`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.hasLaw_processRunningMax_foldedNormalMeasure`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.integral_processRunningMax`.
* `ProbabilityTheory.exists_gluedWiener_reflection_hitting_witness`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section HittingAndReflection

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma hasLaw_of_laplace_nnreal {Y : Ω → ℝ≥0} [IsProbabilityMeasure P] (hY : Measurable Y)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hsupp : ∀ᵐ x ∂ν, 0 ≤ x)
    (hlap : ∀ lam : ℝ, 0 ≤ lam → ∫ ω, exp (-lam * (Y ω : ℝ)) ∂P = mgf id ν (-lam)) :
    HasLaw (fun ω ↦ (Y ω : ℝ)) ν P := by
  let ν₀ : Measure ℝ≥0 := ν.map Real.toNNReal
  have hmap_ν₀ : ν₀.map (fun x : ℝ≥0 ↦ (x : ℝ)) = ν := by
    dsimp [ν₀]
    rw [Measure.map_map NNReal.continuous_coe.measurable measurable_real_toNNReal]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [hsupp] with x hx
    simp [hx]
  have heq_nnreal : P.map Y = ν₀ := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun lam hlam ↦ ?_
    rw [integral_map hY.aemeasurable (by fun_prop), hlap lam hlam, ← hmap_ν₀, mgf,
      integral_map NNReal.continuous_coe.measurable.aemeasurable (by fun_prop)]
    simp [id_eq]
  refine ⟨(NNReal.continuous_coe.measurable.comp hY).aemeasurable, ?_⟩
  have hcomp : (fun ω ↦ (Y ω : ℝ)) = (fun x : ℝ≥0 ↦ (x : ℝ)) ∘ Y := rfl
  rw [hcomp, ← Measure.map_map NNReal.continuous_coe.measurable hY, heq_nnreal, hmap_ν₀]

private lemma gaussianReal_abs_Ici_eq_two_mul {T : ℝ≥0} (hT : T ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 T) {x : ℝ | a ≤ |x|} = 2 * (gaussianReal 0 T) (Ici a) := by
  have := nullSingletonClass_gaussianReal (μ := 0) hT
  have hneg : (gaussianReal 0 T).neg = gaussianReal 0 T := by
    rw [Measure.neg_def]
    simpa only [neg_zero] using gaussianReal_map_neg (μ := 0) (v := T)
  calc (gaussianReal 0 T) {x : ℝ | a ≤ |x|}
      = (gaussianReal 0 T).map (|·|) (Ici a) :=
        (Measure.map_apply continuous_abs.measurable measurableSet_Ici).symm
    _ = (gaussianReal 0 T).restrict (Ici 0) (Ici a) +
          (gaussianReal 0 T).restrict (Ici 0) (Ici a) := by
        rw [Measure.map_abs_eq_restrict_add_restrict, hneg,
          Measure.restrict_congr_set Ioi_ae_eq_Ici, add_apply]
    _ = 2 * (gaussianReal 0 T) (Ici a) := by
        rw [Measure.restrict_apply measurableSet_Ici, inter_eq_left.mpr (Ici_subset_Ici.mpr ha),
          two_mul]

private lemma levyMeasure_Iic_eq_gaussianReal_abs {a : ℝ} (ha : 0 < a) {T : ℝ≥0} (hT : 0 < T) :
    levyMeasure 0 (a ^ 2) (Iic (T : ℝ)) = (gaussianReal 0 T) {x : ℝ | a ≤ |x|} := by
  let _ := isProbabilityMeasure_levyMeasure (pow_pos ha 2) 0
  have := nullSingletonClass_gaussianReal (μ := 0) hT.ne'
  rw [gaussianReal_abs_Ici_eq_two_mul hT.ne' ha.le,
    ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  change (levyMeasure 0 (a ^ 2)).real (Iic (T : ℝ)) = 2 * (gaussianReal 0 T).real (Ici a)
  rw [← cdf_eq_real, cdf_levyMeasure_eq (pow_pos ha 2) 0 (T : ℝ),
    ite_eq_right (not_le.mpr (NNReal.coe_pos.mpr hT)), sub_zero, sqrt_div (sq_nonneg a),
    sqrt_sq ha.le, measureReal_congr Ioi_ae_eq_Ici.symm, measureReal_Ioi_gaussianReal 0 hT.ne' a,
    sub_zero, mul_div_cancel₀ _ two_ne_zero]

private lemma ae_levelPassageTime_lt_top (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ ω ∂P, levelPassageTime W a ω < ⊤ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hτ_meas : Measurable (levelPassageTime W a) :=
    measurable_levelPassageTime (fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl) hcont a
  exact (mem_ae_iff_prob_eq_one (measurableSet_lt hτ_meas measurable_const)).mpr <| by
    simpa [driftedBrownian_zero_one] using
      hW.prob_levelPassageTime_driftedBrownian_lt_top hcont h0 (le_rfl : (0 : ℝ) ≤ 0) ha

/-- **Lévy first-passage law for driftless Brownian motion**: for `0 < a`, the finite-part
evaluation `ω ↦ (((levelPassageTime W a ω).untopD 0 : ℝ≥0) : ℝ)` has law `levyMeasure 0 (a ^ 2)`. -/
theorem hasLaw_levelPassageTime_levyMeasure (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0) {a : ℝ} (ha : 0 < a) :
    HasLaw (fun ω ↦ (((levelPassageTime W a ω).untopD 0 : ℝ≥0) : ℝ))
      (levyMeasure 0 (a ^ 2)) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let _ := isProbabilityMeasure_levyMeasure (pow_pos ha 2) 0
  have hτ_meas : Measurable (levelPassageTime W a) :=
    measurable_levelPassageTime (fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl) hcont a
  have hae_fin := ae_levelPassageTime_lt_top hW hcont h0 ha
  refine hasLaw_of_laplace_nnreal (Y := fun ω ↦ (levelPassageTime W a ω).untopD 0)
    (hτ_meas.untopD 0)
    ((ae_lt_levyMeasure 0 (a ^ 2)).mono fun _ hx ↦ hx.le) fun lam hlam ↦ ?_
  have hlap := hW.integral_indicator_exp_neg_mul_levelPassageTime_driftedBrownian
    hcont h0 0 ha hlam
  simp only [driftedBrownian_zero_one] at hlap
  have hcongr : (fun ω ↦ exp (-lam * (((levelPassageTime W a ω).untopD 0 : ℝ≥0) : ℝ))) =ᵐ[P]
      {ω' | levelPassageTime W a ω' < ⊤}.indicator
        (fun ω' ↦ exp (-lam * (((levelPassageTime W a ω').untopD 0 : ℝ≥0) : ℝ))) :=
    hae_fin.mono fun ω (hω : _ ∈ {ω' | _ < ⊤}) ↦ (indicator_of_mem hω _).symm
  rw [integral_congr_ae hcongr, hlap, mgf_id_levyMeasure (pow_pos ha 2) 0 (neg_nonpos.mpr hlam)]
  congr 1
  have hrad : -2 * a ^ 2 * (-lam) = a ^ 2 * (2 * lam) := by ring
  rw [zero_mul, zero_sub, zero_pow two_ne_zero, zero_add, zero_sub, hrad,
    sqrt_mul (sq_nonneg a), sqrt_sq ha.le]
  ring

/-- **First-passage distribution identity via absolute terminal value**: for `0 < a` and `0 < T`,
`P {τ^W_a ≤ T} = P {a ≤ |W T|}`. -/
theorem measure_levelPassageTime_le_eq_abs (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {a : ℝ} (ha : 0 < a) {T : ℝ≥0} (hT : 0 < T) :
    P {ω | levelPassageTime W a ω ≤ T} = P {ω | a ≤ |W T ω|} := by
  have hlaw_τ := hW.hasLaw_levelPassageTime_levyMeasure hcont h0 ha
  let Y : Ω → ℝ := fun ω ↦ (((levelPassageTime W a ω).untopD 0 : ℝ≥0) : ℝ)
  have hset_ae : {ω | levelPassageTime W a ω ≤ T} =ᵐ[P] {ω | Y ω ≤ (T : ℝ)} := by
    filter_upwards [ae_levelPassageTime_lt_top hW hcont h0 ha] with ω hω
    dsimp [Y]
    cases hval : levelPassageTime W a ω with
    | top => exact False.elim (hω.ne hval)
    | coe u =>
      rw [WithTop.untopD_coe]
      exact WithTop.coe_le_coe.trans NNReal.coe_le_coe.symm
  rw [measure_congr hset_ae, hlaw_τ.measure_eq measurableSet_Iic,
    show {x : ℝ | x ≤ (T : ℝ)} = Iic (T : ℝ) from rfl,
    levyMeasure_Iic_eq_gaussianReal_abs ha hT,
    (hW.hasLaw_eval T).measure_eq (measurableSet_le measurable_const continuous_abs.measurable)]

/-- **Désiré André reflection formula for first-passage time**: for `0 < a` and `0 < T`,
`P {τ^W_a ≤ T} = 2 * P {a ≤ W T}`. -/
theorem measure_levelPassageTime_le_eq_two_mul (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {a : ℝ} (ha : 0 < a) {T : ℝ≥0} (hT : 0 < T) :
    P {ω | levelPassageTime W a ω ≤ T} = 2 * P {ω | a ≤ W T ω} := by
  rw [hW.measure_levelPassageTime_le_eq_abs hcont h0 ha hT,
    (hW.hasLaw_eval T).measure_eq (measurableSet_le measurable_const continuous_abs.measurable),
    (hW.hasLaw_eval T).measure_eq measurableSet_Ici]
  exact gaussianReal_abs_Ici_eq_two_mul hT.ne' ha.le

/-- **Inverse Gaussian first-passage law for positively drifted Brownian motion**: for `0 < μ` and
`0 < a`, the finite-part evaluation of `levelPassageTime (driftedBrownian μ 1 W) a` has law
`inverseGaussianMeasure (a / μ) (a ^ 2)`. -/
theorem hasLaw_levelPassageTime_driftedBrownian_inverseGaussianMeasure
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {μ : ℝ} (hμ : 0 < μ) {a : ℝ} (ha : 0 < a) :
    HasLaw
      (fun ω ↦ (((levelPassageTime (driftedBrownian μ 1 W) a ω).untopD 0 : ℝ≥0) : ℝ))
      (inverseGaussianMeasure (a / μ) (a ^ 2)) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hmean_pos : 0 < a / μ := div_pos ha hμ
  have hshape_pos : 0 < a ^ 2 := pow_pos ha 2
  let _ := isProbabilityMeasure_inverseGaussianMeasure hmean_pos hshape_pos
  let τ := levelPassageTime (driftedBrownian μ 1 W) a
  have hτ_meas : Measurable τ :=
    measurable_levelPassageTime (fun t ↦ measurable_driftedBrownian μ 1
      (fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl) t)
      (fun ω ↦ continuous_driftedBrownian μ 1 (hcont ω)) a
  have hae_fin : ∀ᵐ ω ∂P, τ ω < ⊤ :=
    (mem_ae_iff_prob_eq_one (measurableSet_lt hτ_meas measurable_const)).mpr
      (hW.prob_levelPassageTime_driftedBrownian_lt_top hcont h0 hμ.le ha)
  refine hasLaw_of_laplace_nnreal (Y := fun ω ↦ (τ ω).untopD 0) (hτ_meas.untopD 0)
    ((ae_pos_inverseGaussianMeasure (a / μ) (a ^ 2)).mono fun _ hx ↦ hx.le) fun lam hlam ↦ ?_
  have hlap := hW.integral_indicator_exp_neg_mul_levelPassageTime_driftedBrownian
    hcont h0 μ ha hlam
  have hcongr : (fun ω ↦ exp (-lam * (((τ ω).untopD 0 : ℝ≥0) : ℝ))) =ᵐ[P]
      {ω' | τ ω' < ⊤}.indicator (fun ω' ↦ exp (-lam * (((τ ω').untopD 0 : ℝ≥0) : ℝ))) :=
    hae_fin.mono fun ω (hω : _ ∈ {ω' | _ < ⊤}) ↦ (indicator_of_mem hω _).symm
  have ht_le : -lam ≤ a ^ 2 / (2 * (a / μ) ^ 2) := (neg_nonpos.mpr hlam).trans (by positivity)
  rw [integral_congr_ae hcongr, hlap,
    mgf_id_inverseGaussianMeasure hmean_pos hshape_pos ht_le]
  congr 1
  have hrad_eq : 1 - 2 * (a / μ) ^ 2 * (-lam) / a ^ 2 = (μ ^ 2 + 2 * lam) / μ ^ 2 := by
    field_simp [ha.ne', hμ.ne']; ring
  rw [hrad_eq, sqrt_div (by positivity), sqrt_sq hμ.le]
  field_simp [ha.ne', hμ.ne']

/-- **Expected first-passage time under positive drift**: for `0 < μ` and `0 < a`,
`E[τ^μ_a] = a / μ`. -/
theorem integral_levelPassageTime_driftedBrownian
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {μ : ℝ} (hμ : 0 < μ) {a : ℝ} (ha : 0 < a) :
    ∫ ω, (((levelPassageTime (driftedBrownian μ 1 W) a ω).untopD 0 : ℝ≥0) : ℝ) ∂P = a / μ :=
  integral_of_hasLaw_inverseGaussianMeasure (div_pos ha hμ) (pow_pos ha 2)
    (hW.hasLaw_levelPassageTime_driftedBrownian_inverseGaussianMeasure hcont h0 hμ ha)

/-- **Variance of first-passage time under positive drift**: for `0 < μ` and `0 < a`,
`Var(τ^μ_a) = a / μ ^ 3`. -/
theorem variance_levelPassageTime_driftedBrownian
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {μ : ℝ} (hμ : 0 < μ) {a : ℝ} (ha : 0 < a) :
    variance (fun ω ↦ (((levelPassageTime (driftedBrownian μ 1 W) a ω).untopD 0 : ℝ≥0) : ℝ)) P =
      a / μ ^ 3 := by
  rw [variance_of_hasLaw_inverseGaussianMeasure (div_pos ha hμ) (pow_pos ha 2)
    (hW.hasLaw_levelPassageTime_driftedBrownian_inverseGaussianMeasure hcont h0 hμ ha)]
  field_simp [ha.ne', hμ.ne']

private lemma processRunningMax_nonneg_of_zero {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) (h0 : X 0 ω = 0) (T : ℝ≥0) :
    0 ≤ processRunningMax X T ω :=
  h0 ▸ le_processRunningMax_of_mem_Icc hcont ⟨le_rfl, T.val_nonneg⟩

/-- **Bachelier's reflection identity (absolute-value form)**: for `0 < T` and `0 ≤ a`,
`P {a ≤ processRunningMax W T} = P {a ≤ |W T|}`. -/
theorem measure_le_processRunningMax_eq_abs (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {T : ℝ≥0} (hT : 0 < T) {a : ℝ} (ha : 0 ≤ a) :
    P {ω | a ≤ processRunningMax W T ω} = P {ω | a ≤ |W T ω|} := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have h1 : {ω | 0 ≤ processRunningMax W T ω} = univ :=
      eq_univ_of_forall fun ω ↦ processRunningMax_nonneg_of_zero (hcont ω) (h0 ω) T
    have h2 : {ω | 0 ≤ |W T ω|} = univ :=
      eq_univ_of_forall fun ω ↦ mem_ofPred_eq.mpr (abs_nonneg _)
    rw [h1, h2]
  · have hdual : {ω | a ≤ processRunningMax W T ω} = {ω | levelPassageTime W a ω ≤ T} := by
      ext ω
      exact (levelPassageTime_le_iff_le_processRunningMax (hcont ω) T a).symm
    rw [hdual, hW.measure_levelPassageTime_le_eq_abs hcont h0 ha_pos hT]

/-- **Bachelier's reflection identity (one-sided tail form)**: for `0 < T` and `0 ≤ a`,
`P {a ≤ processRunningMax W T} = 2 * P {a ≤ W T}`. -/
theorem measure_le_processRunningMax_eq_two_mul (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {T : ℝ≥0} (hT : 0 < T) {a : ℝ} (ha : 0 ≤ a) :
    P {ω | a ≤ processRunningMax W T ω} = 2 * P {ω | a ≤ W T ω} := by
  rw [hW.measure_le_processRunningMax_eq_abs hcont h0 hT ha,
    (hW.hasLaw_eval T).measure_eq (measurableSet_le measurable_const continuous_abs.measurable),
    (hW.hasLaw_eval T).measure_eq measurableSet_Ici]
  exact gaussianReal_abs_Ici_eq_two_mul hT.ne' ha

/-- **Half-normal (folded normal) law of the Brownian running maximum**: for `0 < T`,
`processRunningMax W T` has law `foldedNormalMeasure 0 √T`. -/
theorem hasLaw_processRunningMax_foldedNormalMeasure (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0) {T : ℝ≥0} (hT : 0 < T) :
    HasLaw (processRunningMax W T) (foldedNormalMeasure 0 √(T : ℝ)) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hM_meas : Measurable (processRunningMax W T) :=
    measurable_processRunningMax (fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl) hcont T
  have hlaw_abs : HasLaw (fun ω ↦ |W T ω|) (foldedNormalMeasure 0 √(T : ℝ)) P :=
    (hW.hasLaw_eval T).abs_gaussianReal_foldedNormalMeasure hT.ne'
  refine ⟨hM_meas.aemeasurable, ?_⟩
  rw [← hlaw_abs.map_eq]
  refine Measure.ext_of_Ici _ _ fun a ↦ ?_
  rw [Measure.map_apply hM_meas measurableSet_Ici,
    Measure.map_apply_of_aemeasurable hlaw_abs.aemeasurable measurableSet_Ici]
  rcases le_or_gt 0 a with ha | ha
  · exact hW.measure_le_processRunningMax_eq_abs hcont h0 hT ha
  · have h1 : processRunningMax W T ⁻¹' Ici a = univ :=
      eq_univ_of_forall fun ω ↦ ha.le.trans (processRunningMax_nonneg_of_zero (hcont ω) (h0 ω) T)
    have h2 : (fun ω ↦ |W T ω|) ⁻¹' Ici a = univ :=
      eq_univ_of_forall fun ω ↦ ha.le.trans (abs_nonneg _)
    rw [h1, h2]

/-- **Expected Brownian running maximum**: for `0 < T`,
`∫ ω, processRunningMax W T ω ∂P = √(2 * T / π)`. -/
theorem integral_processRunningMax (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0) {T : ℝ≥0} (hT : 0 < T) :
    ∫ ω, processRunningMax W T ω ∂P = √(2 * (T : ℝ) / π) := by
  have hs : 0 < √(T : ℝ) := sqrt_pos.mpr (NNReal.coe_pos.mpr hT)
  rw [(hW.hasLaw_processRunningMax_foldedNormalMeasure hcont h0 hT).integral_foldedNormalMeasure hs]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    exp_zero, mul_one, zero_mul, add_zero]
  rw [← sqrt_mul T.coe_nonneg]
  congr 1
  ring

end HittingAndReflection

end TauCeti.Probability.IsFilteredPreBrownianReal

namespace ProbabilityTheory

section Witnesses

/-- **Domain-authentic non-vacuity and regime-separation witness for reflection and hitting laws**
on the nontrivial Wiener sequence space `ℕ → C(unitInterval, ℝ)` under `stdWienerInfinitePi`:
`gluedWienerProcess` exhibits `P(τ^0_1 < ⊤) = 1` with `levyMeasure 0 1` law, positive-drift
`inverseGaussianMeasure 1 1` hitting with unit mean, strictly defective negative-drift hitting
probability `exp (-2) < 1`, and half-normal running maximum with mean `√(2 / π)` on `[0, 1]`. -/
theorem exists_gluedWiener_reflection_hitting_witness :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      stdWienerInfinitePi {ω | levelPassageTime gluedWienerProcess 1 ω < ⊤} = 1 ∧
      HasLaw (fun ω ↦ (((levelPassageTime gluedWienerProcess 1 ω).untopD 0 : ℝ≥0) : ℝ))
        (TauCeti.Probability.levyMeasure 0 1) stdWienerInfinitePi ∧
      HasLaw
        (fun ω ↦ (((levelPassageTime (driftedBrownian 1 1 gluedWienerProcess) 1 ω).untopD 0 :
          ℝ≥0) : ℝ))
        (TauCeti.Probability.inverseGaussianMeasure 1 1) stdWienerInfinitePi ∧
      (∫ ω, (((levelPassageTime (driftedBrownian 1 1 gluedWienerProcess) 1 ω).untopD 0 : ℝ≥0) : ℝ)
        ∂stdWienerInfinitePi) = 1 ∧
      stdWienerInfinitePi.real
        {ω | levelPassageTime (driftedBrownian (-1) 1 gluedWienerProcess) 1 ω < ⊤} = exp (-2) ∧
      stdWienerInfinitePi.real
        {ω | levelPassageTime (driftedBrownian (-1) 1 gluedWienerProcess) 1 ω < ⊤} < 1 ∧
      (∫ ω, processRunningMax gluedWienerProcess 1 ω ∂stdWienerInfinitePi) = √(2 / π) := by
  have hmeas : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hfilt := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
  have hcont := continuous_gluedWienerProcess
  have h0 := gluedWienerProcess_zero
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [driftedBrownian_zero_one] using
      hfilt.prob_levelPassageTime_driftedBrownian_lt_top hcont h0 (le_rfl : (0 : ℝ) ≤ 0) one_pos
  · simpa using hfilt.hasLaw_levelPassageTime_levyMeasure hcont h0 one_pos
  · simpa using
      hfilt.hasLaw_levelPassageTime_driftedBrownian_inverseGaussianMeasure hcont h0 one_pos one_pos
  · simpa using hfilt.integral_levelPassageTime_driftedBrownian hcont h0 one_pos one_pos
  · have hp := hfilt.probReal_levelPassageTime_driftedBrownian_lt_top_of_neg hcont h0
      (neg_one_lt_zero) one_pos
    simpa [show (2 : ℝ) * (-1) * 1 = -2 by ring] using hp
  · exact hfilt.probReal_levelPassageTime_driftedBrownian_lt_top_lt_one_of_neg hcont h0
      neg_one_lt_zero one_pos
  · simpa using hfilt.integral_processRunningMax hcont h0 (zero_lt_one : (0 : ℝ≥0) < 1)

end Witnesses

end ProbabilityTheory
