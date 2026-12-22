module

public import PaperLib.Probability.Density.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.CDF

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# Avikainen's $L^p$ Sublevel-Indicator and CDF Bounds

Formalizes R. Avikainen's $L^p$ stability estimates for sublevel-set indicators and cumulative
distribution functions under a bounded Lebesgue density assumption (R. Avikainen, *Finance and
Stochastics* 13 (2009), 381–401, Lemma 3.4 and the indicator specialization of Theorem 2.4(i)),
completely under standard Lean axioms, together with $L^2$ (`2 / 3`-exponent) specializations,
almost-sure base cases, and exact exponent sharpness on `TauCeti.Probability.uniformMeasure 0 1`.

## Main declarations

* `ProbabilityTheory.integral_abs_indicator_Iic_sub_le_of_pos`: scale-`δ` trade-off bound.
* `ProbabilityTheory.integral_abs_indicator_Iic_sub_le_avikainen`,
  `ProbabilityTheory.sSup_integral_abs_indicator_Iic_sub_le_avikainen`,
  `ProbabilityTheory.integral_abs_indicator_Iic_sub_le_avikainen_of_integrable`: Avikainen's
  $L^p$ sublevel-indicator inequality in pointwise, uniform (`sSup`), and Bochner-moment forms.
* `ProbabilityTheory.integral_sq_indicator_Iic_sub_le_avikainen_l2`,
  `ProbabilityTheory.eLpNorm_sq_indicator_Iic_sub_le_avikainen_l2`: $L^2$ indicator bounds.
* `ProbabilityTheory.abs_cdf_sub_cdf_le_avikainen`,
  `ProbabilityTheory.sSup_abs_cdf_sub_cdf_le_avikainen`,
  `ProbabilityTheory.abs_cdf_sub_cdf_le_avikainen_l2`,
  `ProbabilityTheory.sSup_abs_cdf_sub_cdf_le_avikainen_l2`: pointwise and Kolmogorov CDF bounds.
* `ProbabilityTheory.integral_abs_indicator_Iic_sub_eq_zero_of_ae_eq`,
  `ProbabilityTheory.abs_cdf_sub_cdf_eq_zero_of_ae_eq`: vanishing base cases when `X =ᵐ[P] Y`.
* `ProbabilityTheory.abs_cdf_sub_cdf_eq_avikainen_sharp_uniform`,
  `ProbabilityTheory.abs_cdf_sub_cdf_eq_avikainen_sharp_uniform_l2`,
  `ProbabilityTheory.exists_not_abs_cdf_sub_cdf_le_rpow_uniform`,
  `ProbabilityTheory.exists_not_abs_cdf_sub_cdf_le_rpow_uniform_l2`: exact sharpness of the
  exponent `p / (p + 1)` (and `2 / 3` at `p = 2`) on `TauCeti.Probability.uniformMeasure 0 1`.

## References

* Stjepan Salatovic, Sebastian Krumscheid, Florian Wittemann, Luise Kärger, *Reliable
  Uncertainty Quantification for Fiber Orientation in Composite Molding Processes using
  Multilevel Polynomial Surrogates*, arXiv:2412.08459 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

private lemma aemeasurable_snd_of_memLp_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {q : ℝ≥0∞} (hX : AEMeasurable X P) (hXY : MemLp (X - Y) q P) :
    AEMeasurable Y P :=
  (hX.sub hXY.aemeasurable).congr (Filter.Eventually.of_forall fun ω ↦ sub_sub_cancel (X ω) (Y ω))

private lemma integrable_indicator_one_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P) {s : Set ℝ} (hs : MeasurableSet s) :
    Integrable (fun ω ↦ s.indicator (1 : ℝ → ℝ) (Z ω)) P := by
  have hm : Measurable (s.indicator (1 : ℝ → ℝ)) := measurable_const.indicator hs
  refine Integrable.of_bound (hm.comp_aemeasurable hZ).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases h : Z ω ∈ s <;> simp [h]

private lemma integral_indicator_one_comp_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : AEMeasurable Z P) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ ω, s.indicator (1 : ℝ → ℝ) (Z ω) ∂P = (P.map Z).real s := by
  have hm : Measurable (s.indicator (1 : ℝ → ℝ)) := measurable_const.indicator hs
  have h1 : ∫ ω, s.indicator (1 : ℝ → ℝ) (Z ω) ∂P = ∫ y, s.indicator (1 : ℝ → ℝ) y ∂(P.map Z) :=
    (integral_map hZ hm.aestronglyMeasurable).symm
  rw [h1, integral_indicator_one hs]

private lemma integral_indicator_Iic_eq_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P) (x : ℝ) :
    ∫ ω, (Set.Iic x).indicator (1 : ℝ → ℝ) (Z ω) ∂P = cdf (P.map Z) x := by
  have : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ).mpr ‹_›
  rw [integral_indicator_one_comp_eq hZ measurableSet_Iic, cdf_eq_real]

private lemma abs_indicator_Iic_sub_eq_zero_or_one (x a b : ℝ) :
    |(Set.Iic x).indicator (1 : ℝ → ℝ) a - (Set.Iic x).indicator (1 : ℝ → ℝ) b| = 0 ∨
      |(Set.Iic x).indicator (1 : ℝ → ℝ) a - (Set.Iic x).indicator (1 : ℝ → ℝ) b| = 1 := by
  by_cases ha : a ∈ Set.Iic x <;> by_cases hb : b ∈ Set.Iic x <;> simp [ha, hb]

private lemma abs_indicator_Iic_sub_le_add_indicator {x δ a b : ℝ} (hδ : 0 < δ) :
    |(Set.Iic x).indicator (1 : ℝ → ℝ) a - (Set.Iic x).indicator (1 : ℝ → ℝ) b| ≤
      (Set.Ioc (x - δ) (x + δ)).indicator (1 : ℝ → ℝ) a +
        (Set.Ici δ).indicator (1 : ℝ → ℝ) |a - b| := by
  have h1 : 0 ≤ (Set.Ioc (x - δ) (x + δ)).indicator (1 : ℝ → ℝ) a := by
    by_cases h : a ∈ Set.Ioc (x - δ) (x + δ) <;> simp [h]
  have h2 : 0 ≤ (Set.Ici δ).indicator (1 : ℝ → ℝ) |a - b| := by
    by_cases h : |a - b| ∈ Set.Ici δ <;> simp [h]
  by_cases ha : a ≤ x <;> by_cases hb : b ≤ x
  · have h0 : |(Set.Iic x).indicator (1 : ℝ → ℝ) a -
        (Set.Iic x).indicator (1 : ℝ → ℝ) b| = 0 := by simp [Set.mem_Iic, ha, hb]
    linarith
  · have h1eq : |(Set.Iic x).indicator (1 : ℝ → ℝ) a -
        (Set.Iic x).indicator (1 : ℝ → ℝ) b| = 1 := by simp [Set.mem_Iic, ha, hb]
    have hxb : x < b := not_le.mp hb; rw [h1eq]
    by_cases hnear : x - δ < a
    · rw [Set.indicator_of_mem (show a ∈ Set.Ioc (x - δ) (x + δ) from ⟨hnear, by linarith⟩),
        Pi.one_apply]; linarith
    · have hfar : |a - b| ∈ Set.Ici δ := by
        change δ ≤ |a - b|; rw [abs_of_neg (by linarith)]; linarith
      rw [Set.indicator_of_mem hfar, Pi.one_apply]; linarith
  · have h1eq : |(Set.Iic x).indicator (1 : ℝ → ℝ) a -
        (Set.Iic x).indicator (1 : ℝ → ℝ) b| = 1 := by simp [Set.mem_Iic, ha, hb]
    have hxa : x < a := not_le.mp ha; rw [h1eq]
    by_cases hnear : a ≤ x + δ
    · rw [Set.indicator_of_mem (show a ∈ Set.Ioc (x - δ) (x + δ) from ⟨by linarith, hnear⟩),
        Pi.one_apply]; linarith
    · have hfar : |a - b| ∈ Set.Ici δ := by
        change δ ≤ |a - b|; rw [abs_of_pos (by linarith)]; linarith
      rw [Set.indicator_of_mem hfar, Pi.one_apply]; linarith
  · have h0 : |(Set.Iic x).indicator (1 : ℝ → ℝ) a -
        (Set.Iic x).indicator (1 : ℝ → ℝ) b| = 0 := by simp [Set.mem_Iic, ha, hb]
    linarith

private lemma densityMax_pos_of_ac {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hac : P.map X ≪ volume) (hfin : densityEssSup (P.map X) ≠ ⊤) :
    0 < densityMax (P.map X) := by
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have : HasPDF X P := (hasPDF_iff_of_aemeasurable hX).mpr ⟨inferInstance, hac⟩
  rw [densityMax_def]; exact ENNReal.toReal_pos densityEssSup_pos_of_hasPDF.ne' hfin

private lemma measureReal_ge_le_eLpNorm_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {p δ : ℝ} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) P) (hδ : 0 < δ) :
    P.real {ω | δ ≤ |f ω|} ≤ (eLpNorm f (ENNReal.ofReal p) P).toReal ^ p / δ ^ p := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hδ0 : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.mpr hδ).ne'
  have hset : {ω | δ ≤ |f ω|} = {ω | ENNReal.ofReal δ ≤ ‖f ω‖ₑ} := by
    ext ω; simp only [Set.mem_ofPred_eq, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]
  have hmarkov := meas_ge_le_mul_pow_eLpNorm_eNorm P hp0 ENNReal.ofReal_ne_top (f := f)
    (ε := ENNReal.ofReal δ) hδ0 (fun h ↦ absurd h ENNReal.ofReal_ne_top)
  rw [ENNReal.toReal_ofReal hp.le] at hmarkov
  have hrhs : (ENNReal.ofReal δ)⁻¹ ^ p * eLpNorm f (ENNReal.ofReal p) P ^ p ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le (ENNReal.inv_ne_top.mpr hδ0))
      (ENNReal.rpow_ne_top_of_nonneg hp.le hf.eLpNorm_ne_top)
  rw [Measure.real, hset]
  refine (ENNReal.toReal_mono hrhs hmarkov).trans_eq ?_
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hδ.le, Real.inv_rpow hδ.le, div_eq_inv_mul]

private lemma eLpNorm_toReal_rpow_eq_integral_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) P) :
    (eLpNorm f (ENNReal.ofReal p) P).toReal ^ p = ∫ ω, |f ω| ^ p ∂P := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hint : Integrable (fun ω ↦ |f ω| ^ p) P := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using
      hf.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  have hnn_ae : 0 ≤ᵐ[P] fun ω ↦ |f ω| ^ p :=
    Filter.Eventually.of_forall fun ω ↦ Real.rpow_nonneg (abs_nonneg (f ω)) p
  have hlint : ∫⁻ ω, ‖f ω‖ₑ ^ p ∂P = ENNReal.ofReal (∫ ω, |f ω| ^ p ∂P) := by
    rw [integral_eq_lintegral_of_nonneg_ae hnn_ae hint.aestronglyMeasurable,
      ENNReal.ofReal_toReal]
    · exact lintegral_congr fun ω ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
    · exact ((hasFiniteIntegral_iff_ofReal hnn_ae).mp hint.2).ne
  have hint_nn : 0 ≤ ∫ ω, |f ω| ^ p ∂P :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, hlint, ENNReal.ofReal_rpow_of_nonneg hint_nn (by positivity),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hint_nn _),
    ← Real.rpow_mul hint_nn, one_div_mul_cancel hp.ne', Real.rpow_one]

private lemma avikainen_optimize {M E p : ℝ} (hM : 0 < M) (hE : 0 < E) (hp : 0 < p) :
    let δ : ℝ := M ^ (-(1 / (p + 1))) * E ^ (p / (p + 1))
    0 < δ ∧ 2 * M * δ + E ^ p / δ ^ p = 3 * (M * E) ^ (p / (p + 1)) := by
  intro δ; have hp1 : 0 < p + 1 := by linarith
  refine ⟨by dsimp only [δ]; positivity, ?_⟩
  have hexp1 : (1 : ℝ) + -(1 / (p + 1)) = p / (p + 1) := by field_simp; ring
  have h1 : M * δ = (M * E) ^ (p / (p + 1)) := by
    dsimp only [δ]
    rw [← mul_assoc, ← Real.rpow_one_add' hM.le (by rw [hexp1]; positivity), hexp1,
      Real.mul_rpow hM.le hE.le]
  have h2 : E ^ p / δ ^ p = (M * E) ^ (p / (p + 1)) := by
    dsimp only [δ]
    rw [Real.mul_rpow (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg hE.le _),
      ← Real.rpow_mul hM.le, ← Real.rpow_mul hE.le, div_eq_mul_inv, mul_inv,
      ← Real.rpow_neg hM.le, ← Real.rpow_neg hE.le, mul_left_comm, ← Real.rpow_add hE,
      show -(-(1 / (p + 1)) * p) = p / (p + 1) by field_simp,
      show p + -(p / (p + 1) * p) = p / (p + 1) by field_simp; ring,
      Real.mul_rpow hM.le hE.le, mul_comm]
  linarith [h1, h2]

/-! ### Fixed-threshold trade-off and Avikainen's $L^p$ indicator bounds -/

/-- Fixed-threshold sublevel-indicator trade-off bound at scale `δ > 0`. -/
theorem integral_abs_indicator_Iic_sub_le_of_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hac : P.map X ≪ volume)
    (hfin : densityEssSup (P.map X) ≠ ⊤) {p : ℝ} (hp : 0 < p)
    (hXY : MemLp (X - Y) (ENNReal.ofReal p) P) {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    ∫ ω, |(Set.Iic x).indicator (1 : ℝ → ℝ) (X ω) -
        (Set.Iic x).indicator (1 : ℝ → ℝ) (Y ω)| ∂P ≤
      2 * densityMax (P.map X) * δ +
        (eLpNorm (X - Y) (ENNReal.ofReal p) P).toReal ^ p / δ ^ p := by
  have hY : AEMeasurable Y P := aemeasurable_snd_of_memLp_sub hX hXY
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have hdiff_m : AEMeasurable (fun ω ↦ |X ω - Y ω|) P :=
    continuous_abs.measurable.comp_aemeasurable (hX.sub hY)
  have hIntL : Integrable (fun ω ↦ |(Set.Iic x).indicator (1 : ℝ → ℝ) (X ω) -
      (Set.Iic x).indicator (1 : ℝ → ℝ) (Y ω)|) P :=
    ((integrable_indicator_one_comp hX (s := Set.Iic x) measurableSet_Iic).sub
      (integrable_indicator_one_comp hY (s := Set.Iic x) measurableSet_Iic)).abs
  have hInt1 := integrable_indicator_one_comp hX (s := Set.Ioc (x - δ) (x + δ)) measurableSet_Ioc
  have hInt2 := integrable_indicator_one_comp hdiff_m (s := Set.Ici δ) measurableSet_Ici
  have hmono := (integral_mono hIntL (hInt1.add hInt2) fun ω ↦
    abs_indicator_Iic_sub_le_add_indicator hδ).trans_eq (integral_add hInt1 hInt2)
  have hvol_ne : volume (Set.Ioc (x - δ) (x + δ)) ≠ ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hterm1 : ∫ ω, (Set.Ioc (x - δ) (x + δ)).indicator (1 : ℝ → ℝ) (X ω) ∂P ≤
      2 * densityMax (P.map X) * δ := by
    rw [integral_indicator_one_comp_eq hX measurableSet_Ioc]
    refine (measureReal_le_densityMax_mul hac hfin hvol_ne).trans_eq ?_
    rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; ring
  have hterm2 : ∫ ω, (Set.Ici δ).indicator (1 : ℝ → ℝ) |X ω - Y ω| ∂P ≤
      (eLpNorm (X - Y) (ENNReal.ofReal p) P).toReal ^ p / δ ^ p := by
    rw [integral_indicator_one_comp_eq hdiff_m measurableSet_Ici,
      map_measureReal_apply_of_aemeasurable hdiff_m measurableSet_Ici]
    exact measureReal_ge_le_eLpNorm_div hp hXY hδ
  linarith [hmono, hterm1, hterm2]

/-- Base case: if `X =ᵐ[P] Y`, the sublevel-indicator $L^1$ discrepancy vanishes identically. -/
theorem integral_abs_indicator_Iic_sub_eq_zero_of_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) (x : ℝ) :
    ∫ ω, |(Set.Iic x).indicator (1 : ℝ → ℝ) (X ω) -
        (Set.Iic x).indicator (1 : ℝ → ℝ) (Y ω)| ∂P = 0 := by
  have hae0 : (fun ω ↦ |(Set.Iic x).indicator (1 : ℝ → ℝ) (X ω) -
      (Set.Iic x).indicator (1 : ℝ → ℝ) (Y ω)|) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
    hXY.mono fun _ hω ↦ by simp [hω]
  rw [integral_congr_ae hae0, integral_zero]

/-- Base case: if `X =ᵐ[P] Y`, the cumulative distribution functions of `P.map X` and `P.map Y`
agree everywhere. -/
theorem abs_cdf_sub_cdf_eq_zero_of_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) (x : ℝ) :
    |cdf (P.map X) x - cdf (P.map Y) x| = 0 := by
  rw [Measure.map_congr hXY, sub_self, abs_zero]

/-- Avikainen's $L^p$ sublevel-indicator inequality (`0 < p`). -/
theorem integral_abs_indicator_Iic_sub_le_avikainen
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hac : P.map X ≪ volume)
    (hfin : densityEssSup (P.map X) ≠ ⊤) {p : ℝ} (hp : 0 < p)
    (hXY : MemLp (X - Y) (ENNReal.ofReal p) P) (x : ℝ) :
    ∫ ω, |(Set.Iic x).indicator (1 : ℝ → ℝ) (X ω) -
        (Set.Iic x).indicator (1 : ℝ → ℝ) (Y ω)| ∂P ≤
      3 * (densityMax (P.map X) *
        (eLpNorm (X - Y) (ENNReal.ofReal p) P).toReal) ^ (p / (p + 1)) := by
  have hM_pos : 0 < densityMax (P.map X) := densityMax_pos_of_ac hX hac hfin
  set E : ℝ := (eLpNorm (X - Y) (ENNReal.ofReal p) P).toReal
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ E) with hE0 | hE_pos
  · have hE0' : eLpNorm (X - Y) (ENNReal.ofReal p) P = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hE0.symm |>.resolve_right hXY.eLpNorm_ne_top
    have hsub := (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp).ne').mp hE0'
    rw [integral_abs_indicator_Iic_sub_eq_zero_of_ae_eq (hsub.mono fun _ h ↦ sub_eq_zero.mp h)]
    positivity
  · obtain ⟨hδ_pos, hopt⟩ := avikainen_optimize hM_pos hE_pos hp
    exact (integral_abs_indicator_Iic_sub_le_of_pos hX hac hfin hp hXY hδ_pos x).trans_eq hopt

/-- Uniform (`sSup` over thresholds `x : ℝ`) form of Avikainen's $L^p$ indicator inequality. -/
theorem sSup_integral_abs_indicator_Iic_sub_le_avikainen
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hac : P.map X ≪ volume)
    (hfin : densityEssSup (P.map X) ≠ ⊤) {p : ℝ} (hp : 0 < p)
    (hXY : MemLp (X - Y) (ENNReal.ofReal p) P) :
    sSup (Set.range fun x : ℝ ↦
        ∫ ω, |(Set.Iic x).indicator (1 : ℝ → ℝ) (X ω) -
          (Set.Iic x).indicator (1 : ℝ → ℝ) (Y ω)| ∂P) ≤
      3 * (densityMax (P.map X) *
        (eLpNorm (X - Y) (ENNReal.ofReal p) P).toReal) ^ (p / (p + 1)) :=
  csSup_le (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦
    hx ▸ integral_abs_indicator_Iic_sub_le_avikainen hX hac hfin hp hXY x

/-- Bochner-moment form of Avikainen's $L^p$ sublevel-indicator inequality. -/
theorem integral_abs_indicator_Iic_sub_le_avikainen_of_integrable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hac : P.map X ≪ volume) (hfin : densityEssSup (P.map X) ≠ ⊤)
    {p : ℝ} (hp : 0 < p) (hint : Integrable (fun ω ↦ |X ω - Y ω| ^ p) P) (x : ℝ) :
    ∫ ω, |(Set.Iic x).indicator (1 : ℝ → ℝ) (X ω) -
        (Set.Iic x).indicator (1 : ℝ → ℝ) (Y ω)| ∂P ≤
      3 * (densityMax (P.map X) * (∫ ω, |X ω - Y ω| ^ p ∂P) ^ (1 / p)) ^ (p / (p + 1)) := by
  have hXY : MemLp (X - Y) (ENNReal.ofReal p) P := by
    refine (integrable_norm_rpow_iff (hX.sub hY).aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp ?_
    simpa [Pi.sub_apply, Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using hint
  have hE : (eLpNorm (X - Y) (ENNReal.ofReal p) P).toReal =
      (∫ ω, |X ω - Y ω| ^ p ∂P) ^ (1 / p) := by
    have hpow := eLpNorm_toReal_rpow_eq_integral_abs hp hXY
    simp only [Pi.sub_apply] at hpow
    rw [← hpow, ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one]
  simpa only [hE] using integral_abs_indicator_Iic_sub_le_avikainen hX hac hfin hp hXY x

/-! ### $L^2$ specializations and CDF stability bounds -/

/-- $L^2$ specialization of Avikainen's sublevel-indicator inequality in Bochner-integral form. -/
theorem integral_sq_indicator_Iic_sub_le_avikainen_l2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hac : P.map X ≪ volume)
    (hfin : densityEssSup (P.map X) ≠ ⊤) (hXY : MemLp (X - Y) 2 P) (x : ℝ) :
    ∫ ω, ((Set.Iic x).indicator (1 : ℝ → ℝ) (X ω) -
        (Set.Iic x).indicator (1 : ℝ → ℝ) (Y ω)) ^ 2 ∂P ≤
      3 * (densityMax (P.map X) * (eLpNorm (X - Y) 2 P).toReal) ^ (2 / 3 : ℝ) := by
  have hsq : (fun ω ↦ ((Set.Iic x).indicator (1 : ℝ → ℝ) (X ω) -
      (Set.Iic x).indicator (1 : ℝ → ℝ) (Y ω)) ^ 2) =
      fun ω ↦ |(Set.Iic x).indicator (1 : ℝ → ℝ) (X ω) -
        (Set.Iic x).indicator (1 : ℝ → ℝ) (Y ω)| := by
    ext ω; rcases abs_indicator_Iic_sub_eq_zero_or_one x (X ω) (Y ω) with h0 | h1 <;>
      [rw [← sq_abs, h0]; rw [← sq_abs, h1]] <;> norm_num
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hXY' : MemLp (X - Y) (ENNReal.ofReal 2) P := by simpa only [h2] using hXY
  rw [hsq]
  simpa only [h2, show (2 : ℝ) / (2 + 1) = 2 / 3 by norm_num] using
    integral_abs_indicator_Iic_sub_le_avikainen hX hac hfin two_pos hXY' x

/-- $L^2$ specialization of Avikainen's sublevel-indicator inequality in `eLpNorm` form. -/
theorem eLpNorm_sq_indicator_Iic_sub_le_avikainen_l2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hac : P.map X ≪ volume)
    (hfin : densityEssSup (P.map X) ≠ ⊤) (hXY : MemLp (X - Y) 2 P) (x : ℝ) :
    (eLpNorm (fun ω ↦ (Set.Iic x).indicator (1 : ℝ → ℝ) (X ω) -
        (Set.Iic x).indicator (1 : ℝ → ℝ) (Y ω)) 2 P).toReal ^ 2 ≤
      3 * (densityMax (P.map X) * (eLpNorm (X - Y) 2 P).toReal) ^ (2 / 3 : ℝ) := by
  have hY : AEMeasurable Y P := aemeasurable_snd_of_memLp_sub hX hXY
  let g : Ω → ℝ := fun ω ↦ (Set.Iic x).indicator (1 : ℝ → ℝ) (X ω) -
    (Set.Iic x).indicator (1 : ℝ → ℝ) (Y ω)
  have hm : Measurable ((Set.Iic x).indicator (1 : ℝ → ℝ)) :=
    measurable_const.indicator measurableSet_Iic
  have hg2 : MemLp g (ENNReal.ofReal 2) P := by
    refine MemLp.of_bound ((hm.comp_aemeasurable hX).aestronglyMeasurable.sub
      (hm.comp_aemeasurable hY).aestronglyMeasurable) 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
    rcases abs_indicator_Iic_sub_eq_zero_or_one x (X ω) (Y ω) with h0 | h1 <;>
      [simp [g, Real.norm_eq_abs, h0]; simp [g, Real.norm_eq_abs, h1]]
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hraw := eLpNorm_toReal_rpow_eq_integral_abs two_pos hg2
  rw [h2, Real.rpow_two] at hraw
  have hnorm_sq : (eLpNorm g 2 P).toReal ^ 2 = ∫ ω, g ω ^ 2 ∂P := by
    simpa only [Real.rpow_two, sq_abs] using hraw
  rw [hnorm_sq]
  exact integral_sq_indicator_Iic_sub_le_avikainen_l2 hX hac hfin hXY x

/-- Pointwise CDF stability bound deduced from Avikainen's $L^p$ indicator inequality. -/
theorem abs_cdf_sub_cdf_le_avikainen
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hac : P.map X ≪ volume)
    (hfin : densityEssSup (P.map X) ≠ ⊤) {p : ℝ} (hp : 0 < p)
    (hXY : MemLp (X - Y) (ENNReal.ofReal p) P) (x : ℝ) :
    |cdf (P.map X) x - cdf (P.map Y) x| ≤
      3 * (densityMax (P.map X) *
        (eLpNorm (X - Y) (ENNReal.ofReal p) P).toReal) ^ (p / (p + 1)) := by
  have hY : AEMeasurable Y P := aemeasurable_snd_of_memLp_sub hX hXY
  rw [← integral_indicator_Iic_eq_cdf hX x, ← integral_indicator_Iic_eq_cdf hY x,
    ← integral_sub (integrable_indicator_one_comp hX (s := Set.Iic x) measurableSet_Iic)
      (integrable_indicator_one_comp hY (s := Set.Iic x) measurableSet_Iic)]
  exact abs_integral_le_integral_abs.trans
    (integral_abs_indicator_Iic_sub_le_avikainen hX hac hfin hp hXY x)

/-- Uniform (Kolmogorov-distance) CDF stability bound for general `p > 0`. -/
theorem sSup_abs_cdf_sub_cdf_le_avikainen
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hac : P.map X ≪ volume)
    (hfin : densityEssSup (P.map X) ≠ ⊤) {p : ℝ} (hp : 0 < p)
    (hXY : MemLp (X - Y) (ENNReal.ofReal p) P) :
    sSup (Set.range fun x : ℝ ↦ |cdf (P.map X) x - cdf (P.map Y) x|) ≤
      3 * (densityMax (P.map X) *
        (eLpNorm (X - Y) (ENNReal.ofReal p) P).toReal) ^ (p / (p + 1)) :=
  csSup_le (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦
    hx ▸ abs_cdf_sub_cdf_le_avikainen hX hac hfin hp hXY x

/-- Pointwise $L^2$ CDF stability bound (exponent `2 / 3`). -/
theorem abs_cdf_sub_cdf_le_avikainen_l2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hac : P.map X ≪ volume)
    (hfin : densityEssSup (P.map X) ≠ ⊤) (hXY : MemLp (X - Y) 2 P) (x : ℝ) :
    |cdf (P.map X) x - cdf (P.map Y) x| ≤
      3 * (densityMax (P.map X) * (eLpNorm (X - Y) 2 P).toReal) ^ (2 / 3 : ℝ) := by
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hXY' : MemLp (X - Y) (ENNReal.ofReal 2) P := by simpa only [h2] using hXY
  simpa only [h2, show (2 : ℝ) / (2 + 1) = 2 / 3 by norm_num] using
    abs_cdf_sub_cdf_le_avikainen hX hac hfin two_pos hXY' x

/-- Uniform (Kolmogorov-distance) $L^2$ CDF stability bound (exponent `2 / 3`). -/
theorem sSup_abs_cdf_sub_cdf_le_avikainen_l2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hac : P.map X ≪ volume)
    (hfin : densityEssSup (P.map X) ≠ ⊤) (hXY : MemLp (X - Y) 2 P) :
    sSup (Set.range fun x : ℝ ↦ |cdf (P.map X) x - cdf (P.map Y) x|) ≤
      3 * (densityMax (P.map X) * (eLpNorm (X - Y) 2 P).toReal) ^ (2 / 3 : ℝ) :=
  csSup_le (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦
    hx ▸ abs_cdf_sub_cdf_le_avikainen_l2 hX hac hfin hXY x

/-! ### Exact sharpness of the exponent `p / (p + 1)` on `uniformMeasure 0 1` -/

private lemma uniform_sharp_witness_calc {δ p : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hp : 0 < p) :
    let μ := TauCeti.Probability.uniformMeasure 0 1
    let Y : ℝ → ℝ := fun ω ↦ if ω ≤ δ then 0 else ω
    AEMeasurable Y μ ∧ MemLp (id - Y) (ENNReal.ofReal p) μ ∧
      |cdf (μ.map id) 0 - cdf (μ.map Y) 0| = δ ∧
      (eLpNorm (id - Y) (ENNReal.ofReal p) μ).toReal = (δ ^ (p + 1) / (p + 1)) ^ (1 / p) := by
  intro μ Y
  have hδ0 : 0 < δ := hδ.1; have hδ1 : δ < 1 := hδ.2; have hp1 : 0 < p + 1 := by linarith
  have hY_meas : Measurable Y := Measurable.ite measurableSet_Iic measurable_const measurable_id
  have hpow_int_on :
      IntegrableOn (fun ω : ℝ ↦ |(id - Y : ℝ → ℝ) ω| ^ p) (Set.Ioc 0 1) volume := by
    have hdom : IntegrableOn (fun ω : ℝ ↦ |ω| ^ p) (Set.Ioc 0 1) volume :=
      (continuous_abs.rpow_const fun _ ↦ Or.inr hp.le).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hpow_m : AEStronglyMeasurable (fun ω : ℝ ↦ |(id - Y : ℝ → ℝ) ω| ^ p)
        (volume.restrict (Set.Ioc 0 1)) :=
      ((continuous_abs.measurable.comp (measurable_id.sub hY_meas)).pow_const p)
        |>.aestronglyMeasurable
    refine hdom.mono' hpow_m (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    by_cases h : ω ≤ δ <;> simp [Y, h, Real.zero_rpow hp.ne', Real.rpow_nonneg (abs_nonneg _) p]
  have hmem : MemLp (id - Y) (ENNReal.ofReal p) μ := by
    refine (integrable_norm_rpow_iff (measurable_id.sub hY_meas).aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp ?_
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using
      TauCeti.Probability.integrable_uniformMeasure hpow_int_on
  have hcdf_Y : cdf (μ.map Y) 0 = δ := by
    have : IsProbabilityMeasure (μ.map Y) :=
      (Measure.isProbabilityMeasure_map_iff hY_meas.aemeasurable).mpr inferInstance
    rw [cdf_eq_real, map_measureReal_apply hY_meas measurableSet_Iic, Measure.real,
      TauCeti.Probability.uniformMeasure_apply]
    have hinter : Y ⁻¹' Set.Iic 0 ∩ Set.Ioc 0 1 = Set.Ioc 0 δ := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc, Y]
      split_ifs with h
      · exact ⟨fun ⟨_, h0, _⟩ ↦ ⟨h0, h⟩, fun ⟨h0, _⟩ ↦ ⟨le_rfl, h0, h.trans hδ1.le⟩⟩
      · exact ⟨fun ⟨h0, hpos, _⟩ ↦ absurd h0 (not_le.mpr hpos), fun ⟨_, hle⟩ ↦ absurd hle h⟩
    rw [hinter, Real.volume_Ioc]; simp [ENNReal.toReal_ofReal hδ0.le]
  have hcdf_abs : |cdf (μ.map id) 0 - cdf (μ.map Y) 0| = δ := by
    rw [Measure.map_id, TauCeti.Probability.cdf_uniformMeasure zero_lt_one, hcdf_Y]
    simp [abs_of_pos hδ0]
  have hint_val : ∫ ω, |(id - Y : ℝ → ℝ) ω| ^ p ∂μ = δ ^ (p + 1) / (p + 1) := by
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) δ) (Set.Ioc δ 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
    rw [TauCeti.Probability.integral_uniformMeasure zero_le_one]
    simp only [sub_zero, inv_one, one_smul]
    rw [intervalIntegral.integral_of_le zero_le_one, ← Set.Ioc_union_Ioc_eq_Ioc hδ0.le hδ1.le,
      setIntegral_union hdisj measurableSet_Ioc
        (hpow_int_on.mono_set (Set.Ioc_subset_Ioc_right hδ1.le))
        (hpow_int_on.mono_set (Set.Ioc_subset_Ioc_left hδ0.le))]
    have hpart2 : ∫ ω in Set.Ioc δ 1, |(id - Y : ℝ → ℝ) ω| ^ p ∂volume = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ by
        simp [Y, not_le.mpr hω.1, Real.zero_rpow hp.ne']
    have hpart1 : ∫ ω in Set.Ioc 0 δ, |(id - Y : ℝ → ℝ) ω| ^ p ∂volume =
        ∫ ω in Set.Ioc 0 δ, ω ^ p ∂volume :=
      setIntegral_congr_fun measurableSet_Ioc fun ω hω ↦ by simp [Y, hω.2, abs_of_pos hω.1]
    rw [hpart2, add_zero, hpart1, ← intervalIntegral.integral_of_le hδ0.le,
      integral_rpow (Or.inl (by linarith)), Real.zero_rpow hp1.ne', sub_zero]
  have hnorm_val : (eLpNorm (id - Y) (ENNReal.ofReal p) μ).toReal =
      (δ ^ (p + 1) / (p + 1)) ^ (1 / p) := by
    rw [← hint_val, ← eLpNorm_toReal_rpow_eq_integral_abs hp hmem,
      ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one]
  exact ⟨hY_meas.aemeasurable, hmem, hcdf_abs, hnorm_val⟩

/-- Exact sharpness of Avikainen's exponent `p / (p + 1)` on
`μ = TauCeti.Probability.uniformMeasure 0 1` for `Y_δ(ω) = if ω ≤ δ then 0 else ω` (`δ ∈ (0, 1)`).
-/
theorem abs_cdf_sub_cdf_eq_avikainen_sharp_uniform {δ p : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hp : 0 < p) :
    let μ := TauCeti.Probability.uniformMeasure 0 1
    let Y : ℝ → ℝ := fun ω ↦ if ω ≤ δ then 0 else ω
    densityMax (μ.map id) = 1 ∧
      |cdf (μ.map id) 0 - cdf (μ.map Y) 0| =
        (p + 1) ^ (1 / (p + 1)) * (densityMax (μ.map id) *
          (eLpNorm (id - Y) (ENNReal.ofReal p) μ).toReal) ^ (p / (p + 1)) := by
  intro μ Y
  have hM : densityMax (μ.map id) = 1 := by
    rw [Measure.map_id, densityMax_uniformMeasure zero_lt_one]; norm_num
  obtain ⟨_, _, hcdf, hnorm⟩ := uniform_sharp_witness_calc hδ hp
  refine ⟨hM, ?_⟩
  have hp1 : 0 < p + 1 := by linarith
  have hδ0 : 0 < δ := hδ.1
  rw [hcdf, hM, one_mul, hnorm, ← Real.rpow_mul (by positivity),
    show 1 / p * (p / (p + 1)) = 1 / (p + 1) by field_simp,
    Real.div_rpow (Real.rpow_nonneg hδ0.le _) hp1.le,
    ← Real.rpow_mul hδ0.le, mul_one_div_cancel hp1.ne', Real.rpow_one,
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos hp1 _).ne']

/-- Exact sharpness of Avikainen's $L^2$ exponent `2 / 3` on
`μ = TauCeti.Probability.uniformMeasure 0 1`. -/
theorem abs_cdf_sub_cdf_eq_avikainen_sharp_uniform_l2 {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    let μ := TauCeti.Probability.uniformMeasure 0 1
    let Y : ℝ → ℝ := fun ω ↦ if ω ≤ δ then 0 else ω
    |cdf (μ.map id) 0 - cdf (μ.map Y) 0| =
      (3 : ℝ) ^ (1 / 3 : ℝ) * (eLpNorm (id - Y) 2 μ).toReal ^ (2 / 3 : ℝ) := by
  intro μ Y
  obtain ⟨hM, heq⟩ := abs_cdf_sub_cdf_eq_avikainen_sharp_uniform hδ two_pos
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  simpa only [hM, one_mul, h2, show (2 : ℝ) + 1 = 3 by norm_num,
    show (2 : ℝ) / (2 + 1) = 2 / 3 by norm_num] using heq

/-- Impossibility of improving Avikainen's exponent `p / (p + 1)` on
`μ = TauCeti.Probability.uniformMeasure 0 1`: for any `p > 0`, `α > p / (p + 1)`, and `C : ℝ`,
there exists `Y` with `id - Y ∈ L^p(μ)` violating the exponent-`α` bound at `0`. -/
theorem exists_not_abs_cdf_sub_cdf_le_rpow_uniform {p α : ℝ} (hp : 0 < p)
    (hα : p / (p + 1) < α) (C : ℝ) :
    let μ := TauCeti.Probability.uniformMeasure 0 1
    ∃ Y : ℝ → ℝ, AEMeasurable Y μ ∧ MemLp (id - Y) (ENNReal.ofReal p) μ ∧
      C * (densityMax (μ.map id) *
        (eLpNorm (id - Y) (ENNReal.ofReal p) μ).toReal) ^ α <
      |cdf (μ.map id) 0 - cdf (μ.map Y) 0| := by
  intro μ
  have hp1 : 0 < p + 1 := by linarith
  have hgap : 0 < α * (p + 1) / p - 1 := by
    linarith [(one_lt_div hp).mpr ((div_lt_iff₀ hp1).mp hα)]
  set K : ℝ := max 1 (|C| + 1)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK_gt_C : C < K := by linarith [le_abs_self C, le_max_right (1 : ℝ) (|C| + 1)]
  set B : ℝ := (2 * K) ^ (-(1 / (α * (p + 1) / p - 1)))
  have hB_pos : 0 < B := by positivity
  set δ : ℝ := min (1 / 2) (B / 2)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_lt_B : δ < B := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hB_pos)
  let Y : ℝ → ℝ := fun ω ↦ if ω ≤ δ then 0 else ω
  obtain ⟨hYm, hYmem, hcdf, hnorm⟩ := uniform_sharp_witness_calc ⟨hδ0, hδ1⟩ hp
  refine ⟨Y, hYm, hYmem, ?_⟩
  have hM : densityMax (μ.map id) = 1 := by
    rw [Measure.map_id, densityMax_uniformMeasure zero_lt_one]; norm_num
  have hE_le : (eLpNorm (id - Y) (ENNReal.ofReal p) μ).toReal ≤ δ ^ ((p + 1) / p) := by
    rw [hnorm]
    refine (Real.rpow_le_rpow (by positivity)
      (div_le_self (Real.rpow_nonneg hδ0.le _) (by linarith)) (by positivity)).trans_eq ?_
    rw [← Real.rpow_mul hδ0.le, mul_one_div]
  have hpow_le : (eLpNorm (id - Y) (ENNReal.ofReal p) μ).toReal ^ α ≤
      δ ^ (α * (p + 1) / p) := by
    refine (Real.rpow_le_rpow ENNReal.toReal_nonneg hE_le
      (lt_trans (by positivity) hα).le).trans_eq ?_
    rw [← Real.rpow_mul hδ0.le]; congr 1; ring
  have hδ_pow : δ ^ (α * (p + 1) / p - 1) < (2 * K)⁻¹ := by
    refine (Real.rpow_lt_rpow hδ0.le hδ_lt_B hgap).trans_eq ?_
    dsimp only [B]
    rw [← Real.rpow_mul (by positivity), neg_mul, one_div_mul_cancel hgap.ne', Real.rpow_neg_one]
  have hK_mul : K * δ ^ (α * (p + 1) / p) < δ := by
    have hsplit : δ ^ (α * (p + 1) / p) = δ * δ ^ (α * (p + 1) / p - 1) := by
      rw [← Real.rpow_one_add' hδ0.le (by linarith)]; congr 1; ring
    rw [hsplit]
    calc
      K * (δ * δ ^ (α * (p + 1) / p - 1)) = (K * δ) * δ ^ (α * (p + 1) / p - 1) := by ring
      _ < (K * δ) * (2 * K)⁻¹ := mul_lt_mul_of_pos_left hδ_pow (mul_pos hK_pos hδ0)
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ0
  rw [hM, one_mul, hcdf]
  have hC_le : C * (eLpNorm (id - Y) (ENNReal.ofReal p) μ).toReal ^ α ≤
      K * (eLpNorm (id - Y) (ENNReal.ofReal p) μ).toReal ^ α :=
    mul_le_mul_of_nonneg_right hK_gt_C.le (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  exact hC_le.trans_lt ((mul_le_mul_of_nonneg_left hpow_le hK_pos.le).trans_lt hK_mul)

/-- No uniform Lipschitz bound `|F_X(0) - F_Y(0)| ≤ C * ‖X - Y‖_{L^2}` holds on
`TauCeti.Probability.uniformMeasure 0 1` (`p = 2`, `α = 1`). -/
theorem exists_not_abs_cdf_sub_cdf_le_rpow_uniform_l2 (C : ℝ) :
    let μ := TauCeti.Probability.uniformMeasure 0 1
    ∃ Y : ℝ → ℝ, AEMeasurable Y μ ∧ MemLp (id - Y) 2 μ ∧
      C * (eLpNorm (id - Y) 2 μ).toReal < |cdf (μ.map id) 0 - cdf (μ.map Y) 0| := by
  intro μ
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hM : densityMax (μ.map id) = 1 := by
    rw [Measure.map_id, densityMax_uniformMeasure zero_lt_one]; norm_num
  obtain ⟨Y, hYm, hYmem, hlt⟩ :=
    exists_not_abs_cdf_sub_cdf_le_rpow_uniform (p := 2) (α := 1) two_pos (by norm_num) C
  refine ⟨Y, hYm, by simpa only [h2] using hYmem, ?_⟩
  change C * (densityMax (μ.map id) *
      (eLpNorm (id - Y) (ENNReal.ofReal 2) μ).toReal) ^ (1 : ℝ) <
    |cdf (μ.map id) 0 - cdf (μ.map Y) 0| at hlt
  rwa [hM, one_mul, h2, Real.rpow_one] at hlt

end ProbabilityTheory
