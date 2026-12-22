module

public import PaperLib.Probability.SteinMethod.ZeroBias.Basic
public import Mathlib.Probability.CDF

import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Cumulative Distribution Function of the Zero-Bias Transformation

Integral representation of the cumulative distribution function `ProbabilityTheory.cdf` of the
zero-bias measure `ProbabilityTheory.zeroBiasMeasure μ`, random-variable pullback identity, standard
Gaussian identity, Betsch–Ebner (2019a) CDF fixed-point characterizations of centered Gaussian
distributions, and concrete Gaussian and Rademacher witnesses.

## Main declarations

* `ProbabilityTheory.cdf_zeroBiasMeasure_eq_integral_Iic`,
  `ProbabilityTheory.cdf_zeroBiasMeasure_eq_integral_Iic_var_one`: integral formula
  `cdf (zeroBiasMeasure μ) x = (∫ t in Iic x, t * (t - x) ∂μ) / (∫ t, t ^ 2 ∂μ)` and unit-variance
  specialization.
* `ProbabilityTheory.cdf_zeroBiasMeasure_map_eq_integral_Iic`,
  `ProbabilityTheory.cdf_zeroBiasMeasure_map_eq_setIntegral_Iic`: random-variable pullback forms on
  arbitrary probability spaces.
* `ProbabilityTheory.cdf_gaussianReal_eq_integral_Iic`,
  `ProbabilityTheory.cdf_gaussianReal_zero_one_eq_integral_Iic`: Gaussian CDF integral identities.
* `ProbabilityTheory.eq_gaussianReal_iff_cdf_eq_cdf_zeroBiasMeasure`,
  `ProbabilityTheory.eq_gaussianReal_iff_cdf_eq_integral_Iic`,
  `ProbabilityTheory.eq_gaussianReal_zero_one_iff_cdf_eq_integral_Iic`: Betsch–Ebner CDF
  fixed-point characterizations of centered real Gaussian distributions.
* `ProbabilityTheory.cdf_zeroBiasMeasure_gaussianReal_zero_one`,
  `ProbabilityTheory.cdf_zeroBiasMeasure_rademacher_one_half`,
  `ProbabilityTheory.cdf_zeroBiasMeasure_rademacher_ne`,
  `ProbabilityTheory.exists_cdf_zeroBiasMeasure_ne`: Gaussian fixed-point and Rademacher
  non-fixed-point CDF witnesses.

## References

* Sudheesh Kattumannil, *A new goodness of fit test for normal distribution based on Stein's
  characterization*, arXiv:2001.07932 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal MeasureTheory NNReal

namespace ProbabilityTheory

/-! ### Tonelli Representation of the Zero-Bias CDF -/

section CdfFormula

private def zbCdfKernel (x : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.2 ≤ x then
    if 0 ≤ p.2 then if p.2 < p.1 then p.1 else 0
    else if p.1 ≤ p.2 then -p.1 else 0
  else 0

private lemma zbCdfKernel_apply (x : ℝ) (p : ℝ × ℝ) :
    zbCdfKernel x p =
      if p.2 ≤ x then
        if 0 ≤ p.2 then if p.2 < p.1 then p.1 else 0
        else if p.1 ≤ p.2 then -p.1 else 0
      else 0 := rfl

private lemma zbCdfKernel_nonneg (x : ℝ) (p : ℝ × ℝ) : 0 ≤ zbCdfKernel x p := by
  simp only [zbCdfKernel_apply]
  split_ifs with h1 h2 h3 h4
  · exact h2.trans h3.le
  · exact le_rfl
  · linarith
  · exact le_rfl
  · exact le_rfl

private lemma measurable_zbCdfKernel (x : ℝ) : Measurable (zbCdfKernel x) := by
  have hdef : zbCdfKernel x = fun p : ℝ × ℝ ↦
      if p.2 ≤ x then
        if 0 ≤ p.2 then if p.2 < p.1 then p.1 else 0
        else if p.1 ≤ p.2 then -p.1 else 0
      else 0 := funext (zbCdfKernel_apply x)
  rw [hdef]
  exact Measurable.ite (measurableSet_Iic.preimage measurable_snd)
    (Measurable.ite (measurableSet_Ici.preimage measurable_snd)
      (Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
        measurable_fst measurable_const)
      (Measurable.ite (measurableSet_le measurable_fst measurable_snd)
        measurable_fst.neg measurable_const))
    measurable_const

private lemma integral_zbCdfKernel_fst {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hm : ∫ t, t ∂μ = 0) (hv : 0 < ∫ t, t ^ 2 ∂μ) (x y : ℝ) :
    ∫ t, zbCdfKernel x (t, y) ∂μ =
      if y ≤ x then (∫ t, t ^ 2 ∂μ) * zeroBiasDensity μ y else 0 := by
  by_cases hyx : y ≤ x
  · simp only [hyx, ↓reduceIte]
    by_cases hy0 : 0 ≤ y
    · have heq : (fun t ↦ zbCdfKernel x (t, y)) = (Ioi y).indicator id := by
        ext t
        simp only [zbCdfKernel_apply, hyx, hy0, ↓reduceIte, Set.indicator_apply, mem_Ioi, id_eq]
      rw [heq, integral_indicator measurableSet_Ioi,
        zeroBiasDensity_eq_div_setIntegral_Ioi h2 hm hv, mul_div_cancel₀ _ hv.ne']
      rfl
    · have heq : (fun t ↦ zbCdfKernel x (t, y)) = (Iic y).indicator (fun t ↦ -t) := by
        ext t
        simp only [zbCdfKernel_apply, hyx, hy0, ↓reduceIte, Set.indicator_apply, mem_Iic]
      rw [heq, integral_indicator measurableSet_Iic, integral_neg,
        zeroBiasDensity_eq_neg_div_setIntegral_Iic h2 hm hv, mul_div_cancel₀ _ hv.ne']
  · have heq : (fun t ↦ zbCdfKernel x (t, y)) = 0 := by
      ext t; simp only [zbCdfKernel_apply, hyx, ↓reduceIte, Pi.zero_apply]
    simp only [hyx, ↓reduceIte]; rw [heq]; simp

private lemma zbCdfKernel_snd_eq_Icc_of_lt_zero {x : ℝ} (hx : x < 0) (t : ℝ) :
    (fun y ↦ zbCdfKernel x (t, y)) = (Icc t x).indicator (fun _ ↦ -t) := by
  ext y; by_cases hy : y ∈ Icc t x
  · rw [Set.indicator_of_mem hy]; simp only [zbCdfKernel_apply]
    have hny : ¬ (0 ≤ y) := by linarith [hy.2]
    simp only [hy.2, hny, hy.1, ↓reduceIte]
  · rw [Set.indicator_of_notMem hy]; simp only [zbCdfKernel_apply]
    split_ifs with h1 h2 h3 h4 <;> first | rfl | linarith | exact (hy ⟨h4, h1⟩).elim

private lemma zbCdfKernel_snd_eq_zero_of_lt_zero {x t : ℝ} (hx : x < 0) (htx : x < t) :
    (fun y ↦ zbCdfKernel x (t, y)) = 0 := by
  ext y; simp only [zbCdfKernel_apply, Pi.zero_apply]
  split_ifs <;> first | rfl | linarith

private lemma zbCdfKernel_snd_eq_Ico_neg {x t : ℝ} (hx : 0 ≤ x) (ht : t < 0) :
    (fun y ↦ zbCdfKernel x (t, y)) = (Ico t 0).indicator (fun _ ↦ -t) := by
  ext y; by_cases hy : y ∈ Ico t 0
  · rw [Set.indicator_of_mem hy]; simp only [zbCdfKernel_apply]
    have hyx : y ≤ x := hy.2.le.trans hx
    have hny : ¬ (0 ≤ y) := not_le.mpr hy.2
    simp only [hyx, hny, hy.1, ↓reduceIte]
  · rw [Set.indicator_of_notMem hy]; simp only [zbCdfKernel_apply]
    split_ifs with h1 h2 h3 h4 <;> first | rfl | linarith | exact (hy ⟨h4, not_le.mp h2⟩).elim

private lemma zbCdfKernel_snd_eq_Ico_nonneg {x t : ℝ} (ht : 0 ≤ t) (htx : t ≤ x) :
    (fun y ↦ zbCdfKernel x (t, y)) = (Ico 0 t).indicator (fun _ ↦ t) := by
  ext y; by_cases hy : y ∈ Ico 0 t
  · rw [Set.indicator_of_mem hy]; simp only [zbCdfKernel_apply]
    have hyx : y ≤ x := hy.2.le.trans htx
    simp only [hyx, hy.1, hy.2, ↓reduceIte]
  · rw [Set.indicator_of_notMem hy]; simp only [zbCdfKernel_apply]
    split_ifs with h1 h2 h3 h4 <;> first | rfl | linarith | exact (hy ⟨h2, h3⟩).elim

private lemma zbCdfKernel_snd_eq_Icc_nonneg {x t : ℝ} (hx : 0 ≤ x) (htx : x < t) :
    (fun y ↦ zbCdfKernel x (t, y)) = (Icc 0 x).indicator (fun _ ↦ t) := by
  ext y; by_cases hy : y ∈ Icc 0 x
  · rw [Set.indicator_of_mem hy]; simp only [zbCdfKernel_apply]
    have hyt : y < t := hy.2.trans_lt htx
    simp only [hy.2, hy.1, hyt, ↓reduceIte]
  · rw [Set.indicator_of_notMem hy]; simp only [zbCdfKernel_apply]
    split_ifs with h1 h2 h3 h4 <;> first | rfl | linarith | exact (hy ⟨h2, h1⟩).elim

private lemma integrable_zbCdfKernel_snd (x t : ℝ) :
    Integrable (fun y ↦ zbCdfKernel x (t, y)) volume := by
  rcases lt_or_ge x 0 with hx | hx
  · rw [zbCdfKernel_snd_eq_Icc_of_lt_zero hx t, integrable_indicator_iff measurableSet_Icc]
    exact continuous_const.integrableOn_Icc
  · rcases lt_or_ge t 0 with ht | ht
    · rw [zbCdfKernel_snd_eq_Ico_neg hx ht, integrable_indicator_iff measurableSet_Ico]
      exact continuous_const.integrableOn_Icc.mono_set Ico_subset_Icc_self
    · rcases le_or_gt t x with htx | htx
      · rw [zbCdfKernel_snd_eq_Ico_nonneg ht htx, integrable_indicator_iff measurableSet_Ico]
        exact continuous_const.integrableOn_Icc.mono_set Ico_subset_Icc_self
      · rw [zbCdfKernel_snd_eq_Icc_nonneg hx htx, integrable_indicator_iff measurableSet_Icc]
        exact continuous_const.integrableOn_Icc

private lemma integral_zbCdfKernel_snd_lt_zero {x : ℝ} (hx : x < 0) (t : ℝ) :
    ∫ y, zbCdfKernel x (t, y) ∂volume = if t ≤ x then t * (t - x) else 0 := by
  rcases le_or_gt t x with htx | htx
  · rw [zbCdfKernel_snd_eq_Icc_of_lt_zero hx t, integral_indicator measurableSet_Icc,
      setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr htx)]
    simp only [htx, ↓reduceIte]; ring
  · rw [zbCdfKernel_snd_eq_zero_of_lt_zero hx htx]
    simp only [not_le.mpr htx, ↓reduceIte]; simp

private lemma integral_zbCdfKernel_snd_nonneg {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    ∫ y, zbCdfKernel x (t, y) ∂volume =
      (if t ≤ x then t * (t - x) else 0) + x * t := by
  rcases lt_or_ge t 0 with ht | ht
  · have htx : t ≤ x := ht.le.trans hx
    rw [zbCdfKernel_snd_eq_Ico_neg hx ht, integral_indicator measurableSet_Ico,
      setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ico,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht.le)]
    simp only [htx, ↓reduceIte]; ring
  · rcases le_or_gt t x with htx | htx
    · rw [zbCdfKernel_snd_eq_Ico_nonneg ht htx, integral_indicator measurableSet_Ico,
        setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ico,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ht)]
      simp only [htx, ↓reduceIte]; ring
    · rw [zbCdfKernel_snd_eq_Icc_nonneg hx htx, integral_indicator measurableSet_Icc,
        setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hx)]
      simp only [not_le.mpr htx, ↓reduceIte]; ring

private lemma integrable_ite_le_mul_sub {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h2 : MemLp id 2 μ) (x : ℝ) :
    Integrable (fun t : ℝ ↦ if t ≤ x then t * (t - x) else 0) μ := by
  have h1 : Integrable (fun t : ℝ ↦ t) μ := h2.integrable one_le_two
  have hsq : Integrable (fun t : ℝ ↦ t ^ 2) μ := by simpa [sq_abs] using h2.integrable_sq
  have hmul : Integrable (fun t : ℝ ↦ t * (t - x)) μ :=
    (hsq.sub (h1.const_mul x)).congr (ae_of_all _ fun t ↦ by dsimp only [Pi.sub_apply]; ring)
  have heq : (fun t : ℝ ↦ if t ≤ x then t * (t - x) else 0) =
      (Iic x).indicator (fun t ↦ t * (t - x)) := by
    ext t; simp [Set.indicator_apply]
  rw [heq]; exact hmul.indicator measurableSet_Iic

private lemma integrable_zbCdfKernel {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h2 : MemLp id 2 μ) (x : ℝ) : Integrable (zbCdfKernel x) (μ.prod volume) := by
  refine (integrable_prod_iff (measurable_zbCdfKernel x).aestronglyMeasurable).mpr
    ⟨ae_of_all _ (integrable_zbCdfKernel_snd x), ?_⟩
  have hnorm : (fun t ↦ ∫ y, ‖zbCdfKernel x (t, y)‖ ∂volume) =
      fun t ↦ ∫ y, zbCdfKernel x (t, y) ∂volume := by
    ext t; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [Real.norm_of_nonneg (zbCdfKernel_nonneg x (t, y))]
  rw [hnorm]
  rcases lt_or_ge x 0 with hx | hx
  · simp_rw [integral_zbCdfKernel_snd_lt_zero hx]; exact integrable_ite_le_mul_sub h2 x
  · simp_rw [integral_zbCdfKernel_snd_nonneg hx]
    exact (integrable_ite_le_mul_sub h2 x).add ((h2.integrable one_le_two).const_mul x)

private lemma setIntegral_zeroBiasDensity_Iic (μ : Measure ℝ) (x : ℝ) :
    ∫ y in Iic x, zeroBiasDensity μ y ∂volume = (zeroBiasMeasure μ).real (Iic x) := by
  have hnn : 0 ≤ ∫ y in Iic x, zeroBiasDensity μ y ∂volume :=
    setIntegral_nonneg measurableSet_Iic fun y _ ↦ zeroBiasDensity_nonneg μ y
  rw [measureReal_def, zeroBiasMeasure_def, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_zeroBiasDensity μ).integrableOn
      (ae_of_all _ fun y ↦ zeroBiasDensity_nonneg μ y),
    ENNReal.toReal_ofReal hnn]

/-- **CDF Formula for `zeroBiasMeasure`**: for a centered square-integrable Borel probability
measure `μ` on `ℝ` with positive variance `∫ t, t ^ 2 ∂μ > 0` and any `x : ℝ`,
`cdf (zeroBiasMeasure μ) x = (∫ t in Iic x, t * (t - x) ∂μ) / (∫ t, t ^ 2 ∂μ)`. -/
theorem cdf_zeroBiasMeasure_eq_integral_Iic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hm : ∫ t, t ∂μ = 0) (hv : 0 < ∫ t, t ^ 2 ∂μ) (x : ℝ) :
    cdf (zeroBiasMeasure μ) x = (∫ t in Iic x, t * (t - x) ∂μ) / (∫ t, t ^ 2 ∂μ) := by
  have _ : IsProbabilityMeasure (zeroBiasMeasure μ) :=
    isProbabilityMeasure_zeroBiasMeasure h2 hm hv
  have hprod := integrable_zbCdfKernel h2 x
  have hfub := (integral_prod_symm _ hprod).symm.trans (integral_prod _ hprod)
  have hlhs : (∫ y, ∫ t, zbCdfKernel x (t, y) ∂μ ∂volume) =
      (∫ t, t ^ 2 ∂μ) * cdf (zeroBiasMeasure μ) x := by
    simp_rw [integral_zbCdfKernel_fst h2 hm hv]
    have hind : (fun y ↦ if y ≤ x then (∫ t, t ^ 2 ∂μ) * zeroBiasDensity μ y else 0) =
        (Iic x).indicator (fun y ↦ (∫ t, t ^ 2 ∂μ) * zeroBiasDensity μ y) := by
      ext y; simp [Set.indicator_apply]
    rw [hind, integral_indicator measurableSet_Iic, integral_const_mul,
      setIntegral_zeroBiasDensity_Iic, cdf_eq_real]
  have hrhs : (∫ t, ∫ y, zbCdfKernel x (t, y) ∂volume ∂μ) =
      ∫ t in Iic x, t * (t - x) ∂μ := by
    have heq_Iic : (∫ t, (if t ≤ x then t * (t - x) else 0) ∂μ) =
        ∫ t in Iic x, t * (t - x) ∂μ := by
      have : (fun t : ℝ ↦ if t ≤ x then t * (t - x) else 0) =
          (Iic x).indicator (fun t ↦ t * (t - x)) := by
        ext t; simp [Set.indicator_apply]
      rw [this, integral_indicator measurableSet_Iic]
    rcases lt_or_ge x 0 with hx | hx
    · simp_rw [integral_zbCdfKernel_snd_lt_zero hx]; exact heq_Iic
    · simp_rw [integral_zbCdfKernel_snd_nonneg hx]
      have hxt : Integrable (fun t : ℝ ↦ x * t) μ := (h2.integrable one_le_two).const_mul x
      rw [integral_add (integrable_ite_le_mul_sub h2 x) hxt, integral_const_mul, hm, mul_zero,
        add_zero, heq_Iic]
  rw [hlhs, hrhs] at hfub
  exact eq_div_of_mul_eq hv.ne' (by linarith)

/-- Unit-variance specialization of `cdf_zeroBiasMeasure_eq_integral_Iic`: when `∫ t, t ^ 2 ∂μ = 1`,
`cdf (zeroBiasMeasure μ) x = ∫ t in Iic x, t * (t - x) ∂μ`. -/
theorem cdf_zeroBiasMeasure_eq_integral_Iic_var_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hm : ∫ t, t ∂μ = 0) (hv : ∫ t, t ^ 2 ∂μ = 1) (x : ℝ) :
    cdf (zeroBiasMeasure μ) x = ∫ t in Iic x, t * (t - x) ∂μ := by
  have hv_pos : 0 < ∫ t, t ^ 2 ∂μ := by rw [hv]; exact zero_lt_one
  rw [cdf_zeroBiasMeasure_eq_integral_Iic h2 hm hv_pos x, hv, div_one]

/-- Random-variable pullback form of `cdf_zeroBiasMeasure_eq_integral_Iic` on an arbitrary
probability space `(Ω, P)`. -/
theorem cdf_zeroBiasMeasure_map_eq_integral_Iic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (h2 : MemLp X 2 P) (hm : ∫ ω, X ω ∂P = 0) (hv : 0 < ∫ ω, X ω ^ 2 ∂P) (x : ℝ) :
    cdf (zeroBiasMeasure (P.map X)) x =
      (∫ ω, (if X ω ≤ x then X ω * (X ω - x) else 0) ∂P) / (∫ ω, X ω ^ 2 ∂P) := by
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have h2_map : MemLp id 2 (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX).mpr h2
  have hm_map : ∫ t, t ∂P.map X = 0 := by
    rw [integral_map hX (by fun_prop)]; exact hm
  have hvar_map : ∫ t, t ^ 2 ∂P.map X = ∫ ω, X ω ^ 2 ∂P :=
    integral_map hX (continuous_pow 2).aestronglyMeasurable
  have hv_map : 0 < ∫ t, t ^ 2 ∂P.map X := hvar_map.symm ▸ hv
  rw [cdf_zeroBiasMeasure_eq_integral_Iic h2_map hm_map hv_map x, hvar_map]
  have hind_meas : AEStronglyMeasurable ((Iic x).indicator (fun t : ℝ ↦ t * (t - x)))
      (P.map X) :=
    ((continuous_id.mul (continuous_id.sub continuous_const)).measurable.indicator
      measurableSet_Iic).aestronglyMeasurable
  rw [← integral_indicator measurableSet_Iic, integral_map hX hind_meas]
  congr 1

/-- Set-integral random-variable pullback form of `cdf_zeroBiasMeasure_eq_integral_Iic` over
`X ⁻¹' Iic x`. -/
theorem cdf_zeroBiasMeasure_map_eq_setIntegral_Iic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (h2 : MemLp X 2 P) (hm : ∫ ω, X ω ∂P = 0) (hv : 0 < ∫ ω, X ω ^ 2 ∂P) (x : ℝ) :
    cdf (zeroBiasMeasure (P.map X)) x =
      (∫ ω in X ⁻¹' Iic x, X ω * (X ω - x) ∂P) / (∫ ω, X ω ^ 2 ∂P) := by
  rw [cdf_zeroBiasMeasure_map_eq_integral_Iic hX h2 hm hv x]
  have hnull : NullMeasurableSet (X ⁻¹' Iic x) P := hX.nullMeasurableSet_preimage measurableSet_Iic
  rw [← integral_indicator₀ hnull]
  congr 1

/-- Integral representation of the centered Gaussian cumulative distribution function
`cdf (gaussianReal 0 v) x` (`v ≠ 0`). -/
theorem cdf_gaussianReal_eq_integral_Iic {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    cdf (gaussianReal 0 v) x = (∫ t in Iic x, t * (t - x) ∂gaussianReal 0 v) / (v : ℝ) := by
  have h2 : MemLp id 2 (gaussianReal 0 v) := memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  have hm : ∫ t, t ∂gaussianReal 0 v = 0 := by simp
  have hvar : ∫ t, t ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 v
  have hv_pos : 0 < ∫ t, t ^ 2 ∂gaussianReal 0 v :=
    hvar ▸ NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hcdf := cdf_zeroBiasMeasure_eq_integral_Iic h2 hm hv_pos x
  rwa [zeroBiasMeasure_gaussianReal hv, hvar] at hcdf

/-- Integral representation of the standard Gaussian cumulative distribution function
`cdf (gaussianReal 0 1) x`. -/
theorem cdf_gaussianReal_zero_one_eq_integral_Iic (x : ℝ) :
    cdf (gaussianReal 0 1) x = ∫ t in Iic x, t * (t - x) ∂gaussianReal 0 1 := by
  simpa using cdf_gaussianReal_eq_integral_Iic (v := 1) one_ne_zero x

end CdfFormula

/-! ### Betsch–Ebner CDF Fixed-Point Characterizations and Witnesses -/

section CharacterizationAndWitnesses

/-- **Betsch–Ebner CDF Fixed-Point Characterization**: for `v : ℝ≥0` (`v ≠ 0`) and a centered
square-integrable Borel probability measure `μ` with `∫ t, t ^ 2 ∂μ = v`, `μ = gaussianReal 0 v`
if and only if `cdf μ x = cdf (zeroBiasMeasure μ) x` for all `x : ℝ`. -/
theorem eq_gaussianReal_iff_cdf_eq_cdf_zeroBiasMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hm : ∫ t, t ∂μ = 0) {v : ℝ≥0} (hv : v ≠ 0)
    (hvar : ∫ t, t ^ 2 ∂μ = (v : ℝ)) :
    μ = gaussianReal 0 v ↔ ∀ x : ℝ, cdf μ x = cdf (zeroBiasMeasure μ) x := by
  have hv_pos : 0 < ∫ t, t ^ 2 ∂μ := hvar ▸ NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  refine ⟨fun hμ x ↦ by rw [hμ, zeroBiasMeasure_gaussianReal hv], fun hcdf ↦ ?_⟩
  have _ : IsProbabilityMeasure (zeroBiasMeasure μ) :=
    isProbabilityMeasure_zeroBiasMeasure h2 hm hv_pos
  have hfix : zeroBiasMeasure μ = μ :=
    Measure.eq_of_cdf (zeroBiasMeasure μ) μ (StieltjesFunction.ext fun x ↦ (hcdf x).symm)
  exact (zeroBiasMeasure_eq_self_iff_eq_gaussianReal h2 hm hv hvar).mp hfix

/-- **Betsch–Ebner Integral-CDF Characterization of Gaussian Measures**: for `v : ℝ≥0` (`v ≠ 0`)
and a centered square-integrable Borel probability measure `μ` with `∫ t, t ^ 2 ∂μ = v`,
`μ = gaussianReal 0 v` if and only if `cdf μ x = (∫ t in Iic x, t * (t - x) ∂μ) / v` for all
`x : ℝ`. -/
theorem eq_gaussianReal_iff_cdf_eq_integral_Iic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hm : ∫ t, t ∂μ = 0) {v : ℝ≥0} (hv : v ≠ 0)
    (hvar : ∫ t, t ^ 2 ∂μ = (v : ℝ)) :
    μ = gaussianReal 0 v ↔ ∀ x : ℝ, cdf μ x = (∫ t in Iic x, t * (t - x) ∂μ) / (v : ℝ) := by
  have hv_pos : 0 < ∫ t, t ^ 2 ∂μ := hvar ▸ NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  refine (eq_gaussianReal_iff_cdf_eq_cdf_zeroBiasMeasure h2 hm hv hvar).trans ?_
  refine forall_congr' fun x ↦ ?_
  rw [cdf_zeroBiasMeasure_eq_integral_Iic h2 hm hv_pos x, hvar]

/-- **Betsch–Ebner Standard-Normal CDF Characterization**: for a centered square-integrable Borel
probability measure `μ` with `∫ t, t ^ 2 ∂μ = 1`, `μ = gaussianReal 0 1` if and only if
`cdf μ x = ∫ t in Iic x, t * (t - x) ∂μ` for all `x : ℝ`. -/
theorem eq_gaussianReal_zero_one_iff_cdf_eq_integral_Iic {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) (hm : ∫ t, t ∂μ = 0)
    (hvar : ∫ t, t ^ 2 ∂μ = 1) :
    μ = gaussianReal 0 1 ↔ ∀ x : ℝ, cdf μ x = ∫ t in Iic x, t * (t - x) ∂μ := by
  simpa using eq_gaussianReal_iff_cdf_eq_integral_Iic h2 hm (v := 1) one_ne_zero
    (by simpa using hvar)

/-- Positive witness: `cdf (zeroBiasMeasure (gaussianReal 0 1)) = cdf (gaussianReal 0 1)`. -/
theorem cdf_zeroBiasMeasure_gaussianReal_zero_one :
    cdf (zeroBiasMeasure (gaussianReal 0 1)) = cdf (gaussianReal 0 1) := by
  rw [zeroBiasMeasure_gaussianReal one_ne_zero]

private lemma rademacher_isProbability_moments :
    let μ : Measure ℝ :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)
    IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ ∫ t, t ∂μ = 0 ∧ ∫ t, t ^ 2 ∂μ = 1 := by
  intro μ
  have h2_lt : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr two_ne_zero
  have hprob : IsProbabilityMeasure μ := ⟨by
    dsimp only [μ]; simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, ← one_div]
    exact ENNReal.add_halves 1⟩
  have h2 : MemLp id 2 μ := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr
    (((integrable_dirac (by simp)).smul_measure h2_lt).add_measure
      ((integrable_dirac (by simp)).smul_measure h2_lt))
  refine ⟨hprob, h2, ?_, ?_⟩ <;>
  · dsimp only [μ]
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure h2_lt)
        ((integrable_dirac (by simp)).smul_measure h2_lt),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    norm_num [ENNReal.toReal_inv]

/-- Explicit zero-bias CDF value for the symmetric Rademacher distribution at `x = 1 / 2`. -/
theorem cdf_zeroBiasMeasure_rademacher_one_half :
    cdf (zeroBiasMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ))) (1 / 2) = 3 / 4 := by
  obtain ⟨hprob, h2, hm, hvar⟩ := rademacher_isProbability_moments
  have hv_pos : 0 < ∫ t, t ^ 2 ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)) := by rw [hvar]; exact zero_lt_one
  have _ : IsProbabilityMeasure (zeroBiasMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ))) :=
    isProbabilityMeasure_zeroBiasMeasure h2 hm hv_pos
  rw [cdf_eq_real, zeroBiasMeasure_rademacher, measureReal_def, smul_apply,
    Measure.restrict_apply measurableSet_Iic,
    show Iic (1 / 2 : ℝ) ∩ Icc (-1 : ℝ) 1 = Icc (-1 : ℝ) (1 / 2) by
      ext y; simp only [mem_inter_iff, mem_Iic, mem_Icc]; constructor <;> intro hy
      · exact ⟨hy.2.1, hy.1⟩
      · exact ⟨hy.2, hy.1, hy.2.trans (by norm_num)⟩,
    Real.volume_Icc, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- Negative witness: at `x = 1 / 2`, the symmetric Rademacher law has CDF `1 / 2` whereas its
zero-bias transform has CDF `3 / 4`. -/
theorem cdf_zeroBiasMeasure_rademacher_ne :
    cdf (zeroBiasMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ))) (1 / 2) = 3 / 4 ∧
    cdf ((2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)) (1 / 2) = 1 / 2 ∧
    cdf (zeroBiasMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ))) (1 / 2) ≠
    cdf ((2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)) (1 / 2) := by
  obtain ⟨hprob, _, _, _⟩ := rademacher_isProbability_moments
  have hzb := cdf_zeroBiasMeasure_rademacher_one_half
  have hrad : cdf ((2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)) (1 / 2) = 1 / 2 := by
    rw [cdf_eq_real, measureReal_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Iic]
    have hm1 : (-1 : ℝ) ∈ Iic (1 / 2 : ℝ) := by norm_num
    have hp1 : (1 : ℝ) ∉ Iic (1 / 2 : ℝ) := by norm_num
    rw [Set.indicator_of_mem hm1, Set.indicator_of_notMem hp1]
    simp [ENNReal.toReal_inv]
  refine ⟨hzb, hrad, ?_⟩
  rw [hzb, hrad]; norm_num

/-- Negative non-vacuity witness for the CDF fixed-point characterization among centered
unit-variance Borel probability measures on `ℝ`. -/
theorem exists_cdf_zeroBiasMeasure_ne :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ ∫ t, t ∂μ = 0 ∧
      ∫ t, t ^ 2 ∂μ = 1 ∧ cdf (zeroBiasMeasure μ) ≠ cdf μ := by
  obtain ⟨hprob, h2, hm, hvar⟩ := rademacher_isProbability_moments
  refine ⟨_, hprob, h2, hm, hvar, fun heq ↦ ?_⟩
  have hval := congrArg (fun f : StieltjesFunction ℝ ↦ f (1 / 2)) heq
  exact cdf_zeroBiasMeasure_rademacher_ne.2.2 hval

end CharacterizationAndWitnesses

end ProbabilityTheory
