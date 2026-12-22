module

public import PaperLib.Statistics.Classification.RocAuc
public import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Unit-Variance Binormal ROC Curves, Single-Point Calibration, and Gaussian AUC

This module develops the unit-variance binormal Receiver Operating Characteristic (ROC) model,
single-point sensitivity-specificity calibration, and the Gaussian Mann--Whitney--Wilcoxon
distributional area-under-the-curve (AUC) identity under standard Lean axioms.

Under the unit-variance binormal model, negative-class scores follow `gaussianReal 0 1` and
positive-class scores follow `gaussianReal d 1` with separation parameter `d : ℝ`, classifying an
observation with score `x > τ` (`Set.Ioi τ`) as positive:

1. **Threshold-parametrized binormal classifier rates** (`ProbabilityTheory.binormalFpr`,
   `ProbabilityTheory.binormalSpec`, `ProbabilityTheory.binormalTpr`): closed-form standard-normal
   CDF representations, complement identity `binormalSpec τ + binormalFpr τ = 1`, strict interior
   range `(0, 1)`, strict threshold and separation monotonicity, continuity, and `±∞` threshold
   limits.
2. **FPR-parametrized binormal ROC curve on `[0, 1]`** (`ProbabilityTheory.binormalRocCurve`):
   clamped boundary values at `0` and `1`, interior quantile representation `Φ(d + Φ⁻¹(u))`, exact
   threshold parameterization `binormalRocCurve d (binormalFpr τ) = binormalTpr d τ`, diagonal
   chance curve `binormalRocCurve 0 u = u`, above-chance dominance for `0 < d`, strict monotonicity
   on `[0, 1]`, and global continuity on `ℝ`.
3. **Single-point `(se₀, sp₀)` calibration** (`ProbabilityTheory.binormalCalibThresh`,
   `ProbabilityTheory.binormalCalibSep`): exact existence and uniqueness (`eq_binormalCalib_iff`)
   of `(d, τ)` realizing any interior `(se₀, sp₀) ∈ (0, 1) × (0, 1)`, Youden-index positivity
   characterization `0 < binormalCalibSep se₀ sp₀ ↔ 1 < se₀ + sp₀`, and strict monotonicity in both
   sensitivity and specificity.
4. **Distributional Mann--Whitney--Wilcoxon AUC bridge**
   (`ProbabilityTheory.distributionalAuc_gaussianReal_binormal`,
   `ProbabilityTheory.setIntegral_binormalRocCurve_Icc`): exact identification of
   `distributionalAuc (gaussianReal d 1) (gaussianReal 0 1)` and
   `∫ u in Set.Icc 0 1, binormalRocCurve d u` with `cdf (gaussianReal 0 1) (d / √2)`, plus
   above-chance equivalence and concrete benchmark witnesses.

## Main declarations

- `ProbabilityTheory.binormalFpr`, `ProbabilityTheory.binormalSpec`,
  `ProbabilityTheory.binormalTpr`, `ProbabilityTheory.binormalFpr_eq_one_sub_cdf`,
  `ProbabilityTheory.binormalFpr_eq_cdf_neg`, `ProbabilityTheory.binormalSpec_add_binormalFpr`,
  `ProbabilityTheory.binormalTpr_eq_cdf`, `ProbabilityTheory.binormalFpr_mem_Ioo`,
  `ProbabilityTheory.binormalSpec_mem_Ioo`, `ProbabilityTheory.binormalTpr_mem_Ioo`,
  `ProbabilityTheory.strictAnti_binormalFpr`, `ProbabilityTheory.strictMono_binormalSpec`,
  `ProbabilityTheory.strictAnti_binormalTpr`, `ProbabilityTheory.strictMono_binormalTpr_sep`,
  `ProbabilityTheory.tendsto_binormalFpr_atTop`, `ProbabilityTheory.tendsto_binormalFpr_atBot`,
  `ProbabilityTheory.tendsto_binormalSpec_atTop`, `ProbabilityTheory.tendsto_binormalSpec_atBot`,
  `ProbabilityTheory.tendsto_binormalTpr_atTop`, `ProbabilityTheory.tendsto_binormalTpr_atBot`.
- `ProbabilityTheory.binormalRocCurve`, `ProbabilityTheory.binormalRocCurve_zero`,
  `ProbabilityTheory.binormalRocCurve_one`, `ProbabilityTheory.binormalRocCurve_of_mem_Ioo`,
  `ProbabilityTheory.binormalRocCurve_mem_Icc`, `ProbabilityTheory.binormalRocCurve_mem_Ioo`,
  `ProbabilityTheory.binormalRocCurve_binormalFpr`, `ProbabilityTheory.binormalRocCurve_zero_sep`,
  `ProbabilityTheory.lt_binormalRocCurve_of_pos`, `ProbabilityTheory.strictMonoOn_binormalRocCurve`,
  `ProbabilityTheory.continuous_binormalRocCurve`.
- `ProbabilityTheory.binormalCalibThresh`, `ProbabilityTheory.binormalCalibSep`,
  `ProbabilityTheory.binormalSpec_binormalCalibThresh`,
  `ProbabilityTheory.binormalFpr_binormalCalibThresh`,
  `ProbabilityTheory.binormalTpr_binormalCalibSep_binormalCalibThresh`,
  `ProbabilityTheory.binormalRocCurve_binormalCalibSep_one_sub`,
  `ProbabilityTheory.eq_binormalCalib_iff`, `ProbabilityTheory.binormalCalibSep_pos_iff`,
  `ProbabilityTheory.strictMonoOn_binormalCalibSep_left`,
  `ProbabilityTheory.strictMonoOn_binormalCalibSep_right`.
- `ProbabilityTheory.distributionalAuc_gaussianReal_binormal`,
  `ProbabilityTheory.one_half_lt_distributionalAuc_gaussianReal_iff`,
  `ProbabilityTheory.integrableOn_binormalRocCurve_Icc`,
  `ProbabilityTheory.setIntegral_binormalRocCurve_Icc`.

## References

* Michelle Mastrianni, Rucha Deshpande, Frank W. Samuelson, Yee Lam Elim Thompson, *A
  Quantitative Framework to Predict Wait-Time Impacts Due to AI-Triage Devices in a Multi-AI,
  Multi-Disease Workflow*, arXiv:2510.27104 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace ProbabilityTheory

/-! ### Private standard-normal CDF and quantile helpers -/

private lemma continuous_cdf_stdGaussian : Continuous (cdf (gaussianReal 0 1)) :=
  Differentiable.continuous fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).differentiableAt

private lemma cdf_quantile_stdGaussian {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile u) = u :=
  Measure.cdf_quantile (gaussianReal 0 1) continuous_cdf_stdGaussian hu.1 hu.2

private lemma quantile_cdf_stdGaussian (x : ℝ) :
    (gaussianReal 0 1).quantile (cdf (gaussianReal 0 1) x) = x :=
  Measure.quantile_cdf (gaussianReal 0 1)
    ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)
    ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x,
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x⟩

private lemma strictMonoOn_quantile_stdGaussian :
    StrictMonoOn (gaussianReal 0 1).quantile (Set.Ioo 0 1) :=
  Measure.strictMonoOn_quantile (gaussianReal 0 1) continuous_cdf_stdGaussian

private lemma continuousOn_quantile_stdGaussian :
    ContinuousOn (gaussianReal 0 1).quantile (Set.Ioo 0 1) :=
  Measure.continuousOn_quantile (gaussianReal 0 1)
    ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)

private lemma quantile_one_sub_stdGaussian {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    (gaussianReal 0 1).quantile (1 - u) = -(gaussianReal 0 1).quantile u := by
  have hcdf : cdf (gaussianReal 0 1) (-(gaussianReal 0 1).quantile u) = 1 - u := by
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg, cdf_quantile_stdGaussian hu]
  rw [← hcdf, quantile_cdf_stdGaussian]

private lemma tendsto_quantile_stdGaussian_nhdsGT_zero :
    Tendsto (gaussianReal 0 1).quantile (𝓝[>] 0) atBot := by
  have h := TauCeti.Probability.tendsto_quantile_gaussianReal_nhdsGT_zero 0 1
  rw [ite_eq_right one_ne_zero] at h
  exact EReal.tendsto_coe_nhds_bot_iff.mp h

private lemma tendsto_quantile_stdGaussian_nhdsLT_one :
    Tendsto (gaussianReal 0 1).quantile (𝓝[<] 1) atTop := by
  have h := TauCeti.Probability.tendsto_quantile_gaussianReal_nhdsLT_one 0 1
  rw [ite_eq_right one_ne_zero] at h
  exact EReal.tendsto_coe_nhds_top_iff.mp h

/-! ### 1. Threshold-parametrized binormal classifier rates -/

section ThresholdRates

/-- False-positive rate (`1 - specificity`) at decision threshold `τ` under the standard-normal
negative-class score law `gaussianReal 0 1`, classifying scores in `Set.Ioi τ` as positive. -/
noncomputable def binormalFpr (τ : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Ioi τ)

/-- Unfolding formula for `binormalFpr`. -/
theorem binormalFpr_def (τ : ℝ) : binormalFpr τ = (gaussianReal 0 1).real (Set.Ioi τ) := by rfl

/-- Specificity (true-negative rate) at decision threshold `τ` under the standard-normal
negative-class score law `gaussianReal 0 1`, equal to `cdf (gaussianReal 0 1) τ`. -/
noncomputable def binormalSpec (τ : ℝ) : ℝ := cdf (gaussianReal 0 1) τ

/-- Unfolding formula for `binormalSpec`. -/
theorem binormalSpec_def (τ : ℝ) : binormalSpec τ = cdf (gaussianReal 0 1) τ := by rfl

/-- True-positive rate (sensitivity) at decision threshold `τ` under the unit-variance binormal
positive-class score law `gaussianReal d 1` with separation parameter `d`, classifying scores in
`Set.Ioi τ` as positive. -/
noncomputable def binormalTpr (d τ : ℝ) : ℝ := (gaussianReal d 1).real (Set.Ioi τ)

/-- Unfolding formula for `binormalTpr`. -/
theorem binormalTpr_def (d τ : ℝ) : binormalTpr d τ = (gaussianReal d 1).real (Set.Ioi τ) := by rfl

/-- At zero separation `d = 0`, `binormalTpr 0 τ` coincides with `binormalFpr τ`. -/
@[simp, grind =]
theorem binormalTpr_zero (τ : ℝ) : binormalTpr 0 τ = binormalFpr τ := by rfl

/-- `binormalFpr τ` equals `1 - cdf (gaussianReal 0 1) τ`. -/
theorem binormalFpr_eq_one_sub_cdf (τ : ℝ) :
    binormalFpr τ = 1 - cdf (gaussianReal 0 1) τ := by
  rw [binormalFpr_def, Measure.measureReal_Ioi_eq_one_sub_cdf]

/-- By symmetry of the standard Gaussian law, `binormalFpr τ = cdf (gaussianReal 0 1) (-τ)`. -/
theorem binormalFpr_eq_cdf_neg (τ : ℝ) :
    binormalFpr τ = cdf (gaussianReal 0 1) (-τ) := by
  rw [binormalFpr_eq_one_sub_cdf, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]

/-- Specificity and false-positive rate sum to `1` at every threshold `τ`. -/
theorem binormalSpec_add_binormalFpr (τ : ℝ) : binormalSpec τ + binormalFpr τ = 1 := by
  rw [binormalSpec_def, binormalFpr_eq_one_sub_cdf]; ring

/-- `binormalFpr τ` equals `1 - binormalSpec τ`. -/
theorem binormalFpr_eq_one_sub_binormalSpec (τ : ℝ) : binormalFpr τ = 1 - binormalSpec τ := by
  linarith [binormalSpec_add_binormalFpr τ]

/-- `binormalSpec τ` equals `1 - binormalFpr τ`. -/
theorem binormalSpec_eq_one_sub_binormalFpr (τ : ℝ) : binormalSpec τ = 1 - binormalFpr τ := by
  linarith [binormalSpec_add_binormalFpr τ]

/-- Closed-form standard-normal CDF expression for `binormalTpr`:
`binormalTpr d τ = cdf (gaussianReal 0 1) (d - τ)`. -/
theorem binormalTpr_eq_cdf (d τ : ℝ) :
    binormalTpr d τ = cdf (gaussianReal 0 1) (d - τ) := by
  simpa [binormalTpr_def] using
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf d (v := 1) one_ne_zero τ

/-- At threshold `τ = 0`, `binormalSpec 0 = 1 / 2`. -/
@[simp, grind =]
theorem binormalSpec_zero : binormalSpec 0 = 1 / 2 := by
  exact TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero

/-- At threshold `τ = 0`, `binormalFpr 0 = 1 / 2`. -/
@[simp, grind =]
theorem binormalFpr_zero : binormalFpr 0 = 1 / 2 := by
  linarith [binormalSpec_add_binormalFpr 0, binormalSpec_zero]

/-- At threshold equal to the mean separation `τ = d`, `binormalTpr d d = 1 / 2`. -/
@[simp, grind =]
theorem binormalTpr_self (d : ℝ) : binormalTpr d d = 1 / 2 := by
  rw [binormalTpr_eq_cdf, sub_self]
  exact TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero

/-- `binormalFpr τ` is strictly positive for every threshold `τ`. -/
theorem binormalFpr_pos (τ : ℝ) : 0 < binormalFpr τ := by
  rw [binormalFpr_eq_cdf_neg]
  exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-τ)

/-- `binormalFpr τ` is strictly less than `1` for every threshold `τ`. -/
theorem binormalFpr_lt_one (τ : ℝ) : binormalFpr τ < 1 := by
  rw [binormalFpr_eq_cdf_neg]
  exact TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (-τ)

/-- `binormalFpr τ` lies strictly inside `(0, 1)` for every finite threshold `τ`. -/
theorem binormalFpr_mem_Ioo (τ : ℝ) : binormalFpr τ ∈ Set.Ioo 0 1 :=
  ⟨binormalFpr_pos τ, binormalFpr_lt_one τ⟩

/-- `binormalSpec τ` is strictly positive for every threshold `τ`. -/
theorem binormalSpec_pos (τ : ℝ) : 0 < binormalSpec τ := by
  exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero τ

/-- `binormalSpec τ` is strictly less than `1` for every threshold `τ`. -/
theorem binormalSpec_lt_one (τ : ℝ) : binormalSpec τ < 1 := by
  exact TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero τ

/-- `binormalSpec τ` lies strictly inside `(0, 1)` for every finite threshold `τ`. -/
theorem binormalSpec_mem_Ioo (τ : ℝ) : binormalSpec τ ∈ Set.Ioo 0 1 :=
  ⟨binormalSpec_pos τ, binormalSpec_lt_one τ⟩

/-- `binormalTpr d τ` is strictly positive for all `d` and `τ`. -/
theorem binormalTpr_pos (d τ : ℝ) : 0 < binormalTpr d τ := by
  rw [binormalTpr_eq_cdf]
  exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (d - τ)

/-- `binormalTpr d τ` is strictly less than `1` for all `d` and `τ`. -/
theorem binormalTpr_lt_one (d τ : ℝ) : binormalTpr d τ < 1 := by
  rw [binormalTpr_eq_cdf]
  exact TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (d - τ)

/-- `binormalTpr d τ` lies strictly inside `(0, 1)` for all finite `d` and `τ`. -/
theorem binormalTpr_mem_Ioo (d τ : ℝ) : binormalTpr d τ ∈ Set.Ioo 0 1 :=
  ⟨binormalTpr_pos d τ, binormalTpr_lt_one d τ⟩

/-- `binormalSpec` is strictly increasing in the decision threshold `τ`. -/
theorem strictMono_binormalSpec : StrictMono binormalSpec := by
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

/-- `binormalFpr` is strictly decreasing in the decision threshold `τ`. -/
theorem strictAnti_binormalFpr : StrictAnti binormalFpr := fun _ _ h ↦ by
  rw [binormalFpr_eq_cdf_neg, binormalFpr_eq_cdf_neg]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (neg_lt_neg h)

/-- `binormalTpr d` is strictly decreasing in the decision threshold `τ`. -/
theorem strictAnti_binormalTpr (d : ℝ) : StrictAnti (binormalTpr d) := fun _ _ h ↦ by
  rw [binormalTpr_eq_cdf, binormalTpr_eq_cdf]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (sub_lt_sub_left h d)

/-- At any fixed threshold `τ`, `binormalTpr d τ` is strictly increasing in the separation `d`. -/
theorem strictMono_binormalTpr_sep (τ : ℝ) : StrictMono (fun d ↦ binormalTpr d τ) :=
  fun _ _ h ↦ by
    dsimp only
    rw [binormalTpr_eq_cdf, binormalTpr_eq_cdf]
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (sub_lt_sub_right h τ)

/-- `binormalSpec` is continuous on `ℝ`. -/
theorem continuous_binormalSpec : Continuous binormalSpec := by
  exact continuous_cdf_stdGaussian

/-- `binormalFpr` is continuous on `ℝ`. -/
theorem continuous_binormalFpr : Continuous binormalFpr := by
  rw [funext binormalFpr_eq_cdf_neg]
  exact continuous_cdf_stdGaussian.comp continuous_neg

/-- `binormalTpr d` is continuous in the threshold on `ℝ`. -/
theorem continuous_binormalTpr (d : ℝ) : Continuous (binormalTpr d) := by
  rw [funext (binormalTpr_eq_cdf d)]
  exact continuous_cdf_stdGaussian.comp (continuous_const.sub continuous_id)

/-- As `τ → +∞`, `binormalSpec τ → 1`. -/
theorem tendsto_binormalSpec_atTop : Tendsto binormalSpec atTop (𝓝 1) := by
  exact tendsto_cdf_atTop (gaussianReal 0 1)

/-- As `τ → -∞`, `binormalSpec τ → 0`. -/
theorem tendsto_binormalSpec_atBot : Tendsto binormalSpec atBot (𝓝 0) := by
  exact tendsto_cdf_atBot (gaussianReal 0 1)

/-- As `τ → +∞`, `binormalFpr τ → 0`. -/
theorem tendsto_binormalFpr_atTop : Tendsto binormalFpr atTop (𝓝 0) := by
  rw [funext binormalFpr_eq_cdf_neg]
  exact (tendsto_cdf_atBot (gaussianReal 0 1)).comp tendsto_neg_atTop_atBot

/-- As `τ → -∞`, `binormalFpr τ → 1`. -/
theorem tendsto_binormalFpr_atBot : Tendsto binormalFpr atBot (𝓝 1) := by
  rw [funext binormalFpr_eq_cdf_neg]
  exact (tendsto_cdf_atTop (gaussianReal 0 1)).comp tendsto_neg_atBot_atTop

/-- As `τ → +∞`, `binormalTpr d τ → 0`. -/
theorem tendsto_binormalTpr_atTop (d : ℝ) : Tendsto (binormalTpr d) atTop (𝓝 0) := by
  rw [funext (binormalTpr_eq_cdf d)]
  have hsub : Tendsto (fun τ : ℝ ↦ d - τ) atTop atBot := by
    simpa only [sub_eq_add_neg] using
      tendsto_atBot_add_const_left atTop d tendsto_neg_atTop_atBot
  exact (tendsto_cdf_atBot (gaussianReal 0 1)).comp hsub

/-- As `τ → -∞`, `binormalTpr d τ → 1`. -/
theorem tendsto_binormalTpr_atBot (d : ℝ) : Tendsto (binormalTpr d) atBot (𝓝 1) := by
  rw [funext (binormalTpr_eq_cdf d)]
  have hsub : Tendsto (fun τ : ℝ ↦ d - τ) atBot atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_left atBot d tendsto_neg_atBot_atTop
  exact (tendsto_cdf_atTop (gaussianReal 0 1)).comp hsub

end ThresholdRates

/-! ### 2. FPR-parametrized binormal ROC curve on `[0, 1]` -/

section BinormalRocCurve

/-- Unit-variance binormal ROC curve `u ↦ Φ(d + Φ⁻¹(u))` with separation parameter `d : ℝ`,
clamped to `0` for `u ≤ 0` and to `1` for `1 ≤ u` so that it extends continuously to `ℝ` and maps
`[0, 1]` onto `[0, 1]`. -/
noncomputable def binormalRocCurve (d u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if 1 ≤ u then 1 else
    cdf (gaussianReal 0 1) (d + (gaussianReal 0 1).quantile u)

/-- Unfolding formula for `binormalRocCurve`. -/
theorem binormalRocCurve_def (d u : ℝ) :
    binormalRocCurve d u =
      if u ≤ 0 then 0 else if 1 ≤ u then 1 else
        cdf (gaussianReal 0 1) (d + (gaussianReal 0 1).quantile u) := by rfl

/-- For `u ≤ 0`, `binormalRocCurve d u = 0`. -/
theorem binormalRocCurve_of_nonpos (d : ℝ) {u : ℝ} (hu : u ≤ 0) :
    binormalRocCurve d u = 0 := by
  rw [binormalRocCurve_def, ite_eq_left hu]

/-- Left ROC boundary condition: `binormalRocCurve d 0 = 0`. -/
@[simp, grind =]
theorem binormalRocCurve_zero (d : ℝ) : binormalRocCurve d 0 = 0 :=
  binormalRocCurve_of_nonpos d le_rfl

/-- For `1 ≤ u`, `binormalRocCurve d u = 1`. -/
theorem binormalRocCurve_of_one_le (d : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    binormalRocCurve d u = 1 := by
  have hnot : ¬u ≤ 0 := not_le.mpr (zero_lt_one.trans_le hu)
  rw [binormalRocCurve_def, ite_eq_right hnot, ite_eq_left hu]

/-- Right ROC boundary condition: `binormalRocCurve d 1 = 1`. -/
@[simp, grind =]
theorem binormalRocCurve_one (d : ℝ) : binormalRocCurve d 1 = 1 :=
  binormalRocCurve_of_one_le d le_rfl

/-- On the open interval `u ∈ (0, 1)`, `binormalRocCurve d u` evaluates to
`cdf (gaussianReal 0 1) (d + (gaussianReal 0 1).quantile u)`. -/
theorem binormalRocCurve_of_mem_Ioo (d : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    binormalRocCurve d u = cdf (gaussianReal 0 1) (d + (gaussianReal 0 1).quantile u) := by
  rw [binormalRocCurve_def, ite_eq_right (not_le.mpr hu.1), ite_eq_right (not_le.mpr hu.2)]

/-- `binormalRocCurve d u` is nonnegative for all `d` and `u`. -/
theorem binormalRocCurve_nonneg (d u : ℝ) : 0 ≤ binormalRocCurve d u := by
  rw [binormalRocCurve_def]
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact cdf_nonneg (gaussianReal 0 1) _

/-- `binormalRocCurve d u` is bounded above by `1` for all `d` and `u`. -/
theorem binormalRocCurve_le_one (d u : ℝ) : binormalRocCurve d u ≤ 1 := by
  rw [binormalRocCurve_def]
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact cdf_le_one (gaussianReal 0 1) _

/-- `binormalRocCurve d u` takes values in `[0, 1]` for all `d` and `u`. -/
theorem binormalRocCurve_mem_Icc (d u : ℝ) : binormalRocCurve d u ∈ Set.Icc 0 1 :=
  ⟨binormalRocCurve_nonneg d u, binormalRocCurve_le_one d u⟩

/-- For any interior false-positive rate `u ∈ (0, 1)`, `binormalRocCurve d u` lies strictly inside
`(0, 1)`. -/
theorem binormalRocCurve_mem_Ioo (d : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    binormalRocCurve d u ∈ Set.Ioo 0 1 := by
  rw [binormalRocCurve_of_mem_Ioo d hu]
  exact ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _,
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _⟩

/-- Exact threshold parameterization of the binormal ROC curve: evaluating `binormalRocCurve d` at
`binormalFpr τ` recovers `binormalTpr d τ` for every separation `d` and threshold `τ`. -/
@[simp, grind =]
theorem binormalRocCurve_binormalFpr (d τ : ℝ) :
    binormalRocCurve d (binormalFpr τ) = binormalTpr d τ := by
  rw [binormalRocCurve_of_mem_Ioo d (binormalFpr_mem_Ioo τ), binormalFpr_eq_cdf_neg,
    quantile_cdf_stdGaussian (-τ), ← sub_eq_add_neg, ← binormalTpr_eq_cdf]

/-- At zero separation `d = 0`, the binormal ROC curve reduces to the chance diagonal `u ↦ u` on
`[0, 1]`. -/
theorem binormalRocCurve_zero_sep {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    binormalRocCurve 0 u = u := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · exact binormalRocCurve_zero 0
  · rcases lt_or_eq_of_le hu.2 with hu1 | rfl
    · rw [binormalRocCurve_of_mem_Ioo 0 ⟨hu0, hu1⟩, zero_add, cdf_quantile_stdGaussian ⟨hu0, hu1⟩]
    · exact binormalRocCurve_one 0

/-- At any interior false-positive rate `u ∈ (0, 1)`, `binormalRocCurve d u` is strictly increasing
in the separation parameter `d`. -/
theorem strictMono_binormalRocCurve_sep {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    StrictMono (fun d ↦ binormalRocCurve d u) := fun _ _ hd ↦ by
  dsimp only
  rw [binormalRocCurve_of_mem_Ioo _ hu, binormalRocCurve_of_mem_Ioo _ hu]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith)

/-- For every `u : ℝ`, `binormalRocCurve d u` is monotone in the separation parameter `d`. -/
theorem monotone_binormalRocCurve_sep (u : ℝ) :
    Monotone (fun d ↦ binormalRocCurve d u) := fun d₁ d₂ hd ↦ by
  dsimp only
  by_cases hu0 : u ≤ 0
  · rw [binormalRocCurve_of_nonpos d₁ hu0, binormalRocCurve_of_nonpos d₂ hu0]
  · by_cases hu1 : 1 ≤ u
    · rw [binormalRocCurve_of_one_le d₁ hu1, binormalRocCurve_of_one_le d₂ hu1]
    · exact (strictMono_binormalRocCurve_sep ⟨not_le.mp hu0, not_le.mp hu1⟩).monotone hd

/-- Above-chance dominance: for positive separation `0 < d` and interior false-positive rate
`u ∈ (0, 1)`, the binormal ROC curve lies strictly above the diagonal
(`u < binormalRocCurve d u`). -/
theorem lt_binormalRocCurve_of_pos {d u : ℝ} (hd : 0 < d) (hu : u ∈ Set.Ioo 0 1) :
    u < binormalRocCurve d u :=
  calc
    u = binormalRocCurve 0 u := (binormalRocCurve_zero_sep ⟨hu.1.le, hu.2.le⟩).symm
    _ < binormalRocCurve d u := strictMono_binormalRocCurve_sep hu hd

/-- At any interior false-positive rate `u ∈ (0, 1)`, `u < binormalRocCurve d u` if and only if
`0 < d`. -/
theorem lt_binormalRocCurve_iff {d u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    u < binormalRocCurve d u ↔ 0 < d := by
  conv_lhs => lhs; rw [← binormalRocCurve_zero_sep ⟨hu.1.le, hu.2.le⟩]
  exact (strictMono_binormalRocCurve_sep hu).lt_iff_lt

/-- `binormalRocCurve d` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_binormalRocCurve (d : ℝ) :
    StrictMonoOn (binormalRocCurve d) (Set.Icc 0 1) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  rcases eq_or_lt_of_le hu₁.1 with rfl | hu₁0
  · rw [binormalRocCurve_zero]
    rcases lt_or_eq_of_le hu₂.2 with hu₂1 | rfl
    · exact (binormalRocCurve_mem_Ioo d ⟨hlt, hu₂1⟩).1
    · rw [binormalRocCurve_one]; exact zero_lt_one
  · rcases lt_or_eq_of_le hu₂.2 with hu₂1 | rfl
    · have h₁ : u₁ ∈ Set.Ioo 0 1 := ⟨hu₁0, hlt.trans hu₂1⟩
      have h₂ : u₂ ∈ Set.Ioo 0 1 := ⟨hu₁0.trans hlt, hu₂1⟩
      rw [binormalRocCurve_of_mem_Ioo d h₁, binormalRocCurve_of_mem_Ioo d h₂]
      exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
        (by linarith [strictMonoOn_quantile_stdGaussian h₁ h₂ hlt])
    · rw [binormalRocCurve_one]
      exact (binormalRocCurve_mem_Ioo d ⟨hu₁0, hlt⟩).2

/-- `binormalRocCurve d` is monotone on all of `ℝ`. -/
theorem monotone_binormalRocCurve (d : ℝ) : Monotone (binormalRocCurve d) := by
  intro u₁ u₂ hle
  rcases le_or_gt u₁ 0 with hu₁0 | hu₁0
  · rw [binormalRocCurve_of_nonpos d hu₁0]
    exact binormalRocCurve_nonneg d u₂
  · rcases le_or_gt 1 u₂ with hu₂1 | hu₂1
    · rw [binormalRocCurve_of_one_le d hu₂1]
      exact binormalRocCurve_le_one d u₁
    · exact (strictMonoOn_binormalRocCurve d).monotoneOn
        ⟨hu₁0.le, hle.trans hu₂1.le⟩ ⟨(hu₁0.trans_le hle).le, hu₂1.le⟩ hle

/-- `binormalRocCurve d` is globally continuous on `ℝ` (including at the boundary false-positive
rates `u = 0` and `u = 1`). -/
theorem continuous_binormalRocCurve (d : ℝ) : Continuous (binormalRocCurve d) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rcases lt_trichotomy u₀ 0 with hu₀ | rfl | hu₀
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds hu₀] with u hu
    exact (binormalRocCurve_of_nonpos d hu.le).symm
  · rw [continuousAt_iff_continuous_left'_right']
    constructor
    · exact (continuousWithinAt_const (b := (0 : ℝ))).congr
        (fun _ (hu : _ < 0) ↦ binormalRocCurve_of_nonpos d hu.le) (binormalRocCurve_zero d)
    · rw [ContinuousWithinAt, binormalRocCurve_zero]
      have hshift : Tendsto (fun u ↦ d + (gaussianReal 0 1).quantile u) (𝓝[>] 0) atBot :=
        tendsto_atBot_add_const_left _ d tendsto_quantile_stdGaussian_nhdsGT_zero
      refine ((tendsto_cdf_atBot (gaussianReal 0 1)).comp hshift).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
      exact (binormalRocCurve_of_mem_Ioo d hu).symm
  · rcases lt_trichotomy u₀ 1 with hu₁ | rfl | hu₁
    · have hcont : ContinuousOn
          (fun u ↦ cdf (gaussianReal 0 1) (d + (gaussianReal 0 1).quantile u)) (Set.Ioo 0 1) :=
        continuous_cdf_stdGaussian.comp_continuousOn
          (continuousOn_const.add continuousOn_quantile_stdGaussian)
      refine (hcont.continuousAt (Ioo_mem_nhds hu₀ hu₁)).congr ?_
      filter_upwards [Ioo_mem_nhds hu₀ hu₁] with u hu
      exact (binormalRocCurve_of_mem_Ioo d hu).symm
    · rw [continuousAt_iff_continuous_left'_right']
      constructor
      · rw [ContinuousWithinAt, binormalRocCurve_one]
        have hshift : Tendsto (fun u ↦ d + (gaussianReal 0 1).quantile u) (𝓝[<] 1) atTop :=
          tendsto_atTop_add_const_left _ d tendsto_quantile_stdGaussian_nhdsLT_one
        refine ((tendsto_cdf_atTop (gaussianReal 0 1)).comp hshift).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
        exact (binormalRocCurve_of_mem_Ioo d hu).symm
      · exact (continuousWithinAt_const (b := (1 : ℝ))).congr
          (fun _ (hu : 1 < _) ↦ binormalRocCurve_of_one_le d hu.le) (binormalRocCurve_one d)
    · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
      filter_upwards [Ioi_mem_nhds hu₁] with u hu
      exact (binormalRocCurve_of_one_le d hu.le).symm

/-- `binormalRocCurve d` is continuous on `[0, 1]`. -/
theorem continuousOn_binormalRocCurve (d : ℝ) :
    ContinuousOn (binormalRocCurve d) (Set.Icc 0 1) :=
  (continuous_binormalRocCurve d).continuousOn

end BinormalRocCurve

/-! ### 3. Single-point `(se₀, sp₀)` calibration -/

section Calibration

/-- Calibrated decision threshold `τ = Φ⁻¹(sp₀)` achieving target specificity `sp₀ ∈ (0, 1)` under
the unit-variance binormal model. -/
noncomputable def binormalCalibThresh (sp₀ : ℝ) : ℝ := (gaussianReal 0 1).quantile sp₀

/-- Unfolding formula for `binormalCalibThresh`. -/
theorem binormalCalibThresh_def (sp₀ : ℝ) :
    binormalCalibThresh sp₀ = (gaussianReal 0 1).quantile sp₀ := by rfl

/-- Calibrated separation parameter `d = Φ⁻¹(se₀) + Φ⁻¹(sp₀)` achieving target sensitivity
`se₀ ∈ (0, 1)` and specificity `sp₀ ∈ (0, 1)` under the unit-variance binormal model. -/
noncomputable def binormalCalibSep (se₀ sp₀ : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile se₀ + (gaussianReal 0 1).quantile sp₀

/-- Unfolding formula for `binormalCalibSep`. -/
theorem binormalCalibSep_def (se₀ sp₀ : ℝ) :
    binormalCalibSep se₀ sp₀ =
      (gaussianReal 0 1).quantile se₀ + (gaussianReal 0 1).quantile sp₀ := by rfl

/-- Symmetry of `binormalCalibSep` in sensitivity and specificity. -/
theorem binormalCalibSep_comm (se₀ sp₀ : ℝ) :
    binormalCalibSep se₀ sp₀ = binormalCalibSep sp₀ se₀ := by
  rw [binormalCalibSep_def, binormalCalibSep_def, add_comm]

/-- For `sp₀ ∈ (0, 1)`, `binormalSpec` at `binormalCalibThresh sp₀` recovers `sp₀`. -/
theorem binormalSpec_binormalCalibThresh {sp₀ : ℝ} (hsp : sp₀ ∈ Set.Ioo 0 1) :
    binormalSpec (binormalCalibThresh sp₀) = sp₀ := by
  rw [binormalSpec_def, binormalCalibThresh_def, cdf_quantile_stdGaussian hsp]

/-- For `sp₀ ∈ (0, 1)`, `binormalFpr` at `binormalCalibThresh sp₀` equals `1 - sp₀`. -/
theorem binormalFpr_binormalCalibThresh {sp₀ : ℝ} (hsp : sp₀ ∈ Set.Ioo 0 1) :
    binormalFpr (binormalCalibThresh sp₀) = 1 - sp₀ := by
  rw [binormalFpr_eq_one_sub_binormalSpec, binormalSpec_binormalCalibThresh hsp]

/-- For `se₀ ∈ (0, 1)` and any `sp₀`, `binormalTpr` at `(binormalCalibSep se₀ sp₀,
binormalCalibThresh sp₀)` recovers `se₀`. -/
theorem binormalTpr_binormalCalibSep_binormalCalibThresh {se₀ : ℝ}
    (hse : se₀ ∈ Set.Ioo 0 1) (sp₀ : ℝ) :
    binormalTpr (binormalCalibSep se₀ sp₀) (binormalCalibThresh sp₀) = se₀ := by
  rw [binormalTpr_eq_cdf, binormalCalibSep_def, binormalCalibThresh_def, add_sub_cancel_right,
    cdf_quantile_stdGaussian hse]

/-- For `(se₀, sp₀) ∈ (0, 1) × (0, 1)`, the calibrated binormal ROC curve passes directly through
the operating point `(1 - sp₀, se₀)`. -/
theorem binormalRocCurve_binormalCalibSep_one_sub {se₀ sp₀ : ℝ}
    (hse : se₀ ∈ Set.Ioo 0 1) (hsp : sp₀ ∈ Set.Ioo 0 1) :
    binormalRocCurve (binormalCalibSep se₀ sp₀) (1 - sp₀) = se₀ := by
  rw [← binormalFpr_binormalCalibThresh hsp, binormalRocCurve_binormalFpr,
    binormalTpr_binormalCalibSep_binormalCalibThresh hse sp₀]

/-- Existence and uniqueness of single-point binormal calibration: for any interior operating point
`se₀ ∈ (0, 1)` and `sp₀ ∈ (0, 1)`, `(d, τ)` achieves `binormalTpr d τ = se₀` and
`binormalSpec τ = sp₀` if and only if `d = binormalCalibSep se₀ sp₀` and
`τ = binormalCalibThresh sp₀`. -/
theorem eq_binormalCalib_iff {d τ se₀ sp₀ : ℝ}
    (hse : se₀ ∈ Set.Ioo 0 1) (hsp : sp₀ ∈ Set.Ioo 0 1) :
    binormalTpr d τ = se₀ ∧ binormalSpec τ = sp₀ ↔
      d = binormalCalibSep se₀ sp₀ ∧ τ = binormalCalibThresh sp₀ := by
  constructor
  · rintro ⟨htpr, hspec⟩
    have hτ : τ = binormalCalibThresh sp₀ := by
      rw [binormalCalibThresh_def, ← hspec, binormalSpec_def, quantile_cdf_stdGaussian]
    have hd_sub : d - τ = (gaussianReal 0 1).quantile se₀ := by
      rw [← htpr, binormalTpr_eq_cdf, quantile_cdf_stdGaussian]
    exact ⟨by rw [binormalCalibSep_def, ← hd_sub, hτ, binormalCalibThresh_def]; ring, hτ⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨binormalTpr_binormalCalibSep_binormalCalibThresh hse sp₀,
      binormalSpec_binormalCalibThresh hsp⟩

/-- Uniqueness of the calibrated ROC curve parameter: for `se₀ ∈ (0, 1)` and `sp₀ ∈ (0, 1)`,
`binormalRocCurve d (1 - sp₀) = se₀` holds if and only if `d = binormalCalibSep se₀ sp₀`. -/
theorem binormalRocCurve_one_sub_eq_iff {d se₀ sp₀ : ℝ}
    (hse : se₀ ∈ Set.Ioo 0 1) (hsp : sp₀ ∈ Set.Ioo 0 1) :
    binormalRocCurve d (1 - sp₀) = se₀ ↔ d = binormalCalibSep se₀ sp₀ := by
  have hu : 1 - sp₀ ∈ Set.Ioo 0 1 := ⟨by linarith [hsp.2], by linarith [hsp.1]⟩
  refine ⟨fun h ↦ (strictMono_binormalRocCurve_sep hu).injective
    (h.trans (binormalRocCurve_binormalCalibSep_one_sub hse hsp).symm),
    fun h ↦ h ▸ binormalRocCurve_binormalCalibSep_one_sub hse hsp⟩

/-- Youden-index positivity characterization: for `se₀ ∈ (0, 1)` and `sp₀ ∈ (0, 1)`, the calibrated
binormal separation `binormalCalibSep se₀ sp₀` is strictly positive if and only if
`1 < se₀ + sp₀` (equivalently, positive Youden index `se₀ + sp₀ - 1 > 0`). -/
theorem binormalCalibSep_pos_iff {se₀ sp₀ : ℝ}
    (hse : se₀ ∈ Set.Ioo 0 1) (hsp : sp₀ ∈ Set.Ioo 0 1) :
    0 < binormalCalibSep se₀ sp₀ ↔ 1 < se₀ + sp₀ := by
  have h1sp : 1 - sp₀ ∈ Set.Ioo 0 1 := ⟨by linarith [hsp.2], by linarith [hsp.1]⟩
  rw [binormalCalibSep_def]
  calc
    0 < (gaussianReal 0 1).quantile se₀ + (gaussianReal 0 1).quantile sp₀
        ↔ -(gaussianReal 0 1).quantile sp₀ < (gaussianReal 0 1).quantile se₀ := by
          constructor <;> intro h <;> linarith
    _ ↔ (gaussianReal 0 1).quantile (1 - sp₀) < (gaussianReal 0 1).quantile se₀ := by
          rw [quantile_one_sub_stdGaussian hsp]
    _ ↔ 1 - sp₀ < se₀ := strictMonoOn_quantile_stdGaussian.lt_iff_lt h1sp hse
    _ ↔ 1 < se₀ + sp₀ := by constructor <;> intro h <;> linarith

/-- For `se₀ ∈ (0, 1)` and `sp₀ ∈ (0, 1)`, `binormalCalibSep se₀ sp₀ = 0` if and only if the
operating point lies on the chance diagonal (`se₀ + sp₀ = 1`). -/
theorem binormalCalibSep_eq_zero_iff {se₀ sp₀ : ℝ}
    (hse : se₀ ∈ Set.Ioo 0 1) (hsp : sp₀ ∈ Set.Ioo 0 1) :
    binormalCalibSep se₀ sp₀ = 0 ↔ se₀ + sp₀ = 1 := by
  have h1sp : 1 - sp₀ ∈ Set.Ioo 0 1 := ⟨by linarith [hsp.2], by linarith [hsp.1]⟩
  rw [binormalCalibSep_def]
  calc
    (gaussianReal 0 1).quantile se₀ + (gaussianReal 0 1).quantile sp₀ = 0
        ↔ (gaussianReal 0 1).quantile se₀ = -(gaussianReal 0 1).quantile sp₀ := by
          constructor <;> intro h <;> linarith
    _ ↔ (gaussianReal 0 1).quantile se₀ = (gaussianReal 0 1).quantile (1 - sp₀) := by
          rw [quantile_one_sub_stdGaussian hsp]
    _ ↔ se₀ = 1 - sp₀ := strictMonoOn_quantile_stdGaussian.injOn.eq_iff hse h1sp
    _ ↔ se₀ + sp₀ = 1 := by constructor <;> intro h <;> linarith

/-- `binormalCalibThresh` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_binormalCalibThresh : StrictMonoOn binormalCalibThresh (Set.Ioo 0 1) := by
  exact strictMonoOn_quantile_stdGaussian

/-- `binormalCalibSep` is strictly increasing in sensitivity `se₀` on `(0, 1)`. -/
theorem strictMonoOn_binormalCalibSep_left (sp₀ : ℝ) :
    StrictMonoOn (fun se₀ ↦ binormalCalibSep se₀ sp₀) (Set.Ioo 0 1) :=
  fun _ ha _ hb hab ↦ by
    dsimp only; rw [binormalCalibSep_def, binormalCalibSep_def]
    linarith [strictMonoOn_quantile_stdGaussian ha hb hab]

/-- `binormalCalibSep` is strictly increasing in specificity `sp₀` on `(0, 1)`. -/
theorem strictMonoOn_binormalCalibSep_right (se₀ : ℝ) :
    StrictMonoOn (binormalCalibSep se₀) (Set.Ioo 0 1) :=
  fun _ ha _ hb hab ↦ by
    rw [binormalCalibSep_def, binormalCalibSep_def]
    linarith [strictMonoOn_quantile_stdGaussian ha hb hab]

/-- Joint strict monotonicity of `binormalCalibSep` when both sensitivity and specificity strictly
increase inside `(0, 1)`. -/
theorem binormalCalibSep_lt_binormalCalibSep {se₁ se₂ sp₁ sp₂ : ℝ}
    (hse₁ : se₁ ∈ Set.Ioo 0 1) (hse₂ : se₂ ∈ Set.Ioo 0 1)
    (hsp₁ : sp₁ ∈ Set.Ioo 0 1) (hsp₂ : sp₂ ∈ Set.Ioo 0 1)
    (hse : se₁ < se₂) (hsp : sp₁ < sp₂) :
    binormalCalibSep se₁ sp₁ < binormalCalibSep se₂ sp₂ := by
  rw [binormalCalibSep_def, binormalCalibSep_def]
  exact add_lt_add (strictMonoOn_quantile_stdGaussian hse₁ hse₂ hse)
    (strictMonoOn_quantile_stdGaussian hsp₁ hsp₂ hsp)

end Calibration

/-! ### 4. Distributional Mann--Whitney--Wilcoxon AUC bridge and benchmarks -/

section DistributionalAucBridge

/-- Exact closed-form Mann--Whitney--Wilcoxon AUC for the unit-variance binormal model:
`distributionalAuc (gaussianReal d 1) (gaussianReal 0 1) = cdf (gaussianReal 0 1) (d / √2)`. -/
theorem distributionalAuc_gaussianReal_binormal (d : ℝ) :
    distributionalAuc (gaussianReal d 1) (gaussianReal 0 1) =
      cdf (gaussianReal 0 1) (d / √2) := by
  rw [distributionalAuc_eq_measureReal_lt_add_half_eq]
  let φ : ℝ × ℝ → ℝ := fun p ↦ p.1 - p.2
  have hφ : Measurable φ := by fun_prop
  have hmap : ((gaussianReal d 1).prod (gaussianReal 0 1)).map φ = gaussianReal d 2 := by
    have hconv : ((gaussianReal d 1).prod (gaussianReal 0 1)).map φ =
        (gaussianReal d 1) ∗ ((gaussianReal 0 1).map (fun y ↦ -y)) := by
      rw [Measure.conv]
      conv_rhs => rw [← Measure.map_id (μ := gaussianReal d 1)]
      rw [Measure.map_prod_map _ _ measurable_id measurable_neg,
        Measure.map_map (by fun_prop) (by fun_prop)]
      exact congrArg (fun f ↦ Measure.map f ((gaussianReal d 1).prod (gaussianReal 0 1)))
        (funext fun p : ℝ × ℝ ↦ sub_eq_add_neg p.1 p.2)
    rw [hconv, gaussianReal_map_neg, neg_zero, gaussianReal_conv_gaussianReal, add_zero]
    norm_num
  have hlt_set : {p : ℝ × ℝ | p.2 < p.1} = φ ⁻¹' Set.Ioi 0 := by ext p; simp [φ, sub_pos]
  have heq_set : {p : ℝ × ℝ | p.2 = p.1} = φ ⁻¹' ({0} : Set ℝ) := by
    ext p; simp [φ, sub_eq_zero, eq_comm]
  have hlt_meas :
      ((gaussianReal d 1).prod (gaussianReal 0 1)).real {p : ℝ × ℝ | p.2 < p.1} =
        (gaussianReal d 2).real (Set.Ioi 0) := by
    rw [hlt_set, ← map_measureReal_apply hφ measurableSet_Ioi, hmap]
  have heq_meas :
      ((gaussianReal d 1).prod (gaussianReal 0 1)).real {p : ℝ × ℝ | p.2 = p.1} = 0 := by
    rw [heq_set, ← map_measureReal_apply hφ (measurableSet_singleton 0), hmap]
    have := nullSingletonClass_gaussianReal (μ := d) (v := 2) two_ne_zero
    simp [measureReal_def]
  rw [hlt_meas, heq_meas, mul_zero, add_zero,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf d (v := 2) two_ne_zero 0, sub_zero,
    NNReal.coe_ofNat]

/-- `distributionalAuc (gaussianReal d 1) (gaussianReal 0 1)` is strictly increasing in the
separation parameter `d`. -/
theorem strictMono_distributionalAuc_gaussianReal :
    StrictMono (fun d ↦ distributionalAuc (gaussianReal d 1) (gaussianReal 0 1)) := by
  intro d₁ d₂ hd
  dsimp only
  rw [distributionalAuc_gaussianReal_binormal, distributionalAuc_gaussianReal_binormal]
  have hsqrt : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
    (div_lt_div_of_pos_right hd hsqrt)

/-- `distributionalAuc (gaussianReal d 1) (gaussianReal 0 1)` lies strictly inside `(0, 1)` for
every separation `d`. -/
theorem distributionalAuc_gaussianReal_mem_Ioo (d : ℝ) :
    distributionalAuc (gaussianReal d 1) (gaussianReal 0 1) ∈ Set.Ioo 0 1 := by
  rw [distributionalAuc_gaussianReal_binormal]
  exact ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _,
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _⟩

/-- The binormal distributional AUC strictly exceeds the chance level `1 / 2` if and only if the
separation `d` is strictly positive. -/
theorem one_half_lt_distributionalAuc_gaussianReal_iff {d : ℝ} :
    1 / 2 < distributionalAuc (gaussianReal d 1) (gaussianReal 0 1) ↔ 0 < d := by
  rw [← distributionalAuc_self (gaussianReal 0 1)]
  exact strictMono_distributionalAuc_gaussianReal.lt_iff_lt

/-- `binormalRocCurve d` is Lebesgue integrable on `[0, 1]`. -/
theorem integrableOn_binormalRocCurve_Icc (d : ℝ) :
    IntegrableOn (binormalRocCurve d) (Set.Icc 0 1) volume :=
  (continuous_binormalRocCurve d).continuousOn.integrableOn_compact isCompact_Icc

/-- Geometric area under the binormal ROC curve over `[0, 1]` equals the Mann--Whitney--Wilcoxon
distributional AUC `distributionalAuc (gaussianReal d 1) (gaussianReal 0 1)`. -/
theorem setIntegral_binormalRocCurve_Icc (d : ℝ) :
    (∫ u in Set.Icc 0 1, binormalRocCurve d u) =
      distributionalAuc (gaussianReal d 1) (gaussianReal 0 1) := by
  rw [integral_Icc_eq_integral_Ioo]
  have hcongr : EqOn (binormalRocCurve d)
      (fun u ↦ cdf (gaussianReal 0 1) (d + (gaussianReal 0 1).quantile u)) (Set.Ioo 0 1) :=
    fun _ hu ↦ binormalRocCurve_of_mem_Ioo d hu
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
  have hmap_u : (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (gaussianReal 0 1).quantile =
      gaussianReal 0 1 :=
    Measure.map_quantile_volume_Ioo (gaussianReal 0 1)
  let f : ℝ → ℝ := fun z ↦ cdf (gaussianReal 0 1) (d + z)
  have h_inv_ts :
      (∫ u in Set.Ioo 0 1, f ((gaussianReal 0 1).quantile u)) =
        ∫ z, f z ∂(gaussianReal 0 1) := by
    conv_rhs => rw [← hmap_u]
    have hf_meas : AEStronglyMeasurable f (gaussianReal 0 1) :=
      (continuous_cdf_stdGaussian.comp (continuous_const.add continuous_id)).aestronglyMeasurable
    exact (integral_map (by fun_prop) (by rwa [hmap_u])).symm
  have hneg : (gaussianReal 0 1).map (fun y : ℝ ↦ -y) = gaussianReal 0 1 := by
    simpa only [neg_zero] using gaussianReal_map_neg (μ := 0) (v := 1)
  have h_flip :
      (∫ z, f z ∂(gaussianReal 0 1)) =
        ∫ y, cdf (gaussianReal 0 1) (d - y) ∂(gaussianReal 0 1) := by
    conv_lhs => rw [← hneg]
    have hmeas : AEStronglyMeasurable f (gaussianReal 0 1) :=
      (continuous_cdf_stdGaussian.comp (continuous_const.add continuous_id)).aestronglyMeasurable
    rw [integral_map measurable_neg.aemeasurable (by rwa [hneg])]
    simp only [f, ← sub_eq_add_neg]
  have h_conv :
      (∫ y, cdf (gaussianReal 0 1) (d - y) ∂(gaussianReal 0 1)) =
        cdf (gaussianReal 0 1) (d / √2) := by
    rw [← Measure.cdf_conv (gaussianReal 0 1) (gaussianReal 0 1) d,
      gaussianReal_conv_gaussianReal, add_zero, (by norm_num : (1 : ℝ≥0) + 1 = 2),
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 two_ne_zero d, sub_zero,
      NNReal.coe_ofNat]
  change (∫ u in Set.Ioo 0 1, f ((gaussianReal 0 1).quantile u)) = _
  rw [h_inv_ts, h_flip, h_conv, distributionalAuc_gaussianReal_binormal]

/-- Concrete diagonal benchmark: calibrating at `(1 / 2, 1 / 2)` yields zero separation. -/
theorem binormalCalibSep_one_half : binormalCalibSep (1 / 2) (1 / 2) = 0 :=
  (binormalCalibSep_eq_zero_iff (by norm_num) (by norm_num)).mpr (by norm_num)

/-- Concrete above-chance benchmark: calibrating at `(3 / 4, 3 / 4)` yields strictly positive
separation. -/
theorem binormalCalibSep_three_fourths_pos : 0 < binormalCalibSep (3 / 4) (3 / 4) :=
  (binormalCalibSep_pos_iff (by norm_num) (by norm_num)).mpr (by norm_num)

/-- Concrete AUC benchmark: at unit separation `d = 1`, the binormal distributional AUC strictly
exceeds `1 / 2`. -/
theorem one_half_lt_distributionalAuc_gaussianReal_one :
    1 / 2 < distributionalAuc (gaussianReal 1 1) (gaussianReal 0 1) :=
  one_half_lt_distributionalAuc_gaussianReal_iff.mpr zero_lt_one

end DistributionalAucBridge

end ProbabilityTheory
