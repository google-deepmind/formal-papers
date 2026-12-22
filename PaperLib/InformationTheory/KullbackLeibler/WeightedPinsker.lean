module

public import PaperLib.InformationTheory.KullbackLeibler.Transport
public import PaperLib.MeasureTheory.OptimalTransport.WeightedVariation
public import PaperLib.Probability.MarkovProcess.WeightedErgodicity

import PaperLib.InformationTheory.KullbackLeibler.ConditionalPinsker
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Bolley–Villani Weighted Pinsker Inequality and Gaussian Transport–Entropy Bounds

This module proves the equivalence between the Hahn–Jordan weighted $f$-variation distance
(`MeasureTheory.efVariationDist`, `MeasureTheory.fVariationDist`) and the dual observable weighted
total-variation distance (`ProbabilityTheory.weightedTVDist`) for integrable nonnegative weights,
establishes the Radon–Nikodym `L¹(μ)` integral representation `∫ φ * |dν/dμ - 1| dμ` when `ν ≪ μ`,
and proves the Bolley–Villani weighted Pinsker inequality under an exponential-square moment
condition `∫ exp(φ²) dμ < ∞`.

Combining the weighted Pinsker inequality with the `1`-Wasserstein comparison bound yields the
Bolley–Villani sufficient condition for Marton's `L¹` transportation–entropy inequality `T₁(c)`
under Gaussian-tail integrability `∫ exp(α dist(x, x₀)²) dμ < ∞` (`α > 0`), together with
concrete positive and sharpness witnesses on `ℝ` under standard Lean axioms.

## Main declarations

* Weighted variation equivalence and Radon–Nikodym integral representation:
  `InformationTheory.efVariationDist_eq_ofReal_weightedTVDist`,
  `InformationTheory.fVariationDist_eq_weightedTVDist_of_integrable`,
  `InformationTheory.weightedTVDist_eq_integral_rnDeriv`,
  `InformationTheory.fVariationDist_eq_integral_rnDeriv`,
  `InformationTheory.efVariationDist_eq_ofReal_integral_rnDeriv`.
* Exponential-square integrability and Donsker–Varadhan moment bounds:
  `InformationTheory.integrable_sq_of_integrable_exp_sq`,
  `InformationTheory.integrable_of_integrable_exp_sq`,
  `InformationTheory.integrable_sq_of_integrable_exp_sq_of_klDiv_ne_top`,
  `InformationTheory.integrable_of_integrable_exp_sq_of_klDiv_ne_top`,
  `InformationTheory.integral_sq_le_log_integral_exp_sq`,
  `InformationTheory.integral_sq_le_log_integral_exp_sq_add_klDiv`.
* Bolley–Villani weighted Pinsker inequality:
  `InformationTheory.efVariationDist_sq_le_of_integrable_exp_sq`,
  `InformationTheory.ofReal_weightedTVDist_sq_le_of_integrable_exp_sq`,
  `InformationTheory.fVariationDist_sq_le_of_integrable_exp_sq`,
  `InformationTheory.weightedTVDist_sq_le_of_integrable_exp_sq`.
* Bolley–Villani `W₁` and `HasTransportEntropy` corollaries:
  `InformationTheory.generalWassersteinEDist_one_sq_le_of_integrable_exp_mul_dist_sq`,
  `InformationTheory.generalWassersteinDist_one_sq_le_of_integrable_exp_mul_dist_sq`,
  `InformationTheory.wassersteinEDist_one_sq_le_of_integrable_exp_mul_dist_sq`,
  `InformationTheory.hasTransportEntropy_of_integrable_exp_mul_dist_sq`,
  `InformationTheory.wassersteinEDist_one_sq_le_of_integrable_exp_mul_dist_sq_of_secondCountable`,
  `InformationTheory.hasTransportEntropy_of_integrable_exp_mul_dist_sq_of_secondCountable`.
* Concrete positive and sharpness witnesses on `ℝ`:
  `InformationTheory.integrable_exp_quarter_dist_sq_gaussianReal_zero_one`,
  `InformationTheory.integral_exp_quarter_dist_sq_gaussianReal_zero_one`,
  `InformationTheory.hasTransportEntropy_gaussianReal_zero_one_bolleyVillani`,
  `InformationTheory.wassersteinEDist_one_sq_gaussianReal_zero_one_le`,
  `InformationTheory.not_hasTransportEntropy_gaussianReal_zero_one_of_lt_one`,
  `InformationTheory.not_weightedTVDist_sq_le_dirac_one_rademacherMeasure`,
  `InformationTheory.fVariationDist_half_abs_gaussianReal_bounds`.

## References

* Muhammad Abdullah Naeem, Miroslav Pajic, *Transportation-Inequalities, Lyapunov Stability and
  Sampling for Dynamical Systems on Continuous State Space*, arXiv:2205.12448 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal NNReal Topology

namespace InformationTheory

/-! ### Weighted variation equivalence and Radon–Nikodym integral formula -/

section WeightedVariationEquivalence

variable {X : Type*} [MeasurableSpace X]

private lemma add_negPart_toJordanDecomposition_eq_add_posPart (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ + (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart =
      ν + (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart := by
  calc μ + (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart
      = (μ ⊓ ν + (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart) +
          (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart := by
        rw [ProbabilityTheory.inf_add_toJordanDecomposition_posPart]
    _ = (μ ⊓ ν + (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart) +
          (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart := by
        rw [add_right_comm]
    _ = ν + (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart := by
        rw [ProbabilityTheory.inf_add_toJordanDecomposition_negPart]

private lemma integral_posPart_sub_integral_negPart_eq {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {g : X → ℝ}
    (hgμ : Integrable g μ) (hgν : Integrable g ν) :
    ∫ x, g x ∂(μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart -
        ∫ x, g x ∂(μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart =
      ∫ x, g x ∂μ - ∫ x, g x ∂ν := by
  have hg_pos : Integrable g
      (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart :=
    hgμ.mono_measure (posPart_toJordanDecomposition_toSignedMeasure_sub_le μ ν)
  have hg_neg : Integrable g
      (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart :=
    hgν.mono_measure (negPart_toJordanDecomposition_toSignedMeasure_sub_le μ ν)
  have h1 := integral_add_measure hgμ hg_neg
  have h2 := integral_add_measure hgν hg_pos
  rw [add_negPart_toJordanDecomposition_eq_add_posPart] at h1
  linarith

/-- For finite measures `μ, ν` and any weight `φ : X → ℝ` integrable against both `μ` and `ν`,
the extended weighted $f$-variation distance `efVariationDist φ μ ν` equals
`ENNReal.ofReal (ProbabilityTheory.weightedTVDist φ μ ν)`. -/
theorem efVariationDist_eq_ofReal_weightedTVDist {φ : X → ℝ}
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hφμ : Integrable φ μ) (hφν : Integrable φ ν) :
    efVariationDist φ μ ν = ENNReal.ofReal (ProbabilityTheory.weightedTVDist φ μ ν) := by
  have hφ_tv : Integrable φ (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation :=
    integrable_totalVariation_toSignedMeasure_sub_of_integrable hφμ hφν
  refine le_antisymm ?_ ?_
  · refine efVariationNorm_le fun g hg hle _ ↦ ENNReal.ofReal_le_ofReal ?_
    have hgμ : Integrable g μ := hφμ.mono' hg.aestronglyMeasurable
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hle x))
    have hgν : Integrable g ν := hφν.mono' hg.aestronglyMeasurable
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hle x))
    rw [integral_posPart_sub_integral_negPart_eq hgμ hgν]
    exact ProbabilityTheory.abs_integral_sub_le_weightedTVDist hφμ hφν hg hle
  · by_cases htop : efVariationDist φ μ ν = ∞
    · rw [htop]; exact le_top
    · rw [ENNReal.ofReal_le_iff_le_toReal htop]
      refine Real.sSup_le ?_ ENNReal.toReal_nonneg
      rintro r ⟨g, hg, hle, rfl⟩
      rw [← ENNReal.ofReal_le_iff_le_toReal htop]
      have hgμ : Integrable g μ := hφμ.mono' hg.aestronglyMeasurable
        (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hle x))
      have hgν : Integrable g ν := hφν.mono' hg.aestronglyMeasurable
        (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hle x))
      have hg_tv : Integrable g (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation :=
        hφ_tv.mono' hg.aestronglyMeasurable
          (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hle x))
      rw [← integral_posPart_sub_integral_negPart_eq hgμ hgν]
      exact le_efVariationNorm hg hle hg_tv

/-- For finite measures `μ, ν` and any weight `φ : X → ℝ` integrable against both `μ` and `ν`,
`fVariationDist φ μ ν` coincides with `ProbabilityTheory.weightedTVDist φ μ ν`. -/
theorem fVariationDist_eq_weightedTVDist_of_integrable {φ : X → ℝ}
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hφμ : Integrable φ μ) (hφν : Integrable φ ν) :
    fVariationDist φ μ ν = ProbabilityTheory.weightedTVDist φ μ ν := by
  rw [fVariationDist_def, efVariationDist_eq_ofReal_weightedTVDist hφμ hφν,
    ENNReal.toReal_ofReal (ProbabilityTheory.weightedTVDist_nonneg φ μ ν)]

/-- **Radon–Nikodym integral formula for `ProbabilityTheory.weightedTVDist`**: when `ν ≪ μ` are
finite measures and `φ : X → ℝ` is nonnegative and integrable against both `μ` and `ν`,
`ProbabilityTheory.weightedTVDist φ μ ν = ∫ x, φ x * |(ν.rnDeriv μ x).toReal - 1| ∂μ`. -/
theorem weightedTVDist_eq_integral_rnDeriv {φ : X → ℝ} (hφ0 : ∀ x, 0 ≤ φ x)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hνμ : ν ≪ μ)
    (hφμ : Integrable φ μ) (hφν : Integrable φ ν) :
    ProbabilityTheory.weightedTVDist φ μ ν =
      ∫ x, φ x * |(ν.rnDeriv μ x).toReal - 1| ∂μ := by
  classical
  set f : X → ℝ := fun x ↦ (ν.rnDeriv μ x).toReal
  have hf_meas : Measurable f := (Measure.measurable_rnDeriv ν μ).ennreal_toReal
  have hφf_μ : Integrable (fun x ↦ φ x * f x) μ := by
    simpa [mul_comm] using (integrable_toReal_rnDeriv_mul_iff hνμ).2 hφν
  have hint_rn : Integrable (fun x ↦ φ x * |f x - 1|) μ := by
    have heq : (fun x ↦ φ x * |f x - 1|) = fun x ↦ |φ x * f x - φ x| := by
      ext x
      rw [show φ x * f x - φ x = φ x * (f x - 1) by ring, abs_mul, abs_of_nonneg (hφ0 x)]
    rw [heq]
    exact (hφf_μ.sub hφμ).abs
  refine le_antisymm ?_ ?_
  · refine (ProbabilityTheory.weightedTVDist_le_iff hφμ hφν
      (integral_nonneg fun x ↦ mul_nonneg (hφ0 x) (abs_nonneg _))).mpr fun g hg hle ↦ ?_
    have hgμ : Integrable g μ := hφμ.mono' hg.aestronglyMeasurable
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hle x))
    have hgν : Integrable g ν := hφν.mono' hg.aestronglyMeasurable
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hle x))
    have hfgμ : Integrable (fun x ↦ f x * g x) μ :=
      (integrable_toReal_rnDeriv_mul_iff hνμ).2 hgν
    have hdiff : ∫ x, g x ∂μ - ∫ x, g x ∂ν = ∫ x, (g x - f x * g x) ∂μ := by
      rw [← integral_toReal_rnDeriv_mul hνμ, ← integral_sub hgμ hfgμ]
    rw [hdiff]
    refine (abs_integral_le_integral_abs).trans
      (integral_mono (hgμ.sub hfgμ).abs hint_rn fun x ↦ ?_)
    rw [show g x - f x * g x = g x * (1 - f x) by ring, abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (hle x) (abs_nonneg _)
  · let φ₀ : X → ℝ := fun x ↦ max 0 (hφμ.1.mk φ x)
    have hφ₀_meas : Measurable φ₀ := measurable_const.max hφμ.1.measurable_mk
    have hφ_ae : φ =ᵐ[μ] φ₀ := by
      filter_upwards [hφμ.1.ae_eq_mk] with x hx
      simp only [φ₀, ← hx, max_eq_right (hφ0 x)]
    let s : Set X := toMeasurable μ {x | φ x ≠ φ₀ x}
    have hs_meas : MeasurableSet s := measurableSet_toMeasurable _ _
    have hμs : μ s = 0 := (measure_toMeasurable _).trans (ae_iff.mp hφ_ae)
    let g : X → ℝ := sᶜ.indicator (fun x ↦ if f x < 1 then φ₀ x else -φ₀ x)
    have hg_meas : Measurable g :=
      (Measurable.ite (measurableSet_lt hf_meas measurable_const)
        hφ₀_meas hφ₀_meas.neg).indicator hs_meas.compl
    have hg_le : ∀ x, |g x| ≤ φ x := fun x ↦ by
      by_cases hx : x ∈ s
      · simp [g, hx, hφ0 x]
      · have hxeq : φ x = φ₀ x := by
          by_contra hne
          exact hx (subset_toMeasurable _ _ hne)
        simp only [g, mem_compl_iff, hx, not_false_eq_true, indicator_of_mem, ← hxeq]
        split_ifs <;> simp [abs_of_nonneg (hφ0 x)]
    have hgμ : Integrable g μ := hφμ.mono' hg_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hg_le x))
    have hgν : Integrable g ν := hφν.mono' hg_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hg_le x))
    have hfgμ : Integrable (fun x ↦ f x * g x) μ :=
      (integrable_toReal_rnDeriv_mul_iff hνμ).2 hgν
    have hae_not_s : ∀ᵐ x ∂μ, x ∉ s := ae_iff.mpr (by simpa using hμs)
    have hae_eq : (fun x ↦ g x - f x * g x) =ᵐ[μ] (fun x ↦ φ x * |f x - 1|) := by
      filter_upwards [hae_not_s] with x hx
      have hxeq : φ₀ x = φ x := by
        by_contra hne
        exact hx (subset_toMeasurable _ _ (Ne.symm hne))
      simp only [g, mem_compl_iff, hx, not_false_eq_true, indicator_of_mem, hxeq]
      split_ifs with hlt
      · rw [abs_of_neg (sub_neg.mpr hlt)]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hlt))]; ring
    have hint_eq : ∫ x, φ x * |f x - 1| ∂μ = ∫ x, g x ∂μ - ∫ x, g x ∂ν := by
      rw [← integral_congr_ae hae_eq, integral_sub hgμ hfgμ, integral_toReal_rnDeriv_mul hνμ]
    rw [hint_eq]
    exact (le_abs_self _).trans
      (ProbabilityTheory.abs_integral_sub_le_weightedTVDist hφμ hφν hg_meas hg_le)

/-- **Radon–Nikodym integral formula for `fVariationDist`**: when `ν ≪ μ` are finite measures and
`φ : X → ℝ` is nonnegative and integrable against both `μ` and `ν`,
`fVariationDist φ μ ν = ∫ x, φ x * |(ν.rnDeriv μ x).toReal - 1| ∂μ`. -/
theorem fVariationDist_eq_integral_rnDeriv {φ : X → ℝ} (hφ0 : ∀ x, 0 ≤ φ x)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hνμ : ν ≪ μ)
    (hφμ : Integrable φ μ) (hφν : Integrable φ ν) :
    fVariationDist φ μ ν = ∫ x, φ x * |(ν.rnDeriv μ x).toReal - 1| ∂μ := by
  rw [fVariationDist_eq_weightedTVDist_of_integrable hφμ hφν,
    weightedTVDist_eq_integral_rnDeriv hφ0 hνμ hφμ hφν]

/-- **Radon–Nikodym integral formula for `efVariationDist`**: when `ν ≪ μ` are finite measures
and `φ : X → ℝ` is nonnegative and integrable against both `μ` and `ν`,
`efVariationDist φ μ ν = ENNReal.ofReal (∫ x, φ x * |(ν.rnDeriv μ x).toReal - 1| ∂μ)`. -/
theorem efVariationDist_eq_ofReal_integral_rnDeriv {φ : X → ℝ} (hφ0 : ∀ x, 0 ≤ φ x)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hνμ : ν ≪ μ)
    (hφμ : Integrable φ μ) (hφν : Integrable φ ν) :
    efVariationDist φ μ ν = ENNReal.ofReal (∫ x, φ x * |(ν.rnDeriv μ x).toReal - 1| ∂μ) := by
  rw [efVariationDist_eq_ofReal_weightedTVDist hφμ hφν,
    weightedTVDist_eq_integral_rnDeriv hφ0 hνμ hφμ hφν]

end WeightedVariationEquivalence

/-! ### Exponential-square integrability and Donsker–Varadhan moment bounds -/

section ExponentialMoments

variable {X : Type*} [MeasurableSpace X]

/-- If `φ : X → ℝ` is measurable and `x ↦ Real.exp (φ x ^ 2)` is `μ`-integrable, then
`x ↦ φ x ^ 2` is `μ`-integrable. -/
theorem integrable_sq_of_integrable_exp_sq {φ : X → ℝ} (hφ : Measurable φ)
    {μ : Measure X} (hexp : Integrable (fun x ↦ Real.exp (φ x ^ 2)) μ) :
    Integrable (fun x ↦ φ x ^ 2) μ := by
  refine hexp.mono' (hφ.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (φ x))]
  linarith [add_one_le_exp (φ x ^ 2)]

/-- If `φ : X → ℝ` is measurable and `x ↦ Real.exp (φ x ^ 2)` is integrable against a finite
measure `μ`, then `φ` is `μ`-integrable. -/
theorem integrable_of_integrable_exp_sq {φ : X → ℝ} (hφ : Measurable φ)
    {μ : Measure X} [IsFiniteMeasure μ] (hexp : Integrable (fun x ↦ Real.exp (φ x ^ 2)) μ) :
    Integrable φ μ := by
  refine ((integrable_sq_of_integrable_exp_sq hφ hexp).add (integrable_const (1 : ℝ))).mono'
    hφ.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (|φ x| - 1 / 2), sq_abs (φ x)]

/-- Under finite relative entropy `klDiv ν μ ≠ ∞` between finite measures, `μ`-integrability of
`x ↦ Real.exp (φ x ^ 2)` implies `ν`-integrability of `x ↦ φ x ^ 2`. -/
theorem integrable_sq_of_integrable_exp_sq_of_klDiv_ne_top {φ : X → ℝ} (hφ : Measurable φ)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hexp : Integrable (fun x ↦ Real.exp (φ x ^ 2)) μ) (hkl : klDiv ν μ ≠ ∞) :
    Integrable (fun x ↦ φ x ^ 2) ν := by
  obtain ⟨hνμ, hllr⟩ := klDiv_ne_top_iff.mp hkl
  have hklFun : Integrable (fun x ↦ klFun (ν.rnDeriv μ x).toReal) μ :=
    (integrable_klFun_rnDeriv_iff hνμ).2 hllr
  have hprod : Integrable (fun x ↦ (ν.rnDeriv μ x).toReal * φ x ^ 2) μ := by
    refine ((hexp.sub (integrable_const (1 : ℝ))).add hklFun).mono'
      ((Measure.measurable_rnDeriv ν μ).ennreal_toReal.mul
        (hφ.pow_const 2)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg (φ x)))]
    dsimp only [Pi.add_apply, Pi.sub_apply]
    linarith [TauCeti.mul_sub_exp_sub_one_le_klFun
      (x := (ν.rnDeriv μ x).toReal) ENNReal.toReal_nonneg (φ x ^ 2)]
  exact (integrable_toReal_rnDeriv_mul_iff hνμ).1 hprod

/-- Under finite relative entropy `klDiv ν μ ≠ ∞` between finite measures, `μ`-integrability of
`x ↦ Real.exp (φ x ^ 2)` implies `ν`-integrability of `φ`. -/
theorem integrable_of_integrable_exp_sq_of_klDiv_ne_top {φ : X → ℝ} (hφ : Measurable φ)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hexp : Integrable (fun x ↦ Real.exp (φ x ^ 2)) μ) (hkl : klDiv ν μ ≠ ∞) :
    Integrable φ ν := by
  refine ((integrable_sq_of_integrable_exp_sq_of_klDiv_ne_top hφ hexp hkl).add
    (integrable_const (1 : ℝ))).mono' hφ.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (|φ x| - 1 / 2), sq_abs (φ x)]

private lemma log_integral_exp_sq_nonneg {φ : X → ℝ} {μ : Measure X} [IsProbabilityMeasure μ]
    (hexp : Integrable (fun x ↦ Real.exp (φ x ^ 2)) μ) :
    0 ≤ Real.log (∫ x, Real.exp (φ x ^ 2) ∂μ) := by
  refine Real.log_nonneg ?_
  calc (1 : ℝ) = ∫ _, (1 : ℝ) ∂μ := by simp
    _ ≤ ∫ x, Real.exp (φ x ^ 2) ∂μ :=
        integral_mono (integrable_const 1) hexp fun x ↦ one_le_exp (sq_nonneg (φ x))

/-- For a probability measure `μ` and measurable `φ : X → ℝ` with `x ↦ Real.exp (φ x ^ 2)`
integrable under `μ`, `∫ x, φ x ^ 2 ∂μ ≤ Real.log (∫ x, Real.exp (φ x ^ 2) ∂μ)`. -/
theorem integral_sq_le_log_integral_exp_sq {φ : X → ℝ} (hφ : Measurable φ)
    {μ : Measure X} [IsProbabilityMeasure μ]
    (hexp : Integrable (fun x ↦ Real.exp (φ x ^ 2)) μ) :
    ∫ x, φ x ^ 2 ∂μ ≤ Real.log (∫ x, Real.exp (φ x ^ 2) ∂μ) := by
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := μ) (ν := μ)
    (integrable_sq_of_integrable_exp_sq hφ hexp) hexp
  rw [klDiv_self μ, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hdv
  linarith

/-- For probability measures `μ, ν` with `klDiv ν μ ≠ ∞` and measurable `φ : X → ℝ` with
`x ↦ Real.exp (φ x ^ 2)` integrable under `μ`,
`∫ x, φ x ^ 2 ∂ν ≤ Real.log (∫ x, Real.exp (φ x ^ 2) ∂μ) + (klDiv ν μ).toReal`. -/
theorem integral_sq_le_log_integral_exp_sq_add_klDiv {φ : X → ℝ} (hφ : Measurable φ)
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hexp : Integrable (fun x ↦ Real.exp (φ x ^ 2)) μ) (hkl : klDiv ν μ ≠ ∞) :
    ∫ x, φ x ^ 2 ∂ν ≤ Real.log (∫ x, Real.exp (φ x ^ 2) ∂μ) + (klDiv ν μ).toReal := by
  have hdv := (ENNReal.ofReal_le_iff_le_toReal hkl).mp
    (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := ν) (ν := μ)
      (integrable_sq_of_integrable_exp_sq_of_klDiv_ne_top hφ hexp hkl) hexp)
  linarith

end ExponentialMoments

/-! ### Bolley–Villani weighted Pinsker inequality -/

section WeightedPinsker

variable {X : Type*} [MeasurableSpace X]

private lemma sq_integral_le_mul_of_sq_le {μ : Measure X} {w u v : X → ℝ}
    (hw : Integrable w μ) (hu : Integrable u μ) (hv : Integrable v μ)
    (hu_nn : ∀ x, 0 ≤ u x) (hv_nn : ∀ x, 0 ≤ v x)
    (hsq : ∀ x, w x ^ 2 ≤ u x * v x) :
    (∫ x, w x ∂μ) ^ 2 ≤ (∫ x, u x ∂μ) * (∫ x, v x ∂μ) := by
  have hdisc : discrim (∫ x, u x ∂μ) (-2 * ∫ x, w x ∂μ) (∫ x, v x ∂μ) ≤ 0 := by
    refine discrim_le_zero fun t ↦ ?_
    have hpt : ∀ x, 0 ≤ (t * t) * u x + (-2 * t) * w x + v x := fun x ↦ by
      rcases eq_or_lt_of_le (hu_nn x) with h0 | hpos
      · have hw0 : w x = 0 :=
          sq_eq_zero_iff.mp (le_antisymm (by have h := hsq x; rw [← h0] at h; simpa using h)
            (sq_nonneg _))
        simp [← h0, hw0, hv_nn x]
      · exact nonneg_of_mul_nonneg_right
          (show 0 ≤ u x * ((t * t) * u x + (-2 * t) * w x + v x) by
            nlinarith [sq_nonneg (t * u x - w x), hsq x]) hpos
    have h1 : Integrable (fun x ↦ (t * t) * u x) μ := hu.const_mul (t * t)
    have h2 : Integrable (fun x ↦ (-2 * t) * w x) μ := hw.const_mul (-2 * t)
    have h12 : Integrable (fun x ↦ (t * t) * u x + (-2 * t) * w x) μ := h1.add h2
    have hint : 0 ≤ ∫ x, ((t * t) * u x + (-2 * t) * w x + v x) ∂μ := integral_nonneg hpt
    rw [integral_add h12 hv, integral_add h1 h2, integral_const_mul, integral_const_mul] at hint
    linarith
  rw [discrim] at hdisc; linarith

private lemma sq_integral_mul_abs_rnDeriv_sub_one_le {φ : X → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ x, 0 ≤ φ x) {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hexp : Integrable (fun x ↦ Real.exp (φ x ^ 2)) μ) (hkl : klDiv ν μ ≠ ∞) :
    (∫ x, φ x * |(ν.rnDeriv μ x).toReal - 1| ∂μ) ^ 2 ≤
      2 * (1 + Real.log (∫ x, Real.exp (φ x ^ 2) ∂μ)) * (klDiv ν μ).toReal := by
  obtain ⟨hνμ, hllr⟩ := klDiv_ne_top_iff.mp hkl
  set f : X → ℝ := fun x ↦ (ν.rnDeriv μ x).toReal
  set L : ℝ := Real.log (∫ x, Real.exp (φ x ^ 2) ∂μ)
  set H : ℝ := (klDiv ν μ).toReal
  have hf0 : ∀ x, 0 ≤ f x := fun _ ↦ ENNReal.toReal_nonneg
  have hL0 : 0 ≤ L := log_integral_exp_sq_nonneg hexp
  have hH0 : 0 ≤ H := ENNReal.toReal_nonneg
  have hφ_μ : Integrable φ μ := integrable_of_integrable_exp_sq hφ hexp
  have hφ2_μ : Integrable (fun x ↦ φ x ^ 2) μ := integrable_sq_of_integrable_exp_sq hφ hexp
  have hφ_ν : Integrable φ ν := integrable_of_integrable_exp_sq_of_klDiv_ne_top hφ hexp hkl
  have hφ2_ν : Integrable (fun x ↦ φ x ^ 2) ν :=
    integrable_sq_of_integrable_exp_sq_of_klDiv_ne_top hφ hexp hkl
  have hφf_μ : Integrable (fun x ↦ φ x * f x) μ := by
    simpa [mul_comm] using (integrable_toReal_rnDeriv_mul_iff hνμ).2 hφ_ν
  have hφ2f_μ : Integrable (fun x ↦ φ x ^ 2 * f x) μ := by
    simpa [mul_comm] using (integrable_toReal_rnDeriv_mul_iff hνμ).2 hφ2_ν
  have hint_φf : ∫ x, φ x * f x ∂μ = ∫ x, φ x ∂ν := by
    simpa [mul_comm] using integral_toReal_rnDeriv_mul (f := φ) hνμ
  have hint_φ2f : ∫ x, φ x ^ 2 * f x ∂μ = ∫ x, φ x ^ 2 ∂ν := by
    simpa [mul_comm] using integral_toReal_rnDeriv_mul (f := fun x ↦ φ x ^ 2) hνμ
  have hμ_sq : ∫ x, φ x ^ 2 ∂μ ≤ L := integral_sq_le_log_integral_exp_sq hφ hexp
  have hν_sq : ∫ x, φ x ^ 2 ∂ν ≤ L + H :=
    integral_sq_le_log_integral_exp_sq_add_klDiv hφ hexp hkl
  have hklFun_int : Integrable (fun x ↦ klFun (f x)) μ :=
    (integrable_klFun_rnDeriv_iff hνμ).2 hllr
  have hH_eq : ∫ x, klFun (f x) ∂μ = H := (toReal_klDiv_eq_integral_klFun hνμ).symm
  have hw_int : Integrable (fun x ↦ φ x * |f x - 1|) μ := by
    have heq : (fun x ↦ φ x * |f x - 1|) = fun x ↦ |φ x * f x - φ x| := by
      ext x
      rw [show φ x * f x - φ x = φ x * (f x - 1) by ring, abs_mul, abs_of_nonneg (hφ0 x)]
    rw [heq]
    exact (hφf_μ.sub hφ_μ).abs
  rcases le_total H 3 with hH3 | hH3
  · let u : X → ℝ := fun x ↦ (2 / 3) * (φ x ^ 2 * f x) + (4 / 3) * φ x ^ 2
    have hu_int : Integrable u μ :=
      (hφ2f_μ.const_mul (2 / 3)).add (hφ2_μ.const_mul (4 / 3))
    have hu_nn : ∀ x, 0 ≤ u x := fun x ↦
      add_nonneg (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hf0 x)))
        (mul_nonneg (by positivity) (sq_nonneg _))
    have hpt : ∀ x, (φ x * |f x - 1|) ^ 2 ≤ u x * klFun (f x) := fun x ↦ by
      have hsc := three_mul_sq_sub_one_le_klFun (hf0 x)
      have hmul := mul_le_mul_of_nonneg_left hsc (sq_nonneg (φ x))
      have hlhs : φ x ^ 2 * (3 * (f x - 1) ^ 2) = 3 * (φ x * |f x - 1|) ^ 2 := by
        rw [mul_pow, sq_abs]; ring
      have hrhs : φ x ^ 2 * ((2 * f x + 4) * klFun (f x)) = 3 * (u x * klFun (f x)) := by
        dsimp only [u]; ring
      linarith
    have hcs := sq_integral_le_mul_of_sq_le hw_int hu_int hklFun_int hu_nn
      (fun x ↦ klFun_nonneg (hf0 x)) hpt
    have hint_u : ∫ x, u x ∂μ ≤ 2 * L + (2 / 3) * H := by
      dsimp only [u]
      rw [integral_add (hφ2f_μ.const_mul (2 / 3)) (hφ2_μ.const_mul (4 / 3)),
        integral_const_mul, integral_const_mul, hint_φ2f]
      linarith
    rw [hH_eq] at hcs
    calc (∫ x, φ x * |f x - 1| ∂μ) ^ 2
        ≤ (∫ x, u x ∂μ) * H := hcs
      _ ≤ (2 * L + (2 / 3) * H) * H := mul_le_mul_of_nonneg_right hint_u hH0
      _ ≤ 2 * (1 + L) * H := mul_le_mul_of_nonneg_right (by linarith) hH0
  · set t : ℝ := 2 * Real.sqrt (L + H)
    have hLH_pos : 0 < L + H := by linarith
    have ht_pos : 0 < t := mul_pos two_pos (Real.sqrt_pos.mpr hLH_pos)
    have hexp_t_μ : Integrable (fun x ↦ Real.exp (t * φ x)) μ := by
      refine (hexp.const_mul (Real.exp (t ^ 2 / 4))).mono'
        (hφ.const_mul t).exp.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]
      exact exp_le_exp.mpr (by nlinarith [sq_nonneg (φ x - t / 2)])
    have hlog_t : Real.log (∫ x, Real.exp (t * φ x) ∂μ) ≤ L + t ^ 2 / 4 := by
      have hpos_t : 0 < ∫ x, Real.exp (t * φ x) ∂μ := integral_exp_pos hexp_t_μ
      have hpos_2 : 0 < ∫ x, Real.exp (φ x ^ 2) ∂μ := integral_exp_pos hexp
      have hint_le : ∫ x, Real.exp (t * φ x) ∂μ ≤
          Real.exp (t ^ 2 / 4) * ∫ x, Real.exp (φ x ^ 2) ∂μ := by
        rw [← integral_const_mul]
        refine integral_mono hexp_t_μ (hexp.const_mul _) fun x ↦ ?_
        rw [← exp_add]
        exact exp_le_exp.mpr (by nlinarith [sq_nonneg (φ x - t / 2)])
      calc Real.log (∫ x, Real.exp (t * φ x) ∂μ)
          ≤ Real.log (Real.exp (t ^ 2 / 4) * ∫ x, Real.exp (φ x ^ 2) ∂μ) :=
            Real.log_le_log hpos_t hint_le
        _ = L + t ^ 2 / 4 := by
            rw [Real.log_mul (exp_pos _).ne' hpos_2.ne', Real.log_exp]; ring
    have hdv_t := (ENNReal.ofReal_le_iff_le_toReal hkl).mp
      (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := ν) (ν := μ)
        (hφ_ν.const_mul t) hexp_t_μ)
    rw [integral_const_mul] at hdv_t
    have ht_sq : t ^ 2 / 4 = L + H := by
      dsimp only [t]; rw [mul_pow, Real.sq_sqrt hLH_pos.le]; ring
    have hν_φ : ∫ x, φ x ∂ν ≤ Real.sqrt (L + H) := by
      have hmul : 2 * Real.sqrt (L + H) * ∫ x, φ x ∂ν ≤
          2 * Real.sqrt (L + H) * Real.sqrt (L + H) := by
        have hsq : Real.sqrt (L + H) * Real.sqrt (L + H) = L + H := Real.mul_self_sqrt hLH_pos.le
        linarith
      exact le_of_mul_le_mul_left hmul ht_pos
    have hμ_φ : ∫ x, φ x ∂μ ≤ Real.sqrt L := by
      have hcs := sq_integral_le_mul_of_sq_le hφ_μ hφ2_μ (integrable_const (1 : ℝ))
        (fun x ↦ sq_nonneg (φ x)) (fun _ ↦ zero_le_one) (fun x ↦ by ring_nf; exact le_rfl)
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hcs
      exact Real.le_sqrt_of_sq_le (hcs.trans hμ_sq)
    have habs_le : ∫ x, φ x * |f x - 1| ∂μ ≤ Real.sqrt (L + H) + Real.sqrt L := by
      calc ∫ x, φ x * |f x - 1| ∂μ
          ≤ ∫ x, (φ x * f x + φ x) ∂μ :=
            integral_mono hw_int (hφf_μ.add hφ_μ) fun x ↦ by
              have htri : |f x - 1| ≤ f x + 1 := by
                calc |f x - 1| ≤ |f x| + |1| := abs_sub (f x) 1
                  _ = f x + 1 := by rw [abs_of_nonneg (hf0 x), abs_one]
              calc φ x * |f x - 1| ≤ φ x * (f x + 1) := mul_le_mul_of_nonneg_left htri (hφ0 x)
                _ = φ x * f x + φ x := by ring
        _ = ∫ x, φ x ∂ν + ∫ x, φ x ∂μ := by rw [integral_add hφf_μ hφ_μ, hint_φf]
        _ ≤ Real.sqrt (L + H) + Real.sqrt L := add_le_add hν_φ hμ_φ
    have hint_nn : 0 ≤ ∫ x, φ x * |f x - 1| ∂μ :=
      integral_nonneg fun x ↦ mul_nonneg (hφ0 x) (abs_nonneg _)
    calc (∫ x, φ x * |f x - 1| ∂μ) ^ 2
        ≤ (Real.sqrt (L + H) + Real.sqrt L) ^ 2 :=
          pow_le_pow_left₀ hint_nn habs_le 2
      _ ≤ 2 * (Real.sqrt (L + H) ^ 2 + Real.sqrt L ^ 2) := by
          nlinarith [sq_nonneg (Real.sqrt (L + H) - Real.sqrt L)]
      _ = 2 * ((L + H) + L) := by
          rw [Real.sq_sqrt hLH_pos.le, Real.sq_sqrt hL0]
      _ ≤ 2 * (1 + L) * H := by nlinarith

/-- **Bolley–Villani weighted Pinsker inequality (`fVariationDist` form)**: for probability
measures `μ, ν` with `klDiv ν μ ≠ ∞` and measurable `φ : X → ℝ` with `∀ x, 0 ≤ φ x` and
`Integrable (fun x ↦ Real.exp (φ x ^ 2)) μ`,
`fVariationDist φ μ ν ^ 2 ≤ 2 * (1 + Real.log (∫ x, Real.exp (φ x ^ 2) ∂μ)) * (klDiv ν μ).toReal`.
-/
theorem fVariationDist_sq_le_of_integrable_exp_sq {φ : X → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ x, 0 ≤ φ x) {μ : Measure X} [IsProbabilityMeasure μ]
    (hexp : Integrable (fun x ↦ Real.exp (φ x ^ 2)) μ)
    {ν : Measure X} [IsProbabilityMeasure ν] (hkl : klDiv ν μ ≠ ∞) :
    fVariationDist φ μ ν ^ 2 ≤
      2 * (1 + Real.log (∫ x, Real.exp (φ x ^ 2) ∂μ)) * (klDiv ν μ).toReal := by
  have hνμ : ν ≪ μ := (klDiv_ne_top_iff.mp hkl).1
  have hφμ : Integrable φ μ := integrable_of_integrable_exp_sq hφ hexp
  have hφν : Integrable φ ν := integrable_of_integrable_exp_sq_of_klDiv_ne_top hφ hexp hkl
  rw [fVariationDist_eq_integral_rnDeriv hφ0 hνμ hφμ hφν]
  exact sq_integral_mul_abs_rnDeriv_sub_one_le hφ hφ0 hexp hkl

/-- **Bolley–Villani weighted Pinsker inequality (`ProbabilityTheory.weightedTVDist` form)**:
for probability measures `μ, ν` with `klDiv ν μ ≠ ∞` and measurable `φ : X → ℝ` with
`∀ x, 0 ≤ φ x` and `Integrable (fun x ↦ Real.exp (φ x ^ 2)) μ`,
`ProbabilityTheory.weightedTVDist φ μ ν ^ 2 ≤
  2 * (1 + Real.log (∫ x, Real.exp (φ x ^ 2) ∂μ)) * (klDiv ν μ).toReal`. -/
theorem weightedTVDist_sq_le_of_integrable_exp_sq {φ : X → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ x, 0 ≤ φ x) {μ : Measure X} [IsProbabilityMeasure μ]
    (hexp : Integrable (fun x ↦ Real.exp (φ x ^ 2)) μ)
    {ν : Measure X} [IsProbabilityMeasure ν] (hkl : klDiv ν μ ≠ ∞) :
    ProbabilityTheory.weightedTVDist φ μ ν ^ 2 ≤
      2 * (1 + Real.log (∫ x, Real.exp (φ x ^ 2) ∂μ)) * (klDiv ν μ).toReal := by
  have hφμ : Integrable φ μ := integrable_of_integrable_exp_sq hφ hexp
  have hφν : Integrable φ ν := integrable_of_integrable_exp_sq_of_klDiv_ne_top hφ hexp hkl
  rw [← fVariationDist_eq_weightedTVDist_of_integrable hφμ hφν]
  exact fVariationDist_sq_le_of_integrable_exp_sq hφ hφ0 hexp hkl

/-- **Bolley–Villani weighted Pinsker inequality (`efVariationDist` form)**: for probability
measures `μ, ν` and measurable `φ : X → ℝ` with `∀ x, 0 ≤ φ x` and
`Integrable (fun x ↦ Real.exp (φ x ^ 2)) μ`,
`efVariationDist φ μ ν ^ 2 ≤
  2 * ENNReal.ofReal (1 + Real.log (∫ x, Real.exp (φ x ^ 2) ∂μ)) * klDiv ν μ`. -/
theorem efVariationDist_sq_le_of_integrable_exp_sq {φ : X → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ x, 0 ≤ φ x) {μ : Measure X} [IsProbabilityMeasure μ]
    (hexp : Integrable (fun x ↦ Real.exp (φ x ^ 2)) μ)
    (ν : Measure X) [IsProbabilityMeasure ν] :
    efVariationDist φ μ ν ^ 2 ≤
      2 * ENNReal.ofReal (1 + Real.log (∫ x, Real.exp (φ x ^ 2) ∂μ)) * klDiv ν μ := by
  set L : ℝ := Real.log (∫ x, Real.exp (φ x ^ 2) ∂μ)
  have hL0 : 0 ≤ L := log_integral_exp_sq_nonneg hexp
  by_cases hkl : klDiv ν μ = ∞
  · have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 + L) := ENNReal.ofReal_pos.mpr (by linarith)
    rw [hkl, ENNReal.mul_top (mul_ne_zero two_ne_zero hpos.ne')]
    exact le_top
  · have hφμ : Integrable φ μ := integrable_of_integrable_exp_sq hφ hexp
    have hφν : Integrable φ ν := integrable_of_integrable_exp_sq_of_klDiv_ne_top hφ hexp hkl
    have hreal := fVariationDist_sq_le_of_integrable_exp_sq hφ hφ0 hexp hkl
    calc efVariationDist φ μ ν ^ 2
        = ENNReal.ofReal (fVariationDist φ μ ν) ^ 2 := by
          rw [efVariationDist_eq_ofReal_weightedTVDist hφμ hφν,
            ← fVariationDist_eq_weightedTVDist_of_integrable hφμ hφν]
      _ = ENNReal.ofReal (fVariationDist φ μ ν ^ 2) :=
          (ENNReal.ofReal_pow ENNReal.toReal_nonneg 2).symm
      _ ≤ ENNReal.ofReal (2 * (1 + L) * (klDiv ν μ).toReal) := ENNReal.ofReal_le_ofReal hreal
      _ = 2 * ENNReal.ofReal (1 + L) * klDiv ν μ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two,
            ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hkl]

/-- **Bolley–Villani weighted Pinsker inequality (`ENNReal.ofReal ∘ weightedTVDist` form)**:
for probability measures `μ, ν` and measurable `φ : X → ℝ` with `∀ x, 0 ≤ φ x` and
`Integrable (fun x ↦ Real.exp (φ x ^ 2)) μ`,
`ENNReal.ofReal (ProbabilityTheory.weightedTVDist φ μ ν) ^ 2 ≤
  2 * ENNReal.ofReal (1 + Real.log (∫ x, Real.exp (φ x ^ 2) ∂μ)) * klDiv ν μ`. -/
theorem ofReal_weightedTVDist_sq_le_of_integrable_exp_sq {φ : X → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ x, 0 ≤ φ x) {μ : Measure X} [IsProbabilityMeasure μ]
    (hexp : Integrable (fun x ↦ Real.exp (φ x ^ 2)) μ)
    (ν : Measure X) [IsProbabilityMeasure ν] :
    ENNReal.ofReal (ProbabilityTheory.weightedTVDist φ μ ν) ^ 2 ≤
      2 * ENNReal.ofReal (1 + Real.log (∫ x, Real.exp (φ x ^ 2) ∂μ)) * klDiv ν μ := by
  by_cases hkl : klDiv ν μ = ∞
  · have hL0 : 0 ≤ Real.log (∫ x, Real.exp (φ x ^ 2) ∂μ) := log_integral_exp_sq_nonneg hexp
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 + Real.log (∫ x, Real.exp (φ x ^ 2) ∂μ)) :=
      ENNReal.ofReal_pos.mpr (by linarith)
    rw [hkl, ENNReal.mul_top (mul_ne_zero two_ne_zero hpos.ne')]
    exact le_top
  · have hφμ : Integrable φ μ := integrable_of_integrable_exp_sq hφ hexp
    have hφν : Integrable φ ν := integrable_of_integrable_exp_sq_of_klDiv_ne_top hφ hexp hkl
    rw [← efVariationDist_eq_ofReal_weightedTVDist hφμ hφν]
    exact efVariationDist_sq_le_of_integrable_exp_sq hφ hφ0 hexp ν

end WeightedPinsker

/-! ### Bolley–Villani `W₁` and `HasTransportEntropy` corollaries -/

section WassersteinAndTransport

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- **Bolley–Villani `W₁` transportation–entropy inequality (real-valued form)**: if `μ` is a
probability measure on a pseudometric measurable space with `OpensMeasurableSpace` and
`Integrable (fun x ↦ Real.exp (α * dist x x₀ ^ 2)) μ` for some `x₀ : X` and `0 < α`, then for
every probability measure `ν` with `klDiv ν μ ≠ ∞`,
`generalWassersteinDist 1 ν μ ^ 2 ≤
  2 * ((1 + Real.log (∫ x, Real.exp (α * dist x x₀ ^ 2) ∂μ)) / α) * (klDiv ν μ).toReal`. -/
theorem generalWassersteinDist_one_sq_le_of_integrable_exp_mul_dist_sq
    {μ : Measure X} [IsProbabilityMeasure μ] (x₀ : X) {α : ℝ} (hα : 0 < α)
    (hexp : Integrable (fun x ↦ Real.exp (α * dist x x₀ ^ 2)) μ)
    {ν : Measure X} [IsProbabilityMeasure ν] (hkl : klDiv ν μ ≠ ∞) :
    generalWassersteinDist 1 ν μ ^ 2 ≤
      2 * ((1 + Real.log (∫ x, Real.exp (α * dist x x₀ ^ 2) ∂μ)) / α) * (klDiv ν μ).toReal := by
  let φ : X → ℝ := fun x ↦ √α * dist x x₀
  have hφ_meas : Measurable φ :=
    (continuous_const.mul (continuous_id.dist continuous_const)).measurable
  have hφ0 : ∀ x, 0 ≤ φ x := fun x ↦ mul_nonneg (Real.sqrt_nonneg α) dist_nonneg
  have hφ_sq (x : X) : φ x ^ 2 = α * dist x x₀ ^ 2 := by
    dsimp only [φ]; rw [mul_pow, Real.sq_sqrt hα.le]
  have hexp_φ : Integrable (fun x ↦ Real.exp (φ x ^ 2)) μ := by
    simp_rw [hφ_sq]; exact hexp
  have hφμ : Integrable φ μ := integrable_of_integrable_exp_sq hφ_meas hexp_φ
  have hφν : Integrable φ ν := integrable_of_integrable_exp_sq_of_klDiv_ne_top hφ_meas hexp_φ hkl
  have hint_tv : Integrable φ (ν.toSignedMeasure - μ.toSignedMeasure).totalVariation :=
    integrable_totalVariation_toSignedMeasure_sub_of_integrable hφν hφμ
  have hsqrt_ne : √α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have hdom : ∀ x, dist x x₀ ^ (1 : ℝ) ≤ (√α)⁻¹ * φ x := fun x ↦ by
    dsimp only [φ]
    rw [Real.rpow_one, ← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]
  have hw := generalWassersteinDist_rpow_max_one_le_fVariationDist
    (p := 1) (c := (√α)⁻¹) zero_lt_one (by simp) x₀ hφ_meas hφ0 hdom hint_tv
  rw [max_self, Real.rpow_one, sub_self, Real.rpow_zero, one_mul] at hw
  have hw_sq : generalWassersteinDist 1 ν μ ^ 2 ≤ α⁻¹ * fVariationDist φ μ ν ^ 2 := by
    calc generalWassersteinDist 1 ν μ ^ 2
        ≤ ((√α)⁻¹ * fVariationDist φ ν μ) ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hw 2
      _ = α⁻¹ * fVariationDist φ μ ν ^ 2 := by
          rw [fVariationDist_comm, mul_pow, inv_pow, Real.sq_sqrt hα.le]
  have hbv := fVariationDist_sq_le_of_integrable_exp_sq hφ_meas hφ0 hexp_φ hkl
  simp_rw [hφ_sq] at hbv
  calc generalWassersteinDist 1 ν μ ^ 2
      ≤ α⁻¹ * fVariationDist φ μ ν ^ 2 := hw_sq
    _ ≤ α⁻¹ * (2 * (1 + Real.log (∫ x, Real.exp (α * dist x x₀ ^ 2) ∂μ)) * (klDiv ν μ).toReal) :=
        mul_le_mul_of_nonneg_left hbv (inv_nonneg.mpr hα.le)
    _ = 2 * ((1 + Real.log (∫ x, Real.exp (α * dist x x₀ ^ 2) ∂μ)) / α) * (klDiv ν μ).toReal := by
        ring

/-- **Bolley–Villani `W₁` transportation–entropy inequality (`generalWassersteinEDist` form)**:
if `μ` is a probability measure on a pseudometric measurable space with `OpensMeasurableSpace`
and `Integrable (fun x ↦ Real.exp (α * dist x x₀ ^ 2)) μ` for some `x₀ : X` and `0 < α`, then for
every probability measure `ν`,
`generalWassersteinEDist 1 ν μ ^ 2 ≤
  2 * ENNReal.ofReal ((1 + Real.log (∫ x, Real.exp (α * dist x x₀ ^ 2) ∂μ)) / α) * klDiv ν μ`. -/
theorem generalWassersteinEDist_one_sq_le_of_integrable_exp_mul_dist_sq
    {μ : Measure X} [IsProbabilityMeasure μ] (x₀ : X) {α : ℝ} (hα : 0 < α)
    (hexp : Integrable (fun x ↦ Real.exp (α * dist x x₀ ^ 2)) μ)
    (ν : Measure X) [IsProbabilityMeasure ν] :
    generalWassersteinEDist 1 ν μ ^ 2 ≤
      2 * ENNReal.ofReal
        ((1 + Real.log (∫ x, Real.exp (α * dist x x₀ ^ 2) ∂μ)) / α) * klDiv ν μ := by
  let φ : X → ℝ := fun x ↦ √α * dist x x₀
  have hφ_meas : Measurable φ :=
    (continuous_const.mul (continuous_id.dist continuous_const)).measurable
  have hφ_sq (x : X) : φ x ^ 2 = α * dist x x₀ ^ 2 := by
    dsimp only [φ]; rw [mul_pow, Real.sq_sqrt hα.le]
  have hexp_φ : Integrable (fun x ↦ Real.exp (φ x ^ 2)) μ := by
    simp_rw [hφ_sq]; exact hexp
  have hL0 : 0 ≤ Real.log (∫ x, Real.exp (α * dist x x₀ ^ 2) ∂μ) := by
    have h := log_integral_exp_sq_nonneg hexp_φ
    simp_rw [hφ_sq] at h
    exact h
  by_cases hkl : klDiv ν μ = ∞
  · have hpos : (0 : ℝ≥0∞) <
        ENNReal.ofReal ((1 + Real.log (∫ x, Real.exp (α * dist x x₀ ^ 2) ∂μ)) / α) :=
      ENNReal.ofReal_pos.mpr (div_pos (by linarith) hα)
    rw [hkl, ENNReal.mul_top (mul_ne_zero two_ne_zero hpos.ne')]
    exact le_top
  · have hφμ : Integrable φ μ := integrable_of_integrable_exp_sq hφ_meas hexp_φ
    have hφν : Integrable φ ν := integrable_of_integrable_exp_sq_of_klDiv_ne_top hφ_meas hexp_φ hkl
    have hsqrt_ne : √α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    have hdist_eq : (fun x ↦ dist x x₀) = fun x ↦ (√α)⁻¹ * φ x := by
      ext x; dsimp only [φ]; rw [← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]
    have hdist_tv : Integrable (fun x ↦ dist x x₀)
        (ν.toSignedMeasure - μ.toSignedMeasure).totalVariation := by
      rw [hdist_eq]
      exact (integrable_totalVariation_toSignedMeasure_sub_of_integrable hφν hφμ).const_mul (√α)⁻¹
    have hW_ne_top : generalWassersteinEDist 1 ν μ ≠ ∞ := by
      have hle := generalWassersteinEDist_rpow_max_one_le_lintegral_totalVariation
        (μ := ν) (ν := μ) (p := 1) zero_lt_one (by simp) x₀ measurable_edist_left
      simp only [max_self, ENNReal.rpow_one, sub_self, Real.rpow_zero, ENNReal.ofReal_one,
        one_mul] at hle
      have hlint : ∫⁻ x, edist x x₀
          ∂(ν.toSignedMeasure - μ.toSignedMeasure).totalVariation =
          ENNReal.ofReal (∫ x, dist x x₀
            ∂(ν.toSignedMeasure - μ.toSignedMeasure).totalVariation) := by
        rw [ofReal_integral_eq_lintegral_ofReal hdist_tv (.of_forall fun _ ↦ dist_nonneg)]
        exact lintegral_congr fun x ↦ by rw [edist_dist]
      rw [hlint] at hle
      exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
    have hreal := generalWassersteinDist_one_sq_le_of_integrable_exp_mul_dist_sq x₀ hα hexp hkl
    calc generalWassersteinEDist 1 ν μ ^ 2
        = ENNReal.ofReal (generalWassersteinDist 1 ν μ) ^ 2 := by
          rw [generalWassersteinDist_def, ENNReal.ofReal_toReal hW_ne_top]
      _ = ENNReal.ofReal (generalWassersteinDist 1 ν μ ^ 2) :=
          (ENNReal.ofReal_pow ENNReal.toReal_nonneg 2).symm
      _ ≤ ENNReal.ofReal
            (2 * ((1 + Real.log (∫ x, Real.exp (α * dist x x₀ ^ 2) ∂μ)) / α) *
              (klDiv ν μ).toReal) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = 2 * ENNReal.ofReal ((1 + Real.log (∫ x, Real.exp (α * dist x x₀ ^ 2) ∂μ)) / α) *
            klDiv ν μ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two,
            ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hkl]

/-- **Bolley–Villani `W₁` transportation–entropy inequality (`TauCeti.wassersteinEDist` form)**:
when the extended ground distance on `X × X` is jointly measurable, `μ` is a probability measure
with `Integrable (fun x ↦ Real.exp (α * dist x x₀ ^ 2)) μ` (`0 < α`), and `ν` is any probability
measure, `TauCeti.wassersteinEDist 1 ν μ ^ 2 ≤
  2 * ENNReal.ofReal ((1 + Real.log (∫ x, Real.exp (α * dist x x₀ ^ 2) ∂μ)) / α) * klDiv ν μ`. -/
theorem wassersteinEDist_one_sq_le_of_integrable_exp_mul_dist_sq
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {μ : Measure X} [IsProbabilityMeasure μ] (x₀ : X) {α : ℝ} (hα : 0 < α)
    (hexp : Integrable (fun x ↦ Real.exp (α * dist x x₀ ^ 2)) μ)
    (ν : Measure X) [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist 1 ν μ ^ 2 ≤
      2 * ENNReal.ofReal
        ((1 + Real.log (∫ x, Real.exp (α * dist x x₀ ^ 2) ∂μ)) / α) * klDiv ν μ := by
  have h := generalWassersteinEDist_one_sq_le_of_integrable_exp_mul_dist_sq x₀ hα hexp ν
  rwa [generalWassersteinEDist_eq_wassersteinEDist_of_one_le hd le_rfl ν μ,
    ENNReal.ofReal_one] at h

/-- **Bolley–Villani sufficient condition for `HasTransportEntropy`**: when the extended ground
distance on `X × X` is jointly measurable and `μ` is a probability measure with
`Integrable (fun x ↦ Real.exp (α * dist x x₀ ^ 2)) μ` (`0 < α`), `μ` satisfies Marton's `L¹`
transportation–entropy inequality `HasTransportEntropy` with constant
`Real.toNNReal ((1 + Real.log (∫ x, Real.exp (α * dist x x₀ ^ 2) ∂μ)) / α)`. -/
theorem hasTransportEntropy_of_integrable_exp_mul_dist_sq
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {μ : Measure X} [IsProbabilityMeasure μ] (x₀ : X) {α : ℝ} (hα : 0 < α)
    (hexp : Integrable (fun x ↦ Real.exp (α * dist x x₀ ^ 2)) μ) :
    HasTransportEntropy μ
      (Real.toNNReal ((1 + Real.log (∫ x, Real.exp (α * dist x x₀ ^ 2) ∂μ)) / α)) := by
  rw [hasTransportEntropy_iff]
  intro ν hν _
  let φ : X → ℝ := fun x ↦ √α * dist x x₀
  have hφ_sq (x : X) : φ x ^ 2 = α * dist x x₀ ^ 2 := by
    dsimp only [φ]; rw [mul_pow, Real.sq_sqrt hα.le]
  have hexp_φ : Integrable (fun x ↦ Real.exp (φ x ^ 2)) μ := by
    simp_rw [hφ_sq]; exact hexp
  have hL0 : 0 ≤ Real.log (∫ x, Real.exp (α * dist x x₀ ^ 2) ∂μ) := by
    have h := log_integral_exp_sq_nonneg hexp_φ
    simp_rw [hφ_sq] at h
    exact h
  have hnn : 0 ≤ (1 + Real.log (∫ x, Real.exp (α * dist x x₀ ^ 2) ∂μ)) / α :=
    div_nonneg (by linarith) hα.le
  refine (wassersteinEDist_one_sq_le_of_integrable_exp_mul_dist_sq hd x₀ hα hexp ν).trans_eq ?_
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hnn]

/-- Second-countable specialization of
`InformationTheory.wassersteinEDist_one_sq_le_of_integrable_exp_mul_dist_sq`, discharging joint
measurability of `edist` automatically. -/
theorem wassersteinEDist_one_sq_le_of_integrable_exp_mul_dist_sq_of_secondCountable
    [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
    (x₀ : X) {α : ℝ} (hα : 0 < α)
    (hexp : Integrable (fun x ↦ Real.exp (α * dist x x₀ ^ 2)) μ)
    (ν : Measure X) [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist 1 ν μ ^ 2 ≤
      2 * ENNReal.ofReal
        ((1 + Real.log (∫ x, Real.exp (α * dist x x₀ ^ 2) ∂μ)) / α) * klDiv ν μ :=
  wassersteinEDist_one_sq_le_of_integrable_exp_mul_dist_sq measurable_edist x₀ hα hexp ν

/-- Second-countable specialization of
`InformationTheory.hasTransportEntropy_of_integrable_exp_mul_dist_sq`, discharging joint
measurability of `edist` automatically. -/
theorem hasTransportEntropy_of_integrable_exp_mul_dist_sq_of_secondCountable
    [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
    (x₀ : X) {α : ℝ} (hα : 0 < α)
    (hexp : Integrable (fun x ↦ Real.exp (α * dist x x₀ ^ 2)) μ) :
    HasTransportEntropy μ
      (Real.toNNReal ((1 + Real.log (∫ x, Real.exp (α * dist x x₀ ^ 2) ∂μ)) / α)) :=
  hasTransportEntropy_of_integrable_exp_mul_dist_sq measurable_edist x₀ hα hexp

end WassersteinAndTransport

/-! ### Concrete positive and sharpness witnesses on `ℝ` -/

section Witnesses

/-- Under the standard Gaussian `gaussianReal 0 1`, `x ↦ Real.exp ((1 / 4) * dist x 0 ^ 2)` is
integrable. -/
theorem integrable_exp_quarter_dist_sq_gaussianReal_zero_one :
    Integrable (fun x : ℝ ↦ Real.exp ((1 / 4 : ℝ) * dist x 0 ^ 2)) (gaussianReal 0 1) := by
  have heq : (fun x : ℝ ↦ Real.exp ((1 / 4 : ℝ) * dist x 0 ^ 2)) =
      fun x : ℝ ↦ Real.exp (1 * ((1 / 4 : ℝ) * x ^ 2)) := by
    ext x; simp
  rw [heq]
  exact (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff
    (1 / 4 : ℝ) (1 : ℝ)).mpr (by norm_num)

/-- Under the standard Gaussian `gaussianReal 0 1`, the exponential-square moment at `α = 1 / 4`
around `0` equals `√2`. -/
theorem integral_exp_quarter_dist_sq_gaussianReal_zero_one :
    ∫ x : ℝ, Real.exp ((1 / 4 : ℝ) * dist x 0 ^ 2) ∂gaussianReal 0 1 = √2 := by
  have heq : (fun x : ℝ ↦ Real.exp ((1 / 4 : ℝ) * dist x 0 ^ 2)) =
      fun x : ℝ ↦ Real.exp ((1 / 4 : ℝ) * x ^ 2) := by
    ext x; simp
  rw [heq]
  have hmgf := TauCeti.Probability.mgf_sq_gaussianReal_one (0 : ℝ)
    (t := (1 / 4 : ℝ)) (by norm_num : (1 / 4 : ℝ) < 2⁻¹)
  rw [mgf] at hmgf
  simp only [zero_pow two_ne_zero, zero_mul, zero_div, Real.exp_zero, mul_one] at hmgf
  rw [hmgf]
  have hsub : (1 - 2 * (1 / 4 : ℝ)) = (2 : ℝ)⁻¹ := by norm_num
  have hexp_eq : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by norm_num
  rw [hsub, hexp_eq, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two,
    inv_inv, ← Real.sqrt_eq_rpow]

/-- Concrete Bolley–Villani positive witness on `ℝ`: applying the Gaussian exponential-square
bound at `α = 1 / 4` and `x₀ = 0` yields `HasTransportEntropy (gaussianReal 0 1) c` with
`c = Real.toNNReal (4 + 2 * Real.log 2)`. -/
theorem hasTransportEntropy_gaussianReal_zero_one_bolleyVillani :
    HasTransportEntropy (gaussianReal 0 1) (Real.toNNReal (4 + 2 * Real.log 2)) := by
  have h := hasTransportEntropy_of_integrable_exp_mul_dist_sq_of_secondCountable
    (μ := gaussianReal 0 1) (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)
    integrable_exp_quarter_dist_sq_gaussianReal_zero_one
  have hlog : Real.log √2 = Real.log 2 / 2 := by
    have hpow := Real.log_pow √2 2
    rw [Real.sq_sqrt zero_le_two] at hpow
    push_cast at hpow
    linarith
  have hval : (1 + Real.log (∫ x : ℝ, Real.exp ((1 / 4 : ℝ) * dist x 0 ^ 2)
      ∂gaussianReal 0 1)) / (1 / 4 : ℝ) = 4 + 2 * Real.log 2 := by
    rw [integral_exp_quarter_dist_sq_gaussianReal_zero_one, hlog]
    ring
  rwa [hval] at h

/-- Explicit `1`-Wasserstein transportation–entropy bound for `gaussianReal 0 1` obtained via the
Bolley–Villani weighted Pinsker inequality at `α = 1 / 4`. -/
theorem wassersteinEDist_one_sq_gaussianReal_zero_one_le
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist 1 ν (gaussianReal 0 1) ^ 2 ≤
      2 * ENNReal.ofReal (4 + 2 * Real.log 2) * klDiv ν (gaussianReal 0 1) := by
  have h := wassersteinEDist_one_sq_le_of_integrable_exp_mul_dist_sq_of_secondCountable
    (μ := gaussianReal 0 1) (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)
    integrable_exp_quarter_dist_sq_gaussianReal_zero_one ν
  have hlog : Real.log √2 = Real.log 2 / 2 := by
    have hpow := Real.log_pow √2 2
    rw [Real.sq_sqrt zero_le_two] at hpow
    push_cast at hpow
    linarith
  have hval : (1 + Real.log (∫ x : ℝ, Real.exp ((1 / 4 : ℝ) * dist x 0 ^ 2)
      ∂gaussianReal 0 1)) / (1 / 4 : ℝ) = 4 + 2 * Real.log 2 := by
    rw [integral_exp_quarter_dist_sq_gaussianReal_zero_one, hlog]
    ring
  rwa [hval] at h

/-- **Sharpness witness on `ℝ` (`gaussianReal 0 1`)**: for every `c : ℝ≥0` with `c < 1`,
`HasTransportEntropy (gaussianReal 0 1) c` fails, as witnessed by `ν = gaussianReal 1 1` with
`klDiv (gaussianReal 1 1) (gaussianReal 0 1) = ENNReal.ofReal (1 / 2) < ∞`. -/
theorem not_hasTransportEntropy_gaussianReal_zero_one_of_lt_one (c : ℝ≥0) (hc : c < 1) :
    ¬ HasTransportEntropy (gaussianReal 0 1) c := by
  rw [hasTransportEntropy_iff]
  intro hT
  have hkl_ne : klDiv (gaussianReal 1 1) (gaussianReal 0 1) ≠ ∞ :=
    klDiv_gaussianReal_ne_top one_ne_zero one_ne_zero
  have hkl_eq : klDiv (gaussianReal 1 1) (gaussianReal 0 1) = ENNReal.ofReal (1 / 2) := by
    rw [klDiv_gaussianReal 1 0 one_ne_zero one_ne_zero]
    congr 1
    simp only [NNReal.coe_one, div_self one_ne_zero, Real.log_one]
    norm_num
  have hint1 : Integrable (id : ℝ → ℝ) (gaussianReal 1 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hint0 : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hw_ge : (1 : ℝ≥0∞) ≤ TauCeti.wassersteinEDist 1 (gaussianReal 1 1) (gaussianReal 0 1) := by
    have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
      (LipschitzWith.id (α := ℝ)) hint1 hint0
    simpa [integral_id_gaussianReal] using hkr
  have hle := hT (gaussianReal 1 1) inferInstance hkl_ne
  rw [hkl_eq] at hle
  have hsq : (1 : ℝ≥0∞) ≤ 2 * (c : ℝ≥0∞) * ENNReal.ofReal (1 / 2) := by
    calc (1 : ℝ≥0∞) = 1 ^ 2 := (one_pow 2).symm
      _ ≤ TauCeti.wassersteinEDist 1 (gaussianReal 1 1) (gaussianReal 0 1) ^ 2 :=
          pow_le_pow_left hw_ge 2
      _ ≤ 2 * (c : ℝ≥0∞) * ENNReal.ofReal (1 / 2) := hle
  have hrhs : 2 * (c : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = (c : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hrhs] at hsq
  exact not_lt_of_ge hsq (ENNReal.coe_lt_coe.mpr hc)

/-- **Sharpness witness on `ℝ` (`TauCeti.Probability.rademacherMeasure`)**: at `ν = Measure.dirac 1`
and unit weight `φ = fun _ ↦ 1`,
`klDiv ν TauCeti.Probability.rademacherMeasure = ENNReal.ofReal (Real.log 2) < ∞` while
`ProbabilityTheory.weightedTVDist φ ν TauCeti.Probability.rademacherMeasure = 1`, so any constant
`c : ℝ` with `2 * c * Real.log 2 < 1` violates the weighted Pinsker bound. -/
theorem not_weightedTVDist_sq_le_dirac_one_rademacherMeasure (c : ℝ) (hc : 2 * c * Real.log 2 < 1) :
    ¬ (ProbabilityTheory.weightedTVDist (fun _ : ℝ ↦ (1 : ℝ)) (Measure.dirac 1)
        TauCeti.Probability.rademacherMeasure ^ 2 ≤
      2 * c * (klDiv (Measure.dirac 1) TauCeti.Probability.rademacherMeasure).toReal) := by
  have hwtv : ProbabilityTheory.weightedTVDist (fun _ : ℝ ↦ (1 : ℝ)) (Measure.dirac 1)
      TauCeti.Probability.rademacherMeasure = 1 := by
    rw [ProbabilityTheory.weightedTVDist_one, tvDist_dirac_left, Measure.real,
      TauCeti.Probability.rademacherMeasure_singleton]
    norm_num
  have hkl : (klDiv (Measure.dirac 1) TauCeti.Probability.rademacherMeasure).toReal =
      Real.log 2 := by
    rw [klDiv_dirac_one_rademacherMeasure, ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
  rw [hwtv, hkl, one_pow]
  exact not_le_of_gt hc

/-- **Non-constant weight witness on `ℝ`**: for the unbounded weight `φ(x) = |x| / 2`,
`μ = gaussianReal 0 1`, and `ν = gaussianReal 1 1`, the weighted $f$-variation distance is
strictly positive (`1 / 2 ≤ fVariationDist φ ν μ`) and satisfies the Bolley–Villani upper bound
`fVariationDist φ ν μ ^ 2 ≤ 1 + Real.log √2`. -/
theorem fVariationDist_half_abs_gaussianReal_bounds :
    (1 / 2 : ℝ) ≤ fVariationDist (fun x : ℝ ↦ |x| / 2) (gaussianReal 1 1) (gaussianReal 0 1) ∧
      fVariationDist (fun x : ℝ ↦ |x| / 2) (gaussianReal 1 1) (gaussianReal 0 1) ^ 2 ≤
        1 + Real.log √2 := by
  let φ : ℝ → ℝ := fun x ↦ |x| / 2
  have hφ : Measurable φ := (continuous_abs.div_const 2).measurable
  have hφ0 : ∀ x, 0 ≤ φ x := fun x ↦ div_nonneg (abs_nonneg x) zero_le_two
  have hφ_sq (x : ℝ) : φ x ^ 2 = (1 / 4 : ℝ) * dist x 0 ^ 2 := by
    dsimp only [φ]
    simp only [Real.dist_eq, sub_zero, div_pow, sq_abs]
    ring
  have hexp : Integrable (fun x : ℝ ↦ Real.exp (φ x ^ 2)) (gaussianReal 0 1) := by
    simp_rw [hφ_sq]
    exact integrable_exp_quarter_dist_sq_gaussianReal_zero_one
  have hkl : klDiv (gaussianReal 1 1) (gaussianReal 0 1) ≠ ∞ :=
    klDiv_gaussianReal_ne_top one_ne_zero one_ne_zero
  have hφμ : Integrable φ (gaussianReal 0 1) := integrable_of_integrable_exp_sq hφ hexp
  have hφν : Integrable φ (gaussianReal 1 1) :=
    integrable_of_integrable_exp_sq_of_klDiv_ne_top hφ hexp hkl
  refine ⟨?_, ?_⟩
  · let g : ℝ → ℝ := fun x ↦ x / 2
    have hg : Measurable g := (continuous_id.div_const 2).measurable
    have hle : ∀ x, |g x| ≤ φ x := fun x ↦ by
      dsimp only [g, φ]
      rw [abs_div, abs_two]
    have hdiff : ∫ x, g x ∂gaussianReal 0 1 - ∫ x, g x ∂gaussianReal 1 1 = -(1 / 2 : ℝ) := by
      dsimp only [g]
      rw [integral_div, integral_div, integral_id_gaussianReal, integral_id_gaussianReal]
      norm_num
    rw [fVariationDist_comm, fVariationDist_eq_weightedTVDist_of_integrable hφμ hφν]
    calc (1 / 2 : ℝ) = |∫ x, g x ∂gaussianReal 0 1 - ∫ x, g x ∂gaussianReal 1 1| := by
          rw [hdiff]; norm_num
      _ ≤ ProbabilityTheory.weightedTVDist φ (gaussianReal 0 1) (gaussianReal 1 1) :=
          ProbabilityTheory.abs_integral_sub_le_weightedTVDist hφμ hφν hg hle
  · have hbv := fVariationDist_sq_le_of_integrable_exp_sq hφ hφ0 hexp hkl
    have hkl_toReal : (klDiv (gaussianReal 1 1) (gaussianReal 0 1)).toReal = 1 / 2 := by
      rw [toReal_klDiv_gaussianReal_same_var 1 0 one_ne_zero]
      norm_num
    simp_rw [hφ_sq] at hbv
    rw [integral_exp_quarter_dist_sq_gaussianReal_zero_one, hkl_toReal, fVariationDist_comm] at hbv
    linarith

end Witnesses

end InformationTheory
