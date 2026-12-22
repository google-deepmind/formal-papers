module

public import PaperLib.InformationTheory.FisherInformation.SteinScore
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Density
public import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
public import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
public import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Locally Absolutely Continuous Densities, Stein Scores, and Gaussian Smoothing

A function `p : ℝ → ℝ` is locally absolutely continuous (`IsLocallyAC p`) if it is absolutely
continuous on every compact interval `Set.uIcc a b`. Every locally absolutely continuous function
is continuous, Borel measurable, differentiable Lebesgue-almost everywhere, and satisfies the
fundamental theorem of calculus and integration by parts on every compact interval.

For a nonnegative locally absolutely continuous density `p` with finite Fisher integral
`∫ (p')² / p < ∞`, Cauchy–Schwarz yields automatic Lebesgue integrability `p' ∈ L¹(volume)` and
vanishing at `±∞`, which in turn establishes that `p dx` admits the Stein location score `-p' / p`
in `L²(p dx)` with `locationFisherInfo (p dx) = ENNReal.ofReal (∫ (p')² / p)`. Conversely,
whenever `p dx` admits any Stein location score `ρ ∈ L²(p dx)`, testing against compactly
supported `C¹` functions shows that `ρ = -p' / p` `p dx`-almost everywhere and `∫ (p')² / p < ∞`.

Applied to the canonical Stein density `steinDensity P F H` under `H ∈ L¹(P)` and to Gaussian
convolutions `μ ∗ gaussianReal 0 v` (`v ≠ 0`), this yields global local absolute continuity and
pointwise score representations.

## Main declarations

- `InformationTheory.IsLocallyAC`, `InformationTheory.isLocallyAC_def`,
  `InformationTheory.isLocallyAC_iff`, `InformationTheory.IsLocallyAC.continuous`,
  `InformationTheory.IsLocallyAC.measurable`, `InformationTheory.IsLocallyAC.ae_differentiableAt`,
  `InformationTheory.IsLocallyAC.integral_deriv_eq_sub`,
  `InformationTheory.IsLocallyAC.integral_mul_deriv_eq_deriv_mul`,
  `InformationTheory.ContDiff.isLocallyAC`: local absolute continuity and interval calculus.
- `InformationTheory.IsLocallyAC.ae_deriv_eq_zero_of_eq_zero`,
  `InformationTheory.integrable_deriv_of_isLocallyAC`,
  `InformationTheory.tendsto_atTop_zero_of_isLocallyAC`,
  `InformationTheory.tendsto_atBot_zero_of_isLocallyAC`,
  `InformationTheory.memLp_locallyACDensityScore`, `InformationTheory.locallyACDensityScore`,
  `InformationTheory.hasLocationScore_withDensity_of_isLocallyAC`,
  `InformationTheory.locationFisherInfo_withDensity_of_isLocallyAC`: automatic `L¹` derivative,
  tail vanishing, and Stein location Fisher information for locally AC densities.
- `InformationTheory.ae_eq_neg_deriv_div_of_hasLocationScore`,
  `InformationTheory.integrable_sq_deriv_div_of_hasLocationScore`,
  `InformationTheory.toReal_locationFisherInfo_eq_integral_sq_deriv_div`: converse identification of
  Stein location scores and Fisher finiteness on locally AC densities.
- `InformationTheory.isLocallyAC_steinDensity`, `InformationTheory.ae_deriv_steinDensity_eq`,
  `InformationTheory.ae_deriv_div_steinDensity_eq_neg_condExp`, `InformationTheory.gaussianConvPDF`,
  `InformationTheory.gaussianConvPDF_pos`, `InformationTheory.continuous_gaussianConvPDF`,
  `InformationTheory.conv_gaussianReal_eq_withDensity`,
  `InformationTheory.isLocallyAC_gaussianConvPDF`,
  `InformationTheory.integrable_sq_deriv_div_gaussianConvPDF`: local absolute continuity and score
  identities for Stein densities and Gaussian-smoothed laws.

## References

* N. T. Dung, H. T. P. Thao, *Total variation bounds in the Lindeberg central limit theorem*,
  arXiv:2511.02391 (2025) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace InformationTheory

section LocallyAC

/-- A function `p : ℝ → ℝ` is *locally absolutely continuous* (`IsLocallyAC p`) if it is
absolutely continuous on every compact interval `Set.uIcc a b`. -/
def IsLocallyAC (p : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, AbsolutelyContinuousOnInterval p a b

/-- Definitional unfolding of `IsLocallyAC`. -/
lemma isLocallyAC_def (p : ℝ → ℝ) :
    IsLocallyAC p = ∀ a b : ℝ, AbsolutelyContinuousOnInterval p a b := by rfl

/-- Characterization of `IsLocallyAC p` via interval-wise absolute continuity. -/
@[simp, grind =]
theorem isLocallyAC_iff {p : ℝ → ℝ} :
    IsLocallyAC p ↔ ∀ a b : ℝ, AbsolutelyContinuousOnInterval p a b := Iff.rfl

/-- Every locally absolutely continuous function `p : ℝ → ℝ` is continuous on `ℝ`. -/
theorem IsLocallyAC.continuous {p : ℝ → ℝ} (hp : IsLocallyAC p) : Continuous p := by
  rw [continuous_iff_continuousAt]
  intro x
  have hcon := (hp (x - 1) (x + 1)).continuousOn
  rw [Set.uIcc_of_le (by linarith)] at hcon
  exact hcon.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- Every locally absolutely continuous function `p : ℝ → ℝ` is Borel measurable. -/
@[fun_prop]
theorem IsLocallyAC.measurable {p : ℝ → ℝ} (hp : IsLocallyAC p) : Measurable p :=
  hp.continuous.measurable

/-- Every locally absolutely continuous function `p : ℝ → ℝ` is differentiable Lebesgue-almost
everywhere on `ℝ`. -/
theorem IsLocallyAC.ae_differentiableAt {p : ℝ → ℝ} (hp : IsLocallyAC p) :
    ∀ᵐ x, DifferentiableAt ℝ p x := by
  have hnull : volume {x : ℝ | ¬ DifferentiableAt ℝ p x} = 0 := by
    refine measure_mono_null (t := ⋃ n : ℕ,
        {x : ℝ | ¬ (x ∈ Set.uIcc (-(n : ℝ) - 1) ((n : ℝ) + 1) → DifferentiableAt ℝ p x)})
      (fun x hx ↦ ?_)
      (measure_iUnion_null fun n ↦
        ae_iff.mp (hp (-(n : ℝ) - 1) ((n : ℝ) + 1)).ae_differentiableAt)
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    obtain ⟨_, _⟩ := abs_lt.mp hn
    refine Set.mem_iUnion.mpr ⟨n, fun himp ↦ hx (himp ?_)⟩
    rw [Set.uIcc_of_le (by linarith)]
    exact ⟨by linarith, by linarith⟩
  exact ae_iff.mpr hnull

/-- Fundamental theorem of calculus on `a..b` for a locally absolutely continuous function. -/
theorem IsLocallyAC.integral_deriv_eq_sub {p : ℝ → ℝ} (hp : IsLocallyAC p) (a b : ℝ) :
    ∫ x in a..b, deriv p x = p b - p a :=
  (hp a b).integral_deriv_eq_sub

/-- Integration by parts on `a..b` for two locally absolutely continuous functions. -/
theorem IsLocallyAC.integral_mul_deriv_eq_deriv_mul {p g : ℝ → ℝ}
    (hp : IsLocallyAC p) (hg : IsLocallyAC g) (a b : ℝ) :
    ∫ x in a..b, p x * deriv g x = p b * g b - p a * g a - ∫ x in a..b, deriv p x * g x :=
  (hp a b).integral_mul_deriv_eq_deriv_mul (hg a b)

/-- Every `C¹` function `φ : ℝ → ℝ` is locally absolutely continuous. -/
theorem ContDiff.isLocallyAC {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) : IsLocallyAC φ :=
  fun _ _ ↦ hφ.contDiffOn.absolutelyContinuousOnInterval

/-- Sum of two locally absolutely continuous functions. -/
theorem IsLocallyAC.add {p g : ℝ → ℝ} (hp : IsLocallyAC p) (hg : IsLocallyAC g) :
    IsLocallyAC (p + g) :=
  fun a b ↦ (hp a b).add (hg a b)

/-- Negation of a locally absolutely continuous function. -/
theorem IsLocallyAC.neg {p : ℝ → ℝ} (hp : IsLocallyAC p) : IsLocallyAC (-p) :=
  fun a b ↦ (hp a b).neg

/-- Difference of two locally absolutely continuous functions. -/
theorem IsLocallyAC.sub {p g : ℝ → ℝ} (hp : IsLocallyAC p) (hg : IsLocallyAC g) :
    IsLocallyAC (p - g) :=
  fun a b ↦ (hp a b).sub (hg a b)

/-- Constant multiple of a locally absolutely continuous function. -/
theorem IsLocallyAC.const_mul {p : ℝ → ℝ} (c : ℝ) (hp : IsLocallyAC p) :
    IsLocallyAC (fun x ↦ c * p x) :=
  fun a b ↦ (hp a b).const_mul c

/-- Pointwise product of two locally absolutely continuous functions. -/
theorem IsLocallyAC.mul {p g : ℝ → ℝ} (hp : IsLocallyAC p) (hg : IsLocallyAC g) :
    IsLocallyAC (p * g) :=
  fun a b ↦ (hp a b).mul (hg a b)

end LocallyAC

section FisherDensity

/-- A nonnegative locally absolutely continuous function has vanishing derivative almost everywhere
on its zero locus `{x | p x = 0}`. -/
theorem IsLocallyAC.ae_deriv_eq_zero_of_eq_zero {p : ℝ → ℝ} (hp : IsLocallyAC p)
    (hp_nn : ∀ x, 0 ≤ p x) : ∀ᵐ x, p x = 0 → deriv p x = 0 := by
  filter_upwards [hp.ae_differentiableAt] with x _ hx0
  exact IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y ↦ hx0 ▸ hp_nn y)

/-- Automatic `L¹` derivative: if `p : ℝ → ℝ` is nonnegative, locally absolutely continuous,
Lebesgue integrable, and satisfies `∫ (deriv p)² / p < ∞`, then `deriv p` is Lebesgue
integrable. -/
theorem integrable_deriv_of_isLocallyAC {p : ℝ → ℝ} (hp_ac : IsLocallyAC p)
    (hp_nn : ∀ x, 0 ≤ p x) (hp_int : Integrable p volume)
    (hJ : Integrable (fun x ↦ (deriv p x) ^ 2 / p x) volume) :
    Integrable (deriv p) volume := by
  have hg₁ : MemLp (fun x ↦ deriv p x / √(p x)) 2 volume := by
    refine (memLp_two_iff_integrable_sq
      ((measurable_deriv p).div hp_ac.measurable.sqrt).aestronglyMeasurable).mpr ?_
    refine hJ.congr (ae_of_all _ fun x ↦ ?_)
    change (deriv p x) ^ 2 / p x = (deriv p x / √(p x)) ^ 2
    rw [div_pow, Real.sq_sqrt (hp_nn x)]
  have hg₂ : MemLp (fun x ↦ √(p x)) 2 volume := by
    refine (memLp_two_iff_integrable_sq hp_ac.measurable.sqrt.aestronglyMeasurable).mpr ?_
    refine hp_int.congr (ae_of_all _ fun x ↦ ?_)
    change p x = (√(p x)) ^ 2
    exact (Real.sq_sqrt (hp_nn x)).symm
  refine (hg₁.integrable_mul hg₂).congr (ae_of_all _ fun x ↦ ?_)
  rcases eq_or_ne (p x) 0 with hx0 | hxne
  · have hd0 : deriv p x = 0 :=
      IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y ↦ hx0 ▸ hp_nn y)
    simp [hx0, hd0]
  · have hpos : 0 < p x := lt_of_le_of_ne (hp_nn x) (Ne.symm hxne)
    exact div_mul_cancel₀ (deriv p x) (Real.sqrt_ne_zero'.mpr hpos)

/-- Automatic vanishing at `+∞`: a nonnegative, locally absolutely continuous, integrable function
`p : ℝ → ℝ` with `Integrable (deriv p) volume` tends to `0` at `atTop`. -/
theorem tendsto_atTop_zero_of_isLocallyAC {p : ℝ → ℝ} (hp_ac : IsLocallyAC p)
    (hp_nn : ∀ x, 0 ≤ p x) (hp_int : Integrable p volume)
    (hp'_int : Integrable (deriv p) volume) :
    Filter.Tendsto p Filter.atTop (𝓝 0) := by
  have htend_int : Tendsto (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, deriv p t) atTop
      (𝓝 (∫ t in Set.Ioi 0, deriv p t)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hp'_int.integrableOn tendsto_id
  set L : ℝ := p 0 + ∫ t in Set.Ioi 0, deriv p t
  have hp_lim : Tendsto p atTop (𝓝 L) :=
    (tendsto_const_nhds.add htend_int).congr fun x ↦ by
      rw [hp_ac.integral_deriv_eq_sub 0 x]; ring
  have hL_nn : 0 ≤ L := ge_of_tendsto hp_lim (Eventually.of_forall hp_nn)
  rcases eq_or_ne L 0 with hL0 | hL_ne
  · rwa [← hL0]
  · exfalso
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL_ne)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hp_lim (L / 2) (half_pos hL_pos)
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ L / 2) (Set.Ioi M) volume := by
      refine hp_int.integrableOn.mono' aestronglyMeasurable_const
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
      rw [Real.norm_of_nonneg (half_pos hL_pos).le]
      have hdist := hM x hx.le
      rw [Real.dist_eq, abs_sub_lt_iff] at hdist
      linarith
    have hfin := hconst_int.2
    rw [HasFiniteIntegral, setLIntegral_const, Real.volume_Ioi,
      ENNReal.mul_top (eNorm_ne_zero.mpr (by positivity))] at hfin
    exact lt_irrefl _ hfin

/-- Automatic vanishing at `-∞`: a nonnegative, locally absolutely continuous, integrable function
`p : ℝ → ℝ` with `Integrable (deriv p) volume` tends to `0` at `atBot`. -/
theorem tendsto_atBot_zero_of_isLocallyAC {p : ℝ → ℝ} (hp_ac : IsLocallyAC p)
    (hp_nn : ∀ x, 0 ≤ p x) (hp_int : Integrable p volume)
    (hp'_int : Integrable (deriv p) volume) :
    Filter.Tendsto p Filter.atBot (𝓝 0) := by
  have htend_int : Tendsto (fun x : ℝ ↦ ∫ t in x..(0 : ℝ), deriv p t) atBot
      (𝓝 (∫ t in Set.Iic 0, deriv p t)) :=
    intervalIntegral_tendsto_integral_Iic 0 hp'_int.integrableOn tendsto_id
  set L : ℝ := p 0 - ∫ t in Set.Iic 0, deriv p t
  have hp_lim : Tendsto p atBot (𝓝 L) :=
    (tendsto_const_nhds.sub htend_int).congr fun x ↦ by
      rw [hp_ac.integral_deriv_eq_sub x 0]; ring
  have hL_nn : 0 ≤ L := ge_of_tendsto hp_lim (Eventually.of_forall hp_nn)
  rcases eq_or_ne L 0 with hL0 | hL_ne
  · rwa [← hL0]
  · exfalso
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL_ne)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hp_lim.comp tendsto_neg_atTop_atBot)
      (L / 2) (half_pos hL_pos)
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ L / 2) (Set.Iic (-M)) volume := by
      refine hp_int.integrableOn.mono' aestronglyMeasurable_const
        (ae_restrict_of_forall_mem measurableSet_Iic fun x hx ↦ ?_)
      rw [Real.norm_of_nonneg (half_pos hL_pos).le]
      have hxle : x ≤ -M := Set.mem_Iic.mp hx
      have hdist : dist ((p ∘ Neg.neg) (-x)) L < L / 2 := hM (-x) (by linarith)
      simp only [Function.comp_apply, neg_neg, Real.dist_eq, abs_sub_lt_iff] at hdist
      linarith
    have hfin := hconst_int.2
    rw [HasFiniteIntegral, setLIntegral_const, Real.volume_Iic,
      ENNReal.mul_top (eNorm_ne_zero.mpr (by positivity))] at hfin
    exact lt_irrefl _ hfin

private lemma mul_neg_deriv_div_self_of_nonneg {p : ℝ → ℝ} (hp_nn : ∀ x, 0 ≤ p x) (x : ℝ) :
    p x * (-deriv p x / p x) = -deriv p x := by
  rcases eq_or_ne (p x) 0 with hx0 | hxne
  · have hd0 : deriv p x = 0 :=
      IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y ↦ hx0 ▸ hp_nn y)
    simp [hx0, hd0]
  · exact mul_div_cancel₀ (-deriv p x) hxne

private lemma mul_sq_neg_deriv_div_self (p : ℝ → ℝ) (x : ℝ) :
    p x * (-deriv p x / p x) ^ 2 = (deriv p x) ^ 2 / p x := by
  rcases eq_or_ne (p x) 0 with hx0 | hxne
  · simp [hx0]
  · field_simp [hxne]

/-- Square-integrability of `-deriv p / p` under `volume.withDensity (ENNReal.ofReal ∘ p)` for a
locally absolutely continuous density `p ≥ 0`. -/
theorem memLp_locallyACDensityScore {p : ℝ → ℝ} (hp_ac : IsLocallyAC p) (hp_nn : ∀ x, 0 ≤ p x)
    (hJ : Integrable (fun x ↦ (deriv p x) ^ 2 / p x) volume) :
    MemLp (fun x ↦ -deriv p x / p x) 2 (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) := by
  have hp_meas : Measurable p := hp_ac.measurable
  have hg_meas : Measurable (fun x ↦ -deriv p x / p x) := (measurable_deriv p).neg.div hp_meas
  rw [memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable,
    integrable_withDensity_iff_integrable_smul' hp_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact hJ.congr (ae_of_all _ fun x ↦ by
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hp_nn x), mul_sq_neg_deriv_div_self p x])

/-- The `L²` Stein location score `x ↦ -deriv p x / p x` for a locally absolutely continuous
density `p ≥ 0` with finite Fisher integral. -/
noncomputable def locallyACDensityScore (p : ℝ → ℝ) (hp_ac : IsLocallyAC p)
    (hp_nn : ∀ x, 0 ≤ p x) (hJ : Integrable (fun x ↦ (deriv p x) ^ 2 / p x) volume) :
    Lp ℝ 2 (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) :=
  (memLp_locallyACDensityScore hp_ac hp_nn hJ).toLp (fun x ↦ -deriv p x / p x)

/-- Definitional unfolding of `locallyACDensityScore`. -/
lemma locallyACDensityScore_def (p : ℝ → ℝ) (hp_ac : IsLocallyAC p) (hp_nn : ∀ x, 0 ≤ p x)
    (hJ : Integrable (fun x ↦ (deriv p x) ^ 2 / p x) volume) :
    locallyACDensityScore p hp_ac hp_nn hJ =
      (memLp_locallyACDensityScore hp_ac hp_nn hJ).toLp (fun x ↦ -deriv p x / p x) := by rfl

/-- Almost-everywhere pointwise formula for `locallyACDensityScore`. -/
theorem locallyACDensityScore_ae_eq (p : ℝ → ℝ) (hp_ac : IsLocallyAC p) (hp_nn : ∀ x, 0 ≤ p x)
    (hJ : Integrable (fun x ↦ (deriv p x) ^ 2 / p x) volume) :
    (locallyACDensityScore p hp_ac hp_nn hJ : ℝ → ℝ) =ᵐ[
        volume.withDensity fun x ↦ ENNReal.ofReal (p x)]
      fun x ↦ -deriv p x / p x :=
  (memLp_locallyACDensityScore hp_ac hp_nn hJ).coeFn_toLp

/-- Locally absolutely continuous Lebesgue density Stein score: if `p : ℝ → ℝ` is locally
absolutely continuous, nonnegative, has unit integral, and has integrable `(deriv p)² / p`, then
`p dx` admits `locallyACDensityScore` as its Stein location score. -/
theorem hasLocationScore_withDensity_of_isLocallyAC {p : ℝ → ℝ} (hp_ac : IsLocallyAC p)
    (hp_nn : ∀ x, 0 ≤ p x) (hp_mass : ∫ x, p x = 1)
    (hJ : Integrable (fun x ↦ (deriv p x) ^ 2 / p x) volume) :
    HasLocationScore (volume.withDensity fun x ↦ ENNReal.ofReal (p x))
      (locallyACDensityScore p hp_ac hp_nn hJ) := by
  have hp_int : Integrable p volume := by
    by_contra hni
    rw [integral_undef hni] at hp_mass
    exact zero_ne_one hp_mass
  have hp'_int : Integrable (deriv p) volume :=
    integrable_deriv_of_isLocallyAC hp_ac hp_nn hp_int hJ
  have hp_top : Tendsto p atTop (𝓝 0) :=
    tendsto_atTop_zero_of_isLocallyAC hp_ac hp_nn hp_int hp'_int
  have hp_bot : Tendsto p atBot (𝓝 0) :=
    tendsto_atBot_zero_of_isLocallyAC hp_ac hp_nn hp_int hp'_int
  have hp_meas : Measurable p := hp_ac.measurable
  refine hasLocationScore_iff.mpr ⟨⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ hp_nn), hp_mass,
      ENNReal.ofReal_one]⟩, fun φ hφ ⟨A, hA⟩ ⟨B, hB⟩ ↦ ?_⟩
  have hφ_m : Measurable φ := hφ.continuous.measurable
  have hpφ'_int : Integrable (fun x ↦ p x * deriv φ x) volume :=
    (hp_int.norm.const_mul B).mono'
      (hp_meas.mul (hφ.continuous_deriv le_rfl).measurable).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hB x) (abs_nonneg _))
  have hp'φ_int : Integrable (fun x ↦ deriv p x * φ x) volume :=
    (hp'_int.norm.const_mul A).mono'
      ((measurable_deriv p).mul hφ_m).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hA x) (abs_nonneg _))
  have h_ibp : ∫ x, p x * deriv φ x = -∫ x, deriv p x * φ x := by
    have ht_lhs : Tendsto (fun n : ℕ ↦ ∫ x in (-(n : ℝ))..(n : ℝ), p x * deriv φ x) atTop
        (𝓝 (∫ x, p x * deriv φ x)) :=
      intervalIntegral_tendsto_integral hpφ'_int
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
    have ht_rhs : Tendsto (fun n : ℕ ↦ ∫ x in (-(n : ℝ))..(n : ℝ), deriv p x * φ x) atTop
        (𝓝 (∫ x, deriv p x * φ x)) :=
      intervalIntegral_tendsto_integral hp'φ_int
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
    have ht_top : Tendsto (fun n : ℕ ↦ p n * φ n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using (hp_top.comp tendsto_natCast_atTop_atTop).mul_const A)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn n)]
      exact mul_le_mul_of_nonneg_left (hA n) (hp_nn n)
    have ht_bot : Tendsto (fun n : ℕ ↦ p (-(n : ℝ)) * φ (-(n : ℝ))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using (hp_bot.comp
          (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).mul_const A)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn (-(n : ℝ)))]
      exact mul_le_mul_of_nonneg_left (hA (-(n : ℝ))) (hp_nn (-(n : ℝ)))
    have h_lim_eq : Tendsto (fun n : ℕ ↦ ∫ x in (-(n : ℝ))..(n : ℝ), p x * deriv φ x) atTop
        (𝓝 (0 - 0 - ∫ x, deriv p x * φ x)) :=
      ((ht_top.sub ht_bot).sub ht_rhs).congr fun n ↦
        (hp_ac.integral_mul_deriv_eq_deriv_mul (ContDiff.isLocallyAC hφ) (-(n : ℝ)) (n : ℝ)).symm
    have h_eq := tendsto_nhds_unique ht_lhs h_lim_eq
    linarith
  rw [integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    show (∫ x, (ENNReal.ofReal (p x)).toReal • deriv φ x) = ∫ x, p x * deriv φ x from
      integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hp_nn x)]),
    h_ibp,
    integral_congr_ae ((locallyACDensityScore_ae_eq p hp_ac hp_nn hJ).mono fun x hx ↦
      show φ x * locallyACDensityScore p hp_ac hp_nn hJ x = φ x * (-deriv p x / p x) by rw [hx]),
    integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hp_nn x),
    show p x * (φ x * (-deriv p x / p x)) = φ x * (p x * (-deriv p x / p x)) by ring,
    mul_neg_deriv_div_self_of_nonneg hp_nn x]
  ring

/-- Classical Fisher information integral formula `J(p dx) = ENNReal.ofReal (∫ (p')² / p)` for a
locally absolutely continuous density `p ≥ 0`. -/
theorem locationFisherInfo_withDensity_of_isLocallyAC {p : ℝ → ℝ} (hp_ac : IsLocallyAC p)
    (hp_nn : ∀ x, 0 ≤ p x) (hp_mass : ∫ x, p x = 1)
    (hJ : Integrable (fun x ↦ (deriv p x) ^ 2 / p x) volume) :
    locationFisherInfo (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) =
      ENNReal.ofReal (∫ x, (deriv p x) ^ 2 / p x) := by
  rw [(hasLocationScore_withDensity_of_isLocallyAC hp_ac hp_nn hp_mass hJ).locationFisherInfo_eq,
    locallyACDensityScore_def, MemLp.norm_toLp_sq,
    integral_withDensity_eq_integral_toReal_smul hp_ac.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hp_nn x), Real.norm_eq_abs, sq_abs,
    mul_sq_neg_deriv_div_self p x]

private lemma const_of_integral_mul_deriv_eq_zero {F : ℝ → ℝ} (hF : Continuous F)
    (hzero : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∫ x, F x * deriv φ x = 0)
    (a b : ℝ) : F a = F b := by
  suffices h : ∀ η : ℝ, 0 < η → |F a - F b| ≤ η by
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_forall_pos_le_add fun η hη ↦ by
      simpa using h η hη))
  intro η hη
  obtain ⟨δ₁, hδ₁, ha_ball⟩ :=
    Metric.continuousAt_iff.mp (hF.continuousAt (x := a)) (η / 3) (by positivity)
  obtain ⟨δ₂, hδ₂, hb_ball⟩ :=
    Metric.continuousAt_iff.mp (hF.continuousAt (x := b)) (η / 3) (by positivity)
  set ε : ℝ := min δ₁ δ₂
  have hε : 0 < ε := lt_min hδ₁ hδ₂
  let bumpA : ContDiffBump a := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  let bumpB : ContDiffBump b := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  let ψA : ℝ → ℝ := bumpA.normed volume
  let ψB : ℝ → ℝ := bumpB.normed volume
  have hψA_int : Integrable ψA volume := bumpA.integrable_normed
  have hψB_int : Integrable ψB volume := bumpB.integrable_normed
  set R : ℝ := max |a| |b| + ε + 1
  have hR_pos : 0 < R := by positivity
  have hψA_zero : ∀ t, |t| ≥ R → ψA t = 0 := fun t ht ↦ by
    by_contra hne
    have hmem : t ∈ Metric.ball a ε := by
      simpa only [ψA, bumpA.support_normed_eq] using Function.mem_support.mpr hne
    rw [Metric.mem_ball, Real.dist_eq] at hmem
    have ha_le : |a| ≤ max |a| |b| := le_max_left _ _
    linarith [abs_sub_abs_le_abs_sub t a, le_abs_self t, neg_le_abs t]
  have hψB_zero : ∀ t, |t| ≥ R → ψB t = 0 := fun t ht ↦ by
    by_contra hne
    have hmem : t ∈ Metric.ball b ε := by
      simpa only [ψB, bumpB.support_normed_eq] using Function.mem_support.mpr hne
    rw [Metric.mem_ball, Real.dist_eq] at hmem
    have hb_le : |b| ≤ max |a| |b| := le_max_right _ _
    linarith [abs_sub_abs_le_abs_sub t b, le_abs_self t, neg_le_abs t]
  let Φ : ℝ → ℝ := fun x ↦ ∫ t in (-R)..x, (ψA t - ψB t)
  have hΦ_hd (x : ℝ) : HasDerivAt Φ (ψA x - ψB x) x :=
    intervalIntegral.integral_hasDerivAt_right
      ((bumpA.continuous_normed.sub bumpB.continuous_normed).intervalIntegrable _ _)
      ((bumpA.continuous_normed.sub bumpB.continuous_normed).stronglyMeasurableAtFilter _ _)
      (bumpA.continuous_normed.sub bumpB.continuous_normed).continuousAt
  have hΦ_der : deriv Φ = fun x ↦ ψA x - ψB x := funext fun x ↦ (hΦ_hd x).deriv
  have hΦ_c1 : ContDiff ℝ 1 Φ :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hΦ_hd x).differentiableAt,
      hΦ_der ▸ (bumpA.continuous_normed.sub bumpB.continuous_normed)⟩
  have hΦ_zero_out : ∀ x ∉ Set.Icc (-R) R, Φ x = 0 := by
    intro x hx
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx_lt | hx_gt
    · dsimp only [Φ]
      rw [intervalIntegral.integral_symm,
        intervalIntegral.integral_of_le hx_lt.le,
        setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_, neg_zero]
      have htabs : |t| ≥ R := by
        rw [abs_of_neg (by linarith [ht.2])]
        linarith [ht.2]
      rw [hψA_zero t htabs, hψB_zero t htabs, sub_zero]
    · have hRR : ∫ t in (-R)..R, (ψA t - ψB t) = 0 := by
        have h_all : ∫ t in (-R)..R, (ψA t - ψB t) = ∫ t, (ψA t - ψB t) := by
          rw [intervalIntegral.integral_of_le (by linarith)]
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
          rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
          have htabs : |t| ≥ R := by
            rcases ht with h1 | h2
            · rw [abs_of_nonpos (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          rw [hψA_zero t htabs, hψB_zero t htabs, sub_zero]
        rw [h_all, integral_sub hψA_int hψB_int, bumpA.integral_normed, bumpB.integral_normed,
          sub_self]
      have hRx : ∫ t in R..x, (ψA t - ψB t) = 0 := by
        rw [intervalIntegral.integral_of_le hx_gt.le]
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
        have htabs : |t| ≥ R := by
          rw [abs_of_pos (by linarith [ht.1])]
          linarith [ht.1]
        rw [hψA_zero t htabs, hψB_zero t htabs, sub_zero]
      have hint1 : IntervalIntegrable (fun t ↦ ψA t - ψB t) volume (-R) R :=
        (hψA_int.sub hψB_int).intervalIntegrable
      have hint2 : IntervalIntegrable (fun t ↦ ψA t - ψB t) volume R x :=
        (hψA_int.sub hψB_int).intervalIntegrable
      dsimp only [Φ]
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hRR, hRx, add_zero]
  have hΦ_cs : HasCompactSupport Φ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx ↦ by
      by_contra hnot
      exact hx (hΦ_zero_out x hnot)
  have hFΦ := hzero Φ hΦ_c1 hΦ_cs
  rw [hΦ_der] at hFΦ
  have hFA_int : Integrable (fun x ↦ F x * ψA x) volume :=
    (hF.mul bumpA.continuous_normed).integrable_of_hasCompactSupport
      bumpA.hasCompactSupport_normed.mul_left
  have hFB_int : Integrable (fun x ↦ F x * ψB x) volume :=
    (hF.mul bumpB.continuous_normed).integrable_of_hasCompactSupport
      bumpB.hasCompactSupport_normed.mul_left
  have hint_eq : ∫ x, F x * ψA x = ∫ x, F x * ψB x := by
    have hsplit : (fun x ↦ F x * (ψA x - ψB x)) = fun x ↦ F x * ψA x - F x * ψB x :=
      funext fun x ↦ by ring
    rw [hsplit, integral_sub hFA_int hFB_int] at hFΦ
    linarith
  have h_errA : |(∫ x, F x * ψA x) - F a| ≤ η / 3 := by
    have h1 : (∫ x, F x * ψA x) - F a = ∫ x, (F x - F a) * ψA x := by
      have hFa : ∫ x, F a * ψA x = F a := by
        rw [integral_const_mul, bumpA.integral_normed, mul_one]
      nth_rw 1 [← hFa]
      rw [← integral_sub hFA_int (hψA_int.const_mul (F a))]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; ring)
    rw [h1, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hnormA : Integrable (fun x ↦ ‖(F x - F a) * ψA x‖) volume :=
      (hFA_int.sub (hψA_int.const_mul (F a))).norm.congr
        (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring_nf)
    calc
      ∫ x, ‖(F x - F a) * ψA x‖ ≤ ∫ x, (η / 3) * ψA x := by
        refine integral_mono hnormA (hψA_int.const_mul (η / 3)) fun x ↦ ?_
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bumpA.nonneg_normed x)]
        by_cases hx : x ∈ Function.support ψA
        · have hx_ball : x ∈ Metric.ball a ε := by
            simpa only [ψA, bumpA.support_normed_eq] using hx
          have hdist : dist (F x) (F a) < η / 3 :=
            ha_ball (lt_of_lt_of_le (Metric.mem_ball.mp hx_ball) (min_le_left _ _))
          rw [Real.dist_eq] at hdist
          exact mul_le_mul_of_nonneg_right hdist.le (bumpA.nonneg_normed x)
        · have hx0 : ψA x = 0 := Function.notMem_support.mp hx
          change |F x - F a| * ψA x ≤ (η / 3) * ψA x
          rw [hx0, mul_zero, mul_zero]
      _ = η / 3 := by rw [integral_const_mul, bumpA.integral_normed, mul_one]
  have h_errB : |(∫ x, F x * ψB x) - F b| ≤ η / 3 := by
    have h1 : (∫ x, F x * ψB x) - F b = ∫ x, (F x - F b) * ψB x := by
      have hFb : ∫ x, F b * ψB x = F b := by
        rw [integral_const_mul, bumpB.integral_normed, mul_one]
      nth_rw 1 [← hFb]
      rw [← integral_sub hFB_int (hψB_int.const_mul (F b))]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; ring)
    rw [h1, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hnormB : Integrable (fun x ↦ ‖(F x - F b) * ψB x‖) volume :=
      (hFB_int.sub (hψB_int.const_mul (F b))).norm.congr
        (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring_nf)
    calc
      ∫ x, ‖(F x - F b) * ψB x‖ ≤ ∫ x, (η / 3) * ψB x := by
        refine integral_mono hnormB (hψB_int.const_mul (η / 3)) fun x ↦ ?_
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bumpB.nonneg_normed x)]
        by_cases hx : x ∈ Function.support ψB
        · have hx_ball : x ∈ Metric.ball b ε := by
            simpa only [ψB, bumpB.support_normed_eq] using hx
          have hdist : dist (F x) (F b) < η / 3 :=
            hb_ball (lt_of_lt_of_le (Metric.mem_ball.mp hx_ball) (min_le_right _ _))
          rw [Real.dist_eq] at hdist
          exact mul_le_mul_of_nonneg_right hdist.le (bumpB.nonneg_normed x)
        · have hx0 : ψB x = 0 := Function.notMem_support.mp hx
          change |F x - F b| * ψB x ≤ (η / 3) * ψB x
          rw [hx0, mul_zero, mul_zero]
      _ = η / 3 := by rw [integral_const_mul, bumpB.integral_normed, mul_one]
  have h_alg : F a - F b = (F a - ∫ x, F x * ψA x) + ((∫ x, F x * ψB x) - F b) := by
    linarith [hint_eq]
  have h_abs_A : |F a - ∫ x, F x * ψA x| ≤ η / 3 := by
    rwa [abs_sub_comm]
  have h_tri := abs_add_le (F a - ∫ x, F x * ψA x) ((∫ x, F x * ψB x) - F b)
  rw [← h_alg] at h_tri
  linarith

/-- **Converse score identification for locally AC densities**: if `p : ℝ → ℝ` is locally
absolutely continuous, nonnegative, and has unit integral, and `ρ` is a Stein location score of
`volume.withDensity (ENNReal.ofReal ∘ p)`, then `ρ = -deriv p / p` almost everywhere with respect
to `volume.withDensity (ENNReal.ofReal ∘ p)`. -/
theorem ae_eq_neg_deriv_div_of_hasLocationScore {p : ℝ → ℝ} (hp_ac : IsLocallyAC p)
    (hp_nn : ∀ x, 0 ≤ p x) (hp_mass : ∫ x, p x = 1)
    {ρ : Lp ℝ 2 (volume.withDensity fun x ↦ ENNReal.ofReal (p x))}
    (hρ : HasLocationScore (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ρ) :
    (ρ : ℝ → ℝ) =ᵐ[volume.withDensity fun x ↦ ENNReal.ofReal (p x)]
      fun x ↦ -deriv p x / p x := by
  let _ := hρ.isProbabilityMeasure
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (p x)
  have hp_int : Integrable p volume := by
    by_contra hni
    rw [integral_undef hni] at hp_mass
    exact zero_ne_one hp_mass
  have hp_meas : Measurable p := hp_ac.measurable
  have hρ_int_μ : Integrable (ρ : ℝ → ℝ) μ := (Lp.memLp ρ).integrable one_le_two
  have hpg_int : Integrable (fun x ↦ p x * ρ x) volume :=
    (TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hp_meas.aemeasurable
      (ae_of_all _ hp_nn)).mp hρ_int_μ
  let q : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, p t * ρ t
  have hq_ac : IsLocallyAC q := by
    intro a b
    let a' : ℝ := min (min a b) 0
    let b' : ℝ := max (max a b) 0
    have ha'_le : a' ≤ b' := (min_le_right _ _).trans (le_max_right _ _)
    have h0_mem : (0 : ℝ) ∈ Set.uIcc a' b' := by
      rw [Set.uIcc_of_le ha'_le]
      exact ⟨min_le_right _ _, le_max_right _ _⟩
    have hsub : Set.uIcc a b ⊆ Set.uIcc a' b' := by
      rw [Set.uIcc_of_le ha'_le]
      intro x hx
      rcases Set.mem_uIcc.mp hx with ⟨hax, hxb⟩ | ⟨hbx, hxa⟩
      · exact ⟨(min_le_left _ _).trans ((min_le_left a b).trans hax),
          hxb.trans ((le_max_right a b).trans (le_max_left _ _))⟩
      · exact ⟨(min_le_left _ _).trans ((min_le_right a b).trans hbx),
          hxa.trans ((le_max_left a b).trans (le_max_left _ _))⟩
    have hint_ab : IntervalIntegrable (fun t ↦ p t * ρ t) volume a' b' :=
      hpg_int.intervalIntegrable
    exact (hint_ab.absolutelyContinuousOnInterval_intervalIntegral h0_mem).mono hsub
  have hq_deriv : ∀ᵐ x, deriv q x = p x * ρ x := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hpg_int.locallyIntegrable]
      with x hx
    exact (hx 0).deriv
  let F : ℝ → ℝ := fun x ↦ p x + q x
  have hF_const : ∀ a b : ℝ, F a = F b := by
    refine const_of_integral_mul_deriv_eq_zero (hp_ac.continuous.add hq_ac.continuous)
      fun φ hφ hφ_cs ↦ ?_
    obtain ⟨A, hA⟩ := hφ_cs.exists_bound_of_continuous hφ.continuous
    have hφ'_cs : HasCompactSupport (deriv φ) :=
      HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact support_deriv_subset
    obtain ⟨B, hB⟩ := hφ'_cs.exists_bound_of_continuous (hφ.continuous_deriv le_rfl)
    obtain ⟨r, hr⟩ := hφ_cs.isCompact.isBounded.subset_closedBall (0 : ℝ)
    let R : ℝ := max r 0 + 1
    have hR_pos : 0 < R := by positivity
    have hφ_out : ∀ x, |x| ≥ R → φ x = 0 := fun x hx ↦ by
      by_contra hne
      have hmem : x ∈ Metric.closedBall (0 : ℝ) r := hr (subset_tsupport φ hne)
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
      linarith [le_max_left r 0]
    have hφ'_out : ∀ x, |x| ≥ R → deriv φ x = 0 := fun x hx ↦ by
      by_contra hne
      have hmem : x ∈ Metric.closedBall (0 : ℝ) r :=
        hr (closure_minimal support_deriv_subset isClosed_closure (subset_tsupport (deriv φ) hne))
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
      linarith [le_max_left r 0]
    have hφR : φ R = 0 := hφ_out R (by rw [abs_of_pos hR_pos])
    have hφnegR : φ (-R) = 0 := hφ_out (-R) (by rw [abs_neg, abs_of_pos hR_pos])
    have hp_stein : ∫ x, p x * deriv φ x = ∫ x, φ x * (p x * ρ x) := by
      have hst := hρ.integral_deriv_eq hφ ⟨A, hA⟩ ⟨B, hB⟩
      rw [integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
        integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hst
      calc
        ∫ x, p x * deriv φ x = ∫ x, (ENNReal.ofReal (p x)).toReal • deriv φ x := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hp_nn x)]
        _ = ∫ x, (ENNReal.ofReal (p x)).toReal • (φ x * ρ x) := hst
        _ = ∫ x, φ x * (p x * ρ x) := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hp_nn x)]; ring
    have hq_ibp : ∫ x, q x * deriv φ x = -∫ x, φ x * (p x * ρ x) := by
      have h_all : ∫ x, q x * deriv φ x = ∫ x in (-R)..R, q x * deriv φ x := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
        have hxabs : |x| ≥ R := by
          rcases hx with h1 | h2
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [hφ'_out x hxabs, mul_zero]
      have h_rhs_all : ∫ x in (-R)..R, deriv q x * φ x = ∫ x, φ x * (p x * ρ x) := by
        have h1 : ∫ x in (-R)..R, deriv q x * φ x = ∫ x in (-R)..R, (p x * ρ x) * φ x :=
          intervalIntegral.integral_congr_ae (hq_deriv.mono fun x hx _ ↦ by rw [hx])
        have h2 : ∫ x in (-R)..R, (p x * ρ x) * φ x = ∫ x, (p x * ρ x) * φ x := by
          rw [intervalIntegral.integral_of_le (by linarith)]
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
          rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
          have hxabs : |x| ≥ R := by
            rcases hx with h1 | h2
            · rw [abs_of_nonpos (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          rw [hφ_out x hxabs, mul_zero]
        rw [h1, h2]
        exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
      rw [h_all, hq_ac.integral_mul_deriv_eq_deriv_mul (ContDiff.isLocallyAC hφ) (-R) R, hφR,
        hφnegR, mul_zero, mul_zero, sub_self, zero_sub, h_rhs_all]
    have hpφ'_int : Integrable (fun x ↦ p x * deriv φ x) volume :=
      (hp_int.norm.const_mul B).mono'
        (hp_meas.mul (hφ.continuous_deriv le_rfl).measurable).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hB x) (abs_nonneg _))
    have hqφ'_int : Integrable (fun x ↦ q x * deriv φ x) volume :=
      (hq_ac.continuous.mul (hφ.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
        hφ'_cs.mul_left
    have hsplit : (fun x ↦ F x * deriv φ x) = fun x ↦ p x * deriv φ x + q x * deriv φ x :=
      funext fun x ↦ by dsimp only [F]; ring
    rw [hsplit, integral_add hpφ'_int hqφ'_int, hp_stein, hq_ibp, add_neg_cancel]
  have hF_deriv_zero : ∀ x, deriv F x = 0 := fun x ↦ by
    have hF_eq : F = fun _ ↦ F 0 := funext fun y ↦ hF_const y 0
    rw [hF_eq, deriv_const]
  have hae_mul : ∀ᵐ x, p x * ρ x = -deriv p x := by
    filter_upwards [hp_ac.ae_differentiableAt,
      LocallyIntegrable.ae_hasDerivAt_integral hpg_int.locallyIntegrable] with x hp_diff hq_hd
    have hF_hd : HasDerivAt F (deriv p x + p x * ρ x) x :=
      hp_diff.hasDerivAt.add (hq_hd 0)
    have h0 : deriv p x + p x * ρ x = 0 := hF_hd.deriv.symm.trans (hF_deriv_zero x)
    linarith
  rw [EventuallyEq, ae_withDensity_iff hp_meas.ennreal_ofReal]
  filter_upwards [hae_mul] with x hx hpx_ne
  have hpx_pos : 0 < p x := lt_of_le_of_ne (hp_nn x) fun h0 ↦ hpx_ne (by simp [← h0])
  exact eq_div_of_mul_eq hpx_pos.ne' (by linarith)

/-- Converse Fisher finiteness: if `p : ℝ → ℝ` is locally absolutely continuous, nonnegative, and
has unit integral, and `volume.withDensity (ENNReal.ofReal ∘ p)` admits a Stein location score
`ρ`, then `(deriv p)² / p` is Lebesgue integrable on `volume`. -/
theorem integrable_sq_deriv_div_of_hasLocationScore {p : ℝ → ℝ} (hp_ac : IsLocallyAC p)
    (hp_nn : ∀ x, 0 ≤ p x) (hp_mass : ∫ x, p x = 1)
    {ρ : Lp ℝ 2 (volume.withDensity fun x ↦ ENNReal.ofReal (p x))}
    (hρ : HasLocationScore (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ρ) :
    Integrable (fun x ↦ (deriv p x) ^ 2 / p x) volume := by
  have hp_meas : Measurable p := hp_ac.measurable
  have hρ_sq : Integrable (fun x ↦ p x * (ρ x) ^ 2) volume := by
    have h := (integrable_withDensity_iff_integrable_smul' hp_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp (Lp.memLp ρ).integrable_sq
    refine h.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hp_nn x)]
  have hae := (ae_withDensity_iff hp_meas.ennreal_ofReal).mp
    (ae_eq_neg_deriv_div_of_hasLocationScore hp_ac hp_nn hp_mass hρ)
  refine hρ_sq.congr (hae.mono fun x hx ↦ ?_)
  dsimp only
  rcases eq_or_ne (p x) 0 with hx0 | hxne
  · simp [hx0]
  · have hne : ENNReal.ofReal (p x) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (hp_nn x) (Ne.symm hxne))).ne'
    rw [hx hne, mul_sq_neg_deriv_div_self p x]

/-- Real-valued location Fisher information integral identity under finite Fisher information for
any locally absolutely continuous density `p ≥ 0`. -/
theorem toReal_locationFisherInfo_eq_integral_sq_deriv_div {p : ℝ → ℝ} (hp_ac : IsLocallyAC p)
    (hp_nn : ∀ x, 0 ≤ p x) (hp_mass : ∫ x, p x = 1)
    (hne : locationFisherInfo (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ≠ ∞) :
    (locationFisherInfo (volume.withDensity fun x ↦ ENNReal.ofReal (p x))).toReal =
      ∫ x, (deriv p x) ^ 2 / p x := by
  obtain ⟨ρ, hρ⟩ := locationFisherInfo_ne_top_iff.mp hne
  have hJ := integrable_sq_deriv_div_of_hasLocationScore hp_ac hp_nn hp_mass hρ
  rw [locationFisherInfo_withDensity_of_isLocallyAC hp_ac hp_nn hp_mass hJ,
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) (hp_nn x))]

end FisherDensity

section SteinAndGaussianConv

/-- Under the Stein integration-by-parts identity with `H ∈ L¹(P)`, the canonical Stein density
`steinDensity P F H` is locally absolutely continuous on `ℝ`. -/
theorem isLocallyAC_steinDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F H : Ω → ℝ} (hF : AEMeasurable F P) (hH : Integrable H P)
    (hstein : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) →
      (∃ B, ∀ x, |deriv f x| ≤ B) → ∫ ω, deriv f (F ω) ∂P = ∫ ω, f (F ω) * H ω ∂P) :
    IsLocallyAC (steinDensity P F H) := by
  intro a b
  let p : ℝ → ℝ := steinDensity P F H
  let w : ℝ → ℝ := steinCondExpWeight P F H
  have hwp_int : Integrable (fun u ↦ -(w u * p u)) volume :=
    (integrable_steinCondExpWeight_mul_steinDensity hF hH hstein).neg
  let c : ℝ := min a b
  have hc : c ∈ Set.uIcc a b := by
    rcases le_total a b with hab | hba
    · simp [c, min_eq_left hab]
    · simp [c, min_eq_right hba]
  have hint_ab : IntervalIntegrable (fun u ↦ -(w u * p u)) volume a b :=
    hwp_int.intervalIntegrable
  have hac : AbsolutelyContinuousOnInterval
      (fun x ↦ p c + ∫ u in c..x, -(w u * p u)) a b :=
    (contDiffOn_const (c := p c)).absolutelyContinuousOnInterval.add
      (hint_ab.absolutelyContinuousOnInterval_intervalIntegral hc)
  refine hac.congr fun x _ ↦ ?_
  have hsub := steinDensity_sub_eq_neg_intervalIntegral_steinCondExpWeight hF hH hstein c x
  dsimp only [p, w] at hsub ⊢
  rw [intervalIntegral.integral_neg]
  linarith

/-- Under the Stein integration-by-parts identity with `H ∈ L¹(P)`, `deriv (steinDensity P F H)`
agrees Lebesgue-almost everywhere on `ℝ` with `-steinCondExpWeight P F H * steinDensity P F H`. -/
theorem ae_deriv_steinDensity_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F H : Ω → ℝ} (hF : AEMeasurable F P) (hH : Integrable H P)
    (hstein : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) →
      (∃ B, ∀ x, |deriv f x| ≤ B) → ∫ ω, deriv f (F ω) ∂P = ∫ ω, f (F ω) * H ω ∂P) :
    ∀ᵐ x, deriv (steinDensity P F H) x =
      -steinCondExpWeight P F H x * steinDensity P F H x := by
  let p : ℝ → ℝ := steinDensity P F H
  let w : ℝ → ℝ := steinCondExpWeight P F H
  have hwp_int : Integrable (fun u ↦ -(w u * p u)) volume :=
    (integrable_steinCondExpWeight_mul_steinDensity hF hH hstein).neg
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hwp_int.locallyIntegrable]
    with x hx
  have h_eq : (fun y : ℝ ↦ p 0 + ∫ t in (0 : ℝ)..y, -(w t * p t)) = p := by
    ext y
    have hsub := steinDensity_sub_eq_neg_intervalIntegral_steinCondExpWeight hF hH hstein 0 y
    dsimp only [p, w] at hsub ⊢
    rw [intervalIntegral.integral_neg]
    linarith
  have hp_hd : HasDerivAt p (-w x * p x) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ p 0 + ∫ t in (0 : ℝ)..y, -(w t * p t))
        (0 + -(w x * p x)) x :=
      (hasDerivAt_const x (p 0)).add (hx 0)
    rw [h_eq, zero_add] at h1
    exact h1.congr_deriv (by ring)
  exact hp_hd.deriv

/-- Under Stein integration by parts with `H ∈ L¹(P)`, the logarithmic derivative
`deriv (steinDensity P F H) / steinDensity P F H` agrees `(P.map F)`-almost everywhere with
`-steinCondExpWeight P F H`. -/
theorem ae_deriv_div_steinDensity_eq_neg_condExp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F H : Ω → ℝ} (hF : AEMeasurable F P) (hH : Integrable H P)
    (hstein : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) →
      (∃ B, ∀ x, |deriv f x| ≤ B) → ∫ ω, deriv f (F ω) ∂P = ∫ ω, f (F ω) * H ω ∂P) :
    (fun x ↦ deriv (steinDensity P F H) x / steinDensity P F H x) =ᵐ[P.map F]
      fun x ↦ -steinCondExpWeight P F H x := by
  have hp_meas : Measurable (steinDensity P F H) :=
    (continuous_steinDensity hF hH hstein).measurable
  rw [map_eq_withDensity_steinDensity hF hH hstein, EventuallyEq,
    ae_withDensity_iff hp_meas.ennreal_ofReal]
  filter_upwards [ae_deriv_steinDensity_eq hF hH hstein] with x hx hne
  have hpx_ne : steinDensity P F H x ≠ 0 := fun h0 ↦ hne (by simp [h0])
  rw [hx, mul_div_cancel_right₀ _ hpx_ne]

/-- The Gaussian-smoothed Lebesgue probability density function
`gaussianConvPDF μ v x := ∫ y, gaussianPDFReal 0 v (x - y) ∂μ` of a measure `μ` on `ℝ`
convolved with centered Gaussian noise of variance `v`. -/
noncomputable def gaussianConvPDF (μ : Measure ℝ) (v : ℝ≥0) (x : ℝ) : ℝ :=
  ∫ y, ProbabilityTheory.gaussianPDFReal 0 v (x - y) ∂μ

/-- Definitional unfolding of `gaussianConvPDF`. -/
lemma gaussianConvPDF_def (μ : Measure ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianConvPDF μ v x = ∫ y, ProbabilityTheory.gaussianPDFReal 0 v (x - y) ∂μ := by rfl

/-- Nonnegativity of `gaussianConvPDF μ v` everywhere on `ℝ`. -/
theorem gaussianConvPDF_nonneg (μ : Measure ℝ) (v : ℝ≥0) (x : ℝ) :
    0 ≤ gaussianConvPDF μ v x :=
  integral_nonneg fun y ↦ gaussianPDFReal_nonneg 0 v (x - y)

private lemma gaussianPDFReal_sub_le_const (v : ℝ≥0) (x y : ℝ) :
    gaussianPDFReal 0 v (x - y) ≤ (√(2 * Real.pi * (v : ℝ)))⁻¹ := by
  rw [gaussianPDFReal_def]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

private lemma integrable_gaussianPDFReal_sub (μ : Measure ℝ) [IsFiniteMeasure μ]
    (v : ℝ≥0) (x : ℝ) :
    Integrable (fun y ↦ gaussianPDFReal 0 v (x - y)) μ := by
  refine Integrable.of_bound ?_ (√(2 * Real.pi * (v : ℝ)))⁻¹ (ae_of_all _ fun y ↦ ?_)
  · rw [gaussianPDFReal_def]
    have hc : Continuous fun y : ℝ ↦
        (√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x - y - 0) ^ 2 / (2 * (v : ℝ))) := by
      fun_prop
    exact hc.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 v (x - y))]
    exact gaussianPDFReal_sub_le_const v x y

/-- Strict positivity of `gaussianConvPDF μ v x` everywhere on `ℝ` when `μ` is a probability
measure and `v ≠ 0`. -/
theorem gaussianConvPDF_pos (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    0 < gaussianConvPDF μ v x := by
  rw [gaussianConvPDF_def, integral_pos_iff_support_of_nonneg
    (fun y ↦ gaussianPDFReal_nonneg 0 v (x - y)) (integrable_gaussianPDFReal_sub μ v x)]
  have hsupp : Function.support (fun y ↦ gaussianPDFReal 0 v (x - y)) = Set.univ := by
    ext y
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (gaussianPDFReal_pos 0 v (x - y) hv).ne'
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- Continuity of `gaussianConvPDF μ v` everywhere on `ℝ` for any finite measure `μ` and
`v : ℝ≥0`. -/
theorem continuous_gaussianConvPDF (μ : Measure ℝ) [IsFiniteMeasure μ] (v : ℝ≥0) :
    Continuous (gaussianConvPDF μ v) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  refine tendsto_integral_filter_of_norm_le_const (Eventually.of_forall fun x ↦ ?_)
    ⟨(√(2 * Real.pi * (v : ℝ)))⁻¹, Eventually.of_forall fun x ↦ ae_of_all _ fun y ↦ ?_⟩
    (ae_of_all _ fun y ↦ ?_)
  · rw [gaussianPDFReal_def]
    have hc : Continuous fun y : ℝ ↦
        (√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x - y - 0) ^ 2 / (2 * (v : ℝ))) := by
      fun_prop
    exact hc.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 v (x - y))]
    exact gaussianPDFReal_sub_le_const v x y
  · rw [gaussianPDFReal_def]
    have hc : Continuous fun x : ℝ ↦
        (√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x - y - 0) ^ 2 / (2 * (v : ℝ))) := by
      fun_prop
    exact hc.continuousAt

/-- Density representation of Gaussian convolution: for any finite measure `μ` on `ℝ` and
`v ≠ 0`, `μ ∗ gaussianReal 0 v` has Lebesgue density `gaussianConvPDF μ v`. -/
theorem conv_gaussianReal_eq_withDensity (μ : Measure ℝ) [IsFiniteMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0) :
    μ ∗ gaussianReal 0 v =
      volume.withDensity fun x ↦ ENNReal.ofReal (gaussianConvPDF μ v x) := by
  ext s hs
  rw [← lintegral_indicator_one hs,
    Measure.lintegral_conv (measurable_one.indicator hs)]
  have h_inner (y : ℝ) :
      ∫⁻ z, s.indicator 1 (y + z) ∂(gaussianReal 0 v) =
        ∫⁻ x, gaussianPDF 0 v (x - y) * s.indicator 1 x := by
    have hg_meas : AEMeasurable (fun z : ℝ ↦ s.indicator 1 (y + z)) volume :=
      (((measurable_one (α := ℝ≥0∞)).indicator hs).comp
        (measurable_const.add measurable_id)).aemeasurable
    rw [gaussianReal_of_var_ne_zero 0 hv,
      lintegral_withDensity_eq_lintegral_mul₀ (measurable_gaussianPDF 0 v).aemeasurable hg_meas]
    simp only [Pi.mul_apply]
    calc
      ∫⁻ z, gaussianPDF 0 v z * s.indicator 1 (y + z) =
          ∫⁻ x, gaussianPDF 0 v (x - y) * s.indicator 1 (y + (x - y)) :=
        (lintegral_sub_right_eq_self
          (fun z ↦ gaussianPDF 0 v z * s.indicator 1 (y + z)) y).symm
      _ = ∫⁻ x, gaussianPDF 0 v (x - y) * s.indicator 1 x := by
        refine lintegral_congr fun x ↦ ?_
        rw [add_sub_cancel]
  simp_rw [h_inner]
  have hmeas_prod : AEMeasurable
      (Function.uncurry fun y x ↦ gaussianPDF 0 v (x - y) * s.indicator 1 x)
      (μ.prod volume) :=
    ((measurable_gaussianPDF 0 v).comp (measurable_snd.sub measurable_fst)).mul
      ((measurable_one.indicator hs).comp measurable_snd) |>.aemeasurable
  rw [lintegral_lintegral_swap hmeas_prod]
  have h_outer (x : ℝ) :
      (∫⁻ y, gaussianPDF 0 v (x - y) * s.indicator 1 x ∂μ) =
        ENNReal.ofReal (gaussianConvPDF μ v x) * s.indicator 1 x := by
    have hm_y : Measurable fun y : ℝ ↦ gaussianPDF 0 v (x - y) :=
      (measurable_gaussianPDF 0 v).comp (measurable_const.sub measurable_id)
    rw [lintegral_mul_const (s.indicator 1 x) hm_y,
      gaussianConvPDF_def, ofReal_integral_eq_lintegral_ofReal
        (integrable_gaussianPDFReal_sub μ v x)
        (ae_of_all _ fun y ↦ gaussianPDFReal_nonneg 0 v (x - y))]
    rfl
  simp_rw [h_outer]
  rw [withDensity_apply _ hs, ← lintegral_indicator hs]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s <;> simp [hx]

/-- For any probability measure `μ` on `ℝ` and `v ≠ 0`, `gaussianConvPDF μ v` has unit Lebesgue
integral on `ℝ`. -/
theorem integral_gaussianConvPDF_eq_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, gaussianConvPDF μ v x = 1 := by
  have hint : Integrable (gaussianConvPDF μ v) volume :=
    TauCeti.MeasureTheory.integrable_of_eq_withDensity (conv_gaussianReal_eq_withDensity μ hv)
      (continuous_gaussianConvPDF μ v).measurable.aemeasurable
      (ae_of_all _ (gaussianConvPDF_nonneg μ v))
  have hlint : ∫⁻ x, ENNReal.ofReal (gaussianConvPDF μ v x) = 1 := by
    have h1 := congrArg (fun ν : Measure ℝ ↦ ν Set.univ) (conv_gaussianReal_eq_withDensity μ hv)
    simpa [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, measure_univ] using h1.symm
  have hof := ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ (gaussianConvPDF_nonneg μ v))
  rw [hlint, ← ENNReal.ofReal_one] at hof
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg (gaussianConvPDF_nonneg μ v)) zero_le_one).mp hof

private lemma abs_mul_exp_neg_div_le (u : ℝ) {v : ℝ} (hv : 0 < v) :
    |u| * Real.exp (-u ^ 2 / (2 * v)) ≤ √(2 * v) := by
  set w : ℝ := |u| / √(2 * v)
  have hsqrt_pos : 0 < √(2 * v) := Real.sqrt_pos.mpr (by positivity)
  have hw2 : w ^ 2 = u ^ 2 / (2 * v) := by
    dsimp only [w]
    rw [div_pow, sq_abs, Real.sq_sqrt (by positivity)]
  have hw_le_exp : w ≤ Real.exp (w ^ 2) := by
    have h1 : w ≤ w ^ 2 + 1 := by nlinarith [sq_nonneg (w - 1 / 2)]
    exact h1.trans (Real.add_one_le_exp (w ^ 2))
  have hw_prod : w * Real.exp (-w ^ 2) ≤ 1 := by
    rw [Real.exp_neg]
    exact (mul_le_mul_of_nonneg_right hw_le_exp (by positivity)).trans_eq
      (mul_inv_cancel₀ (Real.exp_pos _).ne')
  have hu_eq : |u| = √(2 * v) * w := by
    dsimp only [w]
    exact (mul_div_cancel₀ |u| hsqrt_pos.ne').symm
  rw [hu_eq, show -u ^ 2 / (2 * v) = -w ^ 2 by rw [hw2]; ring, mul_assoc]
  exact mul_le_of_le_one_right hsqrt_pos.le hw_prod

private lemma sq_mul_exp_neg_div_le (u : ℝ) {v : ℝ} (hv : 0 < v) :
    u ^ 2 * Real.exp (-u ^ 2 / (2 * v)) ≤ 2 * v := by
  set w : ℝ := u / √(2 * v)
  have hw2 : w ^ 2 = u ^ 2 / (2 * v) := by
    dsimp only [w]
    rw [div_pow, Real.sq_sqrt (by positivity)]
  have hw_le_exp : w ^ 2 ≤ Real.exp (w ^ 2) := by
    linarith [Real.add_one_le_exp (w ^ 2)]
  have hw_prod : w ^ 2 * Real.exp (-w ^ 2) ≤ 1 := by
    rw [Real.exp_neg]
    exact (mul_le_mul_of_nonneg_right hw_le_exp (by positivity)).trans_eq
      (mul_inv_cancel₀ (Real.exp_pos _).ne')
  have hu2_eq : u ^ 2 = (2 * v) * w ^ 2 := by
    rw [hw2]
    field_simp [hv.ne']
  have hexp : -u ^ 2 / (2 * v) = -w ^ 2 := by rw [hw2]; ring
  rw [hexp, hu2_eq, mul_assoc]
  exact mul_le_of_le_one_right (by positivity) hw_prod

private lemma abs_neg_sub_div_mul_gaussianPDFReal_le {v : ℝ≥0} (hv : v ≠ 0) (x y : ℝ) :
    |-(x - y) / (v : ℝ) * gaussianPDFReal 0 v (x - y)| ≤
      √(2 * (v : ℝ)) * ((v : ℝ)⁻¹ * (√(2 * Real.pi * (v : ℝ)))⁻¹) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [gaussianPDFReal_def, abs_mul, abs_mul, abs_div, abs_neg,
    abs_of_pos hv_pos, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))),
    abs_of_pos (Real.exp_pos _)]
  have h1 : |x - y| / (v : ℝ) *
      ((√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x - y - 0) ^ 2 / (2 * (v : ℝ)))) =
      (|x - y| * Real.exp (-(x - y) ^ 2 / (2 * (v : ℝ)))) *
        ((v : ℝ)⁻¹ * (√(2 * Real.pi * (v : ℝ)))⁻¹) := by
    rw [div_eq_mul_inv, sub_zero]
    ring
  rw [h1]
  exact mul_le_mul_of_nonneg_right (abs_mul_exp_neg_div_le (x - y) hv_pos) (by positivity)

private lemma integrable_neg_sub_div_mul_gaussianPDFReal (μ : Measure ℝ) [IsFiniteMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    Integrable (fun y ↦ -(x - y) / (v : ℝ) * gaussianPDFReal 0 v (x - y)) μ := by
  let B : ℝ := √(2 * (v : ℝ)) * ((v : ℝ)⁻¹ * (√(2 * Real.pi * (v : ℝ)))⁻¹)
  refine (integrable_const B).mono' ?_ (ae_of_all _ fun y ↦ ?_)
  · have hc : Continuous fun y : ℝ ↦
        -(x - y) / (v : ℝ) * ((√(2 * Real.pi * (v : ℝ)))⁻¹ *
          Real.exp (-(x - y - 0) ^ 2 / (2 * (v : ℝ)))) := by fun_prop
    simpa [gaussianPDFReal_def] using hc.aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact abs_neg_sub_div_mul_gaussianPDFReal_le hv x y

private lemma hasDerivAt_gaussianConvPDF (μ : Measure ℝ) [IsFiniteMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0) (x₀ : ℝ) :
    HasDerivAt (gaussianConvPDF μ v)
      (∫ y, -(x₀ - y) / (v : ℝ) * gaussianPDFReal 0 v (x₀ - y) ∂μ) x₀ := by
  let F : ℝ → ℝ → ℝ := fun x y ↦ gaussianPDFReal 0 v (x - y)
  let F' : ℝ → ℝ → ℝ := fun x y ↦ -(x - y) / (v : ℝ) * gaussianPDFReal 0 v (x - y)
  let B : ℝ := √(2 * (v : ℝ)) * ((v : ℝ)⁻¹ * (√(2 * Real.pi * (v : ℝ)))⁻¹)
  have hF_meas : ∀ x, AEStronglyMeasurable (F x) μ := fun x ↦
    (integrable_gaussianPDFReal_sub μ v x).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' x₀) μ :=
    (integrable_neg_sub_div_mul_gaussianPDFReal μ hv x₀).aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂μ, ∀ x ∈ Set.univ, ‖F' x y‖ ≤ B :=
    ae_of_all _ fun y x _ ↦ by
      rw [Real.norm_eq_abs]
      exact abs_neg_sub_div_mul_gaussianPDFReal_le hv x y
  have h_diff : ∀ᵐ y ∂μ, ∀ x ∈ Set.univ, HasDerivAt (F · y) (F' x y) x :=
    ae_of_all _ fun y x _ ↦ by
      have hc := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 v (x - y)).comp x
        ((hasDerivAt_id x).sub_const y)
      exact hc.congr_deriv (by simp [F'])
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall hF_meas) (integrable_gaussianPDFReal_sub μ v x₀) hF'_meas h_bound
    (integrable_const B) h_diff).2

/-- Local absolute continuity of `gaussianConvPDF μ v` on `ℝ` for any finite measure `μ` and
`v : ℝ≥0`. -/
theorem isLocallyAC_gaussianConvPDF (μ : Measure ℝ) [IsFiniteMeasure μ] (v : ℝ≥0) :
    IsLocallyAC (gaussianConvPDF μ v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · have hzero : gaussianConvPDF μ 0 = 0 := by
      ext x
      simp [gaussianConvPDF_def]
    rw [hzero]
    exact ContDiff.isLocallyAC (contDiff_const (c := (0 : ℝ)))
  · let B : ℝ := √(2 * (v : ℝ)) * ((v : ℝ)⁻¹ * (√(2 * Real.pi * (v : ℝ)))⁻¹)
    let K : ℝ≥0 := ⟨B * μ.real Set.univ, by positivity⟩
    have h_lip : LipschitzWith K (gaussianConvPDF μ v) := by
      refine lipschitzWith_of_nnNorm_deriv_le
        (fun x ↦ (hasDerivAt_gaussianConvPDF μ hv x).differentiableAt) fun x ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
        (hasDerivAt_gaussianConvPDF μ hv x).deriv]
      refine (abs_integral_le_integral_abs).trans ?_
      calc
        ∫ y, |-(x - y) / (v : ℝ) * gaussianPDFReal 0 v (x - y)| ∂μ ≤ ∫ _, B ∂μ :=
          integral_mono (integrable_neg_sub_div_mul_gaussianPDFReal μ hv x).abs
            (integrable_const B) (abs_neg_sub_div_mul_gaussianPDFReal_le hv x)
        _ = (K : ℝ) := by simp only [integral_const, smul_eq_mul]; rw [mul_comm]; rfl
    exact fun a b ↦ h_lip.lipschitzOnWith.absolutelyContinuousOnInterval

/-- Finite Fisher information integral for Gaussian convolutions: for any probability measure `μ`
on `ℝ` and `v ≠ 0`, `(deriv (gaussianConvPDF μ v))² / gaussianConvPDF μ v` is Lebesgue integrable
on `volume`. -/
theorem integrable_sq_deriv_div_gaussianConvPDF (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun x ↦ (deriv (gaussianConvPDF μ v) x) ^ 2 / gaussianConvPDF μ v x) volume := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let p : ℝ → ℝ := gaussianConvPDF μ v
  let Q : ℝ → ℝ := fun x ↦ ∫ y, ((x - y) / (v : ℝ)) ^ 2 * gaussianPDFReal 0 v (x - y) ∂μ
  let B₂ : ℝ := (2 * (v : ℝ)) * ((v : ℝ)⁻¹ ^ 2 * (√(2 * Real.pi * (v : ℝ)))⁻¹)
  have hf₁_int (x : ℝ) :
      Integrable (fun y ↦ -(x - y) / (v : ℝ) * gaussianPDFReal 0 v (x - y)) μ :=
    integrable_neg_sub_div_mul_gaussianPDFReal μ hv x
  have hf₂_nn (x y : ℝ) : 0 ≤ ((x - y) / (v : ℝ)) ^ 2 * gaussianPDFReal 0 v (x - y) :=
    mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg 0 v (x - y))
  have hf₂_le (x y : ℝ) : ((x - y) / (v : ℝ)) ^ 2 * gaussianPDFReal 0 v (x - y) ≤ B₂ := by
    rw [gaussianPDFReal_def]
    have h1 : ((x - y) / (v : ℝ)) ^ 2 *
        ((√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x - y - 0) ^ 2 / (2 * (v : ℝ)))) =
        ((x - y) ^ 2 * Real.exp (-(x - y) ^ 2 / (2 * (v : ℝ)))) *
          ((v : ℝ)⁻¹ ^ 2 * (√(2 * Real.pi * (v : ℝ)))⁻¹) := by
      rw [div_eq_mul_inv, sub_zero]
      ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (sq_mul_exp_neg_div_le (x - y) hv_pos) (by positivity)
  have hf₂_int (x : ℝ) :
      Integrable (fun y ↦ ((x - y) / (v : ℝ)) ^ 2 * gaussianPDFReal 0 v (x - y)) μ := by
    refine (integrable_const B₂).mono' ?_ (ae_of_all _ fun y ↦ ?_)
    · have hc : Continuous fun y : ℝ ↦
          ((x - y) / (v : ℝ)) ^ 2 * ((√(2 * Real.pi * (v : ℝ)))⁻¹ *
            Real.exp (-(x - y - 0) ^ 2 / (2 * (v : ℝ)))) := by fun_prop
      simpa [gaussianPDFReal_def] using hc.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (hf₂_nn x y)]
      exact hf₂_le x y
  have hp_le_Q (x : ℝ) : (deriv p x) ^ 2 / p x ≤ Q x := by
    have hpx_pos : 0 < p x := gaussianConvPDF_pos μ hv x
    let c : ℝ := deriv p x / p x
    let f₀ : ℝ → ℝ := fun y ↦ gaussianPDFReal 0 v (x - y)
    let f₁ : ℝ → ℝ := fun y ↦ -(x - y) / (v : ℝ) * gaussianPDFReal 0 v (x - y)
    let f₂ : ℝ → ℝ := fun y ↦ ((x - y) / (v : ℝ)) ^ 2 * gaussianPDFReal 0 v (x - y)
    have hf₀_int : Integrable f₀ μ := integrable_gaussianPDFReal_sub μ v x
    have hf₁_int' : Integrable f₁ μ := hf₁_int x
    have hf₂_int' : Integrable f₂ μ := hf₂_int x
    have hsub : Integrable (fun y ↦ f₂ y - 2 * c * f₁ y) μ :=
      hf₂_int'.sub (hf₁_int'.const_mul (2 * c))
    have hadd2 : Integrable (fun y ↦ c ^ 2 * f₀ y) μ := hf₀_int.const_mul (c ^ 2)
    have h_quad_nn : 0 ≤ ∫ y, (-(x - y) / (v : ℝ) - c) ^ 2 * gaussianPDFReal 0 v (x - y) ∂μ :=
      integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg 0 v (x - y))
    have h_expand : (fun y ↦ (-(x - y) / (v : ℝ) - c) ^ 2 * gaussianPDFReal 0 v (x - y)) =
        fun y ↦ (f₂ y - 2 * c * f₁ y) + c ^ 2 * f₀ y := by
      ext y
      dsimp only [f₀, f₁, f₂]
      ring
    rw [h_expand, integral_add hsub hadd2,
      integral_sub hf₂_int' (hf₁_int'.const_mul (2 * c)),
      integral_const_mul, integral_const_mul] at h_quad_nn
    have hdp : ∫ y, f₁ y ∂μ = deriv p x := (hasDerivAt_gaussianConvPDF μ hv x).deriv.symm
    have hp_eq : ∫ y, f₀ y ∂μ = p x := rfl
    have hQ_eq : ∫ y, f₂ y ∂μ = Q x := rfl
    rw [hdp, hp_eq, hQ_eq] at h_quad_nn
    have halg : Q x - 2 * c * deriv p x + c ^ 2 * p x = Q x - (deriv p x) ^ 2 / p x := by
      dsimp only [c]
      field_simp [hpx_pos.ne']
      ring
    linarith
  have hQ_cont : Continuous Q := by
    rw [continuous_iff_continuousAt]
    intro x₀
    refine tendsto_integral_filter_of_norm_le_const (Eventually.of_forall fun x ↦
        (hf₂_int x).aestronglyMeasurable)
      ⟨B₂, Eventually.of_forall fun x ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (hf₂_nn x y)]; exact hf₂_le x y⟩
      (ae_of_all _ fun y ↦ ?_)
    have hcont_x : Continuous fun x : ℝ ↦
        ((x - y) / (v : ℝ)) ^ 2 * gaussianPDFReal 0 v (x - y) := by
      rw [gaussianPDFReal_def]
      fun_prop
    exact hcont_x.continuousAt
  have hQ_nn : ∀ x, 0 ≤ Q x := fun x ↦ integral_nonneg (hf₂_nn x)
  have hQ_lint : ∫⁻ x, ENNReal.ofReal (Q x) < ⊤ := by
    have hQ_eq_lint (x : ℝ) :
        ENNReal.ofReal (Q x) =
          ∫⁻ y, ENNReal.ofReal (((x - y) / (v : ℝ)) ^ 2 * gaussianPDFReal 0 v (x - y)) ∂μ :=
      ofReal_integral_eq_lintegral_ofReal (hf₂_int x) (ae_of_all _ (hf₂_nn x))
    simp_rw [hQ_eq_lint]
    have hmeas_prod : AEMeasurable
        (Function.uncurry fun x y ↦
          ENNReal.ofReal (((x - y) / (v : ℝ)) ^ 2 * gaussianPDFReal 0 v (x - y)))
        (volume.prod μ) := by
      refine AEMeasurable.ennreal_ofReal ?_
      have hcont_prod : Continuous fun p : ℝ × ℝ ↦
          ((p.1 - p.2) / (v : ℝ)) ^ 2 * gaussianPDFReal 0 v (p.1 - p.2) := by
        rw [gaussianPDFReal_def]
        fun_prop
      exact hcont_prod.measurable.aemeasurable
    rw [lintegral_lintegral_swap hmeas_prod]
    have h_inner_x (y : ℝ) :
        (∫⁻ x, ENNReal.ofReal (((x - y) / (v : ℝ)) ^ 2 * gaussianPDFReal 0 v (x - y))) =
          ∫⁻ u, ENNReal.ofReal ((u / (v : ℝ)) ^ 2 * gaussianPDFReal 0 v u) :=
      lintegral_sub_right_eq_self
        (fun u ↦ ENNReal.ofReal ((u / (v : ℝ)) ^ 2 * gaussianPDFReal 0 v u)) y
    simp_rw [h_inner_x, lintegral_const, measure_univ, mul_one]
    have hu_int : Integrable (fun u : ℝ ↦ (u / (v : ℝ)) ^ 2 * gaussianPDFReal 0 v u) volume := by
      have hmem : MemLp (fun u : ℝ ↦ u / (v : ℝ)) 2 (gaussianReal 0 v) :=
        ((memLp_id_gaussianReal' (μ := 0) (v := v) 2 (by norm_num)).const_mul
          (v : ℝ)⁻¹).congr_norm (by fun_prop) (ae_of_all _ fun u ↦ by simp [div_eq_inv_mul])
      have hint_g :=
        (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
          (μ := 0) hv).mp hmem.integrable_sq
      refine hint_g.congr (ae_of_all _ fun u ↦ ?_)
      dsimp only
      rw [smul_eq_mul, mul_comm]
    rw [← ofReal_integral_eq_lintegral_ofReal hu_int
      (ae_of_all _ fun u ↦ mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg 0 v u))]
    exact ENNReal.ofReal_lt_top
  have hQ_int : Integrable Q volume := by
    refine ⟨hQ_cont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simpa only [Real.eNorm_eq_ofReal (hQ_nn _)] using hQ_lint
  have hmeas_lhs : AEStronglyMeasurable
      (fun x ↦ (deriv (gaussianConvPDF μ v) x) ^ 2 / gaussianConvPDF μ v x) volume :=
    (((measurable_deriv p).pow_const 2).div
      (isLocallyAC_gaussianConvPDF μ v).measurable).aestronglyMeasurable
  refine hQ_int.mono' hmeas_lhs (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (gaussianConvPDF_nonneg μ v x))]
  exact hp_le_Q x

/-- Location Fisher information of `μ ∗ gaussianReal 0 v` (`v ≠ 0`) via its Gaussian-smoothed
density `gaussianConvPDF μ v`. -/
theorem locationFisherInfo_conv_gaussianReal_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0) :
    locationFisherInfo (μ ∗ gaussianReal 0 v) =
      ENNReal.ofReal
        (∫ x, (deriv (gaussianConvPDF μ v) x) ^ 2 / gaussianConvPDF μ v x) := by
  rw [conv_gaussianReal_eq_withDensity μ hv]
  exact locationFisherInfo_withDensity_of_isLocallyAC (isLocallyAC_gaussianConvPDF μ v)
    (gaussianConvPDF_nonneg μ v) (integral_gaussianConvPDF_eq_one μ hv)
    (integrable_sq_deriv_div_gaussianConvPDF μ hv)

end SteinAndGaussianConv

section Witnesses

/-- Every Gaussian probability density function `gaussianPDFReal m v` is locally absolutely
continuous on `ℝ`. -/
theorem isLocallyAC_gaussianPDFReal (m : ℝ) (v : ℝ≥0) :
    IsLocallyAC (gaussianPDFReal m v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [gaussianPDFReal_zero_var]
    exact ContDiff.isLocallyAC (contDiff_const (c := (0 : ℝ)))
  · have hc : ContDiff ℝ 1 (gaussianPDFReal m v) := by
      rw [gaussianPDFReal_def]
      fun_prop
    exact ContDiff.isLocallyAC hc

/-- Integrability of `(deriv (gaussianPDFReal 0 1))² / gaussianPDFReal 0 1` on `ℝ`. -/
theorem integrable_sq_deriv_div_gaussianPDFReal_std :
    Integrable
      (fun x ↦ (deriv (gaussianPDFReal 0 1) x) ^ 2 / gaussianPDFReal 0 1 x) volume := by
  have hint_g : Integrable (fun x : ℝ ↦ gaussianPDFReal 0 1 x • x ^ 2) volume :=
    (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := 1) one_ne_zero).mp (TauCeti.integrable_pow_gaussianReal 0 1 2)
  refine hint_g.congr (ae_of_all _ fun x ↦ ?_)
  have hd : deriv (gaussianPDFReal 0 1) x = -x * gaussianPDFReal 0 1 x := by
    have h := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x).deriv
    simpa using h
  have hpos : gaussianPDFReal 0 1 x ≠ 0 := (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
  dsimp only
  rw [smul_eq_mul, hd]
  field_simp [hpos]

/-- Non-vacuity witness: applying `locationFisherInfo_withDensity_of_isLocallyAC` to the standard
Gaussian density `gaussianPDFReal 0 1` yields `locationFisherInfo = 1`. -/
theorem locationFisherInfo_withDensity_gaussianPDFReal_std :
    locationFisherInfo (volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x)) = 1 := by
  rw [locationFisherInfo_withDensity_of_isLocallyAC (isLocallyAC_gaussianPDFReal 0 1)
    (gaussianPDFReal_nonneg 0 1) (integral_gaussianPDFReal_eq_one 0 one_ne_zero)
    integrable_sq_deriv_div_gaussianPDFReal_std]
  have hint_eq :
      (∫ x, (deriv (gaussianPDFReal 0 1) x) ^ 2 / gaussianPDFReal 0 1 x) =
        ∫ x, x ^ 2 ∂gaussianReal 0 1 := by
    rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul
      (μ := 0) (v := 1) one_ne_zero]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hd : deriv (gaussianPDFReal 0 1) x = -x * gaussianPDFReal 0 1 x := by
      have h := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x).deriv
      simpa using h
    have hpos : gaussianPDFReal 0 1 x ≠ 0 := (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
    dsimp only
    rw [smul_eq_mul, hd]
    field_simp [hpos]
  rw [hint_eq, TauCeti.Probability.integral_sq_gaussianReal 0 1]
  simp

/-- Non-vacuity witness: the bimodal Gaussian mixture density
`x ↦ 2⁻¹ * gaussianPDFReal (-1) 1 x + 2⁻¹ * gaussianPDFReal 1 1 x` is locally absolutely
continuous on `ℝ`. -/
theorem isLocallyAC_bimodalGaussianMixtureDensity :
    IsLocallyAC (fun x ↦ 2⁻¹ * gaussianPDFReal (-1) 1 x + 2⁻¹ * gaussianPDFReal 1 1 x) :=
  ((isLocallyAC_gaussianPDFReal (-1) 1).const_mul 2⁻¹).add
    ((isLocallyAC_gaussianPDFReal 1 1).const_mul 2⁻¹)

/-- Non-vacuity witness: the bimodal Gaussian mixture density has Lebesgue integrable Fisher
score integrand `(deriv f)² / f`. -/
theorem integrable_sq_deriv_div_bimodalGaussianMixtureDensity :
    Integrable (fun x ↦
      (deriv (fun y ↦ 2⁻¹ * gaussianPDFReal (-1) 1 y + 2⁻¹ * gaussianPDFReal 1 1 y) x) ^ 2 /
        (2⁻¹ * gaussianPDFReal (-1) 1 x + 2⁻¹ * gaussianPDFReal 1 1 x)) volume := by
  let f : ℝ → ℝ := fun x ↦ 2⁻¹ * gaussianPDFReal (-1) 1 x + 2⁻¹ * gaussianPDFReal 1 1 x
  let f' : ℝ → ℝ := fun x ↦ 2⁻¹ * (-(x + 1) * gaussianPDFReal (-1) 1 x) +
    2⁻¹ * (-(x - 1) * gaussianPDFReal 1 1 x)
  have hf_hd (x : ℝ) : HasDerivAt f (f' x) x := by
    have h1 := (TauCeti.Probability.hasDerivAt_gaussianPDFReal (-1) 1 x).const_mul (2⁻¹ : ℝ)
    have h2 := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 1 1 x).const_mul (2⁻¹ : ℝ)
    exact (h1.add h2).congr_deriv (by dsimp only [f']; simp)
  have hf_der : deriv f = f' := funext fun x ↦ (hf_hd x).deriv
  have hsq_int (m : ℝ) : Integrable (fun x ↦ gaussianPDFReal m 1 x • (x - m) ^ 2) volume :=
    (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := m) (v := 1) one_ne_zero).mp
      ((((TauCeti.integrable_pow_gaussianReal m 1 2).sub
        ((TauCeti.integrable_pow_gaussianReal m 1 1).const_mul (2 * m))).add
          (integrable_const (m ^ 2))).congr
          (ae_of_all _ fun x ↦ by dsimp only [Pi.add_apply, Pi.sub_apply]; ring))
  refine (((hsq_int (-1)).const_mul 2⁻¹).add ((hsq_int 1).const_mul 2⁻¹)).mono'
    (((measurable_deriv f).pow_const 2).div
      isLocallyAC_bimodalGaussianMixtureDensity.measurable).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  set p₁ : ℝ := 2⁻¹ * gaussianPDFReal (-1) 1 x
  set p₂ : ℝ := 2⁻¹ * gaussianPDFReal 1 1 x
  have hp₁ : 0 < p₁ := mul_pos (by positivity) (gaussianPDFReal_pos (-1) 1 x one_ne_zero)
  have hp₂ : 0 < p₂ := mul_pos (by positivity) (gaussianPDFReal_pos 1 1 x one_ne_zero)
  have hfx_pos : 0 < f x := add_pos hp₁ hp₂
  dsimp only [Pi.add_apply, smul_eq_mul]
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hfx_pos.le), hf_der, div_le_iff₀ hfx_pos]
  rw [show f' x = -(x + 1) * p₁ + -(x - 1) * p₂ by dsimp only [f', p₁, p₂]; ring,
    show f x = p₁ + p₂ from rfl,
    show 2⁻¹ * (gaussianPDFReal (-1) 1 x * (x - -1) ^ 2) +
        2⁻¹ * (gaussianPDFReal 1 1 x * (x - 1) ^ 2) =
      (x + 1) ^ 2 * p₁ + (x - 1) ^ 2 * p₂ by dsimp only [p₁, p₂]; ring]
  have hdiff : ((x + 1) ^ 2 * p₁ + (x - 1) ^ 2 * p₂) * (p₁ + p₂) -
      (-(x + 1) * p₁ + -(x - 1) * p₂) ^ 2 = p₁ * p₂ * ((x + 1) - (x - 1)) ^ 2 := by ring
  linarith [mul_nonneg (mul_nonneg hp₁.le hp₂.le) (sq_nonneg ((x + 1) - (x - 1)))]

/-- Non-vacuity witness: evaluating `locationFisherInfo bimodalGaussianMixture` via
`locationFisherInfo_withDensity_of_isLocallyAC`. -/
theorem locationFisherInfo_bimodalGaussianMixture_eq_integral :
    locationFisherInfo bimodalGaussianMixture =
      ENNReal.ofReal (∫ x,
        (deriv (fun y ↦ 2⁻¹ * gaussianPDFReal (-1) 1 y + 2⁻¹ * gaussianPDFReal 1 1 y) x) ^ 2 /
          (2⁻¹ * gaussianPDFReal (-1) 1 x + 2⁻¹ * gaussianPDFReal 1 1 x)) := by
  let f : ℝ → ℝ := fun x ↦ 2⁻¹ * gaussianPDFReal (-1) 1 x + 2⁻¹ * gaussianPDFReal 1 1 x
  have hbm : bimodalGaussianMixture = volume.withDensity fun x ↦ ENNReal.ofReal (f x) := by
    rw [bimodalGaussianMixture_def, gaussianReal_of_var_ne_zero (-1) one_ne_zero,
      gaussianReal_of_var_ne_zero 1 one_ne_zero, ← withDensity_smul' (1 / 2 : ℝ≥0∞) _ (by simp),
      ← withDensity_smul' (1 / 2 : ℝ≥0∞) _ (by simp)]
    refine (withDensity_add_left
      (measurable_const.mul (measurable_gaussianPDF (-1) 1)) _).symm.trans
      (withDensity_congr_ae (ae_of_all _ fun x ↦ ?_))
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, gaussianPDF, f]
    rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) by
          rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _))
        (mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _))]
  have hint_g (m : ℝ) : Integrable (gaussianPDFReal m 1) volume := by
    simpa using (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := m) (v := 1) one_ne_zero).mp (integrable_const (1 : ℝ))
  have hf_mass : ∫ x, f x = 1 := by
    dsimp only [f]
    rw [integral_add ((hint_g (-1)).const_mul _) ((hint_g 1).const_mul _),
      integral_const_mul, integral_const_mul, integral_gaussianPDFReal_eq_one (-1) one_ne_zero,
      integral_gaussianPDFReal_eq_one 1 one_ne_zero]
    norm_num
  rw [hbm]
  exact locationFisherInfo_withDensity_of_isLocallyAC isLocallyAC_bimodalGaussianMixtureDensity
    (fun x ↦ add_nonneg (mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _))
      (mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _)))
    hf_mass integrable_sq_deriv_div_bimodalGaussianMixtureDensity

/-- Sharpness witness: the indicator function of `[0, 1]` is not locally absolutely continuous on
`ℝ` (since it fails to be continuous at `1`). -/
theorem not_isLocallyAC_indicator_Icc_zero_one :
    ¬ IsLocallyAC (Set.indicator (Set.Icc (0 : ℝ) 1) fun _ ↦ (1 : ℝ)) := by
  intro h
  have hcont := h.continuous
  let seq : ℕ → ℝ := fun n ↦ 1 + ((n : ℝ) + 1)⁻¹
  have hseq_lim : Tendsto seq atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq] using tendsto_const_nhds.add hinv
  have hval_lim : Tendsto
      (fun n ↦ Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) (seq n)) atTop (𝓝 1) := by
    have hc := hcont.continuousAt.tendsto.comp hseq_lim
    change Tendsto (fun n ↦ Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) (seq n)) atTop
      (𝓝 (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) 1)) at hc
    rwa [Set.indicator_of_mem (by simp : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1)] at hc
  have hval_zero : ∀ n,
      Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) (seq n) = 0 := fun n ↦ by
    refine Set.indicator_of_notMem ?_ _
    rw [Set.mem_Icc, not_and_or, not_le]
    right
    dsimp only [seq]
    linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have h0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have h1 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 1) := hval_lim.congr fun n ↦ hval_zero n
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

end Witnesses

end InformationTheory
