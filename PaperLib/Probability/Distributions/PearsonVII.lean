module

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Cauchy
public import TauCeti.Probability.Distributions.StudentT.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Affine

/-!
# The Pearson Type VII Distribution

Defines the three-parameter Pearson Type VII probability family on `ℝ` with shape `m > 1 / 2`,
location `μ : ℝ`, and scale `σ > 0`, having density proportional to
`(1 + ((x - μ) / σ) ^ 2) ^ (-m)` normalized by `(beta (1 / 2) (m - 1 / 2))⁻¹ / σ`.
Outside `1 / 2 < m ∧ 0 < σ`, the density is totalized to `0` and the measure to `0`.

## Main declarations

* `ProbabilityTheory.pearsonVIIConst` (`_def`, `_of_gt`, `_of_le`, `_pos`, `_nonneg`,
  `_eq_inv_integral`, `_one`): normalizing constant `(beta (1 / 2) (m - 1 / 2))⁻¹`.
* `ProbabilityTheory.pearsonVIIPDFReal` and `ProbabilityTheory.pearsonVIIPDF` with full regularity,
  symmetry, and normalization API.
* `ProbabilityTheory.pearsonVIIMeasure` (`_def`, `isProbabilityMeasure_`, `_absolutelyContinuous`,
  `integrable_..._iff`, `integral_..._eq`, `measureReal_`, `_map_neg`, `_map_add`, `_map_sub`,
  `_one_eq_cauchyMeasure`, `_eq_map_studentTMeasure`).
* Moments, log-integrability, tail bounds, and score expectations on `pearsonVIIMeasure m 0 1`:
  `integrable_one_add_sq_rpow_pearsonVIIMeasure`, `integrable_log_one_add_sq_pearsonVIIMeasure`,
  `integrable_log_one_add_sq_sq_pearsonVIIMeasure`, `pearsonVIIMeasure_Ioi_le`,
  `pearsonVIIMeasure_Icc_pos`, `integral_div_one_add_sq_pearsonVIIMeasure`,
  `integral_sq_div_one_add_sq_sq_pearsonVIIMeasure`,
  `integral_sq_sub_one_div_one_add_sq_sq_pearsonVIIMeasure`.

## References

* Kazuki Okamura, *Asymptotics of the maximum likelihood estimator of the location parameter of
  Pearson Type VII distribution*, arXiv:2511.03535 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Normalizing constant -/

section NormalizingConstant

variable {m : ℝ}

/-- Normalizing constant `(beta (1 / 2) (m - 1 / 2))⁻¹` for `1 / 2 < m`, totalized to `0`. -/
def pearsonVIIConst (m : ℝ) : ℝ := if 1 / 2 < m then (beta (1 / 2) (m - 1 / 2))⁻¹ else 0

/-- Definitional unfolding of `pearsonVIIConst`. -/
theorem pearsonVIIConst_def (m : ℝ) :
    pearsonVIIConst m = if 1 / 2 < m then (beta (1 / 2) (m - 1 / 2))⁻¹ else 0 := (rfl)

/-- On the valid shape range `1 / 2 < m`, `pearsonVIIConst m` is `(beta (1 / 2) (m - 1 / 2))⁻¹`. -/
theorem pearsonVIIConst_of_gt (hm : 1 / 2 < m) :
    pearsonVIIConst m = (beta (1 / 2) (m - 1 / 2))⁻¹ := by rw [pearsonVIIConst_def, ite_eq_left hm]

/-- Outside the valid shape range `m ≤ 1 / 2`, `pearsonVIIConst m` vanishes. -/
theorem pearsonVIIConst_of_le (hm : m ≤ 1 / 2) : pearsonVIIConst m = 0 := by
  rw [pearsonVIIConst_def, ite_eq_right (not_lt.mpr hm)]

/-- The normalizing constant `pearsonVIIConst m` is strictly positive for `1 / 2 < m`. -/
theorem pearsonVIIConst_pos (hm : 1 / 2 < m) : 0 < pearsonVIIConst m := by
  rw [pearsonVIIConst_of_gt hm]; exact inv_pos.mpr (beta_pos (by norm_num) (sub_pos.mpr hm))

/-- The normalizing constant `pearsonVIIConst m` is everywhere nonnegative. -/
theorem pearsonVIIConst_nonneg (m : ℝ) : 0 ≤ pearsonVIIConst m := by
  rcases lt_or_ge (1 / 2) m with hm | hm
  · exact (pearsonVIIConst_pos hm).le
  · rw [pearsonVIIConst_of_le hm]

/-- For `1 / 2 < m`, `pearsonVIIConst m` equals `(∫ x, (1 + x ^ 2) ^ (-m))⁻¹`. -/
theorem pearsonVIIConst_eq_inv_integral (hm : 1 / 2 < m) :
    pearsonVIIConst m = (∫ x : ℝ, (1 + x ^ 2) ^ (-m))⁻¹ := by
  rw [pearsonVIIConst_of_gt hm, TauCeti.integral_one_add_sq_rpow hm]

/-- At shape `m = 1`, the normalizing constant `pearsonVIIConst 1` equals `π⁻¹`. -/
@[simp]
theorem pearsonVIIConst_one : pearsonVIIConst 1 = Real.pi⁻¹ := by
  rw [pearsonVIIConst_of_gt (by norm_num), show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    ProbabilityTheory.beta, Real.Gamma_one_half_eq,
    show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.Gamma_one, div_one,
    Real.mul_self_sqrt Real.pi_pos.le]

end NormalizingConstant

/-! ### 2. Real-valued and extended-real densities -/

section Density

variable {m μ σ x : ℝ}

/-- Real-valued density of the Pearson Type VII distribution, totalized to `0` off valid inputs. -/
def pearsonVIIPDFReal (m μ σ x : ℝ) : ℝ :=
  if 1 / 2 < m ∧ 0 < σ then pearsonVIIConst m / σ * (1 + ((x - μ) / σ) ^ 2) ^ (-m) else 0

/-- Definitional unfolding of `pearsonVIIPDFReal`. -/
theorem pearsonVIIPDFReal_def (m μ σ : ℝ) :
    pearsonVIIPDFReal m μ σ = fun x ↦
      if 1 / 2 < m ∧ 0 < σ then pearsonVIIConst m / σ * (1 + ((x - μ) / σ) ^ 2) ^ (-m) else 0 :=
  (rfl)

/-- Pointwise evaluation of `pearsonVIIPDFReal`. -/
@[simp, grind =]
theorem pearsonVIIPDFReal_apply (m μ σ x : ℝ) :
    pearsonVIIPDFReal m μ σ x =
      if 1 / 2 < m ∧ 0 < σ then pearsonVIIConst m / σ * (1 + ((x - μ) / σ) ^ 2) ^ (-m) else 0 :=
  (rfl)

/-- On `1 / 2 < m` and `0 < σ`, `pearsonVIIPDFReal` takes its explicit power-law kernel. -/
theorem pearsonVIIPDFReal_of_pos (hm : 1 / 2 < m) (hσ : 0 < σ) (x : ℝ) :
    pearsonVIIPDFReal m μ σ x = pearsonVIIConst m / σ * (1 + ((x - μ) / σ) ^ 2) ^ (-m) := by
  rw [pearsonVIIPDFReal_apply, ite_eq_left ⟨hm, hσ⟩]

/-- Outside the valid parameter domain, `pearsonVIIPDFReal` vanishes everywhere. -/
theorem pearsonVIIPDFReal_of_not_pos (h : ¬ (1 / 2 < m ∧ 0 < σ)) (x : ℝ) :
    pearsonVIIPDFReal m μ σ x = 0 := by rw [pearsonVIIPDFReal_apply, ite_eq_right h]

/-- For `1 / 2 < m` and `0 < σ`, `pearsonVIIPDFReal` is strictly positive everywhere on `ℝ`. -/
theorem pearsonVIIPDFReal_pos (hm : 1 / 2 < m) (hσ : 0 < σ) (x : ℝ) :
    0 < pearsonVIIPDFReal m μ σ x := by
  rw [pearsonVIIPDFReal_of_pos hm hσ]
  exact mul_pos (div_pos (pearsonVIIConst_pos hm) hσ) (Real.rpow_pos_of_pos (by positivity) _)

/-- The Pearson Type VII density `pearsonVIIPDFReal` is everywhere nonnegative. -/
theorem pearsonVIIPDFReal_nonneg (m μ σ x : ℝ) : 0 ≤ pearsonVIIPDFReal m μ σ x := by
  by_cases h : 1 / 2 < m ∧ 0 < σ
  · exact (pearsonVIIPDFReal_pos h.1 h.2 x).le
  · rw [pearsonVIIPDFReal_of_not_pos h]

/-- When centered at `μ = 0`, `pearsonVIIPDFReal` is an even function of `x`. -/
theorem pearsonVIIPDFReal_neg_of_zero (m σ x : ℝ) :
    pearsonVIIPDFReal m 0 σ (-x) = pearsonVIIPDFReal m 0 σ x := by simp [sub_zero, neg_div]

/-- Shifting the argument of `pearsonVIIPDFReal` shifts the location parameter inversely. -/
theorem pearsonVIIPDFReal_sub (m μ σ x y : ℝ) :
    pearsonVIIPDFReal m μ σ (x - y) = pearsonVIIPDFReal m (μ + y) σ x := by
  simp [sub_add_eq_sub_sub_swap]

/-- Continuity of `pearsonVIIPDFReal m μ σ` in the sample variable. -/
@[fun_prop]
theorem continuous_pearsonVIIPDFReal (m μ σ : ℝ) : Continuous (pearsonVIIPDFReal m μ σ) := by
  rw [pearsonVIIPDFReal_def]
  by_cases h : 1 / 2 < m ∧ 0 < σ
  · simp only [h, and_self, ↓reduceIte]
    refine continuous_const.mul (Continuous.rpow_const ?_ fun x ↦ Or.inl (by positivity))
    fun_prop
  · simp only [h, ↓reduceIte]; exact continuous_const

/-- Measurability of `pearsonVIIPDFReal m μ σ`. -/
@[fun_prop]
theorem measurable_pearsonVIIPDFReal (m μ σ : ℝ) : Measurable (pearsonVIIPDFReal m μ σ) :=
  (continuous_pearsonVIIPDFReal m μ σ).measurable

/-- Integrability of `pearsonVIIPDFReal m μ σ` on `ℝ` for every parameter triple. -/
theorem integrable_pearsonVIIPDFReal (m μ σ : ℝ) : Integrable (pearsonVIIPDFReal m μ σ) := by
  by_cases h : 1 / 2 < m ∧ 0 < σ
  · have hbase : Integrable (fun y : ℝ ↦ (1 + y ^ 2) ^ (-m)) :=
      TauCeti.integrable_one_add_sq_rpow h.1
    have hdiv : Integrable (fun y : ℝ ↦ (1 + (y / σ) ^ 2) ^ (-m)) :=
      (integrable_comp_div_iff (fun y : ℝ ↦ (1 + y ^ 2) ^ (-m)) h.2.ne').mpr hbase
    refine ((hdiv.comp_sub_right μ).const_mul (pearsonVIIConst m / σ)).congr
      (ae_of_all _ fun x ↦ (pearsonVIIPDFReal_of_pos h.1 h.2 x).symm)
  · rw [show pearsonVIIPDFReal m μ σ = fun _ ↦ (0 : ℝ) from
      funext fun x ↦ pearsonVIIPDFReal_of_not_pos h x]
    exact integrable_zero ℝ ℝ volume

/-- For `1 / 2 < m` and `0 < σ`, `pearsonVIIPDFReal m μ σ` integrates to `1` over `ℝ`. -/
theorem integral_pearsonVIIPDFReal (hm : 1 / 2 < m) (hσ : 0 < σ) :
    ∫ x, pearsonVIIPDFReal m μ σ x = 1 := by
  simp_rw [pearsonVIIPDFReal_of_pos hm hσ]
  rw [integral_const_mul,
    integral_sub_right_eq_self (f := fun x : ℝ ↦ (1 + (x / σ) ^ 2) ^ (-m)) μ,
    Measure.integral_comp_div (fun y : ℝ ↦ (1 + y ^ 2) ^ (-m)) σ,
    TauCeti.integral_one_add_sq_rpow hm, pearsonVIIConst_of_gt hm, abs_of_pos hσ, smul_eq_mul]
  have hbeta : beta (1 / 2) (m - 1 / 2) ≠ 0 := (beta_pos (by norm_num) (sub_pos.mpr hm)).ne'
  calc (beta (1 / 2) (m - 1 / 2))⁻¹ / σ * (σ * beta (1 / 2) (m - 1 / 2))
      = ((beta (1 / 2) (m - 1 / 2))⁻¹ * beta (1 / 2) (m - 1 / 2)) * (σ / σ) := by ring
    _ = 1 := by rw [inv_mul_cancel₀ hbeta, div_self hσ.ne', one_mul]

/-- At shape `m = 1` and scale `σ > 0`, `pearsonVIIPDFReal 1 μ σ` equals `cauchyPDFReal`. -/
theorem pearsonVIIPDFReal_one_eq_cauchyPDFReal (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    pearsonVIIPDFReal 1 μ σ x = cauchyPDFReal μ ⟨σ, hσ.le⟩ x := by
  let γ : ℝ≥0 := ⟨σ, hσ.le⟩
  change pearsonVIIPDFReal 1 μ σ x = cauchyPDFReal μ γ x
  have hγ : (γ : ℝ) = σ := rfl
  rw [pearsonVIIPDFReal_of_pos (by norm_num) hσ x, cauchyPDFReal_def' μ γ x, NNReal.coe_inv, hγ,
    pearsonVIIConst_one, Real.rpow_neg_one]
  ring

/-- Extended-nonnegative-real density of the Pearson Type VII distribution. -/
def pearsonVIIPDF (m μ σ x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (pearsonVIIPDFReal m μ σ x)

/-- Definitional unfolding of `pearsonVIIPDF`. -/
theorem pearsonVIIPDF_def (m μ σ : ℝ) :
    pearsonVIIPDF m μ σ = fun x ↦ ENNReal.ofReal (pearsonVIIPDFReal m μ σ x) := (rfl)

/-- Pointwise evaluation of `pearsonVIIPDF`. -/
@[simp, grind =]
theorem pearsonVIIPDF_apply (m μ σ x : ℝ) :
    pearsonVIIPDF m μ σ x = ENNReal.ofReal (pearsonVIIPDFReal m μ σ x) := (rfl)

/-- Relation between `pearsonVIIPDF` and `ENNReal.ofReal ∘ pearsonVIIPDFReal`. -/
theorem pearsonVIIPDF_eq_ofReal (m μ σ x : ℝ) :
    pearsonVIIPDF m μ σ x = ENNReal.ofReal (pearsonVIIPDFReal m μ σ x) := (rfl)

/-- Recovering `pearsonVIIPDFReal` from `pearsonVIIPDF` via `ENNReal.toReal`. -/
theorem toReal_pearsonVIIPDF (m μ σ x : ℝ) :
    (pearsonVIIPDF m μ σ x).toReal = pearsonVIIPDFReal m μ σ x :=
  ENNReal.toReal_ofReal (pearsonVIIPDFReal_nonneg m μ σ x)

/-- The `ℝ≥0∞`-valued density `pearsonVIIPDF` is everywhere finite. -/
theorem pearsonVIIPDF_lt_top (m μ σ x : ℝ) : pearsonVIIPDF m μ σ x < ⊤ := ENNReal.ofReal_lt_top

/-- Measurability of `pearsonVIIPDF m μ σ`. -/
@[fun_prop]
theorem measurable_pearsonVIIPDF (m μ σ : ℝ) : Measurable (pearsonVIIPDF m μ σ) :=
  (measurable_pearsonVIIPDFReal m μ σ).ennreal_ofReal

/-- For `1 / 2 < m` and `0 < σ`, the Lebesgue integral of `pearsonVIIPDF m μ σ` is `1`. -/
theorem lintegral_pearsonVIIPDF_eq_one (hm : 1 / 2 < m) (hσ : 0 < σ) :
    ∫⁻ x, pearsonVIIPDF m μ σ x = 1 := by
  simp_rw [pearsonVIIPDF_eq_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_pearsonVIIPDFReal m μ σ)
      (ae_of_all _ (pearsonVIIPDFReal_nonneg m μ σ)),
    integral_pearsonVIIPDFReal hm hσ, ENNReal.ofReal_one]

end Density

/-! ### 3. Measure API, symmetries, and Cauchy / Student-t identifications -/

section MeasureAPI

variable {m μ σ : ℝ}

/-- The Pearson Type VII law on `ℝ`, presented as `volume.withDensity (pearsonVIIPDF m μ σ)`. -/
def pearsonVIIMeasure (m μ σ : ℝ) : Measure ℝ := volume.withDensity (pearsonVIIPDF m μ σ)

/-- Definitional unfolding of `pearsonVIIMeasure`. -/
theorem pearsonVIIMeasure_def (m μ σ : ℝ) :
    pearsonVIIMeasure m μ σ = volume.withDensity (pearsonVIIPDF m μ σ) := (rfl)

/-- Outside the valid parameter domain, `pearsonVIIMeasure` is the zero measure. -/
theorem pearsonVIIMeasure_of_not_pos (h : ¬ (1 / 2 < m ∧ 0 < σ)) :
    pearsonVIIMeasure m μ σ = 0 := by
  have hpdf : pearsonVIIPDF m μ σ = 0 := by
    funext x; rw [pearsonVIIPDF_apply, pearsonVIIPDFReal_of_not_pos h, ENNReal.ofReal_zero]; rfl
  rw [pearsonVIIMeasure_def, hpdf, withDensity_zero]

/-- For `1 / 2 < m` and `0 < σ`, `pearsonVIIMeasure m μ σ` is a probability measure. -/
theorem isProbabilityMeasure_pearsonVIIMeasure (hm : 1 / 2 < m) (hσ : 0 < σ) :
    IsProbabilityMeasure (pearsonVIIMeasure m μ σ) :=
  ⟨by rw [pearsonVIIMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_pearsonVIIPDF_eq_one hm hσ]⟩

/-- Every totalized Pearson Type VII measure is finite. -/
instance isFiniteMeasure_pearsonVIIMeasure (m μ σ : ℝ) :
    IsFiniteMeasure (pearsonVIIMeasure m μ σ) := by
  by_cases h : 1 / 2 < m ∧ 0 < σ
  · let _ := isProbabilityMeasure_pearsonVIIMeasure (μ := μ) h.1 h.2; infer_instance
  · rw [pearsonVIIMeasure_of_not_pos h]; infer_instance

/-- Every Pearson Type VII measure is absolutely continuous with respect to Lebesgue measure. -/
theorem pearsonVIIMeasure_absolutelyContinuous (m μ σ : ℝ) :
    pearsonVIIMeasure m μ σ ≪ volume := by
  rw [pearsonVIIMeasure_def]; exact withDensity_absolutelyContinuous volume (pearsonVIIPDF m μ σ)

/-- Characterization of integrability against `pearsonVIIMeasure m μ σ` via its real density. -/
@[simp]
theorem integrable_pearsonVIIMeasure_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m μ σ : ℝ} {f : ℝ → F} :
    Integrable f (pearsonVIIMeasure m μ σ) ↔
      Integrable (fun x ↦ pearsonVIIPDFReal m μ σ x • f x) := by
  rw [pearsonVIIMeasure_def, funext (pearsonVIIPDF_eq_ofReal m μ σ)]
  exact TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
    (measurable_pearsonVIIPDFReal m μ σ).aemeasurable
    (ae_of_all _ (pearsonVIIPDFReal_nonneg m μ σ))

/-- Reduction of Bochner integrals against `pearsonVIIMeasure m μ σ` to Lebesgue integrals. -/
theorem integral_pearsonVIIMeasure_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m μ σ : ℝ) (f : ℝ → F) :
    ∫ x, f x ∂pearsonVIIMeasure m μ σ = ∫ x, pearsonVIIPDFReal m μ σ x • f x := by
  rw [pearsonVIIMeasure_def, funext (pearsonVIIPDF_eq_ofReal m μ σ)]
  exact TauCeti.MeasureTheory.integral_withDensity_ofReal
    (measurable_pearsonVIIPDFReal m μ σ).aemeasurable
    (ae_of_all _ (pearsonVIIPDFReal_nonneg m μ σ)) f

/-- Real measure of a set under `pearsonVIIMeasure m μ σ` as a Lebesgue set integral. -/
theorem measureReal_pearsonVIIMeasure (m μ σ : ℝ) (s : Set ℝ) :
    (pearsonVIIMeasure m μ σ).real s = ∫ x in s, pearsonVIIPDFReal m μ σ x := by
  rw [pearsonVIIMeasure_def, funext (pearsonVIIPDF_eq_ofReal m μ σ), measureReal_def,
    withDensity_apply' _ s,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_pearsonVIIPDFReal m μ σ).integrableOn
      (ae_of_all _ (pearsonVIIPDFReal_nonneg m μ σ))]
  exact ENNReal.toReal_ofReal (integral_nonneg fun x ↦ pearsonVIIPDFReal_nonneg m μ σ x)

/-- Centered Pearson Type VII measures are invariant under reflection `x ↦ -x`. -/
theorem pearsonVIIMeasure_map_neg (m σ : ℝ) :
    (pearsonVIIMeasure m 0 σ).map (fun x ↦ -x) = pearsonVIIMeasure m 0 σ := by
  have hfn : (fun x : ℝ ↦ -x) = fun x ↦ 0 + (-1) * x := funext fun x ↦ by ring
  rw [hfn, pearsonVIIMeasure_def, TauCeti.Probability.map_affine_withDensity_volume _ (by norm_num)]
  congr 1; funext y
  rw [TauCeti.Probability.affineDensity_apply, abs_neg, abs_one, inv_one, ENNReal.ofReal_one,
    one_mul, sub_zero, div_neg, div_one, pearsonVIIPDF_apply, pearsonVIIPDF_apply,
    pearsonVIIPDFReal_neg_of_zero]

/-- Translating by `+ c` shifts the location parameter of `pearsonVIIMeasure` to `μ + c`. -/
theorem pearsonVIIMeasure_map_add (m μ σ c : ℝ) :
    (pearsonVIIMeasure m μ σ).map (fun x ↦ x + c) = pearsonVIIMeasure m (μ + c) σ := by
  have hfn : (fun x : ℝ ↦ x + c) = fun x ↦ c + 1 * x := funext fun x ↦ by ring
  rw [hfn, pearsonVIIMeasure_def, TauCeti.Probability.map_affine_withDensity_volume _ one_ne_zero,
    pearsonVIIMeasure_def]
  congr 1; funext y
  rw [TauCeti.Probability.affineDensity_apply, abs_one, inv_one, ENNReal.ofReal_one, one_mul,
    div_one, pearsonVIIPDF_apply, pearsonVIIPDF_apply, pearsonVIIPDFReal_sub]

/-- Translating by `- c` shifts the location parameter of `pearsonVIIMeasure` to `μ - c`. -/
theorem pearsonVIIMeasure_map_sub (m μ σ c : ℝ) :
    (pearsonVIIMeasure m μ σ).map (fun x ↦ x - c) = pearsonVIIMeasure m (μ - c) σ := by
  simpa only [sub_eq_add_neg] using pearsonVIIMeasure_map_add m μ σ (-c)

/-- At shape `m = 1` and scale `σ > 0`, `pearsonVIIMeasure 1 μ σ` is `cauchyMeasure`. -/
theorem pearsonVIIMeasure_one_eq_cauchyMeasure (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    pearsonVIIMeasure 1 μ σ = cauchyMeasure μ ⟨σ, hσ.le⟩ := by
  have hne : (⟨σ, hσ.le⟩ : ℝ≥0) ≠ 0 := by simp [hσ.ne']
  rw [pearsonVIIMeasure_def, cauchyMeasure_of_scale_ne_zero μ hne]
  congr 1; funext x
  rw [pearsonVIIPDF_eq_ofReal, pearsonVIIPDFReal_one_eq_cauchyPDFReal μ hσ x,
    cauchyPDF_def μ ⟨σ, hσ.le⟩ x]

/-- For `1 / 2 < m` and `0 < σ`, `pearsonVIIMeasure m μ σ` is the affine pushforward of
`TauCeti.Probability.studentTMeasure (2 * m - 1)` under `x ↦ μ + σ / √(2 * m - 1) * x`. -/
theorem pearsonVIIMeasure_eq_map_studentTMeasure {m : ℝ} (hm : 1 / 2 < m) (μ : ℝ) {σ : ℝ}
    (hσ : 0 < σ) :
    pearsonVIIMeasure m μ σ = (TauCeti.Probability.studentTMeasure (2 * m - 1)).map
      (fun x ↦ μ + σ / Real.sqrt (2 * m - 1) * x) := by
  have hν : 0 < 2 * m - 1 := by linarith
  have hsν : 0 < Real.sqrt (2 * m - 1) := Real.sqrt_pos.mpr hν
  set b : ℝ := σ / Real.sqrt (2 * m - 1)
  have hb_pos : 0 < b := div_pos hσ hsν
  rw [TauCeti.Probability.studentTMeasure_def,
    TauCeti.Probability.map_affine_withDensity_volume _ hb_pos.ne', pearsonVIIMeasure_def]
  congr 1; funext y
  rw [TauCeti.Probability.affineDensity_apply, TauCeti.Probability.studentTPDF_of_pos hν,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg b)), pearsonVIIPDF_eq_ofReal,
    pearsonVIIPDFReal_of_pos hm hσ]
  congr 1
  have hΓsub : Real.Gamma (m - 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓsub' : Real.Gamma ((m * 2 - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hbeta : pearsonVIIConst m = Real.Gamma m / (Real.sqrt Real.pi * Real.Gamma (m - 1 / 2)) := by
    rw [pearsonVIIConst_of_gt hm, ProbabilityTheory.beta, Real.Gamma_one_half_eq,
      show (1 : ℝ) / 2 + (m - 1 / 2) = m by ring, inv_div]
  have hsq : ((y - μ) / b) ^ 2 / (2 * m - 1) = ((y - μ) / σ) ^ 2 := by
    dsimp [b]; rw [div_div_eq_mul_div, div_pow, mul_pow, Real.sq_sqrt hν.le]
    field_simp [hν.ne', hσ.ne']
  rw [abs_of_pos hb_pos, show ((2 * m - 1) + 1) / 2 = m by ring,
    show (2 * m - 1) / 2 = m - 1 / 2 by ring, hsq, hbeta, Real.sqrt_mul hν.le]
  dsimp [b]
  field_simp [hσ.ne', hsν.ne', (Real.sqrt_pos.mpr (by linarith) : 0 < Real.sqrt (m * 2 - 1)).ne',
    (Real.sqrt_pos.mpr Real.pi_pos).ne', hΓsub, hΓsub']

end MeasureAPI

/-! ### 4. Moments, logarithmic integrability, and tail bounds -/

section MomentsAndTails

variable {m α t : ℝ}

private lemma integrable_one_add_sq_neg_rpow_mul (hm : 1 / 2 < m) (hα : α < m - 1 / 2) (t : ℝ) :
    Integrable (fun x : ℝ ↦ (1 + x ^ 2) ^ (-m) * (1 + (x - t) ^ 2) ^ α) := by
  have hcont : Continuous (fun x : ℝ ↦ (1 + x ^ 2) ^ (-m) * (1 + (x - t) ^ 2) ^ α) := by
    refine (Continuous.rpow_const ?_ fun x ↦ Or.inl (by positivity)).mul
      (Continuous.rpow_const ?_ fun x ↦ Or.inl (by positivity)) <;> fun_prop
  by_cases hα0 : α ≤ 0
  · refine (TauCeti.integrable_one_add_sq_rpow hm).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg (x - t)]) hα0)
  · have hdom : Integrable (fun x : ℝ ↦ (2 + 2 * t ^ 2) ^ α * (1 + x ^ 2) ^ (-(m - α))) :=
      (TauCeti.integrable_one_add_sq_rpow (by linarith : 1 / 2 < m - α)).const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hquad : 1 + (x - t) ^ 2 ≤ (2 + 2 * t ^ 2) * (1 + x ^ 2) := by
      nlinarith [sq_nonneg (x + t), sq_nonneg (t * x)]
    have hrpow : (1 + (x - t) ^ 2) ^ α ≤ (2 + 2 * t ^ 2) ^ α * (1 + x ^ 2) ^ α := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hquad (not_le.mp hα0).le
    rw [Real.norm_of_nonneg (by positivity)]
    calc (1 + x ^ 2) ^ (-m) * (1 + (x - t) ^ 2) ^ α
        ≤ (1 + x ^ 2) ^ (-m) * ((2 + 2 * t ^ 2) ^ α * (1 + x ^ 2) ^ α) := by gcongr
      _ = (2 + 2 * t ^ 2) ^ α * (1 + x ^ 2) ^ (-(m - α)) := by
        rw [← mul_assoc, mul_comm ((1 + x ^ 2) ^ (-m)), mul_assoc, ← Real.rpow_add (by positivity),
          show -m + α = -(m - α) by ring]

/-- For `α < m - 1 / 2`, `(1 + (x - t) ^ 2) ^ α` is integrable under `pearsonVIIMeasure m 0 1`. -/
theorem integrable_one_add_sq_rpow_pearsonVIIMeasure (hm : 1 / 2 < m) (hα : α < m - 1 / 2)
    (t : ℝ) :
    Integrable (fun x ↦ (1 + (x - t) ^ 2) ^ α) (pearsonVIIMeasure m 0 1) := by
  rw [integrable_pearsonVIIMeasure_iff]
  have hfun : (fun x ↦ pearsonVIIPDFReal m 0 1 x • (1 + (x - t) ^ 2) ^ α) =
      fun x ↦ pearsonVIIConst m * ((1 + x ^ 2) ^ (-m) * (1 + (x - t) ^ 2) ^ α) := by
    funext x
    rw [smul_eq_mul, pearsonVIIPDFReal_of_pos hm zero_lt_one, sub_zero, div_one, div_one,
      mul_assoc]
  rw [hfun]
  exact (integrable_one_add_sq_neg_rpow_mul hm hα t).const_mul _

private lemma log_le_rpow_div_self {u ε : ℝ} (hu : 1 ≤ u) (hε : 0 < ε) :
    Real.log u ≤ u ^ ε / ε := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have h1 : ε * Real.log u = Real.log (u ^ ε) := (Real.log_rpow hu_pos ε).symm
  have h2 : Real.log (u ^ ε) ≤ u ^ ε - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos ε)
  exact (le_div_iff₀' hε).mpr (by linarith)

/-- `Real.log (1 + (x - t) ^ 2)` is integrable under `pearsonVIIMeasure m 0 1` for `1 / 2 < m`. -/
theorem integrable_log_one_add_sq_pearsonVIIMeasure (hm : 1 / 2 < m) (t : ℝ) :
    Integrable (fun x ↦ Real.log (1 + (x - t) ^ 2)) (pearsonVIIMeasure m 0 1) := by
  set ε : ℝ := (m - 1 / 2) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hdom : Integrable (fun x ↦ ε⁻¹ * (1 + (x - t) ^ 2) ^ ε) (pearsonVIIMeasure m 0 1) :=
    (integrable_one_add_sq_rpow_pearsonVIIMeasure hm (by dsimp [ε]; linarith) t).const_mul ε⁻¹
  have hmeas : AEStronglyMeasurable (fun x ↦ Real.log (1 + (x - t) ^ 2))
      (pearsonVIIMeasure m 0 1) :=
    (Continuous.log (by fun_prop) fun x ↦ by positivity).aestronglyMeasurable
  refine hdom.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  have hu : 1 ≤ 1 + (x - t) ^ 2 := by linarith [sq_nonneg (x - t)]
  rw [Real.norm_of_nonneg (Real.log_nonneg hu), ← div_eq_inv_mul]
  exact log_le_rpow_div_self hu hε

/-- `(Real.log (1 + (x - t) ^ 2)) ^ 2` is integrable under `pearsonVIIMeasure m 0 1`. -/
theorem integrable_log_one_add_sq_sq_pearsonVIIMeasure (hm : 1 / 2 < m) (t : ℝ) :
    Integrable (fun x ↦ (Real.log (1 + (x - t) ^ 2)) ^ 2) (pearsonVIIMeasure m 0 1) := by
  set ε : ℝ := (m - 1 / 2) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hdom : Integrable (fun x ↦ ε⁻¹ ^ 2 * (1 + (x - t) ^ 2) ^ (2 * ε))
      (pearsonVIIMeasure m 0 1) :=
    (integrable_one_add_sq_rpow_pearsonVIIMeasure hm (by dsimp [ε]; linarith) t).const_mul (ε⁻¹ ^ 2)
  have hmeas : AEStronglyMeasurable (fun x ↦ (Real.log (1 + (x - t) ^ 2)) ^ 2)
      (pearsonVIIMeasure m 0 1) :=
    ((Continuous.log (by fun_prop) fun x ↦ by positivity).pow 2).aestronglyMeasurable
  refine hdom.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  have hu : 1 ≤ 1 + (x - t) ^ 2 := by linarith [sq_nonneg (x - t)]
  have hlog : Real.log (1 + (x - t) ^ 2) ≤ ε⁻¹ * (1 + (x - t) ^ 2) ^ ε := by
    rw [← div_eq_inv_mul]; exact log_le_rpow_div_self hu hε
  have hsq : (Real.log (1 + (x - t) ^ 2)) ^ 2 ≤ (ε⁻¹ * (1 + (x - t) ^ 2) ^ ε) ^ 2 := by
    gcongr; exact Real.log_nonneg hu
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine hsq.trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast ((1 + (x - t) ^ 2) ^ ε) 2,
    ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm ε 2]

/-- Upper tail bound on `(pearsonVIIMeasure m 0 1).real (Set.Ioi t)` for `1 / 2 < m`, `t > 0`. -/
theorem pearsonVIIMeasure_Ioi_le (hm : 1 / 2 < m) (ht : 0 < t) :
    (pearsonVIIMeasure m 0 1).real (Set.Ioi t) ≤
      pearsonVIIConst m / (2 * m - 1) * t ^ (1 - 2 * m) := by
  rw [measureReal_pearsonVIIMeasure]
  have hint_l : IntegrableOn (fun x ↦ pearsonVIIPDFReal m 0 1 x) (Set.Ioi t) :=
    (integrable_pearsonVIIPDFReal m 0 1).integrableOn
  have hint_r : IntegrableOn (fun x : ℝ ↦ pearsonVIIConst m * x ^ (-2 * m)) (Set.Ioi t) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) ht).const_mul _
  have hmono : ∀ x ∈ Set.Ioi t,
      pearsonVIIPDFReal m 0 1 x ≤ pearsonVIIConst m * x ^ (-2 * m) := by
    intro x hx
    have hx_pos : 0 < x := ht.trans hx
    rw [pearsonVIIPDFReal_of_pos hm zero_lt_one, sub_zero, div_one, div_one]
    refine mul_le_mul_of_nonneg_left ?_ (pearsonVIIConst_nonneg m)
    rw [show x ^ (-2 * m) = (x ^ 2) ^ (-m) by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx_pos.le]; ring_nf]
    exact Real.rpow_le_rpow_of_nonpos (pow_pos hx_pos 2) (by linarith) (by linarith)
  refine (setIntegral_mono_on hint_l hint_r measurableSet_Ioi hmono).trans_eq ?_
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) ht,
    show -2 * m + 1 = 1 - 2 * m by ring]
  field_simp [(by linarith : 1 - 2 * m ≠ 0), (by linarith : 2 * m - 1 ≠ 0)]
  ring

/-- Every interval `[a, b]` with `a < b` has positive `pearsonVIIMeasure m 0 1` mass. -/
theorem pearsonVIIMeasure_Icc_pos (hm : 1 / 2 < m) {a b : ℝ} (hab : a < b) :
    0 < (pearsonVIIMeasure m 0 1).real (Set.Icc a b) := by
  rw [measureReal_pearsonVIIMeasure, setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun x ↦ pearsonVIIPDFReal_nonneg m 0 1 x)
    (integrable_pearsonVIIPDFReal m 0 1).integrableOn]
  have hsupp : Function.support (pearsonVIIPDFReal m 0 1) = Set.univ := by
    ext x; simp only [Function.mem_support, ne_eq, Set.mem_univ, iff_true]
    exact (pearsonVIIPDFReal_pos hm zero_lt_one x).ne'
  rw [hsupp, Set.univ_inter, Real.volume_Icc, ENNReal.ofReal_pos]
  exact sub_pos.mpr hab

/-- The score numerator `x / (1 + x ^ 2)` has expectation `0` under `pearsonVIIMeasure m 0 1`. -/
theorem integral_div_one_add_sq_pearsonVIIMeasure (hm : 1 / 2 < m) :
    ∫ x, x / (1 + x ^ 2) ∂pearsonVIIMeasure m 0 1 = 0 := by
  have _ := hm
  have hpres : MeasurePreserving (fun x : ℝ ↦ -x) (pearsonVIIMeasure m 0 1)
      (pearsonVIIMeasure m 0 1) := ⟨measurable_neg, pearsonVIIMeasure_map_neg m 1⟩
  have h : (∫ x, (-x) / (1 + (-x) ^ 2) ∂pearsonVIIMeasure m 0 1) =
      ∫ x, x / (1 + x ^ 2) ∂pearsonVIIMeasure m 0 1 := by
    simpa only [Function.comp_def] using
      hpres.integral_comp (Homeomorph.neg ℝ).measurableEmbedding (fun x ↦ x / (1 + x ^ 2))
  have hneg : (fun x : ℝ ↦ (-x) / (1 + (-x) ^ 2)) = fun x ↦ -(x / (1 + x ^ 2)) :=
    funext fun x ↦ by ring
  rw [hneg, integral_neg] at h
  linarith

private lemma beta_one_half_add_one {b : ℝ} (hb : 0 < b) :
    beta (1 / 2) (b + 1) = b / (b + 1 / 2) * beta (1 / 2) b := by
  rw [beta_comm (1 / 2) (b + 1), beta_add_one_left hb.ne' (by linarith), beta_comm b (1 / 2)]

private lemma integral_one_add_sq_neg_add_one (hm : 1 / 2 < m) :
    ∫ x, (1 + x ^ 2) ^ (-1 : ℝ) ∂pearsonVIIMeasure m 0 1 = (2 * m - 1) / (2 * m) := by
  rw [integral_pearsonVIIMeasure_eq]
  have hfun : (fun x : ℝ ↦ pearsonVIIPDFReal m 0 1 x • (1 + x ^ 2) ^ (-1 : ℝ)) =
      fun x ↦ pearsonVIIConst m * (1 + x ^ 2) ^ (-(m + 1)) := by
    funext x; rw [smul_eq_mul, pearsonVIIPDFReal_of_pos hm zero_lt_one, sub_zero, div_one, div_one,
      mul_assoc, ← Real.rpow_add (by positivity), show -m + (-1 : ℝ) = -(m + 1) by ring]
  rw [hfun, integral_const_mul, TauCeti.integral_one_add_sq_rpow (by linarith),
    pearsonVIIConst_of_gt hm, show m + 1 - 1 / 2 = (m - 1 / 2) + 1 by ring,
    beta_one_half_add_one (sub_pos.mpr hm)]
  have hbeta : beta (1 / 2) (m - 1 / 2) ≠ 0 := (beta_pos (by norm_num) (by linarith)).ne'
  rw [mul_comm ((m - 1 / 2) / _), ← mul_assoc, inv_mul_cancel₀ hbeta, one_mul]
  field_simp [(by linarith : m ≠ 0)]; ring

private lemma integral_one_add_sq_neg_add_two (hm : 1 / 2 < m) :
    ∫ x, (1 + x ^ 2) ^ (-2 : ℝ) ∂pearsonVIIMeasure m 0 1 =
      ((2 * m - 1) * (2 * m + 1)) / (4 * m * (m + 1)) := by
  rw [integral_pearsonVIIMeasure_eq]
  have hfun : (fun x : ℝ ↦ pearsonVIIPDFReal m 0 1 x • (1 + x ^ 2) ^ (-2 : ℝ)) =
      fun x ↦ pearsonVIIConst m * (1 + x ^ 2) ^ (-(m + 2)) := by
    funext x; rw [smul_eq_mul, pearsonVIIPDFReal_of_pos hm zero_lt_one, sub_zero, div_one, div_one,
      mul_assoc, ← Real.rpow_add (by positivity), show -m + (-2 : ℝ) = -(m + 2) by ring]
  rw [hfun, integral_const_mul, TauCeti.integral_one_add_sq_rpow (by linarith),
    pearsonVIIConst_of_gt hm, show m + 2 - 1 / 2 = (m + 1 / 2) + 1 by ring,
    beta_one_half_add_one (by linarith : 0 < m + 1 / 2),
    show m + 1 / 2 = (m - 1 / 2) + 1 by ring, beta_one_half_add_one (sub_pos.mpr hm)]
  have hbeta : beta (1 / 2) (m - 1 / 2) ≠ 0 := (beta_pos (by norm_num) (by linarith)).ne'
  rw [show m - 1 / 2 + 1 + 1 / 2 = m + 1 by ring, show m - 1 / 2 + 1 / 2 = m by ring]
  calc (beta (1 / 2) (m - 1 / 2))⁻¹ * ((m - 1 / 2 + 1) / (m + 1) *
        ((m - 1 / 2) / m * beta (1 / 2) (m - 1 / 2)))
      = (m - 1 / 2 + 1) / (m + 1) * ((m - 1 / 2) / m) *
        ((beta (1 / 2) (m - 1 / 2))⁻¹ * beta (1 / 2) (m - 1 / 2)) := by ring
    _ = ((2 * m - 1) * (2 * m + 1)) / (4 * m * (m + 1)) := by
      rw [inv_mul_cancel₀ hbeta, mul_one]
      field_simp [(by linarith : m ≠ 0), (by linarith : m + 1 ≠ 0)]; ring

private lemma integrable_one_add_sq_neg (hm : 1 / 2 < m) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun x : ℝ ↦ (1 + x ^ 2) ^ (-c)) (pearsonVIIMeasure m 0 1) :=
  (integrable_one_add_sq_rpow_pearsonVIIMeasure (α := -c) hm (by linarith) 0).congr
    (ae_of_all _ fun x ↦ by simp)

/-- Expectation of `(x / (1 + x ^ 2)) ^ 2` under `pearsonVIIMeasure m 0 1` for `1 / 2 < m`. -/
theorem integral_sq_div_one_add_sq_sq_pearsonVIIMeasure (hm : 1 / 2 < m) :
    ∫ x, (x / (1 + x ^ 2)) ^ 2 ∂pearsonVIIMeasure m 0 1 = (2 * m - 1) / (4 * m * (m + 1)) := by
  have hfun : (fun x : ℝ ↦ (x / (1 + x ^ 2)) ^ 2) =
      fun x ↦ (1 + x ^ 2) ^ (-1 : ℝ) - (1 + x ^ 2) ^ (-2 : ℝ) := by
    funext x
    rw [Real.rpow_neg_one, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_natCast]
    field_simp [(by positivity : 1 + x ^ 2 ≠ 0)]; ring
  rw [hfun, integral_sub (integrable_one_add_sq_neg hm zero_le_one)
      (integrable_one_add_sq_neg hm zero_le_two),
    integral_one_add_sq_neg_add_one hm, integral_one_add_sq_neg_add_two hm]
  field_simp [(by linarith : m ≠ 0), (by linarith : m + 1 ≠ 0)]; ring

/-- Expectation of `(x ^ 2 - 1) / (1 + x ^ 2) ^ 2` under `pearsonVIIMeasure m 0 1`. -/
theorem integral_sq_sub_one_div_one_add_sq_sq_pearsonVIIMeasure (hm : 1 / 2 < m) :
    ∫ x, (x ^ 2 - 1) / (1 + x ^ 2) ^ 2 ∂pearsonVIIMeasure m 0 1 =
      -((2 * m - 1) / (2 * (m + 1))) := by
  have hfun : (fun x : ℝ ↦ (x ^ 2 - 1) / (1 + x ^ 2) ^ 2) =
      fun x ↦ (1 + x ^ 2) ^ (-1 : ℝ) - 2 * (1 + x ^ 2) ^ (-2 : ℝ) := by
    funext x
    rw [Real.rpow_neg_one, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_natCast]
    field_simp [(by positivity : 1 + x ^ 2 ≠ 0)]; ring
  rw [hfun, integral_sub (integrable_one_add_sq_neg hm zero_le_one)
      ((integrable_one_add_sq_neg hm zero_le_two).const_mul 2),
    integral_const_mul, integral_one_add_sq_neg_add_one hm, integral_one_add_sq_neg_add_two hm]
  field_simp [(by linarith : m ≠ 0), (by linarith : m + 1 ≠ 0)]; ring

end MomentsAndTails

end ProbabilityTheory
