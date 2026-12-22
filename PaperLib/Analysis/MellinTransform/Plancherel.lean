module

public import PaperLib.Analysis.MellinTransform.Strip
public import Mathlib.Analysis.Fourier.LpSpace

import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.WeightL2Isometry
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Weighted Multiplicative $L^2$ Spaces, Mellin--Plancherel Isometry, and Parseval Duality

Along each vertical line $\mathrm{Re}\,s = \sigma$, `mellinLogPullback σ` identifies the weighted
multiplicative Bochner space `Lp F 2 (mellinMeasure σ)` on `(0, ∞)` isometrically with
`Lp F 2 volume` on `ℝ`. Composing with `Lp.fourierTransformₗᵢ` and the $2\pi$-rescaling isometry
onto `Lp F 2 mellinVerticalMeasure` extends `mellin` from $L^1 \cap L^2$ to the unitary
Mellin--Plancherel equivalence `mellinPlancherelₗᵢ`, yielding dual-line Parseval product formulas.

## Main declarations

- `MeasureTheory.mellinMeasure`, `MeasureTheory.mellinVerticalMeasure`,
  `MeasureTheory.instSigmaFiniteMellinMeasure`,
  `MeasureTheory.instSigmaFiniteMellinVerticalMeasure`
- `MeasureTheory.memLp_two_mellinMeasure_iff_rpow_smul`,
  `MeasureTheory.memLp_two_mellinMeasure_iff_mellinLogPullback`,
  `MeasureTheory.memLp_two_mellinVerticalMeasure_iff`,
  `MeasureTheory.eLpNorm_two_mellinMeasure_eq_rpow_smul`,
  `MeasureTheory.eLpNorm_two_mellinMeasure_eq_mellinLogPullback`,
  `MeasureTheory.integral_norm_sq_mellinMeasure`, `MeasureTheory.integral_norm_sq_rpow_smul_Ioi`,
  `MeasureTheory.integral_norm_sq_mellinLogPullback`
- `MeasureTheory.memLp_mellin_vertical_two`,
  `MeasureTheory.memLp_mellin_vertical_two_mellinVerticalMeasure`,
  `MeasureTheory.integrable_inner_mellin_vertical`,
  `MeasureTheory.integrableOn_rpow_smul_inner_of_memLp_mellinMeasure`,
  `MeasureTheory.mellin_plancherel_inner`, `MeasureTheory.mellin_plancherel_norm_sq`
- `MeasureTheory.mellinLogPullbackL2ₗᵢ`, `MeasureTheory.mellinVerticalScaleL2ₗᵢ`,
  `MeasureTheory.mellinPlancherelₗᵢ`, `MeasureTheory.coeFn_mellinPlancherelₗᵢ_toLp`,
  `MeasureTheory.coeFn_mellinPlancherelₗᵢ_symm_toLp`,
  `MeasureTheory.eq_mellinPlancherelₗᵢ_of_ae_eq_mellin`,
  `MeasureTheory.existsUnique_mellinPlancherelₗᵢ`
- `MeasureTheory.integrableOn_cpow_mul_of_memLp_mellinMeasure`,
  `MeasureTheory.integrable_mellin_mul_mellin_sub`,
  `MeasureTheory.integral_cpow_mul_eq_mellin_parseval`
- `MeasureTheory.memLp_two_mellinMeasure_indicator_Ioc_one`,
  `MeasureTheory.not_memLp_two_mellinMeasure_const_one`,
  `MeasureTheory.mellin_parseval_indicator_Ioc_one`,
  `MeasureTheory.mellin_parseval_indicator_Ioc_one_ne_zero`
-/

public section

open Filter Set Real Complex SchwartzMap
open scoped Topology FourierTransform ENNReal InnerProductSpace

namespace MeasureTheory
/-! ### Power-weighted multiplicative and vertical-line Borel measures -/

section Measures
/-- Power-weighted multiplicative Borel measure $\mu_\sigma = t^{2\sigma - 1}\,dt|_{(0, \infty)}$
on `ℝ` associated with the vertical line $\mathrm{Re}\,s = \sigma$. -/
noncomputable def mellinMeasure (σ : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioi 0)).withDensity (fun t : ℝ ↦ ENNReal.ofReal (t ^ (2 * σ - 1)))

/-- Definitional unfolding of `MeasureTheory.mellinMeasure`. -/
theorem mellinMeasure_def (σ : ℝ) :
    mellinMeasure σ =
      (volume.restrict (Set.Ioi 0)).withDensity (fun t : ℝ ↦ ENNReal.ofReal (t ^ (2 * σ - 1))) := by
  rfl

/-- Evaluation of `mellinMeasure σ` on a measurable set `s ⊆ ℝ` as the Lebesgue integral of
`t ^ (2 * σ - 1)` over `s ∩ (0, ∞)`. -/
theorem mellinMeasure_apply (σ : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    mellinMeasure σ s = ∫⁻ t in s ∩ Set.Ioi 0, ENNReal.ofReal (t ^ (2 * σ - 1)) := by
  rw [mellinMeasure_def, withDensity_apply _ hs, Measure.restrict_restrict hs]

/-- The nonpositive half-line `(-∞, 0]` has zero `mellinMeasure σ` mass. -/
@[simp]
theorem mellinMeasure_Iic_zero (σ : ℝ) : mellinMeasure σ (Set.Iic 0) = 0 := by
  rw [mellinMeasure_apply σ measurableSet_Iic,
    show Set.Iic (0 : ℝ) ∩ Set.Ioi 0 = ∅ from
      Set.eq_empty_of_forall_notMem fun _ ht ↦ not_lt_of_ge ht.1 ht.2,
    Measure.restrict_empty, lintegral_zero_measure]

/-- The negative open half-line `(-∞, 0)` has zero `mellinMeasure σ` mass. -/
@[simp]
theorem mellinMeasure_Iio_zero (σ : ℝ) : mellinMeasure σ (Set.Iio 0) = 0 := by
  rw [mellinMeasure_apply σ measurableSet_Iio,
    show Set.Iio (0 : ℝ) ∩ Set.Ioi 0 = ∅ from
      Set.eq_empty_of_forall_notMem fun _ ht ↦ not_lt_of_gt ht.2 ht.1,
    Measure.restrict_empty, lintegral_zero_measure]

/-- The power-weighted multiplicative measure `mellinMeasure σ` is σ-finite for every `σ : ℝ`. -/
instance instSigmaFiniteMellinMeasure (σ : ℝ) : SigmaFinite (mellinMeasure σ) := by
  rw [mellinMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)

private lemma measurable_mellinWeight (σ : ℝ) : Measurable (fun t : ℝ ↦ t ^ (2 * σ - 1)) :=
  measurable_id.pow_const (2 * σ - 1)

private lemma ae_mellinWeight_pos (σ : ℝ) :
    ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 < t ^ (2 * σ - 1) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact Real.rpow_pos_of_pos ht (2 * σ - 1)

/-- Because `t ^ (2 * σ - 1) > 0` everywhere on `(0, ∞)`, `mellinMeasure σ` and
`volume.restrict (Set.Ioi 0)` have identical almost-everywhere predicates. -/
theorem ae_mellinMeasure_iff {σ : ℝ} {p : ℝ → Prop} :
    (∀ᵐ t ∂mellinMeasure σ, p t) ↔ ∀ᵐ t ∂volume.restrict (Set.Ioi 0), p t := by
  rw [mellinMeasure_def, ae_withDensity_iff (measurable_mellinWeight σ).ennreal_ofReal]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono fun _ ht _ ↦ ht⟩
  filter_upwards [h, ae_mellinWeight_pos σ] with _ ht hpos
  exact ht (ENNReal.ofReal_pos.2 hpos).ne'

/-- Normalized vertical-line Borel measure $\nu_{\mathrm{M}} = (2\pi)^{-1}\,dy$ on `ℝ`. -/
noncomputable def mellinVerticalMeasure : Measure ℝ :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ • (volume : Measure ℝ)

/-- Definitional unfolding of `MeasureTheory.mellinVerticalMeasure`. -/
theorem mellinVerticalMeasure_def :
    mellinVerticalMeasure = ENNReal.ofReal (2 * Real.pi)⁻¹ • (volume : Measure ℝ) := by rfl

/-- Evaluation of `MeasureTheory.mellinVerticalMeasure` on any subset `s ⊆ ℝ`. -/
@[simp, grind =]
theorem mellinVerticalMeasure_apply (s : Set ℝ) :
    mellinVerticalMeasure s = ENNReal.ofReal (2 * Real.pi)⁻¹ * volume s := by
  rw [mellinVerticalMeasure_def, smul_apply, smul_eq_mul]

/-- The normalized vertical-line measure `mellinVerticalMeasure` is σ-finite. -/
instance instSigmaFiniteMellinVerticalMeasure : SigmaFinite mellinVerticalMeasure := by
  rw [mellinVerticalMeasure_def, ← withDensity_const]
  exact SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)

private lemma ofReal_inv_two_pi_ne_zero : ENNReal.ofReal (2 * Real.pi)⁻¹ ≠ 0 :=
  (ENNReal.ofReal_pos.2 (inv_pos.2 Real.two_pi_pos)).ne'

/-- Because `(2 * π)⁻¹ > 0` , `mellinVerticalMeasure` and `volume` share the same null sets. -/
theorem ae_mellinVerticalMeasure_iff {p : ℝ → Prop} :
    (∀ᵐ y ∂mellinVerticalMeasure, p y) ↔ ∀ᵐ y ∂volume, p y := by
  rw [mellinVerticalMeasure_def, Measure.ae_ennreal_smul_measure_iff ofReal_inv_two_pi_ne_zero]

/-- Rescaling `ξ ↦ 2 * π * ξ` is measure-preserving from `(ℝ, volume)` to
`(ℝ, mellinVerticalMeasure)` . -/
theorem measurePreserving_two_pi_mul_mellinVerticalMeasure :
    MeasurePreserving (fun ξ : ℝ ↦ 2 * Real.pi * ξ) volume mellinVerticalMeasure := by
  refine ⟨measurable_const_mul _, ?_⟩
  simpa only [smul_eq_mul, Module.finrank_self, pow_one,
    abs_of_pos (inv_pos.2 Real.two_pi_pos), mellinVerticalMeasure_def] using
    Measure.map_addHaar_smul (volume : Measure ℝ) Real.two_pi_pos.ne'

/-- Dividing by `2 * π` is measure-preserving from `(ℝ, mellinVerticalMeasure)` to `(ℝ, volume)`
. -/
theorem measurePreserving_div_two_pi_mellinVerticalMeasure :
    MeasurePreserving (fun y : ℝ ↦ y / (2 * Real.pi)) mellinVerticalMeasure volume := by
  refine ⟨measurable_id.div_const _, ?_⟩
  have hfn : (fun y : ℝ ↦ y / (2 * Real.pi)) = fun y : ℝ ↦ (2 * Real.pi)⁻¹ • y := by
    ext y; simp [div_eq_inv_mul]
  rw [mellinVerticalMeasure_def, hfn, Measure.map_smul,
    Measure.map_addHaar_smul (volume : Measure ℝ) (inv_ne_zero Real.two_pi_pos.ne'),
    Module.finrank_self, pow_one, inv_inv, abs_of_pos Real.two_pi_pos, smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.2 Real.two_pi_pos.le),
    inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one, one_smul]
  exact (measurable_const_smul _).aemeasurable

private lemma measurableEmbedding_exp_neg : MeasurableEmbedding (fun u : ℝ ↦ Real.exp (-u)) :=
  (MeasurableEmbedding.subtypeVal measurableSet_Ioi).comp
    (Real.expOrderIso.toHomeomorph.measurableEmbedding.comp (Homeomorph.neg ℝ).measurableEmbedding)

private lemma measurePreserving_exp_neg_mellinMeasure_zero :
    MeasurePreserving (fun u : ℝ ↦ Real.exp (-u)) volume (mellinMeasure 0) := by
  refine ⟨(Real.continuous_exp.comp continuous_neg).measurable, ?_⟩
  let f : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (2 * (0 : ℝ) - 1))
  have hderiv : ∀ u ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) Set.univ u := fun u _ ↦ by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).hasDerivWithinAt (s := univ)
  have hinj : InjOn (fun u : ℝ ↦ Real.exp (-u)) Set.univ :=
    Real.exp_injective.injOn.comp neg_injective.injOn (mapsTo_univ _ _)
  have hcov := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul (f := f)
    MeasurableSet.univ hderiv hinj
  have himg : (fun u : ℝ ↦ Real.exp (-u)) '' Set.univ = Set.Ioi 0 := by
    ext t; refine ⟨fun ⟨u, _, hu⟩ ↦ hu ▸ Real.exp_pos (-u), fun ht ↦ ⟨-Real.log t, trivial, ?_⟩⟩
    simp [Real.exp_log ht]
  have hw : (fun u : ℝ ↦ ENNReal.ofReal |-Real.exp (-u)| * f (Real.exp (-u))) = 1 := by
    ext u; dsimp only [f, Pi.one_apply]
    rw [abs_neg, abs_of_pos (Real.exp_pos (-u)), show (2 : ℝ) * 0 - 1 = -1 by ring,
      Real.rpow_neg_one, ← ENNReal.ofReal_mul (Real.exp_pos (-u)).le,
      mul_inv_cancel₀ (Real.exp_pos (-u)).ne', ENNReal.ofReal_one]
  rwa [Measure.restrict_univ, hw, withDensity_one, himg] at hcov

private lemma measurePreserving_neg_log_mellinMeasure_zero :
    MeasurePreserving (fun t : ℝ ↦ -Real.log t) (mellinMeasure 0) volume := by
  refine ⟨Real.measurable_log.neg, ?_⟩
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ -Real.log x) (-t⁻¹) (Set.Ioi 0) t :=
    fun t ht ↦ (Real.hasDerivAt_log (ne_of_gt ht)).neg.hasDerivWithinAt
  have hcov := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul (f := 1)
    measurableSet_Ioi hderiv (neg_injective.comp_injOn Real.log_injOn_pos)
  have himg : (fun t : ℝ ↦ -Real.log t) '' Set.Ioi (0 : ℝ) = Set.univ := by
    ext u; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨Real.exp (-u), Real.exp_pos (-u), by simp⟩⟩
  have hw : (fun t : ℝ ↦ ENNReal.ofReal |-t⁻¹| * (1 : ℝ → ℝ≥0∞) (-Real.log t)) =ᵐ[
      volume.restrict (Set.Ioi (0 : ℝ))]
      fun t : ℝ ↦ ENNReal.ofReal (t ^ (2 * (0 : ℝ) - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [Pi.one_apply, mul_one, abs_neg, abs_of_pos (inv_pos.2 (ht : 0 < t)),
      show (2 : ℝ) * 0 - 1 = -1 by ring, Real.rpow_neg_one]
  rwa [withDensity_congr_ae hw, himg, Measure.restrict_univ, withDensity_one] at hcov
end Measures

/-! ### Weighted $L^2$ membership, seminorms, and squared-norm integrals -/

section WeightedL2NormedGroup
variable {F : Type*} [NormedAddCommGroup F]

/-- Rescaling relation between the `L²` seminorms under `mellinVerticalMeasure` and `volume` . -/
theorem eLpNorm_two_mellinVerticalMeasure (g : ℝ → F) :
    eLpNorm g 2 mellinVerticalMeasure =
      ENNReal.ofReal (2 * Real.pi)⁻¹ ^ (1 / 2 : ℝ) * eLpNorm g 2 volume := by
  rw [mellinVerticalMeasure_def, eLpNorm_smul_measure_of_ne_zero ofReal_inv_two_pi_ne_zero]
  simp [smul_eq_mul]

/-- Square-integrability with respect to `mellinVerticalMeasure` is equivalent to ordinary
Lebesgue square-integrability on `ℝ` . -/
theorem memLp_two_mellinVerticalMeasure_iff {g : ℝ → F} :
    MemLp g 2 mellinVerticalMeasure ↔ MemLp g 2 volume := by
  have hc0 : ENNReal.ofReal (2 * Real.pi)⁻¹ ^ (1 / 2 : ℝ) ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (inv_pos.2 Real.two_pi_pos)) ENNReal.ofReal_ne_top).ne'
  have hctop : ENNReal.ofReal (2 * Real.pi)⁻¹ ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num), memLp_iff_eLpNorm_of_ne_zero (by norm_num),
    eLpNorm_two_mellinVerticalMeasure, ENNReal.mul_lt_top_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨hctop.lt_top, h⟩⟩
  rcases h with ⟨_, hb⟩ | ha | hb
  · exact hb
  · exact absurd ha hc0
  · exact hb ▸ ENNReal.zero_lt_top

/-- The Bochner integral of `‖f t‖ ^ 2` against `mellinMeasure σ` equals the power-weighted
integral `∫ t in Set.Ioi 0, t ^ (2 * σ - 1) * ‖f t‖ ^ 2` . -/
theorem integral_norm_sq_mellinMeasure (σ : ℝ) (f : ℝ → F) :
    (∫ t : ℝ, ‖f t‖ ^ 2 ∂mellinMeasure σ) = ∫ t : ℝ in Set.Ioi 0, t ^ (2 * σ - 1) * ‖f t‖ ^ 2 := by
  rw [mellinMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (measurable_mellinWeight σ).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (le_of_lt ht) _), smul_eq_mul]

private lemma aestronglyMeasurable_mellinMeasure_iff (σ : ℝ) {f : ℝ → F} :
    AEStronglyMeasurable f (mellinMeasure σ) ↔
      AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)) := by
  refine ⟨fun h ↦ h.mono_ac ?_, fun h ↦ h.mono_ac (withDensity_absolutelyContinuous _ _)⟩
  rw [mellinMeasure_def]
  exact absolutelyContinuous_withDensity_ofReal
    (measurable_mellinWeight σ).aemeasurable (ae_mellinWeight_pos σ)
end WeightedL2NormedGroup

section WeightedL2NormedSpace
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
private lemma aestronglyMeasurable_rpow_smul_Ioi_iff (σ : ℝ) {f : ℝ → F} :
    AEStronglyMeasurable (fun t : ℝ ↦ t ^ (σ - 1 / 2) • f t) (volume.restrict (Set.Ioi 0)) ↔
      AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ (measurable_id.pow_const _).aestronglyMeasurable.smul h⟩
  refine ((measurable_id.pow_const (1 / 2 - σ)).aestronglyMeasurable.smul h).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change t ^ (1 / 2 - σ) • (t ^ (σ - 1 / 2) • f t) = f t
  rw [smul_smul, ← Real.rpow_add ht, show (1 / 2 - σ) + (σ - 1 / 2) = 0 by ring,
    Real.rpow_zero, one_smul]

/-- The `L²(mellinMeasure σ)` seminorm of `f` equals the unweighted `L²((0, ∞), dt)` seminorm of
`t ↦ t ^ (σ - 1 / 2) • f t` . -/
theorem eLpNorm_two_mellinMeasure_eq_rpow_smul (σ : ℝ) (f : ℝ → F) :
    eLpNorm f 2 (mellinMeasure σ) =
      eLpNorm (fun t : ℝ ↦ t ^ (σ - 1 / 2) • f t) 2 (volume.restrict (Set.Ioi 0)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  by_cases hf : AEStronglyMeasurable f μ
  · have hsqrt := (TauCeti.eLpNorm_sqrt_smul_eq_eLpNorm_withDensity μ
      (fun t : ℝ ↦ t ^ (2 * σ - 1)) (measurable_mellinWeight σ).aemeasurable hf).symm
    rw [← mellinMeasure_def] at hsqrt
    refine hsqrt.trans (eLpNorm_congr_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt ht),
      show (2 * σ - 1) * (1 / 2 : ℝ) = σ - 1 / 2 by ring]
  · have hf₁ := mt (aestronglyMeasurable_mellinMeasure_iff σ).1 hf
    have hf₂ := mt (aestronglyMeasurable_rpow_smul_Ioi_iff σ).1 hf
    rw [eLpNorm_of_not_aestronglyMeasurable hf₁, eLpNorm_of_not_aestronglyMeasurable hf₂]

/-- Membership `MemLp f 2 (mellinMeasure σ)` is equivalent to
`MemLp (fun t ↦ t ^ (σ - 1 / 2) • f t) 2 (volume.restrict (Set.Ioi 0))` . -/
theorem memLp_two_mellinMeasure_iff_rpow_smul {σ : ℝ} {f : ℝ → F} :
    MemLp f 2 (mellinMeasure σ) ↔
      MemLp (fun t : ℝ ↦ t ^ (σ - 1 / 2) • f t) 2 (volume.restrict (Set.Ioi 0)) := by
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num), memLp_iff_eLpNorm_of_ne_zero (by norm_num),
    eLpNorm_two_mellinMeasure_eq_rpow_smul]

/-- The `L²(mellinMeasure σ)` seminorm of `f` equals the `L²(ℝ, volume)` seminorm of its
logarithmic pullback `mellinLogPullback σ f` . -/
theorem eLpNorm_two_mellinMeasure_eq_mellinLogPullback (σ : ℝ) (f : ℝ → F) :
    eLpNorm f 2 (mellinMeasure σ) = eLpNorm (mellinLogPullback σ f) 2 volume := by
  let h : ℝ → F := fun t ↦ (t ^ σ : ℝ) • f t
  have h0 : eLpNorm f 2 (mellinMeasure σ) = eLpNorm h 2 (mellinMeasure 0) := by
    rw [eLpNorm_two_mellinMeasure_eq_rpow_smul σ f, eLpNorm_two_mellinMeasure_eq_rpow_smul 0 h]
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp only [h]
    rw [smul_smul, ← Real.rpow_add ht, show (0 : ℝ) - 1 / 2 + σ = σ - 1 / 2 by ring]
  have hcomp : h ∘ (fun u : ℝ ↦ Real.exp (-u)) = mellinLogPullback σ f := by
    ext u; dsimp only [h, Function.comp_apply]
    rw [mellinLogPullback_apply, Real.rpow_def_of_pos (Real.exp_pos (-u)), Real.log_exp,
      show -u * σ = -σ * u by ring]
  rw [h0, ← measurePreserving_exp_neg_mellinMeasure_zero.map_eq,
    measurableEmbedding_exp_neg.eLpNorm_map_measure, hcomp]

/-- Membership `MemLp f 2 (mellinMeasure σ)` is equivalent to `MemLp (mellinLogPullback σ f) 2`
with respect to Lebesgue measure on `ℝ` . -/
theorem memLp_two_mellinMeasure_iff_mellinLogPullback {σ : ℝ} {f : ℝ → F} :
    MemLp f 2 (mellinMeasure σ) ↔ MemLp (mellinLogPullback σ f) 2 volume := by
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num), memLp_iff_eLpNorm_of_ne_zero (by norm_num),
    eLpNorm_two_mellinMeasure_eq_mellinLogPullback]

/-- Pointwise rewrite of the power-weighted squared-norm integral on `(0, ∞)` into the unweighted
squared-norm integral of `t ↦ t ^ (σ - 1 / 2) • f t` . -/
theorem integral_norm_sq_rpow_smul_Ioi (σ : ℝ) (f : ℝ → F) :
    (∫ t : ℝ in Set.Ioi 0, t ^ (2 * σ - 1) * ‖f t‖ ^ 2) =
      ∫ t : ℝ in Set.Ioi 0, ‖t ^ (σ - 1 / 2) • f t‖ ^ 2 :=
  setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt ht) _), mul_pow,
      ← Real.rpow_natCast (t ^ (σ - 1 / 2)) 2, ← Real.rpow_mul (le_of_lt ht),
      show (σ - 1 / 2) * ((2 : ℕ) : ℝ) = 2 * σ - 1 by push_cast; ring]

/-- Change of variables `t = Real.exp (-u)` identifies the power-weighted squared-norm integral
on `(0, ∞)` with `∫ u : ℝ, ‖mellinLogPullback σ f u‖ ^ 2` . -/
theorem integral_norm_sq_mellinLogPullback (σ : ℝ) (f : ℝ → F) :
    (∫ t : ℝ in Set.Ioi 0, t ^ (2 * σ - 1) * ‖f t‖ ^ 2) =
      ∫ u : ℝ, ‖mellinLogPullback σ f u‖ ^ 2 := by
  rw [← integral_comp_exp (fun t : ℝ ↦ t ^ (2 * σ - 1) * ‖f t‖ ^ 2), ← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun u ↦ ?_); dsimp only
  rw [norm_mellinLogPullback, mul_pow, smul_eq_mul, Real.rpow_def_of_pos (Real.exp_pos (-u)),
    Real.log_exp, ← mul_assoc, ← Real.exp_add, ← Real.exp_natCast_mul]
  congr 2; push_cast; ring
end WeightedL2NormedSpace

/-! ### Mellin--Plancherel identity on $L^1 \cap L^2$ -/

section PlancherelInnerHelper
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
private lemma mellin_vertical_eq_fourier_pullback (f : ℝ → F) (σ y : ℝ) :
    mellin f (σ + y * I) = 𝓕 (mellinLogPullback σ f) (y / (2 * Real.pi)) := by
  rw [mellin_eq_fourier_mellinLogPullback]; simp

/-- Cauchy--Schwarz in `Lp F 2 (mellinMeasure σ)` : if `f` and `g` lie in
`MemLp · 2 (mellinMeasure σ)` , then `t ↦ (t ^ (2 * σ - 1) : ℝ) • ⟪f t, g t⟫_ℂ` is Bochner
integrable on `(0, ∞)` . -/
theorem integrableOn_rpow_smul_inner_of_memLp_mellinMeasure {σ : ℝ} {f g : ℝ → F}
    (hf : MemLp f 2 (mellinMeasure σ)) (hg : MemLp g 2 (mellinMeasure σ)) :
    IntegrableOn (fun t : ℝ ↦ (t ^ (2 * σ - 1) : ℝ) • ⟪f t, g t⟫_ℂ) (Set.Ioi 0) volume := by
  refine ((memLp_two_mellinMeasure_iff_rpow_smul.1 hf).integrable_inner (𝕜 := ℂ)
    (memLp_two_mellinMeasure_iff_rpow_smul.1 hg)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [← Complex.coe_smul (t ^ (σ - 1 / 2)) (f t), ← Complex.coe_smul (t ^ (σ - 1 / 2)) (g t),
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.rpow_add ht, show (σ - 1 / 2) + (σ - 1 / 2) = 2 * σ - 1 by ring, Complex.real_smul]
end PlancherelInnerHelper

section PlancherelL1L2
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- If `f` is Mellin convergent at `σ` and belongs to `MemLp · 2 (mellinMeasure σ)` , then its
vertical Mellin restriction `y ↦ mellin f (σ + y * I)` belongs to
`MemLp · 2 mellinVerticalMeasure` . -/
theorem memLp_mellin_vertical_two_mellinVerticalMeasure {σ : ℝ} {f : ℝ → F}
    (hf₁ : MellinConvergent f σ) (hf₂ : MemLp f 2 (mellinMeasure σ)) :
    MemLp (fun y : ℝ ↦ mellin f (σ + y * I)) 2 mellinVerticalMeasure :=
  (((mellinConvergent_ofReal_iff_integrable_mellinLogPullback.1 hf₁).memLp_fourier_two
    (memLp_two_mellinMeasure_iff_mellinLogPullback.1 hf₂)).comp_measurePreserving
    measurePreserving_div_two_pi_mellinVerticalMeasure).ae_eq
    (.of_forall fun y ↦ (mellin_vertical_eq_fourier_pullback f σ y).symm)

/-- If `f` is Mellin convergent at `σ` and belongs to `MemLp · 2 (mellinMeasure σ)` , then its
vertical Mellin restriction `y ↦ mellin f (σ + y * I)` is square-integrable on `ℝ` . -/
theorem memLp_mellin_vertical_two {σ : ℝ} {f : ℝ → F}
    (hf₁ : MellinConvergent f σ) (hf₂ : MemLp f 2 (mellinMeasure σ)) :
    MemLp (fun y : ℝ ↦ mellin f (σ + y * I)) 2 volume :=
  memLp_two_mellinVerticalMeasure_iff.1 (memLp_mellin_vertical_two_mellinVerticalMeasure hf₁ hf₂)

/-- For `f` and `g` in $L^1 \cap L^2$ at real abscissa `σ` , the vertical inner-product pairing
`y ↦ ⟪mellin f (σ + y * I), mellin g (σ + y * I)⟫_ℂ` is Lebesgue integrable on `ℝ` . -/
theorem integrable_inner_mellin_vertical {σ : ℝ} {f g : ℝ → F}
    (hf₁ : MellinConvergent f σ) (hf₂ : MemLp f 2 (mellinMeasure σ))
    (hg₁ : MellinConvergent g σ) (hg₂ : MemLp g 2 (mellinMeasure σ)) :
    Integrable (fun y : ℝ ↦ ⟪mellin f (σ + y * I), mellin g (σ + y * I)⟫_ℂ) volume :=
  (memLp_mellin_vertical_two hf₁ hf₂).integrable_inner (𝕜 := ℂ)
    (memLp_mellin_vertical_two hg₁ hg₂)

/-- **Polarized Mellin--Plancherel identity on $L^1 \cap L^2$ **: if `f` and `g` are Mellin
convergent at `σ` and belong to `MemLp · 2 (mellinMeasure σ)` , then
`(2 * π)⁻¹ * ∫ y, ⟪mellin f (σ + y * I), mellin g (σ + y * I)⟫_ℂ` equals
`∫ t in Set.Ioi 0, (t ^ (2 * σ - 1) : ℝ) • ⟪f t, g t⟫_ℂ` . -/
theorem mellin_plancherel_inner {σ : ℝ} {f g : ℝ → F}
    (hf₁ : MellinConvergent f σ) (hf₂ : MemLp f 2 (mellinMeasure σ))
    (hg₁ : MellinConvergent g σ) (hg₂ : MemLp g 2 (mellinMeasure σ)) :
    ((2 * Real.pi : ℂ)⁻¹ * ∫ y : ℝ, ⟪mellin f (σ + y * I), mellin g (σ + y * I)⟫_ℂ) =
      ∫ t : ℝ in Set.Ioi 0, (t ^ (2 * σ - 1) : ℝ) • ⟪f t, g t⟫_ℂ := by
  let Lf := mellinLogPullback σ f; let Lg := mellinLogPullback σ g
  have hLf₁ := mellinConvergent_ofReal_iff_integrable_mellinLogPullback.1 hf₁
  have hLf₂ := memLp_two_mellinMeasure_iff_mellinLogPullback.1 hf₂
  have hLg₁ := mellinConvergent_ofReal_iff_integrable_mellinLogPullback.1 hg₁
  have hLg₂ := memLp_two_mellinMeasure_iff_mellinLogPullback.1 hg₂
  have hfour : (∫ ξ : ℝ, ⟪𝓕 Lf ξ, 𝓕 Lg ξ⟫_ℂ) = ∫ u : ℝ, ⟪Lf u, Lg u⟫_ℂ := by
    have h1 : ⟪𝓕 (hLf₂.toLp Lf), 𝓕 (hLg₂.toLp Lg)⟫_ℂ = ∫ ξ : ℝ, ⟪𝓕 Lf ξ, 𝓕 Lg ξ⟫_ℂ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hLf₁.coeFn_fourier_toLp hLf₂, hLg₁.coeFn_fourier_toLp hLg₂] with ξ h₁ h₂
      rw [h₁, h₂]
    have h2 : ⟪hLf₂.toLp Lf, hLg₂.toLp Lg⟫_ℂ = ∫ u : ℝ, ⟪Lf u, Lg u⟫_ℂ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hLf₂.coeFn_toLp, hLg₂.coeFn_toLp] with u h₁ h₂
      rw [h₁, h₂]
    rw [← h1, ← h2, Lp.inner_fourier_eq]
  have hemb : MeasurableEmbedding (fun y : ℝ ↦ y / (2 * Real.pi)) := by
    simpa only [Homeomorph.coe_mulRight₀, div_eq_mul_inv] using
      (Homeomorph.mulRight₀ (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne')).measurableEmbedding
  have hlhs : ((2 * Real.pi : ℂ)⁻¹ * ∫ y : ℝ, ⟪mellin f (σ + y * I), mellin g (σ + y * I)⟫_ℂ) =
      ∫ ξ : ℝ, ⟪𝓕 Lf ξ, 𝓕 Lg ξ⟫_ℂ := by
    rw [← measurePreserving_div_two_pi_mellinVerticalMeasure.integral_comp hemb
      (fun ξ : ℝ ↦ ⟪𝓕 Lf ξ, 𝓕 Lg ξ⟫_ℂ), mellinVerticalMeasure_def, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.2 Real.two_pi_pos.le), Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1; refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only [Lf, Lg]
    rw [mellin_vertical_eq_fourier_pullback, mellin_vertical_eq_fourier_pullback]
  have hrhs : (∫ u : ℝ, ⟪Lf u, Lg u⟫_ℂ) =
      ∫ t : ℝ in Set.Ioi 0, (t ^ (2 * σ - 1) : ℝ) • ⟪f t, g t⟫_ℂ := by
    rw [← integral_comp_exp (fun t : ℝ ↦ (t ^ (2 * σ - 1) : ℝ) • ⟪f t, g t⟫_ℂ),
      ← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun u ↦ ?_); dsimp only [Lf, Lg]
    rw [mellinLogPullback_apply, mellinLogPullback_apply,
      ← Complex.coe_smul (Real.exp (-σ * -u)), ← Complex.coe_smul (Real.exp (-σ * -u)),
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
      neg_neg, smul_smul, Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp,
      ← Real.exp_add, ← Real.exp_add, Complex.real_smul]
    congr 3; ring
  exact hlhs.trans (hfour.trans hrhs)

/-- **Mellin--Plancherel norm identity on $L^1 \cap L^2$ **: if `f` is Mellin convergent at `σ`
and belongs to `MemLp · 2 (mellinMeasure σ)` , then
`(2 * π)⁻¹ * ∫ y, ‖mellin f (σ + y * I)‖ ^ 2 = ∫ t in Set.Ioi 0, t ^ (2 * σ - 1) * ‖f t‖ ^ 2` . -/
theorem mellin_plancherel_norm_sq {σ : ℝ} {f : ℝ → F}
    (hf₁ : MellinConvergent f σ) (hf₂ : MemLp f 2 (mellinMeasure σ)) :
    (2 * Real.pi)⁻¹ * (∫ y : ℝ, ‖mellin f (σ + y * I)‖ ^ 2) =
      ∫ t : ℝ in Set.Ioi 0, t ^ (2 * σ - 1) * ‖f t‖ ^ 2 := by
  have hinner := mellin_plancherel_inner hf₁ hf₂ hf₁ hf₂
  have hself (v : F) : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have hlhs : ((2 * Real.pi : ℂ)⁻¹ * ∫ y : ℝ, ⟪mellin f (σ + y * I), mellin f (σ + y * I)⟫_ℂ) =
      (((2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖mellin f (σ + y * I)‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hself]
    rw [integral_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
  have hrhs : (∫ t : ℝ in Set.Ioi 0, (t ^ (2 * σ - 1) : ℝ) • ⟪f t, f t⟫_ℂ) =
      ((∫ t : ℝ in Set.Ioi 0, t ^ (2 * σ - 1) * ‖f t‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hself, Complex.real_smul, ← Complex.ofReal_mul]; exact integral_complex_ofReal
  exact Complex.ofReal_injective (hlhs.symm.trans (hinner.trans hrhs))
end PlancherelL1L2

/-! ### Unitary Mellin--Plancherel isometry and uniqueness -/

section PullbackAndScaleIsometries
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
private noncomputable def mellinLogPullbackInv (σ : ℝ) (h : ℝ → F) : ℝ → F :=
  Set.indicator (Set.Ioi 0) (fun t ↦ (t ^ (-σ) : ℝ) • h (-Real.log t))

private lemma mellinLogPullback_mellinLogPullbackInv (σ : ℝ) (h : ℝ → F) :
    mellinLogPullback σ (mellinLogPullbackInv σ h) = h := by
  ext u
  rw [mellinLogPullback_apply, mellinLogPullbackInv, Set.indicator_of_mem (Real.exp_pos (-u)),
    Real.log_exp, neg_neg, smul_smul, Real.rpow_def_of_pos (Real.exp_pos (-u)), Real.log_exp,
    ← Real.exp_add, show -σ * u + -u * -σ = 0 by ring, Real.exp_zero, one_smul]

private lemma memLp_mellinLogPullback_of_Lp (σ : ℝ) (f : Lp F 2 (mellinMeasure σ)) :
    MemLp (mellinLogPullback σ f) 2 volume :=
  memLp_two_mellinMeasure_iff_mellinLogPullback.1 (Lp.memLp f)

private lemma memLp_mellinLogPullbackInv (σ : ℝ) (h : Lp F 2 (volume : Measure ℝ)) :
    MemLp (mellinLogPullbackInv σ h) 2 (mellinMeasure σ) := by
  rw [memLp_two_mellinMeasure_iff_mellinLogPullback, mellinLogPullback_mellinLogPullbackInv]
  exact Lp.memLp h

private lemma ae_mellinLogPullback_congr {σ : ℝ} {f₁ f₂ : ℝ → F}
    (hf : f₁ =ᵐ[mellinMeasure σ] f₂) :
    mellinLogPullback σ f₁ =ᵐ[volume] mellinLogPullback σ f₂ := by
  have hf0 : f₁ =ᵐ[mellinMeasure 0] f₂ := ae_mellinMeasure_iff.2 (ae_mellinMeasure_iff.1 hf)
  filter_upwards [measurePreserving_exp_neg_mellinMeasure_zero.quasiMeasurePreserving.ae_eq_comp
    hf0] with u hu
  dsimp only [Function.comp_apply] at hu
  rw [mellinLogPullback_apply, mellinLogPullback_apply, hu]

private lemma ae_mellinLogPullbackInv_congr {σ : ℝ} {h₁ h₂ : ℝ → F} (hh : h₁ =ᵐ[volume] h₂) :
    mellinLogPullbackInv σ h₁ =ᵐ[mellinMeasure σ] mellinLogPullbackInv σ h₂ := by
  have hlog := measurePreserving_neg_log_mellinMeasure_zero.quasiMeasurePreserving.ae_eq_comp hh
  refine ae_mellinMeasure_iff.2 ?_
  filter_upwards [ae_mellinMeasure_iff.1 hlog, ae_restrict_mem measurableSet_Ioi] with t ht ht0
  dsimp only [Function.comp_apply] at ht
  rw [mellinLogPullbackInv, mellinLogPullbackInv, Set.indicator_of_mem ht0,
    Set.indicator_of_mem ht0, ht]

variable (F) in
/-- Explicit $\mathbb{C}$ -linear isometric equivalence
`Lp F 2 (mellinMeasure σ) ≃ₗᵢ[ℂ] Lp F 2 (volume : Measure ℝ)` induced by `mellinLogPullback σ` ,
with inverse given on `(0, ∞)` by `t ↦ (t ^ (-σ) : ℝ) • h (-Real.log t)` . -/
noncomputable def mellinLogPullbackL2ₗᵢ (σ : ℝ) :
    Lp F 2 (mellinMeasure σ) ≃ₗᵢ[ℂ] Lp F 2 (volume : Measure ℝ) where
  toFun f := (memLp_mellinLogPullback_of_Lp σ f).toLp (mellinLogPullback σ f)
  invFun h := (memLp_mellinLogPullbackInv σ h).toLp (mellinLogPullbackInv σ h)
  map_add' f₁ f₂ := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    exact (ae_mellinLogPullback_congr (Lp.coeFn_add f₁ f₂)).trans
      (EventuallyEq.of_eq (mellinLogPullback_add σ f₁ f₂))
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    exact (ae_mellinLogPullback_congr (Lp.coeFn_smul c f)).trans
      (EventuallyEq.of_eq (mellinLogPullback_smul σ c f))
  left_inv f := by
    let g := (memLp_mellinLogPullback_of_Lp σ f).toLp (mellinLogPullback σ f)
    refine Lp.ext ((MemLp.coeFn_toLp (memLp_mellinLogPullbackInv σ g)).trans ?_)
    refine (ae_mellinLogPullbackInv_congr (MemLp.coeFn_toLp _)).trans (ae_mellinMeasure_iff.2 ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    rw [mellinLogPullbackInv, Set.indicator_of_mem ht0, mellinLogPullback_apply, neg_neg,
      Real.exp_log ht0, smul_smul, show -σ * -Real.log t = Real.log t * σ by ring,
      ← Real.rpow_def_of_pos ht0, ← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero, one_smul]
  right_inv h := by
    refine Lp.ext ((MemLp.coeFn_toLp _).trans ?_)
    exact (ae_mellinLogPullback_congr (MemLp.coeFn_toLp (memLp_mellinLogPullbackInv σ h))).trans
      (EventuallyEq.of_eq (mellinLogPullback_mellinLogPullbackInv σ h))
  norm_map' f := (Lp.norm_toLp _ (memLp_mellinLogPullback_of_Lp σ f)).trans <| by
    rw [Lp.norm_def, eLpNorm_two_mellinMeasure_eq_mellinLogPullback]

/-- Almost-everywhere evaluation of `mellinLogPullbackL2ₗᵢ F σ` on `ℝ` . -/
theorem coeFn_mellinLogPullbackL2ₗᵢ (σ : ℝ) (f : Lp F 2 (mellinMeasure σ)) :
    (mellinLogPullbackL2ₗᵢ F σ f : ℝ → F) =ᵐ[volume] mellinLogPullback σ f := by
  exact MemLp.coeFn_toLp (memLp_mellinLogPullback_of_Lp σ f)

/-- Almost-everywhere evaluation of `(mellinLogPullbackL2ₗᵢ F σ).symm` on `(0, ∞)` . -/
theorem coeFn_mellinLogPullbackL2ₗᵢ_symm_Ioi (σ : ℝ) (h : Lp F 2 (volume : Measure ℝ)) :
    ((mellinLogPullbackL2ₗᵢ F σ).symm h : ℝ → F) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun t : ℝ ↦ (t ^ (-σ) : ℝ) • h (-Real.log t) := by
  change ((memLp_mellinLogPullbackInv σ h).toLp (mellinLogPullbackInv σ h) : ℝ → F) =ᵐ[
    volume.restrict (Set.Ioi 0)] _
  filter_upwards [ae_mellinMeasure_iff.1 (MemLp.coeFn_toLp (memLp_mellinLogPullbackInv σ h)),
    ae_restrict_mem measurableSet_Ioi] with t ht ht0
  rw [ht, mellinLogPullbackInv, Set.indicator_of_mem ht0]

/-- Almost-everywhere evaluation of `(mellinLogPullbackL2ₗᵢ F σ).symm` under `mellinMeasure σ` . -/
theorem coeFn_mellinLogPullbackL2ₗᵢ_symm (σ : ℝ) (h : Lp F 2 (volume : Measure ℝ)) :
    ((mellinLogPullbackL2ₗᵢ F σ).symm h : ℝ → F) =ᵐ[mellinMeasure σ]
      fun t : ℝ ↦ (t ^ (-σ) : ℝ) • h (-Real.log t) :=
  ae_mellinMeasure_iff.2 (coeFn_mellinLogPullbackL2ₗᵢ_symm_Ioi σ h)

/-- Action of `MeasureTheory.mellinLogPullbackL2ₗᵢ` on the `Lp` equivalence class of a function
`f ∈ MemLp · 2 (mellinMeasure σ)`. -/
@[simp]
theorem mellinLogPullbackL2ₗᵢ_toLp {σ : ℝ} {f : ℝ → F} (hf : MemLp f 2 (mellinMeasure σ)) :
    mellinLogPullbackL2ₗᵢ F σ (hf.toLp f) =
      (memLp_two_mellinMeasure_iff_mellinLogPullback.1 hf).toLp (mellinLogPullback σ f) := by
  refine Lp.ext ((coeFn_mellinLogPullbackL2ₗᵢ σ (hf.toLp f)).trans ?_)
  exact (ae_mellinLogPullback_congr hf.coeFn_toLp).trans (MemLp.coeFn_toLp _).symm

variable (F) in
/-- Explicit $\mathbb{C}$-linear isometric equivalence
`Lp F 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp F 2 mellinVerticalMeasure` sending `Ψ` to
`y ↦ Ψ (y / (2 * π))`, with inverse sending `Φ` to `ξ ↦ Φ (2 * π * ξ)`. -/
noncomputable def mellinVerticalScaleL2ₗᵢ :
    Lp F 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp F 2 mellinVerticalMeasure :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ measurePreserving_div_two_pi_mellinVerticalMeasure
    measurePreserving_two_pi_mul_mellinVerticalMeasure
    (ae_of_all _ fun ξ ↦ mul_div_cancel_left₀ ξ Real.two_pi_pos.ne')

/-- Almost-everywhere evaluation of `mellinVerticalScaleL2ₗᵢ F` under `mellinVerticalMeasure`. -/
theorem coeFn_mellinVerticalScaleL2ₗᵢ_mellinVerticalMeasure (h : Lp F 2 (volume : Measure ℝ)) :
    (mellinVerticalScaleL2ₗᵢ F h : ℝ → F) =ᵐ[mellinVerticalMeasure]
      fun y : ℝ ↦ h (y / (2 * Real.pi)) := by
  exact Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ measurePreserving_div_two_pi_mellinVerticalMeasure
    measurePreserving_two_pi_mul_mellinVerticalMeasure _ h

/-- Almost-everywhere evaluation of `mellinVerticalScaleL2ₗᵢ F` under `volume`. -/
theorem coeFn_mellinVerticalScaleL2ₗᵢ (h : Lp F 2 (volume : Measure ℝ)) :
    (mellinVerticalScaleL2ₗᵢ F h : ℝ → F) =ᵐ[volume] fun y : ℝ ↦ h (y / (2 * Real.pi)) :=
  ae_mellinVerticalMeasure_iff.1 (coeFn_mellinVerticalScaleL2ₗᵢ_mellinVerticalMeasure h)

/-- Almost-everywhere evaluation of `(mellinVerticalScaleL2ₗᵢ F).symm` under `volume`. -/
theorem coeFn_mellinVerticalScaleL2ₗᵢ_symm (g : Lp F 2 mellinVerticalMeasure) :
    ((mellinVerticalScaleL2ₗᵢ F).symm g : ℝ → F) =ᵐ[volume] fun ξ : ℝ ↦ g (2 * Real.pi * ξ) := by
  exact Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ
    measurePreserving_div_two_pi_mellinVerticalMeasure
    measurePreserving_two_pi_mul_mellinVerticalMeasure _ g
end PullbackAndScaleIsometries

section MellinPlancherelIsometry
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

variable (F) in
/-- **Unitary Mellin--Plancherel $\mathbb{C}$-linear isometric equivalence** from
`Lp F 2 (mellinMeasure σ)` onto `Lp F 2 mellinVerticalMeasure`, defined as the composite of
`mellinLogPullbackL2ₗᵢ F σ`, `Lp.fourierTransformₗᵢ ℝ F`, and `mellinVerticalScaleL2ₗᵢ F`. -/
noncomputable def mellinPlancherelₗᵢ (σ : ℝ) :
    Lp F 2 (mellinMeasure σ) ≃ₗᵢ[ℂ] Lp F 2 mellinVerticalMeasure :=
  (mellinLogPullbackL2ₗᵢ F σ).trans ((Lp.fourierTransformₗᵢ ℝ F).trans (mellinVerticalScaleL2ₗᵢ F))

/-- Definitional unfolding of `MeasureTheory.mellinPlancherelₗᵢ`. -/
theorem mellinPlancherelₗᵢ_def (σ : ℝ) :
    mellinPlancherelₗᵢ F σ = (mellinLogPullbackL2ₗᵢ F σ).trans
        ((Lp.fourierTransformₗᵢ ℝ F).trans (mellinVerticalScaleL2ₗᵢ F)) := by rfl

/-- `mellinPlancherelₗᵢ` preserves `L²` norms. -/
theorem norm_mellinPlancherelₗᵢ (σ : ℝ) (f : Lp F 2 (mellinMeasure σ)) :
    ‖mellinPlancherelₗᵢ F σ f‖ = ‖f‖ := (mellinPlancherelₗᵢ F σ).norm_map f

/-- `mellinPlancherelₗᵢ` preserves `L²` inner products. -/
theorem inner_mellinPlancherelₗᵢ (σ : ℝ) (f g : Lp F 2 (mellinMeasure σ)) :
    ⟪mellinPlancherelₗᵢ F σ f, mellinPlancherelₗᵢ F σ g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (mellinPlancherelₗᵢ F σ).inner_map_map f g

/-- On $L^1 \cap L^2$ at real abscissa `σ` , `mellinPlancherelₗᵢ F σ (hf₂.toLp f)` agrees
`mellinVerticalMeasure` -almost everywhere with `y ↦ mellin f (σ + y * I)` . -/
theorem coeFn_mellinPlancherelₗᵢ_toLp_mellinVerticalMeasure {σ : ℝ} {f : ℝ → F}
    (hf₁ : MellinConvergent f σ) (hf₂ : MemLp f 2 (mellinMeasure σ)) :
    (mellinPlancherelₗᵢ F σ (hf₂.toLp f) : ℝ → F) =ᵐ[mellinVerticalMeasure]
      fun y : ℝ ↦ mellin f (σ + y * I) := by
  have hLf₁ := mellinConvergent_ofReal_iff_integrable_mellinLogPullback.1 hf₁
  have hLf₂ := memLp_two_mellinMeasure_iff_mellinLogPullback.1 hf₂
  rw [mellinPlancherelₗᵢ_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    mellinLogPullbackL2ₗᵢ_toLp]
  have hfour : (Lp.fourierTransformₗᵢ ℝ F (hLf₂.toLp (mellinLogPullback σ f)) : ℝ → F) =ᵐ[volume]
      𝓕 (mellinLogPullback σ f) :=
    hLf₁.coeFn_fourier_toLp hLf₂
  filter_upwards [coeFn_mellinVerticalScaleL2ₗᵢ_mellinVerticalMeasure
      (Lp.fourierTransformₗᵢ ℝ F (hLf₂.toLp (mellinLogPullback σ f))),
    measurePreserving_div_two_pi_mellinVerticalMeasure.quasiMeasurePreserving.ae_eq_comp hfour]
      with y hy₁ hy₂
  dsimp only [Function.comp_apply] at hy₂
  rw [hy₁, hy₂, mellin_vertical_eq_fourier_pullback]

/-- On $L^1 \cap L^2$ at real abscissa `σ` , `mellinPlancherelₗᵢ F σ (hf₂.toLp f)` agrees
Lebesgue-almost everywhere on `ℝ` with `y ↦ mellin f (σ + y * I)` . -/
theorem coeFn_mellinPlancherelₗᵢ_toLp {σ : ℝ} {f : ℝ → F}
    (hf₁ : MellinConvergent f σ) (hf₂ : MemLp f 2 (mellinMeasure σ)) :
    (mellinPlancherelₗᵢ F σ (hf₂.toLp f) : ℝ → F) =ᵐ[volume] fun y : ℝ ↦ mellin f (σ + y * I) :=
  ae_mellinVerticalMeasure_iff.1 (coeFn_mellinPlancherelₗᵢ_toLp_mellinVerticalMeasure hf₁ hf₂)

/-- On vertical lines where `G` satisfies `Complex.VerticalIntegrable G σ` and
`MemLp (fun y ↦ G (σ + y * I)) 2 mellinVerticalMeasure` , `(mellinPlancherelₗᵢ F σ).symm` agrees
almost everywhere on `(0, ∞)` with the inverse Mellin integral `mellinInv σ G` . -/
theorem coeFn_mellinPlancherelₗᵢ_symm_toLp {σ : ℝ} {G : ℂ → F}
    (hG₁ : Complex.VerticalIntegrable G σ)
    (hG₂ : MemLp (fun y : ℝ ↦ G (σ + y * I)) 2 mellinVerticalMeasure) :
    ((mellinPlancherelₗᵢ F σ).symm (hG₂.toLp fun y : ℝ ↦ G (σ + y * I)) : ℝ → F) =ᵐ[
      volume.restrict (Set.Ioi 0)] mellinInv σ G := by
  let Φ : ℝ → F := fun y ↦ G (σ + y * I)
  let Ψ : ℝ → F := fun ξ ↦ G (σ + 2 * Real.pi * ξ * I)
  have hΨ : Integrable Ψ volume := by
    simpa only [Ψ, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc] using
      hG₁.comp_mul_left' Real.two_pi_pos.ne'
  let u : Lp F 2 (volume : Measure ℝ) := (mellinVerticalScaleL2ₗᵢ F).symm (hG₂.toLp Φ)
  have huΨ : (u : ℝ → F) =ᵐ[volume] Ψ := by
    filter_upwards [coeFn_mellinVerticalScaleL2ₗᵢ_symm (hG₂.toLp Φ),
      measurePreserving_two_pi_mul_mellinVerticalMeasure.quasiMeasurePreserving.ae_eq_comp
        hG₂.coeFn_toLp] with ξ hξ₁ hξ₂
    dsimp only [Function.comp_apply, Φ] at hξ₂
    rw [hξ₁, hξ₂]; simp [Ψ, mul_assoc]
  let v : Lp F 2 (volume : Measure ℝ) := 𝓕⁻ u
  have hfinv : (v : ℝ → F) =ᵐ[volume] 𝓕⁻ Ψ := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq v
      hΨ.continuous_fourierInv.locallyIntegrable fun φ ↦ ?_
    rw [← Lp.fourierInv_toTemperedDistribution_eq]
    exact Lp.fourierInv_toTemperedDistribution_apply u hΨ huΨ φ
  have hsymm : (mellinPlancherelₗᵢ F σ).symm (hG₂.toLp Φ) =
      (mellinLogPullbackL2ₗᵢ F σ).symm v := by rw [mellinPlancherelₗᵢ_def]; rfl
  rw [hsymm]
  have hlog := ae_mellinMeasure_iff.1
    (measurePreserving_neg_log_mellinMeasure_zero.quasiMeasurePreserving.ae_eq_comp hfinv)
  filter_upwards [coeFn_mellinLogPullbackL2ₗᵢ_symm_Ioi σ v,
    hlog, ae_restrict_mem measurableSet_Ioi] with x hx₁ hx₂ hx0
  have hxpos : 0 < x := hx0
  dsimp only [Function.comp_apply] at hx₂
  rw [hx₁, hx₂, mellinInv_eq_fourierInv σ G hxpos,
    show (-σ : ℂ) = ((-σ : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hxpos.le,
    Complex.coe_smul]

/-- Under `Complex.VerticalIntegrable G σ` and square-integrability along `Re s = σ` ,
`(mellinPlancherelₗᵢ F σ).symm` agrees `mellinMeasure σ` -almost everywhere with `mellinInv σ G`
. -/
theorem coeFn_mellinPlancherelₗᵢ_symm_toLp_mellinMeasure {σ : ℝ} {G : ℂ → F}
    (hG₁ : Complex.VerticalIntegrable G σ)
    (hG₂ : MemLp (fun y : ℝ ↦ G (σ + y * I)) 2 mellinVerticalMeasure) :
    ((mellinPlancherelₗᵢ F σ).symm (hG₂.toLp fun y : ℝ ↦ G (σ + y * I)) : ℝ → F) =ᵐ[
      mellinMeasure σ] mellinInv σ G :=
  ae_mellinMeasure_iff.2 (coeFn_mellinPlancherelₗᵢ_symm_toLp hG₁ hG₂)

/-- **Uniqueness of continuous linear extensions from $L^1 \cap L^2$ **: any continuous
$\mathbb{C}$ -linear map `T : Lp F 2 (mellinMeasure σ) →L[ℂ] Lp F 2 mellinVerticalMeasure`
agreeing Lebesgue-almost everywhere on `ℝ` with `y ↦ mellin f (σ + y * I)` for all `f` satisfying
`MellinConvergent f σ` and `MemLp f 2 (mellinMeasure σ)` equals `mellinPlancherelₗᵢ F σ` . -/
theorem eq_mellinPlancherel_of_ae_eq_mellin {σ : ℝ}
    {T : Lp F 2 (mellinMeasure σ) →L[ℂ] Lp F 2 mellinVerticalMeasure}
    (hT : ∀ (f : ℝ → F), MellinConvergent f σ → ∀ (hf₂ : MemLp f 2 (mellinMeasure σ)),
      (T (hf₂.toLp f) : ℝ → F) =ᵐ[volume] fun y : ℝ ↦ mellin f (σ + y * I)) :
    T = (mellinPlancherelₗᵢ F σ).toLinearIsometry.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun g ↦ ?_
  let P := mellinLogPullbackL2ₗᵢ F σ
  suffices hcomp : ∀ u : Lp F 2 (volume : Measure ℝ),
      T (P.symm u) = mellinPlancherelₗᵢ F σ (P.symm u) by
    change T g = mellinPlancherelₗᵢ F σ g
    rw [← P.symm_apply_apply g, hcomp (P g)]
  have hdense : DenseRange (SchwartzMap.toLpCLM ℂ (E := ℝ) F 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  refine congrFun (hdense.equalizer (T.continuous.comp P.symm.continuous)
    ((mellinPlancherelₗᵢ F σ).continuous.comp P.symm.continuous) (funext fun φ : 𝓢(ℝ, F) ↦ ?_))
  let f : ℝ → F := mellinLogPullbackInv σ φ
  have hpull : mellinLogPullback σ f = (φ : ℝ → F) := mellinLogPullback_mellinLogPullbackInv σ φ
  have hf₁ : MellinConvergent f σ :=
    mellinConvergent_ofReal_iff_integrable_mellinLogPullback.2 (hpull ▸ φ.integrable (μ := volume))
  have hf₂ : MemLp f 2 (mellinMeasure σ) :=
    memLp_two_mellinMeasure_iff_mellinLogPullback.2 (hpull ▸ φ.memLp 2 (by norm_num) volume)
  have hPsym : P.symm (SchwartzMap.toLpCLM ℂ (E := ℝ) F 2 volume φ) = hf₂.toLp f := by
    apply P.injective
    rw [LinearIsometryEquiv.apply_symm_apply, SchwartzMap.toLpCLM_apply]
    exact Lp.ext <| (φ.coeFn_toLp (by norm_num) volume).trans
      ((coeFn_mellinLogPullbackL2ₗᵢ σ (hf₂.toLp f)).trans
        ((ae_mellinLogPullback_congr hf₂.coeFn_toLp).trans (EventuallyEq.of_eq hpull))).symm
  dsimp only [Function.comp_apply]; rw [hPsym]
  exact Lp.ext (ae_mellinVerticalMeasure_iff.2
    ((hT f hf₁ hf₂).trans (coeFn_mellinPlancherelₗᵢ_toLp hf₁ hf₂).symm))

/-- **Uniqueness of the unitary Mellin--Plancherel isometry**: any $\mathbb{C}$ -linear isometric
equivalence `U : Lp F 2 (mellinMeasure σ) ≃ₗᵢ[ℂ] Lp F 2 mellinVerticalMeasure` agreeing
Lebesgue-almost everywhere on `ℝ` with `y ↦ mellin f (σ + y * I)` on $L^1 \cap L^2$ equals
`mellinPlancherelₗᵢ F σ` . -/
theorem eq_mellinPlancherelₗᵢ_of_ae_eq_mellin {σ : ℝ}
    {U : Lp F 2 (mellinMeasure σ) ≃ₗᵢ[ℂ] Lp F 2 mellinVerticalMeasure}
    (hU : ∀ (f : ℝ → F), MellinConvergent f σ → ∀ (hf₂ : MemLp f 2 (mellinMeasure σ)),
      (U (hf₂.toLp f) : ℝ → F) =ᵐ[volume] fun y : ℝ ↦ mellin f (σ + y * I)) :
    U = mellinPlancherelₗᵢ F σ := by
  have heq := eq_mellinPlancherel_of_ae_eq_mellin
    (T := U.toLinearIsometry.toContinuousLinearMap) hU
  exact LinearIsometryEquiv.ext fun f ↦ congrFun (congrArg DFunLike.coe heq) f

/-- **Existence and uniqueness of the unitary Mellin--Plancherel isometry**:
`mellinPlancherelₗᵢ F σ` is the unique $\mathbb{C}$ -linear isometric equivalence from
`Lp F 2 (mellinMeasure σ)` onto `Lp F 2 mellinVerticalMeasure` agreeing almost everywhere with
`mellin` on $L^1 \cap L^2$ and whose inverse agrees almost everywhere on `(0, ∞)` with
`mellinInv σ` on vertical $L^1 \cap L^2$ . -/
theorem existsUnique_mellinPlancherelₗᵢ (σ : ℝ) :
    ∃! U : Lp F 2 (mellinMeasure σ) ≃ₗᵢ[ℂ] Lp F 2 mellinVerticalMeasure,
      (∀ (f : ℝ → F), MellinConvergent f σ → ∀ (hf₂ : MemLp f 2 (mellinMeasure σ)),
        (U (hf₂.toLp f) : ℝ → F) =ᵐ[volume] fun y : ℝ ↦ mellin f (σ + y * I)) ∧
      (∀ (G : ℂ → F), Complex.VerticalIntegrable G σ →
        ∀ (hG₂ : MemLp (fun y : ℝ ↦ G (σ + y * I)) 2 mellinVerticalMeasure),
        (U.symm (hG₂.toLp fun y : ℝ ↦ G (σ + y * I)) : ℝ → F) =ᵐ[volume.restrict (Set.Ioi 0)]
          mellinInv σ G) :=
  ⟨mellinPlancherelₗᵢ F σ,
    ⟨fun _ hf₁ hf₂ ↦ coeFn_mellinPlancherelₗᵢ_toLp hf₁ hf₂,
     fun _ hG₁ hG₂ ↦ coeFn_mellinPlancherelₗᵢ_symm_toLp hG₁ hG₂⟩,
    fun _ ⟨hU, _⟩ ↦ eq_mellinPlancherelₗᵢ_of_ae_eq_mellin hU⟩
end MellinPlancherelIsometry

/-! ### Dual-line Mellin--Parseval product formula -/

section ParsevalDuality
private noncomputable def parsevalDualAux (w : ℂ) (σ : ℝ) (g : ℝ → ℂ) : ℝ → ℂ :=
  Set.indicator (Set.Ioi 0)
    (fun t : ℝ ↦ (t : ℂ) ^ (starRingEnd ℂ w - 2 * (σ : ℂ)) * starRingEnd ℂ (g t))

private lemma conj_ofReal_cpow_pos {t : ℝ} (ht : 0 < t) (z : ℂ) :
    starRingEnd ℂ ((t : ℂ) ^ z) = (t : ℂ) ^ (starRingEnd ℂ z) := by
  have harg : (t : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg ht.le]; exact Real.pi_pos.ne
  simpa only [Complex.conj_ofReal] using (Complex.cpow_conj (t : ℂ) z harg).symm

private lemma parsevalDualAux_cpow_mul {w : ℂ} {σ y : ℝ} {g : ℝ → ℂ} {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I - 1) * parsevalDualAux w σ g t =
      starRingEnd ℂ ((t : ℂ) ^ (w - ((σ : ℂ) + (y : ℂ) * I) - 1) * g t) := by
  rw [parsevalDualAux, Set.indicator_of_mem ht, map_mul, conj_ofReal_cpow_pos ht,
    ← mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne')]
  congr 2
  rw [map_sub, map_sub, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I, map_one]
  ring

private lemma parsevalDualAux_inner_eq {w : ℂ} {σ : ℝ} {f g : ℝ → ℂ} {t : ℝ} (ht : 0 < t) :
    (t ^ (2 * σ - 1) : ℝ) • ⟪parsevalDualAux w σ g t, f t⟫_ℂ = (t : ℂ) ^ (w - 1) * f t * g t := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [parsevalDualAux, Set.indicator_of_mem ht, RCLike.inner_apply, map_mul,
    conj_ofReal_cpow_pos ht, RingHomCompTriple.comp_apply, RingHom.id_apply, map_sub, map_mul,
    map_ofNat, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply,
    Complex.real_smul, Complex.ofReal_cpow ht.le,
    show ((2 * σ - 1 : ℝ) : ℂ) = 2 * (σ : ℂ) - 1 by push_cast; rfl]
  calc
    (t : ℂ) ^ (2 * (σ : ℂ) - 1) * (f t * ((t : ℂ) ^ (w - 2 * (σ : ℂ)) * g t))
      = ((t : ℂ) ^ (2 * (σ : ℂ) - 1) * (t : ℂ) ^ (w - 2 * (σ : ℂ))) * f t * g t := by ring
    _ = (t : ℂ) ^ (w - 1) * f t * g t := by rw [← Complex.cpow_add _ _ ht0]; congr 3; ring

private lemma memLp_parsevalDualAux {w : ℂ} {σ : ℝ} {g : ℝ → ℂ}
    (hg₂ : MemLp g 2 (mellinMeasure (w.re - σ))) :
    MemLp (parsevalDualAux w σ g) 2 (mellinMeasure σ) := by
  rw [memLp_two_mellinMeasure_iff_rpow_smul]
  have hg' := memLp_two_mellinMeasure_iff_rpow_smul.1 hg₂
  have hgm := (aestronglyMeasurable_mellinMeasure_iff (w.re - σ)).1 hg₂.aestronglyMeasurable
  have hpow : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (starRingEnd ℂ w - 2 * (σ : ℂ))) (Set.Ioi 0) :=
    continuousOn_of_forall_continuousAt fun t ht ↦
      Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt ht))
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ (σ - 1 / 2) • parsevalDualAux w σ g t) (volume.restrict (Set.Ioi 0)) := by
    refine ((measurable_id.pow_const (σ - 1 / 2)).aestronglyMeasurable.smul
      ((hpow.aestronglyMeasurable measurableSet_Ioi).mul
        (Complex.continuous_conj.comp_aestronglyMeasurable hgm))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change t ^ (σ - 1 / 2) • ((t : ℂ) ^ (starRingEnd ℂ w - 2 * (σ : ℂ)) * starRingEnd ℂ (g t)) =
      t ^ (σ - 1 / 2) • parsevalDualAux w σ g t
    rw [parsevalDualAux, Set.indicator_of_mem ht]
  refine hg'.mono hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  have hexp : σ - 1 / 2 + (starRingEnd ℂ w - 2 * (σ : ℂ)).re = w.re - σ - 1 / 2 := by
    rw [Complex.sub_re, Complex.conj_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_re, zero_mul, sub_zero]
    ring
  rw [parsevalDualAux, Set.indicator_of_mem ht0, norm_smul, norm_smul, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos ht0, RingHomIsometric.norm_map,
    Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), ← mul_assoc, ← Real.rpow_add ht0, hexp]

private lemma mellinConvergent_parsevalDualAux {w : ℂ} {σ : ℝ} {g : ℝ → ℂ}
    (hg₁ : MellinConvergent g (w.re - σ)) :
    MellinConvergent (parsevalDualAux w σ g) σ := by
  have hg_w : MellinConvergent g (w - σ) :=
    MellinConvergent.of_re (by simpa only [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_sub]
      using hg₁)
  have hconj : IntegrableOn
      (fun t : ℝ ↦ starRingEnd ℂ ((t : ℂ) ^ (w - (σ : ℂ) - 1) * g t)) (Set.Ioi 0) volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hg_w
  refine hconj.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  simpa only [smul_eq_mul, Complex.ofReal_zero, zero_mul, add_zero, Complex.conjCLE_apply] using
    (parsevalDualAux_cpow_mul (w := w) (σ := σ) (y := 0) (g := g) ht).symm

private lemma mellin_parsevalDualAux {w : ℂ} {σ : ℝ} (g : ℝ → ℂ) (y : ℝ) :
    mellin (parsevalDualAux w σ g) (σ + y * I) = starRingEnd ℂ (mellin g (w - (σ + y * I))) := by
  rw [mellin, mellin, ← integral_conj]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
    simpa only [smul_eq_mul] using parsevalDualAux_cpow_mul (w := w) (σ := σ) (y := y) (g := g) ht

/-- Dual-weight Cauchy--Schwarz integrability on `(0, ∞)` : if `f ∈ MemLp · 2 (mellinMeasure σ)`
and `g ∈ MemLp · 2 (mellinMeasure (w.re - σ))` , then `t ↦ (t : ℂ) ^ (w - 1) * f t * g t` is
integrable on `(0, ∞)` . -/
theorem integrableOn_cpow_mul_of_memLp_mellinMeasure {f g : ℝ → ℂ} {w : ℂ} {σ : ℝ}
    (hf₂ : MemLp f 2 (mellinMeasure σ)) (hg₂ : MemLp g 2 (mellinMeasure (w.re - σ))) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (w - 1) * f t * g t) (Set.Ioi 0) :=
  (integrableOn_rpow_smul_inner_of_memLp_mellinMeasure (memLp_parsevalDualAux hg₂) hf₂).congr_fun
    (fun _ ht ↦ parsevalDualAux_inner_eq ht) measurableSet_Ioi

/-- Dual-line vertical integrability on `ℝ` : if `f` lies in $L^1 \cap L^2$ at abscissa `σ` and
`g` lies in $L^1 \cap L^2$ at abscissa `w.re - σ` , then
`y ↦ mellin f (σ + y * I) * mellin g (w - (σ + y * I))` is Lebesgue integrable on `ℝ` . -/
theorem integrable_mellin_mul_mellin_sub {f g : ℝ → ℂ} {w : ℂ} {σ : ℝ}
    (hf₁ : MellinConvergent f σ) (hf₂ : MemLp f 2 (mellinMeasure σ))
    (hg₁ : MellinConvergent g (w.re - σ)) (hg₂ : MemLp g 2 (mellinMeasure (w.re - σ))) :
    Integrable (fun y : ℝ ↦ mellin f (σ + y * I) * mellin g (w - (σ + y * I))) volume :=
  (integrable_inner_mellin_vertical (mellinConvergent_parsevalDualAux hg₁)
    (memLp_parsevalDualAux hg₂) hf₁ hf₂).congr (.of_forall fun y ↦ by
      dsimp only
      rw [mellin_parsevalDualAux, RCLike.inner_apply, RingHomCompTriple.comp_apply,
        RingHom.id_apply])

/-- **Dual-line Mellin--Parseval product formula**: if `f` lies in $L^1 \cap L^2$ at abscissa `σ`
and `g` lies in $L^1 \cap L^2$ at dual abscissa `w.re - σ` , then
`∫ t in Set.Ioi 0, (t : ℂ) ^ (w - 1) * f t * g t` equals
`(2 * π)⁻¹ * ∫ y, mellin f (σ + y * I) * mellin g (w - (σ + y * I))` . -/
theorem integral_cpow_mul_eq_mellin_parseval {f g : ℝ → ℂ} {w : ℂ} {σ : ℝ}
    (hf₁ : MellinConvergent f σ) (hf₂ : MemLp f 2 (mellinMeasure σ))
    (hg₁ : MellinConvergent g (w.re - σ)) (hg₂ : MemLp g 2 (mellinMeasure (w.re - σ))) :
    (∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (w - 1) * f t * g t) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ y : ℝ, mellin f (σ + y * I) * mellin g (w - (σ + y * I)) := by
  have hpl := (mellin_plancherel_inner
    (mellinConvergent_parsevalDualAux hg₁) (memLp_parsevalDualAux hg₂) hf₁ hf₂).symm
  have hlhs : (∫ t : ℝ in Set.Ioi 0,
      (t ^ (2 * σ - 1) : ℝ) • ⟪parsevalDualAux w σ g t, f t⟫_ℂ) =
      ∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (w - 1) * f t * g t :=
    setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ parsevalDualAux_inner_eq ht
  have hrhs : (∫ y : ℝ,
      ⟪mellin (parsevalDualAux w σ g) (σ + y * I), mellin f (σ + y * I)⟫_ℂ) =
      ∫ y : ℝ, mellin f (σ + y * I) * mellin g (w - (σ + y * I)) :=
    integral_congr_ae (.of_forall fun y ↦ by
      dsimp only
      rw [mellin_parsevalDualAux, RCLike.inner_apply, RingHomCompTriple.comp_apply,
        RingHom.id_apply])
  rw [← hlhs, hpl, hrhs]
end ParsevalDuality

/-! ### Non-vacuity, non-tautology, and Parseval evaluation witnesses -/

section Witnesses
private lemma mellinMeasure_one_Ioc_lt_top : mellinMeasure 1 (Set.Ioc 0 1) < ∞ := by
  rw [mellinMeasure_apply 1 measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left Set.Ioc_subset_Ioi_self]
  refine (setLIntegral_mono' measurableSet_Ioc (g := fun _ : ℝ ↦ (1 : ℝ≥0∞)) fun t ht ↦ ?_).trans_lt
    (by simp [Real.volume_Ioc])
  rw [show (2 : ℝ) * 1 - 1 = 1 by ring, Real.rpow_one, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ht.2

/-- Positive non-vacuity witness: `Set.indicator (Set.Ioc 0 1) (1 : ℝ → ℂ)` is Mellin convergent
at `σ = 1` . -/
theorem mellinConvergent_indicator_Ioc_one :
    MellinConvergent (Set.indicator (Set.Ioc (0 : ℝ) 1) (1 : ℝ → ℂ)) 1 := by
  have hint : Integrable (Set.indicator (Set.Ioc (0 : ℝ) 1) (1 : ℝ → ℂ)) volume :=
    (integrable_indicator_iff measurableSet_Ioc).2
      (integrableOn_const (hs := by simp [Real.volume_Ioc]))
  exact hint.integrableOn.congr_fun (fun _ _ ↦ by simp [sub_self, Complex.cpow_zero])
    measurableSet_Ioi

/-- Positive non-vacuity witness: `Set.indicator (Set.Ioc 0 1) (1 : ℝ → ℂ)` belongs to
`MemLp · 2 (mellinMeasure 1)` . -/
theorem memLp_two_mellinMeasure_indicator_Ioc_one :
    MemLp (Set.indicator (Set.Ioc (0 : ℝ) 1) (1 : ℝ → ℂ)) 2 (mellinMeasure 1) :=
  memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet (1 : ℂ)
    (Or.inr mellinMeasure_one_Ioc_lt_top.ne)

/-- Non-tautology witness: the constant function `1 : ℝ → ℂ` does not belong to
`MemLp · 2 (mellinMeasure 1)` . -/
theorem not_memLp_two_mellinMeasure_const_one :
    ¬ MemLp (1 : ℝ → ℂ) 2 (mellinMeasure 1) := by
  intro h
  have hres : MemLp (fun _ : ℝ ↦ (1 : ℂ)) 2 ((mellinMeasure 1).restrict (Set.Ici 1)) :=
    h.restrict (Set.Ici 1)
  rw [memLp_const_iff ENNReal.ofNat_ne_top] at hres
  have hfin : mellinMeasure 1 (Set.Ici 1) < ∞ := by
    rcases hres with h0 | hlt
    · exact absurd h0 one_ne_zero
    · simpa only [Measure.restrict_apply_univ] using hlt
  have htop : mellinMeasure 1 (Set.Ici 1) = ∞ := by
    rw [mellinMeasure_apply 1 measurableSet_Ici,
      Set.inter_eq_self_of_subset_left (Set.Ici_subset_Ioi.mpr zero_lt_one)]
    refine top_unique ((by simp [Real.volume_Ici] : ∞ = ∫⁻ _ : ℝ in Set.Ici 1, (1 : ℝ≥0∞)).trans_le
      (setLIntegral_mono' measurableSet_Ici fun t ht ↦ ?_))
    rw [show (2 : ℝ) * 1 - 1 = 1 by ring, Real.rpow_one, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ht
  exact hfin.ne htop

/-- Exact Parseval witness at `σ = 1` and `w = 2` : for `f = Set.indicator (Set.Ioc 0 1) 1` ,
`(2 * π)⁻¹ * ∫ y, mellin f (1 + y * I) * mellin f (2 - (1 + y * I)) = 1 / 2` . -/
theorem mellin_parseval_indicator_Ioc_one :
    ((2 * Real.pi : ℂ)⁻¹ *
        ∫ y : ℝ,
          mellin (Set.indicator (Set.Ioc (0 : ℝ) 1) (1 : ℝ → ℂ)) (1 + y * I) *
            mellin (Set.indicator (Set.Ioc (0 : ℝ) 1) (1 : ℝ → ℂ)) (2 - (1 + y * I))) =
      (1 / 2 : ℂ) := by
  let f : ℝ → ℂ := Set.indicator (Set.Ioc (0 : ℝ) 1) 1
  have hconv_sub : MellinConvergent f (((2 : ℂ).re : ℂ) - ((1 : ℝ) : ℂ)) := by
    rw [show ((2 : ℂ).re : ℂ) - ((1 : ℝ) : ℂ) = 1 by norm_num]
    exact mellinConvergent_indicator_Ioc_one
  have hmem_sub : MemLp f 2 (mellinMeasure ((2 : ℂ).re - 1)) := by
    rw [show (2 : ℂ).re - 1 = 1 by norm_num]
    exact memLp_two_mellinMeasure_indicator_Ioc_one
  have hparseval := (integral_cpow_mul_eq_mellin_parseval (f := f) (g := f) (w := 2) (σ := 1)
    (by simpa using mellinConvergent_indicator_Ioc_one)
    memLp_two_mellinMeasure_indicator_Ioc_one hconv_sub hmem_sub).symm
  rw [show ((1 : ℝ) : ℂ) = 1 by push_cast; rfl] at hparseval
  refine hparseval.trans ?_
  have hind : EqOn (fun t : ℝ ↦ (t : ℂ) ^ ((2 : ℂ) - 1) * f t * f t)
      (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun t : ℝ ↦ (t : ℂ))) (Set.Ioi 0) := fun t _ ↦ by
    by_cases ht1 : t ∈ Set.Ioc (0 : ℝ) 1 <;>
      simp [f, ht1, show (2 : ℂ) - 1 = 1 by ring, Complex.cpow_one]
  rw [setIntegral_congr_fun measurableSet_Ioi hind, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_self_of_subset_right Set.Ioc_subset_Ioi_self,
    integral_complex_ofReal, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  push_cast; norm_num

/-- Nonzero Parseval evaluation witness at `σ = 1` and `w = 2` . -/
theorem mellin_parseval_indicator_Ioc_one_ne_zero :
    ((2 * Real.pi : ℂ)⁻¹ *
        ∫ y : ℝ,
          mellin (Set.indicator (Set.Ioc (0 : ℝ) 1) (1 : ℝ → ℂ)) (1 + y * I) *
            mellin (Set.indicator (Set.Ioc (0 : ℝ) 1) (1 : ℝ → ℂ)) (2 - (1 + y * I))) ≠ 0 := by
  rw [mellin_parseval_indicator_Ioc_one]
  norm_num
end Witnesses
end MeasureTheory
