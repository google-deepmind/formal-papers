module

public import PaperLib.Probability.LevyProcess.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Distributions.InverseGaussian.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Integral.Gamma
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.InverseGaussian.Transforms
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Parametric Subordinators: Gamma and Inverse Gaussian Lévy Processes

Explicit parametric families of zero-drift subordinators, their Lévy measures, Laplace exponents,
and marginal laws, together with general density criteria for spectrally positive and subordinator
Lévy measures and a CDF-averaging Fubini identity:

- **General density criteria and CDF averaging**: sufficient integrability criteria for a Lebesgue
  density on `(0, ∞)` to define a spectrally positive or subordinator Lévy measure, a criterion for
  failing finite variation, and a Fubini identity expressing the average of `x ↦ μ (Iic x)` on
  `[0, r]` as a linearly weighted density integral.
- **Gamma subordinator** (`a > 0`, `b > 0`): Lévy measure `a x⁻¹ exp (-x / b) dx`, Frullani
  Laplace exponent `a log (1 + b λ)`, canonical Poisson random measure subordinator `gammaProcess`,
  explicit density form `gammaPDFReal_inv_eq`, and marginal law `gammaMeasure (a * s) b⁻¹`.
- **Inverse Gaussian subordinator** (`δ > 0`, `γ > 0`): Lévy measure
  `δ (2 π x³)⁻¹/² exp (-½ γ² x) dx`, Laplace exponent `δ (√(γ² + 2 λ) - γ)`, canonical Poisson
  random measure subordinator `inverseGaussianProcess`, explicit density form
  `inverseGaussianPDFReal_scale_eq`, and marginal law `inverseGaussianMeasure (δ s / γ) (δ² s²)`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `PaperLib.ProbabilityTheory.isSpectrallyPositiveLevyMeasure_withDensity`,
  `PaperLib.ProbabilityTheory.isSubordinatorLevyMeasure_withDensity`,
  `PaperLib.ProbabilityTheory.not_isFiniteVariationLevyMeasure_of_lintegral_Ioo_eq_top`,
  `PaperLib.ProbabilityTheory.inv_mul_intervalIntegral_measure_Iic_eq`.
- `PaperLib.ProbabilityTheory.gammaLevyDensity`, `PaperLib.ProbabilityTheory.gammaLevyMeasure`,
  `PaperLib.ProbabilityTheory.isSubordinatorLevyMeasure_gammaLevyMeasure`,
  `PaperLib.ProbabilityTheory.integral_Ioi_one_sub_exp_gammaLevyMeasure`,
  `PaperLib.ProbabilityTheory.integral_one_sub_exp_gammaLevyMeasure`,
  `PaperLib.ProbabilityTheory.gammaProcess`,
  `PaperLib.ProbabilityTheory.hasZeroDriftSubordinatorLaw_gammaProcess`,
  `PaperLib.ProbabilityTheory.isSubordinator_gammaProcess`,
  `PaperLib.ProbabilityTheory.isSpectrallyPositiveLevyProcess_gammaProcess`,
  `PaperLib.ProbabilityTheory.gammaPDFReal_inv_eq`,
  `PaperLib.ProbabilityTheory.hasLaw_gammaProcess`.
- `PaperLib.ProbabilityTheory.inverseGaussianLevyDensity`,
  `PaperLib.ProbabilityTheory.inverseGaussianLevyMeasure`,
  `PaperLib.ProbabilityTheory.isSubordinatorLevyMeasure_inverseGaussianLevyMeasure`,
  `PaperLib.ProbabilityTheory.integral_Ioi_one_sub_exp_inverseGaussianLevyMeasure`,
  `PaperLib.ProbabilityTheory.integral_one_sub_exp_inverseGaussianLevyMeasure`,
  `PaperLib.ProbabilityTheory.inverseGaussianProcess`,
  `PaperLib.ProbabilityTheory.hasZeroDriftSubordinatorLaw_inverseGaussianProcess`,
  `PaperLib.ProbabilityTheory.isSubordinator_inverseGaussianProcess`,
  `PaperLib.ProbabilityTheory.isSpectrallyPositiveLevyProcess_inverseGaussianProcess`,
  `PaperLib.ProbabilityTheory.inverseGaussianPDFReal_scale_eq`,
  `PaperLib.ProbabilityTheory.hasLaw_inverseGaussianProcess`.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace PaperLib.ProbabilityTheory

section Helpers

private theorem ext_of_laplace_nonneg {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0)
    (h : ∀ lam : ℝ, 0 ≤ lam →
      ∫ x, Real.exp (-lam * x) ∂μ = ∫ x, Real.exp (-lam * x) ∂ν) : μ = ν := by
  have hμ_ae : ∀ᵐ x ∂μ, 0 ≤ x := by
    rw [ae_iff]; exact measure_mono_null (fun x hx ↦ not_le.mp hx) hμ
  have hν_ae : ∀ᵐ x ∂ν, 0 ≤ x := by
    rw [ae_iff]; exact measure_mono_null (fun x hx ↦ not_le.mp hx) hν
  have hmap_eq : μ.map Real.toNNReal = ν.map Real.toNNReal := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun t ht ↦ ?_
    have hcont : Continuous fun x : ℝ≥0 ↦ Real.exp (-t * (x : ℝ)) :=
      Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)
    rw [integral_map continuous_real_toNNReal.measurable.aemeasurable hcont.aestronglyMeasurable,
      integral_map continuous_real_toNNReal.measurable.aemeasurable hcont.aestronglyMeasurable]
    have h1 : (fun x : ℝ ↦ Real.exp (-t * (x.toNNReal : ℝ))) =ᵐ[μ] fun x ↦ Real.exp (-t * x) :=
      hμ_ae.mono fun x hx ↦ congrArg Real.exp (by rw [Real.coe_toNNReal x hx])
    have h2 : (fun x : ℝ ↦ Real.exp (-t * (x.toNNReal : ℝ))) =ᵐ[ν] fun x ↦ Real.exp (-t * x) :=
      hν_ae.mono fun x hx ↦ congrArg Real.exp (by rw [Real.coe_toNNReal x hx])
    rw [integral_congr_ae h1, integral_congr_ae h2]
    exact h t ht
  have hback (ρ : Measure ℝ) (hρ : ∀ᵐ x ∂ρ, 0 ≤ x) :
      (ρ.map Real.toNNReal).map ((↑) : ℝ≥0 → ℝ) = ρ := by
    rw [Measure.map_map NNReal.continuous_coe.measurable continuous_real_toNNReal.measurable]
    have hid : (((↑) : ℝ≥0 → ℝ) ∘ Real.toNNReal) =ᵐ[ρ] id :=
      hρ.mono fun x hx ↦ Real.coe_toNNReal x hx
    rw [Measure.map_congr hid, Measure.map_id]
  rw [← hback μ hμ_ae, hmap_eq, hback ν hν_ae]

/-- A measurable function `g : ℝ → ℝ` vanishing on `(-∞, 0]` with `x^2 * g x ∈ L¹(0, 1)` and
`g ∈ L¹[1, ∞)` defines a spectrally positive Lévy measure
`volume.withDensity (fun x ↦ ENNReal.ofReal (g x))` (negative values of `g` are truncated to
`0` by `ENNReal.ofReal`). -/
theorem isSpectrallyPositiveLevyMeasure_withDensity {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_zero : ∀ x ≤ 0, g x = 0)
    (hsmall : IntegrableOn (fun x : ℝ ↦ x ^ 2 * g x) (Ioo 0 1))
    (hlarge : IntegrableOn g (Ici 1)) :
    IsSpectrallyPositiveLevyMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) := by
  let Q := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
  have hQ_Iic : Q (Iic 0) = 0 := by
    rw [withDensity_apply _ measurableSet_Iic,
      setLIntegral_congr_fun measurableSet_Iic fun x hx ↦ by rw [hg_zero x hx, ENNReal.ofReal_zero],
      lintegral_zero]
  refine ⟨⟨measure_mono_null (singleton_subset_iff.mpr le_rfl) hQ_Iic, ?_⟩, hQ_Iic⟩
  have huniv : (univ : Set ℝ) = Iic 0 ∪ (Ioo 0 1 ∪ Ici 1) := by
    ext x; simp only [mem_univ, mem_union, mem_Iic, mem_Ioo, mem_Ici, true_iff]
    by_cases h0 : x ≤ 0
    · exact Or.inl h0
    · exact if h1 : x < 1 then Or.inr (Or.inl ⟨not_le.mp h0, h1⟩)
        else Or.inr (Or.inr (not_lt.mp h1))
  change ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂Q < ∞
  rw [← Measure.restrict_univ (μ := Q), huniv]
  refine ((lintegral_union_le _ _ _).trans
    (add_le_add le_rfl (lintegral_union_le _ _ _))).trans_lt ?_
  rw [Measure.restrict_eq_zero.mpr hQ_Iic, lintegral_zero_measure, zero_add]
  have h1 : ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂Q < ∞ := by
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hg_meas.ennreal_ofReal
      (by fun_prop) measurableSet_Ioo]
    refine (setLIntegral_mono_ae (by fun_prop) <|
      (ae_restrict_iff' measurableSet_Ioo).mp ?_).trans_lt hsmall.2
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x (hx : x ∈ Ioo (0 : ℝ) 1)
    have hmin : min (‖x‖ ^ 2) 1 = x ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_pos hx.1]; exact min_eq_left (by nlinarith [hx.1, hx.2])
    change ENNReal.ofReal (g x) * ENNReal.ofReal (min (‖x‖ ^ 2) 1) ≤ ‖x ^ 2 * g x‖ₑ
    rw [hmin, mul_comm, ← ENNReal.ofReal_mul (sq_nonneg x), Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have h2 : ∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂Q < ∞ := by
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hg_meas.ennreal_ofReal
      (by fun_prop) measurableSet_Ici]
    refine (setLIntegral_mono_ae (by fun_prop) <|
      (ae_restrict_iff' measurableSet_Ici).mp ?_).trans_lt hlarge.2
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : (1 : ℝ) ≤ x)
    have hmin : min (‖x‖ ^ 2) 1 = 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hx)]; exact min_eq_right (by nlinarith)
    change ENNReal.ofReal (g x) * ENNReal.ofReal (min (‖x‖ ^ 2) 1) ≤ ‖g x‖ₑ
    rw [hmin, ENNReal.ofReal_one, mul_one, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  exact ENNReal.add_lt_top.mpr ⟨h1, h2⟩

/-- A nonnegative density vanishing on `(-∞, 0]` with `x g(x) ∈ L¹(0,1)` and `g ∈ L¹[1,∞)`
defines a subordinator Lévy measure. -/
theorem isSubordinatorLevyMeasure_withDensity {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) (hg_zero : ∀ x ≤ 0, g x = 0)
    (hsmall : IntegrableOn (fun x : ℝ ↦ x * g x) (Ioo 0 1))
    (hlarge : IntegrableOn g (Ici 1)) :
    IsSubordinatorLevyMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) := by
  have hsmall2 : IntegrableOn (fun x : ℝ ↦ x ^ 2 * g x) (Ioo 0 1) := by
    refine hsmall.mono'
      ((by fun_prop : Measurable fun x : ℝ ↦ x ^ 2).mul hg_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg x) (hg_nn x))]
    exact mul_le_mul_of_nonneg_right (by nlinarith [hx.1, hx.2]) (hg_nn x)
  refine ⟨isSpectrallyPositiveLevyMeasure_withDensity hg_meas hg_zero hsmall2 hlarge, ?_⟩
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hg_meas.ennreal_ofReal
    ENNReal.measurable_ofReal measurableSet_Ioo]
  refine (setLIntegral_mono_ae (by fun_prop) <| (ae_restrict_iff' measurableSet_Ioo).mp ?_).trans_lt
    hsmall.2
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x (hx : x ∈ Ioo (0 : ℝ) 1)
  change ENNReal.ofReal (g x) * ENNReal.ofReal x ≤ ‖x * g x‖ₑ
  rw [mul_comm, ← ENNReal.ofReal_mul hx.1.le, Real.eNorm_eq_ofReal (mul_nonneg hx.1.le (hg_nn x))]

/-- A measure whose first moment on `(0, 1)` diverges is not a finite-variation Lévy measure. -/
theorem not_isFiniteVariationLevyMeasure_of_lintegral_Ioo_eq_top {Q : Measure ℝ}
    (htop : ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal x ∂Q = ∞) :
    ¬ IsFiniteVariationLevyMeasure Q := by
  intro hfv
  have hle : ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal x ∂Q ≤
      ∫⁻ x, ENNReal.ofReal (min ‖x‖ 1) ∂Q :=
    (setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_pos hx.1, min_eq_left hx.2.le]).trans_le
      (setLIntegral_le_lintegral _ _)
  rw [htop] at hle
  exact not_lt_of_ge hle hfv.2

private theorem lintegral_Ioi_one_sub_exp_mul {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-lam * x)) * g x) =
      ∫⁻ u in Ioo (0 : ℝ) lam, ∫⁻ x in Ioi (0 : ℝ),
        ENNReal.ofReal (x * g x * Real.exp (-u * x)) := by
  have hftc {x : ℝ} (hx : 0 < x) :
      ∫⁻ u in Ioo (0 : ℝ) lam, ENNReal.ofReal (x * Real.exp (-u * x)) =
        ENNReal.ofReal (1 - Real.exp (-lam * x)) := by
    have hderiv (u : ℝ) :
        HasDerivAt (fun v : ℝ ↦ -Real.exp (-v * x)) (x * Real.exp (-u * x)) u := by
      have h1 : HasDerivAt (fun v : ℝ ↦ -v * x) (-x) u := by
        simpa using ((hasDerivAt_id u).neg).mul_const x
      have h2 : HasDerivAt (fun v : ℝ ↦ -Real.exp (-v * x)) (-(Real.exp (-u * x) * -x)) u :=
        (h1.exp).neg
      convert h2 using 1; ring
    have hcont : Continuous fun u : ℝ ↦ x * Real.exp (-u * x) := by fun_prop
    have hint : ∫ u in (0 : ℝ)..lam, x * Real.exp (-u * x) = 1 - Real.exp (-lam * x) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
        (hcont.intervalIntegrable _ _)]
      simp [sub_eq_add_neg, add_comm]
    rw [← hint, intervalIntegral.integral_of_le hlam, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Ioc.mono_set Ioo_subset_Ioc_self)
        (ae_of_all _ fun _ ↦ mul_nonneg hx.le (Real.exp_nonneg _))]
  let F : ℝ → ℝ → ℝ≥0∞ := fun x u ↦ ENNReal.ofReal (x * g x * Real.exp (-u * x))
  have hpm : Measurable (uncurry F) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_fst.mul (hg_meas.comp measurable_fst)).mul
        (Real.continuous_exp.measurable.comp (measurable_snd.neg.mul measurable_fst))))
  have hswap := lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ)))
    (ν := volume.restrict (Ioo (0 : ℝ) lam)) hpm.aemeasurable
  change ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-lam * x)) * g x) =
      ∫⁻ u in Ioo (0 : ℝ) lam, ∫⁻ x in Ioi (0 : ℝ), F x u
  rw [← hswap]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hmul (u : ℝ) : F x u = ENNReal.ofReal (g x) * ENNReal.ofReal (x * Real.exp (-u * x)) := by
    dsimp only [F]; rw [← ENNReal.ofReal_mul (hg_nn x)]; congr 1; ring
  simp_rw [hmul]
  rw [lintegral_const_mul _ (by fun_prop), hftc hx, ← ENNReal.ofReal_mul (hg_nn x), mul_comm]

private theorem integral_Ioi_one_sub_exp_of_inner {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) {lam val : ℝ} (hlam : 0 ≤ lam)
    (hval_nn : 0 ≤ val)
    (houter : ∫⁻ u in Ioo (0 : ℝ) lam, ∫⁻ x in Ioi (0 : ℝ),
        ENNReal.ofReal (x * g x * Real.exp (-u * x)) = ENNReal.ofReal val) :
    ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-lam * x)) * g x = val := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun x : ℝ ↦ (1 - Real.exp (-lam * x)) * g x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hx.le]))) (hg_nn x)
  rw [integral_eq_lintegral_of_nonneg_ae hnn (by fun_prop),
    lintegral_Ioi_one_sub_exp_mul hg_meas hg_nn hlam, houter, ENNReal.toReal_ofReal hval_nn]

private theorem integral_withDensity_eq_setIntegral_Ioi {g : ℝ → ℝ}
    (hg_zero : ∀ x ≤ 0, g x = 0) (f : ℝ → ℝ) :
    ∫ x, f x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (g x)) =
      ∫ x in Ioi (0 : ℝ), f x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (g x)) := by
  have hzero : (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (Ioi (0 : ℝ))ᶜ = 0 := by
    rw [compl_Ioi, withDensity_apply _ measurableSet_Iic,
      setLIntegral_congr_fun measurableSet_Iic fun x hx ↦ by rw [hg_zero x hx, ENNReal.ofReal_zero],
      lintegral_zero]
  rw [Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hzero)]

/-- **CDF-averaging Fubini identity**: for a finite measure `μ` on `ℝ` with nonnegative measurable
Lebesgue density `f` and `μ (Iic 0) = 0`, and any `r > 0`,
`r⁻¹ * ∫ x in (0 : ℝ)..r, (μ (Iic x)).toReal = ∫ y in (0 : ℝ)..r, (1 - r⁻¹ * y) * f y`. -/
theorem inv_mul_intervalIntegral_measure_Iic_eq {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hμ0 : μ (Iic 0) = 0)
    {r : ℝ} (hr : 0 < r) :
    r⁻¹ * ∫ x in (0 : ℝ)..r, (μ (Iic x)).toReal =
      ∫ y in (0 : ℝ)..r, (1 - r⁻¹ * y) * f y := by
  have hf_int : Integrable f :=
    TauCeti.MeasureTheory.integrable_of_eq_withDensity hμ hf_meas.aemeasurable (.of_forall hf_nn)
  have hmeas_Iic : Measurable fun x : ℝ ↦ (μ (Iic x)).toReal :=
    Monotone.measurable fun _ _ hab ↦ ENNReal.toReal_mono (measure_ne_top μ _)
      (measure_mono (Iic_subset_Iic.mpr hab))
  have hint_lhs : IntegrableOn (fun x : ℝ ↦ (μ (Iic x)).toReal) (Ioo 0 r) :=
    Integrable.of_bound hmeas_Iic.aestronglyMeasurable (μ univ).toReal (ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (subset_univ _)))
  have hint_rhs : IntegrableOn (fun y : ℝ ↦ (r - y) * f y) (Ioo 0 r) := by
    refine (hf_int.integrableOn.const_mul r).mono'
      (((measurable_const.sub measurable_id).mul hf_meas).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hy.2.le) (hf_nn y))]
    exact mul_le_mul_of_nonneg_right (by linarith [hy.1]) (hf_nn y)
  have htonelli : ∫⁻ x in Ioo (0 : ℝ) r, ENNReal.ofReal (μ (Iic x)).toReal =
      ∫⁻ y in Ioo (0 : ℝ) r, ENNReal.ofReal ((r - y) * f y) := by
    have h1 : ∫⁻ x in Ioo (0 : ℝ) r, ENNReal.ofReal (μ (Iic x)).toReal =
        ∫⁻ x in Ioo (0 : ℝ) r, ∫⁻ y in Ioo (0 : ℝ) r,
          (if y < x then ENNReal.ofReal (f y) else 0) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      rw [ENNReal.ofReal_toReal (measure_ne_top μ _),
        show Iic x = Iic 0 ∪ Ioc 0 x from (Iic_union_Ioc_eq_Iic hx.1.le).symm,
        measure_union (disjoint_left.mpr fun _ (h1 : _ ≤ 0) (h2 : _ ∈ Ioc 0 x) ↦
          not_lt_of_ge h1 h2.1) measurableSet_Ioc,
        hμ0, zero_add, hμ, withDensity_apply _ measurableSet_Ioc,
        ← setLIntegral_congr Ioo_ae_eq_Ioc, ← lintegral_indicator measurableSet_Ioo,
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ Ioo (0 : ℝ) r
      · by_cases hyx : y < x <;> simp [hy, hyx, hy.1]
      · have hny : y ∉ Ioo (0 : ℝ) x := fun h ↦ hy ⟨h.1, h.2.trans hx.2⟩
        simp [hy, hny]
    have hprod_meas : Measurable fun p : ℝ × ℝ ↦
        if p.2 < p.1 then ENNReal.ofReal (f p.2) else 0 :=
      Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
        (ENNReal.measurable_ofReal.comp (hf_meas.comp measurable_snd)) measurable_const
    rw [h1, lintegral_lintegral_swap hprod_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have hset : ∫⁻ x in Ioo (0 : ℝ) r, (if y < x then ENNReal.ofReal (f y) else 0) =
        ∫⁻ x in Ioo y r, ENNReal.ofReal (f y) := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun x ↦ ?_
      by_cases hxr : x ∈ Ioo (0 : ℝ) r
      · by_cases hyx : y < x <;> simp [hxr, hyx, hxr.2]
      · have hny : x ∉ Ioo y r := fun h ↦ hxr ⟨hy.1.trans h.1, h.2⟩
        simp [hxr, hny]
    rw [hset, setLIntegral_const, Real.volume_Ioo, mul_comm,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hy.2.le)]
  have heq : ∫ x in Ioo (0 : ℝ) r, (μ (Iic x)).toReal = ∫ y in Ioo (0 : ℝ) r, (r - y) * f y := by
    refine (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
      (setIntegral_nonneg measurableSet_Ioo fun y hy ↦
        mul_nonneg (sub_nonneg.mpr hy.2.le) (hf_nn y))).mp ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint_lhs (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg),
      ofReal_integral_eq_lintegral_ofReal hint_rhs
        ((ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun y hy ↦
          mul_nonneg (sub_nonneg.mpr hy.2.le) (hf_nn y)), htonelli]
  rw [intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hr.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, heq, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
  field_simp [hr.ne']

private theorem integral_Ioi_inverseGaussianKernel {δ c lam : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (hlam : 0 ≤ lam) :
    ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-lam * x)) *
        ((δ / Real.sqrt (2 * Real.pi * x ^ 3)) * Real.exp (-(1 / 2) * c * x)) =
      δ * (Real.sqrt (c + 2 * lam) - Real.sqrt c) := by
  let g (x : ℝ) : ℝ :=
    if 0 < x then (δ / Real.sqrt (2 * Real.pi * x ^ 3)) * Real.exp (-(1 / 2) * c * x) else 0
  have hg_meas : Measurable g := Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  have hg_nn (x : ℝ) : 0 ≤ g x := by dsimp [g]; split_ifs <;> positivity
  have hinner (u : ℝ) (hu : 0 < u) :
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x * g x * Real.exp (-u * x)) =
        ENNReal.ofReal (δ / Real.sqrt (c + 2 * u)) := by
    have hrate : 0 < u + c / 2 := by positivity
    have hform (x : ℝ) (hx : 0 < x) :
        x * g x * Real.exp (-u * x) =
          (δ / Real.sqrt (2 * Real.pi)) *
            (x ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((u + c / 2) * x))) := by
      simp only [g, ite_eq_left hx]
      have hx3 : Real.sqrt (2 * Real.pi * x ^ 3) = Real.sqrt (2 * Real.pi) * (x * Real.sqrt x) := by
        rw [Real.sqrt_mul (by positivity), show x ^ 3 = x ^ 2 * x by ring,
          Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
      have hxpow : x ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt x)⁻¹ := by
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hx.le,
          ← Real.sqrt_eq_rpow]
      have hexp : Real.exp (-(1 / 2) * c * x) * Real.exp (-u * x) =
          Real.exp (-((u + c / 2) * x)) := by rw [← Real.exp_add]; congr 1; ring
      rw [hx3, hxpow]
      calc x * (δ / (Real.sqrt (2 * Real.pi) * (x * Real.sqrt x)) *
            Real.exp (-(1 / 2) * c * x)) * Real.exp (-u * x)
          = (x * (δ / (Real.sqrt (2 * Real.pi) * (x * Real.sqrt x)))) *
              (Real.exp (-(1 / 2) * c * x) * Real.exp (-u * x)) := by ring
        _ = (δ / Real.sqrt (2 * Real.pi) * (Real.sqrt x)⁻¹) *
              Real.exp (-((u + c / 2) * x)) := by
            rw [hexp]; congr 1
            field_simp [hx.ne', (Real.sqrt_pos.mpr hx).ne',
              (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
        _ = _ := by ring
    have hint : IntegrableOn (fun x : ℝ ↦ (δ / Real.sqrt (2 * Real.pi)) *
        (x ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((u + c / 2) * x)))) (Ioi 0) :=
      ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := (1 / 2 : ℝ) - 1)
          (b := u + c / 2) (by norm_num) one_pos hrate).congr_fun
        (fun x _ ↦ by simp only [Real.rpow_one, neg_mul]) measurableSet_Ioi).const_mul _
    have hval : ∫ x in Ioi (0 : ℝ), (δ / Real.sqrt (2 * Real.pi)) *
        (x ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((u + c / 2) * x))) =
        δ / Real.sqrt (c + 2 * u) := by
      rw [integral_const_mul,
        Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2) hrate,
        Real.Gamma_one_half_eq, one_div, Real.inv_rpow hrate.le, ← Real.sqrt_eq_rpow,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        show c + 2 * u = 2 * (u + c / 2) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne',
        (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
        (Real.sqrt_pos.mpr hrate).ne']
    rw [setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ congrArg ENNReal.ofReal (hform x hx),
      ← ofReal_integral_eq_lintegral_ofReal hint
        ((ae_restrict_iff' measurableSet_Ioi).mpr <| ae_of_all _ fun x hx ↦
          mul_nonneg (by positivity)
            (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_nonneg _))), hval]
  have houter : ∫⁻ u in Ioo (0 : ℝ) lam, ENNReal.ofReal (δ / Real.sqrt (c + 2 * u)) =
      ENNReal.ofReal (δ * (Real.sqrt (c + 2 * lam) - Real.sqrt c)) := by
    have hcont : ContinuousOn (fun u : ℝ ↦ δ / Real.sqrt (c + 2 * u)) (Icc 0 lam) :=
      continuousOn_const.div
        (Real.continuous_sqrt.continuousOn.comp
          (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) (mapsTo_univ _ _))
        fun u hu ↦ (Real.sqrt_pos.mpr (by linarith [hu.1])).ne'
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) lam,
        HasDerivAt (fun v : ℝ ↦ δ * Real.sqrt (c + 2 * v)) (δ / Real.sqrt (c + 2 * u)) u := by
      intro u hu; rw [uIcc_of_le hlam] at hu
      have hpos : 0 < c + 2 * u := by linarith [hu.1]
      have hlin : HasDerivAt (fun v : ℝ ↦ c + 2 * v) 2 u := by
        simpa using ((hasDerivAt_id u).const_mul 2).const_add c
      convert (hlin.sqrt hpos.ne').const_mul δ using 1
      field_simp [(Real.sqrt_pos.mpr hpos).ne']
    have hint_outer : ∫ u in (0 : ℝ)..lam, δ / Real.sqrt (c + 2 * u) =
        δ * (Real.sqrt (c + 2 * lam) - Real.sqrt c) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable_of_Icc hlam)]
      simp only [mul_zero, add_zero]; ring
    rw [← hint_outer, intervalIntegral.integral_of_le hlam, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        ((ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun _ _ ↦ by positivity)]
  have hres := integral_Ioi_one_sub_exp_of_inner hg_meas hg_nn hlam
    (mul_nonneg hδ.le (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))))
    ((setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ hinner u hu.1).trans houter)
  refine (setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_).trans hres
  exact congrArg ((1 - Real.exp (-lam * x)) * ·) (ite_eq_left hx).symm

end Helpers

section GammaSubordinator

/-- Lévy density `(a / x) exp (-(x / b))` on `a > 0, b > 0, x > 0` (zero elsewhere) of the gamma
subordinator with shape rate `a` and scale `b`. -/
def gammaLevyDensity (a b x : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b ∧ 0 < x then a / x * Real.exp (-(x / b)) else 0

/-- Definitional unfolding of `gammaLevyDensity`. -/
theorem gammaLevyDensity_def (a b x : ℝ) :
    gammaLevyDensity a b x =
      if 0 < a ∧ 0 < b ∧ 0 < x then a / x * Real.exp (-(x / b)) else 0 := by rfl

/-- Evaluation of `gammaLevyDensity a b x` for positive `a`, `b`, and `x`. -/
@[simp, grind =] theorem gammaLevyDensity_of_pos {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) : gammaLevyDensity a b x = a / x * Real.exp (-(x / b)) :=
  ite_eq_left ⟨ha, hb, hx⟩

/-- Vanishing of `gammaLevyDensity a b x` for `x ≤ 0`. -/
@[simp, grind =] theorem gammaLevyDensity_of_nonpos {a b x : ℝ} (hx : x ≤ 0) :
    gammaLevyDensity a b x = 0 :=
  ite_eq_right fun h ↦ not_lt_of_ge hx h.2.2

/-- Nonnegativity of `gammaLevyDensity` for all parameters and points. -/
theorem gammaLevyDensity_nonneg (a b x : ℝ) : 0 ≤ gammaLevyDensity a b x := by
  rw [gammaLevyDensity_def]; split_ifs with h
  · exact mul_nonneg (div_nonneg h.1.le h.2.2.le) (Real.exp_nonneg _)
  · exact le_rfl

/-- Measurability of `gammaLevyDensity a b`. -/
@[fun_prop] theorem measurable_gammaLevyDensity (a b : ℝ) : Measurable (gammaLevyDensity a b) := by
  by_cases hab : 0 < a ∧ 0 < b
  · have heq : gammaLevyDensity a b = fun x ↦ if 0 < x then a / x * Real.exp (-(x / b)) else 0 := by
      ext x; exact if_ctx_congr (by simp [hab]) (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [heq]; exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  · have heq : gammaLevyDensity a b = fun _ ↦ 0 := by
      ext x; exact ite_eq_right fun h ↦ hab ⟨h.1, h.2.1⟩
    rw [heq]; exact measurable_const

/-- Lévy measure `volume.withDensity (ENNReal.ofReal ∘ gammaLevyDensity a b)` of the gamma
subordinator. -/
def gammaLevyMeasure (a b : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (gammaLevyDensity a b x)

/-- Definitional unfolding of `gammaLevyMeasure`. -/
theorem gammaLevyMeasure_def (a b : ℝ) :
    gammaLevyMeasure a b = volume.withDensity fun x ↦ ENNReal.ofReal (gammaLevyDensity a b x) := by
  rfl

/-- Every gamma Lévy measure is `σ`-finite. -/
instance instSigmaFiniteGammaLevyMeasure (a b : ℝ) : SigmaFinite (gammaLevyMeasure a b) := by
  rw [gammaLevyMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top

/-- For `a > 0` and `b > 0`, `gammaLevyMeasure a b` is a subordinator Lévy measure. -/
theorem isSubordinatorLevyMeasure_gammaLevyMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsSubordinatorLevyMeasure (gammaLevyMeasure a b) := by
  rw [gammaLevyMeasure_def]
  refine isSubordinatorLevyMeasure_withDensity (measurable_gammaLevyDensity a b)
    (gammaLevyDensity_nonneg a b) (fun _ hx ↦ gammaLevyDensity_of_nonpos hx) ?_ ?_
  · refine Integrable.of_bound
      ((measurable_id.mul (measurable_gammaLevyDensity a b)).aestronglyMeasurable) a ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [gammaLevyDensity_of_pos ha hb hx.1,
      Real.norm_of_nonneg (mul_nonneg hx.1.le (mul_nonneg (div_nonneg ha.le hx.1.le)
        (Real.exp_nonneg _))),
      show x * (a / x * Real.exp (-(x / b))) = a * Real.exp (-(x / b)) by field_simp [hx.1.ne']]
    exact mul_le_of_le_one_right ha.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hx.1.le hb.le)))
  · have hexp' : IntegrableOn (fun x : ℝ ↦ a * Real.exp (-(x / b))) (Ici 1) := by
      have h0 : IntegrableOn (fun x : ℝ ↦ a * Real.exp (-b⁻¹ * x)) (Ici 1) :=
        ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
          (integrableOn_exp_mul_Ioi (by linarith [inv_pos.mpr hb]) 1)).const_mul a
      exact h0.congr_fun (fun x _ ↦ by ring_nf) measurableSet_Ici
    refine hexp'.mono' (measurable_gammaLevyDensity a b).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    have hx1 : (1 : ℝ) ≤ x := hx
    rw [gammaLevyDensity_of_pos ha hb (zero_lt_one.trans_le hx1),
      Real.norm_of_nonneg (mul_nonneg (div_nonneg ha.le (zero_le_one.trans hx1))
        (Real.exp_nonneg _))]
    exact mul_le_mul_of_nonneg_right (div_le_self ha.le hx1) (Real.exp_nonneg _)

/-- **Frullani Laplace exponent identity on `(0, ∞)`** for the gamma Lévy measure: for `a > 0`,
`b > 0`, and `lam ≥ 0`,
`∫ x > 0, (1 - exp (-lam * x)) d(gammaLevyMeasure a b) = a * log (1 + b * lam)`. -/
theorem integral_Ioi_one_sub_exp_gammaLevyMeasure {a b lam : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : 0 ≤ lam) :
    ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-lam * x)) ∂gammaLevyMeasure a b =
      a * Real.log (1 + b * lam) := by
  have hinner (u : ℝ) (hu : 0 < u) :
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x * gammaLevyDensity a b x * Real.exp (-u * x)) =
        ENNReal.ofReal (a / (u + b⁻¹)) := by
    have hrate : 0 < u + b⁻¹ := by positivity
    have hform (x : ℝ) (hx : 0 < x) :
        x * gammaLevyDensity a b x * Real.exp (-u * x) = a * Real.exp (-(u + b⁻¹) * x) := by
      rw [gammaLevyDensity_of_pos ha hb hx]
      calc x * (a / x * Real.exp (-(x / b))) * Real.exp (-u * x)
          = (x * (a / x)) * (Real.exp (-(x / b)) * Real.exp (-u * x)) := by ring
        _ = a * Real.exp (-(u + b⁻¹) * x) := by
            rw [← Real.exp_add, show -(x / b) + -u * x = -(u + b⁻¹) * x by ring]
            field_simp [hx.ne']
    have hint : IntegrableOn (fun x : ℝ ↦ a * Real.exp (-(u + b⁻¹) * x)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul a
    have hval : ∫ x in Ioi (0 : ℝ), a * Real.exp (-(u + b⁻¹) * x) = a / (u + b⁻¹) := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
      simp only [mul_zero, Real.exp_zero, neg_div]
      field_simp [hrate.ne']
    rw [setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ congrArg ENNReal.ofReal (hform x hx),
      ← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun _ ↦ mul_nonneg ha.le (Real.exp_nonneg _)), hval]
  have houter : ∫⁻ u in Ioo (0 : ℝ) lam, ENNReal.ofReal (a / (u + b⁻¹)) =
      ENNReal.ofReal (a * Real.log (1 + b * lam)) := by
    have hcont : ContinuousOn (fun u : ℝ ↦ a / (u + b⁻¹)) (Icc 0 lam) :=
      continuousOn_const.div (continuousOn_id.add continuousOn_const) fun u hu ↦
        (by linarith [hu.1, inv_pos.mpr hb] : u + b⁻¹ ≠ 0)
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) lam,
        HasDerivAt (fun v : ℝ ↦ a * Real.log (v + b⁻¹)) (a / (u + b⁻¹)) u := by
      intro u hu; rw [uIcc_of_le hlam] at hu
      have hpos : 0 < u + b⁻¹ := by linarith [hu.1, inv_pos.mpr hb]
      have h1 : HasDerivAt (fun v : ℝ ↦ v + b⁻¹) 1 u := (hasDerivAt_id u).add_const b⁻¹
      have h2 := (h1.log hpos.ne').const_mul a
      convert h2 using 1; ring
    have hint_outer : ∫ u in (0 : ℝ)..lam, a / (u + b⁻¹) = a * Real.log (1 + b * lam) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable_of_Icc hlam), zero_add, ← mul_sub,
        ← Real.log_div (by positivity) (inv_pos.mpr hb).ne']
      congr 2; field_simp [hb.ne']; ring_nf
    rw [← hint_outer, intervalIntegral.integral_of_le hlam, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        ((ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun u hu ↦ by
          have : 0 < u + b⁻¹ := by linarith [hu.1, inv_pos.mpr hb]
          positivity)]
  rw [gammaLevyMeasure_def, restrict_withDensity measurableSet_Ioi,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_gammaLevyDensity a b).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (gammaLevyDensity_nonneg a b _), smul_eq_mul,
    mul_comm (gammaLevyDensity a b _)]
  exact integral_Ioi_one_sub_exp_of_inner (measurable_gammaLevyDensity a b)
    (gammaLevyDensity_nonneg a b) hlam (mul_nonneg ha.le (Real.log_nonneg (by nlinarith)))
    ((setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ hinner u hu.1).trans houter)

/-- **Frullani Laplace exponent identity** for the gamma Lévy measure: for `a > 0`, `b > 0`, and
`lam ≥ 0`, `∫ x, (1 - exp (-(lam * x))) d(gammaLevyMeasure a b) = a * log (1 + b * lam)`. -/
theorem integral_one_sub_exp_gammaLevyMeasure {a b lam : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : 0 ≤ lam) :
    ∫ x, (1 - Real.exp (-(lam * x))) ∂gammaLevyMeasure a b = a * Real.log (1 + b * lam) := by
  simp_rw [← neg_mul]
  rw [gammaLevyMeasure_def,
    integral_withDensity_eq_setIntegral_Ioi (fun _ hx ↦ gammaLevyDensity_of_nonpos hx)]
  exact integral_Ioi_one_sub_exp_gammaLevyMeasure ha hb hlam

/-- Canonical gamma subordinator `prmSubordinator (gammaLevyMeasure a b)` on `Measure (ℝ × ℝ)`. -/
def gammaProcess (a b : ℝ) : ℝ → Measure (ℝ × ℝ) → ℝ := prmSubordinator (gammaLevyMeasure a b)

/-- Definitional unfolding of `gammaProcess`. -/
theorem gammaProcess_def (a b : ℝ) :
    gammaProcess a b = prmSubordinator (gammaLevyMeasure a b) := by rfl

/-- The gamma process has zero-drift subordinator law with Lévy measure `gammaLevyMeasure a b`. -/
theorem hasZeroDriftSubordinatorLaw_gammaProcess {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasZeroDriftSubordinatorLaw
      ((volume.restrict (Ioi (0 : ℝ))).prod (gammaLevyMeasure a b)).poissonLaw
      (gammaProcess a b) (gammaLevyMeasure a b) :=
  hasZeroDriftSubordinatorLaw_prmSubordinator (isSubordinatorLevyMeasure_gammaLevyMeasure ha hb)

/-- The gamma process is a subordinator. -/
theorem isSubordinator_gammaProcess {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsSubordinator
      ((volume.restrict (Ioi (0 : ℝ))).prod (gammaLevyMeasure a b)).poissonLaw
      (gammaProcess a b) :=
  (hasZeroDriftSubordinatorLaw_gammaProcess ha hb).1

/-- The gamma process is a spectrally positive Lévy process. -/
theorem isSpectrallyPositiveLevyProcess_gammaProcess {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsSpectrallyPositiveLevyProcess
      ((volume.restrict (Ioi (0 : ℝ))).prod (gammaLevyMeasure a b)).poissonLaw
      (gammaProcess a b) :=
  (isSubordinator_gammaProcess ha hb).isSpectrallyPositiveLevyProcess

/-- Explicit closed form of `gammaPDFReal (a * s) b⁻¹` on `(0, ∞)`. -/
theorem gammaPDFReal_inv_eq {a b s x : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (hx : 0 < x) :
    gammaPDFReal (a * s) b⁻¹ x =
      (b ^ (a * s) * Real.Gamma (a * s))⁻¹ * x ^ (a * s - 1) * Real.exp (-(x / b)) := by
  have has : 0 < a * s := mul_pos ha hs
  have hbi : 0 < b⁻¹ := inv_pos.mpr hb
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le,
    Real.inv_rpow hb.le, show b⁻¹ * x = x / b by ring, div_eq_mul_inv, mul_inv_rev,
    mul_comm (Real.Gamma (a * s))⁻¹]

/-- **Marginal law of the gamma subordinator**: at any `s > 0`, `gammaProcess a b s` has law
`gammaMeasure (a * s) b⁻¹`. -/
theorem hasLaw_gammaProcess {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    HasLaw (gammaProcess a b s) (gammaMeasure (a * s) b⁻¹)
      ((volume.restrict (Ioi (0 : ℝ))).prod (gammaLevyMeasure a b)).poissonLaw := by
  let P := ((volume.restrict (Ioi (0 : ℝ))).prod (gammaLevyMeasure a b)).poissonLaw
  have hlaw := hasZeroDriftSubordinatorLaw_gammaProcess ha hb
  have hmeas : Measurable (gammaProcess a b s) := hlaw.1.1.measurable_eval hs.le
  refine ⟨hmeas.aemeasurable, ?_⟩
  have hPγ : IsProbabilityMeasure (gammaMeasure (a * s) b⁻¹) :=
    isProbabilityMeasure_gammaMeasure (mul_pos ha hs) (inv_pos.mpr hb)
  have hPm : IsProbabilityMeasure (Measure.map (gammaProcess a b s) P) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr hlaw.1.1.isProbabilityMeasure
  refine ext_of_laplace_nonneg ?_ ?_ fun lam hlam ↦ ?_
  · rw [Measure.map_apply hmeas measurableSet_Iio]
    exact measure_mono_null (fun ω (hω : gammaProcess a b s ω < 0) ↦
      False.elim (not_lt_of_ge (hlaw.1.nonneg ω hs.le) hω)) measure_empty
  · exact measure_mono_null (fun x (hx : x < 0) ↦ not_lt.mpr hx.le)
      (ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure (a * s) b⁻¹))
  · rw [integral_map hmeas.aemeasurable (by fun_prop), hlaw.2.2 hs.le hlam,
      integral_Ioi_one_sub_exp_gammaLevyMeasure ha hb hlam]
    have hmgf := TauCeti.Probability.mgf_id_gammaMeasure (a := a * s) (r := b⁻¹)
      (mul_pos ha hs) (inv_pos.mpr hb) (t := -lam) (by linarith [inv_pos.mpr hb])
    simp only [mgf, id_eq] at hmgf
    rw [hmgf, show 1 - -lam / b⁻¹ = 1 + b * lam by field_simp [hb.ne']; ring,
      Real.rpow_def_of_pos (by nlinarith)]
    congr 1; ring

end GammaSubordinator

section InverseGaussianSubordinator

/-- Lévy density `δ / √(2 π x³) * exp (-(1 / 2) γ² x)` on `δ > 0, γ > 0, x > 0` (zero elsewhere)
of the inverse Gaussian subordinator. -/
def inverseGaussianLevyDensity (δ γ x : ℝ) : ℝ :=
  if 0 < δ ∧ 0 < γ ∧ 0 < x then
    δ / Real.sqrt (2 * Real.pi * x ^ 3) * Real.exp (-(1 / 2) * γ ^ 2 * x)
  else 0

/-- Definitional unfolding of `inverseGaussianLevyDensity`. -/
theorem inverseGaussianLevyDensity_def (δ γ x : ℝ) :
    inverseGaussianLevyDensity δ γ x =
      if 0 < δ ∧ 0 < γ ∧ 0 < x then
        δ / Real.sqrt (2 * Real.pi * x ^ 3) * Real.exp (-(1 / 2) * γ ^ 2 * x)
      else 0 := by rfl

/-- Evaluation of `inverseGaussianLevyDensity δ γ x` for positive `δ`, `γ`, and `x`. -/
@[simp, grind =] theorem inverseGaussianLevyDensity_of_pos {δ γ x : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hx : 0 < x) :
    inverseGaussianLevyDensity δ γ x =
      δ / Real.sqrt (2 * Real.pi * x ^ 3) * Real.exp (-(1 / 2) * γ ^ 2 * x) :=
  ite_eq_left ⟨hδ, hγ, hx⟩

/-- Vanishing of `inverseGaussianLevyDensity δ γ x` for `x ≤ 0`. -/
@[simp, grind =] theorem inverseGaussianLevyDensity_of_nonpos {δ γ x : ℝ} (hx : x ≤ 0) :
    inverseGaussianLevyDensity δ γ x = 0 :=
  ite_eq_right fun h ↦ not_lt_of_ge hx h.2.2

/-- Nonnegativity of `inverseGaussianLevyDensity` for all parameters and points. -/
theorem inverseGaussianLevyDensity_nonneg (δ γ x : ℝ) : 0 ≤ inverseGaussianLevyDensity δ γ x := by
  rw [inverseGaussianLevyDensity_def]; split_ifs with h
  · exact mul_nonneg (div_nonneg h.1.le (Real.sqrt_nonneg _)) (Real.exp_nonneg _)
  · exact le_rfl

/-- Measurability of `inverseGaussianLevyDensity δ γ`. -/
@[fun_prop] theorem measurable_inverseGaussianLevyDensity (δ γ : ℝ) :
    Measurable (inverseGaussianLevyDensity δ γ) := by
  by_cases hδγ : 0 < δ ∧ 0 < γ
  · have heq : inverseGaussianLevyDensity δ γ = fun x ↦
        if 0 < x then δ / Real.sqrt (2 * Real.pi * x ^ 3) * Real.exp (-(1 / 2) * γ ^ 2 * x)
        else 0 := by
      ext x; exact if_ctx_congr (by simp [hδγ]) (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [heq]; exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  · have heq : inverseGaussianLevyDensity δ γ = fun _ ↦ 0 := by
      ext x; exact ite_eq_right fun h ↦ hδγ ⟨h.1, h.2.1⟩
    rw [heq]; exact measurable_const

/-- Lévy measure `volume.withDensity (ENNReal.ofReal ∘ inverseGaussianLevyDensity δ γ)` of the
inverse Gaussian subordinator. -/
def inverseGaussianLevyMeasure (δ γ : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (inverseGaussianLevyDensity δ γ x)

/-- Definitional unfolding of `inverseGaussianLevyMeasure`. -/
theorem inverseGaussianLevyMeasure_def (δ γ : ℝ) :
    inverseGaussianLevyMeasure δ γ =
      volume.withDensity fun x ↦ ENNReal.ofReal (inverseGaussianLevyDensity δ γ x) := by rfl

/-- Every inverse Gaussian Lévy measure is `σ`-finite. -/
instance instSigmaFiniteInverseGaussianLevyMeasure (δ γ : ℝ) :
    SigmaFinite (inverseGaussianLevyMeasure δ γ) := by
  rw [inverseGaussianLevyMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top

/-- For `δ > 0` and `γ > 0`, `inverseGaussianLevyMeasure δ γ` is a subordinator Lévy measure. -/
theorem isSubordinatorLevyMeasure_inverseGaussianLevyMeasure {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    IsSubordinatorLevyMeasure (inverseGaussianLevyMeasure δ γ) := by
  rw [inverseGaussianLevyMeasure_def]
  refine isSubordinatorLevyMeasure_withDensity (measurable_inverseGaussianLevyDensity δ γ)
    (inverseGaussianLevyDensity_nonneg δ γ) (fun _ hx ↦ inverseGaussianLevyDensity_of_nonpos hx)
    ?_ ?_
  · have hpow : IntegrableOn (fun x : ℝ ↦ (δ / Real.sqrt (2 * Real.pi)) * x ^ (-(1 / 2 : ℝ)))
        (Ioo 0 1) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by norm_num)).const_mul _
    refine hpow.mono'
      ((measurable_id.mul (measurable_inverseGaussianLevyDensity δ γ)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [inverseGaussianLevyDensity_of_pos hδ hγ hx.1,
      Real.norm_of_nonneg (mul_nonneg hx.1.le (mul_nonneg (div_nonneg hδ.le (Real.sqrt_nonneg _))
        (Real.exp_nonneg _)))]
    have hx3 : Real.sqrt (2 * Real.pi * x ^ 3) = Real.sqrt (2 * Real.pi) * (x * Real.sqrt x) := by
      rw [Real.sqrt_mul (by positivity), show x ^ 3 = x ^ 2 * x by ring,
        Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.1.le]
    have hxpow : x ^ (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹ := by
      rw [Real.rpow_neg hx.1.le, ← Real.sqrt_eq_rpow]
    rw [hx3, hxpow,
      show x * (δ / (Real.sqrt (2 * Real.pi) * (x * Real.sqrt x)) *
          Real.exp (-(1 / 2) * γ ^ 2 * x)) =
          (δ / Real.sqrt (2 * Real.pi) * (Real.sqrt x)⁻¹) * Real.exp (-(1 / 2) * γ ^ 2 * x) by
        field_simp [hx.1.ne', (Real.sqrt_pos.mpr hx.1).ne',
          (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith [hx.1.le, sq_nonneg γ]))
  · have hexp : IntegrableOn
        (fun x : ℝ ↦ (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2) * γ ^ 2 * x)) (Ici 1) := by
      have h0 : IntegrableOn
          (fun x : ℝ ↦ (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(γ ^ 2 / 2) * x)) (Ici 1) :=
        ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
          (integrableOn_exp_mul_Ioi (by nlinarith [sq_pos_of_pos hγ]) 1)).const_mul _
      exact h0.congr_fun (fun x _ ↦ by ring_nf) measurableSet_Ici
    refine hexp.mono' (measurable_inverseGaussianLevyDensity δ γ).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    have hx1 : (1 : ℝ) ≤ x := hx
    rw [inverseGaussianLevyDensity_of_pos hδ hγ (zero_lt_one.trans_le hx1),
      Real.norm_of_nonneg (mul_nonneg (div_nonneg hδ.le (Real.sqrt_nonneg _)) (Real.exp_nonneg _))]
    have hsq : Real.sqrt (2 * Real.pi) ≤ Real.sqrt (2 * Real.pi * x ^ 3) :=
      Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos, one_le_pow₀ hx1 (n := 3)])
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hδ.le (Real.sqrt_pos.mpr (by positivity)) hsq) (Real.exp_nonneg _)

/-- **Laplace exponent on `(0, ∞)`** of the inverse Gaussian Lévy measure: for `δ > 0`, `γ > 0`,
and `lam ≥ 0`,
`∫ x > 0, (1 - exp (-lam * x)) d(inverseGaussianLevyMeasure δ γ) = δ * (√(γ² + 2 * lam) - γ)`. -/
theorem integral_Ioi_one_sub_exp_inverseGaussianLevyMeasure {δ γ lam : ℝ} (hδ : 0 < δ)
    (hγ : 0 < γ) (hlam : 0 ≤ lam) :
    ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-lam * x)) ∂inverseGaussianLevyMeasure δ γ =
      δ * (Real.sqrt (γ ^ 2 + 2 * lam) - γ) := by
  rw [inverseGaussianLevyMeasure_def, restrict_withDensity measurableSet_Ioi,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_inverseGaussianLevyDensity δ γ).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (inverseGaussianLevyDensity_nonneg δ γ _), smul_eq_mul,
    mul_comm (inverseGaussianLevyDensity δ γ _)]
  rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [inverseGaussianLevyDensity_of_pos hδ hγ hx],
    integral_Ioi_inverseGaussianKernel hδ (sq_pos_of_pos hγ) hlam, Real.sqrt_sq hγ.le]

/-- **Laplace exponent** of the inverse Gaussian Lévy measure: for `δ > 0`, `γ > 0`, and `lam ≥ 0`,
`∫ x, (1 - exp (-(lam * x))) d(inverseGaussianLevyMeasure δ γ) = δ * (√(γ² + 2 * lam) - γ)`. -/
theorem integral_one_sub_exp_inverseGaussianLevyMeasure {δ γ lam : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hlam : 0 ≤ lam) :
    ∫ x, (1 - Real.exp (-(lam * x))) ∂inverseGaussianLevyMeasure δ γ =
      δ * (Real.sqrt (γ ^ 2 + 2 * lam) - γ) := by
  simp_rw [← neg_mul]
  rw [inverseGaussianLevyMeasure_def,
    integral_withDensity_eq_setIntegral_Ioi (fun _ hx ↦ inverseGaussianLevyDensity_of_nonpos hx)]
  exact integral_Ioi_one_sub_exp_inverseGaussianLevyMeasure hδ hγ hlam

/-- Canonical inverse Gaussian subordinator `prmSubordinator (inverseGaussianLevyMeasure δ γ)` on
`Measure (ℝ × ℝ)`. -/
def inverseGaussianProcess (δ γ : ℝ) : ℝ → Measure (ℝ × ℝ) → ℝ :=
  prmSubordinator (inverseGaussianLevyMeasure δ γ)

/-- Definitional unfolding of `inverseGaussianProcess`. -/
theorem inverseGaussianProcess_def (δ γ : ℝ) :
    inverseGaussianProcess δ γ = prmSubordinator (inverseGaussianLevyMeasure δ γ) := by rfl

/-- The inverse Gaussian process has zero-drift subordinator law with Lévy measure
`inverseGaussianLevyMeasure δ γ`. -/
theorem hasZeroDriftSubordinatorLaw_inverseGaussianProcess {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    HasZeroDriftSubordinatorLaw
      ((volume.restrict (Ioi (0 : ℝ))).prod (inverseGaussianLevyMeasure δ γ)).poissonLaw
      (inverseGaussianProcess δ γ) (inverseGaussianLevyMeasure δ γ) :=
  hasZeroDriftSubordinatorLaw_prmSubordinator
    (isSubordinatorLevyMeasure_inverseGaussianLevyMeasure hδ hγ)

/-- The inverse Gaussian process is a subordinator. -/
theorem isSubordinator_inverseGaussianProcess {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    IsSubordinator
      ((volume.restrict (Ioi (0 : ℝ))).prod (inverseGaussianLevyMeasure δ γ)).poissonLaw
      (inverseGaussianProcess δ γ) :=
  (hasZeroDriftSubordinatorLaw_inverseGaussianProcess hδ hγ).1

/-- The inverse Gaussian process is a spectrally positive Lévy process. -/
theorem isSpectrallyPositiveLevyProcess_inverseGaussianProcess {δ γ : ℝ} (hδ : 0 < δ)
    (hγ : 0 < γ) :
    IsSpectrallyPositiveLevyProcess
      ((volume.restrict (Ioi (0 : ℝ))).prod (inverseGaussianLevyMeasure δ γ)).poissonLaw
      (inverseGaussianProcess δ γ) :=
  (isSubordinator_inverseGaussianProcess hδ hγ).isSpectrallyPositiveLevyProcess

/-- Explicit closed form of `inverseGaussianPDFReal (δ * s / γ) (δ ^ 2 * s ^ 2)` on `(0, ∞)`. -/
theorem inverseGaussianPDFReal_scale_eq {δ γ s x : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hs : 0 < s)
    (hx : 0 < x) :
    TauCeti.Probability.inverseGaussianPDFReal (δ * s / γ) (δ ^ 2 * s ^ 2) x =
      (δ * s * Real.exp (γ * δ * s) / Real.sqrt (2 * Real.pi)) * x ^ (-(3 / 2 : ℝ)) *
        Real.exp (-(1 / 2) * (δ ^ 2 * s ^ 2 * x⁻¹ + γ ^ 2 * x)) := by
  rw [TauCeti.Probability.inverseGaussianPDFReal_of_pos (by positivity) (by positivity) hx]
  have hsq : Real.sqrt (δ ^ 2 * s ^ 2 / (2 * Real.pi * x ^ 3)) =
      (δ * s / Real.sqrt (2 * Real.pi)) * x ^ (-(3 / 2 : ℝ)) := by
    have hx3 : x ^ (-(3 / 2 : ℝ)) = (Real.sqrt (x ^ 3))⁻¹ := by
      rw [show -(3 / 2 : ℝ) = -((3 : ℕ) * (1 / 2 : ℝ)) by norm_num, Real.rpow_neg hx.le,
        Real.rpow_natCast_mul hx.le, ← Real.sqrt_eq_rpow]
    rw [hx3, show δ ^ 2 * s ^ 2 = (δ * s) ^ 2 by ring, Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity)]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
      (Real.sqrt_pos.mpr (pow_pos hx 3)).ne']
  have hexp : -(δ ^ 2 * s ^ 2 * (x - δ * s / γ) ^ 2) / (2 * (δ * s / γ) ^ 2 * x) =
      γ * δ * s + -(1 / 2) * (δ ^ 2 * s ^ 2 * x⁻¹ + γ ^ 2 * x) := by
    field_simp [hδ.ne', hγ.ne', hs.ne', hx.ne']; ring
  rw [hsq, hexp, Real.exp_add]; ring

/-- **Marginal law of the inverse Gaussian subordinator**: at any `s > 0`,
`inverseGaussianProcess δ γ s` has law `inverseGaussianMeasure (δ * s / γ) (δ ^ 2 * s ^ 2)`. -/
theorem hasLaw_inverseGaussianProcess {δ γ s : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hs : 0 < s) :
    HasLaw (inverseGaussianProcess δ γ s)
      (TauCeti.Probability.inverseGaussianMeasure (δ * s / γ) (δ ^ 2 * s ^ 2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (inverseGaussianLevyMeasure δ γ)).poissonLaw := by
  let P := ((volume.restrict (Ioi (0 : ℝ))).prod (inverseGaussianLevyMeasure δ γ)).poissonLaw
  have hlaw := hasZeroDriftSubordinatorLaw_inverseGaussianProcess hδ hγ
  have hmeas : Measurable (inverseGaussianProcess δ γ s) := hlaw.1.1.measurable_eval hs.le
  refine ⟨hmeas.aemeasurable, ?_⟩
  have hμ : 0 < δ * s / γ := by positivity
  have hlam_p : 0 < δ ^ 2 * s ^ 2 := by positivity
  have hPm : IsProbabilityMeasure (Measure.map (inverseGaussianProcess δ γ s) P) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr hlaw.1.1.isProbabilityMeasure
  refine ext_of_laplace_nonneg ?_ ?_ fun lam hlam ↦ ?_
  · rw [Measure.map_apply hmeas measurableSet_Iio]
    exact measure_mono_null (fun ω (hω : inverseGaussianProcess δ γ s ω < 0) ↦
      False.elim (not_lt_of_ge (hlaw.1.nonneg ω hs.le) hω)) measure_empty
  · exact measure_mono_null Iio_subset_Iic_self
      (TauCeti.Probability.inverseGaussianMeasure_Iic_zero _ _)
  · rw [integral_map hmeas.aemeasurable (by fun_prop), hlaw.2.2 hs.le hlam,
      integral_Ioi_one_sub_exp_inverseGaussianLevyMeasure hδ hγ hlam]
    have hmgf := TauCeti.Probability.mgf_id_inverseGaussianMeasure hμ hlam_p (t := -lam)
      (by linarith [show 0 < δ ^ 2 * s ^ 2 / (2 * (δ * s / γ) ^ 2) by positivity])
    simp only [mgf, id_eq] at hmgf
    rw [hmgf]; congr 1
    have hrad : 1 - 2 * (δ * s / γ) ^ 2 * -lam / (δ ^ 2 * s ^ 2) =
        (γ ^ 2 + 2 * lam) / γ ^ 2 := by
      field_simp [hδ.ne', hγ.ne', hs.ne']; ring
    rw [hrad, Real.sqrt_div (by positivity), Real.sqrt_sq hγ.le]
    field_simp [hδ.ne', hγ.ne', hs.ne']; ring

end InverseGaussianSubordinator

end PaperLib.ProbabilityTheory
