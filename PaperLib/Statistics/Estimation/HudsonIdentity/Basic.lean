module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Hudson's Exponential-Family Identity and Canonical Family Realizations

This module formalizes **Hudson's natural exponential-family integration-by-parts identity**
(Hudson 1978), atomlessness of the canonical sufficient statistic, canonical Gaussian and Gamma
family realizations, univariate and product-measure Hudson–Stein integration by parts, and explicit
exponential counterexamples demonstrating the necessity of the Hudson weight $a(x)$.

## Main declarations

- **Structure & score identity (`PaperLib.ProbabilityTheory`)**: `HudsonExponentialFamily`,
  `HudsonExponentialFamily.support`, `HudsonExponentialFamily.density`,
  `HudsonExponentialFamily.measure`, `HudsonExponentialFamily.hasDerivAt_weight_mul_density`,
  `HudsonExponentialFamily.deriv_weight_mul_density`,
  `HudsonExponentialFamily.strictMonoOn_canonStat`,
  `HudsonExponentialFamily.measure_canonStat_eq`,
  `HudsonExponentialFamily.ae_canonStat_ne_zero` (with `_def`, `_iff`, `_apply`, measurability,
  positivity, and probability-measure API).
- **Canonical realizations (`PaperLib.ProbabilityTheory`)**: `gaussianHudsonFamily`,
  `gaussianHudsonFamily_measure`, `tendsto_weight_mul_density_gaussianHudsonFamily`,
  `gammaHudsonFamily`, `gammaHudsonFamily_measure`, `unitGammaHudsonFamily`,
  `unitGammaHudsonFamily_measure`, `gammaHudsonFamily_measure_inv`,
  `tendsto_weight_mul_density_gammaHudsonFamily`.
- **Hudson–Stein IBP & exponential counterexamples (`PaperLib.ProbabilityTheory`)**:
  `HudsonExponentialFamily.integral_sub_mul_eq_integral_weight_mul_deriv`,
  `HudsonExponentialFamily.integral_sub_mul_eq_integral_weight_mul_deriv_of_bound`,
  `HudsonExponentialFamily.integral_pi_sub_mul_eq_integral_weight_mul_fderiv`,
  `HudsonExponentialFamily.integral_pi_sub_mul_eq_integral_weight_mul_fderiv_of_bound`,
  `expMeasure_one_unweighted_ibp_exp_neg_counterexample`,
  `expMeasure_one_unweighted_ibp_sq_counterexample`.

## References

* S. B. Kologrivova, E. A. Pchelintsev, *Improved parameter estimation for a family of
  exponential distributions*, arXiv:2308.02641 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ContDiff ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

private lemma measurable_indicator_of_continuousOn {s : Set ℝ} (hs : MeasurableSet s)
    {g : ℝ → ℝ} (hg : ContinuousOn g s) : Measurable (s.indicator g) := by
  have heq : s.indicator g = Function.extend Subtype.val (fun y : s ↦ g y) (fun _ ↦ (0 : ℝ)) := by
    ext x; by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx,
        Subtype.val_injective.extend_apply (fun y : s ↦ g y) (fun _ ↦ (0 : ℝ)) ⟨x, hx⟩]
    · rw [Set.indicator_of_notMem hx, Function.extend_apply' (f := Subtype.val)
        (g := fun y : s ↦ g y) (e' := fun _ ↦ (0 : ℝ)) (b :=
          x) (by rintro ⟨y, rfl⟩; exact hx y.property)]
  rw [heq]; exact (MeasurableEmbedding.subtypeVal hs).measurable_extend
    (continuousOn_iff_continuous_domRestrict.mp hg).measurable measurable_const

/-! ### Section 1: Hudson Exponential Families, Score Identity, and Atomlessness -/

section HudsonFamily

/-- A **Hudson exponential family** on `(lower, upper) ⊆ EReal` with parameter domain `paramSet`,
weight `a(x) > 0`, canonical statistic `b(x)` (`b'(x) = a(x)⁻¹`), log-partition `ψ(θ)`, and
carrier `k(x) > 0` satisfying `(a · k)'(x) = -x · k(x)`. -/
structure HudsonExponentialFamily where
  /-- Lower endpoint of the open support interval in `EReal`. -/
  lower : EReal
  /-- Upper endpoint of the open support interval in `EReal`. -/
  upper : EReal
  /-- Nonemptiness of the support interval: `lower < upper`. -/
  lower_lt_upper : lower < upper
  /-- Natural parameter domain `Θ ⊆ ℝ`. -/
  paramSet : Set ℝ
  /-- Hudson weight function `a(x) > 0` on the support interval. -/
  weight : ℝ → ℝ
  /-- Canonical sufficient statistic `b(x)` satisfying `b'(x) = a(x)⁻¹` on the support. -/
  canonStat : ℝ → ℝ
  /-- Log-partition function `ψ(θ)` on `paramSet`. -/
  logPartition : ℝ → ℝ
  /-- Carrier density factor `k(x) > 0` on the support interval. -/
  carrier : ℝ → ℝ
  /-- Positivity of the weight `a` on the support interval. -/
  weight_pos : ∀ x : ℝ, lower < (x : EReal) ∧ (x : EReal) < upper → 0 < weight x
  /-- Continuous differentiability of `a` on the support interval. -/
  contDiffOn_weight : ContDiffOn ℝ 1 weight {x : ℝ | lower < (x : EReal) ∧ (x : EReal) < upper}
  /-- Derivative relation `b'(x) = (a(x))⁻¹` on the support interval. -/
  hasDerivAt_canonStat :
    ∀ x : ℝ, lower < (x : EReal) ∧ (x : EReal) < upper → HasDerivAt canonStat (weight x)⁻¹ x
  /-- Positivity of the carrier `k` on the support interval. -/
  carrier_pos : ∀ x : ℝ, lower < (x : EReal) ∧ (x : EReal) < upper → 0 < carrier x
  /-- Continuous differentiability of `k` on the support interval. -/
  contDiffOn_carrier :
    ContDiffOn ℝ 1 carrier {x : ℝ | lower < (x : EReal) ∧ (x : EReal) < upper}
  /-- Carrier differential equation `(a · k)'(x) = -x · k(x)` on the support interval. -/
  hasDerivAt_weight_mul_carrier : ∀ x : ℝ, lower < (x : EReal) ∧ (x : EReal) < upper →
      HasDerivAt (fun t ↦ weight t * carrier t) (-x * carrier x) x
  /-- Probability-measure normalization for every parameter `θ ∈ paramSet`. -/
  isProbabilityMeasure_density : ∀ θ ∈ paramSet, IsProbabilityMeasure
      (volume.withDensity fun x : ℝ ↦
        ENNReal.ofReal (if lower < (x : EReal) ∧ (x : EReal) < upper then
          Real.exp (θ * canonStat x - logPartition θ) * carrier x else 0))

namespace HudsonExponentialFamily

/-- The open support interval `{x : ℝ | E.lower < (x : EReal) ∧ (x : EReal) < E.upper}`. -/
@[expose] def support (E : HudsonExponentialFamily) : Set ℝ :=
  {x : ℝ | E.lower < (x : EReal) ∧ (x : EReal) < E.upper}

/-- Unfolding formula for `HudsonExponentialFamily.support`. -/
theorem support_def (E : HudsonExponentialFamily) :
    E.support = {x : ℝ | E.lower < (x : EReal) ∧ (x : EReal) < E.upper} := rfl

/-- Membership characterization for `HudsonExponentialFamily.support`. -/
@[simp, grind =] theorem mem_support_iff (E : HudsonExponentialFamily) (x : ℝ) :
    x ∈ E.support ↔ E.lower < (x : EReal) ∧ (x : EReal) < E.upper := Iff.rfl

/-- The support interval `E.support` is open in `ℝ`. -/
theorem isOpen_support (E : HudsonExponentialFamily) : IsOpen E.support :=
  (isOpen_Ioi.preimage continuous_coe_real_ereal).inter
    (isOpen_Iio.preimage continuous_coe_real_ereal)

/-- The support interval `E.support` is Borel measurable. -/
theorem measurableSet_support (E : HudsonExponentialFamily) : MeasurableSet E.support :=
  E.isOpen_support.measurableSet

/-- The support interval `E.support` is convex in `ℝ`. -/
theorem convex_support (E : HudsonExponentialFamily) : Convex ℝ E.support := by
  intro x hx y hy a b ha hb hab; rw [mem_support_iff] at hx hy ⊢; simp only [smul_eq_mul]
  have h1 : a * x + b * x = x := by linear_combination x * hab
  have h2 : a * y + b * y = y := by linear_combination y * hab
  rcases le_total x y with hxy | hyx
  · exact ⟨lt_of_lt_of_le hx.1 (EReal.coe_le_coe_iff.mpr (by nlinarith)),
      lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by nlinarith)) hy.2⟩
  · exact ⟨lt_of_lt_of_le hy.1 (EReal.coe_le_coe_iff.mpr (by nlinarith)),
      lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by nlinarith)) hx.2⟩

/-- The support interval `E.support` is nonempty. -/
theorem nonempty_support (E : HudsonExponentialFamily) : E.support.Nonempty :=
  EReal.exists_between_coe_real E.lower_lt_upper

/-- Lebesgue density `f_θ(x)` of the Hudson exponential family at parameter `θ`. -/
@[expose] def density (E : HudsonExponentialFamily) (θ x : ℝ) : ℝ :=
  by classical exact (if x ∈ E.support then
    Real.exp (θ * E.canonStat x - E.logPartition θ) * E.carrier x else 0)

/-- Unfolding formula for `HudsonExponentialFamily.density`. -/
theorem density_def (E : HudsonExponentialFamily) (θ x : ℝ) :
    E.density θ x = by classical exact (if x ∈ E.support then
      Real.exp (θ * E.canonStat x - E.logPartition θ) * E.carrier x else 0) := rfl

/-- Evaluation of `E.density θ x` inside `E.support`. -/
@[simp] theorem density_of_mem (E : HudsonExponentialFamily) (θ : ℝ) {x : ℝ}
    (hx : x ∈ E.support) :
    E.density θ x = Real.exp (θ * E.canonStat x - E.logPartition θ) * E.carrier x := by
  classical exact ite_eq_left_iff.mpr fun hnx ↦ absurd hx hnx

/-- Evaluation of `E.density θ x` outside `E.support`. -/
@[simp] theorem density_of_notMem (E : HudsonExponentialFamily) (θ : ℝ) {x : ℝ}
    (hx : x ∉ E.support) : E.density θ x = 0 := by
  classical exact ite_eq_right_iff.mpr fun hxs ↦ absurd hxs hx

/-- Strict positivity of `E.density θ x` on `E.support`. -/
theorem density_pos (E : HudsonExponentialFamily) (θ : ℝ) {x : ℝ} (hx : x ∈ E.support) :
    0 < E.density θ x := by
  rw [E.density_of_mem θ hx]; exact mul_pos (Real.exp_pos _) (E.carrier_pos x hx)

/-- Global nonnegativity of `E.density θ x`. -/
theorem density_nonneg (E : HudsonExponentialFamily) (θ x : ℝ) : 0 ≤ E.density θ x := by
  by_cases hx : x ∈ E.support
  · exact (E.density_pos θ hx).le
  · simp [hx]

/-- Borel measurability of `E.density θ`. -/
@[fun_prop] theorem measurable_density (E : HudsonExponentialFamily) (θ : ℝ) :
    Measurable (E.density θ) := by
  rw [show E.density θ = E.support.indicator
    (fun x ↦ Real.exp (θ * E.canonStat x - E.logPartition θ) * E.carrier x) from by
      ext x; by_cases hx : x ∈ E.support <;> simp [hx]]
  exact measurable_indicator_of_continuousOn E.measurableSet_support
    ((Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul fun x hx ↦
      (E.hasDerivAt_canonStat x hx).continuousAt.continuousWithinAt).sub
      continuousOn_const)).mul E.contDiffOn_carrier.continuousOn)

/-- Probability measure `P_θ` associated to a Hudson exponential family at parameter `θ`. -/
@[expose] def measure (E : HudsonExponentialFamily) (θ : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (E.density θ x)

/-- Unfolding formula for `HudsonExponentialFamily.measure`. -/
theorem measure_def (E : HudsonExponentialFamily) (θ : ℝ) :
    E.measure θ = volume.withDensity fun x ↦ ENNReal.ofReal (E.density θ x) := rfl

/-- For every `θ ∈ E.paramSet`, `E.measure θ` is a probability measure. -/
theorem isProbabilityMeasure (E : HudsonExponentialFamily) {θ : ℝ} (hθ : θ ∈ E.paramSet) :
    IsProbabilityMeasure (E.measure θ) := by
  have h_eq : (fun x : ℝ ↦ ENNReal.ofReal (E.density θ x)) = fun x : ℝ ↦
      ENNReal.ofReal (if E.lower < (x : EReal) ∧ (x : EReal) < E.upper then
        Real.exp (θ * E.canonStat x - E.logPartition θ) * E.carrier x else 0) := by
    ext x; congr 1; by_cases hx : x ∈ E.support
    · rw [E.density_of_mem θ hx, E.mem_support_iff] at *
      exact (ite_eq_left_iff.mpr fun h ↦ absurd hx h).symm
    · rw [E.density_of_notMem θ hx, E.mem_support_iff] at *
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hx).symm
  rw [E.measure_def, h_eq]; exact E.isProbabilityMeasure_density θ hθ

/-- Integrability criterion with respect to `E.measure θ`. -/
theorem integrable_iff_integrable_density_mul (E : HudsonExponentialFamily) (θ : ℝ) {g : ℝ → ℝ} :
    Integrable g (E.measure θ) ↔ Integrable (fun x ↦ E.density θ x * g x) := by
  rw [E.measure_def, integrable_withDensity_iff (E.measurable_density θ).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (ae_of_all _ fun x ↦ by
    simp [ENNReal.toReal_ofReal (E.density_nonneg θ x), mul_comm])

/-- Integration against `E.measure θ` equals Lebesgue integration weighted by `E.density θ`. -/
theorem integral_eq_integral_density_mul (E : HudsonExponentialFamily) (θ : ℝ) (g : ℝ → ℝ) :
    ∫ x, g x ∂(E.measure θ) = ∫ x, E.density θ x * g x := by
  rw [E.measure_def, integral_withDensity_eq_integral_toReal_smul
    (E.measurable_density θ).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    simp [ENNReal.toReal_ofReal (E.density_nonneg θ x)])

/-- Integration against `E.measure θ` restricts to the open support `E.support`. -/
theorem integral_eq_setIntegral_support (E : HudsonExponentialFamily) (θ : ℝ) (g : ℝ → ℝ) :
    ∫ x, g x ∂(E.measure θ) = ∫ x in E.support, E.density θ x * g x := by
  rw [E.integral_eq_integral_density_mul, ← integral_indicator E.measurableSet_support]
  congr 1 with x; by_cases hx : x ∈ E.support <;> simp [hx]

/-- Almost every point under `E.measure θ` lies in `E.support`. -/
theorem ae_mem_support (E : HudsonExponentialFamily) (θ : ℝ) :
    ∀ᵐ x ∂(E.measure θ), x ∈ E.support := by
  rw [ae_iff, E.measure_def, show {a : ℝ | a ∉ E.support} = E.supportᶜ from rfl,
    withDensity_apply _ E.measurableSet_support.compl, setLIntegral_congr_fun
    E.measurableSet_support.compl (g := fun _ ↦ (0 : ℝ≥0∞)) fun x (hx : x ∉ E.support) ↦ by
      dsimp only; rw [E.density_of_notMem θ hx, ENNReal.ofReal_zero]]
  simp

/-- **Hudson's score differential identity**: at every `x ∈ E.support`,
`(a · f_θ)'(x) = (θ - x) · f_θ(x)`. -/
theorem hasDerivAt_weight_mul_density (E : HudsonExponentialFamily) (θ : ℝ) {x : ℝ}
    (hx : x ∈ E.support) :
    HasDerivAt (fun t ↦ E.weight t * E.density θ t) ((θ - x) * E.density θ x) x := by
  have hexp : HasDerivAt (fun t ↦ Real.exp (θ * E.canonStat t - E.logPartition θ))
      (Real.exp (θ * E.canonStat x - E.logPartition θ) * (θ * (E.weight x)⁻¹)) x := by
    simpa [mul_comm] using (((E.hasDerivAt_canonStat x hx).const_mul θ).sub_const
      (E.logPartition θ)).exp
  refine ((hexp.mul (E.hasDerivAt_weight_mul_carrier x hx)).congr_deriv (by
    rw [E.density_of_mem θ hx, mul_assoc (Real.exp _), mul_assoc θ, ← mul_assoc (E.weight x)⁻¹,
      inv_mul_cancel₀ (E.weight_pos x hx).ne', one_mul]; ring)).congr_of_eventuallyEq ?_
  filter_upwards [E.isOpen_support.mem_nhds hx] with t ht
  rw [E.density_of_mem θ ht]; simp only [Pi.mul_apply]; ring

/-- Derivative form of Hudson's score differential identity on `E.support`. -/
theorem deriv_weight_mul_density (E : HudsonExponentialFamily) (θ : ℝ) {x : ℝ}
    (hx : x ∈ E.support) :
    deriv (fun t ↦ E.weight t * E.density θ t) x = (θ - x) * E.density θ x :=
  (E.hasDerivAt_weight_mul_density θ hx).deriv

/-- The canonical statistic `E.canonStat` is strictly increasing on `E.support`. -/
theorem strictMonoOn_canonStat (E : HudsonExponentialFamily) :
    StrictMonoOn E.canonStat E.support := by
  refine strictMonoOn_of_deriv_pos E.convex_support
    (fun x hx ↦ (E.hasDerivAt_canonStat x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [E.isOpen_support.interior_eq] at hx
  rw [(E.hasDerivAt_canonStat x hx).deriv]; exact inv_pos.mpr (E.weight_pos x hx)

/-- Every level set `{x | E.canonStat x = c}` is a null set under `E.measure θ`. -/
theorem measure_canonStat_eq (E : HudsonExponentialFamily) (θ c : ℝ) :
    E.measure θ {x : ℝ | E.canonStat x = c} = 0 := by
  classical
  have hsing : Set.Subsingleton {x ∈ E.support | E.canonStat x = c} := fun x hx y hy ↦
    E.strictMonoOn_canonStat.injOn hx.1 hy.1 (hx.2.trans hy.2.symm)
  refine measure_mono_null (fun (x : ℝ) (hx : E.canonStat x = c) ↦ ?_)
    (measure_union_null (ae_iff.mp (E.ae_mem_support θ)) (by
      rw [E.measure_def, withDensity_apply _ hsing.measurableSet]
      exact setLIntegral_measure_zero _ _ (hsing.measure_zero volume)))
  by_cases hxs : x ∈ E.support
  · exact Or.inr ⟨hxs, hx⟩
  · exact Or.inl hxs

/-- Almost surely under `E.measure θ`, `E.canonStat x ≠ 0`. -/
theorem ae_canonStat_ne_zero (E : HudsonExponentialFamily) (θ : ℝ) :
    ∀ᵐ x ∂(E.measure θ), E.canonStat x ≠ 0 := by
  rw [ae_iff]; simpa using E.measure_canonStat_eq θ 0

/-- Almost surely under the product measure `Measure.pi fun j ↦ E.measure (θ j)`, every coordinate
lies in `E.support`. -/
theorem ae_all_mem_support_pi (E : HudsonExponentialFamily) {ι : Type*} [Fintype ι]
    (θ : ι → ℝ) (hθ : ∀ i, θ i ∈ E.paramSet) :
    ∀ᵐ x ∂(Measure.pi fun j ↦ E.measure (θ j)), ∀ j : ι, x j ∈ E.support := by
  have : ∀ j, IsProbabilityMeasure (E.measure (θ j)) := fun j ↦ E.isProbabilityMeasure (hθ j)
  exact Filter.eventually_all.mpr fun j ↦
    (Measure.tendsto_eval_ae_ae (μ := fun i ↦ E.measure (θ i))).eventually (E.ae_mem_support (θ j))

/-- Any function agreeing with a Borel measurable function on `E.support ^ ι` is
`AEStronglyMeasurable` under `Measure.pi fun j ↦ E.measure (θ j)`. -/
theorem aestronglyMeasurable_of_eqOn_support_pi (E : HudsonExponentialFamily)
    {ι : Type*} [Fintype ι] (θ : ι → ℝ) (hθ : ∀ j, θ j ∈ E.paramSet)
    {f₀ f : (ι → ℝ) → ℝ} (hf₀ : Measurable f₀)
    (heq : ∀ x : ι → ℝ, (∀ j, x j ∈ E.support) → f₀ x = f x) :
    AEStronglyMeasurable f (Measure.pi fun j ↦ E.measure (θ j)) :=
  hf₀.aestronglyMeasurable.congr ((E.ae_all_mem_support_pi θ hθ).mono fun x hx ↦ heq x hx)

/-- The support-restricted canonical statistic `E.support.indicator E.canonStat` is measurable. -/
theorem measurable_indicator_canonStat (E : HudsonExponentialFamily) :
    Measurable (E.support.indicator E.canonStat) :=
  measurable_indicator_of_continuousOn E.measurableSet_support
    (fun x hx ↦ (E.hasDerivAt_canonStat x hx).continuousAt.continuousWithinAt)

end HudsonExponentialFamily

end HudsonFamily

/-! ### Section 2: Canonical Family Realizations (Gaussian, Gamma, Exponential) -/

section Realizations

private lemma comap_ereal_bot_le_atBot {s : Set ℝ} :
    comap (fun x : ℝ ↦ (x : EReal)) (𝓝 (⊥ : EReal)) ⊓ 𝓟 s ≤ atBot :=
  inf_le_left.trans fun _ hU ↦ let ⟨R, hR⟩ := mem_atBot_sets.mp hU
    mem_comap.mpr ⟨Set.Iio (R : EReal), isOpen_Iio.mem_nhds (EReal.bot_lt_coe R),
      fun t (ht : (t : EReal) < R) ↦ hR t (EReal.coe_lt_coe_iff.mp ht).le⟩

private lemma comap_ereal_top_le_atTop {s : Set ℝ} :
    comap (fun x : ℝ ↦ (x : EReal)) (𝓝 (⊤ : EReal)) ⊓ 𝓟 s ≤ atTop :=
  inf_le_left.trans fun _ hU ↦ let ⟨R, hR⟩ := mem_atTop_sets.mp hU
    mem_comap.mpr ⟨Set.Ioi (R : EReal), isOpen_Ioi.mem_nhds (EReal.coe_lt_top R),
      fun t (ht : (R : EReal) < t) ↦ hR t (EReal.coe_lt_coe_iff.mp ht).le⟩

private lemma comap_ereal_zero_le_nhdsWithin_Ioi {s : Set ℝ} (hs : s ⊆ Set.Ioi 0) :
    comap (fun x : ℝ ↦ (x : EReal)) (𝓝 ((0 : ℝ) : EReal)) ⊓ 𝓟 s ≤ 𝓝[>] 0 := by
  intro U hU; obtain ⟨V, hV_open, h0V, hsub⟩ := mem_nhdsWithin.mp hU
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
  refine Filter.mem_of_superset (Filter.inter_mem_inf (mem_comap.mpr
    ⟨Set.Ioo ((-δ : ℝ) : EReal) ((δ : ℝ) : EReal),
      isOpen_Ioo.mem_nhds ⟨EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_coe_iff.mpr hδ⟩,
      fun t ht ↦ ht⟩) (Filter.mem_principal_self _)) fun t ⟨htI, hts⟩ ↦ ?_
  have ht0 : 0 < t := hs hts; refine hsub ⟨hball ?_, ht0⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]; exact EReal.coe_lt_coe_iff.mp htI.2

private lemma gaussian_density_eq (θ x : ℝ) :
    Real.exp (θ * x - θ ^ 2 / 2) * ((√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2)) =
      gaussianPDFReal θ 1 x := by
  rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one]
  rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- The unit-variance Gaussian location family `gaussianReal θ 1` as a `HudsonExponentialFamily`
on `ℝ` with `weight x = 1` and `canonStat x = x`. -/
def gaussianHudsonFamily : HudsonExponentialFamily where
  lower := ⊥
  upper := ⊤
  lower_lt_upper := (EReal.bot_lt_coe 0).trans (EReal.coe_lt_top 0)
  paramSet := Set.univ
  weight := fun _ ↦ 1
  canonStat := id
  logPartition := fun θ ↦ θ ^ 2 / 2
  carrier := fun x ↦ (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2)
  weight_pos := fun _ _ ↦ zero_lt_one
  contDiffOn_weight := contDiff_const.contDiffOn
  hasDerivAt_canonStat := fun x _ ↦ by rw [inv_one]; exact hasDerivAt_id x
  carrier_pos := fun x _ ↦ mul_pos (by positivity) (Real.exp_pos _)
  contDiffOn_carrier := (contDiff_const.mul ((contDiff_id.pow 2).neg.div_const 2).exp).contDiffOn
  hasDerivAt_weight_mul_carrier := fun x _ ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x :=
      ((hasDerivAt_pow 2 x).neg.div_const 2).congr_deriv (by norm_num; ring)
    exact ((hd.exp.const_mul (√(2 * π))⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp)).congr_deriv (by ring)
  isProbabilityMeasure_density := fun θ _ ↦ by
    have h_eq : (fun x : ℝ ↦ ENNReal.ofReal (if (⊥ : EReal) < (x : EReal) ∧ (x : EReal) < ⊤ then
          Real.exp (θ * id x - θ ^ 2 / 2) *
            ((√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2)) else 0)) = gaussianPDF θ 1 := by
      ext x; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨EReal.bot_lt_coe x, EReal.coe_lt_top x⟩ h]
      dsimp only [id]; rw [gaussian_density_eq, gaussianPDF_def]
    rw [h_eq, ← gaussianReal_of_var_ne_zero θ one_ne_zero]; infer_instance

/-- `gaussianHudsonFamily.measure θ` equals `ProbabilityTheory.gaussianReal θ 1`. -/
theorem gaussianHudsonFamily_measure (θ : ℝ) :
    gaussianHudsonFamily.measure θ = gaussianReal θ 1 := by
  rw [gaussianHudsonFamily.measure_def, gaussianReal_of_var_ne_zero θ one_ne_zero]; congr 1 with x
  rw [gaussianHudsonFamily.density_of_mem θ ⟨EReal.bot_lt_coe x, EReal.coe_lt_top x⟩,
    gaussianPDF_def]
  exact congrArg ENNReal.ofReal (gaussian_density_eq θ x)

/-- Endpoint vanishing of `weight · density` for `gaussianHudsonFamily`. -/
theorem tendsto_weight_mul_density_gaussianHudsonFamily (θ : ℝ) :
    Tendsto (fun t ↦ gaussianHudsonFamily.weight t * gaussianHudsonFamily.density θ t)
      (comap (fun x : ℝ ↦ (x : EReal)) (𝓝 gaussianHudsonFamily.lower) ⊓
        𝓟 gaussianHudsonFamily.support) (𝓝 0) ∧
    Tendsto (fun t ↦ gaussianHudsonFamily.weight t * gaussianHudsonFamily.density θ t)
      (comap (fun x : ℝ ↦ (x : EReal)) (𝓝 gaussianHudsonFamily.upper) ⊓
        𝓟 gaussianHudsonFamily.support) (𝓝 0) := by
  have h_eq : (fun t ↦ gaussianHudsonFamily.weight t * gaussianHudsonFamily.density θ t) =
      fun t ↦ gaussianPDFReal 0 1 (t - θ) := by
    ext t; rw [gaussianHudsonFamily.density_of_mem θ ⟨EReal.bot_lt_coe t, EReal.coe_lt_top t⟩]
    dsimp [gaussianHudsonFamily]; rw [one_mul, gaussian_density_eq]; simp [gaussianPDFReal_def]
  have h_top0 : Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (tendsto_zero_iff_norm_tendsto_zero.mp
        ((TauCeti.Probability.tendsto_mul_gaussianPDFReal_cocompact 0 1).mono_left
          atTop_le_cocompact)) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x),
      abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x), abs_of_pos (by linarith)]
    nlinarith [gaussianPDFReal_nonneg 0 1 x]
  have h_bot0 : Tendsto (gaussianPDFReal 0 1) atBot (𝓝 0) := by
    rw [show gaussianPDFReal 0 1 = fun x : ℝ ↦ gaussianPDFReal 0 1 (-x) from by
      ext x; simp [gaussianPDFReal_def]]
    exact h_top0.comp tendsto_neg_atBot_atTop
  rw [h_eq]; exact ⟨(h_bot0.comp (tendsto_id.atBot_add tendsto_const_nhds)).mono_left
      comap_ereal_bot_le_atBot,
    (h_top0.comp (tendsto_id.atTop_add tendsto_const_nhds)).mono_left comap_ereal_top_le_atTop⟩

private lemma gamma_density_eq {r θ x : ℝ} (hr : 0 < r) (hθ : 0 < θ) (hx : 0 < x) :
    Real.exp (θ * (r * Real.log x) - (Real.log (Real.Gamma (r * θ)) - (r * θ) * Real.log r)) *
      (x⁻¹ * Real.exp (-r * x)) = gammaPDFReal (r * θ) r x := by
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le]
  have h_arg : θ * (r * Real.log x) - (Real.log (Real.Gamma (r * θ)) - (r * θ) * Real.log r) =
      Real.log r * (r * θ) - Real.log (Real.Gamma (r * θ)) + Real.log x * (r * θ) := by ring
  rw [h_arg, Real.exp_add, Real.exp_sub, Real.exp_log (Real.Gamma_pos_of_pos (mul_pos hr hθ)),
    ← Real.rpow_def_of_pos hr, ← Real.rpow_def_of_pos hx, sub_eq_add_neg, Real.rpow_add hx,
    Real.rpow_neg_one, neg_mul]; ring

private lemma gammaHudson_withDensity_eq {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) :
    (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal
        (if ((0 : ℝ) : EReal) < (x : EReal) ∧ (x : EReal) < ⊤ then
          Real.exp (θ * (r * Real.log x) -
            (Real.log (Real.Gamma (r * θ)) - (r * θ) * Real.log r)) *
            (x⁻¹ * Real.exp (-r * x)) else 0)) =
      gammaMeasure (r * θ) r := by
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal (r * θ) r]
  ext s hs; rw [withDensity_apply _ hs, withDensity_apply _ hs]
  refine setLIntegral_congr_fun_ae hs ?_
  filter_upwards [show ∀ᵐ x ∂volume, x ≠ (0 : ℝ) by rw [ae_iff]; simp] with x hx0 _
  simp only [EReal.coe_lt_coe_iff, EReal.coe_lt_top, and_true]; split_ifs with hx
  · exact congrArg ENNReal.ofReal (gamma_density_eq hr hθ hx)
  · have hneg : x < 0 := lt_of_le_of_ne (not_lt.mp hx) hx0
    dsimp [gammaPDFReal]; rw [ite_eq_right_iff.mpr fun h ↦ absurd hneg (not_lt.mpr h)]

/-- The fixed-rate Gamma family `gammaMeasure (r * θ) r` (`r > 0`, `θ > 0`) as a
`HudsonExponentialFamily` on `(0, ∞)` with `weight x = x / r` and `canonStat x = r * log x`. -/
def gammaHudsonFamily {r : ℝ} (hr : 0 < r) : HudsonExponentialFamily where
  lower := (0 : ℝ)
  upper := ⊤
  lower_lt_upper := EReal.coe_lt_top 0
  paramSet := Set.Ioi 0
  weight := fun x ↦ x / r
  canonStat := fun x ↦ r * Real.log x
  logPartition := fun θ ↦ Real.log (Real.Gamma (r * θ)) - (r * θ) * Real.log r
  carrier := fun x ↦ x⁻¹ * Real.exp (-r * x)
  weight_pos := fun x hx ↦ div_pos (EReal.coe_lt_coe_iff.mp hx.1) hr
  contDiffOn_weight := (contDiff_id.div_const r).contDiffOn
  hasDerivAt_canonStat := fun x hx ↦ by
    have hx0 : 0 < x := EReal.coe_lt_coe_iff.mp hx.1
    exact ((Real.hasDerivAt_log hx0.ne').const_mul r).congr_deriv (by field_simp [hr.ne', hx0.ne'])
  carrier_pos := fun x hx ↦ mul_pos (inv_pos.mpr (EReal.coe_lt_coe_iff.mp hx.1)) (Real.exp_pos _)
  contDiffOn_carrier := ContDiffOn.mul
    (fun x (hx : x ∈ {y : ℝ | ((0 : ℝ) : EReal) < (y : EReal) ∧ (y : EReal) < ⊤}) ↦
      (contDiffAt_id.inv (EReal.coe_lt_coe_iff.mp hx.1).ne').contDiffWithinAt)
    (contDiff_const.mul contDiff_id).exp.contDiffOn
  hasDerivAt_weight_mul_carrier := fun x hx ↦ by
    have hx0 : 0 < x := EReal.coe_lt_coe_iff.mp hx.1
    refine ((((by simpa using (hasDerivAt_id x).const_mul (-r) :
        HasDerivAt (fun t : ℝ ↦ -r * t) (-r) x)).exp.const_mul r⁻¹).congr_deriv
      (by field_simp [hr.ne', hx0.ne'])).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hx0] with t (ht : 0 < t); field_simp [hr.ne', ht.ne']
  isProbabilityMeasure_density := fun θ (hθ : 0 < θ) ↦ by
    rw [gammaHudson_withDensity_eq hr hθ]
    have := isProbabilityMeasure_gammaMeasure (mul_pos hr hθ) hr; infer_instance

/-- `(gammaHudsonFamily hr).measure θ` equals `ProbabilityTheory.gammaMeasure (r * θ) r`. -/
theorem gammaHudsonFamily_measure {r : ℝ} (hr : 0 < r) {θ : ℝ} (hθ : 0 < θ) :
    (gammaHudsonFamily hr).measure θ = gammaMeasure (r * θ) r := by
  ext s hs
  rw [HudsonExponentialFamily.measure_def, withDensity_apply _ hs,
    ← gammaHudson_withDensity_eq hr hθ, withDensity_apply _ hs]
  refine setLIntegral_congr_fun hs fun x _ ↦ congrArg ENNReal.ofReal ?_
  by_cases hx : x ∈ (gammaHudsonFamily hr).support
  · rw [(gammaHudsonFamily hr).density_of_mem θ hx]; split_ifs with h1
    · rfl
    · exact absurd hx h1
  · rw [(gammaHudsonFamily hr).density_of_notMem θ hx]; split_ifs with h1
    · exact absurd h1 hx
    · rfl

/-- `gaussianHudsonFamily.canonStat` is `id`. -/
@[simp] theorem gaussianHudsonFamily_canonStat : gaussianHudsonFamily.canonStat = id := by
  dsimp [gaussianHudsonFamily]

/-- `(gammaHudsonFamily hr).canonStat` is `fun x ↦ r * Real.log x`. -/
@[simp] theorem gammaHudsonFamily_canonStat {r : ℝ} (hr : 0 < r) :
    (gammaHudsonFamily hr).canonStat = fun x ↦ r * Real.log x := by
  dsimp [gammaHudsonFamily]

/-- The unit-rate Gamma family `gammaMeasure θ 1` (`θ > 0`) as a `HudsonExponentialFamily` on
`(0, ∞)`. -/
def unitGammaHudsonFamily : HudsonExponentialFamily := gammaHudsonFamily zero_lt_one

/-- `gaussianHudsonFamily.paramSet` is `Set.univ`. -/
@[simp] theorem gaussianHudsonFamily_paramSet : gaussianHudsonFamily.paramSet = Set.univ := by
  dsimp [gaussianHudsonFamily]

/-- `(gammaHudsonFamily hr).paramSet` is `Set.Ioi 0`. -/
@[simp] theorem gammaHudsonFamily_paramSet {r : ℝ} (hr : 0 < r) :
    (gammaHudsonFamily hr).paramSet = Set.Ioi 0 := by
  dsimp [gammaHudsonFamily]

/-- `unitGammaHudsonFamily.canonStat` is `Real.log`. -/
@[simp] theorem unitGammaHudsonFamily_canonStat : unitGammaHudsonFamily.canonStat = Real.log := by
  ext x; simp [unitGammaHudsonFamily, gammaHudsonFamily]

/-- `unitGammaHudsonFamily.paramSet` is `Set.Ioi 0`. -/
@[simp] theorem unitGammaHudsonFamily_paramSet : unitGammaHudsonFamily.paramSet = Set.Ioi 0 := by
  dsimp [unitGammaHudsonFamily, gammaHudsonFamily]

/-- `unitGammaHudsonFamily.measure θ` equals `ProbabilityTheory.gammaMeasure θ 1`. -/
theorem unitGammaHudsonFamily_measure {θ : ℝ} (hθ : 0 < θ) :
    unitGammaHudsonFamily.measure θ = gammaMeasure θ 1 := by
  simpa [unitGammaHudsonFamily, one_mul] using gammaHudsonFamily_measure zero_lt_one hθ

/-- At `θ = r⁻¹`, `(gammaHudsonFamily hr).measure r⁻¹` equals `ProbabilityTheory.expMeasure r`. -/
theorem gammaHudsonFamily_measure_inv {r : ℝ} (hr : 0 < r) :
    (gammaHudsonFamily hr).measure r⁻¹ = expMeasure r := by
  rw [gammaHudsonFamily_measure hr (inv_pos.mpr hr), mul_inv_cancel₀ hr.ne',
    TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal 1 r,
    TauCeti.Probability.expMeasure_eq_withDensity r]; rfl

/-- Endpoint vanishing of `weight · density` for `gammaHudsonFamily hr`. -/
theorem tendsto_weight_mul_density_gammaHudsonFamily {r : ℝ} (hr : 0 < r) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun t ↦ (gammaHudsonFamily hr).weight t * (gammaHudsonFamily hr).density θ t)
      (comap (fun x : ℝ ↦ (x : EReal)) (𝓝 (gammaHudsonFamily hr).lower) ⊓
        𝓟 (gammaHudsonFamily hr).support) (𝓝 0) ∧
    Tendsto (fun t ↦ (gammaHudsonFamily hr).weight t * (gammaHudsonFamily hr).density θ t)
      (comap (fun x : ℝ ↦ (x : EReal)) (𝓝 (gammaHudsonFamily hr).upper) ⊓
        𝓟 (gammaHudsonFamily hr).support) (𝓝 0) := by
  let c := r ^ (r * θ - 1) / Real.Gamma (r * θ)
  have h_eq : ∀ t ∈ (gammaHudsonFamily hr).support,
      (gammaHudsonFamily hr).weight t * (gammaHudsonFamily hr).density θ t =
        c * t ^ (r * θ) * Real.exp (-r * t) := by
    intro t ht; have ht0 : 0 < t := EReal.coe_lt_coe_iff.mp ht.1
    rw [(gammaHudsonFamily hr).density_of_mem θ ht]; dsimp [gammaHudsonFamily, c]
    rw [gamma_density_eq hr hθ ht0, TauCeti.Probability.gammaPDFReal_of_nonneg ht0.le,
      sub_eq_add_neg, Real.rpow_add hr, Real.rpow_neg_one, Real.rpow_add ht0, Real.rpow_neg_one]
    field_simp [hr.ne', ht0.ne']
  refine ⟨?_, ?_⟩
  · have h1 : Tendsto (fun t : ℝ ↦ c * t ^ (r * θ) * Real.exp (-r * t)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (mul_pos hr hθ).ne'] using ((tendsto_const_nhds (x := c)).mul
        (Real.continuousAt_rpow_const (0 : ℝ) (r * θ)
          (Or.inr (mul_pos hr hθ).le)).continuousWithinAt.tendsto).mul
        (((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-r * t)).continuousAt
          (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
    exact (h1.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦
      (h_eq t ⟨EReal.coe_lt_coe_iff.mpr ht, EReal.coe_lt_top t⟩).symm)).mono_left
      (comap_ereal_zero_le_nhdsWithin_Ioi fun _ ht ↦ EReal.coe_lt_coe_iff.mp ht.1)
  · have htop : Tendsto (fun t : ℝ ↦ c * t ^ (r * θ) * Real.exp (-r * t)) atTop (𝓝 0) := by
      simpa [mul_assoc] using (tendsto_const_nhds (x := c)).mul
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (r * θ) r hr)
    exact (htop.congr' (eventually_atTop.mpr ⟨1, fun t ht ↦
      (h_eq t ⟨EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_top t⟩).symm⟩)).mono_left
      comap_ereal_top_le_atTop

end Realizations

/-! ### Section 3: Univariate & Multivariate Hudson–Stein IBP and Exponential Counterexample -/

section HudsonIBP

private lemma tendsto_nat_inv_add_one :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma exists_tendsto_lower_ereal (l u : EReal) (x₀ : ℝ)
    (hlo : l < (x₀ : EReal)) (hhi : (x₀ : EReal) < u) :
    ∃ c : ℕ → ℝ, (∀ n, l < (c n : EReal) ∧ (c n : EReal) < u ∧ c n ≤ x₀) ∧
      Tendsto (fun n ↦ (c n : EReal)) atTop (𝓝 l) := by
  induction l using EReal.rec with
  | bot =>
    refine ⟨fun n ↦ min (x₀ - 1) (-(n : ℝ) - 1), fun n ↦ ?_, ?_⟩
    · have hle : min (x₀ - 1) (-(n : ℝ) - 1) ≤ x₀ := (min_le_left _ _).trans (by linarith)
      exact ⟨EReal.bot_lt_coe _, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hle) hhi, hle⟩
    · rw [tendsto_order]; refine ⟨fun _ h ↦ absurd h not_lt_bot, fun y hy ↦ ?_⟩
      induction y using EReal.rec with
      | bot => exact absurd hy (lt_irrefl _)
      | top => exact Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
      | coe r =>
        obtain ⟨N, hN⟩ := exists_nat_gt (max (-x₀) (-r))
        refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
        have := Nat.cast_le (α := ℝ).mpr hn; have := le_max_left (-x₀) (-r)
        have := le_max_right (-x₀) (-r); dsimp only
        rw [EReal.coe_lt_coe_iff, min_eq_right (by linarith)]; linarith
  | top => exact absurd hlo (not_lt_of_ge le_top)
  | coe a =>
    have hax₀ : a < x₀ := EReal.coe_lt_coe_iff.mp hlo
    let δ := fun n : ℕ ↦ min ((x₀ - a) / 2) (((n : ℝ) + 1)⁻¹)
    refine ⟨fun n ↦ a + δ n, fun n ↦ ?_, ?_⟩
    · have hpos : 0 < δ n := lt_min (by linarith) (by positivity)
      have hle : a + δ n ≤ x₀ := by linarith [min_le_left ((x₀ - a) / 2) (((n : ℝ) + 1)⁻¹)]
      exact ⟨EReal.coe_lt_coe_iff.mpr (by linarith),
        lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hle) hhi, hle⟩
    · have h1 := (tendsto_const_nhds (x := (x₀ - a) / 2)).min tendsto_nat_inv_add_one
      rw [min_eq_right (by linarith)] at h1
      exact continuous_coe_real_ereal.continuousAt.tendsto.comp
        (by simpa [δ] using tendsto_const_nhds.add h1)

private lemma exists_tendsto_lower_support (E : HudsonExponentialFamily) :
    ∃ c : ℕ → ℝ, (∀ n, c n ∈ E.support ∧ c n ≤ E.nonempty_support.choose) ∧
      Tendsto (fun n ↦ (c n : EReal)) atTop (𝓝 E.lower) := by
  obtain ⟨c, hc, ht⟩ := exists_tendsto_lower_ereal E.lower E.upper E.nonempty_support.choose
    E.nonempty_support.choose_spec.1 E.nonempty_support.choose_spec.2
  exact ⟨c, fun n ↦ ⟨⟨(hc n).1, (hc n).2.1⟩, (hc n).2.2⟩, ht⟩

private lemma exists_tendsto_upper_support (E : HudsonExponentialFamily) :
    ∃ d : ℕ → ℝ, (∀ n, d n ∈ E.support ∧ E.nonempty_support.choose ≤ d n) ∧
      Tendsto (fun n ↦ (d n : EReal)) atTop (𝓝 E.upper) := by
  have h_neg_lt (a b : EReal) : -a < b ↔ -b < a := by
    induction a using EReal.rec <;> induction b using EReal.rec <;> simp [← EReal.coe_neg, neg_lt]
  have h_lt_neg (a b : EReal) : a < -b ↔ b < -a := by
    induction a using EReal.rec <;> induction b using EReal.rec <;> simp [← EReal.coe_neg, lt_neg]
  have h_neg_lt_neg (a b : EReal) : -a < -b ↔ b < a := by
    induction a using EReal.rec <;> induction b using EReal.rec <;> simp [← EReal.coe_neg]
  let x₀ := E.nonempty_support.choose; have hx₀ := E.nonempty_support.choose_spec
  obtain ⟨c, hc, ht⟩ := exists_tendsto_lower_ereal (-E.upper) (-E.lower) (-x₀)
    (by rw [EReal.coe_neg]; exact (h_neg_lt_neg _ _).mpr hx₀.2)
    (by rw [EReal.coe_neg]; exact (h_neg_lt_neg _ _).mpr hx₀.1)
  refine ⟨fun n ↦ -c n, fun n ↦ ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hc n
    refine ⟨⟨?_, ?_⟩, le_neg.mp h3⟩
    · rw [EReal.coe_neg]; exact (h_lt_neg _ _).mp h2
    · rw [EReal.coe_neg]; exact (h_neg_lt _ _).mp h1
  · rw [tendsto_order]; refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · filter_upwards [ht.eventually (isOpen_Iio.mem_nhds ((h_neg_lt_neg _ _).mpr hy))] with n hn
      rw [EReal.coe_neg]; exact (h_lt_neg _ _).mp hn
    · filter_upwards [ht.eventually (isOpen_Ioi.mem_nhds ((h_neg_lt_neg _ _).mpr hy))] with n hn
      rw [EReal.coe_neg]; exact (h_neg_lt _ _).mp hn

private lemma tendsto_mul_bounded {f : Filter ℝ} {φ ψ : ℝ → ℝ} {C : ℝ}
    (hφ : Tendsto φ f (𝓝 0)) (hψ : ∀ᶠ x in f, |ψ x| ≤ C) :
    Tendsto (fun x ↦ φ x * ψ x) f (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hφ).mul_const C)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [hψ] with x hx
  rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

/-- **Univariate Hudson–Stein integration by parts**: for `g` differentiable on `E.support`
with derivative `g'` such that `(x - θ) * g x` and `E.weight x * g' x` are integrable under
`E.measure θ` and `E.weight x * E.density θ x * g x` vanishes at both endpoints,
`∫ x, (x - θ) * g x ∂(E.measure θ) = ∫ x, E.weight x * g' x ∂(E.measure θ)`. -/
theorem HudsonExponentialFamily.integral_sub_mul_eq_integral_weight_mul_deriv
    (E : HudsonExponentialFamily) (θ : ℝ) (g g' : ℝ → ℝ)
    (hg : ∀ x ∈ E.support, HasDerivAt g (g' x) x)
    (h1 : Integrable (fun x ↦ (x - θ) * g x) (E.measure θ))
    (h2 : Integrable (fun x ↦ E.weight x * g' x) (E.measure θ))
    (hbdy_lo : Tendsto (fun x ↦ E.weight x * E.density θ x * g x)
      (comap (fun x : ℝ ↦ (x : EReal)) (𝓝 E.lower) ⊓ 𝓟 E.support) (𝓝 0))
    (hbdy_hi : Tendsto (fun x ↦ E.weight x * E.density θ x * g x)
      (comap (fun x : ℝ ↦ (x : EReal)) (𝓝 E.upper) ⊓ 𝓟 E.support) (𝓝 0)) :
    ∫ x, (x - θ) * g x ∂(E.measure θ) = ∫ x, E.weight x * g' x ∂(E.measure θ) := by
  let H := fun x ↦ E.weight x * E.density θ x * g x
  let H' := fun x ↦ (θ - x) * E.density θ x * g x + E.weight x * E.density θ x * g' x
  have h1_int := (E.integrable_iff_integrable_density_mul θ).mp h1
  have h2_int := (E.integrable_iff_integrable_density_mul θ).mp h2
  have hH'_int : IntegrableOn H' E.support :=
    (h2_int.sub h1_int).integrableOn.congr_fun (fun x _ ↦ by dsimp [H']; ring)
      E.measurableSet_support
  obtain ⟨c, hc_mem, hc_tend⟩ := exists_tendsto_lower_support E
  obtain ⟨d, hd_mem, hd_tend⟩ := exists_tendsto_upper_support E
  have hcover : AECover (volume.restrict E.support) atTop (fun n ↦ Set.Ioc (c n) (d n)) := by
    refine aecover_restrict_of_ae_imp E.measurableSet_support ?_ (fun _ ↦ measurableSet_Ioc)
    filter_upwards with x hx
    filter_upwards [hc_tend.eventually (isOpen_Iio.mem_nhds hx.1),
      hd_tend.eventually (isOpen_Ioi.mem_nhds hx.2)] with n hn1 hn2
    exact ⟨EReal.coe_lt_coe_iff.mp hn1, (EReal.coe_lt_coe_iff.mp hn2).le⟩
  have htend_int : Tendsto (fun n ↦ ∫ x in Set.Ioc (c n) (d n), H' x) atTop
      (𝓝 (∫ x in E.support, H' x)) := by
    refine (hcover.integral_tendsto_of_countably_generated hH'_int).congr fun n ↦ ?_
    rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr
      (Set.Ioc_subset_Icc_self.trans (E.convex_support.ordConnected.out (hc_mem n).1 (hd_mem n).1))]
  have htend_bdy : Tendsto (fun n ↦ H (d n) - H (c n)) atTop (𝓝 0) := by
    simpa using (hbdy_hi.comp (tendsto_inf.mpr ⟨tendsto_comap_iff.mpr hd_tend,
        tendsto_principal.mpr (Eventually.of_forall fun n ↦ (hd_mem n).1)⟩)).sub
      (hbdy_lo.comp (tendsto_inf.mpr ⟨tendsto_comap_iff.mpr hc_tend,
        tendsto_principal.mpr (Eventually.of_forall fun n ↦ (hc_mem n).1)⟩))
  have hint_eq_bdy (n : ℕ) : ∫ x in Set.Ioc (c n) (d n), H' x = H (d n) - H (c n) := by
    have hle : c n ≤ d n := (hc_mem n).2.trans (hd_mem n).2
    have hsub : Set.uIcc (c n) (d n) ⊆ E.support := by
      rw [Set.uIcc_of_le hle]; exact E.convex_support.ordConnected.out (hc_mem n).1 (hd_mem n).1
    rw [← intervalIntegral.integral_of_le hle]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ (E.hasDerivAt_weight_mul_density θ (hsub hx)).mul (hg x (hsub hx)))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
        (hH'_int.mono_set (Set.Ioc_subset_Icc_self.trans (by rwa [Set.uIcc_of_le hle] at hsub))))
  have h_sub_zero : ∫ x in E.support,
      (E.density θ x * (E.weight x * g' x) - E.density θ x * ((x - θ) * g x)) = 0 :=
    (setIntegral_congr_fun E.measurableSet_support fun x _ ↦ by dsimp [H']; ring).trans
      (tendsto_nhds_unique htend_int (htend_bdy.congr fun n ↦ (hint_eq_bdy n).symm))
  rw [integral_sub h2_int.integrableOn h1_int.integrableOn, sub_eq_zero] at h_sub_zero
  rw [E.integral_eq_setIntegral_support θ (fun x ↦ (x - θ) * g x),
    E.integral_eq_setIntegral_support θ (fun x ↦ E.weight x * g' x), h_sub_zero]

/-- Bounded-function specialization of univariate Hudson–Stein integration by parts. -/
theorem HudsonExponentialFamily.integral_sub_mul_eq_integral_weight_mul_deriv_of_bound
    (E : HudsonExponentialFamily) (θ : ℝ) (g g' : ℝ → ℝ)
    (hg : ∀ x ∈ E.support, HasDerivAt g (g' x) x)
    (h1 : Integrable (fun x ↦ (x - θ) * g x) (E.measure θ))
    (h2 : Integrable (fun x ↦ E.weight x * g' x) (E.measure θ))
    {C : ℝ} (hC : ∀ x ∈ E.support, |g x| ≤ C)
    (hbdy_lo : Tendsto (fun x ↦ E.weight x * E.density θ x)
      (comap (fun x : ℝ ↦ (x : EReal)) (𝓝 E.lower) ⊓ 𝓟 E.support) (𝓝 0))
    (hbdy_hi : Tendsto (fun x ↦ E.weight x * E.density θ x)
      (comap (fun x : ℝ ↦ (x : EReal)) (𝓝 E.upper) ⊓ 𝓟 E.support) (𝓝 0)) :
    ∫ x, (x - θ) * g x ∂(E.measure θ) = ∫ x, E.weight x * g' x ∂(E.measure θ) :=
  E.integral_sub_mul_eq_integral_weight_mul_deriv θ g g' hg h1 h2
    (tendsto_mul_bounded hbdy_lo (Filter.eventually_iff_exists_mem.mpr
      ⟨E.support, Filter.mem_inf_of_right (mem_principal_self _), hC⟩))
    (tendsto_mul_bounded hbdy_hi (Filter.eventually_iff_exists_mem.mpr
      ⟨E.support, Filter.mem_inf_of_right (mem_principal_self _), hC⟩))

/-- **Multivariate product-measure Hudson–Stein integration by parts** on `ι → ℝ`. -/
theorem HudsonExponentialFamily.integral_pi_sub_mul_eq_integral_weight_mul_fderiv
    (E : HudsonExponentialFamily) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ι → ℝ) (hθ : ∀ j, θ j ∈ E.paramSet) (g : (ι → ℝ) → ℝ) (i : ι)
    (hg : ∀ x : ι → ℝ, (∀ j, x j ∈ E.support) → DifferentiableAt ℝ g x)
    (h1 : Integrable (fun x : ι → ℝ ↦ (x i - θ i) * g x) (Measure.pi fun j ↦ E.measure (θ j)))
    (h2 : Integrable (fun x : ι → ℝ ↦ E.weight (x i) * fderiv ℝ g x (Pi.single i 1))
      (Measure.pi fun j ↦ E.measure (θ j)))
    (hbdy_lo : ∀ x : ι → ℝ, (∀ j, j ≠ i → x j ∈ E.support) →
      Tendsto (fun t ↦ E.weight t * E.density (θ i) t * g (Function.update x i t))
        (comap (fun t : ℝ ↦ (t : EReal)) (𝓝 E.lower) ⊓ 𝓟 E.support) (𝓝 0))
    (hbdy_hi : ∀ x : ι → ℝ, (∀ j, j ≠ i → x j ∈ E.support) →
      Tendsto (fun t ↦ E.weight t * E.density (θ i) t * g (Function.update x i t))
        (comap (fun t : ℝ ↦ (t : EReal)) (𝓝 E.upper) ⊓ 𝓟 E.support) (𝓝 0)) :
    ∫ x : ι → ℝ, (x i - θ i) * g x ∂(Measure.pi fun j ↦ E.measure (θ j)) =
      ∫ x : ι → ℝ, E.weight (x i) * fderiv ℝ g x (Pi.single i 1)
        ∂(Measure.pi fun j ↦ E.measure (θ j)) := by
  let ν : ι → Measure ℝ := fun j ↦ E.measure (θ j)
  have : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦ E.isProbabilityMeasure (hθ j)
  have hderiv_arg (x : ι → ℝ) (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ Function.update x i s) (Pi.single i (1 : ℝ)) t := by
    rw [show (fun s : ℝ ↦ Function.update x i s) =
        fun s : ℝ ↦ Function.update x i 0 + s • Pi.single i 1 from by
      funext s j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        Function.update_apply]; split_ifs <;> simp]
    simpa using ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ))).const_add
      (Function.update x i 0)
  rw [← TauCeti.integral_integral_update_pi ν i h1, ← TauCeti.integral_integral_update_pi ν i h2]
  simp only [Function.update_self]; refine integral_congr_ae ?_
  filter_upwards [E.ae_all_mem_support_pi θ hθ,
    TauCeti.ae_memLp_pi_update ν i ((memLp_one_iff_integrable).mpr h1),
    TauCeti.ae_memLp_pi_update ν i ((memLp_one_iff_integrable).mpr h2)] with x hx hs1 hs2
  refine E.integral_sub_mul_eq_integral_weight_mul_deriv (θ i)
    (fun s ↦ g (Function.update x i s))
    (fun t ↦ fderiv ℝ g (Function.update x i t) (Pi.single i 1))
    (fun t ht ↦ (hg (Function.update x i t) fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa using ht
      · simpa [Function.update_of_ne hji] using hx j).hasFDerivAt.comp_hasDerivAt t
      (hderiv_arg x t))
    (by simpa [Function.update_self] using (memLp_one_iff_integrable).mp hs1)
    (by simpa [Function.update_self] using (memLp_one_iff_integrable).mp hs2)
    (hbdy_lo x fun j _ ↦ hx j) (hbdy_hi x fun j _ ↦ hx j)

/-- Bounded-function specialization of multivariate product-measure Hudson–Stein IBP. -/
theorem HudsonExponentialFamily.integral_pi_sub_mul_eq_integral_weight_mul_fderiv_of_bound
    (E : HudsonExponentialFamily) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ι → ℝ) (hθ : ∀ j, θ j ∈ E.paramSet) (g : (ι → ℝ) → ℝ) (i : ι)
    (hg : ∀ x : ι → ℝ, (∀ j, x j ∈ E.support) → DifferentiableAt ℝ g x)
    (h1 : Integrable (fun x : ι → ℝ ↦ (x i - θ i) * g x) (Measure.pi fun j ↦ E.measure (θ j)))
    (h2 : Integrable (fun x : ι → ℝ ↦ E.weight (x i) * fderiv ℝ g x (Pi.single i 1))
      (Measure.pi fun j ↦ E.measure (θ j)))
    {C : ℝ} (hC : ∀ x : ι → ℝ, (∀ j, x j ∈ E.support) → |g x| ≤ C)
    (hbdy_lo : Tendsto (fun t ↦ E.weight t * E.density (θ i) t)
      (comap (fun t : ℝ ↦ (t : EReal)) (𝓝 E.lower) ⊓ 𝓟 E.support) (𝓝 0))
    (hbdy_hi : Tendsto (fun t ↦ E.weight t * E.density (θ i) t)
      (comap (fun t : ℝ ↦ (t : EReal)) (𝓝 E.upper) ⊓ 𝓟 E.support) (𝓝 0)) :
    ∫ x : ι → ℝ, (x i - θ i) * g x ∂(Measure.pi fun j ↦ E.measure (θ j)) =
      ∫ x : ι → ℝ, E.weight (x i) * fderiv ℝ g x (Pi.single i 1)
        ∂(Measure.pi fun j ↦ E.measure (θ j)) := by
  have h_bdy (x : ι → ℝ) (hx : ∀ j, j ≠ i → x j ∈ E.support) (f : Filter ℝ)
      (hf : f ≤ 𝓟 E.support) (ht : Tendsto (fun t ↦ E.weight t * E.density (θ i) t) f (𝓝 0)) :
      Tendsto (fun t ↦ E.weight t * E.density (θ i) t * g (Function.update x i t)) f (𝓝 0) :=
    tendsto_mul_bounded ht (Filter.eventually_iff_exists_mem.mpr ⟨E.support,
      hf (mem_principal_self _), fun t hts ↦ hC (Function.update x i t) fun j ↦ by
        by_cases hji : j = i
        · subst hji; simpa using hts
        · simpa [Function.update_of_ne hji] using hx j hji⟩)
  exact E.integral_pi_sub_mul_eq_integral_weight_mul_fderiv θ hθ g i hg h1 h2
    (fun x hx ↦ h_bdy x hx _ inf_le_right hbdy_lo)
    (fun x hx ↦ h_bdy x hx _ inf_le_right hbdy_hi)

/-- **Exponential counterexample (`g(x) = exp(-x)`)**: under `expMeasure 1`,
`∫ x, (x - 1) * exp (-x) ∂expMeasure 1 = -1 / 4 ≠ -1 / 2 = ∫ x, deriv (exp ∘ Neg.neg) x`. -/
theorem expMeasure_one_unweighted_ibp_exp_neg_counterexample :
    (∫ x : ℝ, (x - 1) * Real.exp (-x) ∂(expMeasure 1) = -1 / 4) ∧
    (∫ x : ℝ, deriv (fun t : ℝ ↦ Real.exp (-t)) x ∂(expMeasure 1) = -1 / 2) ∧
    (∫ x : ℝ, (x - 1) * Real.exp (-x) ∂(expMeasure 1) ≠
      ∫ x : ℝ, deriv (fun t : ℝ ↦ Real.exp (-t)) x ∂(expMeasure 1)) := by
  have hmom (a : ℝ) (ha : 0 < a) (f : ℝ → ℝ)
      (hf : ∀ x : ℝ, (1 : ℝ) * Real.exp (-(1 * x)) * f x = x ^ (a - 1) * Real.exp (-(2 * x))) :
      Integrable f (expMeasure 1) ∧ ∫ x : ℝ, f x ∂(expMeasure 1) = Real.Gamma a / 2 ^ a := by
    refine ⟨(TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi zero_lt_one
      (g := f)).mpr ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha
        (by norm_num : (0 : ℝ) < 2)).congr_fun (fun x _ ↦ (hf x).symm) measurableSet_Ioi), ?_⟩
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi zero_lt_one]
    simp only [smul_eq_mul]; rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ hf x),
      integral_rpow_mul_exp_neg_mul_Ioi ha (by norm_num : (0 : ℝ) < 2),
      one_div, Real.inv_rpow (by norm_num), inv_mul_eq_div]
  obtain ⟨hi1, he1⟩ := hmom 1 zero_lt_one (fun x ↦ Real.exp (-x)) fun x ↦ by
    simp only [one_mul, sub_self, Real.rpow_zero]; rw [← Real.exp_add]; congr 1; ring
  obtain ⟨hi2, he2⟩ := hmom 2 (by norm_num) (fun x ↦ x * Real.exp (-x)) fun x ↦ by
    simp only [one_mul]; rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_left_comm,
      ← Real.exp_add]; congr 2; ring
  norm_num at he1 he2
  have h_lhs : ∫ x : ℝ, (x - 1) * Real.exp (-x) ∂(expMeasure 1) = -1 / 4 := by
    rw [show (fun x : ℝ ↦ (x - 1) * Real.exp (-x)) = fun x ↦ x * Real.exp (-x) - Real.exp (-x)
      from by ext x; ring, integral_sub hi2 hi1, he2, he1]; norm_num
  have h_rhs : ∫ x : ℝ, deriv (fun t : ℝ ↦ Real.exp (-t)) x ∂(expMeasure 1) = -1 / 2 := by
    rw [show deriv (fun t : ℝ ↦ Real.exp (-t)) = fun x ↦ -Real.exp (-x) from by
      ext x; simpa using ((hasDerivAt_id x).neg.exp).deriv, integral_neg, he1]; norm_num
  exact ⟨h_lhs, h_rhs, by rw [h_lhs, h_rhs]; norm_num⟩

/-- **Exponential counterexample (`g(x) = x ^ 2`)**: under `expMeasure 1`,
`∫ x, (x - 1) * x ^ 2 ∂expMeasure 1 = 4 ≠ 2 = ∫ x, deriv (fun t ↦ t ^ 2) x ∂expMeasure 1`. -/
theorem expMeasure_one_unweighted_ibp_sq_counterexample :
    (∫ x : ℝ, (x - 1) * x ^ 2 ∂(expMeasure 1) = 4) ∧
    (∫ x : ℝ, deriv (fun t : ℝ ↦ t ^ 2) x ∂(expMeasure 1) = 2) ∧
    (∫ x : ℝ, (x - 1) * x ^ 2 ∂(expMeasure 1) ≠
      ∫ x : ℝ, deriv (fun t : ℝ ↦ t ^ 2) x ∂(expMeasure 1)) := by
  have hi1 := TauCeti.Probability.integral_id_expMeasure zero_lt_one
  have hi2 := TauCeti.Probability.integral_pow_expMeasure zero_lt_one 2
  have hi3 := TauCeti.Probability.integral_pow_expMeasure zero_lt_one 3
  simp only [Nat.factorial, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.mul_one, Nat.cast_ofNat,
    one_pow, div_one, inv_one] at hi1 hi2 hi3
  have h_lhs : ∫ x : ℝ, (x - 1) * x ^ 2 ∂(expMeasure 1) = 4 := by
    rw [show (fun x : ℝ ↦ (x - 1) * x ^ 2) = fun x ↦ x ^ 3 - x ^ 2 from by ext x; ring,
      integral_sub (TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 3)
        (TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 2), hi3, hi2]; norm_num
  have h_rhs : ∫ x : ℝ, deriv (fun t : ℝ ↦ t ^ 2) x ∂(expMeasure 1) = 2 := by
    rw [show deriv (fun t : ℝ ↦ t ^ 2) = fun x ↦ 2 * x from by ext x; simp,
      integral_const_mul, hi1]; norm_num
  exact ⟨h_lhs, h_rhs, by rw [h_lhs, h_rhs]; norm_num⟩

end HudsonIBP

end PaperLib.ProbabilityTheory
