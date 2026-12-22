module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.Distributions.Pareto.Basic
public import TauCeti.Probability.Distributions.Stable.Basic
public import TauCeti.Probability.Distributions.Stable.Tails

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Integrals.CosinePower
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Stable.Mean
import TauCeti.Probability.Distributions.Stable.Operations

/-!
# Generalized Central Limit Theorem: Stable Domain of Normal Attraction ($\alpha \in (1, 2)$)

For $\alpha \in (1, 2)$ and $c > 0$, a centered Borel probability measure $\mu$ on $\mathbb{R}$
with one-sided Pareto tail $\mu([y, \infty)) \sim c y^{-\alpha}$ and negligible opposite tail
$\mu((-\infty, -y]) = o(y^{-\alpha})$ lies in the domain of normal attraction of a mean-zero
totally skewed $\alpha$-stable law.

Working in Nolan's $S_0$ parameterization `TauCeti.Probability.stableMeasure α β s m`, the
mean-zero condition `TauCeti.Probability.stableS1Location α β s m = 0` determines the $S_0$
location `m = β * s * tan (π * α / 2)`, with characteristic function
`exp (-s^α |t|^α (1 - i β sgn(t) tan (π α / 2)))` and exact scale
`stableAttrScale α c = (c / (2 * stableTailConstant α)) ^ (1 / α)`
(equivalently, `s ^ α = c * (Gamma (2 - α) / (α - 1)) * (-cos (π * α / 2))`).

## Main declarations

* `ProbabilityTheory.stableAttrScale`, `ProbabilityTheory.stableAttrLoc`,
  `ProbabilityTheory.stableAttrMeasure`: exact scale, $S_0$ location, and mean-zero totally
  skewed $\alpha$-stable limit law.
* `ProbabilityTheory.tendsto_charFun_sub_one_div_rpow_of_right_tail`,
  `ProbabilityTheory.tendsto_charFun_sub_one_div_rpow_of_left_tail`: exact small-frequency
  characteristic-function expansion $(\varphi_\mu(u) - 1) / |u|^\alpha$ as $u \to 0$.
* `ProbabilityTheory.tendsto_probabilityMeasure_stable_of_right_tail`,
  `ProbabilityTheory.tendsto_probabilityMeasure_stable_of_left_tail`,
  `ProbabilityTheory.tendstoInDistribution_stable_of_right_tail`,
  `ProbabilityTheory.tendstoInDistribution_stable_of_left_tail`: generalized central limit
  theorem for normalized i.i.d. partial sums $n^{-1/\alpha} \sum_{k < n} X_k$.
* `ProbabilityTheory.exists_block_tail_bound_of_stable_tail`: uniform truncation–Chebyshev
  block tail bound $P(|m^{-1/\alpha} \sum_{j \in [a, b)} X_j| \ge \varepsilon) \le
  C \frac{b-a}{m} \varepsilon^{-\alpha}$.
* `ProbabilityTheory.centeredParetoMeasure`,
  `ProbabilityTheory.tendsto_probabilityMeasure_stable_centeredParetoMeasure`: `[Nontrivial]`
  non-vacuity witness on the centered Pareto($\alpha$) distribution.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Exact Limit Stable Law Parameters -/

/-- Exact positive scale parameter for the mean-zero $\alpha$-stable limit law associated with a
one-sided Pareto tail constant $c > 0$ at tail index $\alpha \in (1, 2)$. -/
def stableAttrScale (α c : ℝ) : ℝ≥0 :=
  Real.toNNReal ((c / (2 * TauCeti.Probability.stableTailConstant α)) ^ (1 / α))

/-- Definitional expansion of `ProbabilityTheory.stableAttrScale`. -/
theorem stableAttrScale_def (α c : ℝ) :
    stableAttrScale α c =
      Real.toNNReal ((c / (2 * TauCeti.Probability.stableTailConstant α)) ^ (1 / α)) := (rfl)

/-- Nolan $S_0$ location yielding mean zero (`stableS1Location = 0`) for shape $\alpha \in (1, 2)$,
skewness $\beta$, and scale `stableAttrScale α c`. -/
def stableAttrLoc (α β c : ℝ) : ℝ :=
  β * (stableAttrScale α c : ℝ) * Real.tan (Real.pi * α / 2)

/-- Definitional expansion of `ProbabilityTheory.stableAttrLoc`. -/
theorem stableAttrLoc_def (α β c : ℝ) :
    stableAttrLoc α β c =
      β * (stableAttrScale α c : ℝ) * Real.tan (Real.pi * α / 2) := (rfl)

/-- The mean-zero $\alpha$-stable probability measure in Nolan's $S_0$ parameterization with
skewness $\beta$ and scale `stableAttrScale α c`. -/
def stableAttrMeasure (α β c : ℝ) : Measure ℝ :=
  TauCeti.Probability.stableMeasure α β (stableAttrScale α c) (stableAttrLoc α β c)

/-- Definitional expansion of `ProbabilityTheory.stableAttrMeasure`. -/
theorem stableAttrMeasure_def (α β c : ℝ) :
    stableAttrMeasure α β c =
      TauCeti.Probability.stableMeasure α β (stableAttrScale α c) (stableAttrLoc α β c) := (rfl)

theorem stableAttrScale_nonneg (α c : ℝ) : 0 ≤ (stableAttrScale α c : ℝ) :=
  (stableAttrScale α c).coe_nonneg

theorem stableAttrScale_coe_of_pos {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c) :
    (stableAttrScale α c : ℝ) =
      (c / (2 * TauCeti.Probability.stableTailConstant α)) ^ (1 / α) := by
  have hstc := TauCeti.Probability.stableTailConstant_pos ⟨by linarith [hα.1], hα.2⟩
  rw [stableAttrScale_def, Real.coe_toNNReal]; positivity

/-- For $\alpha \in (1, 2)$ and $c > 0$, `stableAttrScale α c` is strictly positive. -/
theorem stableAttrScale_pos {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c) :
    0 < stableAttrScale α c := by
  have hstc := TauCeti.Probability.stableTailConstant_pos ⟨by linarith [hα.1], hα.2⟩
  rw [← NNReal.coe_pos, stableAttrScale_coe_of_pos hα hc]; positivity

/-- The $\alpha$-th power of `stableAttrScale α c` equals
$c / (2 \cdot \mathrm{stableTailConstant}(\alpha))$. -/
theorem stableAttrScale_rpow {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c) :
    (stableAttrScale α c : ℝ) ^ α = c / (2 * TauCeti.Probability.stableTailConstant α) := by
  have hstc := TauCeti.Probability.stableTailConstant_pos ⟨by linarith [hα.1], hα.2⟩
  rw [stableAttrScale_coe_of_pos hα hc, ← Real.rpow_mul (by positivity),
    one_div_mul_cancel (by linarith [hα.1] : α ≠ 0), Real.rpow_one]

/-- Equivalent Gamma–cosine form of `(stableAttrScale α c) ^ α`:
`s ^ α = c * (Real.Gamma (2 - α) / (α - 1)) * (-Real.cos (Real.pi * α / 2))`. -/
theorem stableAttrScale_rpow_eq_gamma {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c) :
    (stableAttrScale α c : ℝ) ^ α =
      c * (Real.Gamma (2 - α) / (α - 1)) * (-Real.cos (Real.pi * α / 2)) := by
  rw [stableAttrScale_rpow hα hc, TauCeti.Probability.stableTailConstant_def]
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα.1.ne'
  have hG1 : Real.Gamma α = (α - 1) * Real.Gamma (α - 1) := by
    simpa only [sub_add_cancel] using Real.Gamma_add_one hα1
  have hrefl : Real.Gamma (α - 1) * Real.Gamma (2 - α) =
      Real.pi / (-(2 * Real.sin (Real.pi * α / 2) * Real.cos (Real.pi * α / 2))) := by
    have h := Real.Gamma_mul_Gamma_one_sub (α - 1)
    rw [show 1 - (α - 1) = 2 - α by ring, show Real.pi * (α - 1) = Real.pi * α - Real.pi by ring,
      Real.sin_sub_pi, show Real.pi * α = 2 * (Real.pi * α / 2) by ring, Real.sin_two_mul] at h
    exact h
  have hsin_pos : 0 < Real.sin (Real.pi * α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hα.1])
      (by nlinarith [Real.pi_pos, hα.2])
  have hcos_ne : Real.cos (Real.pi * α / 2) ≠ 0 :=
    (Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.pi_pos, hα.1])
      (by nlinarith [Real.pi_pos, hα.2])).ne
  have hGα_pos : 0 < Real.Gamma (α - 1) := Real.Gamma_pos_of_pos (by linarith [hα.1])
  have hG2_eq : Real.Gamma (2 - α) = Real.pi / (Real.Gamma (α - 1) *
      (-(2 * Real.sin (Real.pi * α / 2) * Real.cos (Real.pi * α / 2)))) := by
    rw [mul_comm (Real.Gamma (α - 1)), ← div_div, eq_div_iff hGα_pos.ne', mul_comm, hrefl]
  rw [hG1, hG2_eq]; rw [mul_comm Real.pi α] at hsin_pos hcos_ne ⊢
  field_simp [hα1, hGα_pos.ne', hsin_pos.ne', hcos_ne, Real.pi_ne_zero]

/-- For $\alpha \in (1, 2)$ and $|\beta| \le 1$, `stableAttrMeasure α β c` is a probability
measure. -/
theorem isProbabilityMeasure_stableAttrMeasure {α β : ℝ} (hα : α ∈ Ioo 1 2) (hβ : |β| ≤ 1)
    (c : ℝ) : IsProbabilityMeasure (stableAttrMeasure α β c) :=
  TauCeti.Probability.isProbabilityMeasure_stableMeasure ⟨by linarith [hα.1], hα.2.le⟩ hβ _ _

/-- The $S_1$ location of `stableAttrMeasure α β c` is zero for $\alpha \in (1, 2)$. -/
@[simp]
theorem stableS1Location_stableAttrMeasure {α : ℝ} (hα : α ∈ Ioo 1 2) (β c : ℝ) :
    TauCeti.Probability.stableS1Location α β (stableAttrScale α c) (stableAttrLoc α β c) = 0 := by
  rw [TauCeti.Probability.stableS1Location_of_ne_one hα.1.ne', stableAttrLoc_def]; ring

/-- For $\alpha \in (1, 2)$ and $|\beta| \le 1$, `stableAttrMeasure α β c` has mean zero. -/
theorem integral_id_stableAttrMeasure {α β : ℝ} (hα : α ∈ Ioo 1 2) (hβ : |β| ≤ 1) (c : ℝ) :
    ∫ x, x ∂stableAttrMeasure α β c = 0 := by
  rw [stableAttrMeasure_def, TauCeti.Probability.integral_id_stableMeasure ⟨hα.1, hα.2.le⟩ hβ,
    stableS1Location_stableAttrMeasure hα]

/-- Exact characteristic function of `stableAttrMeasure α β c` for $\alpha \in (1, 2)$ and
$|\beta| \le 1$. -/
theorem charFun_stableAttrMeasure {α β c : ℝ} (hα : α ∈ Ioo 1 2) (hβ : |β| ≤ 1) (t : ℝ) :
    charFun (stableAttrMeasure α β c) t =
      Complex.exp (-((((stableAttrScale α c : ℝ) ^ α * |t| ^ α : ℝ) : ℂ) *
        (1 - ((β * Real.sign t * Real.tan (Real.pi * α / 2) : ℝ) : ℂ) * Complex.I))) := by
  rw [stableAttrMeasure_def,
    TauCeti.Probability.charFun_stableMeasure ⟨by linarith [hα.1], hα.2.le⟩ hβ,
    TauCeti.Probability.stableCharacteristicExponent_add_location_eq_s1_of_ne_one hα.1.ne'
      (by linarith [hα.1]),
    stableS1Location_stableAttrMeasure hα, zero_mul, zero_add]
  congr 1
  rw [abs_mul, NNReal.abs_eq, Real.mul_rpow (stableAttrScale_nonneg α c) (abs_nonneg t)]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-! ### Auxiliary Tail Integrals and Characteristic-Function Expansion at Zero -/

section TailIntegrals

private lemma isProbabilityMeasure_map_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map (fun x ↦ -x)) :=
  (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance

private lemma integrable_id_map_neg {μ : Measure ℝ} (hInt : Integrable id μ) :
    Integrable id (μ.map (fun x ↦ -x)) :=
  (integrable_map_measure aestronglyMeasurable_id measurable_neg.aemeasurable).mpr
    (show Integrable (fun x : ℝ ↦ -x) μ from hInt.neg)

private lemma integral_id_map_neg {μ : Measure ℝ} (hMean : ∫ x, x ∂μ = 0) :
    ∫ x, x ∂(μ.map (fun x ↦ -x)) = 0 := by
  have h1 := integral_map (μ := μ) (φ := fun x : ℝ ↦ -x) (f := id)
    measurable_neg.aemeasurable aestronglyMeasurable_id
  dsimp only [id_eq] at h1; rw [h1, integral_neg, hMean, neg_zero]

private lemma map_neg_real_Ici (μ : Measure ℝ) (y : ℝ) :
    (μ.map (fun x ↦ -x)).real (Ici y) = μ.real (Iic (-y)) := by
  rw [map_measureReal_apply measurable_neg measurableSet_Ici]; congr 1; ext x; simp

private lemma map_neg_real_Iic (μ : Measure ℝ) (y : ℝ) :
    (μ.map (fun x ↦ -x)).real (Iic (-y)) = μ.real (Ici y) := by
  rw [map_measureReal_apply measurable_neg measurableSet_Iic]; congr 1; ext x; simp

private lemma map_neg_real_Ioi (μ : Measure ℝ) (y : ℝ) :
    (μ.map (fun x ↦ -x)).real (Ioi y) = μ.real (Iio (-y)) := by
  rw [map_measureReal_apply measurable_neg measurableSet_Ioi]; congr 1; ext x; simp

private lemma integral_Ioi_rpow_neg_mul_sin {α : ℝ} (hα : α ∈ Ioo 1 2) :
    ∫ y in Ioi (0 : ℝ), y ^ (-α) * Real.sin y =
      Real.pi / (2 * Real.Gamma α * Real.sin (Real.pi * α / 2)) := by
  have h := TauCeti.integral_Ioi_rpow_mul_sin (⟨by linarith [hα.1], by linarith [hα.2]⟩ :
    α - 1 ∈ Ioo (0 : ℝ) 1)
  simp only [smul_eq_mul, sub_add_cancel] at h
  rw [h, show Real.pi * (α - 1) / 2 = Real.pi * α / 2 - Real.pi / 2 by ring,
    Real.cos_sub_pi_div_two]; ring

private lemma integrableOn_rpow_neg_mul_sin {α : ℝ} (hα : α ∈ Ioo 1 2) :
    IntegrableOn (fun y : ℝ ↦ y ^ (-α) * Real.sin y) (Ioi 0) := by
  simpa only [smul_eq_mul, sub_add_cancel] using
    TauCeti.integrableOn_rpow_mul_sin (⟨by linarith [hα.1], by linarith [hα.2]⟩ :
      α - 1 ∈ Ioo (0 : ℝ) 1)

private lemma integral_Ioi_rpow_neg_mul_one_sub_cos {α : ℝ} (hα : α ∈ Ioo 1 2) :
    ∫ y in Ioi (0 : ℝ), y ^ (-α) * (1 - Real.cos y) =
      -(Real.pi / (2 * Real.Gamma α * Real.cos (Real.pi * α / 2))) := by
  have h := TauCeti.integral_Ioi_rpow_neg_mul_one_sub_cos (q := α - 1)
    (by linarith [hα.1]) (by linarith [hα.2]) 1
  simp only [one_mul, abs_one, Real.one_rpow, sub_add_cancel] at h
  rw [h, show Real.pi * (α - 1) / 2 = Real.pi * α / 2 - Real.pi / 2 by ring,
    Real.sin_sub_pi_div_two]; ring

private lemma integrableOn_rpow_neg_mul_one_sub_cos {α : ℝ} (hα : α ∈ Ioo 1 2) :
    IntegrableOn (fun y : ℝ ↦ y ^ (-α) * (1 - Real.cos y)) (Ioi 0) := by
  simpa only [one_mul, sub_add_cancel] using
    TauCeti.integrableOn_rpow_neg_mul_one_sub_cos (q := α - 1) (t := 1)
      (by linarith [hα.1]) (by linarith [hα.2])

/-- Fubini integration-by-parts identity on `[0, ∞)` for a probability measure with finite mean. -/
private lemma integral_pos_integral_eq_integral_tail {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hInt : Integrable id μ) {g : ℝ → ℝ} (hg_cont : Continuous g) {M : ℝ}
    (hg_bound : ∀ y, |g y| ≤ M) :
    IntegrableOn (fun y ↦ g y * μ.real (Ioi y)) (Ioi 0) ∧
      ∫ x in Ici (0 : ℝ), (∫ y in (0 : ℝ)..x, g y) ∂μ =
        ∫ y in Ioi (0 : ℝ), g y * μ.real (Ioi y) := by
  let f : ℝ → ℝ → ℝ := fun x y ↦ if y < x then g y else 0
  have hf_meas : AEStronglyMeasurable (Function.uncurry f)
      ((μ.restrict (Ici 0)).prod (volume.restrict (Ioi 0))) :=
    (hg_cont.comp continuous_snd).measurable.aestronglyMeasurable.piecewise
      (measurableSet_lt measurable_snd measurable_fst).nullMeasurableSet aestronglyMeasurable_const
  have hf_slice : ∀ x : ℝ, Integrable (fun y ↦ f x y) (volume.restrict (Ioi 0)) := fun x ↦ by
    rw [show (fun y ↦ f x y) = (Iio x).indicator g by ext y; simp [f, Set.indicator],
      integrable_indicator_iff measurableSet_Iio]
    change Integrable g ((volume.restrict (Ioi (0 : ℝ))).restrict (Iio x))
    rw [Measure.restrict_restrict measurableSet_Iio, inter_comm]
    exact hg_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hf_int : Integrable (Function.uncurry f)
      ((μ.restrict (Ici 0)).prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff hf_meas]
    refine ⟨ae_of_all _ hf_slice, (hInt.integrableOn.norm.const_mul M).mono'
      hf_meas.norm.integral_prod_right' ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : 0 ≤ x)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hint_ind : IntegrableOn ((Ioo (0 : ℝ) x).indicator (fun _ ↦ M)) (Ioi 0) := by
      rw [integrableOn_indicator_iff (measurableSet_Ioo (a := (0 : ℝ)) (b := x)).nullMeasurableSet,
        show Ioo (0 : ℝ) x ∩ Ioi 0 = Ioo 0 x from inter_eq_left.mpr fun _ h ↦ h.1]
      exact integrableOn_const (hs := measure_Ioo_lt_top.ne)
    calc ∫ y in Ioi (0 : ℝ), ‖f x y‖
        ≤ ∫ y in Ioi (0 : ℝ), (Ioo (0 : ℝ) x).indicator (fun _ ↦ M) y := by
          refine integral_mono_ae (hf_slice x).norm hint_ind ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
          by_cases hlt : y < x
          · simp only [f, hlt, ↓reduceIte, Real.norm_eq_abs,
              Set.indicator_of_mem (show y ∈ Ioo (0 : ℝ) x from ⟨hy, hlt⟩)]; exact hg_bound y
          · simp [f, hlt]
      _ = M * ‖id x‖ := by
          rw [setIntegral_indicator measurableSet_Ioo,
            show Ioi (0 : ℝ) ∩ Ioo 0 x = Ioo 0 x from inter_eq_right.mpr fun _ h ↦ h.1,
            setIntegral_const, Real.volume_real_Ioo_of_le hx, sub_zero, smul_eq_mul,
            mul_comm, Real.norm_eq_abs, id_eq, abs_of_nonneg hx]
  have hinner_y : ∀ y ∈ Ioi (0 : ℝ),
      ∫ x in Ici (0 : ℝ), f x y ∂μ = g y * μ.real (Ioi y) := fun y (hy : 0 < y) ↦ by
    rw [show (fun x ↦ f x y) = (Ioi y).indicator (fun _ ↦ g y) by ext x; simp [f, Set.indicator],
      setIntegral_indicator measurableSet_Ioi,
      show Ici (0 : ℝ) ∩ Ioi y = Ioi y from inter_eq_right.mpr fun z hz ↦ hy.le.trans hz.le,
      setIntegral_const, smul_eq_mul, mul_comm]
  refine ⟨hf_int.integral_prod_right.congr
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy; exact hinner_y y hy), ?_⟩
  have hlhs : ∫ x in Ici (0 : ℝ), (∫ y in Ioi (0 : ℝ), f x y) ∂μ =
      ∫ x in Ici (0 : ℝ), (∫ y in (0 : ℝ)..x, g y) ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ici fun x (hx : 0 ≤ x) ↦ ?_
    rw [show (fun y ↦ f x y) = (Iio x).indicator g by ext y; simp [f, Set.indicator],
      setIntegral_indicator measurableSet_Iio, intervalIntegral.integral_of_le hx,
      integral_Ioc_eq_integral_Ioo]; rfl
  rw [← hlhs, integral_integral_swap hf_int]
  exact setIntegral_congr_fun measurableSet_Ioi hinner_y

/-- Symmetric Fubini integration-by-parts identity on `(-∞, 0)`. -/
private lemma integral_neg_integral_eq_integral_tail {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hInt : Integrable id μ) {g : ℝ → ℝ} (hg_cont : Continuous g) {M : ℝ}
    (hg_bound : ∀ y, |g y| ≤ M) :
    IntegrableOn (fun y ↦ g y * μ.real (Iio (-y))) (Ioi 0) ∧
      ∫ x in Iio (0 : ℝ), (∫ y in (0 : ℝ)..(-x), g y) ∂μ =
        ∫ y in Ioi (0 : ℝ), g y * μ.real (Iio (-y)) := by
  have _ := isProbabilityMeasure_map_neg μ
  obtain ⟨hpos_int, hpos_eq⟩ :=
    integral_pos_integral_eq_integral_tail (integrable_id_map_neg hInt) hg_cont hg_bound
  have hlhs : ∫ x in Ici (0 : ℝ), (∫ y in (0 : ℝ)..x, g y) ∂(μ.map (fun x ↦ -x)) =
      ∫ x in Iio (0 : ℝ), (∫ y in (0 : ℝ)..(-x), g y) ∂μ := by
    have hcont_G : Continuous (fun x : ℝ ↦ ∫ y in (0 : ℝ)..x, g y) :=
      intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.intervalIntegrable a b) 0
    rw [setIntegral_map measurableSet_Ici hcont_G.aestronglyMeasurable measurable_neg.aemeasurable,
      show (fun x : ℝ ↦ -x) ⁻¹' Ici 0 = Iic 0 by ext x; simp, ← Iio_union_right (a := (0 : ℝ)),
      setIntegral_union (by simp) (measurableSet_singleton 0)]
    · simp
    · refine ((hInt.norm.const_mul M).integrableOn).mono'
        ((hcont_G.comp continuous_neg).aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_Iio] with x _
      simpa only [sub_zero, abs_neg, Real.norm_eq_abs, id_eq] using
        intervalIntegral.norm_integral_le_of_norm_le_const (f := g) (a := (0 : ℝ)) (b := -x)
          (C := M) fun y _ ↦ by simpa [Real.norm_eq_abs] using hg_bound y
    · exact integrableOn_singleton (by simp)
  refine ⟨hpos_int.congr_fun (fun y _ ↦ by dsimp only; rw [map_neg_real_Ioi]) measurableSet_Ioi, ?_⟩
  rw [← hlhs, hpos_eq]
  exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by rw [map_neg_real_Ioi]

private lemma integral_Ioi_scale_eq {κ τ : ℝ → ℝ} {u : ℝ} (hu : 0 < u) :
    ∫ y in Ioi (0 : ℝ), u * κ (u * y) * τ y = ∫ w in Ioi (0 : ℝ), κ w * τ (w / u) := by
  have hsub := integral_comp_mul_left_Ioi (fun w ↦ κ w * τ (w / u)) 0 hu
  rw [mul_zero, smul_eq_mul] at hsub
  rw [← mul_inv_cancel_left₀ hu.ne' (∫ w in Ioi (0 : ℝ), κ w * τ (w / u)), ← hsub,
    ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
    rw [mul_div_cancel_left₀ y hu.ne', mul_assoc]

private lemma integrable_cexp_mul_I (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp ((u * x : ℝ) * Complex.I)) μ :=
  Integrable.of_bound (by fun_prop) 1
    (ae_of_all _ fun x ↦ (Complex.norm_exp_ofReal_mul_I (u * x)).le)

private lemma charFun_re_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : ℝ) :
    (charFun μ u).re = ∫ x : ℝ, Real.cos (u * x) ∂μ := by
  rw [charFun_apply_real]
  simp_rw [show ∀ x : ℝ, Complex.exp (↑u * ↑x * Complex.I) =
    Complex.exp ((u * x : ℝ) * Complex.I) from fun x ↦ by push_cast; rfl]
  rw [← RCLike.re_to_complex, ← integral_re (integrable_cexp_mul_I μ u)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    simp [Complex.exp_mul_I, -Complex.ofReal_mul, Complex.cos_ofReal_re])

private lemma charFun_im_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : ℝ) :
    (charFun μ u).im = ∫ x : ℝ, Real.sin (u * x) ∂μ := by
  rw [charFun_apply_real]
  simp_rw [show ∀ x : ℝ, Complex.exp (↑u * ↑x * Complex.I) =
    Complex.exp ((u * x : ℝ) * Complex.I) from fun x ↦ by push_cast; rfl]
  rw [← RCLike.im_to_complex, ← integral_im (integrable_cexp_mul_I μ u)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    simp [Complex.exp_mul_I, -Complex.ofReal_mul, Complex.sin_ofReal_re])

/-- Shared integration-by-parts assembly for `re` and `im` of `charFun μ u - 1`. -/
private lemma integral_split_eq_scaled_tail {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hInt : Integrable id μ) {f g κ : ℝ → ℝ} {M u σ : ℝ} (hu : 0 < u)
    (hg_cont : Continuous g) (hg_bd : ∀ y, |g y| ≤ M) (hf_int : Integrable f μ)
    (hprim : ∀ a : ℝ, ∫ y in (0 : ℝ)..a, g y = f a)
    (hneg_sym : ∀ x : ℝ, f x = σ * f (-x))
    (hκ : ∀ y : ℝ, g y = u * κ (u * y)) :
    ∫ x : ℝ, f x ∂μ =
      ∫ w in Ioi (0 : ℝ), κ w * (μ.real (Ioi (w / u)) + σ * μ.real (Iio (-(w / u)))) := by
  obtain ⟨hpos_int, hpos_eq⟩ := integral_pos_integral_eq_integral_tail hInt hg_cont hg_bd
  obtain ⟨hneg_int, hneg_eq⟩ := integral_neg_integral_eq_integral_tail hInt hg_cont hg_bd
  have hsplit := integral_add_compl (s := Ici (0 : ℝ)) measurableSet_Ici hf_int
  rw [compl_Ici] at hsplit; rw [← hsplit]
  have hpos' : ∫ x in Ici (0 : ℝ), f x ∂μ = ∫ y in Ioi (0 : ℝ), g y * μ.real (Ioi y) := by
    simpa only [hprim] using hpos_eq
  have hneg' : ∫ x in Iio (0 : ℝ), f x ∂μ =
      σ * ∫ y in Ioi (0 : ℝ), g y * μ.real (Iio (-y)) := by
    rw [setIntegral_congr_fun measurableSet_Iio (fun x _ ↦ hneg_sym x), integral_const_mul]
    congr 1; simpa only [hprim] using hneg_eq
  rw [hpos', hneg', ← integral_const_mul, ← integral_add hpos_int (hneg_int.const_mul σ),
    ← integral_Ioi_scale_eq (κ := κ) (τ := fun y ↦ μ.real (Ioi y) + σ * μ.real (Iio (-y))) hu]
  exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by rw [hκ]; ring

/-- Exact real-part scaled-tail identity for $u > 0$. -/
private lemma re_charFun_sub_one_eq_scaled_tail {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hInt : Integrable id μ) {u : ℝ} (hu : 0 < u) :
    (charFun μ u - 1).re =
      -(∫ w in Ioi (0 : ℝ), Real.sin w *
        (μ.real (Ioi (w / u)) + μ.real (Iio (-(w / u))))) := by
  have hg_cont : Continuous (fun y : ℝ ↦ u * Real.sin (u * y)) := by fun_prop
  have hcos_int : Integrable (fun x : ℝ ↦ Real.cos (u * x)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
      simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (u * x))
  have hprim : ∀ a : ℝ, ∫ y in (0 : ℝ)..a, u * Real.sin (u * y) = 1 - Real.cos (u * a) := fun a ↦ by
    have hderiv : ∀ y ∈ uIcc (0 : ℝ) a,
        HasDerivAt (fun y : ℝ ↦ -Real.cos (u * y)) (u * Real.sin (u * y)) y := fun y _ ↦ by
      convert (((hasDerivAt_id' y).const_mul u).cos).fun_neg using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable _ _)]
    simp; ring
  have htot := integral_split_eq_scaled_tail (f := fun x ↦ 1 - Real.cos (u * x))
    (g := fun y ↦ u * Real.sin (u * y)) (κ := Real.sin) (M := u) (σ := 1) hInt hu hg_cont
    (fun y ↦ by
      rw [abs_mul, abs_of_pos hu]; exact mul_le_of_le_one_right hu.le (Real.abs_sin_le_one _))
    ((integrable_const (1 : ℝ)).sub hcos_int) hprim
    (fun x ↦ by simp [mul_neg, Real.cos_neg]) (fun y ↦ rfl)
  rw [Complex.sub_re, Complex.one_re, charFun_re_eq, ← neg_inj]
  rw [show -((∫ x : ℝ, Real.cos (u * x) ∂μ) - 1) = ∫ x : ℝ, (1 - Real.cos (u * x)) ∂μ by
    rw [integral_sub (integrable_const 1) hcos_int, integral_const, probReal_univ, smul_eq_mul,
      mul_one]; ring, htot]
  simp only [neg_neg, one_mul]

/-- Exact imaginary-part scaled-tail identity for a mean-zero probability measure and $u > 0$. -/
private lemma im_charFun_sub_one_eq_scaled_tail {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0) {u : ℝ} (hu : 0 < u) :
    (charFun μ u - 1).im =
      ∫ w in Ioi (0 : ℝ), (Real.cos w - 1) *
        (μ.real (Ioi (w / u)) - μ.real (Iio (-(w / u)))) := by
  have hg_cont : Continuous (fun y : ℝ ↦ u * (Real.cos (u * y) - 1)) := by fun_prop
  have hsin_only : Integrable (fun x : ℝ ↦ Real.sin (u * x)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
      simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (u * x))
  have hprim : ∀ a : ℝ, ∫ y in (0 : ℝ)..a, u * (Real.cos (u * y) - 1) =
      Real.sin (u * a) - u * a := fun a ↦ by
    have hderiv : ∀ y ∈ uIcc (0 : ℝ) a,
        HasDerivAt (fun y : ℝ ↦ Real.sin (u * y) - u * y) (u * (Real.cos (u * y) - 1)) y :=
      fun y _ ↦ by
        convert (((hasDerivAt_id' y).const_mul u).sin).fun_sub ((hasDerivAt_id' y).const_mul u)
          using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable _ _)]
    simp
  have htot := integral_split_eq_scaled_tail (f := fun x ↦ Real.sin (u * x) - u * x)
    (g := fun y ↦ u * (Real.cos (u * y) - 1)) (κ := fun w ↦ Real.cos w - 1) (M := 2 * u)
    (σ := -1) hInt hu hg_cont (fun y ↦ by
      rw [abs_mul, abs_of_pos hu]
      nlinarith [abs_sub (Real.cos (u * y)) 1, Real.abs_cos_le_one (u * y), abs_one (α := ℝ)])
    (hsin_only.sub (hInt.const_mul u)) hprim
    (fun x ↦ by simp [mul_neg, Real.sin_neg]; ring) (fun y ↦ rfl)
  have hsub : ∫ x : ℝ, (Real.sin (u * x) - u * x) ∂μ =
      (∫ x : ℝ, Real.sin (u * x) ∂μ) - ∫ x : ℝ, u * x ∂μ :=
    integral_sub hsin_only (hInt.const_mul u)
  rw [Complex.sub_im, Complex.one_im, sub_zero, charFun_im_eq,
    show ∫ x : ℝ, Real.sin (u * x) ∂μ = ∫ x : ℝ, (Real.sin (u * x) - u * x) ∂μ by
      rw [hsub, integral_const_mul, hMean, mul_zero, sub_zero], htot]
  simp only [neg_one_mul, ← sub_eq_add_neg]

/-- Convert an `Ici` power-law tail limit to the matching `Ioi` tail limit. -/
private lemma tendsto_rpow_mul_Ioi_of_Ici {μ : Measure ℝ} [IsFiniteMeasure μ] {α L : ℝ}
    (h : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 L)) :
    Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ioi y)) atTop (𝓝 L) := by
  have hscale : ∀ c : ℝ, 1 < c →
      Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici (c * y))) atTop (𝓝 (L / c ^ α)) := fun c hc ↦ by
    have hc0 : 0 < c := zero_lt_one.trans hc
    refine ((h.comp (tendsto_id.const_mul_atTop hc0)).div_const (c ^ α)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    simp only [Function.comp_apply, id_eq]
    rw [Real.mul_rpow hc0.le hy, mul_assoc,
      mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hc0 α).ne']
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hC : Tendsto (fun c : ℝ ↦ L / c ^ α) (𝓝[>] 1) (𝓝 L) := by
      have hcont : ContinuousAt (fun c : ℝ ↦ L / c ^ α) 1 :=
        continuousAt_const.div (continuousAt_rpow_const (1 : ℝ) α (by simp)) (by simp)
      simpa only [Real.one_rpow, div_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have h1 : ∀ᶠ c : ℝ in 𝓝[>] 1, 1 < c := self_mem_nhdsWithin
    obtain ⟨c, hc1, hca⟩ := (h1.and (hC.eventually (lt_mem_nhds ha))).exists
    filter_upwards [(hscale c hc1).eventually (lt_mem_nhds hca),
      eventually_gt_atTop (0 : ℝ)] with y hy hy0
    have hmono : μ.real (Ici (c * y)) ≤ μ.real (Ioi y) :=
      measureReal_mono fun z (hz : c * y ≤ z) ↦ lt_of_lt_of_le (lt_mul_of_one_lt_left hy0 hc1) hz
    exact hy.trans_le (mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hy0.le α))
  · filter_upwards [h.eventually (gt_mem_nhds hb), eventually_ge_atTop (0 : ℝ)] with y hy hy0
    exact (mul_le_mul_of_nonneg_left (measureReal_mono Ioi_subset_Ici_self)
      (Real.rpow_nonneg hy0 α)).trans_lt hy

/-- Global power-law bound on a probability measure's tail set from its asymptotic limit. -/
private lemma exists_tail_const_bound_set {μ : Measure ℝ} [IsProbabilityMeasure μ] {α L : ℝ}
    {S : ℝ → Set ℝ} (hα : 0 < α)
    (h : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (S y)) atTop (𝓝 L)) :
    ∃ K > 0, ∀ y > 0, μ.real (S y) ≤ K * y ^ (-α) := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds (lt_add_one L)))
  let R₀ : ℝ := max R 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  let K : ℝ := max (max (L + 1) (R₀ ^ α)) 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨K, hK_pos, fun y hy ↦ ?_⟩
  have h1 : y ^ α * μ.real (S y) ≤ K := by
    by_cases hyR : R₀ ≤ y
    · exact (hR y ((le_max_left R 1).trans hyR)).le.trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · push Not at hyR
      have hle1 : μ.real (S y) ≤ 1 := by
        rw [← probReal_univ (μ := μ)]; exact measureReal_mono (subset_univ _)
      calc y ^ α * μ.real (S y) ≤ y ^ α * 1 :=
            mul_le_mul_of_nonneg_left hle1 (Real.rpow_nonneg hy.le α)
        _ ≤ R₀ ^ α := by rw [mul_one]; exact Real.rpow_le_rpow hy.le hyR.le hα.le
        _ ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  rw [Real.rpow_neg hy.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hy α), mul_comm]
  exact h1

/-- Unified dominated-convergence limit for scaled tail integrals against a kernel `κ`. -/
private lemma tendsto_integral_scaled_tail_mul {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α c K₁ K₂ : ℝ} (hR_open : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ioi y)) atTop (𝓝 c))
    (hL_open : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iio (-y))) atTop (𝓝 0))
    (hbdR : ∀ y > 0, y ^ α * μ.real (Ioi y) ≤ K₁) (hbdL : ∀ y > 0, y ^ α * μ.real (Iio (-y)) ≤ K₂)
    {κ : ℝ → ℝ} (hκ_cont : Continuous κ)
    (hκ_int : IntegrableOn (fun w : ℝ ↦ w ^ (-α) * κ w) (Ioi 0)) {σ : ℝ} (hσ : |σ| = 1) :
    Tendsto (fun u : ℝ ↦ (∫ w in Ioi (0 : ℝ), κ w *
        (μ.real (Ioi (w / u)) + σ * μ.real (Iio (-(w / u))))) / u ^ α)
      (𝓝[>] 0) (𝓝 (c * ∫ w in Ioi (0 : ℝ), w ^ (-α) * κ w)) := by
  have hmeas_R : ∀ u : ℝ, Measurable (fun w : ℝ ↦ μ.real (Ioi (w / u))) := fun u ↦
    (Antitone.measurable fun _ _ hab ↦ measureReal_mono (Ioi_subset_Ioi hab)).comp
      (measurable_id.div_const u)
  have hmeas_L : ∀ u : ℝ, Measurable (fun w : ℝ ↦ μ.real (Iio (-(w / u)))) := fun u ↦
    (Antitone.measurable fun _ _ hab ↦
      measureReal_mono (Iio_subset_Iio (neg_le_neg hab))).comp (measurable_id.div_const u)
  let F : ℝ → ℝ → ℝ := fun u w ↦
    κ w * ((w / u) ^ α * (μ.real (Ioi (w / u)) + σ * μ.real (Iio (-(w / u))))) * w ^ (-α)
  have hdom : Tendsto (fun u : ℝ ↦ ∫ w in Ioi (0 : ℝ), F u w) (𝓝[>] 0)
      (𝓝 (∫ w in Ioi (0 : ℝ), c * (w ^ (-α) * κ w))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun w : ℝ ↦ (K₁ + K₂) * |w ^ (-α) * κ w|) ?_ ?_ (hκ_int.norm.const_mul (K₁ + K₂)) ?_
    · filter_upwards [self_mem_nhdsWithin] with u _
      exact ((hκ_cont.measurable.mul (((measurable_id.div_const u).pow_const α).mul
        ((hmeas_R u).add ((hmeas_L u).const_mul σ)))).mul
        (measurable_id.pow_const (-α))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
      have hwu : 0 < w / u := div_pos hw hu
      have htail_le : |(w / u) ^ α * (μ.real (Ioi (w / u)) + σ * μ.real (Iio (-(w / u))))| ≤
          K₁ + K₂ := by
        rw [mul_add, ← mul_assoc, mul_comm ((w / u) ^ α) σ, mul_assoc]
        calc |(w / u) ^ α * μ.real (Ioi (w / u)) + σ * ((w / u) ^ α * μ.real (Iio (-(w / u))))|
            ≤ |(w / u) ^ α * μ.real (Ioi (w / u))| +
                |σ * ((w / u) ^ α * μ.real (Iio (-(w / u))))| := abs_add_le _ _
          _ = (w / u) ^ α * μ.real (Ioi (w / u)) + (w / u) ^ α * μ.real (Iio (-(w / u))) := by
              rw [abs_mul σ, hσ, one_mul,
                abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hwu.le α) measureReal_nonneg),
                abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hwu.le α) measureReal_nonneg)]
          _ ≤ K₁ + K₂ := add_le_add (hbdR _ hwu) (hbdL _ hwu)
      rw [Real.norm_eq_abs]
      calc |F u w| = |κ w| *
            |(w / u) ^ α * (μ.real (Ioi (w / u)) + σ * μ.real (Iio (-(w / u))))| * w ^ (-α) := by
            simp only [F, abs_mul, abs_of_nonneg (Real.rpow_nonneg hw.le (-α))]
        _ ≤ |κ w| * (K₁ + K₂) * w ^ (-α) := by gcongr
        _ = (K₁ + K₂) * |w ^ (-α) * κ w| := by
            rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hw.le (-α))]; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
      have hsum := (hR_open.add (hL_open.const_mul σ)).comp
        (show Tendsto (fun u : ℝ ↦ w / u) (𝓝[>] 0) atTop by
          simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hw)
      rw [mul_zero, add_zero] at hsum
      have htail_lim := hsum.congr fun u ↦ show _ = (w / u) ^ α *
        (μ.real (Ioi (w / u)) + σ * μ.real (Iio (-(w / u)))) by dsimp only [Function.comp_def]; ring
      simpa only [F, show κ w * c * w ^ (-α) = c * (w ^ (-α) * κ w) by ring] using
        ((tendsto_const_nhds (x := κ w)).mul htail_lim).mul_const (w ^ (-α))
  rw [integral_const_mul] at hdom; refine hdom.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  rw [← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) ↦ ?_
  dsimp only [F]
  rw [show κ w * ((w / u) ^ α * (μ.real (Ioi (w / u)) + σ * μ.real (Iio (-(w / u))))) * w ^ (-α) =
      κ w * (μ.real (Ioi (w / u)) + σ * μ.real (Iio (-(w / u)))) * ((w / u) ^ α * w ^ (-α)) by ring,
    Real.div_rpow hw.le hu.le, div_mul_eq_mul_div, ← Real.rpow_add hw, add_neg_cancel,
    Real.rpow_zero, one_div, ← div_eq_mul_inv]

/-- One-sided (`u → 0⁺`) characteristic-function expansion for a mean-zero probability measure
with right Pareto tail $c y^{-\alpha}$ and negligible left tail $o(y^{-\alpha})$. -/
private lemma tendsto_charFun_sub_one_div_rpow_nhdsGT_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c) (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 0)) :
    Tendsto (fun u : ℝ ↦ (charFun μ u - 1) / ((u ^ α : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (-((((stableAttrScale α c : ℝ) ^ α : ℝ) : ℂ) *
        (1 - (Real.tan (Real.pi * α / 2) : ℂ) * Complex.I)))) := by
  have hα0 : 0 < α := by linarith [hα.1]
  have _ := isProbabilityMeasure_map_neg μ
  have hR_open := tendsto_rpow_mul_Ioi_of_Ici hRight
  have hL_open : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iio (-y))) atTop (𝓝 0) :=
    (tendsto_rpow_mul_Ioi_of_Ici (hLeft.congr fun y ↦ by rw [← map_neg_real_Ici])).congr fun y ↦ by
      rw [map_neg_real_Ioi]
  obtain ⟨K₁, _, hbdR'⟩ := exists_tail_const_bound_set (S := Ioi) hα0 hR_open
  obtain ⟨K₂, _, hbdL'⟩ := exists_tail_const_bound_set (S := fun y ↦ Iio (-y)) hα0 hL_open
  have toMul : ∀ {K : ℝ} {S : ℝ → Set ℝ}, (∀ y > 0, μ.real (S y) ≤ K * y ^ (-α)) →
      ∀ y > 0, y ^ α * μ.real (S y) ≤ K := fun hbd y hy ↦ by
    have := mul_le_mul_of_nonneg_left (hbd y hy) (Real.rpow_nonneg hy.le α)
    rwa [mul_left_comm, ← Real.rpow_add hy, add_neg_cancel, Real.rpow_zero, mul_one] at this
  have hG : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
  have hsin : Real.sin (Real.pi * α / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hα.1])
      (by nlinarith [Real.pi_pos, hα.2])).ne'
  have hcos : Real.cos (Real.pi * α / 2) ≠ 0 :=
    (Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.pi_pos, hα.1])
      (by nlinarith [Real.pi_pos, hα.2])).ne
  have hre : Tendsto (fun u : ℝ ↦ ((charFun μ u - 1) / ((u ^ α : ℝ) : ℂ)).re) (𝓝[>] 0)
      (𝓝 (-((stableAttrScale α c : ℝ) ^ α))) := by
    have hlim := (tendsto_integral_scaled_tail_mul (κ := Real.sin) hR_open hL_open (toMul hbdR')
      (toMul hbdL') Real.continuous_sin (integrableOn_rpow_neg_mul_sin hα) (σ := 1)
      (by norm_num)).neg
    rw [integral_Ioi_rpow_neg_mul_sin hα, show -(c * (Real.pi / (2 * Real.Gamma α *
      Real.sin (Real.pi * α / 2)))) = -((stableAttrScale α c : ℝ) ^ α) by
        rw [stableAttrScale_rpow hα hc, TauCeti.Probability.stableTailConstant_def]
        field_simp [hG, hsin, Real.pi_ne_zero]] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    rw [Complex.div_ofReal_re, re_charFun_sub_one_eq_scaled_tail hInt hu, neg_div]
    simp only [one_mul]
  have him : Tendsto (fun u : ℝ ↦ ((charFun μ u - 1) / ((u ^ α : ℝ) : ℂ)).im) (𝓝[>] 0)
      (𝓝 ((stableAttrScale α c : ℝ) ^ α * Real.tan (Real.pi * α / 2))) := by
    have hlim := tendsto_integral_scaled_tail_mul (κ := fun w ↦ Real.cos w - 1) hR_open hL_open
      (toMul hbdR') (toMul hbdL') (Real.continuous_cos.sub continuous_const)
      ((integrableOn_rpow_neg_mul_one_sub_cos hα).neg.congr_fun
        (fun w _ ↦ by simp only [Pi.neg_apply]; ring) measurableSet_Ioi) (σ := -1) (by norm_num)
    rw [show ∫ w in Ioi (0 : ℝ), w ^ (-α) * (Real.cos w - 1) =
        -(∫ w in Ioi (0 : ℝ), w ^ (-α) * (1 - Real.cos w)) by
          rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by ring,
      integral_Ioi_rpow_neg_mul_one_sub_cos hα,
      show c * -(-(Real.pi / (2 * Real.Gamma α * Real.cos (Real.pi * α / 2)))) =
        (stableAttrScale α c : ℝ) ^ α * Real.tan (Real.pi * α / 2) by
          rw [stableAttrScale_rpow hα hc, TauCeti.Probability.stableTailConstant_def,
            Real.tan_eq_sin_div_cos]; field_simp [hG, hsin, hcos, Real.pi_ne_zero]] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    rw [Complex.div_ofReal_im, im_charFun_sub_one_eq_scaled_tail hInt hMean hu]
    simp only [neg_one_mul, ← sub_eq_add_neg]
  have hcomb : Tendsto (fun u : ℝ ↦
      (((charFun μ u - 1) / ((u ^ α : ℝ) : ℂ)).re : ℂ) +
        (((charFun μ u - 1) / ((u ^ α : ℝ) : ℂ)).im : ℂ) * Complex.I) (𝓝[>] 0)
      (𝓝 (((-((stableAttrScale α c : ℝ) ^ α) : ℝ) : ℂ) +
        (((stableAttrScale α c : ℝ) ^ α * Real.tan (Real.pi * α / 2) : ℝ) : ℂ) * Complex.I)) :=
    ((Complex.continuous_ofReal.tendsto _).comp hre).add
      (((Complex.continuous_ofReal.tendsto _).comp him).mul_const Complex.I)
  rw [show (((-((stableAttrScale α c : ℝ) ^ α) : ℝ) : ℂ)) +
      (((stableAttrScale α c : ℝ) ^ α * Real.tan (Real.pi * α / 2) : ℝ) : ℂ) * Complex.I =
      -((((stableAttrScale α c : ℝ) ^ α : ℝ) : ℂ) *
        (1 - (Real.tan (Real.pi * α / 2) : ℂ) * Complex.I)) by push_cast; ring] at hcomb
  exact hcomb.congr fun u ↦ Complex.re_add_im _

end TailIntegrals

/-! ### Small-Frequency Characteristic-Function Expansions -/

/-- **Characteristic-function expansion at zero (spectrally positive / right Pareto tail)**:
$(\varphi_\mu(u) - 1) / |u|^\alpha + s(\alpha, c)^\alpha (1 - i \mathrm{sgn}(u) \tan(\pi\alpha/2))
\to 0$ as $u \to 0$ along `𝓝[≠] 0`. -/
theorem tendsto_charFun_sub_one_div_rpow_of_right_tail {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c) (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 0)) :
    Tendsto (fun u : ℝ ↦ (charFun μ u - 1) / ((|u| ^ α : ℝ) : ℂ) +
        (((stableAttrScale α c : ℝ) ^ α : ℝ) : ℂ) *
          (1 - ((Real.sign u * Real.tan (Real.pi * α / 2) : ℝ) : ℂ) * Complex.I))
      (𝓝[≠] 0) (𝓝 0) := by
  have hpos : Tendsto (fun u : ℝ ↦ (charFun μ u - 1) / ((|u| ^ α : ℝ) : ℂ) +
      (((stableAttrScale α c : ℝ) ^ α : ℝ) : ℂ) *
        (1 - ((Real.sign u * Real.tan (Real.pi * α / 2) : ℝ) : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 0) := by
    have h0 := (tendsto_charFun_sub_one_div_rpow_nhdsGT_zero hα hc hInt hMean hRight
      hLeft).add_const ((((stableAttrScale α c : ℝ) ^ α : ℝ) : ℂ) *
        (1 - (Real.tan (Real.pi * α / 2) : ℂ) * Complex.I))
    rw [neg_add_cancel] at h0; refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    rw [abs_of_pos hu, Real.sign_of_pos hu, one_mul]
  have hneg : Tendsto (fun u : ℝ ↦ (charFun μ u - 1) / ((|u| ^ α : ℝ) : ℂ) +
      (((stableAttrScale α c : ℝ) ^ α : ℝ) : ℂ) *
        (1 - ((Real.sign u * Real.tan (Real.pi * α / 2) : ℝ) : ℂ) * Complex.I))
      (𝓝[<] 0) (𝓝 0) := by
    have hneg_map : Tendsto (fun u : ℝ ↦ -u) (𝓝[<] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using continuous_neg.tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with u (hu : u < 0); exact neg_pos.mpr hu)
    have hconj := (Complex.continuous_conj.tendsto 0).comp (hpos.comp hneg_map)
    rw [map_zero] at hconj; refine hconj.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : u < 0)
    simp only [Function.comp_apply, map_add, map_div₀, map_sub, map_one, map_mul,
      Complex.conj_ofReal, Complex.conj_I, abs_neg, Real.sign_of_pos (neg_pos.mpr hu),
      Real.sign_of_neg hu]
    rw [show starRingEnd ℂ (charFun μ (-u)) = charFun μ u by
      rw [charFun_neg, starRingEnd_self_apply]]; push_cast; ring
  rw [← nhdsLT_sup_nhdsGT]; exact tendsto_sup.mpr ⟨hneg, hpos⟩

/-- **Characteristic-function expansion at zero (spectrally negative / left Pareto tail)**:
derived from `tendsto_charFun_sub_one_div_rpow_of_right_tail` by reflection $x \mapsto -x$. -/
theorem tendsto_charFun_sub_one_div_rpow_of_left_tail {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c) (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 c))
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 0)) :
    Tendsto (fun u : ℝ ↦ (charFun μ u - 1) / ((|u| ^ α : ℝ) : ℂ) +
        (((stableAttrScale α c : ℝ) ^ α : ℝ) : ℂ) *
          (1 + ((Real.sign u * Real.tan (Real.pi * α / 2) : ℝ) : ℂ) * Complex.I))
      (𝓝[≠] 0) (𝓝 0) := by
  have _ := isProbabilityMeasure_map_neg μ
  have hν := tendsto_charFun_sub_one_div_rpow_of_right_tail hα hc (integrable_id_map_neg hInt)
    (integral_id_map_neg hMean) (hLeft.congr fun y ↦ by rw [← map_neg_real_Ici])
    (hRight.congr fun y ↦ by rw [← map_neg_real_Iic])
  have hneg_map : Tendsto (fun u : ℝ ↦ -u) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using continuous_neg.tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with u hu; exact neg_ne_zero.mpr hu)
  refine (hν.comp hneg_map).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u _
  have hcf : charFun (μ.map (fun x ↦ -x)) (-u) = charFun μ u := by
    rw [show (fun x : ℝ ↦ -x) = fun x ↦ 0 + (-1 : ℝ) * x by ext x; ring,
      TauCeti.Probability.charFun_map_affine]; simp
  simp only [Function.comp_apply, hcf, abs_neg, Real.sign_neg]; push_cast; ring

/-! ### Generalized Central Limit Theorem (Domain of Normal Attraction) -/

section GeneralizedCLT

/-- If $n (z_n - 1) \to w$ in $\mathbb{C}$ as $n \to \infty$, then $z_n^n \to e^w$. -/
private lemma tendsto_pow_exp_of_tendsto_mul_sub_one {z : ℕ → ℂ} {w : ℂ}
    (h : Tendsto (fun n : ℕ ↦ (n : ℂ) * (z n - 1)) atTop (𝓝 w)) :
    Tendsto (fun n : ℕ ↦ z n ^ n) atTop (𝓝 (Complex.exp w)) := by
  have hz_sub : Tendsto (fun n : ℕ ↦ z n - 1) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℂ))⁻¹) atTop (𝓝 0) :=
      ((Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).congr fun n ↦ by simp
    have hmul := hinv.mul h; rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega) : (n : ℂ) ≠ 0)]
  have hz_norm : Tendsto (fun n : ℕ ↦ ‖z n - 1‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hz_sub.norm
  have hlog : Tendsto (fun n : ℕ ↦ (n : ℂ) * Complex.log (z n)) atTop (𝓝 w) := by
    have hdiff : Tendsto (fun n : ℕ ↦ (n : ℂ) * (Complex.log (z n) - (z n - 1))) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa only [mul_zero] using h.norm.mul hz_norm))
      filter_upwards [hz_norm.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn
      have hlog_bd :=
        Complex.norm_log_one_add_sub_self_le (z := z n - 1) (lt_trans hn (by norm_num))
      rw [show 1 + (z n - 1) = z n by ring] at hlog_bd
      have hinv2 : (1 - ‖z n - 1‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
      calc ‖(n : ℂ) * (Complex.log (z n) - (z n - 1))‖
          = ‖(n : ℂ)‖ * ‖Complex.log (z n) - (z n - 1)‖ := norm_mul _ _
        _ ≤ ‖(n : ℂ)‖ * (‖z n - 1‖ ^ 2 * (1 - ‖z n - 1‖)⁻¹ / 2) := by gcongr
        _ ≤ ‖(n : ℂ)‖ * (‖z n - 1‖ ^ 2 * 2 / 2) := by gcongr
        _ = ‖(n : ℂ) * (z n - 1)‖ * ‖z n - 1‖ := by rw [norm_mul]; ring
    simpa only [zero_add] using (hdiff.add h).congr fun n ↦ by ring
  refine (Complex.continuous_exp.tendsto w |>.comp hlog).congr' ?_
  filter_upwards [hz_norm.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn
  have hzne : z n ≠ 0 := by intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hn; linarith
  change Complex.exp ((n : ℂ) * Complex.log (z n)) = z n ^ n
  rw [Complex.exp_natCast_mul, Complex.exp_log hzne]

/-- Pointwise convergence of normalized i.i.d. partial-sum characteristic functions to
`charFun (stableAttrMeasure α 1 c)` in the spectrally positive case. -/
private lemma tendsto_charFun_iid_sum_of_right_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ charFun (P.map (fun ω ↦
        ((n : ℝ) ^ (1 / α))⁻¹ * ∑ k ∈ Finset.range n, X k ω)) t)
      atTop (𝓝 (charFun (stableAttrMeasure α 1 c) t)) := by
  have hα0 : 0 < α := by linarith [hα.1]
  have hcf_eq : ∀ n : ℕ, charFun (P.map (fun ω ↦
      ((n : ℝ) ^ (1 / α))⁻¹ * ∑ k ∈ Finset.range n, X k ω)) t =
      charFun μ (((n : ℝ) ^ (1 / α))⁻¹ * t) ^ n := fun n ↦ by
    have hmap_comp : P.map (fun ω ↦ ((n : ℝ) ^ (1 / α))⁻¹ * ∑ k ∈ Finset.range n, X k ω) =
        (P.map (fun ω ↦ ∑ k ∈ Finset.range n, X k ω)).map
          (fun x ↦ 0 + ((n : ℝ) ^ (1 / α))⁻¹ * x) := by
      rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop)
        (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hLaw k).aemeasurable)]; congr 1; ext ω; simp
    rw [hmap_comp, TauCeti.Probability.charFun_map_affine]
    simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul]
    rw [show (fun ω ↦ ∑ k ∈ Finset.range n, X k ω) = fun ω ↦ ∑ k : Fin n, X k.val ω from
      funext fun ω ↦ (Fin.sum_univ_eq_sum_range (fun k ↦ X k ω) n).symm,
      congr_fun ((hIndep.precomp Fin.val_injective).charFun_map_fun_sum_eq_prod
        (fun k : Fin n ↦ (hLaw k.val).aemeasurable)) (((n : ℝ) ^ (1 / α))⁻¹ * t)]
    simp only [Finset.prod_apply, (hLaw _).map_eq, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  simp_rw [hcf_eq]; rw [charFun_stableAttrMeasure hα (by simp : |(1 : ℝ)| ≤ 1)]
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Real.zero_rpow hα0.ne']
  · have hu_zero : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / α))⁻¹ * t) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop
          (by positivity : (0 : ℝ) < 1 / α)).comp tendsto_natCast_atTop_atTop)).mul_const t) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact mul_ne_zero (inv_ne_zero (Real.rpow_pos_of_pos
        (Nat.cast_pos.mpr (by omega)) _).ne') ht
    let a_t : ℂ := ((|t| ^ α : ℝ) : ℂ)
    let b_s : ℂ := (((stableAttrScale α c : ℝ) ^ α : ℝ) : ℂ)
    let c_i : ℂ := 1 - ((Real.sign t * Real.tan (Real.pi * α / 2) : ℝ) : ℂ) * Complex.I
    refine tendsto_pow_exp_of_tendsto_mul_sub_one ?_
    have hscaled := (((tendsto_charFun_sub_one_div_rpow_of_right_tail hα hc hInt hMean hRight
      hLeft).comp hu_zero).const_mul a_t).sub_const (a_t * (b_s * c_i))
    simp only [mul_zero, zero_sub] at hscaled
    rw [show -(a_t * (b_s * c_i)) = -((((stableAttrScale α c : ℝ) ^ α * |t| ^ α : ℝ) : ℂ) *
      (1 - ((1 * Real.sign t * Real.tan (Real.pi * α / 2) : ℝ) : ℂ) * Complex.I)) by
      dsimp only [a_t, b_s, c_i]; push_cast; ring] at hscaled
    refine hscaled.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hrp : 0 < ((n : ℝ) ^ (1 / α))⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos hn0 _)
    have habs : |((n : ℝ) ^ (1 / α))⁻¹ * t| ^ α = (n : ℝ)⁻¹ * |t| ^ α := by
      rw [abs_mul, abs_of_pos hrp, Real.mul_rpow hrp.le (abs_nonneg t),
        Real.inv_rpow (Real.rpow_nonneg hn0.le _), ← Real.rpow_mul hn0.le,
        one_div_mul_cancel hα0.ne', Real.rpow_one]
    have hsign : Real.sign (((n : ℝ) ^ (1 / α))⁻¹ * t) = Real.sign t := by
      rcases lt_or_gt_of_ne ht with hlt | hgt
      · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hrp hlt), Real.sign_of_neg hlt]
      · rw [Real.sign_of_pos (mul_pos hrp hgt), Real.sign_of_pos hgt]
    simp only [Function.comp_apply, habs, hsign]
    have htα : a_t ≠ 0 := by
      dsimp only [a_t]; exact_mod_cast (Real.rpow_pos_of_pos (abs_pos.mpr ht) α).ne'
    have hnC : ((n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    dsimp only [a_t, b_s, c_i] at htα ⊢; push_cast; field_simp [htα, hnC]; ring

/-- **Generalized Central Limit Theorem (`ProbabilityMeasure` form, right Pareto tail)**:
weak convergence of normalized partial sums $n^{-1/\alpha} \sum_{k < n} X_k$ to
`stableAttrMeasure α 1 c`. -/
theorem tendsto_probabilityMeasure_stable_of_right_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n : ℕ ↦ ⟨P.map (fun ω ↦ ((n : ℝ) ^ (1 / α))⁻¹ * ∑ k ∈ Finset.range n, X k ω),
        (Measure.isProbabilityMeasure_map_iff (aemeasurable_const.mul
          (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hLaw k).aemeasurable))).mpr inferInstance⟩)
      atTop (𝓝 ⟨stableAttrMeasure α 1 c,
        isProbabilityMeasure_stableAttrMeasure hα (by simp) c⟩) :=
  ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦
    tendsto_charFun_iid_sum_of_right_tail hα hc hIndep hLaw hInt hMean hRight hLeft t

/-- **Generalized Central Limit Theorem (`TendstoInDistribution` form, right Pareto tail)**:
convergence in distribution of $n^{-1/\alpha} \sum_{k < n} X_k$ to `stableAttrMeasure α 1 c`. -/
theorem tendstoInDistribution_stable_of_right_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 0))
    (hZ : HasLaw Z (stableAttrMeasure α 1 c) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ ((n : ℝ) ^ (1 / α))⁻¹ * ∑ k ∈ Finset.range n, X k ω)
      atTop Z (fun _ ↦ P) P' := by
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hLaw k).aemeasurable))
    hZ.aemeasurable fun t ↦ ?_
  rw [hZ.map_eq]
  exact tendsto_charFun_iid_sum_of_right_tail hα hc hIndep hLaw hInt hMean hRight hLeft t

/-- **Generalized Central Limit Theorem (`ProbabilityMeasure` form, left Pareto tail)**:
spectrally negative counterpart obtained by reflecting $X_k \mapsto -X_k$. -/
theorem tendsto_probabilityMeasure_stable_of_left_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 c))
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n : ℕ ↦ ⟨P.map (fun ω ↦ ((n : ℝ) ^ (1 / α))⁻¹ * ∑ k ∈ Finset.range n, X k ω),
        (Measure.isProbabilityMeasure_map_iff (aemeasurable_const.mul
          (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hLaw k).aemeasurable))).mpr inferInstance⟩)
      atTop (𝓝 ⟨stableAttrMeasure α (-1) c,
        isProbabilityMeasure_stableAttrMeasure hα (by simp) c⟩) := by
  have _ := isProbabilityMeasure_map_neg μ
  have hLaw' : ∀ k, HasLaw (fun ω ↦ -X k ω) (μ.map (fun x ↦ -x)) P := fun k ↦
    ⟨measurable_neg.comp_aemeasurable (hLaw k).aemeasurable, by
      change P.map ((fun x : ℝ ↦ -x) ∘ X k) = _
      rw [← AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable
        (hLaw k).aemeasurable, (hLaw k).map_eq]⟩
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ ?_
  have hpos := tendsto_charFun_iid_sum_of_right_tail hα hc
    (hIndep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)) hLaw'
    (integrable_id_map_neg hInt) (integral_id_map_neg hMean)
    (hLeft.congr fun y ↦ by rw [← map_neg_real_Ici])
    (hRight.congr fun y ↦ by rw [← map_neg_real_Iic]) (-t)
  have hlim_eq : charFun (stableAttrMeasure α 1 c) (-t) =
      charFun (stableAttrMeasure α (-1) c) t := by
    have hmap : (stableAttrMeasure α 1 c).map (fun x ↦ -x) = stableAttrMeasure α (-1) c := by
      rw [stableAttrMeasure_def, stableAttrMeasure_def, TauCeti.Probability.stableMeasure_map_neg]
      congr 1; rw [stableAttrLoc_def, stableAttrLoc_def]; ring
    rw [← hmap, show (fun x : ℝ ↦ -x) = fun x ↦ 0 + (-1 : ℝ) * x by ext x; ring,
      TauCeti.Probability.charFun_map_affine]; simp
  rw [hlim_eq] at hpos
  refine hpos.congr fun n ↦ ?_
  have hsum_meas : AEMeasurable (fun ω ↦ ((n : ℝ) ^ (1 / α))⁻¹ * ∑ k ∈ Finset.range n, X k ω) P :=
    aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hLaw k).aemeasurable)
  have hneg_map : P.map (fun ω ↦ ((n : ℝ) ^ (1 / α))⁻¹ * ∑ k ∈ Finset.range n, -X k ω) =
      (P.map (fun ω ↦ ((n : ℝ) ^ (1 / α))⁻¹ * ∑ k ∈ Finset.range n, X k ω)).map
        (fun x ↦ 0 + (-1 : ℝ) * x) := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hsum_meas]
    congr 1; ext ω; simp [Finset.sum_neg_distrib]
  change charFun (P.map (fun ω ↦ ((n : ℝ) ^ (1 / α))⁻¹ * ∑ k ∈ Finset.range n, -X k ω)) (-t) = _
  rw [hneg_map, TauCeti.Probability.charFun_map_affine]; simp

/-- **Generalized Central Limit Theorem (`TendstoInDistribution` form, left Pareto tail)**:
convergence in distribution of $n^{-1/\alpha} \sum_{k < n} X_k$ to
`stableAttrMeasure α (-1) c`. -/
theorem tendstoInDistribution_stable_of_left_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 c))
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 0))
    (hZ : HasLaw Z (stableAttrMeasure α (-1) c) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ ((n : ℝ) ^ (1 / α))⁻¹ * ∑ k ∈ Finset.range n, X k ω)
      atTop Z (fun _ ↦ P) P' := by
  have hprob := tendsto_probabilityMeasure_stable_of_left_tail hα hc hIndep hLaw hInt hMean
    hLeft hRight
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hLaw k).aemeasurable))
    hZ.aemeasurable fun t ↦ ?_
  rw [hZ.map_eq]; exact (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hprob) t

end GeneralizedCLT

/-! ### Uniform Truncation–Chebyshev Block Tail Bound -/

section BlockTailBound

private lemma measure_of_abs_gt_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α K s : ℝ} (hTail : ∀ t > 0, μ.real {x : ℝ | t < |x|} ≤ K * t ^ (-α)) (hs : 0 < s)
    {A : Set ℝ} (hA : A ⊆ {x : ℝ | s < |x|}) :
    μ A ≤ ENNReal.ofReal (K * s ^ (-α)) := by
  calc μ A ≤ μ {x | s < |x|} := measure_mono hA
    _ = ENNReal.ofReal (μ.real {x | s < |x|}) := by
        rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    _ ≤ ENNReal.ofReal (K * s ^ (-α)) := ENNReal.ofReal_le_ofReal (hTail s hs)

/-- Layer-cake bound on the truncated second moment. -/
private lemma setIntegral_sq_abs_le_of_tail_bound {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α K : ℝ} (hα : α ∈ Ioo 1 2) (hK : 0 ≤ K)
    (hTail : ∀ t > 0, μ.real {x : ℝ | t < |x|} ≤ K * t ^ (-α)) {u : ℝ} (hu : 0 < u) :
    ∫ x in {x : ℝ | |x| ≤ u}, x ^ 2 ∂μ ≤ (2 * K / (2 - α)) * u ^ (2 - α) := by
  have hS : MeasurableSet {x : ℝ | |x| ≤ u} :=
    measurableSet_le continuous_abs.measurable measurable_const
  let g : ℝ → ℝ := fun x ↦ if |x| ≤ u then |x| else 0
  have hg_meas : Measurable g := continuous_abs.measurable.piecewise hS measurable_const
  have hg_nn : 0 ≤ g := fun x ↦ by dsimp only [g]; split_ifs <;> positivity
  have hg_le : ∀ x, g x ≤ u := fun x ↦ by dsimp only [g]; split_ifs with h <;> linarith
  rw [show ∫ x in {x : ℝ | |x| ≤ u}, x ^ 2 ∂μ = ∫ x, g x ^ 2 ∂μ by
    rw [← integral_indicator hS]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by by_cases hx : |x| ≤ u <;> simp [g, hx, sq_abs])]
  have hlc := lintegral_comp_eq_lintegral_meas_lt_mul μ (ae_of_all _ hg_nn) hg_meas.aemeasurable
    (g := fun t : ℝ ↦ 2 * t)
    (fun t _ ↦ (continuous_const.mul continuous_id).intervalIntegrable _ _)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t); positivity)
  have hprim : ∀ x, ∫ t in (0 : ℝ)..(g x), 2 * t = g x ^ 2 := fun x ↦ by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) (g x), HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * t) t :=
      fun t _ ↦ by simpa using hasDerivAt_pow 2 t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul continuous_id).intervalIntegrable _ _)]; simp
  simp_rw [hprim] at hlc
  have hg2_int : Integrable (fun x ↦ g x ^ 2) μ :=
    Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable (u ^ 2)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hg_nn x) (hg_le x) 2)
  have hbound_val : ∫ t in Ioo (0 : ℝ) u, 2 * K * t ^ (1 - α) =
      (2 * K / (2 - α)) * u ^ (2 - α) := by
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.le,
      integral_rpow (Or.inl (by linarith [hα.2] : (-1 : ℝ) < 1 - α)),
      Real.zero_rpow (by linarith [hα.2] : 1 - α + 1 ≠ 0), sub_zero, show 1 - α + 1 = 2 - α by ring]
    ring
  have hdisj : Disjoint (Ioo (0 : ℝ) u) (Ici u) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2
  have hfin : ENNReal.ofReal (∫ x, g x ^ 2 ∂μ) ≤
      ENNReal.ofReal ((2 * K / (2 - α)) * u ^ (2 - α)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg2_int (ae_of_all _ fun x ↦ sq_nonneg _), hlc,
      ← hbound_val, ofReal_integral_eq_lintegral_ofReal
        (((intervalIntegral.integrableOn_Ioo_rpow_iff hu).2
          (by linarith [hα.2] : (-1 : ℝ) < 1 - α)).const_mul (2 * K))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            exact mul_nonneg (by positivity) (Real.rpow_nonneg ht.1.le _)),
      ← Ioo_union_Ici_eq_Ioi hu, lintegral_union measurableSet_Ici hdisj]
    have hzero_tail : ∫⁻ t in Ici u, μ {x | t < g x} * ENNReal.ofReal (2 * t) = 0 := by
      refine (lintegral_eq_zero_iff' (((Antitone.measurable fun _ _ hab ↦
        measure_mono fun _ hx ↦ lt_of_le_of_lt hab hx).mul
        (ENNReal.continuous_ofReal.measurable.comp (by fun_prop))).aemeasurable)).mpr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : u ≤ t)
      have hempty : {x | t < g x} = ∅ := by
        ext x; exact ⟨fun hx ↦ not_le_of_gt hx ((hg_le x).trans ht), False.elim⟩
      simp [hempty]
    rw [hzero_tail, add_zero]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
    have hle1 : μ {x | t < g x} ≤ ENNReal.ofReal (K * t ^ (-α)) :=
      measure_of_abs_gt_le hTail ht.1 fun x hx ↦ by
        dsimp only [mem_ofPred_eq, g] at hx ⊢
        split_ifs at hx with h <;> [exact hx; linarith [ht.1]]
    calc μ {x | t < g x} * ENNReal.ofReal (2 * t)
        ≤ ENNReal.ofReal (K * t ^ (-α)) * ENNReal.ofReal (2 * t) := by gcongr
      _ = ENNReal.ofReal (2 * K * t ^ (1 - α)) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hK (Real.rpow_nonneg ht.1.le _))]
          congr 1; rw [show K * t ^ (-α) * (2 * t) = 2 * K * (t ^ (-α) * t ^ (1 : ℝ)) by
            rw [Real.rpow_one]; ring, ← Real.rpow_add ht.1, add_comm (-α) 1, sub_eq_add_neg]
  exact (ENNReal.ofReal_le_ofReal_iff (by have := sub_pos.mpr hα.2; positivity)).mp hfin

/-- Layer-cake bound on the outer first moment. -/
private lemma setIntegral_abs_gt_of_tail_bound {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α K : ℝ} (hα : α ∈ Ioo 1 2) (hK : 0 ≤ K) (hInt : Integrable id μ)
    (hTail : ∀ t > 0, μ.real {x : ℝ | t < |x|} ≤ K * t ^ (-α)) {u : ℝ} (hu : 0 < u) :
    ∫ x in {x : ℝ | u < |x|}, |x| ∂μ ≤ (α * K / (α - 1)) * u ^ (1 - α) := by
  have hS : MeasurableSet {x : ℝ | u < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  let g : ℝ → ℝ := fun x ↦ if u < |x| then |x| else 0
  have hg_meas : Measurable g := continuous_abs.measurable.piecewise hS measurable_const
  have hg_nn : 0 ≤ g := fun x ↦ by dsimp only [g]; split_ifs <;> positivity
  have hg_int : Integrable g μ := hInt.norm.mono' hg_meas.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by dsimp only [g, Real.norm_eq_abs, id_eq]; split_ifs <;> simp)
  rw [show ∫ x in {x : ℝ | u < |x|}, |x| ∂μ = ∫ x, g x ∂μ by
    rw [← integral_indicator hS]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by by_cases hx : u < |x| <;> simp [g, hx])]
  have hpart1 : ∫⁻ t in Ioo (0 : ℝ) u, μ {x | t < g x} ≤ ENNReal.ofReal (K * u ^ (1 - α)) := by
    calc ∫⁻ t in Ioo (0 : ℝ) u, μ {x | t < g x}
        ≤ ∫⁻ _ in Ioo (0 : ℝ) u, ENNReal.ofReal (K * u ^ (-α)) :=
          setLIntegral_mono' measurableSet_Ioo fun t ht ↦
            measure_of_abs_gt_le hTail hu fun x hx ↦ by
              dsimp only [mem_ofPred_eq, g] at hx ⊢
              split_ifs at hx with h <;> [exact h; linarith [ht.1]]
      _ = ENNReal.ofReal (K * u ^ (1 - α)) := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero,
            ← ENNReal.ofReal_mul (mul_nonneg hK (Real.rpow_nonneg hu.le _))]
          congr 1; rw [mul_assoc, show u ^ (-α) * u = u ^ (-α) * u ^ (1 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add hu]; congr 2; ring
  have hpart2 : ∫⁻ t in Ici u, μ {x | t < g x} ≤
      ENNReal.ofReal ((K / (α - 1)) * u ^ (1 - α)) := by
    have hval : ∫ t in Ioi u, K * t ^ (-α) = (K / (α - 1)) * u ^ (1 - α) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith [hα.1] : -α < -1) hu,
        show -α + 1 = 1 - α by ring]
      field_simp [show α - 1 ≠ 0 by linarith [hα.1], show 1 - α ≠ 0 by linarith [hα.1]]; ring
    rw [← hval, ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_Ioi_rpow_of_lt (by linarith [hα.1] : -α < -1) hu).const_mul K)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg hK (Real.rpow_nonneg (hu.trans ht).le _)),
      setLIntegral_congr Ioi_ae_eq_Ici.symm]
    refine setLIntegral_mono' measurableSet_Ioi fun t (ht : u < t) ↦
      measure_of_abs_gt_le hTail (hu.trans ht) fun x hx ↦ by
        dsimp only [mem_ofPred_eq, g] at hx ⊢
        split_ifs at hx with h <;> [exact hx; linarith [hu.trans ht]]
  have hdisj : Disjoint (Ioo (0 : ℝ) u) (Ici u) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2
  have htot : ENNReal.ofReal (∫ x, g x ∂μ) ≤
      ENNReal.ofReal ((α * K / (α - 1)) * u ^ (1 - α)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn),
      lintegral_eq_lintegral_meas_lt μ (ae_of_all _ hg_nn) hg_meas.aemeasurable,
      ← Ioo_union_Ici_eq_Ioi hu, lintegral_union measurableSet_Ici hdisj]
    calc (∫⁻ t in Ioo (0 : ℝ) u, μ {x | t < g x}) + (∫⁻ t in Ici u, μ {x | t < g x})
        ≤ ENNReal.ofReal (K * u ^ (1 - α)) + ENNReal.ofReal ((K / (α - 1)) * u ^ (1 - α)) :=
          add_le_add hpart1 hpart2
      _ = ENNReal.ofReal ((α * K / (α - 1)) * u ^ (1 - α)) := by
          rw [← ENNReal.ofReal_add (mul_nonneg hK (Real.rpow_nonneg hu.le _))
            (mul_nonneg (div_nonneg hK (by linarith [hα.1])) (Real.rpow_nonneg hu.le _))]
          congr 1; rw [← add_mul, show K + K / (α - 1) = α * K / (α - 1) by
            field_simp [show α - 1 ≠ 0 by linarith [hα.1]]; ring]
  exact (ENNReal.ofReal_le_ofReal_iff
    (by have hα0 : 0 < α := by linarith [hα.1]
        have hα1 : 0 < α - 1 := sub_pos.mpr hα.1
        positivity)).mp htot

/-- **Uniform block tail bound for normalized i.i.d. partial sums**:
let $\alpha \in (1, 2)$, $c \in \mathbb{R}$, and let $(X_k)_{k \in \mathbb{N}}$ be i.i.d. real
random variables with mean-zero law $\mu$ satisfying $y^\alpha \mu(\{x : y \le |x|\}) \to c$.
Then there exists $C > 0$ such that for all $m \ge 1$, $0 \le a \le b \le m$, and $\varepsilon > 0$,
$$P\left(\left|\frac{1}{m^{1/\alpha}} \sum_{j \in [a, b)} X_j\right| \ge \varepsilon\right)
  \le C \cdot \frac{b - a}{m} \cdot \varepsilon^{-\alpha}.$$ -/
theorem exists_block_tail_bound_of_stable_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {α c : ℝ} (hα : α ∈ Ioo 1 2)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hTail : Tendsto (fun y : ℝ ↦ y ^ α * μ.real {x : ℝ | y ≤ |x|}) atTop (𝓝 c)) :
    ∃ C > 0, ∀ (m : ℕ), 1 ≤ m → ∀ (a b : ℕ), a ≤ b → b ≤ m → ∀ ε > 0,
      P.real {ω | ε ≤ |((m : ℝ) ^ (1 / α))⁻¹ * ∑ j ∈ Finset.Ico a b, X j ω|} ≤
        C * ((b - a : ℕ) : ℝ) / (m : ℝ) * ε ^ (-α) := by
  have hα0 : 0 < α := by linarith [hα.1]
  have hα1 : 0 < α - 1 := sub_pos.mpr hα.1
  have h2α : 0 < 2 - α := sub_pos.mpr hα.2
  obtain ⟨K, hK_pos, hTail_le'⟩ := exists_tail_const_bound_set
    (S := fun y ↦ {x : ℝ | y ≤ |x|}) hα0 hTail
  have hTail_le : ∀ t > 0, μ.real {x : ℝ | t < |x|} ≤ K * t ^ (-α) := fun t ht ↦
    (measureReal_mono (s₁ := {x : ℝ | t < |x|}) (s₂ := {x : ℝ | t ≤ |x|})
      fun x (hx : t < |x|) ↦ le_of_lt hx).trans (hTail_le' t ht)
  let C₂ : ℝ := α * K / (α - 1)
  let C₃ : ℝ := 2 * K / (2 - α)
  let C : ℝ := max (2 * C₂) (K + 4 * C₃)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun m hm a b _ _ ε hε ↦ ?_⟩
  let k : ℕ := b - a
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let u : ℝ := ε * (m : ℝ) ^ (1 / α)
  have hu_pos : 0 < u := mul_pos hε (Real.rpow_pos_of_pos hm_pos _)
  have hu_rpow : u ^ (-α) = ε ^ (-α) / (m : ℝ) := by
    dsimp only [u]; rw [Real.mul_rpow hε.le (Real.rpow_nonneg hm_pos.le _),
      ← Real.rpow_mul hm_pos.le, show (1 / α) * (-α) = -1 by field_simp [hα0.ne'],
      Real.rpow_neg_one, div_eq_mul_inv]
  rw [show C * (k : ℝ) / (m : ℝ) * ε ^ (-α) = C * (k : ℝ) * u ^ (-α) by rw [hu_rpow]; ring]
  by_cases hbig : 1 / 2 < (k : ℝ) * C₂ * u ^ (-α)
  · calc P.real {ω | ε ≤ |((m : ℝ) ^ (1 / α))⁻¹ * ∑ j ∈ Finset.Ico a b, X j ω|}
        ≤ 1 := by rw [← probReal_univ (μ := P)]; exact measureReal_mono (subset_univ _)
      _ ≤ 2 * C₂ * (k : ℝ) * u ^ (-α) := by linarith
      _ ≤ C * (k : ℝ) * u ^ (-α) := by gcongr; exact le_max_left _ _
  · push Not at hbig
    have hS_le : MeasurableSet {x : ℝ | |x| ≤ u} :=
      measurableSet_le continuous_abs.measurable measurable_const
    let trunc : ℝ → ℝ := fun x ↦ if |x| ≤ u then x else 0
    have htrunc_meas : Measurable trunc := measurable_id.piecewise hS_le measurable_const
    let Y : ℕ → Ω → ℝ := fun j ω ↦ trunc (X j ω)
    have hY_mem2 : ∀ j, MemLp (Y j) 2 P := fun j ↦
      MemLp.of_bound (htrunc_meas.comp_aemeasurable (hLaw j).aemeasurable).aestronglyMeasurable
        u (ae_of_all _ fun ω ↦ by
          dsimp only [Y, trunc, Real.norm_eq_abs]; split_ifs with h <;> [exact h; simp [hu_pos.le]])
    have hY_mean_eq : ∀ j, ∫ ω, Y j ω ∂P = ∫ x in {x : ℝ | |x| ≤ u}, x ∂μ := fun j ↦ by
      rw [show ∫ ω, Y j ω ∂P = ∫ x, trunc x ∂μ by
        rw [← (hLaw j).map_eq, integral_map (hLaw j).aemeasurable htrunc_meas.aestronglyMeasurable],
        ← integral_indicator hS_le]; rfl
    have hmean_abs : |∫ x in {x : ℝ | |x| ≤ u}, x ∂μ| ≤ C₂ * u ^ (1 - α) := by
      have hadd := integral_add_compl hS_le hInt
      simp only [id_eq, hMean, show ({x : ℝ | |x| ≤ u} : Set ℝ)ᶜ = {x : ℝ | u < |x|} by
        ext x; simp] at hadd
      rw [show ∫ x in {x : ℝ | |x| ≤ u}, x ∂μ = -(∫ x in {x : ℝ | u < |x|}, x ∂μ) by linarith,
        abs_neg]
      exact abs_integral_le_integral_abs.trans
        (setIntegral_abs_gt_of_tail_bound hα hK_pos.le hInt hTail_le hu_pos)
    have hY_var : ∀ j, variance (Y j) P ≤ C₃ * u ^ (2 - α) := fun j ↦ by
      have hvar_le : variance (Y j) P ≤ ∫ ω, Y j ω ^ 2 ∂P := by
        rw [variance_eq_sub (hY_mem2 j)]
        linarith [sq_nonneg (∫ ω, Y j ω ∂P),
          show (∫ ω, (Y j ^ 2) ω ∂P) = ∫ ω, Y j ω ^ 2 ∂P from rfl]
      refine hvar_le.trans ?_
      rw [show ∫ ω, Y j ω ^ 2 ∂P = ∫ x, (trunc x) ^ 2 ∂μ by
        rw [← (hLaw j).map_eq, integral_map (hLaw j).aemeasurable
          (htrunc_meas.pow_const 2).aestronglyMeasurable],
        show ∫ x, (trunc x) ^ 2 ∂μ = ∫ x in {x : ℝ | |x| ≤ u}, x ^ 2 ∂μ by
          rw [← integral_indicator hS_le]
          exact integral_congr_ae (ae_of_all _ fun x ↦ by
            by_cases hx : |x| ≤ u <;> simp [trunc, hx])]
      exact setIntegral_sq_abs_le_of_tail_bound hα hK_pos.le hTail_le hu_pos
    let S_sum : Ω → ℝ := ∑ j ∈ Finset.Ico a b, Y j
    have hS_apply : ∀ ω, S_sum ω = ∑ j ∈ Finset.Ico a b, Y j ω := fun ω ↦ Finset.sum_apply ω _ _
    have hmean_sum : |∫ ω, S_sum ω ∂P| ≤ u / 2 := by
      have heq_sum : ∫ ω, S_sum ω ∂P = (k : ℝ) * ∫ x in {x : ℝ | |x| ≤ u}, x ∂μ := by
        simp_rw [hS_apply]; rw [integral_finsetSum _ fun j _ ↦ (hY_mem2 j).integrable one_le_two]
        simp only [hY_mean_eq, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; rfl
      rw [heq_sum, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
      calc (k : ℝ) * |∫ x in {x : ℝ | |x| ≤ u}, x ∂μ|
          ≤ (k : ℝ) * (C₂ * u ^ (1 - α)) := by gcongr
        _ = ((k : ℝ) * C₂ * u ^ (-α)) * u := by
            rw [show u ^ (1 - α) = u ^ (1 : ℝ) * u ^ (-α) by rw [← Real.rpow_add hu_pos]; ring_nf,
              Real.rpow_one]; ring
        _ ≤ (1 / 2) * u := by gcongr
        _ = u / 2 := by ring
    have hsub_ev : {ω | ε ≤ |((m : ℝ) ^ (1 / α))⁻¹ * ∑ j ∈ Finset.Ico a b, X j ω|} ⊆
        (⋃ j ∈ Finset.Ico a b, {ω | u < |X j ω|}) ∪
          {ω | u / 2 ≤ |S_sum ω - ∫ ω', S_sum ω' ∂P|} := by
      intro ω hω
      by_cases hbig_j : ∃ j ∈ Finset.Ico a b, u < |X j ω|
      · obtain ⟨j, hj, hju⟩ := hbig_j; exact Or.inl (Set.mem_iUnion₂.mpr ⟨j, hj, hju⟩)
      · push Not at hbig_j; refine Or.inr ?_
        have hsum_eq : ∑ j ∈ Finset.Ico a b, X j ω = S_sum ω := by
          rw [hS_apply]; exact Finset.sum_congr rfl fun j hj ↦ by simp [Y, trunc, hbig_j j hj]
        have hge_u : u ≤ |S_sum ω| := by
          rw [← hsum_eq]
          have hm_rp : 0 < (m : ℝ) ^ (1 / α) := Real.rpow_pos_of_pos hm_pos _
          have hω' : ε ≤ |((m : ℝ) ^ (1 / α))⁻¹ * ∑ j ∈ Finset.Ico a b, X j ω| := hω
          rw [abs_mul, abs_of_pos (inv_pos.mpr hm_rp), ← div_eq_inv_mul, le_div_iff₀ hm_rp] at hω'
          exact hω'
        have htri : |S_sum ω| ≤ |S_sum ω - ∫ ω', S_sum ω' ∂P| + |∫ ω', S_sum ω' ∂P| := by
          simpa using abs_add_le (S_sum ω - ∫ ω', S_sum ω' ∂P) (∫ ω', S_sum ω' ∂P)
        dsimp only [mem_ofPred_eq]; linarith
    have hunion_le : P.real (⋃ j ∈ Finset.Ico a b, {ω | u < |X j ω|}) ≤
        K * (k : ℝ) * u ^ (-α) := by
      calc P.real (⋃ j ∈ Finset.Ico a b, {ω | u < |X j ω|})
          ≤ ∑ j ∈ Finset.Ico a b, P.real {ω | u < |X j ω|} := measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _j ∈ Finset.Ico a b, K * u ^ (-α) := Finset.sum_le_sum fun j _ ↦ by
            rw [(hLaw j).measureReal_eq
              (measurableSet_lt measurable_const continuous_abs.measurable)]
            exact hTail_le u hu_pos
        _ = K * (k : ℝ) * u ^ (-α) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
    have hcheb : P.real {ω | u / 2 ≤ |S_sum ω - ∫ ω', S_sum ω' ∂P|} ≤
        4 * C₃ * (k : ℝ) * u ^ (-α) := by
      have hvar_bd : variance S_sum P ≤ (k : ℝ) * (C₃ * u ^ (2 - α)) := by
        rw [IndepFun.variance_sum (s := Finset.Ico a b) (X := Y) (fun j _ ↦ hY_mem2 j)
          fun i _ j _ hij ↦ (hIndep.comp (fun _ ↦ trunc) (fun _ ↦ htrunc_meas)).indepFun hij]
        exact (Finset.sum_le_sum fun j _ ↦ hY_var j).trans_eq
          (by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul])
      calc P.real {ω | u / 2 ≤ |S_sum ω - ∫ ω', S_sum ω' ∂P|}
          ≤ variance S_sum P / (u / 2) ^ 2 := by
            rw [Measure.real_def]
            refine ENNReal.toReal_le_of_le_ofReal
              (div_nonneg (variance_nonneg S_sum P) (sq_nonneg _)) ?_
            simpa only [Real.dist_eq] using meas_ge_le_variance_div_sq
              (memLp_finsetSum' (Finset.Ico a b) fun j _ ↦ hY_mem2 j) (c := u / 2) (by positivity)
        _ ≤ (k : ℝ) * (C₃ * u ^ (2 - α)) / (u / 2) ^ 2 := by gcongr
        _ = 4 * C₃ * (k : ℝ) * (u ^ (2 - α) / u ^ 2) := by ring
        _ = 4 * C₃ * (k : ℝ) * u ^ (-α) := by
            rw [← Real.rpow_natCast u 2, ← Real.rpow_sub hu_pos, show 2 - α - (2 : ℕ) = -α by
              norm_num]
    calc P.real {ω | ε ≤ |((m : ℝ) ^ (1 / α))⁻¹ * ∑ j ∈ Finset.Ico a b, X j ω|}
        ≤ P.real (⋃ j ∈ Finset.Ico a b, {ω | u < |X j ω|}) +
            P.real {ω | u / 2 ≤ |S_sum ω - ∫ ω', S_sum ω' ∂P|} :=
          (measureReal_mono hsub_ev).trans (measureReal_union_le _ _)
      _ ≤ K * (k : ℝ) * u ^ (-α) + 4 * C₃ * (k : ℝ) * u ^ (-α) := add_le_add hunion_le hcheb
      _ = (K + 4 * C₃) * (k : ℝ) * u ^ (-α) := by ring
      _ ≤ C * (k : ℝ) * u ^ (-α) := by gcongr; exact le_max_right _ _

end BlockTailBound

/-! ### Non-Vacuity Witness: Centered Pareto($\alpha$) Law -/

section CenteredParetoWitness

/-- The centered unit-scale Pareto($\alpha$) probability measure on $\mathbb{R}$, obtained by
shifting `paretoMeasure 1 α` by its mean $-\alpha / (\alpha - 1)$. -/
def centeredParetoMeasure (α : ℝ) : Measure ℝ :=
  (paretoMeasure 1 α).map (fun x : ℝ ↦ x - α / (α - 1))

/-- Definitional expansion of `ProbabilityTheory.centeredParetoMeasure`. -/
theorem centeredParetoMeasure_def (α : ℝ) :
    centeredParetoMeasure α = (paretoMeasure 1 α).map (fun x : ℝ ↦ x - α / (α - 1)) := (rfl)

/-- For $\alpha > 1$, `centeredParetoMeasure α` is a Borel probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_centeredParetoMeasure {α : ℝ} (hα : 1 < α) :
    IsProbabilityMeasure (centeredParetoMeasure α) := by
  have _ := isProbabilityMeasure_paretoMeasure zero_lt_one (by linarith : 0 < α)
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- For $\alpha > 1$, the identity is integrable under `centeredParetoMeasure α`. -/
theorem integrable_id_centeredParetoMeasure {α : ℝ} (hα : 1 < α) :
    Integrable id (centeredParetoMeasure α) := by
  have _ := isProbabilityMeasure_paretoMeasure zero_lt_one (by linarith : 0 < α)
  exact (integrable_map_measure aestronglyMeasurable_id (by fun_prop)).mpr
    (((TauCeti.Probability.integrable_id_paretoMeasure_iff zero_lt_one (by linarith)).mpr
      hα).sub (integrable_const _))

/-- For $\alpha > 1$, `centeredParetoMeasure α` has mean zero. -/
theorem integral_id_centeredParetoMeasure {α : ℝ} (hα : 1 < α) :
    ∫ x, x ∂centeredParetoMeasure α = 0 := by
  have _ := isProbabilityMeasure_paretoMeasure zero_lt_one (by linarith : 0 < α)
  have hid : Integrable (fun x : ℝ ↦ x) (paretoMeasure 1 α) :=
    (TauCeti.Probability.integrable_id_paretoMeasure_iff zero_lt_one (by linarith)).mpr hα
  rw [centeredParetoMeasure_def]
  change ∫ x, id x ∂(paretoMeasure 1 α).map (fun x ↦ x - α / (α - 1)) = 0
  rw [integral_map (by fun_prop) aestronglyMeasurable_id]
  simp only [id_eq]
  rw [integral_sub hid (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul]
  simpa only [mul_one, sub_self] using congrArg (· - α / (α - 1))
    (TauCeti.Probability.integral_id_paretoMeasure zero_lt_one hα)

/-- For $\alpha > 1$, `centeredParetoMeasure α` has unit right Pareto tail constant. -/
theorem tendsto_rpow_mul_centeredParetoMeasure_Ici {α : ℝ} (hα : 1 < α) :
    Tendsto (fun y : ℝ ↦ y ^ α * (centeredParetoMeasure α).real (Ici y)) atTop (𝓝 1) := by
  have hα0 : 0 < α := by linarith
  have _ := isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  let m : ℝ := α / (α - 1)
  have hdiv : Tendsto (fun y : ℝ ↦ y / (y + m)) atTop (𝓝 1) := by
    refine (show Tendsto (fun y : ℝ ↦ (1 + m / y)⁻¹) atTop (𝓝 1) by
      simpa using ((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).inv₀
        (by norm_num : (1 + 0 : ℝ) ≠ 0))).congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 (-m))] with y hy
    have hy0 : 0 < y := (le_max_left _ _).trans_lt hy
    have hym : 0 < y + m := by linarith [(le_max_right (0 : ℝ) (-m)).trans_lt hy]
    field_simp [hy0.ne', hym.ne']
  refine (show Tendsto (fun y : ℝ ↦ (y / (y + m)) ^ α) atTop (𝓝 1) by
    simpa only [Function.comp_def, Real.one_rpow] using
      (continuousAt_rpow_const (1 : ℝ) α (by simp)).tendsto.comp hdiv).congr' ?_
  filter_upwards [eventually_gt_atTop (max 1 (1 - m))] with y hy
  have hy1 : 1 < y := (le_max_left _ _).trans_lt hy
  have hym : 1 < y + m := by linarith [(le_max_right (1 : ℝ) (1 - m)).trans_lt hy]
  have htail : (centeredParetoMeasure α).real (Ici y) = (y + m) ^ (-α) := by
    rw [centeredParetoMeasure_def, map_measureReal_apply (by fun_prop) measurableSet_Ici,
      show (fun x : ℝ ↦ x - m) ⁻¹' Ici y = Ici (y + m) by
        ext x; simp only [mem_preimage, mem_Ici]; constructor <;> intro h <;> linarith]
    have hae : (Ici (y + m) : Set ℝ) =ᵐ[paretoMeasure 1 α] Ioi (y + m) := by
      have hne : ∀ᵐ x ∂paretoMeasure 1 α, x ≠ y + m := by
        rw [ae_iff]; simp [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal,
          withDensity_apply _ (measurableSet_singleton _)]
      filter_upwards [hne] with x hx; simp [le_iff_lt_or_eq, hx.symm]
    rw [measureReal_congr hae, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
      ← cdf_eq_real, TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hα0 (y + m),
      ite_eq_right (not_lt.mpr hym.le), one_div, Real.inv_rpow (by linarith : 0 ≤ y + m),
      ← Real.rpow_neg (by linarith : 0 ≤ y + m)]; ring
  rw [htail, Real.div_rpow (by linarith) (by linarith), div_eq_mul_inv, Real.rpow_neg (by linarith)]

/-- For $\alpha > 1$, `centeredParetoMeasure α` is bounded below and has vanishing left tail. -/
theorem tendsto_rpow_mul_centeredParetoMeasure_Iic_neg {α : ℝ} (hα : 1 < α) :
    Tendsto (fun y : ℝ ↦ y ^ α * (centeredParetoMeasure α).real (Iic (-y))) atTop (𝓝 0) := by
  have _ := isProbabilityMeasure_paretoMeasure zero_lt_one (by linarith : 0 < α)
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [eventually_gt_atTop (α / (α - 1) - 1)] with y hy
  have hdisj : ∀ᵐ x ∂paretoMeasure 1 α, x ∉ (fun x : ℝ ↦ x - α / (α - 1)) ⁻¹' Iic (-y) := by
    filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α] with x hx
    simp only [mem_preimage, mem_Iic, not_le]; linarith
  rw [centeredParetoMeasure_def, map_measureReal_apply (by fun_prop) measurableSet_Iic,
    Measure.real_def, show paretoMeasure 1 α ((fun x : ℝ ↦ x - α / (α - 1)) ⁻¹' Iic (-y)) = 0 by
      simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hdisj, ENNReal.toReal_zero, mul_zero]

/-- **Non-vacuity witness on a `[Nontrivial]` carrier**: for any $\alpha \in (1, 2)$, i.i.d.
random variables with law `centeredParetoMeasure α` converge weakly in `ProbabilityMeasure ℝ`
to `stableAttrMeasure α 1 1`. -/
theorem tendsto_probabilityMeasure_stable_centeredParetoMeasure {α : ℝ} (hα : α ∈ Ioo 1 2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hIndep : iIndepFun X P)
    (hLaw : ∀ k, HasLaw (X k) (centeredParetoMeasure α) P) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n : ℕ ↦ ⟨P.map (fun ω ↦ ((n : ℝ) ^ (1 / α))⁻¹ * ∑ k ∈ Finset.range n, X k ω),
        (Measure.isProbabilityMeasure_map_iff (aemeasurable_const.mul
          (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hLaw k).aemeasurable))).mpr inferInstance⟩)
      atTop (𝓝 ⟨stableAttrMeasure α 1 1,
        isProbabilityMeasure_stableAttrMeasure hα (by simp) 1⟩) := by
  have _ := isProbabilityMeasure_centeredParetoMeasure hα.1
  exact tendsto_probabilityMeasure_stable_of_right_tail hα zero_lt_one hIndep hLaw
    (integrable_id_centeredParetoMeasure hα.1) (integral_id_centeredParetoMeasure hα.1)
    (tendsto_rpow_mul_centeredParetoMeasure_Ici hα.1)
    (tendsto_rpow_mul_centeredParetoMeasure_Iic_neg hα.1)

end CenteredParetoWitness

end ProbabilityTheory
