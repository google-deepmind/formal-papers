/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.Probability.Renewal.Equilibrium

import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Integrated-Tail Equilibrium Distributions, Stop-Loss Identity, and Atom-Free Convolutions

This module defines the integrated-tail equilibrium density and measure together with iterated
Volterra cumulative kernels on `ℝ`, bridges them to `MeasureTheory.Measure.equilibriumExcessLaw`
and `MeasureTheory.Measure.convolutionPower` from `TauCeti`, and establishes layer-cake
normalization, the stop-loss identity, exponential equilibrium invariance, and atom-free positive
convolution powers (all proved under standard Lean axioms):

1. **Integrated-tail density, equilibrium measure, and iterated Volterra kernels**:
   `PaperLib.MeasureTheory.Measure.integratedTailDensity`,
   `PaperLib.MeasureTheory.Measure.integratedTailMeasure`, and
   `PaperLib.MeasureTheory.Measure.iteratedVolterraCum`, together with pointwise and set-measure
   APIs, measurability, `SigmaFinite` synthesis, support on `(0, ∞)`, Lebesgue absolute
   continuity, and the unconditional pushforward bridge
   `integratedTailMeasure (F.map (↑)) = F.equilibriumExcessLaw` for any `F : Measure ℝ≥0`.
2. **Layer-cake normalization and stop-loss identity**: Lebesgue integrability and unit-mass
   normalization of `integratedTailDensity`, `IsProbabilityMeasure` synthesis on
   `integratedTailMeasure μ` when `0 < ∫ x, x ∂μ`, the stop-loss identity
   `∫ x, max (x - d) 0 ∂μ = (∫ x, x ∂μ) * (integratedTailMeasure μ).real (Set.Ioi d)` for
   `0 ≤ d`, and the `MeasureTheory.Measure.dirac (0 : ℝ)` boundary showing that strict positivity
   `0 < ∫ x, x ∂μ` in `PaperLib.MeasureTheory.Measure.isProbabilityMeasure_integratedTailMeasure`
   cannot be weakened to `0 ≤ ∫ x, x ∂μ`.
3. **Exponential fixed point and atom-free convolution powers**: fixed-point invariance
   `integratedTailMeasure (expMeasure β) = expMeasure β` for `0 < β` with positive-axis density
   `β * Real.exp (-β * x)`, and `NullSingletonClass` / zero-singleton mass for all positive
   convolution powers `(integratedTailMeasure η).convolutionPower (n + 1)`.

## Main declarations

* `PaperLib.MeasureTheory.Measure.integratedTailDensity`,
  `PaperLib.MeasureTheory.Measure.integratedTailMeasure`,
  `PaperLib.MeasureTheory.Measure.iteratedVolterraCum`: integrated-tail density, equilibrium
  measure, and iterated Volterra cumulative sequence on `ℝ`.
* `PaperLib.MeasureTheory.Measure.integratedTailMeasure_map_coe_nnreal`: unconditional identity
  `integratedTailMeasure (F.map ((↑) : ℝ≥0 → ℝ)) = F.equilibriumExcessLaw` for `F : Measure ℝ≥0`.
* `PaperLib.MeasureTheory.Measure.setIntegral_Ioi_zero_measureReal_Ioi`,
  `PaperLib.MeasureTheory.Measure.integrable_integratedTailDensity`,
  `PaperLib.MeasureTheory.Measure.integral_integratedTailDensity`,
  `PaperLib.MeasureTheory.Measure.isProbabilityMeasure_integratedTailMeasure`,
  `PaperLib.MeasureTheory.Measure.integral_max_sub_zero`: layer-cake tail identity, equilibrium
  normalization, and stop-loss formula.
* `PaperLib.MeasureTheory.Measure.integratedTailDensity_expMeasure_of_pos`,
  `PaperLib.MeasureTheory.Measure.integratedTailMeasure_expMeasure`,
  `PaperLib.MeasureTheory.Measure.instNullSingletonClassConvolutionPowerSuccIntegratedTailMeasure`,
  `PaperLib.MeasureTheory.Measure.integratedTailMeasure_convolutionPower_succ_singleton`:
  exponential equilibrium fixed point and atom-free positive convolution powers.

## References

* S. Asmussen, *Applied Probability and Queues*, 2nd ed., Springer, 2003, `doi:10.1007/b97236`.
* P. Embrechts and N. Veraverbeke, *Estimates for the probability of ruin with special emphasis on
  the possibility of large claims*, Insurance: Mathematics and Economics **1** (1982), no. 1,
  55–72, `doi:10.1016/0167-6687(82)90021-x`.
* S. Foss, D. Korshunov, and S. Zachary, *An Introduction to Heavy-Tailed and Subexponential
  Distributions*, Springer, 2013, `doi:10.1007/978-1-4614-7101-1`.
* C. Klüppelberg, *Subexponential distributions and integrated tails*, J. Appl. Probab. **25**
  (1988), no. 1, 132–141, `doi:10.1017/s0021900200040705`.
* Francesco Buono, Osman Kamari, Maria Longobardi, *Interval extropy and weighted interval
  extropy*, arXiv:2112.01152 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory

namespace PaperLib.MeasureTheory.Measure

open _root_.MeasureTheory.Measure

/-! ### Integrated-tail density, equilibrium measure, and iterated Volterra kernels -/

section Definitions

/-- The integrated-tail density `f_I(x)` of a Borel measure `μ` on `ℝ`, equal to
`μ.real (Set.Ioi x) / (∫ y, y ∂μ)` when `0 < x`, `μ (Set.Ioi x) < ⊤`, and `0 < ∫ y, y ∂μ`, and
`0` otherwise. -/
def integratedTailDensity (μ : Measure ℝ) (x : ℝ) : ℝ :=
  if 0 < x ∧ μ (Set.Ioi x) < ⊤ ∧ 0 < ∫ y, y ∂μ then
    μ.real (Set.Ioi x) / (∫ y, y ∂μ)
  else 0

/-- Function-level unfolding of `PaperLib.MeasureTheory.Measure.integratedTailDensity`. -/
theorem integratedTailDensity_def (μ : Measure ℝ) :
    integratedTailDensity μ = fun x ↦
      if 0 < x ∧ μ (Set.Ioi x) < ⊤ ∧ 0 < ∫ y, y ∂μ then
        μ.real (Set.Ioi x) / (∫ y, y ∂μ)
      else 0 := (rfl)

/-- Pointwise evaluation of `PaperLib.MeasureTheory.Measure.integratedTailDensity`. -/
theorem integratedTailDensity_apply (μ : Measure ℝ) (x : ℝ) :
    integratedTailDensity μ x =
      if 0 < x ∧ μ (Set.Ioi x) < ⊤ ∧ 0 < ∫ y, y ∂μ then
        μ.real (Set.Ioi x) / (∫ y, y ∂μ)
      else 0 := (rfl)

/-- On the nonpositive half-line `(-∞, 0]`, `integratedTailDensity μ` vanishes identically. -/
theorem integratedTailDensity_of_nonpos (μ : Measure ℝ) {x : ℝ} (hx : x ≤ 0) :
    integratedTailDensity μ x = 0 := by
  rw [integratedTailDensity_apply, ite_eq_right]
  rintro ⟨hpos, -⟩
  exact hx.not_gt hpos

/-- For `0 < x` with finite strict right tail `μ (Set.Ioi x) < ⊤` and strictly positive
first-moment integral `0 < ∫ y, y ∂μ`, `integratedTailDensity μ x` equals
`μ.real (Set.Ioi x) / (∫ y, y ∂μ)`. -/
theorem integratedTailDensity_of_pos {μ : Measure ℝ} {x : ℝ} (hx : 0 < x)
    (hfin : μ (Set.Ioi x) < ⊤) (hm : 0 < ∫ y, y ∂μ) :
    integratedTailDensity μ x = μ.real (Set.Ioi x) / (∫ y, y ∂μ) :=
  ite_eq_left ⟨hx, hfin, hm⟩

/-- When `∫ y, y ∂μ ≤ 0`, `integratedTailDensity μ` vanishes identically on `ℝ`. -/
theorem integratedTailDensity_of_integral_nonpos {μ : Measure ℝ} (hm : ∫ y, y ∂μ ≤ 0) (x : ℝ) :
    integratedTailDensity μ x = 0 := by
  rw [integratedTailDensity_apply, ite_eq_right]
  rintro ⟨-, -, hpos⟩
  exact hm.not_gt hpos

/-- When `∫ y, y ∂μ = 0`, `integratedTailDensity μ` vanishes identically on `ℝ`. -/
theorem integratedTailDensity_of_integral_eq_zero {μ : Measure ℝ} (hm : ∫ y, y ∂μ = 0) (x : ℝ) :
    integratedTailDensity μ x = 0 :=
  integratedTailDensity_of_integral_nonpos hm.le x

/-- For every Borel measure `μ` on `ℝ` and `x : ℝ`, `integratedTailDensity μ x` is nonnegative. -/
theorem integratedTailDensity_nonneg (μ : Measure ℝ) (x : ℝ) :
    0 ≤ integratedTailDensity μ x := by
  rw [integratedTailDensity_apply]
  split_ifs with h
  · exact div_nonneg measureReal_nonneg h.2.2.le
  · exact le_rfl

private lemma measurable_measure_Ioi (μ : Measure ℝ) :
    Measurable fun x : ℝ ↦ μ (Set.Ioi x) :=
  Antitone.measurable fun _ _ h ↦ measure_mono (Set.Ioi_subset_Ioi h)

/-- For every Borel measure `μ` on `ℝ`, `integratedTailDensity μ` is Borel measurable. -/
@[fun_prop]
theorem measurable_integratedTailDensity (μ : Measure ℝ) :
    Measurable (integratedTailDensity μ) := by
  have hm_tail := measurable_measure_Ioi μ
  have hcond : MeasurableSet {x : ℝ | 0 < x ∧ μ (Set.Ioi x) < ⊤ ∧ 0 < ∫ y, y ∂μ} :=
    measurableSet_Ioi.inter
      ((measurableSet_lt hm_tail measurable_const).inter (MeasurableSet.const _))
  rw [integratedTailDensity_def]
  exact Measurable.ite hcond (hm_tail.ennreal_toReal.div_const _) measurable_const

/-- The integrated-tail equilibrium measure `μ_I` on `ℝ`, defined with respect to Lebesgue measure
by density `integratedTailDensity μ x`. -/
def integratedTailMeasure (μ : Measure ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (integratedTailDensity μ x))

/-- Structural unfolding of `PaperLib.MeasureTheory.Measure.integratedTailMeasure`. -/
theorem integratedTailMeasure_def (μ : Measure ℝ) :
    integratedTailMeasure μ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (integratedTailDensity μ x)) := (rfl)

/-- Evaluation of `integratedTailMeasure μ` on a measurable set `s` as the Lebesgue lower
integral of `ENNReal.ofReal (integratedTailDensity μ x)`. -/
theorem integratedTailMeasure_apply (μ : Measure ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    integratedTailMeasure μ s = ∫⁻ x in s, ENNReal.ofReal (integratedTailDensity μ x) := by
  rw [integratedTailMeasure_def, withDensity_apply _ hs]

/-- Real-valued mass `(integratedTailMeasure μ).real A` on a measurable set `A` where
`integratedTailDensity μ` is Lebesgue integrable on `A`. -/
theorem measureReal_integratedTailMeasure_apply {μ : Measure ℝ} {A : Set ℝ} (hA : MeasurableSet A)
    (hint : IntegrableOn (integratedTailDensity μ) A volume) :
    (integratedTailMeasure μ).real A = ∫ x in A, integratedTailDensity μ x := by
  rw [integratedTailMeasure_def]
  exact TauCeti.MeasureTheory.measureReal_withDensity_ofReal
    (ae_of_all _ (integratedTailDensity_nonneg μ)) hA.nullMeasurableSet hint.aemeasurable

/-- Every integrated-tail measure on `ℝ` is `σ`-finite (and hence `s`-finite), since its
`ENNReal.ofReal` density with respect to Lebesgue measure is finite everywhere. -/
instance instSigmaFiniteIntegratedTailMeasure (μ : Measure ℝ) :
    SigmaFinite (integratedTailMeasure μ) := by
  rw [integratedTailMeasure_def]
  exact SigmaFinite.withDensity_ofReal _

/-- The iterated Volterra cumulative sequence `(h_n)_{n ≥ 0}` associated with
`integratedTailDensity μ`, defined recursively by `h_0(u) = 1` for `0 ≤ u` (`0` for `u < 0`) and
`h_{n + 1}(u) = ∫ s in Set.Ioc 0 u, h_n(u - s) * integratedTailDensity μ s`. -/
def iteratedVolterraCum (μ : Measure ℝ) : ℕ → ℝ → ℝ
  | 0, u => if 0 ≤ u then 1 else 0
  | n + 1, u =>
      ∫ s in Set.Ioc 0 u, iteratedVolterraCum μ n (u - s) * integratedTailDensity μ s

/-- Function-level unfolding of `PaperLib.MeasureTheory.Measure.iteratedVolterraCum`. -/
theorem iteratedVolterraCum_def (μ : Measure ℝ) :
    iteratedVolterraCum μ = fun
      | 0, u => if 0 ≤ u then 1 else 0
      | n + 1, u =>
          ∫ s in Set.Ioc 0 u, iteratedVolterraCum μ n (u - s) * integratedTailDensity μ s := by
  funext n u
  cases n <;> rfl

/-- Zeroth iterated Volterra cumulative function `h_0(u) = 1` for `0 ≤ u` and `0` for `u < 0`. -/
@[simp, grind =]
theorem iteratedVolterraCum_zero (μ : Measure ℝ) (u : ℝ) :
    iteratedVolterraCum μ 0 u = if 0 ≤ u then 1 else 0 := (rfl)

/-- Recursive step `h_{n + 1}(u) = ∫ s in Set.Ioc 0 u, h_n(u - s) * integratedTailDensity μ s`
for `PaperLib.MeasureTheory.Measure.iteratedVolterraCum`. -/
@[simp, grind =]
theorem iteratedVolterraCum_succ (μ : Measure ℝ) (n : ℕ) (u : ℝ) :
    iteratedVolterraCum μ (n + 1) u =
      ∫ s in Set.Ioc 0 u, iteratedVolterraCum μ n (u - s) * integratedTailDensity μ s := (rfl)

/-- For `0 ≤ u`, the zeroth iterated Volterra cumulative function `h_0(u)` equals `1`. -/
theorem iteratedVolterraCum_zero_of_nonneg (μ : Measure ℝ) {u : ℝ} (hu : 0 ≤ u) :
    iteratedVolterraCum μ 0 u = 1 := by
  rw [iteratedVolterraCum_zero, ite_eq_left hu]

/-- For `u < 0`, the zeroth iterated Volterra cumulative function `h_0(u)` vanishes. -/
theorem iteratedVolterraCum_zero_of_neg (μ : Measure ℝ) {u : ℝ} (hu : u < 0) :
    iteratedVolterraCum μ 0 u = 0 := by
  rw [iteratedVolterraCum_zero, ite_eq_right hu.not_ge]

/-- For `u ≤ 0`, every positive-order iterated Volterra cumulative function `h_{n + 1}(u)`
vanishes. -/
theorem iteratedVolterraCum_succ_of_nonpos (μ : Measure ℝ) (n : ℕ) {u : ℝ} (hu : u ≤ 0) :
    iteratedVolterraCum μ (n + 1) u = 0 := by
  rw [iteratedVolterraCum_succ, Set.Ioc_eq_empty_of_le hu, setIntegral_empty]

/-- For `u < 0`, every iterated Volterra cumulative function `h_n(u)` vanishes for all `n : ℕ`. -/
theorem iteratedVolterraCum_of_neg (μ : Measure ℝ) (n : ℕ) {u : ℝ} (hu : u < 0) :
    iteratedVolterraCum μ n u = 0 := by
  cases n with
  | zero => exact iteratedVolterraCum_zero_of_neg μ hu
  | succ k => exact iteratedVolterraCum_succ_of_nonpos μ k hu.le

end Definitions

/-! ### Support, absolute continuity, density transfer, and `TauCeti` equilibrium bridge -/

section UnconditionalProperties

private lemma integral_id_nonneg_of_measure_Iio_zero {μ : Measure ℝ} (hneg : μ (Set.Iio 0) = 0) :
    0 ≤ ∫ x, x ∂μ :=
  integral_nonneg_of_ae (by simpa [Filter.EventuallyLE, ae_iff, Set.Iio_def] using hneg)

/-- Every integrated-tail measure is absolutely continuous with respect to Lebesgue measure. -/
theorem integratedTailMeasure_absolutelyContinuous (μ : Measure ℝ) :
    integratedTailMeasure μ ≪ volume := by
  rw [integratedTailMeasure_def]
  exact withDensity_absolutelyContinuous _ _

/-- Every integrated-tail measure on `ℝ` is atom-free. -/
instance instNullSingletonClassIntegratedTailMeasure (μ : Measure ℝ) :
    NullSingletonClass (integratedTailMeasure μ) := by
  rw [integratedTailMeasure_def]
  infer_instance

/-- Every integrated-tail measure assigns zero mass to the nonpositive half-line `(-∞, 0]`. -/
@[simp, grind =]
theorem integratedTailMeasure_Iic_zero (μ : Measure ℝ) :
    integratedTailMeasure μ (Set.Iic 0) = 0 := by
  rw [integratedTailMeasure_apply μ measurableSet_Iic]
  have hzero : ∀ x ∈ Set.Iic (0 : ℝ), ENNReal.ofReal (integratedTailDensity μ x) = 0 :=
    fun x hx ↦ by rw [integratedTailDensity_of_nonpos μ hx, ENNReal.ofReal_zero]
  rw [setLIntegral_congr_fun measurableSet_Iic hzero, lintegral_zero]

/-- Almost every real point under `integratedTailMeasure μ` is strictly positive. -/
theorem ae_pos_integratedTailMeasure (μ : Measure ℝ) :
    ∀ᵐ x ∂(integratedTailMeasure μ), 0 < x := by
  have hset : {x : ℝ | ¬ 0 < x} = Set.Iic 0 := by ext x; simp
  rw [ae_iff, hset]
  exact integratedTailMeasure_Iic_zero μ

/-- When `∫ y, y ∂μ ≤ 0`, `integratedTailMeasure μ` is the zero measure. -/
theorem integratedTailMeasure_of_integral_nonpos {μ : Measure ℝ} (hm : ∫ y, y ∂μ ≤ 0) :
    integratedTailMeasure μ = 0 := by
  have hzero : (fun x ↦ ENNReal.ofReal (integratedTailDensity μ x)) = 0 := by
    ext x
    rw [Pi.zero_apply, integratedTailDensity_of_integral_nonpos hm x, ENNReal.ofReal_zero]
  rw [integratedTailMeasure_def, hzero, withDensity_zero]

/-- Integrability against `integratedTailMeasure μ` reduces to Lebesgue integrability against the
nonnegative real density `integratedTailDensity μ`. -/
theorem integrable_integratedTailMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} {g : ℝ → E} :
    Integrable g (integratedTailMeasure μ) ↔
      Integrable (fun x ↦ integratedTailDensity μ x • g x) volume := by
  rw [integratedTailMeasure_def]
  exact TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
    (measurable_integratedTailDensity μ).aemeasurable
    (ae_of_all _ (integratedTailDensity_nonneg μ))

/-- Bochner integration against `integratedTailMeasure μ` equals Lebesgue integration against the
nonnegative real density `integratedTailDensity μ`. -/
theorem integral_integratedTailMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure ℝ) (g : ℝ → E) :
    ∫ x, g x ∂(integratedTailMeasure μ) = ∫ x, integratedTailDensity μ x • g x := by
  rw [integratedTailMeasure_def]
  exact TauCeti.MeasureTheory.integral_withDensity_ofReal
    (measurable_integratedTailDensity μ).aemeasurable
    (ae_of_all _ (integratedTailDensity_nonneg μ)) g

/-- Bochner integration against `integratedTailMeasure μ` equals the set integral over `(0, ∞)`
weighted by `integratedTailDensity μ`. -/
theorem integral_integratedTailMeasure_eq_setIntegral_Ioi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure ℝ) (g : ℝ → E) :
    ∫ x, g x ∂(integratedTailMeasure μ) =
      ∫ x in Set.Ioi (0 : ℝ), integratedTailDensity μ x • g x := by
  rw [integral_integratedTailMeasure_eq, ← integral_indicator measurableSet_Ioi]
  congr 1
  ext x
  by_cases hx : 0 < x
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, integratedTailDensity_of_nonpos μ (not_lt.mp hx), zero_smul]

/-- For every Borel measure `F` on `ℝ≥0` (including zero, infinite-mean, or non-finite measures),
the integrated-tail equilibrium measure of the pushforward `F.map ((↑) : ℝ≥0 → ℝ)` coincides
unconditionally with `F.equilibriumExcessLaw`. -/
theorem integratedTailMeasure_map_coe_nnreal (F : Measure ℝ≥0) :
    integratedTailMeasure (F.map ((↑) : ℝ≥0 → ℝ)) = F.equilibriumExcessLaw := by
  set μ : Measure ℝ := F.map ((↑) : ℝ≥0 → ℝ)
  set M : ℝ≥0∞ := ∫⁻ u, (u : ℝ≥0∞) ∂F
  have hmean_map : ∫ y, y ∂μ = ∫ u : ℝ≥0, (u : ℝ) ∂F :=
    integral_map measurable_coe_nnreal_real.aemeasurable aestronglyMeasurable_id
  have henorm : (∫⁻ u : ℝ≥0, ‖(u : ℝ)‖ₑ ∂F) = M :=
    lintegral_congr fun u ↦ by simp [Real.eNorm_eq_ofReal_abs]
  rcases eq_or_ne M ⊤ with htop | htop
  · have hnotint : ¬ Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F := by
      intro hint
      have hfin := hint.2
      rw [hasFiniteIntegral_def, henorm, htop] at hfin
      exact lt_irrefl ⊤ hfin
    have hm0 : ∫ y, y ∂μ = 0 := by rw [hmean_map, integral_undef hnotint]
    rw [integratedTailMeasure_of_integral_nonpos hm0.le,
      equilibriumExcessLaw_eq_zero_of_mean_eq_top F htop]
  rcases eq_or_ne M 0 with hzero | hzero
  · have hae0 : (fun u : ℝ≥0 ↦ (u : ℝ)) =ᵐ[F] fun _ ↦ (0 : ℝ) := by
      have hae_enn := (lintegral_eq_zero_iff measurable_coe_nnreal_ennreal).mp hzero
      filter_upwards [hae_enn] with u hu
      simpa using hu
    have hm0 : ∫ y, y ∂μ = 0 := by
      rw [hmean_map, integral_congr_ae hae0, integral_zero]
    have heq0 : F.equilibriumExcessLaw = 0 := by
      rw [← Measure.measure_univ_eq_zero, equilibriumExcessLaw_univ]
      change M⁻¹ * M = 0
      rw [hzero, mul_zero]
    rw [integratedTailMeasure_of_integral_nonpos hm0.le, heq0]
  · have hm_eq : ∫ y, y ∂μ = M.toReal := by
      rw [hmean_map, integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun u ↦ u.coe_nonneg) measurable_coe_nnreal_real.aestronglyMeasurable]
      congr 2
      ext u
      exact ENNReal.ofReal_coe_nnreal
    have hm_pos : 0 < ∫ y, y ∂μ := hm_eq ▸ ENNReal.toReal_pos hzero htop
    ext s hs
    rw [integratedTailMeasure_apply μ hs, equilibriumExcessLaw_apply F hs]
    have hind : ∫⁻ x in s, ENNReal.ofReal (integratedTailDensity μ x) =
        ∫⁻ x in s ∩ Ioi 0, ENNReal.ofReal (integratedTailDensity μ x) := by
      rw [inter_comm, ← setLIntegral_indicator measurableSet_Ioi]
      refine setLIntegral_congr_fun hs fun x _ ↦ ?_
      by_cases hx : 0 < x
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, integratedTailDensity_of_nonpos μ (not_lt.mp hx),
          ENNReal.ofReal_zero]
    rw [hind, ← lintegral_const_mul _
      (Antitone.measurable fun _ _ h ↦ measure_mono fun _ hu ↦ h.trans_lt hu)]
    refine setLIntegral_congr_fun (hs.inter measurableSet_Ioi) fun x hx ↦ ?_
    have hxpos : 0 < x := hx.2
    have hmap_Ioi : μ (Ioi x) = F {u : ℝ≥0 | x < (u : ℝ)} :=
      Measure.map_apply measurable_coe_nnreal_real measurableSet_Ioi
    have hfin_Ioi : μ (Ioi x) < ⊤ := by
      rw [hmap_Ioi]
      have hsub : {u : ℝ≥0 | x < (u : ℝ)} ⊆ {u : ℝ≥0 | ENNReal.ofReal x ≤ (u : ℝ≥0∞)} :=
        fun u hu ↦ by
          simpa only [Set.mem_ofPred_eq, ENNReal.ofReal_coe_nnreal] using
            ENNReal.ofReal_le_ofReal (le_of_lt hu)
      have hmarkov : ENNReal.ofReal x * F {u : ℝ≥0 | x < (u : ℝ)} ≤ M :=
        (mul_le_mul_right (measure_mono hsub) _).trans
          (mul_meas_ge_le_lintegral₀ measurable_coe_nnreal_ennreal.aemeasurable _)
      by_contra! hinf
      rw [top_le_iff] at hinf
      rw [hinf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hxpos).ne'] at hmarkov
      exact htop (top_le_iff.mp hmarkov)
    have hdens : integratedTailDensity μ x = (F {u : ℝ≥0 | x < (u : ℝ)}).toReal / M.toReal := by
      rw [integratedTailDensity_of_pos hxpos hfin_Ioi hm_pos, measureReal_def, hmap_Ioi, hm_eq]
    rw [hdens, ENNReal.ofReal_div_of_pos (hm_eq ▸ hm_pos),
      ENNReal.ofReal_toReal (hmap_Ioi ▸ hfin_Ioi.ne),
      ENNReal.ofReal_toReal htop, div_eq_mul_inv, mul_comm]

end UnconditionalProperties

/-! ### Layer-cake normalization, stop-loss identity, and zero-mean boundary -/

section NormalizationAndStopLoss

private lemma lintegral_Ioi_measure_Ioi_eq {μ : Measure ℝ} [SFinite μ] (d : ℝ) :
    ∫⁻ x in Set.Ioi d, μ (Set.Ioi x) = ∫⁻ y, ENNReal.ofReal (max (y - d) 0) ∂μ := by
  have hsub := TauCeti.lintegral_ofReal_sub_eq_lintegral_measure μ
    aemeasurable_const aemeasurable_id (f := fun _ ↦ d) (g := fun y ↦ y)
  have hmax_ofReal : (∫⁻ y, ENNReal.ofReal (max (y - d) 0) ∂μ) =
      ∫⁻ y, ENNReal.ofReal (y - d) ∂μ :=
    lintegral_congr fun y ↦ by simp [ENNReal.ofReal_max]
  rw [restrict_congr_set Ioi_ae_eq_Ici, ← lintegral_indicator measurableSet_Ici, hmax_ofReal, hsub]
  refine lintegral_congr fun x ↦ ?_
  by_cases hdx : d ≤ x
  · rw [Set.indicator_of_mem hdx]
    exact congrArg μ (by ext y; simp [hdx])
  · rw [Set.indicator_of_notMem hdx]
    have hempty : {y : ℝ | d ≤ x ∧ x < y} = ∅ := by ext y; simp [hdx]
    rw [hempty, measure_empty]

/-- For a finite Borel measure `μ` on `ℝ` with `Integrable (fun x ↦ |x|) μ`, the real-valued right
tail `x ↦ μ.real (Set.Ioi x)` is Lebesgue integrable on `(d, ∞)` for every threshold `d : ℝ`. -/
theorem integrableOn_Ioi_measureReal_Ioi {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x|) μ) (d : ℝ) :
    IntegrableOn (fun x ↦ μ.real (Set.Ioi x)) (Set.Ioi d) volume := by
  have hint_id : Integrable (fun x : ℝ ↦ x) μ :=
    (integrable_norm_iff aestronglyMeasurable_id).mp (by simpa [Real.norm_eq_abs] using hint)
  have hint_max : Integrable (fun x : ℝ ↦ max (x - d) 0) μ :=
    (hint_id.sub (integrable_const d)).sup (integrable_const 0)
  apply integrable_toReal_of_lintegral_ne_top (measurable_measure_Ioi μ).aemeasurable.restrict
  rw [lintegral_Ioi_measure_Ioi_eq d,
    ← ofReal_integral_eq_lintegral_ofReal hint_max (ae_of_all _ fun _ ↦ le_max_right _ _)]
  exact ENNReal.ofReal_ne_top

/-- Layer-cake stop-loss tail identity: for any finite Borel measure `μ` on `ℝ` with
`Integrable (fun x ↦ |x|) μ` and any real threshold `d : ℝ`,
`∫ x in Set.Ioi d, μ.real (Set.Ioi x) = ∫ x, max (x - d) 0 ∂μ`. -/
theorem setIntegral_Ioi_measureReal_Ioi {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x|) μ) (d : ℝ) :
    ∫ x in Set.Ioi d, μ.real (Set.Ioi x) = ∫ x, max (x - d) 0 ∂μ := by
  have hint_id : Integrable (fun x : ℝ ↦ x) μ :=
    (integrable_norm_iff aestronglyMeasurable_id).mp (by simpa [Real.norm_eq_abs] using hint)
  have hint_max : Integrable (fun x : ℝ ↦ max (x - d) 0) μ :=
    (hint_id.sub (integrable_const d)).sup (integrable_const 0)
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun x ↦ max (x - d) 0)
      (ae_of_all _ fun _ ↦ le_max_right _ _) hint_max.aestronglyMeasurable,
    ← lintegral_Ioi_measure_Ioi_eq d,
    ← integral_toReal (measurable_measure_Ioi μ).aemeasurable.restrict
      (ae_of_all _ fun _ ↦ measure_lt_top μ _)]
  rfl

/-- For a finite Borel measure `μ` on `ℝ` supported on `[0, ∞)` (`μ (Set.Iio 0) = 0`) with finite
first moment `Integrable (fun x ↦ |x|) μ`, the integral of the strict right tail over `(0, ∞)`
equals the first moment `∫ x, x ∂μ`. -/
theorem setIntegral_Ioi_zero_measureReal_Ioi {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hneg : μ (Set.Iio 0) = 0) (hint : Integrable (fun x : ℝ ↦ |x|) μ) :
    ∫ x in Set.Ioi (0 : ℝ), μ.real (Set.Ioi x) = ∫ x, x ∂μ := by
  rw [setIntegral_Ioi_measureReal_Ioi hint 0]
  refine integral_congr_ae ?_
  have hnn : ∀ᵐ x ∂μ, 0 ≤ x := by simpa [ae_iff, Set.Iio_def] using hneg
  filter_upwards [hnn] with x hx
  rw [sub_zero, max_eq_left hx]

private lemma integratedTailDensity_eq_indicator_of_isFiniteMeasure (μ : Measure ℝ)
    [IsFiniteMeasure μ] :
    integratedTailDensity μ =
      if ∫ y, y ∂μ ≤ 0 then 0
      else (Set.Ioi 0).indicator (fun x ↦ μ.real (Set.Ioi x) / (∫ y, y ∂μ)) := by
  ext x
  by_cases hm : ∫ y, y ∂μ ≤ 0
  · rw [ite_eq_left hm, Pi.zero_apply, integratedTailDensity_of_integral_nonpos hm x]
  · rw [ite_eq_right hm]
    have hpos : 0 < ∫ y, y ∂μ := lt_of_not_ge hm
    by_cases hx : 0 < x
    · rw [Set.indicator_of_mem hx, integratedTailDensity_of_pos hx (measure_lt_top μ _) hpos]
    · rw [Set.indicator_of_notMem hx, integratedTailDensity_of_nonpos μ (not_lt.mp hx)]

/-- For any finite Borel measure `μ` on `ℝ` with `Integrable (fun x ↦ |x|) μ`,
`integratedTailDensity μ` is Lebesgue integrable on `ℝ`. -/
theorem integrable_integratedTailDensity {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x|) μ) :
    Integrable (integratedTailDensity μ) volume := by
  rw [integratedTailDensity_eq_indicator_of_isFiniteMeasure μ]
  split_ifs with hm
  · exact integrable_zero ℝ ℝ volume
  · exact IntegrableOn.integrable_indicator
      ((integrableOn_Ioi_measureReal_Ioi hint 0).div_const _) measurableSet_Ioi

/-- When `μ` is a finite Borel measure on `ℝ` with `μ (Set.Iio 0) = 0`, finite first moment
`Integrable (fun x ↦ |x|) μ`, and strictly positive mean `0 < ∫ x, x ∂μ`, the integrated-tail
density `integratedTailDensity μ` integrates to `1` over `ℝ`. -/
theorem integral_integratedTailDensity {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hneg : μ (Set.Iio 0) = 0) (hint : Integrable (fun x : ℝ ↦ |x|) μ) (hpos : 0 < ∫ x, x ∂μ) :
    ∫ x, integratedTailDensity μ x = 1 := by
  rw [integratedTailDensity_eq_indicator_of_isFiniteMeasure μ, ite_eq_right hpos.not_ge,
    integral_indicator measurableSet_Ioi, integral_div,
    setIntegral_Ioi_zero_measureReal_Ioi hneg hint, div_self hpos.ne']

/-- When `μ` is a finite Borel measure on `ℝ` with `μ (Set.Iio 0) = 0`, finite first moment
`Integrable (fun x ↦ |x|) μ`, and strictly positive mean `0 < ∫ x, x ∂μ`,
`integratedTailMeasure μ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_integratedTailMeasure {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hneg : μ (Set.Iio 0) = 0) (hint : Integrable (fun x : ℝ ↦ |x|) μ) (hpos : 0 < ∫ x, x ∂μ) :
    IsProbabilityMeasure (integratedTailMeasure μ) := by
  refine ⟨?_⟩
  rw [integratedTailMeasure_apply μ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_integratedTailDensity hint)
      (ae_of_all _ (integratedTailDensity_nonneg μ)),
    integral_integratedTailDensity hneg hint hpos, ENNReal.ofReal_one]

/-- Under the hypotheses of `isProbabilityMeasure_integratedTailMeasure`, `integratedTailMeasure μ`
assigns full probability `1` to the open positive half-line `(0, ∞)`. -/
theorem integratedTailMeasure_Ioi_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hneg : μ (Set.Iio 0) = 0) (hint : Integrable (fun x : ℝ ↦ |x|) μ) (hpos : 0 < ∫ x, x ∂μ) :
    integratedTailMeasure μ (Set.Ioi 0) = 1 := by
  let _ : IsProbabilityMeasure (integratedTailMeasure μ) :=
    isProbabilityMeasure_integratedTailMeasure hneg hint hpos
  rw [← compl_Iic, prob_compl_eq_one_iff measurableSet_Iic]
  exact integratedTailMeasure_Iic_zero μ

/-- Stop-loss identity for finite measures with strictly positive mean: for `0 ≤ d`,
`∫ x, max (x - d) 0 ∂μ = (∫ x, x ∂μ) * (integratedTailMeasure μ).real (Set.Ioi d)`. -/
theorem integral_max_sub_zero_of_integral_pos {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x|) μ) (hpos : 0 < ∫ x, x ∂μ) {d : ℝ} (hd : 0 ≤ d) :
    ∫ x, max (x - d) 0 ∂μ = (∫ x, x ∂μ) * (integratedTailMeasure μ).real (Set.Ioi d) := by
  rw [← setIntegral_Ioi_measureReal_Ioi hint d,
    measureReal_integratedTailMeasure_apply measurableSet_Ioi
      (integrable_integratedTailDensity hint).integrableOn]
  have hcongr : ∫ x in Set.Ioi d, integratedTailDensity μ x =
      (∫ x in Set.Ioi d, μ.real (Set.Ioi x)) / (∫ y, y ∂μ) := by
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hxpos : 0 < x := hd.trans_lt hx
    rw [integratedTailDensity_of_pos hxpos (measure_lt_top μ _) hpos]
  rw [hcongr, mul_div_cancel₀ _ hpos.ne']

/-- Stop-loss identity for finite measures supported on `[0, ∞)`: for every retention threshold
`0 ≤ d`, `∫ x, max (x - d) 0 ∂μ = (∫ x, x ∂μ) * (integratedTailMeasure μ).real (Set.Ioi d)`
(holding for both zero and positive first moment). -/
theorem integral_max_sub_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hneg : μ (Set.Iio 0) = 0) (hint : Integrable (fun x : ℝ ↦ |x|) μ) {d : ℝ} (hd : 0 ≤ d) :
    ∫ x, max (x - d) 0 ∂μ = (∫ x, x ∂μ) * (integratedTailMeasure μ).real (Set.Ioi d) := by
  by_cases hpos : 0 < ∫ x, x ∂μ
  · exact integral_max_sub_zero_of_integral_pos hint hpos hd
  · have hm0 : ∫ x, x ∂μ = 0 :=
      le_antisymm (not_lt.mp hpos) (integral_id_nonneg_of_measure_Iio_zero hneg)
    have hint_id : Integrable (fun x : ℝ ↦ x) μ :=
      (integrable_norm_iff aestronglyMeasurable_id).mp (by simpa [Real.norm_eq_abs] using hint)
    have hint_max : Integrable (fun x : ℝ ↦ max (x - d) 0) μ :=
      (hint_id.sub (integrable_const d)).sup (integrable_const 0)
    have hle : ∫ x, max (x - d) 0 ∂μ ≤ ∫ x, x ∂μ := by
      refine integral_mono_ae hint_max hint_id ?_
      have hnn : ∀ᵐ x ∂μ, 0 ≤ x := by simpa [ae_iff, Set.Iio_def] using hneg
      filter_upwards [hnn] with x hx
      exact max_le (sub_le_self x hd) hx
    have h0 : ∫ x, max (x - d) 0 ∂μ = 0 :=
      le_antisymm (hle.trans_eq hm0) (integral_nonneg fun _ ↦ le_max_right _ _)
    rw [h0, hm0, zero_mul]

/-- The integrated-tail measure of the degenerate point mass `MeasureTheory.Measure.dirac (0 : ℝ)`
is zero. -/
@[simp]
theorem integratedTailMeasure_dirac_zero :
    integratedTailMeasure (Measure.dirac (0 : ℝ)) = 0 :=
  integratedTailMeasure_of_integral_nonpos (by simp)

/-- `integratedTailMeasure (MeasureTheory.Measure.dirac (0 : ℝ))` is not a probability measure,
showing that strict positivity `0 < ∫ x, x ∂μ` in
`PaperLib.MeasureTheory.Measure.isProbabilityMeasure_integratedTailMeasure` cannot be weakened to
`0 ≤ ∫ x, x ∂μ`. -/
theorem not_isProbabilityMeasure_integratedTailMeasure_dirac_zero :
    ¬ IsProbabilityMeasure (integratedTailMeasure (Measure.dirac (0 : ℝ))) := by
  rw [integratedTailMeasure_dirac_zero]
  exact fun h ↦ by have huniv := h.measure_univ; simp at huniv

end NormalizationAndStopLoss

/-! ### Exponential fixed point and atom-free convolution powers -/

section ExponentialAndConvolutions

/-- For `0 < β` and `0 < x`, the integrated-tail density of `ProbabilityTheory.expMeasure β` is
`β * Real.exp (-β * x)`. -/
theorem integratedTailDensity_expMeasure_of_pos {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    integratedTailDensity (ProbabilityTheory.expMeasure β) x = β * Real.exp (-β * x) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure β) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hβ
  have hm : ∫ y, y ∂ProbabilityTheory.expMeasure β = β⁻¹ :=
    TauCeti.Probability.integral_id_expMeasure hβ
  rw [integratedTailDensity_of_pos hx (measure_lt_top _ _) (hm ▸ inv_pos.mpr hβ), hm,
    TauCeti.Probability.measureReal_Ioi_expMeasure hβ x, ite_eq_left hx.le, div_inv_eq_mul,
    mul_comm, neg_mul]

/-- Exponential equilibrium fixed point: for `0 < β`, the integrated-tail measure of
`ProbabilityTheory.expMeasure β` equals `ProbabilityTheory.expMeasure β`. -/
@[simp]
theorem integratedTailMeasure_expMeasure {β : ℝ} (hβ : 0 < β) :
    integratedTailMeasure (ProbabilityTheory.expMeasure β) = ProbabilityTheory.expMeasure β := by
  rw [integratedTailMeasure_def]
  conv_rhs => rw [TauCeti.Probability.expMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne0] with x hx0
  rw [exponentialPDF_eq]
  rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
  · rw [integratedTailDensity_of_nonpos _ hxneg.le, ite_eq_right (not_le.mpr hxneg)]
  · rw [integratedTailDensity_expMeasure_of_pos hβ hxpos, ite_eq_left hxpos.le, neg_mul]

/-- For every Borel measure `η` on `ℝ` and `n : ℕ`, the positive convolution power
`(integratedTailMeasure η).convolutionPower (n + 1)` is absolutely continuous with respect to
Lebesgue measure. -/
theorem convolutionPower_succ_integratedTailMeasure_absolutelyContinuous (η : Measure ℝ) (n : ℕ) :
    (integratedTailMeasure η).convolutionPower (n + 1) ≪ volume :=
  convolutionPower_succ_absolutelyContinuous (integratedTailMeasure_absolutelyContinuous η) n

/-- Every positive convolution power `(integratedTailMeasure η).convolutionPower (n + 1)` of an
integrated-tail measure is atom-free. -/
instance instNullSingletonClassConvolutionPowerSuccIntegratedTailMeasure (η : Measure ℝ) (n : ℕ) :
    NullSingletonClass ((integratedTailMeasure η).convolutionPower (n + 1)) :=
  ⟨fun x ↦ convolutionPower_succ_integratedTailMeasure_absolutelyContinuous η n
    (measure_singleton x)⟩

/-- Every singleton `{x}` has zero mass under any positive convolution power
`(integratedTailMeasure η).convolutionPower (n + 1)`. -/
theorem integratedTailMeasure_convolutionPower_succ_singleton (η : Measure ℝ) (n : ℕ) (x : ℝ) :
    (integratedTailMeasure η).convolutionPower (n + 1) {x} = 0 :=
  measure_singleton x

end ExponentialAndConvolutions

end PaperLib.MeasureTheory.Measure

end
