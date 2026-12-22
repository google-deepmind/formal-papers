module

public import PaperLib.MeasureTheory.Covering.ClosedBallMaximal
public import PaperLib.MeasureTheory.Covering.DoublingMetricMeasure

import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Average

/-!
# Closed-Ball Integral Averages, Differentiation, and $L^p$ Structure

This module develops the Layer 3 theory of fixed-radius closed-ball integral averages
`closedBallAvg μ r f x := ⨍ y in Metric.closedBall x r, f y ∂μ` on metric and pseudometric measure
spaces, together with doubling $L^p$ operator bounds, pointwise and $L^p$ approximation as
$r \to 0^+$, symmetric-difference continuity of closed-ball measures at points with null spheres,
and structural theorems on the Banach space `Lp ℝ p μ`.

For a globally doubling metric measure `μ` with constant `γ ≥ 1` on a pseudometric space with
measurable open sets, `closedBallAvg μ r` maps `AEStronglyMeasurable` functions to strongly
measurable functions via Tonelli's theorem on the second-countable product space, and satisfies the
uniform strong-type $(p, p)$ bound
`eLpNorm (closedBallAvg μ r f) p μ ≤ ENNReal.ofReal (γ ^ (1 / p.toReal)) * eLpNorm f p μ`
for all $1 \le p < \infty$ and $r > 0$. When `μ` is also Borel-regular
(`IsBorelRegularMetricMeasure μ`), trimming to the Borel $\sigma$-algebra yields both the
almost-everywhere Lebesgue differentiation theorem `closedBallAvg μ r f x → f x` and strong $L^p$
approximation `eLpNorm (closedBallAvg μ r f - f) p μ → 0` as $r \to 0^+$ without assuming
`BorelSpace X`.

We further establish that vanishing sphere measure `μ (Metric.sphere x r) = 0` (in particular,
radial continuity of `s ↦ μ (Metric.closedBall x s)` on `(0, ∞)`) implies continuity of
`y ↦ μ (Metric.closedBall x r ∆ Metric.closedBall y r)` and of `y ↦ μ (Metric.closedBall y r)`
at `x`, and prove that `Lp ℝ p μ` ($1 \le p < \infty$) is separable whenever `X` is
second-countable and `μ` is Borel-regular (in particular, globally doubling), while `Lp ℝ p μ`
($1 \le p \le \infty$) is infinite-dimensional on any infinite metric space with a locally finite
open-positive measure. Concrete evaluations of `closedBallAvg` on `(ℝ, volume)` for the indicator
of `[0, 1]` confirm non-vacuity.

## Main declarations

- `closedBallAvg`, `closedBallAvg_def`, `closedBallAvg_apply`, `closedBallAvg_real_eq`,
  `closedBallAvg_zero`, `closedBallAvg_const`, `closedBallAvg_congr_ae`,
  `closedBallAvg_congr_on_closedBall`, `closedBallAvg_add`, `closedBallAvg_sub`,
  `closedBallAvg_neg`, `closedBallAvg_smul`, `norm_closedBallAvg_le`,
  `enorm_closedBallAvg_le_setLAverage`, `enorm_closedBallAvg_rpow_le`, `enorm_closedBallAvg_le`,
  `norm_closedBallAvg_le_eLpNorm`.
- `stronglyMeasurable_closedBallAvg_of_sFinite`, `stronglyMeasurable_closedBallAvg`,
  `aestronglyMeasurable_closedBallAvg`, `eLpNorm_closedBallAvg_le_of_aestronglyMeasurable`,
  `eLpNorm_closedBallAvg_le`, `memLp_closedBallAvg`.
- `tendsto_closedBallAvg_of_continuousAt`, `ae_tendsto_closedBallAvg_of_memLp`,
  `tendsto_eLpNorm_closedBallAvg_sub`.
- `tendsto_measure_symmDiff_closedBall_of_measure_sphere_eq_zero`,
  `measure_sphere_eq_zero_of_continuousOn_closedBall_measure`,
  `tendsto_measure_symmDiff_closedBall_of_continuousOn`,
  `tendsto_measure_closedBall_of_tendsto_symmDiff`,
  `tendsto_measureReal_closedBall_of_tendsto_symmDiff`.
- `separableSpace_lp_of_isBorelRegular_of_secondCountable`,
  `separableSpace_lp_of_isDoublingMetricMeasure`, `not_finiteDimensional_lp_of_infinite`.
- `closedBallAvg_indicator_Icc_zero_one_at_half`, `closedBallAvg_indicator_Icc_zero_one_at_two`.
-/

@[expose] public section

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal symmDiff Topology

namespace MeasureTheory

/-! ### Definition and Basic Algebra -/

section Basic

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closed-ball integral average of `f : X → E` at scale `r : ℝ` and center `x : X` with
respect to a measure `μ`: `⨍ y in Metric.closedBall x r, f y ∂μ`. -/
noncomputable def closedBallAvg (μ : Measure X) (r : ℝ) (f : X → E) (x : X) : E :=
  ⨍ y in Metric.closedBall x r, f y ∂μ

/-- Definitional unfolding of `closedBallAvg` as a function. -/
lemma closedBallAvg_def (μ : Measure X) (r : ℝ) (f : X → E) :
    closedBallAvg μ r f = fun x ↦ ⨍ y in Metric.closedBall x r, f y ∂μ :=
  rfl

/-- Pointwise evaluation of `closedBallAvg`. -/
lemma closedBallAvg_apply (μ : Measure X) (r : ℝ) (f : X → E) (x : X) :
    closedBallAvg μ r f x = ⨍ y in Metric.closedBall x r, f y ∂μ :=
  rfl

/-- Explicit real-valued formula for `closedBallAvg` of a real-valued function `f : X → ℝ`. -/
lemma closedBallAvg_real_eq (μ : Measure X) (r : ℝ) (f : X → ℝ) (x : X) :
    closedBallAvg μ r f x =
      (μ.real (Metric.closedBall x r))⁻¹ * ∫ y in Metric.closedBall x r, f y ∂μ := by
  rw [closedBallAvg_apply, setAverage_eq, smul_eq_mul]

/-- The closed-ball average of the zero function vanishes identically. -/
@[simp]
lemma closedBallAvg_zero (μ : Measure X) (r : ℝ) (x : X) :
    closedBallAvg μ r (0 : X → E) x = 0 := by
  simp [closedBallAvg_apply]

/-- The closed-ball average of a constant `c` on a ball of positive finite measure equals `c`. -/
@[simp]
lemma closedBallAvg_const [CompleteSpace E] {μ : Measure X} {r : ℝ} {x : X}
    (h0 : μ (Metric.closedBall x r) ≠ 0) (htop : μ (Metric.closedBall x r) ≠ ∞) (c : E) :
    closedBallAvg μ r (fun _ ↦ c) x = c := by
  rw [closedBallAvg_apply, setAverage_const h0 htop]

/-- Functions that agree `μ`-almost everywhere have identical closed-ball averages everywhere. -/
lemma closedBallAvg_congr_ae {μ : Measure X} {r : ℝ} {f g : X → E} (h : f =ᵐ[μ] g) :
    closedBallAvg μ r f = closedBallAvg μ r g := by
  ext x
  exact average_congr (ae_restrict_of_ae h)

/-- Two functions that agree `μ`-almost everywhere on `Metric.closedBall x r` have the same
closed-ball average at `x`. -/
lemma closedBallAvg_congr_on_closedBall [OpensMeasurableSpace X] {μ : Measure X} {r : ℝ} {x : X}
    {f g : X → E} (h : ∀ᵐ y ∂μ, y ∈ Metric.closedBall x r → f y = g y) :
    closedBallAvg μ r f x = closedBallAvg μ r g x :=
  setAverage_congr_fun measurableSet_closedBall h

/-- Additivity of `closedBallAvg` for functions integrable on `Metric.closedBall x r`. -/
lemma closedBallAvg_add {μ : Measure X} {r : ℝ} {x : X} {f g : X → E}
    (hf : IntegrableOn f (Metric.closedBall x r) μ)
    (hg : IntegrableOn g (Metric.closedBall x r) μ) :
    closedBallAvg μ r (f + g) x = closedBallAvg μ r f x + closedBallAvg μ r g x :=
  setAverage_add hf hg

/-- Subtractivity of `closedBallAvg` for functions integrable on `Metric.closedBall x r`. -/
lemma closedBallAvg_sub {μ : Measure X} {r : ℝ} {x : X} {f g : X → E}
    (hf : IntegrableOn f (Metric.closedBall x r) μ)
    (hg : IntegrableOn g (Metric.closedBall x r) μ) :
    closedBallAvg μ r (f - g) x = closedBallAvg μ r f x - closedBallAvg μ r g x :=
  setAverage_sub hf hg

/-- Negation commutes unconditionally with `closedBallAvg`. -/
@[simp]
lemma closedBallAvg_neg (μ : Measure X) (r : ℝ) (f : X → E) (x : X) :
    closedBallAvg μ r (-f) x = -closedBallAvg μ r f x := by
  simp [closedBallAvg_apply, setAverage_eq]

/-- Real scalar multiplication commutes unconditionally with `closedBallAvg`. -/
@[simp]
lemma closedBallAvg_smul (μ : Measure X) (r : ℝ) (c : ℝ) (f : X → E) (x : X) :
    closedBallAvg μ r (c • f) x = c • closedBallAvg μ r f x := by
  rw [closedBallAvg_apply, closedBallAvg_apply, setAverage_eq, setAverage_eq]
  change (μ.real (Metric.closedBall x r))⁻¹ • ∫ y in Metric.closedBall x r, c • f y ∂μ =
    c • (μ.real (Metric.closedBall x r))⁻¹ • ∫ y in Metric.closedBall x r, f y ∂μ
  rw [integral_smul, smul_comm]

/-- Pointwise triangle inequality for `closedBallAvg`: the norm of the average is at most the
average of the norm. -/
theorem norm_closedBallAvg_le (μ : Measure X) (r : ℝ) (f : X → E) (x : X) :
    ‖closedBallAvg μ r f x‖ ≤ ⨍ y in Metric.closedBall x r, ‖f y‖ ∂μ := by
  rw [closedBallAvg_apply, setAverage_eq, setAverage_eq, smul_eq_mul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
  gcongr
  exact norm_integral_le_integral_norm _

/-- Extended-norm triangle inequality for `closedBallAvg`. -/
theorem enorm_closedBallAvg_le_setLAverage (μ : Measure X) (r : ℝ) (f : X → E) (x : X) :
    ‖closedBallAvg μ r f x‖ₑ ≤ ⨍⁻ y in Metric.closedBall x r, ‖f y‖ₑ ∂μ :=
  TauCeti.enorm_setAverage_le_setLAverage μ f (Metric.closedBall x r)

/-- Pointwise Hölder bound on the `q`-th power of `‖closedBallAvg μ r f x‖ₑ` for `1 ≤ q`. -/
theorem enorm_closedBallAvg_rpow_le (μ : Measure X) (r : ℝ) (f : X → E) (x : X) {q : ℝ}
    (hq : 1 ≤ q) :
    ‖closedBallAvg μ r f x‖ₑ ^ q ≤
      (μ (Metric.closedBall x r))⁻¹ * ∫⁻ y in Metric.closedBall x r, ‖f y‖ₑ ^ q ∂μ :=
  TauCeti.enorm_setAverage_rpow_le hq

/-- Pointwise `L^p` Hölder bound for `closedBallAvg` in `ℝ≥0∞` (`1 ≤ p < ∞`). -/
theorem enorm_closedBallAvg_le (μ : Measure X) (r : ℝ) (f : X → E) (x : X) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (_hp' : p ≠ ∞) :
    ‖closedBallAvg μ r f x‖ₑ ≤
      (μ (Metric.closedBall x r)) ^ (-(p.toReal)⁻¹) *
        eLpNorm f p (μ.restrict (Metric.closedBall x r)) :=
  TauCeti.enorm_setAverage_le hp

/-- Pointwise real-valued `L^p` Hölder bound for `closedBallAvg` (`1 ≤ p < ∞`) on a ball of
positive finite measure. -/
theorem norm_closedBallAvg_le_eLpNorm [OpensMeasurableSpace X] {μ : Measure X} {r : ℝ} {f : X → E}
    {x : X} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) (h0 : μ (Metric.closedBall x r) ≠ 0)
    (htop : μ (Metric.closedBall x r) ≠ ∞)
    (hf : eLpNorm ((Metric.closedBall x r).indicator f) p μ ≠ ∞) :
    ‖closedBallAvg μ r f x‖ ≤
      (μ.real (Metric.closedBall x r)) ^ (-(1 / p.toReal)) *
        (eLpNorm ((Metric.closedBall x r).indicator f) p μ).toReal := by
  have hind : eLpNorm ((Metric.closedBall x r).indicator f) p μ =
      eLpNorm f p (μ.restrict (Metric.closedBall x r)) :=
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall.nullMeasurableSet
  have hpow_ne_top : (μ (Metric.closedBall x r)) ^ (-(p.toReal)⁻¹) ≠ ∞ := by
    rw [ENNReal.rpow_neg]
    exact ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos (pos_iff_ne_zero.mpr h0) htop).ne'
  have hle := enorm_closedBallAvg_le μ r f x hp hp'
  rw [← hind] at hle
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hpow_ne_top hf) hle
  rw [toReal_eNorm, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← measureReal_def,
    ← one_div] at hreal
  exact hreal

end Basic

/-! ### Measurability and Doubling $L^p$ Boundedness -/

section DoublingLp

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a second-countable pseudometric space with measurable open sets and an `s`-finite measure
`μ`, the fixed-radius closed-ball average of any `μ`-a.e. strongly measurable function is strongly
measurable. -/
theorem stronglyMeasurable_closedBallAvg_of_sFinite [SecondCountableTopology X] {μ : Measure X}
    [SFinite μ] (r : ℝ) {f : X → E} (hf : AEStronglyMeasurable f μ) :
    StronglyMeasurable (closedBallAvg μ r f) := by
  let f₀ : X → E := hf.mk f
  have hf₀ : StronglyMeasurable f₀ := hf.stronglyMeasurable_mk
  rw [closedBallAvg_congr_ae hf.ae_eq_mk]
  let D : Set (X × X) := {p | dist p.1 p.2 ≤ r}
  have hD : MeasurableSet D := (isClosed_le continuous_dist continuous_const).measurableSet
  have hF : StronglyMeasurable (D.indicator fun p : X × X ↦ f₀ p.2) :=
    (hf₀.comp_measurable measurable_snd).indicator hD
  have hint : StronglyMeasurable fun x ↦ ∫ y in Metric.closedBall x r, f₀ y ∂μ := by
    have h_eq : (fun x ↦ ∫ y in Metric.closedBall x r, f₀ y ∂μ) =
        fun x ↦ ∫ y, D.indicator (fun p : X × X ↦ f₀ p.2) (x, y) ∂μ := by
      ext x
      rw [← integral_indicator measurableSet_closedBall]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      by_cases hy : dist x y ≤ r
      · have h2 : y ∈ Metric.closedBall x r := by rwa [Metric.mem_closedBall, dist_comm]
        rw [indicator_of_mem h2, indicator_of_mem (show (x, y) ∈ D from hy)]
      · have h2 : y ∉ Metric.closedBall x r := by rwa [Metric.mem_closedBall, dist_comm]
        rw [indicator_of_notMem h2, indicator_of_notMem (show (x, y) ∉ D from hy)]
    rw [h_eq]
    exact hF.integral_prod_right'
  have hden : Measurable fun x ↦ (μ.real (Metric.closedBall x r))⁻¹ := by
    have hμ : Measurable fun x ↦ μ (Metric.closedBall x r) := by
      simpa only [setLIntegral_one] using
        (measurable_const (a := (1 : ℝ≥0∞))).setLIntegral_closedBall (μ := μ) r
    exact hμ.ennreal_toReal.inv
  have havg : closedBallAvg μ r f₀ =
      fun x ↦ (μ.real (Metric.closedBall x r))⁻¹ • ∫ y in Metric.closedBall x r, f₀ y ∂μ := by
    ext x; rw [closedBallAvg_apply, setAverage_eq]
  rw [havg]
  exact hden.stronglyMeasurable.smul hint

/-- On a globally doubling metric measure space (with open sets measurable), the fixed-radius
closed-ball average of any `μ`-a.e. strongly measurable function is strongly measurable. -/
theorem stronglyMeasurable_closedBallAvg {μ : Measure X} [IsDoublingMetricMeasure μ] (r : ℝ)
    {f : X → E} (hf : AEStronglyMeasurable f μ) :
    StronglyMeasurable (closedBallAvg μ r f) := by
  have : SecondCountableTopology X := IsDoublingMetricMeasure.toSecondCountableTopology μ
  exact stronglyMeasurable_closedBallAvg_of_sFinite r hf

/-- On a globally doubling metric measure space (with open sets measurable), the fixed-radius
closed-ball average of any `μ`-a.e. strongly measurable function is `μ`-a.e. strongly measurable. -/
theorem aestronglyMeasurable_closedBallAvg {μ : Measure X} [IsDoublingMetricMeasure μ] (r : ℝ)
    {f : X → E} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (closedBallAvg μ r f) μ :=
  (stronglyMeasurable_closedBallAvg r hf).aestronglyMeasurable

omit [OpensMeasurableSpace X] in
/-- Reciprocal center-shift bound under global doubling: for `x ∈ closedBall y r`,
`(μ (closedBall x r))⁻¹ ≤ ENNReal.ofReal γ * (μ (closedBall y r))⁻¹`. -/
private lemma inv_measure_closedBall_le_of_mem_closedBall {γ : ℝ} {μ : Measure X}
    (hγ : IsDoublingMetricMeasureWith γ μ) {r : ℝ} (hr : 0 < r) {x y : X}
    (hx : x ∈ Metric.closedBall y r) :
    (μ (Metric.closedBall x r))⁻¹ ≤ ENNReal.ofReal γ * (μ (Metric.closedBall y r))⁻¹ := by
  have hshift := hγ.measure_closedBall_le_of_dist_le hr (Metric.mem_closedBall.mp hx)
  have hx0 := hγ.measure_closedBall_ne_zero x hr
  have hxtop := hγ.measure_closedBall_ne_top x hr
  have hy0 := hγ.measure_closedBall_ne_zero y hr
  have hytop := hγ.measure_closedBall_ne_top y hr
  have hmul : (μ (Metric.closedBall x r))⁻¹ * μ (Metric.closedBall y r) ≤ ENNReal.ofReal γ := by
    calc (μ (Metric.closedBall x r))⁻¹ * μ (Metric.closedBall y r)
      _ ≤ (μ (Metric.closedBall x r))⁻¹ * (ENNReal.ofReal γ * μ (Metric.closedBall x r)) :=
          mul_le_mul_right hshift _
      _ = ENNReal.ofReal γ * ((μ (Metric.closedBall x r))⁻¹ * μ (Metric.closedBall x r)) := by ring
      _ = ENNReal.ofReal γ := by rw [ENNReal.inv_mul_cancel hx0 hxtop, mul_one]
  calc (μ (Metric.closedBall x r))⁻¹
    _ = ((μ (Metric.closedBall x r))⁻¹ * μ (Metric.closedBall y r)) *
          (μ (Metric.closedBall y r))⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel hy0 hytop, mul_one]
    _ ≤ ENNReal.ofReal γ * (μ (Metric.closedBall y r))⁻¹ := mul_le_mul_left hmul _

/-- Fundamental doubling $L^p$ operator bound for `closedBallAvg` on `μ`-a.e. strongly measurable
functions (`1 ≤ p < ∞`, `0 < r`). -/
theorem eLpNorm_closedBallAvg_le_of_aestronglyMeasurable {γ : ℝ} {μ : Measure X}
    (hγ : IsDoublingMetricMeasureWith γ μ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {r : ℝ} (hr : 0 < r) {f : X → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (closedBallAvg μ r f) p μ ≤ ENNReal.ofReal (γ ^ (1 / p.toReal)) * eLpNorm f p μ := by
  have hdoub : IsDoublingMetricMeasure μ := hγ.isDoublingMetricMeasure
  have hsc : SecondCountableTopology X := IsDoublingMetricMeasure.toSecondCountableTopology μ
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  have hq_pos : 0 < p.toReal := one_pos.trans_le hq
  have havg_meas : AEStronglyMeasurable (closedBallAvg μ r f) μ :=
    aestronglyMeasurable_closedBallAvg r hf
  let f₀ : X → E := hf.mk f
  have hf₀ : StronglyMeasurable f₀ := hf.stronglyMeasurable_mk
  have hf_ae : f =ᵐ[μ] f₀ := hf.ae_eq_mk
  let D : Set (X × X) := {z | dist z.1 z.2 ≤ r}
  have hD : MeasurableSet D := (isClosed_le continuous_dist continuous_const).measurableSet
  have hμ_meas : Measurable fun x ↦ (μ (Metric.closedBall x r))⁻¹ := by
    have hμ : Measurable fun x ↦ μ (Metric.closedBall x r) := by
      simpa only [setLIntegral_one] using
        (measurable_const (a := (1 : ℝ≥0∞))).setLIntegral_closedBall (μ := μ) r
    exact hμ.inv
  let Φ : X × X → ℝ≥0∞ :=
    D.indicator fun z ↦ (μ (Metric.closedBall z.1 r))⁻¹ * ‖f₀ z.2‖ₑ ^ p.toReal
  have hΦ_meas : Measurable Φ :=
    ((hμ_meas.comp measurable_fst).mul
      ((hf₀.eNorm.comp measurable_snd).pow_const p.toReal)).indicator hD
  have hstep1 : ∀ x : X, ‖closedBallAvg μ r f x‖ₑ ^ p.toReal ≤ ∫⁻ y, Φ (x, y) ∂μ := fun x ↦ by
    calc ‖closedBallAvg μ r f x‖ₑ ^ p.toReal
      _ ≤ (μ (Metric.closedBall x r))⁻¹ *
            ∫⁻ y in Metric.closedBall x r, ‖f y‖ₑ ^ p.toReal ∂μ :=
          enorm_closedBallAvg_rpow_le μ r f x hq
      _ = (μ (Metric.closedBall x r))⁻¹ *
            ∫⁻ y in Metric.closedBall x r, ‖f₀ y‖ₑ ^ p.toReal ∂μ := by
          congr 1
          exact lintegral_congr_ae
            (ae_restrict_of_ae (hf_ae.mono fun y hy ↦ by dsimp only; rw [hy]))
      _ = ∫⁻ y, Φ (x, y) ∂μ := by
          rw [← lintegral_indicator measurableSet_closedBall,
            ← lintegral_const_mul _ ((hf₀.eNorm.pow_const p.toReal).indicator
              measurableSet_closedBall)]
          refine lintegral_congr fun y ↦ ?_
          by_cases hy : dist x y ≤ r
          · have h2 : y ∈ Metric.closedBall x r := by rwa [Metric.mem_closedBall, dist_comm]
            simp [Φ, show (x, y) ∈ D from hy, h2]
          · have h2 : y ∉ Metric.closedBall x r := by rwa [Metric.mem_closedBall, dist_comm]
            simp [Φ, show (x, y) ∉ D from hy, h2]
  have hinner : ∀ y : X, ∫⁻ x, Φ (x, y) ∂μ ≤ ENNReal.ofReal γ * ‖f₀ y‖ₑ ^ p.toReal := fun y ↦ by
    have hsplit : ∫⁻ x, Φ (x, y) ∂μ =
        (∫⁻ x in Metric.closedBall y r, (μ (Metric.closedBall x r))⁻¹ ∂μ) *
          ‖f₀ y‖ₑ ^ p.toReal := by
      rw [← lintegral_indicator measurableSet_closedBall,
        ← lintegral_mul_const _ (hμ_meas.indicator measurableSet_closedBall)]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : dist x y ≤ r
      · simp [Φ, show (x, y) ∈ D from hx, show x ∈ Metric.closedBall y r from hx]
      · simp [Φ, show (x, y) ∉ D from hx, show x ∉ Metric.closedBall y r from hx]
    rw [hsplit]
    gcongr
    calc ∫⁻ x in Metric.closedBall y r, (μ (Metric.closedBall x r))⁻¹ ∂μ
      _ ≤ ∫⁻ _ in Metric.closedBall y r, ENNReal.ofReal γ * (μ (Metric.closedBall y r))⁻¹ ∂μ :=
          setLIntegral_mono' measurableSet_closedBall fun x hx ↦
            inv_measure_closedBall_le_of_mem_closedBall hγ hr hx
      _ = ENNReal.ofReal γ * (μ (Metric.closedBall y r))⁻¹ * μ (Metric.closedBall y r) := by
          rw [setLIntegral_const]
      _ = ENNReal.ofReal γ := by
          rw [mul_assoc, ENNReal.inv_mul_cancel (hγ.measure_closedBall_ne_zero y hr)
            (hγ.measure_closedBall_ne_top y hr), mul_one]
  have hlint : ∫⁻ x, ‖closedBallAvg μ r f x‖ₑ ^ p.toReal ∂μ ≤
      ENNReal.ofReal γ * ∫⁻ y, ‖f y‖ₑ ^ p.toReal ∂μ := by
    calc ∫⁻ x, ‖closedBallAvg μ r f x‖ₑ ^ p.toReal ∂μ
      _ ≤ ∫⁻ x, ∫⁻ y, Φ (x, y) ∂μ ∂μ := lintegral_mono hstep1
      _ = ∫⁻ y, ∫⁻ x, Φ (x, y) ∂μ ∂μ := lintegral_lintegral_swap hΦ_meas.aemeasurable
      _ ≤ ∫⁻ y, ENNReal.ofReal γ * ‖f₀ y‖ₑ ^ p.toReal ∂μ := lintegral_mono hinner
      _ = ENNReal.ofReal γ * ∫⁻ y, ‖f₀ y‖ₑ ^ p.toReal ∂μ :=
          lintegral_const_mul _ (hf₀.eNorm.pow_const p.toReal)
      _ = ENNReal.ofReal γ * ∫⁻ y, ‖f y‖ₑ ^ p.toReal ∂μ := by
          congr 1
          exact lintegral_congr_ae (hf_ae.symm.mono fun y hy ↦ by dsimp only; rw [hy])
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' havg_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hf]
  have hroot := ENNReal.rpow_le_rpow hlint (by positivity : (0 : ℝ) ≤ 1 / p.toReal)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_pos hγ.pos] at hroot
  exact hroot

/-- Fundamental doubling $L^p$ operator bound for `closedBallAvg`: for a globally doubling metric
measure with constant `γ`, `1 ≤ p < ∞`, `0 < r`, and `MemLp f p μ`,
`eLpNorm (closedBallAvg μ r f) p μ ≤ ENNReal.ofReal (γ ^ (1 / p.toReal)) * eLpNorm f p μ`. -/
theorem eLpNorm_closedBallAvg_le {γ : ℝ} {μ : Measure X} (hγ : IsDoublingMetricMeasureWith γ μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {r : ℝ} (hr : 0 < r) {f : X → E} (hf : MemLp f p μ) :
    eLpNorm (closedBallAvg μ r f) p μ ≤ ENNReal.ofReal (γ ^ (1 / p.toReal)) * eLpNorm f p μ :=
  eLpNorm_closedBallAvg_le_of_aestronglyMeasurable hγ hp hp' hr hf.aestronglyMeasurable

/-- On a globally doubling metric measure space (with open sets measurable), `closedBallAvg μ r`
preserves `MemLp · p μ` for `1 ≤ p < ∞` and `0 < r`. -/
theorem memLp_closedBallAvg {μ : Measure X} [IsDoublingMetricMeasure μ] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ ∞) {r : ℝ} (hr : 0 < r) {f : X → E} (hf : MemLp f p μ) :
    MemLp (closedBallAvg μ r f) p μ := by
  obtain ⟨γ, hγ⟩ := IsDoublingMetricMeasure.exists_isDoublingMetricMeasureWith (μ := μ)
  rw [memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)]
  exact (eLpNorm_closedBallAvg_le hγ hp hp' hr hf).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

end DoublingLp

/-! ### Pointwise Continuity, Lebesgue Differentiation, and $L^p$ Approximation -/

section DifferentiationAndApproximation

/-- Borel-space helper: Lebesgue differentiation for `closedBallAvg` under `[BorelSpace X]`. -/
private lemma ae_tendsto_closedBallAvg_of_borelSpace {X E : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsDoublingMetricMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g : X → E} (hg : MemLp g p μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r ↦ closedBallAvg μ r g x) (𝓝[>] 0) (𝓝 (g x)) := by
  have hg_loc : LocallyIntegrable g μ := hg.locallyIntegrable hp
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average μ hg_loc 1] with x hx
  exact hx (fun _ ↦ x) id tendsto_id
    (eventually_mem_nhdsWithin.mono fun r hr ↦
      Metric.mem_closedBall_self (by simpa using le_of_lt hr))

/-- Borel-space helper: approximation of `MemLp g p μ` by bounded continuous functions on a
second-countable locally finite Borel pseudometric measure space. -/
private lemma exists_boundedContinuous_eLpNorm_sub_le_of_borelSpace {X E : Type*}
    [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} (hp' : p ≠ ∞) {g : X → E} (hg : MemLp g p μ) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ φ : BoundedContinuousFunction X E,
      eLpNorm (g - (φ : X → E)) p μ ≤ δ ∧ MemLp (φ : X → E) p μ := by
  have : μ.WeaklyRegular :=
    Measure.WeaklyRegular.of_pseudoMetrizableSpace_secondCountable_of_locallyFinite μ
  exact hg.exists_boundedContinuous_eLpNorm_sub_le hp' hδ

/-- Borel-space helper: outer regularity approximation of a finite-measure Borel set by an open
superset on a second-countable locally finite Borel pseudometric measure space. -/
private lemma exists_isOpen_sdiff_lt_of_borelSpace {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsLocallyFiniteMeasure μ] {B : Set X} (hB : MeasurableSet B) (hμB : μ B ≠ ∞)
    {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ U, B ⊆ U ∧ IsOpen U ∧ μ U < ∞ ∧ μ (U \ B) < η := by
  have : μ.WeaklyRegular :=
    Measure.WeaklyRegular.of_pseudoMetrizableSpace_secondCountable_of_locallyFinite μ
  exact hB.exists_isOpen_sdiff_lt hμB hη

/-- Helper: every open set is measurable in `borel X`. -/
private lemma measurableSet_borel_of_isOpen {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsOpen s) : MeasurableSet[borel X] s :=
  MeasurableSpace.measurableSet_generateFrom hs

/-- Helper: every closed set is measurable in `borel X`. -/
private lemma measurableSet_borel_of_isClosed {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsClosed s) : MeasurableSet[borel X] s :=
  MeasurableSet.of_compl (m := borel X) (measurableSet_borel_of_isOpen hs.isOpen_compl)

/-- Helper: a finite sum of `borel X`-measurable indicators of constants is `borel X`-strongly
measurable. -/
private lemma stronglyMeasurable_borel_finset_sum_indicator {X E ι : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] (s : Finset ι) {B : ι → Set X}
    (hB : ∀ i ∈ s, MeasurableSet[borel X] (B i)) (c : ι → E) :
    StronglyMeasurable[borel X] fun x ↦ ∑ i ∈ s, (B i).indicator (fun _ ↦ c i) x := by
  let _ : MeasurableSpace X := borel X
  exact Finset.stronglyMeasurable_fun_sum s fun i hi ↦
    stronglyMeasurable_const.indicator (hB i hi)

/-- Under a $\sigma$-finite Borel-regular metric measure, every `μ`-a.e. strongly measurable
function into a Banach space agrees `μ`-almost everywhere with a Borel-strongly-measurable
function. -/
private lemma exists_borel_stronglyMeasurable_ae_eq {X E : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E] [CompleteSpace E]
    {μ : Measure X} [IsBorelRegularMetricMeasure μ] [SigmaFinite μ] {f : X → E}
    (hf : AEStronglyMeasurable f μ) :
    ∃ g : X → E, StronglyMeasurable[borel X] g ∧ f =ᵐ[μ] g := by
  classical
  let f₀ : X → E := hf.mk f
  have hf₀ : StronglyMeasurable f₀ := hf.stronglyMeasurable_mk
  let s : ℕ → SimpleFunc X E := hf₀.approx
  have hstep : ∀ n : ℕ, ∃ gn : X → E, StronglyMeasurable[borel X] gn ∧ s n =ᵐ[μ] gn := fun n ↦ by
    have hset : ∀ v ∈ (s n).range,
        ∃ B : Set X, MeasurableSet[borel X] B ∧ (s n) ⁻¹' {v} =ᵐ[μ] B := fun v _ ↦
      IsBorelRegularMetricMeasure.exists_borel_ae_eq μ ((s n).measurableSet_fiber v)
    choose B hB_meas hB_ae using fun v : (s n).range ↦ hset v.val v.property
    refine ⟨fun x ↦ ∑ v : (s n).range, (B v).indicator (fun _ ↦ v.val) x, ?_, ?_⟩
    · exact stronglyMeasurable_borel_finset_sum_indicator Finset.univ
        (fun v _ ↦ hB_meas v) (fun v ↦ v.val)
    · filter_upwards [ae_all_iff.mpr hB_ae] with x hx
      have hdecomp :
          s n x = ∑ v : (s n).range, ((s n) ⁻¹' {v.val}).indicator (fun _ ↦ v.val) x := by
        rw [Finset.sum_eq_single ⟨s n x, (s n).mem_range_self x⟩]
        · simp
        · intro v _ hne
          have hv : s n x ≠ v.val := fun h ↦ hne (Subtype.ext h.symm)
          simp [Set.indicator, hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdecomp]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hxv : x ∈ (s n) ⁻¹' {v.val}
      · rw [indicator_of_mem hxv, indicator_of_mem ((hx v).mp hxv)]
      · rw [indicator_of_notMem hxv, indicator_of_notMem (mt (hx v).mpr hxv)]
  choose g hg_meas hg_ae using hstep
  let C : Set X :=
    ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m ≥ N, ⋂ n ≥ N, {x | dist (g m x) (g n x) < 1 / (k + 1 : ℝ)}
  have hC_meas : MeasurableSet[borel X] C := by
    refine MeasurableSet.iInter (m := borel X) fun k ↦
      MeasurableSet.iUnion (m := borel X) fun N ↦
        MeasurableSet.iInter (m := borel X) fun m ↦
          MeasurableSet.iInter (m := borel X) fun _ ↦
            MeasurableSet.iInter (m := borel X) fun n ↦
              MeasurableSet.iInter (m := borel X) fun _ ↦ ?_
    exact ((hg_meas m).dist (hg_meas n)).measurable measurableSet_Iio
  have hC_iff : ∀ x, x ∈ C ↔ CauchySeq (fun n ↦ g n x) := fun x ↦ by
    rw [Metric.cauchySeq_iff]
    simp only [C, mem_iInter, mem_iUnion, mem_ofPred_eq]
    constructor
    · intro hx ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := hx k
      exact ⟨N, fun m hm n hn ↦ (hN m hm n hn).trans hk⟩
    · intro hx k
      obtain ⟨N, hN⟩ := hx (1 / (k + 1 : ℝ)) (by positivity)
      exact ⟨N, fun m hm n hn ↦ hN m hm n hn⟩
  let h : X → E := fun x ↦ limUnder atTop (fun n ↦ C.indicator (g n) x)
  have htend : ∀ x, Tendsto (fun n ↦ C.indicator (g n) x) atTop (𝓝 (h x)) := fun x ↦ by
    by_cases hx : x ∈ C
    · obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete ((hC_iff x).mp hx)
      have hy' : Tendsto (fun n ↦ C.indicator (g n) x) atTop (𝓝 y) := by
        simpa [indicator_of_mem hx] using hy
      simpa [h, hy'.limUnder_eq] using hy'
    · have h0 : Tendsto (fun n ↦ C.indicator (g n) x) atTop (𝓝 (0 : E)) := by
        simp [indicator_of_notMem hx]
      simpa [h, h0.limUnder_eq] using h0
  have hh_meas : StronglyMeasurable[borel X] h :=
    stronglyMeasurable_of_tendsto (m := borel X) atTop
      (fun n ↦ (hg_meas n).indicator hC_meas) (tendsto_pi_nhds.mpr htend)
  refine ⟨h, hh_meas, ?_⟩
  filter_upwards [hf.ae_eq_mk, ae_all_iff.mpr hg_ae] with x hfx hgx
  have htend_g : Tendsto (fun n ↦ g n x) atTop (𝓝 (f₀ x)) := (hf₀.tendsto_approx x).congr hgx
  have hxC : x ∈ C := (hC_iff x).mpr htend_g.cauchySeq
  have htend_ind : Tendsto (fun n ↦ C.indicator (g n) x) atTop (𝓝 (f₀ x)) := by
    simpa [indicator_of_mem hxC] using htend_g
  rw [hfx]
  exact tendsto_nhds_unique htend_ind (htend x)

/-- Pointwise convergence of closed-ball averages at a continuity point: if `μ` is open-positive
and locally finite on a pseudometric space with measurable open sets, `f` is `μ`-a.e. strongly
measurable into a Banach space `E`, and `f` is continuous at `x`, then
`closedBallAvg μ r f x → f x` as `r → 0⁺`. -/
theorem tendsto_closedBallAvg_of_continuousAt {X E : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]
    [IsLocallyFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : X → E} (hf : AEStronglyMeasurable f μ) {x : X} (hfx : ContinuousAt f x) :
    Tendsto (fun r ↦ closedBallAvg μ r f x) (𝓝[>] 0) (𝓝 (f x)) := by
  obtain ⟨r₀, hr₀_pos, hr₀_fin⟩ :=
    (μ.finiteAt_nhds x).exists_mem_basis Metric.nhds_basis_closedBall
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hfx (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr₀_pos (half_pos hδ_pos))] with r ⟨hr_pos, hr_lt⟩
  have hr_le_r₀ : r ≤ r₀ := hr_lt.le.trans (min_le_left _ _)
  have hr_lt_δ : r < δ := hr_lt.trans_le ((min_le_right _ _).trans (by linarith))
  have hμ_pos : 0 < μ (Metric.closedBall x r) :=
    (Metric.measure_ball_pos μ x hr_pos).trans_le (measure_mono Metric.ball_subset_closedBall)
  have hμ_lt_top : μ (Metric.closedBall x r) < ∞ :=
    (measure_mono (Metric.closedBall_subset_closedBall hr_le_r₀)).trans_lt hr₀_fin
  have hbound : ∀ y ∈ Metric.closedBall x r, ‖f y - f x‖ ≤ ε / 2 := fun y hy ↦
    (dist_eq_norm (f y) (f x) ▸ hδ ((Metric.mem_closedBall.mp hy).trans_lt hr_lt_δ)).le
  have hmem_ae : ∀ᵐ y ∂μ.restrict (Metric.closedBall x r), y ∈ Metric.closedBall x r :=
    ae_restrict_mem measurableSet_closedBall
  have hf_int : IntegrableOn f (Metric.closedBall x r) μ := by
    have : IsFiniteMeasure (μ.restrict (Metric.closedBall x r)) :=
      isFiniteMeasure_restrict.mpr hμ_lt_top.ne
    refine MemLp.integrable le_rfl (MemLp.of_bound hf.restrict (‖f x‖ + ε / 2) ?_)
    filter_upwards [hmem_ae] with y hy
    have htri : ‖f y‖ ≤ ‖f y - f x‖ + ‖f x‖ := by
      simpa [sub_add_cancel] using norm_add_le (f y - f x) (f x)
    linarith [hbound y hy]
  have hsub_int : IntegrableOn (fun y ↦ f y - f x) (Metric.closedBall x r) μ :=
    hf_int.sub (integrableOn_const hμ_lt_top.ne)
  have hdiff : closedBallAvg μ r f x - f x = ⨍ y in Metric.closedBall x r, (f y - f x) ∂μ := by
    have h1 := closedBallAvg_sub hf_int (integrableOn_const (C := f x) hμ_lt_top.ne)
    rw [closedBallAvg_const hμ_pos.ne' hμ_lt_top.ne] at h1
    exact h1.symm
  rw [dist_eq_norm, hdiff]
  have hle1 : ‖⨍ y in Metric.closedBall x r, (f y - f x) ∂μ‖ ≤
      ⨍ y in Metric.closedBall x r, ‖f y - f x‖ ∂μ :=
    norm_closedBallAvg_le μ r (fun y ↦ f y - f x) x
  have hle2 : ⨍ y in Metric.closedBall x r, ‖f y - f x‖ ∂μ ≤ ε / 2 := by
    rw [setAverage_eq, smul_eq_mul]
    have hm_pos : 0 < μ.real (Metric.closedBall x r) :=
      ENNReal.toReal_pos hμ_pos.ne' hμ_lt_top.ne
    have hint_le := integral_mono_ae hsub_int.norm (integrableOn_const (C := ε / 2) hμ_lt_top.ne)
      (hmem_ae.mono fun y hy ↦ hbound y hy)
    calc (μ.real (Metric.closedBall x r))⁻¹ * ∫ y in Metric.closedBall x r, ‖f y - f x‖ ∂μ
      _ ≤ (μ.real (Metric.closedBall x r))⁻¹ * ∫ _ in Metric.closedBall x r, (ε / 2) ∂μ :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hm_pos.le)
      _ = ε / 2 := by
          rw [setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
  exact (hle1.trans hle2).trans_lt (half_lt_self hε)

/-- Helper equating `eLpNorm` of a Borel-strongly-measurable function under `μ` and its Borel trim
`μ.trim OpensMeasurableSpace.borel_le` for `1 ≤ p < ∞`. -/
private lemma eLpNorm_trim_borel_eq {X E : Type*} [PseudoMetricSpace X] [mX : MeasurableSpace X]
    [OpensMeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) {g : X → E} (hg : StronglyMeasurable[borel X] g) :
    @eLpNorm X E _ _ (borel X) g p (μ.trim OpensMeasurableSpace.borel_le) = eLpNorm g p μ := by
  have hm : borel X ≤ mX := OpensMeasurableSpace.borel_le
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (m0 := borel X) hp0 hp' hg.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' (hg.mono hm).aestronglyMeasurable]
  congr 1
  exact lintegral_trim hm (hg.eNorm.pow_const p.toReal)

/-- Helper equating closed-ball averages of a Borel-strongly-measurable function under `μ` and its
Borel trim `μ.trim OpensMeasurableSpace.borel_le`. -/
private lemma closedBallAvg_trim_borel_eq {X E : Type*} [PseudoMetricSpace X]
    [mX : MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} {g : X → E} (hg : StronglyMeasurable[borel X] g) (r : ℝ) (x : X) :
    @closedBallAvg X E _ (borel X) _ _ (μ.trim OpensMeasurableSpace.borel_le) r g x =
      closedBallAvg μ r g x := by
  have hm : borel X ≤ mX := OpensMeasurableSpace.borel_le
  have hmeas : MeasurableSet[borel X] (Metric.closedBall x r) :=
    measurableSet_borel_of_isClosed Metric.isClosed_closedBall
  have hμeq : μ.trim hm (Metric.closedBall x r) = μ (Metric.closedBall x r) :=
    trim_measurableSet_eq hm hmeas
  rw [@closedBallAvg_apply X E _ (borel X) _ _, closedBallAvg_apply,
    @setAverage_eq X E (borel X) _ _, setAverage_eq,
    @measureReal_def X (borel X), measureReal_def, hμeq]
  congr 1
  rw [restrict_trim hm μ hmeas, integral_trim hm hg]

/-- Helper transferring `IsDoublingMetricMeasure` to the Borel trim
`μ.trim OpensMeasurableSpace.borel_le`. -/
private lemma isDoublingMetricMeasure_trim_borel {X : Type*} [PseudoMetricSpace X]
    [mX : MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsDoublingMetricMeasure μ] :
    @IsDoublingMetricMeasure X _ (borel X) (μ.trim OpensMeasurableSpace.borel_le) := by
  obtain ⟨γ, hγ⟩ := IsDoublingMetricMeasure.exists_isDoublingMetricMeasureWith (μ := μ)
  have hm : borel X ≤ mX := OpensMeasurableSpace.borel_le
  have hcb : ∀ (x : X) (s : ℝ),
      μ.trim hm (Metric.closedBall x s) = μ (Metric.closedBall x s) := fun x s ↦
    trim_measurableSet_eq hm (measurableSet_borel_of_isClosed Metric.isClosed_closedBall)
  exact @IsDoublingMetricMeasure.mk X _ (borel X) (μ.trim hm)
    ⟨γ, hγ.1, fun x {r} hr ↦ by simpa only [hcb] using hγ.2 x hr⟩

/-- Helper: every continuous function on a second-countable pseudometric space is strongly
measurable for `borel X`. -/
private lemma stronglyMeasurable_borel_of_continuous {X E : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [NormedAddCommGroup E] {φ : X → E} (hφ : Continuous φ) :
    StronglyMeasurable[borel X] φ := by
  let _ : MeasurableSpace X := borel X
  have : OpensMeasurableSpace X := ⟨le_rfl⟩
  exact hφ.stronglyMeasurable

/-- **Lebesgue differentiation theorem for closed-ball averages**: on a globally doubling,
Borel-regular metric measure space (with open sets measurable), for `1 ≤ p < ∞` and any
`MemLp f p μ` into a Banach space `E`, `closedBallAvg μ r f x → f x` as `r → 0⁺` for `μ`-almost
every `x`. -/
theorem ae_tendsto_closedBallAvg_of_memLp {X E : Type*} [PseudoMetricSpace X]
    [mX : MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsBorelRegularMetricMeasure μ] [IsDoublingMetricMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {f : X → E} (hf : MemLp f p μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r ↦ closedBallAvg μ r f x) (𝓝[>] 0) (𝓝 (f x)) := by
  have hsc : SecondCountableTopology X := IsDoublingMetricMeasure.toSecondCountableTopology μ
  obtain ⟨g, hg_meas, hfg⟩ := exists_borel_stronglyMeasurable_ae_eq hf.aestronglyMeasurable
  have hm : borel X ≤ mX := OpensMeasurableSpace.borel_le
  let μB : @Measure X (borel X) := μ.trim hm
  have hdoubB : @IsDoublingMetricMeasure X _ (borel X) μB := isDoublingMetricMeasure_trim_borel
  have hg_memLp : MemLp (m0 := borel X) g p μB := by
    rw [memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp),
      eLpNorm_trim_borel_eq hp hp' hg_meas, ← eLpNorm_congr_ae hfg]
    exact hf.eLpNorm_lt_top
  have hdiffB := @ae_tendsto_closedBallAvg_of_borelSpace X E _ hsc (borel X)
    (@BorelSpace.mk X _ (borel X) rfl) μB hdoubB _ _ _ p hp g hg_memLp
  filter_upwards [ae_of_ae_trim hm hdiffB, hfg] with x hx hfx
  rw [hfx]
  refine hx.congr fun r ↦ ?_
  rw [closedBallAvg_trim_borel_eq hg_meas r x]
  exact (congrFun (closedBallAvg_congr_ae hfg) x).symm

/-- Strong $L^p$ convergence of closed-ball averages for a bounded continuous function with bounded
support on a globally doubling metric measure space. -/
private lemma tendsto_eLpNorm_closedBallAvg_sub_of_continuous_boundedSupport {X E : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsDoublingMetricMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {h : X → E} (hh_cont : Continuous h)
    {M R : ℝ} (hR : 0 ≤ R) (x₀ : X)
    (hh_bound : ∀ x, ‖h x‖ ≤ M) (hh_supp : ∀ x, x ∉ Metric.closedBall x₀ R → h x = 0) :
    Tendsto (fun r ↦ eLpNorm (closedBallAvg μ r h - h) p μ) (𝓝[>] 0) (𝓝 0) := by
  have hsc : SecondCountableTopology X := IsDoublingMetricMeasure.toSecondCountableTopology μ
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq_pos : 0 < p.toReal := one_pos.trans_le (by simpa using ENNReal.toReal_mono hp' hp)
  have hh_meas : AEStronglyMeasurable h μ := hh_cont.aestronglyMeasurable
  let S : Set X := Metric.closedBall x₀ (R + 1)
  have hS_fin : μ S < ∞ := IsDoublingMetricMeasure.measure_closedBall_lt_top μ x₀ (by linarith)
  let bound : X → ℝ≥0∞ := S.indicator fun _ ↦ ENNReal.ofReal ((2 * M) ^ p.toReal)
  have hbound_fin : ∫⁻ x, bound x ∂μ ≠ ∞ := by
    rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS_fin.ne
  have hF_meas : ∀ r : ℝ, Measurable fun x ↦ ‖closedBallAvg μ r h x - h x‖ₑ ^ p.toReal := fun r ↦
    ((stronglyMeasurable_closedBallAvg r hh_meas).sub hh_cont.stronglyMeasurable).eNorm.pow_const
      p.toReal
  have hdom : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂μ,
      ‖closedBallAvg μ r h x - h x‖ₑ ^ p.toReal ≤ bound x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r ⟨hr_pos, hr_lt⟩
    refine .of_forall fun x ↦ ?_
    by_cases hxS : x ∈ S
    · rw [show bound x = ENNReal.ofReal ((2 * M) ^ p.toReal) by simp [bound, hxS]]
      have havg_le : ‖closedBallAvg μ r h x‖ ≤ M := by
        have hμ_pos := IsDoublingMetricMeasure.measure_closedBall_pos μ x hr_pos
        have hμ_fin := IsDoublingMetricMeasure.measure_closedBall_lt_top μ x hr_pos
        have hm_pos : 0 < μ.real (Metric.closedBall x r) := ENNReal.toReal_pos hμ_pos.ne' hμ_fin.ne
        have : IsFiniteMeasure (μ.restrict (Metric.closedBall x r)) :=
          isFiniteMeasure_restrict.mpr hμ_fin.ne
        have hnorm_int : IntegrableOn (fun y ↦ ‖h y‖) (Metric.closedBall x r) μ :=
          MemLp.integrable le_rfl (MemLp.of_bound hh_meas.norm.restrict M
            (.of_forall fun y ↦ by simpa using hh_bound y))
        calc ‖closedBallAvg μ r h x‖
          _ ≤ ⨍ y in Metric.closedBall x r, ‖h y‖ ∂μ := norm_closedBallAvg_le μ r h x
          _ ≤ (μ.real (Metric.closedBall x r))⁻¹ * ∫ _ in Metric.closedBall x r, M ∂μ := by
              rw [setAverage_eq, smul_eq_mul]
              exact mul_le_mul_of_nonneg_left
                (integral_mono_ae hnorm_int (integrableOn_const (C := M) hμ_fin.ne)
                  (.of_forall hh_bound))
                (inv_nonneg.mpr hm_pos.le)
          _ = M := by
              rw [setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
      have hsub_le : ‖closedBallAvg μ r h x - h x‖ ≤ 2 * M := by
        linarith [norm_sub_le (closedBallAvg μ r h x) (h x), hh_bound x]
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hsub_le hq_pos.le)
    · have hhx : h x = 0 :=
        hh_supp x fun hxR ↦ hxS (Metric.closedBall_subset_closedBall (by linarith) hxR)
      have havg0 : closedBallAvg μ r h x = 0 := by
        have hcongr : closedBallAvg μ r h x = closedBallAvg μ r (0 : X → E) x := by
          refine closedBallAvg_congr_on_closedBall
            (.of_forall fun y hy ↦ hh_supp y fun hyR ↦ hxS ?_)
          rw [Metric.mem_closedBall] at hy hyR ⊢
          have := dist_triangle x y x₀
          rw [dist_comm x y] at this
          linarith
        rw [hcongr, closedBallAvg_zero]
      simp [bound, hxS, hhx, havg0, ENNReal.zero_rpow_of_pos hq_pos]
  have hpt_lim : ∀ᵐ x ∂μ,
      Tendsto (fun r ↦ ‖closedBallAvg μ r h x - h x‖ₑ ^ p.toReal) (𝓝[>] 0) (𝓝 0) := by
    refine .of_forall fun x ↦ ?_
    have ht1 := tendsto_closedBallAvg_of_continuousAt hh_meas (hh_cont.continuousAt (x := x))
    have hsub : Tendsto (fun r ↦ closedBallAvg μ r h x - h x) (𝓝[>] 0) (𝓝 (0 : E)) := by
      have := ht1.sub (tendsto_const_nhds (x := h x))
      rwa [sub_self] at this
    have ht2 : Tendsto (fun r ↦ ‖closedBallAvg μ r h x - h x‖ₑ) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, eNorm_zero] using (continuous_eNorm.tendsto (0 : E)).comp hsub
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hq_pos] using
      ((ENNReal.continuous_rpow_const (y := p.toReal)).tendsto 0).comp ht2
  have hlint_lim :
      Tendsto (fun r ↦ ∫⁻ x, ‖closedBallAvg μ r h x - h x‖ₑ ^ p.toReal ∂μ) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_lintegral_filter_of_dominated_convergence bound
      (Eventually.of_forall hF_meas) hdom hbound_fin hpt_lim
  have hroot_lim := ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp hlint_lim
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at hroot_lim
  refine hroot_lim.congr fun r ↦ ?_
  dsimp only [Function.comp_apply]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp'
    ((aestronglyMeasurable_closedBallAvg r hh_meas).sub hh_meas)]
  rfl

/-- Approximation of any `MemLp f p μ` function (`1 ≤ p < ∞`) on a globally doubling Borel-regular
metric measure space by a bounded continuous function with bounded support. -/
private lemma exists_continuous_boundedSupport_eLpNorm_sub_le {X E : Type*} [PseudoMetricSpace X]
    [mX : MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsBorelRegularMetricMeasure μ] [IsDoublingMetricMeasure μ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (x₀ : X) {f : X → E} (hf : MemLp f p μ) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ (h : X → E) (M R : ℝ), Continuous h ∧ 0 ≤ M ∧ 0 ≤ R ∧ (∀ x, ‖h x‖ ≤ M) ∧
      (∀ x, x ∉ Metric.closedBall x₀ R → h x = 0) ∧ MemLp h p μ ∧
      eLpNorm (f - h) p μ ≤ δ := by
  have hsc : SecondCountableTopology X := IsDoublingMetricMeasure.toSecondCountableTopology μ
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq_pos : 0 < p.toReal := one_pos.trans_le (by simpa using ENNReal.toReal_mono hp' hp)
  obtain ⟨g, hg_meas, hfg⟩ := exists_borel_stronglyMeasurable_ae_eq hf.aestronglyMeasurable
  have hm : borel X ≤ mX := OpensMeasurableSpace.borel_le
  let μB : @Measure X (borel X) := μ.trim hm
  have hlocB : @IsLocallyFiniteMeasure X (borel X) _ μB :=
    ⟨fun x ↦ ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, by
      rw [trim_measurableSet_eq hm (measurableSet_borel_of_isClosed Metric.isClosed_closedBall)]
      exact IsDoublingMetricMeasure.measure_closedBall_lt_top μ x zero_lt_one⟩⟩
  have hg_memLp : MemLp (m0 := borel X) g p μB := by
    rw [memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp),
      eLpNorm_trim_borel_eq hp hp' hg_meas, ← eLpNorm_congr_ae hfg]
    exact hf.eLpNorm_lt_top
  obtain ⟨φ, hφ_dist, hφ_memB⟩ :=
    @exists_boundedContinuous_eLpNorm_sub_le_of_borelSpace X E _ hsc (borel X)
      (@BorelSpace.mk X _ (borel X) rfl) μB hlocB _ _ p hp' g hg_memLp (δ / 2)
      (ENNReal.half_pos hδ).ne'
  have hφ_borel : StronglyMeasurable[borel X] (φ : X → E) :=
    stronglyMeasurable_borel_of_continuous φ.continuous
  have hφ_mem : MemLp (φ : X → E) p μ := by
    rw [memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp),
      ← eLpNorm_trim_borel_eq hp hp' hφ_borel]
    exact hφ_memB.eLpNorm_lt_top
  have hfgφ : eLpNorm (f - (φ : X → E)) p μ ≤ δ / 2 := by
    rw [eLpNorm_congr_ae (hfg.sub (EventuallyEq.refl _ _)),
      ← eLpNorm_trim_borel_eq hp hp' (hg_meas.sub hφ_borel)]
    exact hφ_dist
  let χ : ℕ → X → ℝ := fun n x ↦ max 0 (min 1 ((n : ℝ) + 1 - dist x x₀))
  have hχ_cont : ∀ n, Continuous (χ n) := fun n ↦
    continuous_const.max (continuous_const.min (continuous_const.sub (continuous_dist.comp
      (continuous_id.prodMk continuous_const))))
  let hseq : ℕ → X → E := fun n x ↦ χ n x • φ x
  have hseq_cont : ∀ n, Continuous (hseq n) := fun n ↦ (hχ_cont n).smul φ.continuous
  have hdiff_le : ∀ n x, ‖φ x - hseq n x‖ₑ ^ p.toReal ≤ ‖φ x‖ₑ ^ p.toReal := fun n x ↦ by
    refine ENNReal.rpow_le_rpow ?_ hq_pos.le
    rw [show φ x - hseq n x = (1 - χ n x) • φ x by simp [hseq, sub_smul], eNorm_smul]
    have hcoeff : ‖1 - χ n x‖ₑ ≤ 1 := by
      have h0 : 0 ≤ χ n x := le_max_left _ _
      have h1 : χ n x ≤ 1 := max_le zero_le_one (min_le_left _ _)
      rw [← ofReal_norm, Real.norm_of_nonneg (by linarith), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    simpa using mul_le_mul_left hcoeff ‖φ x‖ₑ
  have hdiff_pt : ∀ x, Tendsto (fun n ↦ ‖φ x - hseq n x‖ₑ ^ p.toReal) atTop (𝓝 0) := fun x ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (dist x x₀)
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
    have hge : 1 ≤ (n : ℝ) + 1 - dist x x₀ := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    simp [hseq, χ, min_eq_left hge, ENNReal.zero_rpow_of_pos hq_pos]
  have hφ_int_fin : ∫⁻ x, ‖φ x‖ₑ ^ p.toReal ∂μ ≠ ∞ := by
    have hlt := hφ_mem.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hφ_mem.aestronglyMeasurable] at hlt
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hlt
    exact lt_irrefl _ hlt
  have hlint_lim : Tendsto (fun n ↦ ∫⁻ x, ‖φ x - hseq n x‖ₑ ^ p.toReal ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_lintegral_of_dominated_convergence (fun x ↦ ‖φ x‖ₑ ^ p.toReal)
      (fun n ↦ (φ.continuous.sub (hseq_cont n)).stronglyMeasurable.eNorm.pow_const p.toReal)
      (fun n ↦ .of_forall (hdiff_le n)) hφ_int_fin (.of_forall hdiff_pt)
  have heLp_lim : Tendsto (fun n ↦ eLpNorm ((φ : X → E) - hseq n) p μ) atTop (𝓝 0) := by
    have hroot := ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp hlint_lim
    rw [ENNReal.zero_rpow_of_pos (by positivity)] at hroot
    refine hroot.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp'
      (φ.continuous.aestronglyMeasurable.sub (hseq_cont n).aestronglyMeasurable)]
    rfl
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.mp heLp_lim (δ / 2) (ENNReal.half_pos hδ)).exists
  have hmem_hn : MemLp (hseq n) p μ :=
    hφ_mem.of_le (hseq_cont n).aestronglyMeasurable (.of_forall fun x ↦ by
      rw [norm_smul, Real.norm_of_nonneg (le_max_left _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (max_le zero_le_one (min_le_left _ _)))
  refine ⟨hseq n, ‖φ‖, (n : ℝ) + 1, hseq_cont n, norm_nonneg _, by positivity, fun x ↦ ?_,
    fun x hx ↦ ?_, hmem_hn, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (le_max_left _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (max_le zero_le_one (min_le_left _ _))).trans
      (φ.norm_coe_le_norm x)
  · have hgt : (n : ℝ) + 1 < dist x x₀ := by simpa [Metric.mem_closedBall] using hx
    have hχ0 : χ n x = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    simp [hseq, hχ0]
  · rw [show f - hseq n = (f - (φ : X → E)) + ((φ : X → E) - hseq n) by ext x; simp]
    calc eLpNorm ((f - (φ : X → E)) + ((φ : X → E) - hseq n)) p μ
      _ ≤ eLpNorm (f - (φ : X → E)) p μ + eLpNorm ((φ : X → E) - hseq n) p μ := eLpNorm_add_le hp
      _ ≤ δ / 2 + δ / 2 := add_le_add hfgφ hn
      _ = δ := ENNReal.add_halves δ

/-- **Strong $L^p$ approximation by closed-ball averages**: on a globally doubling, Borel-regular
metric measure space (with open sets measurable), for `1 ≤ p < ∞` and any `MemLp f p μ` into a
Banach space `E`, `eLpNorm (closedBallAvg μ r f - f) p μ → 0` as `r → 0⁺`. -/
theorem tendsto_eLpNorm_closedBallAvg_sub {X E : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsBorelRegularMetricMeasure μ]
    [IsDoublingMetricMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {f : X → E} (hf : MemLp f p μ) :
    Tendsto (fun r ↦ eLpNorm (closedBallAvg μ r f - f) p μ) (𝓝[>] 0) (𝓝 0) := by
  rcases isEmpty_or_nonempty X with _ | hne
  · have hzero : ∀ r : ℝ, eLpNorm (closedBallAvg μ r f - f) p μ = 0 := fun r ↦ by
      rw [show closedBallAvg μ r f - f = 0 from funext fun x ↦ isEmptyElim x, eLpNorm_zero]
    simp_rw [hzero]
    exact tendsto_const_nhds
  obtain ⟨x₀⟩ := hne
  obtain ⟨γ, hγ⟩ := IsDoublingMetricMeasure.exists_isDoublingMetricMeasureWith (μ := μ)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  let C : ℝ≥0∞ := ENNReal.ofReal (γ ^ (1 / p.toReal)) + 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one le_add_self
  have hC_ne_top : C ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩
  let δ : ℝ≥0∞ := (ε / 2) / C
  have hδ_pos : 0 < δ := ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' hC_ne_top
  obtain ⟨h, M, R, hh_cont, -, hR, hh_bound, hh_supp, hh_mem, hfh⟩ :=
    exists_continuous_boundedSupport_eLpNorm_sub_le hp hp' x₀ hf hδ_pos.ne'
  have hev_h := ENNReal.tendsto_nhds_zero.mp
    (tendsto_eLpNorm_closedBallAvg_sub_of_continuous_boundedSupport (μ := μ) hp hp' hh_cont hR
      x₀ hh_bound hh_supp)
    (ε / 2) (ENNReal.half_pos hε.ne')
  filter_upwards [self_mem_nhdsWithin, hev_h] with r hr hr_h
  have hlin : closedBallAvg μ r f - closedBallAvg μ r h = closedBallAvg μ r (f - h) := by
    ext x
    have hfin : μ (Metric.closedBall x r) < ∞ :=
      IsDoublingMetricMeasure.measure_closedBall_lt_top μ x hr
    have : IsFiniteMeasure (μ.restrict (Metric.closedBall x r)) :=
      isFiniteMeasure_restrict.mpr hfin.ne
    have hf_int : IntegrableOn f (Metric.closedBall x r) μ :=
      (hf.restrict (Metric.closedBall x r)).integrable hp
    have hh_int : IntegrableOn h (Metric.closedBall x r) μ :=
      (hh_mem.restrict (Metric.closedBall x r)).integrable hp
    exact (closedBallAvg_sub hf_int hh_int).symm
  have hdecomp : closedBallAvg μ r f - f =
      closedBallAvg μ r (f - h) + ((closedBallAvg μ r h - h) + (h - f)) := by
    ext x
    have h1 := congrFun hlin x
    dsimp only [Pi.sub_apply, Pi.add_apply] at h1 ⊢
    rw [← h1, sub_add_sub_cancel, sub_add_sub_cancel]
  have hsym : eLpNorm (h - f) p μ = eLpNorm (f - h) p μ := by rw [← eLpNorm_neg, neg_sub]
  have havg_bound : eLpNorm (closedBallAvg μ r (f - h)) p μ ≤
      ENNReal.ofReal (γ ^ (1 / p.toReal)) * eLpNorm (f - h) p μ :=
    eLpNorm_closedBallAvg_le hγ hp hp' hr (hf.sub hh_mem)
  have hCδ : C * δ = ε / 2 := ENNReal.mul_div_cancel hC_pos.ne' hC_ne_top
  have htri1 : eLpNorm (closedBallAvg μ r f - f) p μ ≤
      eLpNorm (closedBallAvg μ r (f - h)) p μ +
        eLpNorm ((closedBallAvg μ r h - h) + (h - f)) p μ := by
    rw [hdecomp]
    exact eLpNorm_add_le hp
  have htri2 : eLpNorm ((closedBallAvg μ r h - h) + (h - f)) p μ ≤
      eLpNorm (closedBallAvg μ r h - h) p μ + eLpNorm (f - h) p μ := by
    rw [← hsym]
    exact eLpNorm_add_le hp
  calc eLpNorm (closedBallAvg μ r f - f) p μ
    _ ≤ ENNReal.ofReal (γ ^ (1 / p.toReal)) * eLpNorm (f - h) p μ +
          (eLpNorm (closedBallAvg μ r h - h) p μ + eLpNorm (f - h) p μ) :=
        htri1.trans (add_le_add havg_bound htri2)
    _ = C * eLpNorm (f - h) p μ + eLpNorm (closedBallAvg μ r h - h) p μ := by
        simp only [C, add_mul, one_mul]
        rw [add_comm (eLpNorm (closedBallAvg μ r h - h) p μ) (eLpNorm (f - h) p μ), ← add_assoc]
    _ ≤ C * δ + ε / 2 := add_le_add (mul_le_mul' le_rfl hfh) hr_h
    _ = ε / 2 + ε / 2 := by rw [hCδ]
    _ = ε := ENNReal.add_halves ε

end DifferentiationAndApproximation

/-! ### Null Spheres and Symmetric-Difference Continuity -/

section NullSpheres

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Continuity of `y ↦ μ (Metric.closedBall y r)` at `x` from symmetric-difference continuity
`μ (Metric.closedBall x r ∆ Metric.closedBall y r) → 0`. -/
theorem tendsto_measure_closedBall_of_tendsto_symmDiff {μ : Measure X} {x : X} {r : ℝ}
    (h : Tendsto (fun y ↦ μ (Metric.closedBall x r ∆ Metric.closedBall y r)) (𝓝 x) (𝓝 0))
    (hfin : μ (Metric.closedBall x r) < ∞) :
    Tendsto (fun y ↦ μ (Metric.closedBall y r)) (𝓝 x) (𝓝 (μ (Metric.closedBall x r))) := by
  have hlower : ∀ y : X,
      μ (Metric.closedBall x r) - μ (Metric.closedBall x r ∆ Metric.closedBall y r) ≤
        μ (Metric.closedBall y r) := fun y ↦ by
    refine tsub_le_iff_right.mpr ?_
    calc μ (Metric.closedBall x r)
      _ ≤ μ (Metric.closedBall y r ∪ (Metric.closedBall x r ∆ Metric.closedBall y r)) :=
          measure_mono fun z hz ↦ by
            by_cases hzy : z ∈ Metric.closedBall y r
            · exact Or.inl hzy
            · exact Or.inr (Or.inl ⟨hz, hzy⟩)
      _ ≤ μ (Metric.closedBall y r) + μ (Metric.closedBall x r ∆ Metric.closedBall y r) :=
          measure_union_le _ _
  have hupper : ∀ y : X,
      μ (Metric.closedBall y r) ≤
        μ (Metric.closedBall x r) + μ (Metric.closedBall x r ∆ Metric.closedBall y r) := fun y ↦ by
    calc μ (Metric.closedBall y r)
      _ ≤ μ (Metric.closedBall x r ∪ (Metric.closedBall x r ∆ Metric.closedBall y r)) :=
          measure_mono fun z hz ↦ by
            by_cases hzx : z ∈ Metric.closedBall x r
            · exact Or.inl hzx
            · exact Or.inr (Or.inr ⟨hz, hzx⟩)
      _ ≤ μ (Metric.closedBall x r) + μ (Metric.closedBall x r ∆ Metric.closedBall y r) :=
          measure_union_le _ _
  have hlim_sub :
      Tendsto (fun y ↦ μ (Metric.closedBall x r) -
        μ (Metric.closedBall x r ∆ Metric.closedBall y r)) (𝓝 x)
        (𝓝 (μ (Metric.closedBall x r))) := by
    simpa using ENNReal.Tendsto.sub (a := μ (Metric.closedBall x r)) (b := 0)
      tendsto_const_nhds h (Or.inl hfin.ne)
  have hlim_add :
      Tendsto (fun y ↦ μ (Metric.closedBall x r) +
        μ (Metric.closedBall x r ∆ Metric.closedBall y r)) (𝓝 x)
        (𝓝 (μ (Metric.closedBall x r))) := by
    simpa using tendsto_const_nhds.add h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_sub hlim_add hlower hupper

/-- Real-valued continuity of `y ↦ μ.real (Metric.closedBall y r)` at `x` from symmetric-difference
continuity `μ (Metric.closedBall x r ∆ Metric.closedBall y r) → 0`. -/
theorem tendsto_measureReal_closedBall_of_tendsto_symmDiff {μ : Measure X} {x : X} {r : ℝ}
    (h : Tendsto (fun y ↦ μ (Metric.closedBall x r ∆ Metric.closedBall y r)) (𝓝 x) (𝓝 0))
    (hfin : μ (Metric.closedBall x r) < ∞) :
    Tendsto (fun y ↦ μ.real (Metric.closedBall y r)) (𝓝 x) (𝓝 (μ.real (Metric.closedBall x r))) :=
  (ENNReal.tendsto_toReal hfin.ne).comp (tendsto_measure_closedBall_of_tendsto_symmDiff h hfin)

variable [OpensMeasurableSpace X]

/-- If the sphere `Metric.sphere x r` has zero `μ`-measure and
`μ (Metric.closedBall x (r + 1)) < ∞`, then `μ (Metric.closedBall x r ∆ Metric.closedBall y r) → 0`
as `y → x`. -/
theorem tendsto_measure_symmDiff_closedBall_of_measure_sphere_eq_zero {μ : Measure X} {x : X}
    {r : ℝ} (hsphere : μ (Metric.sphere x r) = 0)
    (hfin : μ (Metric.closedBall x (r + 1)) < ∞) :
    Tendsto (fun y ↦ μ (Metric.closedBall x r ∆ Metric.closedBall y r)) (𝓝 x) (𝓝 0) := by
  let A : ℕ → Set X := fun n ↦
    Metric.closedBall x (r + 1 / (n + 1 : ℝ)) \ Metric.ball x (r - 1 / (n + 1 : ℝ))
  have hA_anti : Antitone A := fun m n hmn ↦ by
    have hinv : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (m + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact sdiff_subset_sdiff (Metric.closedBall_subset_closedBall (by linarith))
      (Metric.ball_subset_ball (by linarith))
  have hA0_fin : μ (A 0) ≠ ∞ :=
    ((measure_mono sdiff_subset).trans_lt (by simpa [A] using hfin)).ne
  have hA_iInter : (⋂ n : ℕ, A n) = Metric.sphere x r := by
    ext z
    simp only [A, mem_iInter, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, not_lt,
      Metric.mem_sphere]
    refine ⟨fun hz ↦ le_antisymm ?_ ?_, fun hz n ↦ ?_⟩
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact (hz n).1.trans (by linarith)
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      linarith [(hz n).2]
    · have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      exact ⟨by linarith, by linarith⟩
  have hlim_A : Tendsto (fun n ↦ μ (A n)) atTop (𝓝 0) := by
    rw [← hsphere, ← hA_iInter]
    exact tendsto_measure_iInter_atTop
      (fun n ↦ (measurableSet_closedBall.diff measurableSet_ball).nullMeasurableSet)
      hA_anti ⟨0, hA0_fin⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.mp hlim_A ε hε).exists
  have hδ_pos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
  filter_upwards [Metric.ball_mem_nhds x hδ_pos] with y hy
  have hyx : dist y x < 1 / (n + 1 : ℝ) := Metric.mem_ball.mp hy
  have hsub : Metric.closedBall x r ∆ Metric.closedBall y r ⊆ A n := by
    rintro z (⟨hzx, hzy⟩ | ⟨hzy, hzx⟩)
    · refine ⟨Metric.closedBall_subset_closedBall (by linarith) hzx, fun hzb ↦ hzy ?_⟩
      rw [Metric.mem_ball] at hzb
      rw [Metric.mem_closedBall]
      have := dist_triangle z x y
      rw [dist_comm x y] at this
      linarith
    · refine ⟨?_, fun hzb ↦ hzx (Metric.ball_subset_closedBall (Metric.ball_subset_ball
        (by linarith) hzb))⟩
      rw [Metric.mem_closedBall] at hzy ⊢
      exact (dist_triangle z y x).trans (by linarith)
  exact (measure_mono hsub).trans hn

/-- If `s ↦ μ (Metric.closedBall x s)` is continuous on `(0, ∞)` and finite for every `s > 0`,
then every metric sphere `Metric.sphere x r` (`r > 0`) has zero `μ`-measure. -/
theorem measure_sphere_eq_zero_of_continuousOn_closedBall_measure {μ : Measure X} {x : X}
    (hcont : ContinuousOn (fun s ↦ μ (Metric.closedBall x s)) (Set.Ioi 0))
    (hfin : ∀ s > 0, μ (Metric.closedBall x s) < ∞) :
    ∀ r > 0, μ (Metric.sphere x r) = 0 := by
  intro r hr
  let s : ℕ → ℝ := fun n ↦ r * (1 - 1 / (n + 2 : ℝ))
  have hs_pos : ∀ n, 0 < s n := fun n ↦
    mul_pos hr (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith)))
  have hs_lt : ∀ n, s n < r := fun n ↦ by
    have : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
    nlinarith
  have hs_mono : Monotone s := fun m n hmn ↦
    mul_le_mul_of_nonneg_left (sub_le_sub_left
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)) 1)
      hr.le
  have hs_lim : Tendsto s atTop (𝓝 r) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).congr fun n ↦ by
          dsimp only [Function.comp_apply]
          push_cast; ring
    have h1 : Tendsto (fun n : ℕ ↦ r * (1 - 1 / (n + 2 : ℝ))) atTop (𝓝 (r * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub h0)
    simpa [s] using h1
  have hball_eq : Metric.ball x r = ⋃ n : ℕ, Metric.closedBall x (s n) := by
    ext z
    simp only [Metric.mem_ball, mem_iUnion, Metric.mem_closedBall]
    refine ⟨fun hz ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans_lt (hs_lt n)⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hz) hr)
    refine ⟨n, ?_⟩
    have h2 : 1 / (n + 2 : ℝ) < (r - dist z x) / r :=
      (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hn
    have h3 : r * (1 / (n + 2 : ℝ)) < r - dist z x := (lt_div_iff₀' hr).mp h2
    dsimp only [s]; linarith
  have hlim1 : Tendsto (fun n ↦ μ (Metric.closedBall x (s n))) atTop (𝓝 (μ (Metric.ball x r))) := by
    rw [hball_eq]
    exact tendsto_measure_iUnion_atTop fun _ _ hmn ↦
      Metric.closedBall_subset_closedBall (hs_mono hmn)
  have hlim2 :
      Tendsto (fun n ↦ μ (Metric.closedBall x (s n))) atTop (𝓝 (μ (Metric.closedBall x r))) :=
    (hcont r hr).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_lim (.of_forall hs_pos))
  rw [← Metric.closedBall_sdiff_ball,
    measure_sdiff Metric.ball_subset_closedBall measurableSet_ball.nullMeasurableSet
      ((measure_mono Metric.ball_subset_closedBall).trans_lt (hfin r hr)).ne,
    tendsto_nhds_unique hlim1 hlim2, tsub_self]

/-- Corollary: if `s ↦ μ (Metric.closedBall x s)` is continuous on `(0, ∞)` and finite for every
`s > 0`, then `μ (Metric.closedBall x r ∆ Metric.closedBall y r) → 0` as `y → x` for every
`r > 0`. -/
theorem tendsto_measure_symmDiff_closedBall_of_continuousOn {μ : Measure X} {x : X}
    (hcont : ContinuousOn (fun s ↦ μ (Metric.closedBall x s)) (Set.Ioi 0))
    (hfin : ∀ s > 0, μ (Metric.closedBall x s) < ∞) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun y ↦ μ (Metric.closedBall x r ∆ Metric.closedBall y r)) (𝓝 x) (𝓝 0) :=
  tendsto_measure_symmDiff_closedBall_of_measure_sphere_eq_zero
    (measure_sphere_eq_zero_of_continuousOn_closedBall_measure hcont hfin r hr)
    (hfin (r + 1) (by linarith))

end NullSpheres

/-! ### Separability and Infinite-Dimensionality of `Lp ℝ p μ` -/

section LpStructure

/-- Helper exhausting a finite-measure open set `U` by finite unions of elements from a countable
topological basis `ℬ`. -/
private lemma exists_finUnion_basis_sdiff_lt {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {ℬ : Set (Set X)} (hℬ_count : ℬ.Countable)
    (hℬ_basis : IsTopologicalBasis ℬ) {U : Set X} (hU_open : IsOpen U) (hU_fin : μ U < ∞)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ F : Finset ℬ, (⋃ b ∈ F, (b : Set X)) ⊆ U ∧ μ (U \ ⋃ b ∈ F, (b : Set X)) < η := by
  classical
  have : Countable ℬ := hℬ_count.to_subtype
  let ℬU : Set ℬ := {b | (b : Set X) ⊆ U}
  have hU_union : U = ⋃ b ∈ ℬU, (b : Set X) := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ by rcases mem_iUnion₂.mp hx with ⟨b, hb, hxb⟩; exact hb hxb⟩
    obtain ⟨W, hW_mem, hxW, hWU⟩ := hℬ_basis.exists_subset_of_mem_open hx hU_open
    exact mem_biUnion (show (⟨W, hW_mem⟩ : ℬ) ∈ ℬU from hWU) hxW
  rcases ℬU.eq_empty_or_nonempty with hℬU_empty | ⟨b₀, hb₀⟩
  · have hU_empty : U = ∅ := by simpa [hℬU_empty] using hU_union
    exact ⟨∅, by simp [hU_empty], by simpa [hU_empty] using hη⟩
  · obtain ⟨e, he⟩ := (Set.to_countable ℬU).exists_eq_range ⟨b₀, hb₀⟩
    let Fseq : ℕ → Finset ℬ := fun n ↦ (Finset.range (n + 1)).image e
    let Vseq : ℕ → Set X := fun n ↦ ⋃ b ∈ Fseq n, (b : Set X)
    have hVseq_sub : ∀ n, Vseq n ⊆ U := fun n ↦
      iUnion₂_subset fun b hb ↦ by
        rcases Finset.mem_image.mp hb with ⟨k, _, rfl⟩
        have hk : e k ∈ ℬU := by rw [he]; exact mem_range_self k
        exact hk
    have hVseq_mono : Monotone Vseq := fun m n hmn ↦
      biUnion_subset_biUnion_left (Finset.image_subset_image (Finset.range_mono
        (Nat.add_le_add_right hmn 1)))
    have hVseq_iUnion : (⋃ n : ℕ, Vseq n) = U := by
      refine subset_antisymm (iUnion_subset hVseq_sub) ?_
      rw [hU_union]
      refine iUnion₂_subset fun b hb ↦ ?_
      rw [he] at hb
      rcases hb with ⟨k, rfl⟩
      exact subset_iUnion_of_subset k (subset_biUnion_of_mem
        (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩))
    have hiInter_empty : (⋂ n : ℕ, U \ Vseq n) = ∅ := by
      ext x
      simp only [mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false, not_forall, not_and,
        Classical.not_not]
      by_cases hxU : x ∈ U
      · rw [← hVseq_iUnion] at hxU
        obtain ⟨n, hn⟩ := mem_iUnion.mp hxU
        exact ⟨n, fun _ ↦ hn⟩
      · exact ⟨0, fun h ↦ absurd h hxU⟩
    have hlim_diff : Tendsto (fun n ↦ μ (U \ Vseq n)) atTop (𝓝 0) := by
      have h0 : μ (U \ Vseq 0) ≠ ∞ := ((measure_mono sdiff_subset).trans_lt hU_fin).ne
      have hmeas_diff : ∀ n, MeasurableSet (U \ Vseq n) := fun n ↦
        hU_open.measurableSet.diff
          (isOpen_biUnion fun b _ ↦ hℬ_basis.isOpen b.property).measurableSet
      have ht := tendsto_measure_iInter_atTop (μ := μ)
        (fun n ↦ (hmeas_diff n).nullMeasurableSet)
        (fun _ _ hmn ↦ sdiff_subset_sdiff Subset.rfl (hVseq_mono hmn)) ⟨0, h0⟩
      rw [hiInter_empty, measure_empty] at ht
      exact ht
    obtain ⟨n, hn⟩ := ((tendsto_order.mp hlim_diff).2 η hη).exists
    exact ⟨Fseq n, hVseq_sub n, hn⟩

/-- Distance in `Lp ℝ p μ` between two constant indicators with the same value `c` equals
`|c| * (μ (s ∆ t)).toReal ^ (1 / p.toReal)`. -/
private lemma dist_indicatorConstLp_eq_mul_symmDiff {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp' : p ≠ ∞) {s t : Set X}
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (ht : MeasurableSet t) (hμt : μ t ≠ ∞) (c : ℝ) :
    dist (indicatorConstLp p hs hμs c) (indicatorConstLp p ht hμt c) =
      |c| * (μ (s ∆ t)).toReal ^ (1 / p.toReal) := by
  have hnorm_ae : ∀ᵐ x ∂μ,
      ‖((indicatorConstLp p hs hμs c : Lp ℝ p μ) x -
          (indicatorConstLp p ht hμt c : Lp ℝ p μ) x : ℝ)‖ₑ =
        ‖((s ∆ t).indicator (fun _ ↦ c) x : ℝ)‖ₑ := by
    filter_upwards [indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs) (c := c),
      indicatorConstLp_coeFn (p := p) (hs := ht) (hμs := hμt) (c := c)] with x hwx hvx
    rw [hwx, hvx]
    by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t <;> simp [Set.symmDiff_def, hxs, hxt]
  have hmeas_lhs : AEStronglyMeasurable
      (⇑(indicatorConstLp p hs hμs c) - ⇑(indicatorConstLp p ht hμt c)) μ :=
    (Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)
  have hmeas_rhs : AEStronglyMeasurable ((s ∆ t).indicator fun _ ↦ c) μ :=
    aestronglyMeasurable_const.indicator (hs.symmDiff ht)
  rw [Lp.dist_def, eLpNorm_congr_eNorm_ae hmeas_lhs hmeas_rhs hnorm_ae,
    eLpNorm_indicator_const (hs.symmDiff ht).nullMeasurableSet hp0 hp',
    ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs, ← ENNReal.toReal_rpow]

/-- On a second-countable pseudometric space with measurable open sets and a Borel-regular metric
measure `μ`, the Banach space `Lp ℝ p μ` is separable for every `1 ≤ p < ∞`. -/
theorem separableSpace_lp_of_isBorelRegular_of_secondCountable {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [mX : MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsBorelRegularMetricMeasure μ] {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp' : p ≠ ∞) :
    SeparableSpace (Lp ℝ p μ) := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  have hq_pos : 0 < p.toReal := one_pos.trans_le (by simpa using ENNReal.toReal_mono hp' hp.out)
  have hm : borel X ≤ mX := OpensMeasurableSpace.borel_le
  let μB : @Measure X (borel X) := μ.trim hm
  have hlocB : @IsLocallyFiniteMeasure X (borel X) _ μB :=
    ⟨fun x ↦ ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, by
      rw [trim_measurableSet_eq hm (measurableSet_borel_of_isOpen Metric.isOpen_ball)]
      exact IsBorelRegularMetricMeasure.measure_ball_lt_top μ x zero_lt_one⟩⟩
  obtain ⟨ℬ, hℬ_count, -, hℬ_basis⟩ := TopologicalSpace.exists_countable_basis X
  have : Countable ℬ := hℬ_count.to_subtype
  let 𝒰 : Set (Set X) := {V | (∃ F : Finset ℬ, V = ⋃ b ∈ F, (b : Set X)) ∧ μ V < ∞}
  have h𝒰_open : ∀ V ∈ 𝒰, IsOpen V := fun V ⟨⟨F, hF⟩, _⟩ ↦ by
    rw [hF]; exact isOpen_biUnion fun b _ ↦ hℬ_basis.isOpen b.property
  have h𝒰_count : 𝒰.Countable := by
    refine (Set.countable_range (fun F : Finset ℬ ↦ ⋃ b ∈ F, (b : Set X))).mono ?_
    rintro V ⟨⟨F, hF⟩, -⟩
    exact ⟨F, hF.symm⟩
  have : Countable 𝒰 := h𝒰_count.to_subtype
  let atom : 𝒰 × ℚ → Lp ℝ p μ := fun t ↦
    indicatorConstLp p (h𝒰_open t.1.val t.1.property).measurableSet t.1.property.2.ne (t.2 : ℝ)
  let eval : List (𝒰 × ℚ) → Lp ℝ p μ := fun l ↦ (l.map atom).sum
  let 𝒮 : Set (Lp ℝ p μ) := Set.range eval
  have h𝒮_add : ∀ {u v : Lp ℝ p μ}, u ∈ 𝒮 → v ∈ 𝒮 → u + v ∈ 𝒮 := by
    rintro _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩; exact ⟨l₁ ++ l₂, by simp [eval]⟩
  have hind_mem : ∀ {s : Set X} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (c : ℝ),
      indicatorConstLp p hs hμs c ∈ closure 𝒮 := by
    intro s hs hμs c
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hpos_rpow : 0 < (μ.real s + 1) ^ (1 / p.toReal) := by
      have : 0 < μ.real s + 1 := by linarith [measureReal_nonneg (μ := μ) (s := s)]
      positivity
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show c - ε / (2 * (μ.real s + 1) ^ (1 / p.toReal)) <
      c + ε / (2 * (μ.real s + 1) ^ (1 / p.toReal)) by
        linarith [div_pos hε (mul_pos two_pos hpos_rpow)])
    have hcq : |c - (q : ℝ)| < ε / (2 * (μ.real s + 1) ^ (1 / p.toReal)) :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    obtain ⟨B, hB_meas, -, -, hBs⟩ :=
      IsBorelRegularMetricMeasure.exists_borel_ae_eq_of_measure_ne_top μ hs hμs
    have hμB_ne_top : μB B ≠ ∞ := by rwa [trim_measurableSet_eq hm hB_meas, measure_congr hBs]
    have hq1 : (0 : ℝ) < |(q : ℝ)| + 1 := by linarith [abs_nonneg (q : ℝ)]
    let η_real : ℝ := (ε / (2 * (|(q : ℝ)| + 1))) ^ p.toReal / 2
    have hη_pos : 0 < η_real := by positivity
    obtain ⟨U, hBU, hU_open, hU_finB, hUB_lt⟩ :=
      @exists_isOpen_sdiff_lt_of_borelSpace X _ ‹SecondCountableTopology X› (borel X)
        (@BorelSpace.mk X _ (borel X) rfl) μB hlocB B hB_meas hμB_ne_top (ENNReal.ofReal η_real)
        (ENNReal.ofReal_pos.mpr hη_pos).ne'
    have hU_fin : μ U < ∞ := by
      rwa [trim_measurableSet_eq hm (measurableSet_borel_of_isOpen hU_open)] at hU_finB
    have hUB_lt_μ : μ (U \ B) < ENNReal.ofReal η_real := by
      rwa [trim_measurableSet_eq hm (MeasurableSet.diff (m := borel X)
        (measurableSet_borel_of_isOpen hU_open) hB_meas)] at hUB_lt
    obtain ⟨F, hFU, hUV_lt⟩ := exists_finUnion_basis_sdiff_lt hℬ_count hℬ_basis hU_open hU_fin
      (ENNReal.ofReal_pos.mpr hη_pos)
    let V : Set X := ⋃ b ∈ F, (b : Set X)
    have hV_mem : V ∈ 𝒰 := ⟨⟨F, rfl⟩, (measure_mono hFU).trans_lt hU_fin⟩
    let v : Lp ℝ p μ := atom (⟨V, hV_mem⟩, q)
    refine ⟨v, ⟨[(⟨V, hV_mem⟩, q)], by simp [eval, v]⟩, ?_⟩
    let w : Lp ℝ p μ := indicatorConstLp p hs hμs (q : ℝ)
    have hdist1 : dist (indicatorConstLp p hs hμs c) w < ε / 2 := by
      dsimp only [w]
      rw [dist_eq_norm, indicatorConstLp_sub, norm_indicatorConstLp hp0 hp', Real.norm_eq_abs]
      have hreal_le : μ.real s ^ (1 / p.toReal) ≤ (μ.real s + 1) ^ (1 / p.toReal) :=
        Real.rpow_le_rpow measureReal_nonneg (by linarith) (by positivity)
      calc |c - (q : ℝ)| * μ.real s ^ (1 / p.toReal)
        _ ≤ |c - (q : ℝ)| * (μ.real s + 1) ^ (1 / p.toReal) :=
            mul_le_mul_of_nonneg_left hreal_le (abs_nonneg _)
        _ < (ε / (2 * (μ.real s + 1) ^ (1 / p.toReal))) * (μ.real s + 1) ^ (1 / p.toReal) :=
            mul_lt_mul_of_pos_right hcq hpos_rpow
        _ = ε / 2 := by field_simp
    have hsymm_lt : μ (s ∆ V) < ENNReal.ofReal (2 * η_real) := by
      rw [measure_congr (hBs.symm.symmDiff EventuallyEqSet.rfl)]
      have hsub : B ∆ V ⊆ (U \ B) ∪ (U \ V) := by
        rintro x (⟨hxB, hxV⟩ | ⟨hxV, hxB⟩)
        · exact Or.inr ⟨hBU hxB, hxV⟩
        · exact Or.inl ⟨hFU hxV, hxB⟩
      calc μ (B ∆ V)
        _ ≤ μ ((U \ B) ∪ (U \ V)) := measure_mono hsub
        _ ≤ μ (U \ B) + μ (U \ V) := measure_union_le _ _
        _ < ENNReal.ofReal η_real + ENNReal.ofReal η_real := ENNReal.add_lt_add hUB_lt_μ hUV_lt
        _ = ENNReal.ofReal (2 * η_real) := by
            rw [← ENNReal.ofReal_add hη_pos.le hη_pos.le, two_mul]
    have hdist2 : dist w v < ε / 2 := by
      rw [dist_indicatorConstLp_eq_mul_symmDiff hp0 hp' hs hμs
        (h𝒰_open V hV_mem).measurableSet hV_mem.2.ne (q : ℝ)]
      have htoReal_lt : (μ (s ∆ V)).toReal < 2 * η_real := by
        have h1 := (ENNReal.toReal_lt_toReal (hsymm_lt.trans ENNReal.ofReal_lt_top).ne
          ENNReal.ofReal_ne_top).mpr hsymm_lt
        rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * η_real)] at h1
      have hrpow_lt := Real.rpow_lt_rpow ENNReal.toReal_nonneg htoReal_lt
        (by positivity : 0 < 1 / p.toReal)
      have h2η : (2 * η_real) ^ (1 / p.toReal) = ε / (2 * (|(q : ℝ)| + 1)) := by
        rw [show 2 * η_real = (ε / (2 * (|(q : ℝ)| + 1))) ^ p.toReal by dsimp only [η_real]; ring,
          ← Real.rpow_mul (by positivity), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
      calc |(q : ℝ)| * (μ (s ∆ V)).toReal ^ (1 / p.toReal)
        _ ≤ (|(q : ℝ)| + 1) * (μ (s ∆ V)).toReal ^ (1 / p.toReal) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        _ < (|(q : ℝ)| + 1) * (2 * η_real) ^ (1 / p.toReal) := mul_lt_mul_of_pos_left hrpow_lt hq1
        _ = ε / 2 := by rw [h2η]; field_simp
    exact (dist_triangle _ w _).trans_lt (by linarith)
  have hsub_closure : (Lp.simpleFunc ℝ p μ : Set (Lp ℝ p μ)) ⊆ closure 𝒮 := by
    intro g hg
    lift g to Lp.simpleFunc ℝ p μ using hg
    refine Lp.simpleFunc.induction (P := fun f ↦ (f : Lp ℝ p μ) ∈ closure 𝒮) hp'
      (fun c s hs hμs ↦ hind_mem hs hμs.ne c) ?_ g
    intro f₁ f₂ _ _ _ h₁ h₂
    have hadd_mem : ∀ {x y : Lp ℝ p μ}, x ∈ closure 𝒮 → y ∈ closure 𝒮 → x + y ∈ closure 𝒮 := by
      intro x y hx hy
      rw [Metric.mem_closure_iff] at hx hy ⊢
      intro ε hε
      obtain ⟨a, ha, hax⟩ := hx (ε / 2) (half_pos hε)
      obtain ⟨b, hb, hby⟩ := hy (ε / 2) (half_pos hε)
      exact ⟨a + b, h𝒮_add ha hb, (dist_add_add_le x y a b).trans_lt (by linarith)⟩
    simpa using hadd_mem h₁ h₂
  exact ⟨⟨𝒮, Set.countable_range eval,
    fun x ↦ closure_minimal hsub_closure isClosed_closure ((Lp.simpleFunc.dense hp') x)⟩⟩

/-- On a globally doubling, Borel-regular metric measure space (with open sets measurable), the
Banach space `Lp ℝ p μ` is separable for every `1 ≤ p < ∞`. -/
theorem separableSpace_lp_of_isDoublingMetricMeasure {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsBorelRegularMetricMeasure μ]
    [IsDoublingMetricMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ∞) :
    SeparableSpace (Lp ℝ p μ) := by
  have : SecondCountableTopology X := IsDoublingMetricMeasure.toSecondCountableTopology μ
  exact separableSpace_lp_of_isBorelRegular_of_secondCountable hp'

/-- On any infinite metric space with measurable open sets and a locally finite open-positive
measure `μ`, the space `Lp ℝ p μ` (`0 ≤ p ≤ ∞`) is infinite-dimensional. -/
theorem not_finiteDimensional_lp_of_infinite {X : Type*} [MetricSpace X] [Infinite X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]
    [IsLocallyFiniteMeasure μ] {p : ℝ≥0∞} :
    ¬ FiniteDimensional ℝ (Lp ℝ p μ) := by
  classical
  intro hfin
  let n : ℕ := Module.finrank ℝ (Lp ℝ p μ) + 1
  let x : Fin n → X := fun i ↦ Infinite.natEmbedding X i.val
  have hx_inj : Function.Injective x := fun i j hij ↦
    Fin.ext ((Infinite.natEmbedding X).injective hij)
  have hstep : ∀ i : Fin n, ∃ r : ℝ, 0 < r ∧ μ (Metric.ball (x i) r) < ∞ ∧
      ∀ j : Fin n, j ≠ i → r < dist (x i) (x j) / 2 := fun i ↦ by
    obtain ⟨δ, hδ_pos, hδ_fin⟩ :=
      (μ.finiteAt_nhds (x i)).exists_mem_basis Metric.nhds_basis_ball
    let S : Finset (Fin n) := Finset.univ.erase i
    rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
    · refine ⟨δ, hδ_pos, hδ_fin, fun j hj ↦ ?_⟩
      exfalso
      have : j ∈ S := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
      rw [hS_empty] at this
      exact Finset.notMem_empty j this
    · let m : ℝ := S.inf' hS_ne (fun j ↦ dist (x i) (x j))
      have hm_pos : 0 < m :=
        (Finset.lt_inf'_iff hS_ne).mpr fun j hj ↦
          dist_pos.mpr fun h ↦ (Finset.mem_erase.mp hj).1 (hx_inj h.symm)
      refine ⟨min δ (m / 3), lt_min hδ_pos (by positivity),
        (measure_mono (Metric.ball_subset_ball (min_le_left _ _))).trans_lt hδ_fin, fun j hj ↦ ?_⟩
      have hjm := Finset.inf'_le (f := fun j ↦ dist (x i) (x j))
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      linarith [min_le_right δ (m / 3)]
  choose r hr_pos hr_fin hr_sep using hstep
  let U : Fin n → Set X := fun i ↦ Metric.ball (x i) (r i)
  have hU_disj : Pairwise fun i j ↦ Disjoint (U i) (U j) := fun i j hij ↦
    Set.disjoint_left.mpr fun z hzi hzj ↦ by
      have h1 : dist (x i) z < r i := by simpa [U, Metric.mem_ball, dist_comm] using hzi
      have h2 : dist z (x j) < r j := by simpa [U, Metric.mem_ball] using hzj
      have h3 := hr_sep i j hij.symm
      have h4 := hr_sep j i hij
      rw [dist_comm (x j) (x i)] at h4
      linarith [dist_triangle (x i) z (x j)]
  let v : Fin n → Lp ℝ p μ := fun i ↦
    indicatorConstLp p measurableSet_ball (hr_fin i).ne (1 : ℝ)
  have hv_lin : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i₀
    have hcoe_sum : ∀ s : Finset (Fin n),
        (∑ i ∈ s, c i • v i : Lp ℝ p μ) =ᵐ[μ] fun y ↦ ∑ i ∈ s, (c i • v i : Lp ℝ p μ) y := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℝ p μ] with y hy
        rwa [Finset.sum_empty]
      | cons a s ha ih =>
        rw [Finset.sum_cons]
        filter_upwards [Lp.coeFn_add (c a • v a) (∑ i ∈ s, c i • v i), ih] with y hy1 hy2
        rwa [Finset.sum_cons, ← hy2]
    have hterm : ∀ i : Fin n,
        (c i • v i : Lp ℝ p μ) =ᵐ[μ] fun y ↦ c i * (U i).indicator (fun _ ↦ (1 : ℝ)) y :=
      fun i ↦ by
        filter_upwards [Lp.coeFn_smul (c i) (v i),
          indicatorConstLp_coeFn (p := p) (hs := measurableSet_ball)
            (hμs := (hr_fin i).ne) (c := (1 : ℝ))] with y hy1 hy2
        simp [v, U, hy1, hy2]
    have hsum_ae : (∑ i : Fin n, c i • v i : Lp ℝ p μ) =ᵐ[μ]
        fun y ↦ ∑ i : Fin n, c i * (U i).indicator (fun _ ↦ (1 : ℝ)) y := by
      filter_upwards [hcoe_sum Finset.univ, ae_all_iff.mpr hterm] with y hy1 hy2
      rw [hy1]
      exact Finset.sum_congr rfl fun i _ ↦ hy2 i
    have hzero_ae : (∑ i : Fin n, c i • v i : Lp ℝ p μ) =ᵐ[μ] (0 : X → ℝ) := by
      rw [hc]; exact Lp.coeFn_zero ℝ p μ
    have hrestrict : ∀ᵐ y ∂μ.restrict (U i₀), c i₀ = 0 := by
      filter_upwards [ae_restrict_of_ae (hsum_ae.symm.trans hzero_ae),
        ae_restrict_mem measurableSet_ball] with y hy hyU
      have hcollapse : ∑ i : Fin n, c i * (U i).indicator (fun _ ↦ (1 : ℝ)) y = c i₀ := by
        rw [Finset.sum_eq_single i₀]
        · simp [indicator_of_mem hyU]
        · intro j _ hji
          have hyj : y ∉ U j := Set.disjoint_left.mp (hU_disj hji.symm) hyU
          simp [indicator_of_notMem hyj]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      simpa [hcollapse] using hy
    have hne_zero : μ.restrict (U i₀) ≠ 0 := fun h0 ↦ by
      have : μ (U i₀) = 0 := by
        simpa [Measure.restrict_apply_univ] using congrArg (fun ν : Measure X ↦ ν Set.univ) h0
      exact (Metric.measure_ball_pos μ (x i₀) (hr_pos i₀)).ne' this
    have : (ae (μ.restrict (U i₀))).NeBot := ae_neBot.mpr hne_zero
    obtain ⟨_, hci⟩ := hrestrict.exists
    exact hci
  have hcard := hv_lin.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

end LpStructure

/-! ### Concrete Witnesses on `(ℝ, volume)` -/

section Witnesses

/-- Concrete evaluation on `(ℝ, volume)`: the closed-ball average of `1_{[0, 1]}` at center `1 / 2`
and radius `1 / 2` equals `1`. -/
theorem closedBallAvg_indicator_Icc_zero_one_at_half :
    closedBallAvg (volume : Measure ℝ) (1 / 2)
      ((Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)) (1 / 2) = 1 := by
  have hcb : Metric.closedBall (1 / 2 : ℝ) (1 / 2) = Set.Icc (0 : ℝ) 1 := by
    rw [Real.closedBall_eq_Icc]; norm_num
  have h0 : (volume : Measure ℝ) (Metric.closedBall (1 / 2 : ℝ) (1 / 2)) ≠ 0 := by
    rw [hcb, Real.volume_Icc]; norm_num
  have htop : (volume : Measure ℝ) (Metric.closedBall (1 / 2 : ℝ) (1 / 2)) ≠ ∞ := by
    rw [hcb, Real.volume_Icc]; norm_num
  have hcongr : closedBallAvg (volume : Measure ℝ) (1 / 2)
      ((Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)) (1 / 2) =
      closedBallAvg (volume : Measure ℝ) (1 / 2) (fun _ ↦ (1 : ℝ)) (1 / 2) := by
    refine closedBallAvg_congr_on_closedBall (.of_forall fun y hy ↦ ?_)
    rw [hcb] at hy
    simp [indicator_of_mem hy]
  rw [hcongr, closedBallAvg_const h0 htop]

/-- Concrete evaluation on `(ℝ, volume)`: the closed-ball average of `1_{[0, 1]}` at center `2`
and radius `1 / 2` equals `0`. -/
theorem closedBallAvg_indicator_Icc_zero_one_at_two :
    closedBallAvg (volume : Measure ℝ) (1 / 2)
      ((Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)) 2 = 0 := by
  have hcb : Metric.closedBall (2 : ℝ) (1 / 2) = Set.Icc (3 / 2 : ℝ) (5 / 2) := by
    rw [Real.closedBall_eq_Icc]; norm_num
  have hcongr : closedBallAvg (volume : Measure ℝ) (1 / 2)
      ((Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)) 2 =
      closedBallAvg (volume : Measure ℝ) (1 / 2) (0 : ℝ → ℝ) 2 := by
    refine closedBallAvg_congr_on_closedBall (.of_forall fun y hy ↦ ?_)
    rw [hcb] at hy
    have hnot : y ∉ Set.Icc (0 : ℝ) 1 := fun hy' ↦ by linarith [hy.1, hy'.2]
    simp [indicator_of_notMem hnot]
  rw [hcongr, closedBallAvg_zero]

end Witnesses

end MeasureTheory
