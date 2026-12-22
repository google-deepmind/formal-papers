module

public import TauCeti.Probability.Distributions.Laplace.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Truncation
import TauCeti.Probability.ConditionalProbability
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Truncated Laplace Distributions and Product Laws

This module develops the symmetric interval-truncated Laplace distribution
`ProbabilityTheory.truncatedLaplaceMeasure μ b s` obtained by conditioning the Laplace law
`TauCeti.Probability.laplaceMeasure μ b` on the symmetric closed interval `[μ - s, μ + s]`,
together with its Lebesgue densities, moments, exact tail strip masses, cumulative distribution
function, and finite product laws `ProbabilityTheory.truncatedLaplacePiMeasure μ b s`.

**Boundary.** Outside the valid parameter region `0 < b ∧ 0 < s`, the interval either has
Laplace mass zero (`s ≤ 0`) or the underlying Laplace law vanishes (`b ≤ 0`). Both
`truncatedLaplacePDFReal` and `truncatedLaplaceMeasure` vanish identically there, so formulas
requiring a probability measure carry `0 < b` and `0 < s` explicitly, while structural identities
such as `truncatedLaplaceMeasure_eq_withDensity`, `truncatedLaplaceMeasure_map_add_const`, and
`integral_sq_sub_truncatedLaplaceMeasure_le` hold unconditionally.

## Main declarations

* `ProbabilityTheory.truncatedLaplacePDFReal`,
  `ProbabilityTheory.truncatedLaplacePDFReal_def`,
  `ProbabilityTheory.truncatedLaplacePDFReal_of_pos`,
  `ProbabilityTheory.truncatedLaplacePDFReal_of_nonpos_scale`,
  `ProbabilityTheory.truncatedLaplacePDFReal_of_nonpos_radius`,
  `ProbabilityTheory.truncatedLaplacePDFReal_of_notMem`,
  `ProbabilityTheory.truncatedLaplacePDFReal_nonneg`,
  `ProbabilityTheory.truncatedLaplacePDFReal_pos`,
  `ProbabilityTheory.measurable_truncatedLaplacePDFReal`:
  real-valued Lebesgue density on `[μ - s, μ + s]` and its measurability and sign API.
* `ProbabilityTheory.truncatedLaplacePDF`,
  `ProbabilityTheory.truncatedLaplacePDF_def`,
  `ProbabilityTheory.truncatedLaplacePDF_eq_ofReal`,
  `ProbabilityTheory.toReal_truncatedLaplacePDF`,
  `ProbabilityTheory.measurable_truncatedLaplacePDF`:
  extended nonnegative density companion.
* `ProbabilityTheory.integral_Icc_laplacePDFReal`,
  `ProbabilityTheory.laplaceMeasure_Icc_eq`,
  `ProbabilityTheory.laplaceMeasure_real_Icc_eq`,
  `ProbabilityTheory.integrable_truncatedLaplacePDFReal`,
  `ProbabilityTheory.integral_truncatedLaplacePDFReal`,
  `ProbabilityTheory.lintegral_truncatedLaplacePDF_eq_one`:
  Laplace mass `1 - exp (-s / b)` on `[μ - s, μ + s]` and unit normalization of the density.
* `ProbabilityTheory.truncatedLaplaceMeasure`,
  `ProbabilityTheory.truncatedLaplaceMeasure_def`,
  `ProbabilityTheory.truncatedLaplaceMeasure_eq_withDensity`,
  `ProbabilityTheory.isFiniteMeasure_truncatedLaplaceMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_truncatedLaplaceMeasure`,
  `ProbabilityTheory.ae_mem_Icc_truncatedLaplaceMeasure`,
  `ProbabilityTheory.truncatedLaplaceMeasure_Icc_compl`,
  `ProbabilityTheory.truncatedLaplaceMeasure_map_add_const`,
  `ProbabilityTheory.integrable_truncatedLaplaceMeasure_iff`,
  `ProbabilityTheory.integral_truncatedLaplaceMeasure_eq`:
  conditioned Laplace law, unconditional `withDensity` presentation, and integral transfer.
* `ProbabilityTheory.integrable_id_truncatedLaplaceMeasure`,
  `ProbabilityTheory.integral_id_truncatedLaplaceMeasure`,
  `ProbabilityTheory.integrable_pow_abs_sub_truncatedLaplaceMeasure`,
  `ProbabilityTheory.integral_sq_sub_truncatedLaplaceMeasure_le`,
  `ProbabilityTheory.integral_sq_sub_truncatedLaplaceMeasure_lt`:
  mean `μ` and the level-set comparison variance upper bound `≤ 2 * b ^ 2` (strict `< 2 * b ^ 2`
  for `0 < b, 0 < s`).
* `ProbabilityTheory.measureReal_Ico_left_truncatedLaplaceMeasure`,
  `ProbabilityTheory.measureReal_Ioc_right_truncatedLaplaceMeasure`,
  `ProbabilityTheory.cdf_truncatedLaplaceMeasure_eq`:
  exact symmetric tail strip probabilities and cumulative distribution function.
* `ProbabilityTheory.truncatedLaplacePiMeasure`,
  `ProbabilityTheory.truncatedLaplacePiMeasure_def`,
  `ProbabilityTheory.isFiniteMeasure_truncatedLaplacePiMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_truncatedLaplacePiMeasure`,
  `ProbabilityTheory.truncatedLaplacePiMeasure_pi`,
  `ProbabilityTheory.truncatedLaplacePiMeasure_map_eval`,
  `ProbabilityTheory.truncatedLaplacePiMeasure_map_add_const`,
  `ProbabilityTheory.ae_mem_Icc_truncatedLaplacePiMeasure`,
  `ProbabilityTheory.integrable_id_truncatedLaplacePiMeasure`,
  `ProbabilityTheory.integral_id_truncatedLaplacePiMeasure`,
  `ProbabilityTheory.integral_sum_sq_sub_truncatedLaplacePiMeasure_le`:
  product truncated Laplace law on `ι → ℝ`, marginals, mean vector, and `L²` bound.
* `ProbabilityTheory.truncatedLaplaceMeasure_zero_one_one_isProbability`,
  `ProbabilityTheory.integral_sq_truncatedLaplaceMeasure_zero_one_one_lt_two`,
  `ProbabilityTheory.truncatedLaplaceMeasure_zero_one_one_ne_laplaceMeasure`,
  `ProbabilityTheory.truncatedLaplacePiMeasure_finTwo_isProbability`:
  non-vacuity and strict second-moment drop witnesses under standard Lean axioms.

## References

* Alexander Benvenuti, Brendan Bialy, Miriam Dennis, Matthew Hale, *Guaranteed Feasibility in
  Differentially Private Linearly Constrained Convex Optimization*, arXiv:2409.08364 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set TauCeti.Probability
open scoped ENNReal Nat BigOperators

namespace ProbabilityTheory

/-! ### Densities and normalizing mass -/

section Density

/-- The real-valued Lebesgue density of the symmetric `s`-truncated Laplace law with location
`μ` and scale `b`. It vanishes identically outside the parameter domain `0 < b ∧ 0 < s`. -/
def truncatedLaplacePDFReal (μ b s x : ℝ) : ℝ :=
  if 0 < b ∧ 0 < s then
    (Icc (μ - s) (μ + s)).indicator (laplacePDFReal μ b) x / (1 - Real.exp (-s / b))
  else 0

/-- Defining formula for `truncatedLaplacePDFReal`. -/
theorem truncatedLaplacePDFReal_def (μ b s x : ℝ) :
    truncatedLaplacePDFReal μ b s x =
      if 0 < b ∧ 0 < s then
        (Icc (μ - s) (μ + s)).indicator (laplacePDFReal μ b) x / (1 - Real.exp (-s / b))
      else 0 := by
  rw [truncatedLaplacePDFReal]

/-- On the valid parameter domain `0 < b` and `0 < s`, `truncatedLaplacePDFReal` is the
indicator-restricted Laplace density divided by `1 - exp (-s / b)`. -/
@[simp]
theorem truncatedLaplacePDFReal_of_pos {b s : ℝ} (hb : 0 < b) (hs : 0 < s) (μ x : ℝ) :
    truncatedLaplacePDFReal μ b s x =
      (Icc (μ - s) (μ + s)).indicator (laplacePDFReal μ b) x / (1 - Real.exp (-s / b)) := by
  rw [truncatedLaplacePDFReal_def, ite_eq_left ⟨hb, hs⟩]

/-- For a nonpositive scale `b ≤ 0`, `truncatedLaplacePDFReal` vanishes everywhere. -/
@[simp]
theorem truncatedLaplacePDFReal_of_nonpos_scale {b : ℝ} (hb : b ≤ 0) (μ s x : ℝ) :
    truncatedLaplacePDFReal μ b s x = 0 := by
  rw [truncatedLaplacePDFReal_def, ite_eq_right (fun h ↦ hb.not_gt h.1)]

/-- For a nonpositive truncation radius `s ≤ 0`, `truncatedLaplacePDFReal` vanishes everywhere. -/
@[simp]
theorem truncatedLaplacePDFReal_of_nonpos_radius {s : ℝ} (hs : s ≤ 0) (μ b x : ℝ) :
    truncatedLaplacePDFReal μ b s x = 0 := by
  rw [truncatedLaplacePDFReal_def, ite_eq_right (fun h ↦ hs.not_gt h.2)]

/-- Outside `[μ - s, μ + s]`, `truncatedLaplacePDFReal` vanishes. -/
@[simp]
theorem truncatedLaplacePDFReal_of_notMem {μ b s x : ℝ} (hx : x ∉ Icc (μ - s) (μ + s)) :
    truncatedLaplacePDFReal μ b s x = 0 := by
  rw [truncatedLaplacePDFReal_def]
  split_ifs
  · rw [indicator_of_notMem hx, zero_div]
  · rfl

/-- Inside `[μ - s, μ + s]` at positive scale and radius, `truncatedLaplacePDFReal` is the
renormalized Laplace density. -/
theorem truncatedLaplacePDFReal_of_mem {b s : ℝ} (hb : 0 < b) (hs : 0 < s) {μ x : ℝ}
    (hx : x ∈ Icc (μ - s) (μ + s)) :
    truncatedLaplacePDFReal μ b s x = laplacePDFReal μ b x / (1 - Real.exp (-s / b)) := by
  rw [truncatedLaplacePDFReal_of_pos hb hs, indicator_of_mem hx]

private lemma one_sub_exp_neg_div_pos {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    0 < 1 - Real.exp (-s / b) := by
  have hneg : -s / b < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hs) hb
  linarith [Real.exp_lt_one_iff.mpr hneg]

/-- `truncatedLaplacePDFReal` is everywhere nonnegative. -/
theorem truncatedLaplacePDFReal_nonneg (μ b s x : ℝ) :
    0 ≤ truncatedLaplacePDFReal μ b s x := by
  rw [truncatedLaplacePDFReal_def]
  split_ifs with h
  · exact div_nonneg (indicator_nonneg (fun y _ ↦ laplacePDFReal_nonneg μ b y) x)
      (one_sub_exp_neg_div_pos h.1 h.2).le
  · exact le_rfl

/-- Inside `[μ - s, μ + s]` at positive scale and radius, `truncatedLaplacePDFReal` is strictly
positive. -/
theorem truncatedLaplacePDFReal_pos {b s : ℝ} (hb : 0 < b) (hs : 0 < s) {μ x : ℝ}
    (hx : x ∈ Icc (μ - s) (μ + s)) : 0 < truncatedLaplacePDFReal μ b s x := by
  rw [truncatedLaplacePDFReal_of_mem hb hs hx]
  exact div_pos (laplacePDFReal_pos hb μ x) (one_sub_exp_neg_div_pos hb hs)

/-- `truncatedLaplacePDFReal` is measurable in `x` for all parameters. -/
@[fun_prop]
theorem measurable_truncatedLaplacePDFReal (μ b s : ℝ) :
    Measurable (truncatedLaplacePDFReal μ b s) := by
  by_cases h : 0 < b ∧ 0 < s
  · have hfn : truncatedLaplacePDFReal μ b s = fun x ↦
        (Icc (μ - s) (μ + s)).indicator (laplacePDFReal μ b) x / (1 - Real.exp (-s / b)) :=
      funext fun x ↦ truncatedLaplacePDFReal_of_pos h.1 h.2 μ x
    rw [hfn]
    exact ((measurable_laplacePDFReal μ b).indicator measurableSet_Icc).div_const _
  · have hfn : truncatedLaplacePDFReal μ b s = fun _ ↦ (0 : ℝ) := by
      funext x
      rw [truncatedLaplacePDFReal_def, ite_eq_right h]
    rw [hfn]
    exact measurable_const

/-- The `ℝ≥0∞`-valued Lebesgue density of the symmetric truncated Laplace law. -/
def truncatedLaplacePDF (μ b s x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (truncatedLaplacePDFReal μ b s x)

/-- Defining formula for `truncatedLaplacePDF`. -/
theorem truncatedLaplacePDF_def (μ b s x : ℝ) :
    truncatedLaplacePDF μ b s x = ENNReal.ofReal (truncatedLaplacePDFReal μ b s x) := by
  rw [truncatedLaplacePDF]

/-- The `ℝ≥0∞`-valued truncated Laplace density is the coercion of `truncatedLaplacePDFReal`. -/
theorem truncatedLaplacePDF_eq_ofReal (μ b s x : ℝ) :
    truncatedLaplacePDF μ b s x = ENNReal.ofReal (truncatedLaplacePDFReal μ b s x) :=
  truncatedLaplacePDF_def μ b s x

/-- For a nonpositive scale `b ≤ 0`, `truncatedLaplacePDF` vanishes everywhere. -/
@[simp]
theorem truncatedLaplacePDF_of_nonpos_scale {b : ℝ} (hb : b ≤ 0) (μ s x : ℝ) :
    truncatedLaplacePDF μ b s x = 0 := by
  rw [truncatedLaplacePDF_eq_ofReal, truncatedLaplacePDFReal_of_nonpos_scale hb,
    ENNReal.ofReal_zero]

/-- For a nonpositive truncation radius `s ≤ 0`, `truncatedLaplacePDF` vanishes everywhere. -/
@[simp]
theorem truncatedLaplacePDF_of_nonpos_radius {s : ℝ} (hs : s ≤ 0) (μ b x : ℝ) :
    truncatedLaplacePDF μ b s x = 0 := by
  rw [truncatedLaplacePDF_eq_ofReal, truncatedLaplacePDFReal_of_nonpos_radius hs,
    ENNReal.ofReal_zero]

/-- Outside `[μ - s, μ + s]`, `truncatedLaplacePDF` vanishes. -/
@[simp]
theorem truncatedLaplacePDF_of_notMem {μ b s x : ℝ} (hx : x ∉ Icc (μ - s) (μ + s)) :
    truncatedLaplacePDF μ b s x = 0 := by
  rw [truncatedLaplacePDF_eq_ofReal, truncatedLaplacePDFReal_of_notMem hx, ENNReal.ofReal_zero]

/-- Converting `truncatedLaplacePDF` to a real number recovers `truncatedLaplacePDFReal`. -/
@[simp]
theorem toReal_truncatedLaplacePDF (μ b s x : ℝ) :
    (truncatedLaplacePDF μ b s x).toReal = truncatedLaplacePDFReal μ b s x := by
  rw [truncatedLaplacePDF_eq_ofReal,
    ENNReal.toReal_ofReal (truncatedLaplacePDFReal_nonneg μ b s x)]

/-- `truncatedLaplacePDF` is measurable in `x` for all parameters. -/
@[fun_prop]
theorem measurable_truncatedLaplacePDF (μ b s : ℝ) :
    Measurable (truncatedLaplacePDF μ b s) :=
  (measurable_truncatedLaplacePDFReal μ b s).ennreal_ofReal

end Density

section MassAndNormalization

/-- The Laplace density integrates to `1 - exp (-s / b)` over `[μ - s, μ + s]` for `0 < b` and
`0 ≤ s`. -/
theorem integral_Icc_laplacePDFReal {b s : ℝ} (hb : 0 < b) (hs : 0 ≤ s) (μ : ℝ) :
    ∫ y in Icc (μ - s) (μ + s), laplacePDFReal μ b y = 1 - Real.exp (-s / b) := by
  have hint := integrable_laplacePDFReal (b := b) μ
  have hcompl_set : (Icc (μ - s) (μ + s))ᶜ = Iio (μ - s) ∪ Ioi (μ + s) := by
    ext y
    simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
  have hdisj : Disjoint (Iio (μ - s)) (Ioi (μ + s)) :=
    disjoint_left.mpr fun y hy1 hy2 ↦ by linarith [mem_Iio.mp hy1, mem_Ioi.mp hy2]
  have hcompl :
      ∫ y in (Icc (μ - s) (μ + s))ᶜ, laplacePDFReal μ b y = Real.exp (-s / b) := by
    rw [hcompl_set,
      setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn,
      setIntegral_congr_set Iio_ae_eq_Iic, integral_laplacePDFReal_Iic hb (by linarith),
      integral_laplacePDFReal_Ioi hb (by linarith)]
    have h1 : (μ - s - μ) / b = -s / b := by ring
    have h2 : -(μ + s - μ) / b = -s / b := by ring
    rw [h1, h2]
    ring
  have hsum := integral_add_compl (s := Icc (μ - s) (μ + s)) measurableSet_Icc hint
  rw [hcompl, integral_laplacePDFReal hb μ] at hsum
  linarith

/-- The Laplace measure of `[μ - s, μ + s]` is `ENNReal.ofReal (1 - exp (-s / b))` for `0 < b`
and `0 ≤ s`. -/
theorem laplaceMeasure_Icc_eq {b s : ℝ} (hb : 0 < b) (hs : 0 ≤ s) (μ : ℝ) :
    laplaceMeasure μ b (Icc (μ - s) (μ + s)) = ENNReal.ofReal (1 - Real.exp (-s / b)) := by
  rw [laplaceMeasure_eq_withDensity, withDensity_apply _ measurableSet_Icc,
    funext (laplacePDF_eq_ofReal μ b)]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_laplacePDFReal μ).integrableOn
    (ae_of_all _ fun y ↦ laplacePDFReal_nonneg μ b y), integral_Icc_laplacePDFReal hb hs μ]

/-- The real Laplace measure of `[μ - s, μ + s]` is `1 - exp (-s / b)` for `0 < b` and
`0 ≤ s`. -/
theorem laplaceMeasure_real_Icc_eq {b s : ℝ} (hb : 0 < b) (hs : 0 ≤ s) (μ : ℝ) :
    (laplaceMeasure μ b).real (Icc (μ - s) (μ + s)) = 1 - Real.exp (-s / b) := by
  rw [measureReal_def, laplaceMeasure_Icc_eq hb hs μ, ENNReal.toReal_ofReal]
  have hle : -s / b ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hb.le
  linarith [Real.exp_le_one_iff.mpr hle]

/-- `truncatedLaplacePDFReal` is Lebesgue integrable on `ℝ` for every parameter triple. -/
theorem integrable_truncatedLaplacePDFReal (μ b s : ℝ) :
    Integrable (truncatedLaplacePDFReal μ b s) := by
  by_cases h : 0 < b ∧ 0 < s
  · have hfn : truncatedLaplacePDFReal μ b s = fun x ↦
        (Icc (μ - s) (μ + s)).indicator (laplacePDFReal μ b) x / (1 - Real.exp (-s / b)) :=
      funext fun x ↦ truncatedLaplacePDFReal_of_pos h.1 h.2 μ x
    rw [hfn]
    exact ((integrable_laplacePDFReal μ).indicator measurableSet_Icc).div_const _
  · have hfn : truncatedLaplacePDFReal μ b s = 0 := by
      funext x
      rw [truncatedLaplacePDFReal_def, ite_eq_right h]
      rfl
    rw [hfn]
    exact integrable_zero ℝ ℝ volume

/-- On the valid parameter domain `0 < b` and `0 < s`, `truncatedLaplacePDFReal` integrates to
`1`. -/
theorem integral_truncatedLaplacePDFReal {b s : ℝ} (hb : 0 < b) (hs : 0 < s) (μ : ℝ) :
    ∫ y, truncatedLaplacePDFReal μ b s y = 1 := by
  simp_rw [truncatedLaplacePDFReal_of_pos hb hs]
  rw [integral_div, integral_indicator measurableSet_Icc, integral_Icc_laplacePDFReal hb hs.le μ]
  exact div_self (one_sub_exp_neg_div_pos hb hs).ne'

/-- On the valid parameter domain `0 < b` and `0 < s`, `truncatedLaplacePDF` has Lebesgue integral
`1`. -/
theorem lintegral_truncatedLaplacePDF_eq_one {b s : ℝ} (hb : 0 < b) (hs : 0 < s) (μ : ℝ) :
    ∫⁻ y, truncatedLaplacePDF μ b s y = 1 := by
  simp_rw [truncatedLaplacePDF_eq_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_truncatedLaplacePDFReal μ b s)
    (ae_of_all _ fun y ↦ truncatedLaplacePDFReal_nonneg μ b s y),
    integral_truncatedLaplacePDFReal hb hs μ, ENNReal.ofReal_one]

end MassAndNormalization

/-! ### The truncated Laplace measure and its core API -/

section MeasureAPI

/-- The symmetric `s`-truncated Laplace law with location `μ` and scale `b`, defined by
conditioning `TauCeti.Probability.laplaceMeasure μ b` on `[μ - s, μ + s]`. It is a probability
measure when `0 < b` and `0 < s`, and the zero measure otherwise. -/
def truncatedLaplaceMeasure (μ b s : ℝ) : Measure ℝ :=
  ProbabilityTheory.cond (laplaceMeasure μ b) (Icc (μ - s) (μ + s))

/-- Defining presentation of `truncatedLaplaceMeasure` as a conditional Laplace law. -/
theorem truncatedLaplaceMeasure_def (μ b s : ℝ) :
    truncatedLaplaceMeasure μ b s =
      ProbabilityTheory.cond (laplaceMeasure μ b) (Icc (μ - s) (μ + s)) := by
  rw [truncatedLaplaceMeasure]

/-- For a nonpositive scale `b ≤ 0`, `truncatedLaplaceMeasure` is the zero measure. -/
@[simp]
theorem truncatedLaplaceMeasure_of_nonpos_scale {b : ℝ} (hb : b ≤ 0) (μ s : ℝ) :
    truncatedLaplaceMeasure μ b s = 0 := by
  rw [truncatedLaplaceMeasure_def, laplaceMeasure_of_nonpos hb]
  simp

/-- For a nonpositive truncation radius `s ≤ 0`, `truncatedLaplaceMeasure` is the zero measure. -/
@[simp]
theorem truncatedLaplaceMeasure_of_nonpos_radius {s : ℝ} (hs : s ≤ 0) (μ b : ℝ) :
    truncatedLaplaceMeasure μ b s = 0 := by
  rw [truncatedLaplaceMeasure_def]
  rcases lt_or_eq_of_le hs with hs_lt | rfl
  · have hempty : Icc (μ - s) (μ + s) = ∅ := Icc_eq_empty_of_lt (by linarith)
    rw [hempty, cond_empty]
  · have hsing : Icc (μ - 0) (μ + 0) = ({μ} : Set ℝ) := by
      simp only [sub_zero, add_zero, Icc_self]
    have hzero : laplaceMeasure μ b ({μ} : Set ℝ) = 0 := by
      rw [laplaceMeasure_eq_withDensity]
      exact withDensity_absolutelyContinuous _ _ (measure_singleton μ)
    rw [hsing]
    exact cond_eq_zero_of_meas_eq_zero hzero

/-- Every `truncatedLaplaceMeasure` is Lebesgue measure weighted by `truncatedLaplacePDF`,
unconditionally for all `μ, b, s : ℝ`. -/
theorem truncatedLaplaceMeasure_eq_withDensity (μ b s : ℝ) :
    truncatedLaplaceMeasure μ b s = volume.withDensity (truncatedLaplacePDF μ b s) := by
  by_cases h : 0 < b ∧ 0 < s
  · obtain ⟨hb, hs⟩ := h
    set A : Set ℝ := Icc (μ - s) (μ + s)
    set Z : ℝ := 1 - Real.exp (-s / b)
    have hZ : 0 < Z := one_sub_exp_neg_div_pos hb hs
    have hinv : (laplaceMeasure μ b A)⁻¹ = ENNReal.ofReal Z⁻¹ := by
      rw [laplaceMeasure_Icc_eq hb hs.le μ, ← ENNReal.ofReal_inv_of_pos hZ]
    have hpdf : truncatedLaplacePDF μ b s =
        A.indicator (ENNReal.ofReal Z⁻¹ • laplacePDF μ b) := by
      ext x
      by_cases hx : x ∈ A
      · rw [truncatedLaplacePDF_eq_ofReal, truncatedLaplacePDFReal_of_mem hb hs hx,
          indicator_of_mem hx, Pi.smul_apply, smul_eq_mul, laplacePDF_eq_ofReal, div_eq_inv_mul,
          ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le)]
      · simp [truncatedLaplacePDF_of_notMem hx, hx]
    rw [hpdf, withDensity_indicator measurableSet_Icc,
      withDensity_smul _ (measurable_laplacePDF μ b), ← hinv,
      ← restrict_withDensity measurableSet_Icc, ← laplaceMeasure_eq_withDensity,
      truncatedLaplaceMeasure_def, ProbabilityTheory.cond]
  · have hdeg : b ≤ 0 ∨ s ≤ 0 := by
      rw [not_and_or, not_lt, not_lt] at h
      exact h
    rcases hdeg with hb | hs
    · have hpdf : truncatedLaplacePDF μ b s = 0 := by
        ext x
        simp [truncatedLaplacePDF_of_nonpos_scale hb]
      rw [truncatedLaplaceMeasure_of_nonpos_scale hb, hpdf, withDensity_zero]
    · have hpdf : truncatedLaplacePDF μ b s = 0 := by
        ext x
        simp [truncatedLaplacePDF_of_nonpos_radius hs]
      rw [truncatedLaplaceMeasure_of_nonpos_radius hs, hpdf, withDensity_zero]

/-- `truncatedLaplaceMeasure` is always a finite measure. -/
instance isFiniteMeasure_truncatedLaplaceMeasure (μ b s : ℝ) :
    IsFiniteMeasure (truncatedLaplaceMeasure μ b s) := by
  rw [truncatedLaplaceMeasure_def]
  infer_instance

/-- For positive scale and radius, `truncatedLaplaceMeasure` is a probability measure. -/
theorem isProbabilityMeasure_truncatedLaplaceMeasure {b s : ℝ} (hb : 0 < b) (hs : 0 < s)
    (μ : ℝ) : IsProbabilityMeasure (truncatedLaplaceMeasure μ b s) := by
  constructor
  rw [truncatedLaplaceMeasure_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_truncatedLaplacePDF_eq_one hb hs μ]

/-- A sample from `truncatedLaplaceMeasure μ b s` lies almost surely in `[μ - s, μ + s]`. -/
theorem ae_mem_Icc_truncatedLaplaceMeasure (μ b s : ℝ) :
    ∀ᵐ y ∂truncatedLaplaceMeasure μ b s, y ∈ Icc (μ - s) (μ + s) := by
  rw [truncatedLaplaceMeasure_def]
  exact ae_cond_mem measurableSet_Icc

/-- The complement of `[μ - s, μ + s]` has measure zero under `truncatedLaplaceMeasure μ b s`. -/
theorem truncatedLaplaceMeasure_Icc_compl (μ b s : ℝ) :
    truncatedLaplaceMeasure μ b s (Icc (μ - s) (μ + s))ᶜ = 0 :=
  ae_iff.mp (ae_mem_Icc_truncatedLaplaceMeasure μ b s)

/-- For positive scale and radius, `[μ - s, μ + s]` has measure `1` under
`truncatedLaplaceMeasure`. -/
theorem truncatedLaplaceMeasure_Icc_eq_one {b s : ℝ} (hb : 0 < b) (hs : 0 < s) (μ : ℝ) :
    truncatedLaplaceMeasure μ b s (Icc (μ - s) (μ + s)) = 1 := by
  have hp : IsProbabilityMeasure (truncatedLaplaceMeasure μ b s) :=
    isProbabilityMeasure_truncatedLaplaceMeasure hb hs μ
  rw [← compl_compl (Icc (μ - s) (μ + s)),
    measure_compl measurableSet_Icc.compl (measure_ne_top _ _), measure_univ,
    truncatedLaplaceMeasure_Icc_compl, tsub_zero]

/-- Translating a truncated Laplace law adds the translation to its location parameter. -/
@[simp]
theorem truncatedLaplaceMeasure_map_add_const (μ y b s : ℝ) :
    (truncatedLaplaceMeasure μ b s).map (· + y) = truncatedLaplaceMeasure (μ + y) b s := by
  rw [truncatedLaplaceMeasure_eq_withDensity, truncatedLaplaceMeasure_eq_withDensity,
    Measure.map_add_right_withDensity]
  congr 1
  ext x
  have hmem : x - y ∈ Icc (μ - s) (μ + s) ↔ x ∈ Icc (μ + y - s) (μ + y + s) := by
    simp only [mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hlap : laplacePDFReal μ b (x - y) = laplacePDFReal (μ + y) b x := by
    by_cases hb : 0 < b
    · rw [laplacePDFReal_of_pos hb, laplacePDFReal_of_pos hb]
      have habs : |x - y - μ| = |x - (μ + y)| := by ring_nf
      rw [habs]
    · have hb' : b ≤ 0 := not_lt.mp hb
      rw [laplacePDFReal_of_nonpos hb', laplacePDFReal_of_nonpos hb']
  rw [truncatedLaplacePDF_eq_ofReal, truncatedLaplacePDF_eq_ofReal]
  congr 1
  by_cases h : 0 < b ∧ 0 < s
  · rw [truncatedLaplacePDFReal_of_pos h.1 h.2, truncatedLaplacePDFReal_of_pos h.1 h.2]
    by_cases hx : x ∈ Icc (μ + y - s) (μ + y + s)
    · rw [indicator_of_mem (hmem.mpr hx), indicator_of_mem hx, hlap]
    · rw [indicator_of_notMem (mt hmem.mp hx), indicator_of_notMem hx]
  · rw [truncatedLaplacePDFReal_def, truncatedLaplacePDFReal_def, ite_eq_right h,
      ite_eq_right h]

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Integrability transfer.** A function is integrable against `truncatedLaplaceMeasure` iff its
product with `truncatedLaplacePDFReal` is Lebesgue integrable. -/
theorem integrable_truncatedLaplaceMeasure_iff (μ b s : ℝ) {g : ℝ → E} :
    Integrable g (truncatedLaplaceMeasure μ b s) ↔
      Integrable fun y ↦ truncatedLaplacePDFReal μ b s y • g y := by
  rw [truncatedLaplaceMeasure_eq_withDensity, funext (truncatedLaplacePDF_eq_ofReal μ b s)]
  exact TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
    (measurable_truncatedLaplacePDFReal μ b s).aemeasurable
    (ae_of_all _ (truncatedLaplacePDFReal_nonneg μ b s))

/-- **Integral transfer.** An integral against `truncatedLaplaceMeasure` equals the
density-weighted Lebesgue integral. -/
theorem integral_truncatedLaplaceMeasure_eq (μ b s : ℝ) (g : ℝ → E) :
    ∫ y, g y ∂truncatedLaplaceMeasure μ b s = ∫ y, truncatedLaplacePDFReal μ b s y • g y := by
  rw [truncatedLaplaceMeasure_eq_withDensity, funext (truncatedLaplacePDF_eq_ofReal μ b s)]
  exact TauCeti.MeasureTheory.integral_withDensity_ofReal
    (measurable_truncatedLaplacePDFReal μ b s).aemeasurable
    (ae_of_all _ (truncatedLaplacePDFReal_nonneg μ b s)) g

end Transfer

end MeasureAPI

/-! ### Moments, mean, and second-moment drop -/

section Moments

/-- All absolute central moments of `truncatedLaplaceMeasure` are finite for every parameter
triple. -/
theorem integrable_pow_abs_sub_truncatedLaplaceMeasure (μ b s : ℝ) (n : ℕ) :
    Integrable (fun y ↦ |y - μ| ^ n) (truncatedLaplaceMeasure μ b s) := by
  rw [truncatedLaplaceMeasure_def]
  refine integrable_cond_of_norm_le (C := (max s 0) ^ n) (by fun_prop) fun y hy ↦ ?_
  have habs : |y - μ| ≤ max s 0 := by
    rw [abs_le]
    refine ⟨?_, ?_⟩ <;> linarith [hy.1, hy.2, le_max_left s 0, le_max_right s 0]
  have hpow : |y - μ| ^ n ≤ (max s 0) ^ n := pow_le_pow_left₀ (abs_nonneg _) habs n
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) n)]
  exact hpow

/-- The identity is integrable against `truncatedLaplaceMeasure` for every parameter triple. -/
theorem integrable_id_truncatedLaplaceMeasure (μ b s : ℝ) :
    Integrable id (truncatedLaplaceMeasure μ b s) := by
  rw [truncatedLaplaceMeasure_def]
  refine integrable_cond_of_norm_le (C := max |μ - s| |μ + s|) aestronglyMeasurable_id
    fun y hy ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  have h1 : -(max |μ - s| |μ + s|) ≤ μ - s :=
    (neg_le_neg (le_max_left _ _)).trans (neg_abs_le (μ - s))
  have h2 : μ + s ≤ max |μ - s| |μ + s| :=
    (le_abs_self (μ + s)).trans (le_max_right _ _)
  exact ⟨h1.trans hy.1, hy.2.trans h2⟩

private lemma truncatedLaplacePDFReal_centered_odd {b s : ℝ} (hb : 0 < b) (hs : 0 < s)
    (μ t : ℝ) :
    truncatedLaplacePDFReal μ b s (μ - t) * (-t) =
      -(truncatedLaplacePDFReal μ b s (μ + t) * t) := by
  have hmem : μ - t ∈ Icc (μ - s) (μ + s) ↔ μ + t ∈ Icc (μ - s) (μ + s) := by
    simp only [mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  by_cases ht : μ + t ∈ Icc (μ - s) (μ + s)
  · rw [truncatedLaplacePDFReal_of_mem hb hs (hmem.mpr ht),
      truncatedLaplacePDFReal_of_mem hb hs ht, laplacePDFReal_of_pos hb, laplacePDFReal_of_pos hb]
    have habs : |μ - t - μ| = |μ + t - μ| := by
      have hneg : μ - t - μ = -(μ + t - μ) := by ring
      rw [hneg, abs_neg]
    rw [habs]
    ring
  · rw [truncatedLaplacePDFReal_of_notMem (mt hmem.mp ht), truncatedLaplacePDFReal_of_notMem ht]
    ring

/-- The centered first moment of `truncatedLaplaceMeasure` vanishes for all parameters. -/
theorem integral_sub_const_truncatedLaplaceMeasure (μ b s : ℝ) :
    ∫ y, (y - μ) ∂truncatedLaplaceMeasure μ b s = 0 := by
  by_cases h : 0 < b ∧ 0 < s
  · obtain ⟨hb, hs⟩ := h
    rw [integral_truncatedLaplaceMeasure_eq]
    simp_rw [smul_eq_mul]
    have hsub_eq :
        (fun y : ℝ ↦ truncatedLaplacePDFReal μ b s y * (y - μ)) =
          fun y : ℝ ↦ truncatedLaplacePDFReal μ b s ((y - μ) + μ) * (y - μ) := by
      funext y
      rw [sub_add_cancel]
    have hshift :
        ∫ y, truncatedLaplacePDFReal μ b s y * (y - μ) =
          ∫ t, truncatedLaplacePDFReal μ b s (t + μ) * t := by
      rw [hsub_eq]
      exact integral_sub_right_eq_self (μ := volume)
        (fun t : ℝ ↦ truncatedLaplacePDFReal μ b s (t + μ) * t) μ
    rw [hshift]
    have hrefl := integral_neg_eq_self
      (fun t : ℝ ↦ truncatedLaplacePDFReal μ b s (t + μ) * t) volume
    have hodd :
        (fun t : ℝ ↦ truncatedLaplacePDFReal μ b s (-t + μ) * -t) =
          fun t : ℝ ↦ -(truncatedLaplacePDFReal μ b s (t + μ) * t) := by
      funext t
      simpa [sub_eq_add_neg, add_comm] using truncatedLaplacePDFReal_centered_odd hb hs μ t
    rw [hodd, integral_neg] at hrefl
    linarith
  · rw [not_and_or, not_lt, not_lt] at h
    rcases h with hb | hs
    · simp [truncatedLaplaceMeasure_of_nonpos_scale hb]
    · simp [truncatedLaplaceMeasure_of_nonpos_radius hs]

/-- **Mean of the truncated Laplace law.** For positive scale and radius, the expectation is the
symmetry center `μ`. -/
theorem integral_id_truncatedLaplaceMeasure {b s : ℝ} (hb : 0 < b) (hs : 0 < s) (μ : ℝ) :
    ∫ y, y ∂truncatedLaplaceMeasure μ b s = μ := by
  have hp : IsProbabilityMeasure (truncatedLaplaceMeasure μ b s) :=
    isProbabilityMeasure_truncatedLaplaceMeasure hb hs μ
  have hsub : Integrable (fun y : ℝ ↦ y - μ) (truncatedLaplaceMeasure μ b s) :=
    (integrable_id_truncatedLaplaceMeasure μ b s).sub (integrable_const μ)
  have hid : ∫ y, y ∂truncatedLaplaceMeasure μ b s =
      ∫ y, ((y - μ) + μ) ∂truncatedLaplaceMeasure μ b s := by
    simp
  rw [hid, integral_add hsub (integrable_const μ), integral_sub_const_truncatedLaplaceMeasure,
    integral_const]
  simp

private lemma setIntegral_pow_abs_sub_Icc_le {b : ℝ} (hb : 0 < b) (μ s : ℝ) (n : ℕ) :
    ∫ y in Icc (μ - s) (μ + s), |y - μ| ^ n ∂laplaceMeasure μ b ≤
      (laplaceMeasure μ b).real (Icc (μ - s) (μ + s)) * s ^ n := by
  have hp : IsProbabilityMeasure (laplaceMeasure μ b) := isProbabilityMeasure_laplaceMeasure hb μ
  have hint := integrable_pow_abs_sub_laplaceMeasure (b := b) μ n
  have hconst :
      IntegrableOn (fun _ : ℝ ↦ s ^ n) (Icc (μ - s) (μ + s)) (laplaceMeasure μ b) :=
    integrableOn_const (hs := measure_ne_top _ _)
  calc ∫ y in Icc (μ - s) (μ + s), |y - μ| ^ n ∂laplaceMeasure μ b
      ≤ ∫ _ in Icc (μ - s) (μ + s), s ^ n ∂laplaceMeasure μ b := by
        refine setIntegral_mono_on hint.integrableOn hconst measurableSet_Icc fun y hy ↦ ?_
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ n
        rw [abs_le]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    _ = (laplaceMeasure μ b).real (Icc (μ - s) (μ + s)) * s ^ n := by
        rw [setIntegral_const, smul_eq_mul]

private lemma setIntegral_pow_abs_sub_Icc_compl_ge {b s : ℝ} (hb : 0 < b) (hs : 0 < s) (μ : ℝ)
    (n : ℕ) :
    (1 - (laplaceMeasure μ b).real (Icc (μ - s) (μ + s))) * s ^ n ≤
      ∫ y in (Icc (μ - s) (μ + s))ᶜ, |y - μ| ^ n ∂laplaceMeasure μ b := by
  have hp : IsProbabilityMeasure (laplaceMeasure μ b) := isProbabilityMeasure_laplaceMeasure hb μ
  have hint := integrable_pow_abs_sub_laplaceMeasure (b := b) μ n
  have hconst :
      IntegrableOn (fun _ : ℝ ↦ s ^ n) (Icc (μ - s) (μ + s))ᶜ (laplaceMeasure μ b) :=
    integrableOn_const (hs := measure_ne_top _ _)
  calc (1 - (laplaceMeasure μ b).real (Icc (μ - s) (μ + s))) * s ^ n
      = (laplaceMeasure μ b).real (Icc (μ - s) (μ + s))ᶜ * s ^ n := by
        rw [probReal_compl_eq_one_sub measurableSet_Icc]
    _ = ∫ _ in (Icc (μ - s) (μ + s))ᶜ, s ^ n ∂laplaceMeasure μ b := by
        rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ y in (Icc (μ - s) (μ + s))ᶜ, |y - μ| ^ n ∂laplaceMeasure μ b := by
        refine setIntegral_mono_on hconst hint.integrableOn measurableSet_Icc.compl fun y hy ↦ ?_
        refine pow_le_pow_left₀ hs.le ?_ n
        by_contra! hlt
        rw [abs_lt] at hlt
        exact hy ⟨by linarith, by linarith⟩

/-- **Absolute central moment bound via level-set comparison.** Every `n`-th absolute central
moment of the symmetric truncated Laplace law is bounded above by the untruncated Laplace moment
`n ! * b ^ n`. -/
theorem integral_pow_abs_sub_truncatedLaplaceMeasure_le {b : ℝ} (hb : 0 < b) (μ s : ℝ) (n : ℕ) :
    ∫ y, |y - μ| ^ n ∂truncatedLaplaceMeasure μ b s ≤ n ! * b ^ n := by
  by_cases hs : 0 < s
  · set P := laplaceMeasure μ b
    set A := Icc (μ - s) (μ + s)
    set Z := P.real A
    have hZ_eq : Z = 1 - Real.exp (-s / b) := laplaceMeasure_real_Icc_eq hb hs.le μ
    have hZ_pos : 0 < Z := hZ_eq ▸ one_sub_exp_neg_div_pos hb hs
    have hZ_le_one : Z ≤ 1 := by
      rw [hZ_eq]
      linarith [Real.exp_pos (-s / b)]
    have hint : Integrable (fun y ↦ |y - μ| ^ n) P :=
      integrable_pow_abs_sub_laplaceMeasure μ n
    have hA_le := setIntegral_pow_abs_sub_Icc_le hb μ s n
    have hAc_ge := setIntegral_pow_abs_sub_Icc_compl_ge hb hs μ n
    have hkey :
        (1 - Z) * ∫ y in A, |y - μ| ^ n ∂P ≤ Z * ∫ y in Aᶜ, |y - μ| ^ n ∂P :=
      calc (1 - Z) * ∫ y in A, |y - μ| ^ n ∂P
          ≤ (1 - Z) * (Z * s ^ n) := mul_le_mul_of_nonneg_left hA_le (sub_nonneg.mpr hZ_le_one)
        _ = Z * ((1 - Z) * s ^ n) := by ring
        _ ≤ Z * ∫ y in Aᶜ, |y - μ| ^ n ∂P := mul_le_mul_of_nonneg_left hAc_ge hZ_pos.le
    have hsum :
        ∫ y in A, |y - μ| ^ n ∂P ≤ Z * ∫ y, |y - μ| ^ n ∂P := by
      have htot := integral_add_compl (s := A) measurableSet_Icc hint
      calc ∫ y in A, |y - μ| ^ n ∂P
          = (1 - Z) * ∫ y in A, |y - μ| ^ n ∂P + Z * ∫ y in A, |y - μ| ^ n ∂P := by ring
        _ ≤ Z * ∫ y in Aᶜ, |y - μ| ^ n ∂P + Z * ∫ y in A, |y - μ| ^ n ∂P := by
            linarith [hkey]
        _ = Z * (∫ y in A, |y - μ| ^ n ∂P + ∫ y in Aᶜ, |y - μ| ^ n ∂P) := by ring
        _ = Z * ∫ y, |y - μ| ^ n ∂P := by rw [htot]
    have hcond :
        ∫ y, |y - μ| ^ n ∂truncatedLaplaceMeasure μ b s =
          Z⁻¹ * ∫ y in A, |y - μ| ^ n ∂P := by
      rw [truncatedLaplaceMeasure_def, ProbabilityTheory.cond, integral_smul_measure,
        ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul]
    rw [hcond]
    calc Z⁻¹ * ∫ y in A, |y - μ| ^ n ∂P
        ≤ Z⁻¹ * (Z * ∫ y, |y - μ| ^ n ∂P) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hZ_pos.le)
      _ = ∫ y, |y - μ| ^ n ∂P := by rw [← mul_assoc, inv_mul_cancel₀ hZ_pos.ne', one_mul]
      _ = n ! * b ^ n := integral_pow_abs_sub_laplaceMeasure hb μ n
  · rw [truncatedLaplaceMeasure_of_nonpos_radius (not_lt.mp hs), integral_zero_measure]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb.le n)

/-- **Variance upper bound for the truncated Laplace law.** Unconditionally for all `μ, b, s`,
the second central moment is at most `2 * b ^ 2`. -/
theorem integral_sq_sub_truncatedLaplaceMeasure_le (μ b s : ℝ) :
    ∫ y, (y - μ) ^ 2 ∂truncatedLaplaceMeasure μ b s ≤ 2 * b ^ 2 := by
  by_cases hb : 0 < b
  · have h := integral_pow_abs_sub_truncatedLaplaceMeasure_le hb μ s 2
    simp only [sq_abs, Nat.factorial_two, Nat.cast_ofNat] at h
    exact h
  · rw [truncatedLaplaceMeasure_of_nonpos_scale (not_lt.mp hb), integral_zero_measure]
    positivity

/-- **Strict second-moment drop.** For positive scale `b` and positive radius `s`, truncation
strictly reduces the second central moment below `2 * b ^ 2`. -/
theorem integral_sq_sub_truncatedLaplaceMeasure_lt {b s : ℝ} (hb : 0 < b) (hs : 0 < s) (μ : ℝ) :
    ∫ y, (y - μ) ^ 2 ∂truncatedLaplaceMeasure μ b s < 2 * b ^ 2 := by
  set P := laplaceMeasure μ b
  set A := Icc (μ - s) (μ + s)
  set Z := P.real A
  have hp : IsProbabilityMeasure P := isProbabilityMeasure_laplaceMeasure hb μ
  have hZ_eq : Z = 1 - Real.exp (-s / b) := laplaceMeasure_real_Icc_eq hb hs.le μ
  have hZ_pos : 0 < Z := hZ_eq ▸ one_sub_exp_neg_div_pos hb hs
  have hZ_le_one : Z ≤ 1 := by
    rw [hZ_eq]
    linarith [Real.exp_pos (-s / b)]
  have hint : Integrable (fun y ↦ |y - μ| ^ 2) P :=
    integrable_pow_abs_sub_laplaceMeasure μ 2
  have hA_le := setIntegral_pow_abs_sub_Icc_le hb μ s 2
  have hAc_gt :
      (1 - Z) * s ^ 2 < ∫ y in Aᶜ, |y - μ| ^ 2 ∂P := by
    set B : Set ℝ := Ioi (μ + s + 1)
    have hBA : B ⊆ Aᶜ := fun y hy hmem ↦ by linarith [mem_Ioi.mp hy, hmem.2]
    have hint_diff : IntegrableOn (fun y ↦ |y - μ| ^ 2 - s ^ 2) Aᶜ P :=
      (hint.sub (integrable_const (s ^ 2))).integrableOn
    have hpos_on_Ac : ∀ y ∈ Aᶜ, 0 ≤ |y - μ| ^ 2 - s ^ 2 := fun y hy ↦ by
      rw [sub_nonneg]
      refine pow_le_pow_left₀ hs.le ?_ 2
      by_contra! hlt
      rw [abs_lt] at hlt
      exact hy ⟨by linarith, by linarith⟩
    have hconst_B : IntegrableOn (fun _ : ℝ ↦ (s + 1) ^ 2 - s ^ 2) B P :=
      integrableOn_const (hs := measure_ne_top _ _)
    have hB_pos : 0 < P.real B := by
      rw [measureReal_Ioi_laplaceMeasure hb (by linarith)]
      positivity
    have hdiff_gt : 0 < ∫ y in Aᶜ, (|y - μ| ^ 2 - s ^ 2) ∂P := by
      have h1 :
          ((s + 1) ^ 2 - s ^ 2) * P.real B ≤ ∫ y in B, (|y - μ| ^ 2 - s ^ 2) ∂P := by
        calc ((s + 1) ^ 2 - s ^ 2) * P.real B
            = ∫ _ in B, ((s + 1) ^ 2 - s ^ 2) ∂P := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ y in B, (|y - μ| ^ 2 - s ^ 2) ∂P := by
              refine setIntegral_mono_on hconst_B (hint_diff.mono_set hBA) measurableSet_Ioi
                fun y hy ↦ ?_
              have hle : s + 1 ≤ |y - μ| := by
                have hy' : μ + s + 1 < y := mem_Ioi.mp hy
                exact (by linarith : s + 1 ≤ y - μ).trans (le_abs_self _)
              linarith [pow_le_pow_left₀ (by positivity : 0 ≤ s + 1) hle 2]
      have h2 :
          ∫ y in B, (|y - μ| ^ 2 - s ^ 2) ∂P ≤ ∫ y in Aᶜ, (|y - μ| ^ 2 - s ^ 2) ∂P :=
        setIntegral_mono_set hint_diff
          (ae_restrict_of_forall_mem measurableSet_Icc.compl hpos_on_Ac) hBA.eventuallySubset
      have hgap : 0 < (s + 1) ^ 2 - s ^ 2 := by nlinarith
      exact lt_of_lt_of_le (mul_pos hgap hB_pos) (h1.trans h2)
    have hsplit :
        ∫ y in Aᶜ, (|y - μ| ^ 2 - s ^ 2) ∂P =
          ∫ y in Aᶜ, |y - μ| ^ 2 ∂P - (1 - Z) * s ^ 2 := by
      rw [integral_sub hint.integrableOn (integrableOn_const (hs := measure_ne_top _ _)),
        setIntegral_const, smul_eq_mul, probReal_compl_eq_one_sub measurableSet_Icc]
    linarith
  have hkey :
      (1 - Z) * ∫ y in A, |y - μ| ^ 2 ∂P < Z * ∫ y in Aᶜ, |y - μ| ^ 2 ∂P :=
    calc (1 - Z) * ∫ y in A, |y - μ| ^ 2 ∂P
        ≤ (1 - Z) * (Z * s ^ 2) := mul_le_mul_of_nonneg_left hA_le (sub_nonneg.mpr hZ_le_one)
      _ = Z * ((1 - Z) * s ^ 2) := by ring
      _ < Z * ∫ y in Aᶜ, |y - μ| ^ 2 ∂P := mul_lt_mul_of_pos_left hAc_gt hZ_pos
  have hsum : ∫ y in A, |y - μ| ^ 2 ∂P < Z * ∫ y, |y - μ| ^ 2 ∂P := by
    have htot := integral_add_compl (s := A) measurableSet_Icc hint
    calc ∫ y in A, |y - μ| ^ 2 ∂P
        = (1 - Z) * ∫ y in A, |y - μ| ^ 2 ∂P + Z * ∫ y in A, |y - μ| ^ 2 ∂P := by ring
      _ < Z * ∫ y in Aᶜ, |y - μ| ^ 2 ∂P + Z * ∫ y in A, |y - μ| ^ 2 ∂P := by linarith [hkey]
      _ = Z * (∫ y in A, |y - μ| ^ 2 ∂P + ∫ y in Aᶜ, |y - μ| ^ 2 ∂P) := by ring
      _ = Z * ∫ y, |y - μ| ^ 2 ∂P := by rw [htot]
  have hsq : (fun y : ℝ ↦ (y - μ) ^ 2) = fun y ↦ |y - μ| ^ 2 :=
    funext fun y ↦ (sq_abs (y - μ)).symm
  have hcond :
      ∫ y, (y - μ) ^ 2 ∂truncatedLaplaceMeasure μ b s =
        Z⁻¹ * ∫ y in A, |y - μ| ^ 2 ∂P := by
    rw [hsq, truncatedLaplaceMeasure_def, ProbabilityTheory.cond, integral_smul_measure,
      ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul]
  rw [hcond]
  calc Z⁻¹ * ∫ y in A, |y - μ| ^ 2 ∂P
      < Z⁻¹ * (Z * ∫ y, |y - μ| ^ 2 ∂P) := mul_lt_mul_of_pos_left hsum (inv_pos.mpr hZ_pos)
    _ = ∫ y, |y - μ| ^ 2 ∂P := by rw [← mul_assoc, inv_mul_cancel₀ hZ_pos.ne', one_mul]
    _ = 2 * b ^ 2 := by
        simpa using integral_pow_abs_sub_laplaceMeasure hb μ 2

end Moments

/-! ### Exact tail strips and cumulative distribution function -/

section TailStripsAndCDF

private lemma exp_tail_ratio_eq {b s k : ℝ} (hb : 0 < b) (hs : 0 < s) :
    (Real.exp ((k - s) / b) / 2 - Real.exp (-s / b) / 2) / (1 - Real.exp (-s / b)) =
      (Real.exp (k / b) - 1) / (2 * (Real.exp (s / b) - 1)) := by
  have hb0 : b ≠ 0 := hb.ne'
  have hexp_pos : 0 < Real.exp (s / b) := Real.exp_pos _
  have hexp_gt : 1 < Real.exp (s / b) := Real.one_lt_exp_iff.mpr (div_pos hs hb)
  have hden1 : Real.exp (s / b) ≠ 0 := hexp_pos.ne'
  have hden2 : Real.exp (s / b) - 1 ≠ 0 := sub_ne_zero.mpr hexp_gt.ne'
  have hsub : (k - s) / b = k / b + -(s / b) := by
    field_simp
    ring
  have hneg : -s / b = -(s / b) := by ring
  rw [hsub, hneg, Real.exp_add, Real.exp_neg]
  field_simp

/-- Exact mass of a left boundary strip `[μ - s, μ - s + k)` of width `0 ≤ k ≤ s` under
`truncatedLaplaceMeasure μ b s`. -/
theorem measureReal_Ico_left_truncatedLaplaceMeasure {b s k : ℝ} (hb : 0 < b) (hs : 0 < s)
    (hk0 : 0 ≤ k) (hks : k ≤ s) (μ : ℝ) :
    (truncatedLaplaceMeasure μ b s).real (Ico (μ - s) (μ - s + k)) =
      (Real.exp (k / b) - 1) / (2 * (Real.exp (s / b) - 1)) := by
  have hsub : Ico (μ - s) (μ - s + k) ⊆ Icc (μ - s) (μ + s) := fun y hy ↦
    ⟨hy.1, by linarith [hy.2]⟩
  rw [truncatedLaplaceMeasure_def, cond_real_of_subset measurableSet_Ico hsub,
    laplaceMeasure_real_Icc_eq hb hs.le μ, laplaceMeasure_eq_withDensity,
    funext (laplacePDF_eq_ofReal μ b),
    TauCeti.MeasureTheory.measureReal_withDensity_ofReal
      (ae_of_all _ fun y ↦ laplacePDFReal_nonneg μ b y)
      measurableSet_Ico.nullMeasurableSet
      (integrable_laplacePDFReal (b := b) μ).aemeasurable.restrict,
    setIntegral_congr_set Ico_ae_eq_Ioc, ← Iic_sdiff_Iic,
    setIntegral_sdiff measurableSet_Iic (integrable_laplacePDFReal μ).integrableOn
      (Iic_subset_Iic.mpr (by linarith)),
    integral_laplacePDFReal_Iic hb (by linarith), integral_laplacePDFReal_Iic hb (by linarith)]
  have h1 : (μ - s + k - μ) / b = (k - s) / b := by ring
  have h2 : (μ - s - μ) / b = -s / b := by ring
  rw [h1, h2]
  exact exp_tail_ratio_eq hb hs

/-- Exact mass of a right boundary strip `(μ + s - k, μ + s]` of width `0 ≤ k ≤ s` under
`truncatedLaplaceMeasure μ b s`. -/
theorem measureReal_Ioc_right_truncatedLaplaceMeasure {b s k : ℝ} (hb : 0 < b) (hs : 0 < s)
    (hk0 : 0 ≤ k) (hks : k ≤ s) (μ : ℝ) :
    (truncatedLaplaceMeasure μ b s).real (Ioc (μ + s - k) (μ + s)) =
      (Real.exp (k / b) - 1) / (2 * (Real.exp (s / b) - 1)) := by
  have hsub : Ioc (μ + s - k) (μ + s) ⊆ Icc (μ - s) (μ + s) := fun y hy ↦
    ⟨by linarith [hy.1], hy.2⟩
  rw [truncatedLaplaceMeasure_def, cond_real_of_subset measurableSet_Ioc hsub,
    laplaceMeasure_real_Icc_eq hb hs.le μ, laplaceMeasure_eq_withDensity,
    funext (laplacePDF_eq_ofReal μ b),
    TauCeti.MeasureTheory.measureReal_withDensity_ofReal
      (ae_of_all _ fun y ↦ laplacePDFReal_nonneg μ b y)
      measurableSet_Ioc.nullMeasurableSet
      (integrable_laplacePDFReal (b := b) μ).aemeasurable.restrict,
    ← Ioi_sdiff_Ioi,
    setIntegral_sdiff measurableSet_Ioi (integrable_laplacePDFReal μ).integrableOn
      (Ioi_subset_Ioi (by linarith)),
    integral_laplacePDFReal_Ioi hb (by linarith), integral_laplacePDFReal_Ioi hb (by linarith)]
  have h1 : -(μ + s - k - μ) / b = (k - s) / b := by ring
  have h2 : -(μ + s - μ) / b = -s / b := by ring
  rw [h1, h2]
  exact exp_tail_ratio_eq hb hs

/-- **Cumulative distribution function of the truncated Laplace law.** -/
theorem cdf_truncatedLaplaceMeasure_eq {b s : ℝ} (hb : 0 < b) (hs : 0 < s) (μ x : ℝ) :
    cdf (truncatedLaplaceMeasure μ b s) x =
      if x < μ - s then 0
      else if x < μ then
        (Real.exp ((x - μ) / b) - Real.exp (-s / b)) / (2 * (1 - Real.exp (-s / b)))
      else if x < μ + s then
        1 - (Real.exp (-(x - μ) / b) - Real.exp (-s / b)) / (2 * (1 - Real.exp (-s / b)))
      else 1 := by
  have hp : IsProbabilityMeasure (truncatedLaplaceMeasure μ b s) :=
    isProbabilityMeasure_truncatedLaplaceMeasure hb hs μ
  have hlp : IsProbabilityMeasure (laplaceMeasure μ b) :=
    isProbabilityMeasure_laplaceMeasure hb μ
  have hZ_ne : laplaceMeasure μ b (Icc (μ - s) (μ + s)) ≠ 0 := by
    rw [laplaceMeasure_Icc_eq hb hs.le μ, ENNReal.ofReal_ne_zero_iff]
    exact one_sub_exp_neg_div_pos hb hs
  rw [truncatedLaplaceMeasure_def, Measure.cdf_cond _ hZ_ne,
    laplaceMeasure_real_Icc_eq hb hs.le μ]
  split_ifs with h1 h2 h3
  · have hinter : Icc (μ - s) (μ + s) ∩ Iic x = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_Icc, mem_Iic, mem_empty_iff_false, iff_false, not_and]
      intro hy
      linarith [hy.1]
    rw [hinter, measureReal_empty, zero_div]
  · have hx_le : x ≤ μ := h2.le
    have hx_ge : μ - s ≤ x := not_lt.mp h1
    have hinter : Icc (μ - s) (μ + s) ∩ Iic x = Icc (μ - s) x := by
      ext y
      simp only [mem_inter_iff, mem_Icc, mem_Iic]
      exact ⟨fun ⟨⟨hy1, _⟩, hy3⟩ ↦ ⟨hy1, hy3⟩,
        fun ⟨hy1, hy3⟩ ↦ ⟨⟨hy1, hy3.trans (by linarith)⟩, hy3⟩⟩
    rw [hinter, laplaceMeasure_eq_withDensity, funext (laplacePDF_eq_ofReal μ b),
      TauCeti.MeasureTheory.measureReal_withDensity_ofReal
      (ae_of_all _ fun y ↦ laplacePDFReal_nonneg μ b y)
        measurableSet_Icc.nullMeasurableSet
        (integrable_laplacePDFReal (b := b) μ).aemeasurable.restrict,
      setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← Iic_sdiff_Iic,
      setIntegral_sdiff measurableSet_Iic (integrable_laplacePDFReal μ).integrableOn
        (Iic_subset_Iic.mpr hx_ge),
      integral_laplacePDFReal_Iic hb hx_le, integral_laplacePDFReal_Iic hb (by linarith)]
    have harg : (μ - s - μ) / b = -s / b := by ring
    have hZ_ne' : 1 - Real.exp (-s / b) ≠ 0 := (one_sub_exp_neg_div_pos hb hs).ne'
    rw [harg]
    field_simp
  · have hx_ge : μ ≤ x := not_lt.mp h2
    have hx_le : x ≤ μ + s := h3.le
    have hinter : Icc (μ - s) (μ + s) ∩ Iic x = Icc (μ - s) (μ + s) \ Ioc x (μ + s) := by
      ext y
      simp only [mem_inter_iff, mem_Icc, mem_Iic, mem_sdiff, mem_Ioc, not_and, not_le]
      constructor
      · rintro ⟨⟨hy1, hy2⟩, hy3⟩
        exact ⟨⟨hy1, hy2⟩, fun hgt ↦ absurd hy3 (not_le.mpr hgt)⟩
      · rintro ⟨⟨hy1, hy2⟩, hnot⟩
        exact ⟨⟨hy1, hy2⟩, by_contra fun hgt ↦ not_le.mpr (hnot (not_le.mp hgt)) hy2⟩
    have hsub : Ioc x (μ + s) ⊆ Icc (μ - s) (μ + s) := fun y hy ↦
      ⟨by linarith [hy.1], hy.2⟩
    rw [hinter, measureReal_sdiff hsub measurableSet_Ioc,
      laplaceMeasure_real_Icc_eq hb hs.le μ, laplaceMeasure_eq_withDensity,
      funext (laplacePDF_eq_ofReal μ b),
      TauCeti.MeasureTheory.measureReal_withDensity_ofReal
      (ae_of_all _ fun y ↦ laplacePDFReal_nonneg μ b y)
        measurableSet_Ioc.nullMeasurableSet
        (integrable_laplacePDFReal (b := b) μ).aemeasurable.restrict,
      ← Ioi_sdiff_Ioi,
      setIntegral_sdiff measurableSet_Ioi (integrable_laplacePDFReal μ).integrableOn
        (Ioi_subset_Ioi hx_le),
      integral_laplacePDFReal_Ioi hb hx_ge, integral_laplacePDFReal_Ioi hb (by linarith)]
    have harg : -(μ + s - μ) / b = -s / b := by ring
    have hZ_ne' : 1 - Real.exp (-s / b) ≠ 0 := (one_sub_exp_neg_div_pos hb hs).ne'
    rw [harg, sub_div, div_self hZ_ne']
    congr 1
    field_simp
  · have hinter : Icc (μ - s) (μ + s) ∩ Iic x = Icc (μ - s) (μ + s) :=
      inter_eq_left.mpr fun y hy ↦ hy.2.trans (not_lt.mp h3)
    rw [hinter, laplaceMeasure_real_Icc_eq hb hs.le μ,
      div_self (one_sub_exp_neg_div_pos hb hs).ne']

end TailStripsAndCDF

/-! ### Product truncated Laplace laws -/

section ProductLaw

/-- The product of independent symmetric truncated Laplace laws on `ι → ℝ` for a finite index
type `ι`. -/
def truncatedLaplacePiMeasure {ι : Type*} [Fintype ι] (μ b s : ι → ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun i ↦ truncatedLaplaceMeasure (μ i) (b i) (s i)

/-- Defining formula for `truncatedLaplacePiMeasure`. -/
theorem truncatedLaplacePiMeasure_def {ι : Type*} [Fintype ι] (μ b s : ι → ℝ) :
    truncatedLaplacePiMeasure μ b s =
      Measure.pi fun i ↦ truncatedLaplaceMeasure (μ i) (b i) (s i) := by
  rw [truncatedLaplacePiMeasure]

/-- `truncatedLaplacePiMeasure` is always a finite measure. -/
instance isFiniteMeasure_truncatedLaplacePiMeasure {ι : Type*} [Fintype ι] (μ b s : ι → ℝ) :
    IsFiniteMeasure (truncatedLaplacePiMeasure μ b s) := by
  rw [truncatedLaplacePiMeasure_def]
  infer_instance

/-- When every coordinate scale and truncation radius is positive, `truncatedLaplacePiMeasure` is
a probability measure. -/
theorem isProbabilityMeasure_truncatedLaplacePiMeasure {ι : Type*} [Fintype ι]
    {μ b s : ι → ℝ} (hb : ∀ i, 0 < b i) (hs : ∀ i, 0 < s i) :
    IsProbabilityMeasure (truncatedLaplacePiMeasure μ b s) := by
  have hcoord : ∀ i, IsProbabilityMeasure (truncatedLaplaceMeasure (μ i) (b i) (s i)) :=
    fun i ↦ isProbabilityMeasure_truncatedLaplaceMeasure (hb i) (hs i) (μ i)
  rw [truncatedLaplacePiMeasure_def]
  infer_instance

/-- Product-rectangle formula for `truncatedLaplacePiMeasure`. -/
@[simp]
theorem truncatedLaplacePiMeasure_pi {ι : Type*} [Fintype ι] (μ b s : ι → ℝ)
    (t : ι → Set ℝ) :
    truncatedLaplacePiMeasure μ b s (Set.univ.pi t) =
      ∏ i, truncatedLaplaceMeasure (μ i) (b i) (s i) (t i) := by
  rw [truncatedLaplacePiMeasure_def, Measure.pi_pi]

/-- Each coordinate evaluation is measure preserving from `truncatedLaplacePiMeasure` to the
corresponding marginal truncated Laplace law when all scales and radii are positive. -/
theorem measurePreserving_eval_truncatedLaplacePiMeasure {ι : Type*} [Fintype ι]
    {μ b s : ι → ℝ} (hb : ∀ i, 0 < b i) (hs : ∀ i, 0 < s i) (i : ι) :
    MeasurePreserving (Function.eval i) (truncatedLaplacePiMeasure μ b s)
      (truncatedLaplaceMeasure (μ i) (b i) (s i)) := by
  have hcoord : ∀ j, IsProbabilityMeasure (truncatedLaplaceMeasure (μ j) (b j) (s j)) :=
    fun j ↦ isProbabilityMeasure_truncatedLaplaceMeasure (hb j) (hs j) (μ j)
  rw [truncatedLaplacePiMeasure_def]
  exact measurePreserving_eval _ i

/-- When all scales and radii are positive, the `i`-th marginal of `truncatedLaplacePiMeasure` is
`truncatedLaplaceMeasure (μ i) (b i) (s i)`. -/
theorem truncatedLaplacePiMeasure_map_eval {ι : Type*} [Fintype ι] {μ b s : ι → ℝ}
    (hb : ∀ i, 0 < b i) (hs : ∀ i, 0 < s i) (i : ι) :
    (truncatedLaplacePiMeasure μ b s).map (Function.eval i) =
      truncatedLaplaceMeasure (μ i) (b i) (s i) :=
  (measurePreserving_eval_truncatedLaplacePiMeasure hb hs i).map_eq

/-- Translating a product truncated Laplace law adds the translation vector to its location
vector. -/
@[simp]
theorem truncatedLaplacePiMeasure_map_add_const {ι : Type*} [Fintype ι] (μ b s y : ι → ℝ) :
    (truncatedLaplacePiMeasure μ b s).map (· + y) =
      truncatedLaplacePiMeasure (μ + y) b s := by
  have hmap :
      (fun (x : ι → ℝ) (i : ι) ↦ x i + y i) = (· + y) := by
    ext x i
    rfl
  rw [truncatedLaplacePiMeasure_def, truncatedLaplacePiMeasure_def, ← hmap, Measure.pi_map_pi
    (fun i ↦ (measurable_add_const (y i)).aemeasurable)]
  congr 1
  ext1 i
  exact truncatedLaplaceMeasure_map_add_const (μ i) (y i) (b i) (s i)

/-- A sample from `truncatedLaplacePiMeasure μ b s` lies almost surely in the box
`∏ i, [μ i - s i, μ i + s i]`. -/
theorem ae_mem_Icc_truncatedLaplacePiMeasure {ι : Type*} [Fintype ι] (μ b s : ι → ℝ) :
    ∀ᵐ x ∂truncatedLaplacePiMeasure μ b s, ∀ i, x i ∈ Icc (μ i - s i) (μ i + s i) := by
  rw [truncatedLaplacePiMeasure_def, Filter.eventually_all]
  intro i
  exact Measure.tendsto_eval_ae_ae.eventually
    (ae_mem_Icc_truncatedLaplaceMeasure (μ i) (b i) (s i))

/-- The identity on `ι → ℝ` is integrable against `truncatedLaplacePiMeasure μ b s` for all
parameters. -/
theorem integrable_id_truncatedLaplacePiMeasure {ι : Type*} [Fintype ι] (μ b s : ι → ℝ) :
    Integrable id (truncatedLaplacePiMeasure μ b s) := by
  set C : ℝ := ∑ j : ι, (|μ j| + |s j|)
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine Integrable.of_bound aestronglyMeasurable_id C ?_
  filter_upwards [ae_mem_Icc_truncatedLaplacePiMeasure μ b s] with x hx
  rw [id_eq, pi_norm_le_iff_of_nonneg hC]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  have hxi := hx i
  have h_le : |μ i| + |s i| ≤ C :=
    Finset.single_le_sum (f := fun j ↦ |μ j| + |s j|)
      (fun j _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
  have h1 : -(|μ i| + |s i|) ≤ μ i - s i := by
    linarith [neg_abs_le (μ i), le_abs_self (s i)]
  have h2 : μ i + s i ≤ |μ i| + |s i| := by
    linarith [le_abs_self (μ i), le_abs_self (s i)]
  exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩

/-- **Mean vector of the product truncated Laplace law.** For positive coordinate scales and radii,
the Bochner expectation of `id` on `ι → ℝ` equals `μ`. -/
theorem integral_id_truncatedLaplacePiMeasure {ι : Type*} [Fintype ι] {μ b s : ι → ℝ}
    (hb : ∀ i, 0 < b i) (hs : ∀ i, 0 < s i) :
    ∫ x, x ∂truncatedLaplacePiMeasure μ b s = μ := by
  have hcoord : ∀ i, IsProbabilityMeasure (truncatedLaplaceMeasure (μ i) (b i) (s i)) :=
    fun i ↦ isProbabilityMeasure_truncatedLaplaceMeasure (hb i) (hs i) (μ i)
  have hint : ∀ i, Integrable (fun x : ι → ℝ ↦ x i) (truncatedLaplacePiMeasure μ b s) :=
    fun i ↦ by
      rw [truncatedLaplacePiMeasure_def]
      exact integrable_eval (integrable_id_truncatedLaplaceMeasure (μ i) (b i) (s i))
  ext i
  rw [eval_integral hint i, truncatedLaplacePiMeasure_def, integral_eval,
    integral_id_truncatedLaplaceMeasure (hb i) (hs i) (μ i)]

/-- **Total squared deviation bound for the product truncated Laplace law.** Unconditionally for all
`μ, b, s : ι → ℝ`, the expected squared `ℓ²` deviation from `μ` is at most `2 * ∑ i, (b i) ^ 2`. -/
theorem integral_sum_sq_sub_truncatedLaplacePiMeasure_le {ι : Type*} [Fintype ι]
    (μ b s : ι → ℝ) :
    ∫ x, ∑ i, (x i - μ i) ^ 2 ∂truncatedLaplacePiMeasure μ b s ≤ 2 * ∑ i, (b i) ^ 2 := by
  by_cases hpos : (∀ i, 0 < b i) ∧ (∀ i, 0 < s i)
  · obtain ⟨hb, hs⟩ := hpos
    have hcoord : ∀ i, IsProbabilityMeasure (truncatedLaplaceMeasure (μ i) (b i) (s i)) :=
      fun i ↦ isProbabilityMeasure_truncatedLaplaceMeasure (hb i) (hs i) (μ i)
    have hint : ∀ i, Integrable (fun x : ι → ℝ ↦ (x i - μ i) ^ 2)
        (truncatedLaplacePiMeasure μ b s) := fun i ↦ by
      rw [truncatedLaplacePiMeasure_def]
      refine integrable_comp_eval (f := fun y : ℝ ↦ (y - μ i) ^ 2)
        (μ := fun j ↦ truncatedLaplaceMeasure (μ j) (b j) (s j)) ?_
      simpa only [sq_abs] using integrable_pow_abs_sub_truncatedLaplaceMeasure (μ i) (b i) (s i) 2
    rw [integral_finsetSum Finset.univ (fun i _ ↦ hint i), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpush :
        ∫ x, (x i - μ i) ^ 2 ∂truncatedLaplacePiMeasure μ b s =
          ∫ y, (y - μ i) ^ 2 ∂truncatedLaplaceMeasure (μ i) (b i) (s i) := by
      rw [← truncatedLaplacePiMeasure_map_eval hb hs i,
        integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
    rw [hpush]
    exact integral_sq_sub_truncatedLaplaceMeasure_le (μ i) (b i) (s i)
  · have hzero_factor : ∃ i, truncatedLaplaceMeasure (μ i) (b i) (s i) = 0 := by
      rw [not_and_or] at hpos
      rcases hpos with hnb | hns
      · rw [not_forall] at hnb
        obtain ⟨i, hi⟩ := hnb
        exact ⟨i, truncatedLaplaceMeasure_of_nonpos_scale (not_lt.mp hi) (μ i) (s i)⟩
      · rw [not_forall] at hns
        obtain ⟨i, hi⟩ := hns
        exact ⟨i, truncatedLaplaceMeasure_of_nonpos_radius (not_lt.mp hi) (μ i) (b i)⟩
    obtain ⟨i₀, hi₀⟩ := hzero_factor
    have hpi0 : truncatedLaplacePiMeasure μ b s = 0 := by
      rw [← Measure.measure_univ_eq_zero, truncatedLaplacePiMeasure_def, Measure.pi_univ]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    rw [hpi0, integral_zero_measure]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ sq_nonneg (b i))

end ProductLaw

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- The standard truncated Laplace measure `truncatedLaplaceMeasure 0 1 1` is a probability
measure. -/
theorem truncatedLaplaceMeasure_zero_one_one_isProbability :
    IsProbabilityMeasure (truncatedLaplaceMeasure 0 1 1) :=
  isProbabilityMeasure_truncatedLaplaceMeasure zero_lt_one zero_lt_one 0

/-- Strict second-moment drop witness: `∫ y, y ^ 2 ∂truncatedLaplaceMeasure 0 1 1 < 2`. -/
theorem integral_sq_truncatedLaplaceMeasure_zero_one_one_lt_two :
    ∫ y, y ^ 2 ∂truncatedLaplaceMeasure 0 1 1 < 2 := by
  have h := integral_sq_sub_truncatedLaplaceMeasure_lt zero_lt_one zero_lt_one (0 : ℝ)
  simpa using h

/-- Separation witness: `truncatedLaplaceMeasure 0 1 1` differs from `laplaceMeasure 0 1` since it
assigns mass zero to `(1, ∞)` while `laplaceMeasure 0 1` assigns positive mass there. -/
theorem truncatedLaplaceMeasure_zero_one_one_ne_laplaceMeasure :
    truncatedLaplaceMeasure 0 1 1 ≠ laplaceMeasure 0 1 := by
  intro heq
  have hzero : truncatedLaplaceMeasure 0 1 1 (Ioi 1) = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_) (truncatedLaplaceMeasure_Icc_compl 0 1 1)
    simp only [mem_compl_iff, mem_Icc, zero_add, not_and, not_le]
    intro _
    exact mem_Ioi.mp hy
  have hpos : 0 < (laplaceMeasure 0 1).real (Ioi 1) := by
    rw [measureReal_Ioi_laplaceMeasure zero_lt_one (by norm_num)]
    positivity
  have hreal : (truncatedLaplaceMeasure 0 1 1).real (Ioi 1) = 0 := by
    rw [measureReal_def, hzero, ENNReal.toReal_zero]
  rw [heq] at hreal
  linarith

/-- Non-vacuity witness for the bivariate product truncated Laplace law on `Fin 2 → ℝ`. -/
theorem truncatedLaplacePiMeasure_finTwo_isProbability :
    IsProbabilityMeasure
      (truncatedLaplacePiMeasure (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1)) :=
  isProbabilityMeasure_truncatedLaplacePiMeasure (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)

end Witnesses

end ProbabilityTheory
