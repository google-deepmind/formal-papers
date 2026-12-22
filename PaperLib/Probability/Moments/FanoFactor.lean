module

public import PaperLib.Probability.Moments.SobolSensitivity.BhatiaDavis
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Variance

import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Fano Factor and Dispersion Regimes of Real-Valued Random Variables

This module develops the Fano factor (index of dispersion)
$F_\mu(X) = \mathrm{Var}_\mu(X) / \int_\Omega X\,\mathrm{d}\mu$ and the associated
underdispersion, equidispersion, and overdispersion regimes for real-valued random variables
under standard Lean axioms:

- `ProbabilityTheory.fanoFactor`: the variance-to-mean ratio
  $\mathrm{Var}_\mu(X) / \int_\Omega X\,\mathrm{d}\mu$, together with almost everywhere
  congruence, zero and constant normal forms, sign properties, homogeneous first-degree scalar
  rescaling (`fanoFactor (c • X) μ = c * fanoFactor X μ`), and pushforward invariance.
- `ProbabilityTheory.IsUnderdispersed`, `ProbabilityTheory.IsEquidispersed`, and
  `ProbabilityTheory.IsOverdispersed`: the three mutually exclusive dispersion regimes
  $F_\mu(X) < 1$, $F_\mu(X) = 1$, and $F_\mu(X) > 1$ (with `IsUnderdispersed` defined
  unconditionally so the three regimes form an exhaustive trichotomy, including nonpositive-mean
  and zero-measure degeneracies where $F_\mu(X) \le 0 < 1$), their variance-versus-mean
  characterizations for positive-mean random variables, and unit-interval $[0, 1]$
  underdispersion via the Bhatia–Davis inequality.
- Multiplicative bridges `ProbabilityTheory.fanoFactor_eq_integral_mul_sqCoeffOfVariation` and
  `ProbabilityTheory.fanoFactor_eq_integral_mul_coeffOfVariation_sq` linking `fanoFactor` to
  `sqCoeffOfVariation` and `coeffOfVariation`, and additive/convex-combination laws
  `ProbabilityTheory.IndepFun.fanoFactor_add` and
  `ProbabilityTheory.IndepFun.fanoFactor_add_eq_weighted_avg` preserving dispersion regimes
  under sums of independent square-integrable random variables.
- Concrete distribution benchmarks: exact equidispersion of `poissonMeasure r` for `0 < r`,
  overdispersion and underdispersion of rescaled Poisson laws, and exact Fano factor `1 - p`
  and strict underdispersion of `Ber(1, 0, p)` for `0 < p`.

## Main declarations

- `ProbabilityTheory.fanoFactor`, `ProbabilityTheory.fanoFactor_def`,
  `ProbabilityTheory.IsUnderdispersed`, `ProbabilityTheory.isUnderdispersed_iff`,
  `ProbabilityTheory.IsEquidispersed`, `ProbabilityTheory.isEquidispersed_iff`,
  `ProbabilityTheory.IsOverdispersed`, `ProbabilityTheory.isOverdispersed_iff`:
  Fano factor and dispersion regime predicates.
- `ProbabilityTheory.fanoFactor_congr`, `ProbabilityTheory.fanoFactor_zero`,
  `ProbabilityTheory.fanoFactor_zero_measure`, `ProbabilityTheory.fanoFactor_const`,
  `ProbabilityTheory.fanoFactor_function_const`,
  `ProbabilityTheory.fanoFactor_nonneg_of_integral_nonneg`,
  `ProbabilityTheory.fanoFactor_nonpos_of_integral_nonpos`,
  `ProbabilityTheory.fanoFactor_const_mul`, `ProbabilityTheory.fanoFactor_mul_const`,
  `ProbabilityTheory.fanoFactor_smul`, `ProbabilityTheory.fanoFactor_fun_neg`,
  `ProbabilityTheory.fanoFactor_neg`, `ProbabilityTheory.fanoFactor_map`,
  `ProbabilityTheory.fanoFactor_id_map`:
  algebraic, scaling, and pushforward properties of `fanoFactor`.
- `ProbabilityTheory.variance_eq_integral_mul_fanoFactor`,
  `ProbabilityTheory.sqCoeffOfVariation_eq_fanoFactor_div_integral`,
  `ProbabilityTheory.fanoFactor_eq_integral_mul_sqCoeffOfVariation`,
  `ProbabilityTheory.fanoFactor_eq_integral_mul_coeffOfVariation_sq`:
  exact identities relating `fanoFactor`, `variance`, `sqCoeffOfVariation`, and
  `coeffOfVariation`.
- `ProbabilityTheory.IsEquidispersed.integral_pos`,
  `ProbabilityTheory.IsEquidispersed.variance_eq_integral`,
  `ProbabilityTheory.IsOverdispersed.integral_pos`,
  `ProbabilityTheory.IsOverdispersed.integral_lt_variance`,
  `ProbabilityTheory.isUnderdispersed_iff_variance_lt`,
  `ProbabilityTheory.isEquidispersed_iff_variance_eq`,
  `ProbabilityTheory.isOverdispersed_iff_lt_variance`,
  `ProbabilityTheory.fanoFactor_le_one_sub_integral`,
  `ProbabilityTheory.isUnderdispersed_of_ae_Icc_zero_one`:
  positive-mean characterizations and unit-interval Bhatia–Davis underdispersion.
- `ProbabilityTheory.IndepFun.fanoFactor_add`,
  `ProbabilityTheory.IndepFun.fanoFactor_pi_add`,
  `ProbabilityTheory.IndepFun.fanoFactor_add_eq_weighted_avg`,
  `ProbabilityTheory.IndepFun.isEquidispersed_add`,
  `ProbabilityTheory.IndepFun.isOverdispersed_add`,
  `ProbabilityTheory.IndepFun.isUnderdispersed_add`:
  independent-sum formula and preservation of dispersion regimes.
- `ProbabilityTheory.fanoFactor_natCast_poissonMeasure`,
  `ProbabilityTheory.isEquidispersed_natCast_poissonMeasure`,
  `ProbabilityTheory.fanoFactor_id_map_cast_poissonMeasure`,
  `ProbabilityTheory.isEquidispersed_id_map_cast_poissonMeasure`,
  `ProbabilityTheory.fanoFactor_const_mul_poissonMeasure`,
  `ProbabilityTheory.isOverdispersed_const_mul_poissonMeasure`,
  `ProbabilityTheory.isUnderdispersed_const_mul_poissonMeasure`,
  `ProbabilityTheory.fanoFactor_id_bernoulliMeasure`,
  `ProbabilityTheory.isUnderdispersed_id_bernoulliMeasure`:
  Poisson, scaled Poisson, and Bernoulli dispersion benchmarks.

## References

* Antonio Di Crescenzo, Paola Paraggio, *Modelling the random spreading of fake news through a
  two-dimensional time-inhomogeneous birth-death process*, arXiv:2405.06123 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory
open scoped NNReal ProbabilityTheory unitInterval

namespace ProbabilityTheory

/-! ### Fano factor, dispersion regimes, and scaling algebra -/

section FanoFactor

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The Fano factor (index of dispersion)
$F_\mu(X) = \mathrm{Var}_\mu(X) / \int_\Omega X\,\mathrm{d}\mu$ of a real-valued random variable
`X` with respect to a measure `μ`. -/
noncomputable def fanoFactor (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  variance X μ / ∫ ω, X ω ∂μ

/-- Definitional unfolding of `fanoFactor`. -/
lemma fanoFactor_def (X : Ω → ℝ) (μ : Measure Ω) :
    fanoFactor X μ = variance X μ / ∫ ω, X ω ∂μ := by
  rfl

/-- A real-valued random variable `X` is underdispersed with respect to `μ` when its Fano factor
satisfies `fanoFactor X μ < 1`.

This predicate is defined unconditionally as `fanoFactor X μ < 1` so that `IsUnderdispersed`,
`IsEquidispersed`, and `IsOverdispersed` form an exhaustive trichotomy
(`isUnderdispersed_or_isEquidispersed_or_isOverdispersed`). Because `fanoFactor X μ ≤ 0` whenever
`∫ ω, X ω ∂μ ≤ 0` (including the zero measure, zero-mean, and negative-mean variables), those
degenerate cases satisfy `IsUnderdispersed X μ`; unlike `IsEquidispersed` and `IsOverdispersed`,
`IsUnderdispersed` does not imply `0 < ∫ ω, X ω ∂μ`. Combine it with `0 < ∫ ω, X ω ∂μ` when
positive-mean underdispersion (`variance X μ < ∫ ω, X ω ∂μ`) is desired (see
`isUnderdispersed_iff_variance_lt`). -/
def IsUnderdispersed (X : Ω → ℝ) (μ : Measure Ω) : Prop :=
  fanoFactor X μ < 1

/-- Definitional equivalence for `IsUnderdispersed`. -/
@[simp, grind =]
lemma isUnderdispersed_iff {X : Ω → ℝ} {μ : Measure Ω} :
    IsUnderdispersed X μ ↔ fanoFactor X μ < 1 := by
  rfl

/-- A real-valued random variable `X` is equidispersed with respect to `μ` when its Fano factor
satisfies `fanoFactor X μ = 1`. -/
def IsEquidispersed (X : Ω → ℝ) (μ : Measure Ω) : Prop :=
  fanoFactor X μ = 1

/-- Definitional equivalence for `IsEquidispersed`. -/
@[simp, grind =]
lemma isEquidispersed_iff {X : Ω → ℝ} {μ : Measure Ω} :
    IsEquidispersed X μ ↔ fanoFactor X μ = 1 := by
  rfl

/-- A real-valued random variable `X` is overdispersed with respect to `μ` when its Fano factor
satisfies `1 < fanoFactor X μ`. -/
def IsOverdispersed (X : Ω → ℝ) (μ : Measure Ω) : Prop :=
  1 < fanoFactor X μ

/-- Definitional equivalence for `IsOverdispersed`. -/
@[simp, grind =]
lemma isOverdispersed_iff {X : Ω → ℝ} {μ : Measure Ω} :
    IsOverdispersed X μ ↔ 1 < fanoFactor X μ := by
  rfl

/-- An underdispersed random variable is not equidispersed. -/
theorem IsUnderdispersed.not_isEquidispersed {X : Ω → ℝ} {μ : Measure Ω}
    (h : IsUnderdispersed X μ) : ¬ IsEquidispersed X μ := by
  rw [isUnderdispersed_iff] at h
  rw [isEquidispersed_iff]
  exact h.ne

/-- An underdispersed random variable is not overdispersed. -/
theorem IsUnderdispersed.not_isOverdispersed {X : Ω → ℝ} {μ : Measure Ω}
    (h : IsUnderdispersed X μ) : ¬ IsOverdispersed X μ := by
  rw [isUnderdispersed_iff] at h
  rw [isOverdispersed_iff]
  exact h.asymm

/-- An equidispersed random variable is not underdispersed. -/
theorem IsEquidispersed.not_isUnderdispersed {X : Ω → ℝ} {μ : Measure Ω}
    (h : IsEquidispersed X μ) : ¬ IsUnderdispersed X μ :=
  fun hu ↦ hu.not_isEquidispersed h

/-- An equidispersed random variable is not overdispersed. -/
theorem IsEquidispersed.not_isOverdispersed {X : Ω → ℝ} {μ : Measure Ω}
    (h : IsEquidispersed X μ) : ¬ IsOverdispersed X μ := by
  rw [isEquidispersed_iff] at h
  rw [isOverdispersed_iff, h]
  exact lt_irrefl 1

/-- An overdispersed random variable is not underdispersed. -/
theorem IsOverdispersed.not_isUnderdispersed {X : Ω → ℝ} {μ : Measure Ω}
    (h : IsOverdispersed X μ) : ¬ IsUnderdispersed X μ :=
  fun hu ↦ hu.not_isOverdispersed h

/-- An overdispersed random variable is not equidispersed. -/
theorem IsOverdispersed.not_isEquidispersed {X : Ω → ℝ} {μ : Measure Ω}
    (h : IsOverdispersed X μ) : ¬ IsEquidispersed X μ :=
  fun he ↦ he.not_isOverdispersed h

/-- Every real-valued random variable is either underdispersed, equidispersed, or overdispersed
(with nonpositive-mean and zero-measure degeneracies falling in the unconditional
`IsUnderdispersed` branch `fanoFactor X μ < 1`). -/
theorem isUnderdispersed_or_isEquidispersed_or_isOverdispersed (X : Ω → ℝ) (μ : Measure Ω) :
    IsUnderdispersed X μ ∨ IsEquidispersed X μ ∨ IsOverdispersed X μ := by
  simp only [isUnderdispersed_iff, isEquidispersed_iff, isOverdispersed_iff]
  exact lt_trichotomy (fanoFactor X μ) 1

/-- Almost everywhere equal random variables have equal Fano factors. -/
theorem fanoFactor_congr {μ : Measure Ω} {X Y : Ω → ℝ} (h : X =ᵐ[μ] Y) :
    fanoFactor X μ = fanoFactor Y μ := by
  rw [fanoFactor_def, fanoFactor_def, variance_congr h, integral_congr_ae h]

/-- Almost everywhere equal random variables share underdispersion. -/
theorem isUnderdispersed_congr {μ : Measure Ω} {X Y : Ω → ℝ} (h : X =ᵐ[μ] Y) :
    IsUnderdispersed X μ ↔ IsUnderdispersed Y μ := by
  rw [isUnderdispersed_iff, isUnderdispersed_iff, fanoFactor_congr h]

/-- Almost everywhere equal random variables share equidispersion. -/
theorem isEquidispersed_congr {μ : Measure Ω} {X Y : Ω → ℝ} (h : X =ᵐ[μ] Y) :
    IsEquidispersed X μ ↔ IsEquidispersed Y μ := by
  rw [isEquidispersed_iff, isEquidispersed_iff, fanoFactor_congr h]

/-- Almost everywhere equal random variables share overdispersion. -/
theorem isOverdispersed_congr {μ : Measure Ω} {X Y : Ω → ℝ} (h : X =ᵐ[μ] Y) :
    IsOverdispersed X μ ↔ IsOverdispersed Y μ := by
  rw [isOverdispersed_iff, isOverdispersed_iff, fanoFactor_congr h]

/-- The Fano factor of the zero random variable vanishes. -/
@[simp, grind =]
theorem fanoFactor_zero (μ : Measure Ω) :
    fanoFactor (0 : Ω → ℝ) μ = 0 := by
  simp [fanoFactor_def]

/-- The Fano factor with respect to the zero measure vanishes. -/
@[simp, grind =]
theorem fanoFactor_zero_measure (X : Ω → ℝ) :
    fanoFactor X (0 : Measure Ω) = 0 := by
  simp [fanoFactor_def]

private lemma variance_fun_const_prob {μ : Measure Ω} [IsProbabilityMeasure μ] (c : ℝ) :
    variance (fun _ : Ω ↦ c) μ = 0 := by
  rw [variance_eq_integral aemeasurable_const]
  simp

/-- On a probability space, the Fano factor of a constant random variable vanishes. -/
@[simp]
theorem fanoFactor_const {μ : Measure Ω} [IsProbabilityMeasure μ] (c : ℝ) :
    fanoFactor (fun _ : Ω ↦ c) μ = 0 := by
  rw [fanoFactor_def, variance_fun_const_prob, zero_div]

/-- On a probability space, `fanoFactor` of `Function.const Ω c` vanishes. -/
@[simp, grind =]
theorem fanoFactor_function_const {μ : Measure Ω} [IsProbabilityMeasure μ] (c : ℝ) :
    fanoFactor (Function.const Ω c) μ = 0 :=
  fanoFactor_const c

/-- When `0 ≤ ∫ ω, X ω ∂μ`, the Fano factor is nonnegative. -/
theorem fanoFactor_nonneg_of_integral_nonneg {X : Ω → ℝ} {μ : Measure Ω}
    (h : 0 ≤ ∫ ω, X ω ∂μ) :
    0 ≤ fanoFactor X μ :=
  div_nonneg (variance_nonneg X μ) h

/-- When `∫ ω, X ω ∂μ ≤ 0`, the Fano factor is nonpositive. -/
theorem fanoFactor_nonpos_of_integral_nonpos {X : Ω → ℝ} {μ : Measure Ω}
    (h : ∫ ω, X ω ∂μ ≤ 0) :
    fanoFactor X μ ≤ 0 :=
  div_nonpos_of_nonneg_of_nonpos (variance_nonneg X μ) h

/-- Homogeneous first-degree rescaling of `fanoFactor` under left scalar multiplication. -/
theorem fanoFactor_const_mul (c : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    fanoFactor (fun ω ↦ c * X ω) μ = c * fanoFactor X μ := by
  by_cases hc : c = 0
  · simp [hc, fanoFactor_def]
  · rw [fanoFactor_def, fanoFactor_def, variance_const_mul, integral_const_mul, sq, mul_assoc,
      mul_div_mul_left _ _ hc, mul_div_assoc]

/-- Homogeneous first-degree rescaling of `fanoFactor` under right scalar multiplication. -/
theorem fanoFactor_mul_const (c : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    fanoFactor (fun ω ↦ X ω * c) μ = fanoFactor X μ * c := by
  simp_rw [mul_comm _ c]
  exact fanoFactor_const_mul c X μ

/-- Homogeneous first-degree rescaling of `fanoFactor` under pointwise scalar action `c • X`. -/
@[simp, grind =]
theorem fanoFactor_smul (c : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    fanoFactor (c • X) μ = c * fanoFactor X μ :=
  fanoFactor_const_mul c X μ

/-- Pointwise negation reverses the sign of `fanoFactor`. -/
@[simp]
theorem fanoFactor_fun_neg (X : Ω → ℝ) (μ : Measure Ω) :
    fanoFactor (fun ω ↦ -X ω) μ = -fanoFactor X μ := by
  simpa using fanoFactor_const_mul (-1) X μ

/-- Negating a random variable reverses the sign of `fanoFactor`. -/
@[simp, grind =]
theorem fanoFactor_neg (X : Ω → ℝ) (μ : Measure Ω) :
    fanoFactor (-X) μ = -fanoFactor X μ :=
  fanoFactor_fun_neg X μ

/-- Pushforward invariance of `fanoFactor` along a measurable map. -/
theorem fanoFactor_map {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} {Y : Ω' → Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X (ν.map Y)) (hY : AEMeasurable Y ν) :
    fanoFactor X (ν.map Y) = fanoFactor (X ∘ Y) ν := by
  rw [fanoFactor_def, fanoFactor_def, variance_map hX hY,
    integral_map hY hX.aestronglyMeasurable]
  rfl

/-- The Fano factor of `id` under the pushforward law `μ.map X` equals `fanoFactor X μ`. -/
theorem fanoFactor_id_map {X : Ω → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ) :
    fanoFactor id (μ.map X) = fanoFactor X μ :=
  fanoFactor_map aemeasurable_id hX

end FanoFactor

/-! ### Bridges to variance and coefficients of variation -/

section CoeffOfVariationBridge

variable {Ω : Type*} [MeasurableSpace Ω]

/-- When `∫ ω, X ω ∂μ ≠ 0`, the variance factors as `(∫ ω, X ω ∂μ) * fanoFactor X μ`. -/
theorem variance_eq_integral_mul_fanoFactor {X : Ω → ℝ} {μ : Measure Ω}
    (h : ∫ ω, X ω ∂μ ≠ 0) :
    variance X μ = (∫ ω, X ω ∂μ) * fanoFactor X μ := by
  rw [fanoFactor_def, mul_div_cancel₀ _ h]

/-- The squared coefficient of variation equals the Fano factor divided by the expectation. -/
theorem sqCoeffOfVariation_eq_fanoFactor_div_integral (X : Ω → ℝ) (μ : Measure Ω) :
    PaperLib.ProbabilityTheory.sqCoeffOfVariation X μ = fanoFactor X μ / ∫ ω, X ω ∂μ := by
  rw [PaperLib.ProbabilityTheory.sqCoeffOfVariation_def, fanoFactor_def, div_div, ← sq]

/-- When `∫ ω, X ω ∂μ ≠ 0`, the Fano factor equals the expectation times the squared coefficient
of variation. -/
theorem fanoFactor_eq_integral_mul_sqCoeffOfVariation {X : Ω → ℝ} {μ : Measure Ω}
    (h : ∫ ω, X ω ∂μ ≠ 0) :
    fanoFactor X μ = (∫ ω, X ω ∂μ) * PaperLib.ProbabilityTheory.sqCoeffOfVariation X μ := by
  rw [fanoFactor_def, PaperLib.ProbabilityTheory.sqCoeffOfVariation_def, sq, ← mul_div_assoc,
    mul_div_mul_left _ _ h]

/-- When `∫ ω, X ω ∂μ ≠ 0`, the Fano factor equals `(∫ ω, X ω ∂μ) * coeffOfVariation X μ ^ 2`. -/
theorem fanoFactor_eq_integral_mul_coeffOfVariation_sq {X : Ω → ℝ} {μ : Measure Ω}
    (h : ∫ ω, X ω ∂μ ≠ 0) :
    fanoFactor X μ = (∫ ω, X ω ∂μ) * PaperLib.ProbabilityTheory.coeffOfVariation X μ ^ 2 := by
  rw [PaperLib.ProbabilityTheory.coeffOfVariation_sq,
    fanoFactor_eq_integral_mul_sqCoeffOfVariation h]

end CoeffOfVariationBridge

/-! ### Positive-mean characterizations and unit-interval underdispersion -/

section DispersionRegimes

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Every equidispersed random variable has strictly positive expectation. -/
theorem IsEquidispersed.integral_pos {X : Ω → ℝ} {μ : Measure Ω}
    (h : IsEquidispersed X μ) :
    0 < ∫ ω, X ω ∂μ := by
  by_contra hle
  push Not at hle
  have hnp : fanoFactor X μ ≤ 0 := fanoFactor_nonpos_of_integral_nonpos hle
  rw [isEquidispersed_iff] at h
  linarith

/-- Every equidispersed random variable has variance equal to its expectation. -/
theorem IsEquidispersed.variance_eq_integral {X : Ω → ℝ} {μ : Measure Ω}
    (h : IsEquidispersed X μ) :
    variance X μ = ∫ ω, X ω ∂μ := by
  have hpos := h.integral_pos
  rw [variance_eq_integral_mul_fanoFactor hpos.ne', isEquidispersed_iff.mp h, mul_one]

/-- Every overdispersed random variable has strictly positive expectation. -/
theorem IsOverdispersed.integral_pos {X : Ω → ℝ} {μ : Measure Ω}
    (h : IsOverdispersed X μ) :
    0 < ∫ ω, X ω ∂μ := by
  by_contra hle
  push Not at hle
  have hnp : fanoFactor X μ ≤ 0 := fanoFactor_nonpos_of_integral_nonpos hle
  rw [isOverdispersed_iff] at h
  linarith

/-- Every overdispersed random variable has variance strictly exceeding its expectation. -/
theorem IsOverdispersed.integral_lt_variance {X : Ω → ℝ} {μ : Measure Ω}
    (h : IsOverdispersed X μ) :
    ∫ ω, X ω ∂μ < variance X μ := by
  have hpos := h.integral_pos
  rw [isOverdispersed_iff, fanoFactor_def, one_lt_div hpos] at h
  exact h

/-- When `0 < ∫ ω, X ω ∂μ`, underdispersion is equivalent to `variance X μ < ∫ ω, X ω ∂μ`. -/
theorem isUnderdispersed_iff_variance_lt {X : Ω → ℝ} {μ : Measure Ω}
    (h : 0 < ∫ ω, X ω ∂μ) :
    IsUnderdispersed X μ ↔ variance X μ < ∫ ω, X ω ∂μ := by
  rw [isUnderdispersed_iff, fanoFactor_def, div_lt_one h]

/-- When `0 < ∫ ω, X ω ∂μ`, equidispersion is equivalent to `variance X μ = ∫ ω, X ω ∂μ`. -/
theorem isEquidispersed_iff_variance_eq {X : Ω → ℝ} {μ : Measure Ω}
    (h : 0 < ∫ ω, X ω ∂μ) :
    IsEquidispersed X μ ↔ variance X μ = ∫ ω, X ω ∂μ := by
  rw [isEquidispersed_iff, fanoFactor_def, div_eq_one_iff_eq h.ne']

/-- When `0 < ∫ ω, X ω ∂μ`, overdispersion is equivalent to `∫ ω, X ω ∂μ < variance X μ`. -/
theorem isOverdispersed_iff_lt_variance {X : Ω → ℝ} {μ : Measure Ω}
    (h : 0 < ∫ ω, X ω ∂μ) :
    IsOverdispersed X μ ↔ ∫ ω, X ω ∂μ < variance X μ := by
  rw [isOverdispersed_iff, fanoFactor_def, one_lt_div h]

/-- **Unit-interval Fano factor bound**: for an almost everywhere `[0, 1]`-valued measurable
random variable `P` with positive expectation on a probability space,
`fanoFactor P μ ≤ 1 - ∫ ω, P ω ∂μ`. -/
theorem fanoFactor_le_one_sub_integral {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Ω → ℝ}
    (hP : AEMeasurable P μ) (hbdd : ∀ᵐ ω ∂μ, 0 ≤ P ω ∧ P ω ≤ 1)
    (hpos : 0 < ∫ ω, P ω ∂μ) :
    fanoFactor P μ ≤ 1 - ∫ ω, P ω ∂μ := by
  rw [fanoFactor_def, div_le_iff₀ hpos, mul_comm]
  exact PaperLib.ProbabilityTheory.variance_le_integral_mul_one_sub hP hbdd

/-- Every almost everywhere `[0, 1]`-valued measurable random variable with positive expectation
on a probability space is strictly underdispersed. -/
theorem isUnderdispersed_of_ae_Icc_zero_one {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Ω → ℝ}
    (hP : AEMeasurable P μ) (hbdd : ∀ᵐ ω ∂μ, 0 ≤ P ω ∧ P ω ≤ 1)
    (hpos : 0 < ∫ ω, P ω ∂μ) :
    IsUnderdispersed P μ := by
  rw [isUnderdispersed_iff]
  linarith [fanoFactor_le_one_sub_integral hP hbdd hpos]

end DispersionRegimes

/-! ### Fano factor of sums of independent square-integrable random variables -/

section IndependentSums

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Fano factor of an independent sum**: for independent square-integrable random variables
`X` and `Y` on a finite measure space,
`fanoFactor (fun ω ↦ X ω + Y ω) μ = (variance X μ + variance Y μ) / (∫ X ∂μ + ∫ Y ∂μ)`. -/
theorem IndepFun.fanoFactor_add [IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (hXY : X ⟂ᵢ[μ] Y) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    fanoFactor (fun ω ↦ X ω + Y ω) μ =
      (variance X μ + variance Y μ) / (∫ ω, X ω ∂μ + ∫ ω, Y ω ∂μ) := by
  rw [fanoFactor_def, hXY.variance_fun_add hX hY,
    integral_add (hX.integrable one_le_two) (hY.integrable one_le_two)]

/-- Pointwise-sum variant of `IndepFun.fanoFactor_add` for `X + Y`. -/
theorem IndepFun.fanoFactor_pi_add [IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (hXY : X ⟂ᵢ[μ] Y) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    fanoFactor (X + Y) μ =
      (variance X μ + variance Y μ) / (∫ ω, X ω ∂μ + ∫ ω, Y ω ∂μ) :=
  hXY.fanoFactor_add hX hY

/-- When both expectations are nonzero, the Fano factor of an independent sum is the
expectation-weighted combination of the individual Fano factors. -/
theorem IndepFun.fanoFactor_add_eq_weighted_avg [IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (hXY : X ⟂ᵢ[μ] Y) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hmX : ∫ ω, X ω ∂μ ≠ 0) (hmY : ∫ ω, Y ω ∂μ ≠ 0) :
    fanoFactor (fun ω ↦ X ω + Y ω) μ =
      ((∫ ω, X ω ∂μ) * fanoFactor X μ + (∫ ω, Y ω ∂μ) * fanoFactor Y μ) /
        (∫ ω, X ω ∂μ + ∫ ω, Y ω ∂μ) := by
  rw [hXY.fanoFactor_add hX hY, variance_eq_integral_mul_fanoFactor hmX,
    variance_eq_integral_mul_fanoFactor hmY]

/-- The sum of two independent square-integrable equidispersed random variables on a finite
measure space is equidispersed. -/
theorem IndepFun.isEquidispersed_add [IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (hXY : X ⟂ᵢ[μ] Y) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hXe : IsEquidispersed X μ) (hYe : IsEquidispersed Y μ) :
    IsEquidispersed (fun ω ↦ X ω + Y ω) μ := by
  have hsum : 0 < ∫ ω, X ω ∂μ + ∫ ω, Y ω ∂μ :=
    add_pos hXe.integral_pos hYe.integral_pos
  rw [isEquidispersed_iff, hXY.fanoFactor_add hX hY, hXe.variance_eq_integral,
    hYe.variance_eq_integral, div_self hsum.ne']

/-- The sum of two independent square-integrable overdispersed random variables on a finite
measure space is overdispersed. -/
theorem IndepFun.isOverdispersed_add [IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (hXY : X ⟂ᵢ[μ] Y) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hXo : IsOverdispersed X μ) (hYo : IsOverdispersed Y μ) :
    IsOverdispersed (fun ω ↦ X ω + Y ω) μ := by
  have hsum : 0 < ∫ ω, X ω ∂μ + ∫ ω, Y ω ∂μ :=
    add_pos hXo.integral_pos hYo.integral_pos
  rw [isOverdispersed_iff, hXY.fanoFactor_add hX hY, one_lt_div hsum]
  exact add_lt_add hXo.integral_lt_variance hYo.integral_lt_variance

/-- The sum of two independent square-integrable positive-mean underdispersed random variables
on a finite measure space is underdispersed. -/
theorem IndepFun.isUnderdispersed_add [IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (hXY : X ⟂ᵢ[μ] Y) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hmX : 0 < ∫ ω, X ω ∂μ) (hmY : 0 < ∫ ω, Y ω ∂μ)
    (hXu : IsUnderdispersed X μ) (hYu : IsUnderdispersed Y μ) :
    IsUnderdispersed (fun ω ↦ X ω + Y ω) μ := by
  have hsum : 0 < ∫ ω, X ω ∂μ + ∫ ω, Y ω ∂μ := add_pos hmX hmY
  rw [isUnderdispersed_iff, hXY.fanoFactor_add hX hY, div_lt_one hsum]
  exact add_lt_add ((isUnderdispersed_iff_variance_lt hmX).mp hXu)
    ((isUnderdispersed_iff_variance_lt hmY).mp hYu)

end IndependentSums

/-! ### Poisson, scaled Poisson, and Bernoulli dispersion benchmarks -/

section Benchmarks

/-- **Poisson equidispersion**: for any positive rate `0 < r`, the real cast of a
`poissonMeasure r` count variable has Fano factor equal to `1`. -/
theorem fanoFactor_natCast_poissonMeasure {r : ℝ≥0} (hr : 0 < r) :
    fanoFactor (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) = 1 := by
  rw [fanoFactor_def, TauCeti.Probability.variance_natCast_poissonMeasure,
    TauCeti.Probability.integral_natCast_poissonMeasure]
  exact div_self (NNReal.coe_ne_zero.mpr hr.ne')

/-- For any positive rate `0 < r`, `poissonMeasure r` is equidispersed. -/
theorem isEquidispersed_natCast_poissonMeasure {r : ℝ≥0} (hr : 0 < r) :
    IsEquidispersed (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) := by
  rw [isEquidispersed_iff, fanoFactor_natCast_poissonMeasure hr]

/-- For any positive rate `0 < r`, the real-valued Poisson law `Po(ℝ, r)` has Fano factor `1`. -/
theorem fanoFactor_id_map_cast_poissonMeasure {r : ℝ≥0} (hr : 0 < r) :
    fanoFactor id Po(ℝ, r) = 1 := by
  rw [fanoFactor_def, TauCeti.Probability.variance_id_map_cast_poissonMeasure]
  simp only [id_eq, TauCeti.Probability.integral_id_map_cast_poissonMeasure]
  exact div_self (NNReal.coe_ne_zero.mpr hr.ne')

/-- For any positive rate `0 < r`, the real-valued Poisson law `Po(ℝ, r)` is equidispersed. -/
theorem isEquidispersed_id_map_cast_poissonMeasure {r : ℝ≥0} (hr : 0 < r) :
    IsEquidispersed id Po(ℝ, r) := by
  rw [isEquidispersed_iff, fanoFactor_id_map_cast_poissonMeasure hr]

/-- Rescaling a positive-rate Poisson variable by `c` yields exact Fano factor `c`. -/
theorem fanoFactor_const_mul_poissonMeasure {r : ℝ≥0} (hr : 0 < r) (c : ℝ) :
    fanoFactor (fun n : ℕ ↦ c * (n : ℝ)) (poissonMeasure r) = c := by
  rw [fanoFactor_const_mul, fanoFactor_natCast_poissonMeasure hr, mul_one]

/-- **Scaled Poisson overdispersion**: for `0 < r` and `1 < c`, `n ↦ c * n` under
`poissonMeasure r` is overdispersed. -/
theorem isOverdispersed_const_mul_poissonMeasure {r : ℝ≥0} (hr : 0 < r) {c : ℝ} (hc : 1 < c) :
    IsOverdispersed (fun n : ℕ ↦ c * (n : ℝ)) (poissonMeasure r) := by
  rw [isOverdispersed_iff, fanoFactor_const_mul_poissonMeasure hr]
  exact hc

/-- For `0 < r` and `c < 1`, `n ↦ c * n` under `poissonMeasure r` satisfies `IsUnderdispersed`
(positive-mean underdispersion corresponds to `0 < c` and `c < 1`, whereas `c ≤ 0` falls in the
nonpositive-mean branch `fanoFactor ≤ 0 < 1`). -/
theorem isUnderdispersed_const_mul_poissonMeasure {r : ℝ≥0} (hr : 0 < r) {c : ℝ} (hc : c < 1) :
    IsUnderdispersed (fun n : ℕ ↦ c * (n : ℝ)) (poissonMeasure r) := by
  rw [isUnderdispersed_iff, fanoFactor_const_mul_poissonMeasure hr]
  exact hc

/-- **Bernoulli Fano factor**: for any `p : unitInterval` with `0 < p`, the standard Bernoulli law
`Ber(1, 0, p)` has Fano factor `1 - p`. -/
theorem fanoFactor_id_bernoulliMeasure {p : unitInterval} (hp0 : 0 < (p : ℝ)) :
    fanoFactor id Ber((1 : ℝ), 0, p) = 1 - (p : ℝ) := by
  rw [fanoFactor_def, TauCeti.Probability.variance_id_bernoulliMeasure]
  simp only [id_eq, TauCeti.Probability.integral_id_bernoulliMeasure]
  exact mul_div_cancel_left₀ (1 - (p : ℝ)) hp0.ne'

/-- **Bernoulli underdispersion**: for any `p : unitInterval` with `0 < p`, the standard Bernoulli
law `Ber(1, 0, p)` is strictly underdispersed. -/
theorem isUnderdispersed_id_bernoulliMeasure {p : unitInterval} (hp0 : 0 < (p : ℝ)) :
    IsUnderdispersed id Ber((1 : ℝ), 0, p) := by
  rw [isUnderdispersed_iff, fanoFactor_id_bernoulliMeasure hp0]
  linarith

end Benchmarks

end ProbabilityTheory
