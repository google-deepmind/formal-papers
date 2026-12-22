module

public import TauCeti.Probability.Distributions.Uniform.Basic

import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Coefficient of Variation, Bhatia–Davis Inequality, and Unit-Interval Sharpness

This module develops the squared and unsquared coefficients of variation of real-valued random
variables together with the Bhatia–Davis and Popoviciu bounded-variance inequalities, their almost
everywhere two-point equality characterizations, unit-interval $[0, 1]$ specializations, monotone
relative-error envelopes, and concrete Bernoulli attainment versus uniform strictness witnesses:

- `PaperLib.ProbabilityTheory.sqCoeffOfVariation` and `PaperLib.ProbabilityTheory.coeffOfVariation`:
  the squared coefficient of variation
  $\delta^2_\mu(X) = \mathrm{Var}_\mu(X) / (\mathbb{E}_\mu[X])^2$ and the coefficient of
  variation $\delta_\mu(X) = \sqrt{\mathrm{Var}_\mu(X)} / \mathbb{E}_\mu[X]$, with congruence,
  zero/constant `@[simp, grind =]` normal forms, nonnegativity, square and square-root identities,
  and nonzero/positive scaling invariance.
- Bounded-support mean enclosure `PaperLib.ProbabilityTheory.integral_mem_Icc_of_ae_Icc`, the exact
  Bhatia–Davis integral defect identity
  `PaperLib.ProbabilityTheory.sub_mul_sub_sub_variance_eq_integral`
  ($(M - \mathbb{E}_\mu[X])(\mathbb{E}_\mu[X] - m) - \mathrm{Var}_\mu(X) =
  \int (M - X)(X - m)\,\mathrm{d}\mu$), the almost everywhere two-point equality characterization
  `PaperLib.ProbabilityTheory.variance_eq_sub_mul_sub_iff` for Mathlib's Bhatia–Davis bound
  `ProbabilityTheory.variance_le_sub_mul_sub`, and the midpoint-mean two-point equality
  characterization `PaperLib.ProbabilityTheory.variance_eq_sq_sub_div_four_iff` for Mathlib's
  Popoviciu inequality `ProbabilityTheory.variance_le_sq_of_bounded`.
- Unit-interval $[0, 1]$ specializations
  `PaperLib.ProbabilityTheory.variance_le_integral_mul_one_sub`,
  `PaperLib.ProbabilityTheory.variance_le_one_div_four`,
  `PaperLib.ProbabilityTheory.variance_eq_integral_mul_one_sub_iff`,
  `PaperLib.ProbabilityTheory.sqCoeffOfVariation_le_one_sub_div`,
  `PaperLib.ProbabilityTheory.coeffOfVariation_le_sqrt_one_sub_div`, and strict decrease
  `PaperLib.ProbabilityTheory.strictAntiOn_one_sub_div` of $u \mapsto (1 - u) / u$ on $(0, \infty)$.
- Concrete sharpness and strictness witnesses: two-point Bernoulli laws `Ber(M, m, p)` attaining
  exact Bhatia–Davis and unit-interval coefficient of variation bounds for every $p \in (0, 1)$,
  contrasted against strict inequality on `TauCeti.Probability.uniformMeasure 0 1`
  ($\mathrm{Var}(U) = 1/12 < 1/4$ and $\delta^2(U) = 1/3 < 1$).

## Main declarations

- `PaperLib.ProbabilityTheory.sqCoeffOfVariation`, `PaperLib.ProbabilityTheory.coeffOfVariation`,
  `PaperLib.ProbabilityTheory.sqCoeffOfVariation_def`,
  `PaperLib.ProbabilityTheory.coeffOfVariation_def`,
  `PaperLib.ProbabilityTheory.sqCoeffOfVariation_congr`,
  `PaperLib.ProbabilityTheory.coeffOfVariation_congr`,
  `PaperLib.ProbabilityTheory.sqCoeffOfVariation_zero`,
  `PaperLib.ProbabilityTheory.coeffOfVariation_zero`,
  `PaperLib.ProbabilityTheory.sqCoeffOfVariation_zero_measure`,
  `PaperLib.ProbabilityTheory.coeffOfVariation_zero_measure`,
  `PaperLib.ProbabilityTheory.sqCoeffOfVariation_const`,
  `PaperLib.ProbabilityTheory.coeffOfVariation_const`,
  `PaperLib.ProbabilityTheory.sqCoeffOfVariation_function_const`,
  `PaperLib.ProbabilityTheory.coeffOfVariation_function_const`,
  `PaperLib.ProbabilityTheory.sqCoeffOfVariation_nonneg`,
  `PaperLib.ProbabilityTheory.coeffOfVariation_nonneg_of_integral_nonneg`,
  `PaperLib.ProbabilityTheory.coeffOfVariation_sq`,
  `PaperLib.ProbabilityTheory.sqrt_sqCoeffOfVariation`,
  `PaperLib.ProbabilityTheory.sqCoeffOfVariation_const_mul`,
  `PaperLib.ProbabilityTheory.coeffOfVariation_const_mul`,
  `PaperLib.ProbabilityTheory.coeffOfVariation_const_mul_of_neg`,
  `PaperLib.ProbabilityTheory.sqCoeffOfVariation_fun_neg`,
  `PaperLib.ProbabilityTheory.coeffOfVariation_fun_neg`,
  `PaperLib.ProbabilityTheory.sqCoeffOfVariation_neg`,
  `PaperLib.ProbabilityTheory.coeffOfVariation_neg`:
  coefficients of variation and their algebraic and scaling API.
- `PaperLib.ProbabilityTheory.integral_mem_Icc_of_ae_Icc`,
  `PaperLib.ProbabilityTheory.sub_mul_sub_sub_variance_eq_integral`,
  `PaperLib.ProbabilityTheory.variance_eq_sub_mul_sub_iff`,
  `PaperLib.ProbabilityTheory.variance_eq_sq_sub_div_four_iff`:
  Bhatia–Davis defect identity and two-point equality characterizations complementing Mathlib's
  `MeasureTheory.memLp_of_bounded`, `ProbabilityTheory.variance_le_sub_mul_sub`, and
  `ProbabilityTheory.variance_le_sq_of_bounded`.
- `PaperLib.ProbabilityTheory.variance_le_integral_mul_one_sub`,
  `PaperLib.ProbabilityTheory.variance_le_one_div_four`,
  `PaperLib.ProbabilityTheory.variance_eq_integral_mul_one_sub_iff`,
  `PaperLib.ProbabilityTheory.sqCoeffOfVariation_le_one_sub_div`,
  `PaperLib.ProbabilityTheory.coeffOfVariation_le_sqrt_one_sub_div`,
  `PaperLib.ProbabilityTheory.strictAntiOn_one_sub_div`:
  unit-interval variance and coefficient of variation bounds and envelope monotonicity.
- `PaperLib.ProbabilityTheory.ae_Icc_bernoulliMeasure`,
  `PaperLib.ProbabilityTheory.integral_id_bernoulliMeasure_twoPoint`,
  `PaperLib.ProbabilityTheory.variance_id_bernoulliMeasure_twoPoint`,
  `PaperLib.ProbabilityTheory.variance_id_bernoulliMeasure_eq_sub_mul_sub`,
  `PaperLib.ProbabilityTheory.sqCoeffOfVariation_id_bernoulliMeasure`,
  `PaperLib.ProbabilityTheory.coeffOfVariation_id_bernoulliMeasure`,
  `PaperLib.ProbabilityTheory.exists_bernoulli_sqCoeffOfVariation_eq`,
  `PaperLib.ProbabilityTheory.ae_Icc_uniformMeasure_zero_one`,
  `PaperLib.ProbabilityTheory.variance_id_uniformMeasure_zero_one`,
  `PaperLib.ProbabilityTheory.variance_id_uniformMeasure_zero_one_lt_one_div_four`,
  `PaperLib.ProbabilityTheory.variance_id_uniformMeasure_zero_one_lt_bhatia_davis`,
  `PaperLib.ProbabilityTheory.sqCoeffOfVariation_id_uniformMeasure_zero_one`,
  `PaperLib.ProbabilityTheory.sqCoeffOfVariation_id_uniformMeasure_zero_one_lt`:
  two-point Bernoulli sharpness and standard uniform strictness witnesses.

## References

- R. Bhatia and C. Davis, *A Better Bound on the Variance*, The American Mathematical Monthly
  (2000), `doi:10.1080/00029890.2000.12005203`.
- I. M. Sobol', *Global sensitivity indices for nonlinear mathematical models and their Monte
  Carlo estimates*, Mathematics and Computers in Simulation (2001),
  `doi:10.1016/s0378-4754(00)00270-6`.
- S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013, `doi:10.1093/acprof:oso/9780199535255.001.0001`.
- O. Kallenberg, *Foundations of Modern Probability*, Springer, 2021,
  `doi:10.1007/978-3-030-61871-1`.
* Michael Merritt, Alen Alexanderian, Pierre Gremaud, *Global sensitivity analysis of rare event
  probabilities*, arXiv:2110.13974 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set _root_.ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory unitInterval

namespace PaperLib.ProbabilityTheory

/-! ### Squared and unsquared coefficients of variation -/

section CoeffOfVariation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The squared coefficient of variation
$\delta^2_\mu(X) = \mathrm{Var}_\mu(X) / (\int_\Omega X\,\mathrm{d}\mu)^2$ of a real-valued random
variable `X` with respect to a measure `μ`. -/
noncomputable def sqCoeffOfVariation (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  variance X μ / (∫ ω, X ω ∂μ) ^ 2

/-- The coefficient of variation
$\delta_\mu(X) = \sqrt{\mathrm{Var}_\mu(X)} / \int_\Omega X\,\mathrm{d}\mu$ of a real-valued random
variable `X` with respect to a measure `μ`. -/
noncomputable def coeffOfVariation (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  √(variance X μ) / ∫ ω, X ω ∂μ

/-- Definitional unfolding of `sqCoeffOfVariation`. -/
lemma sqCoeffOfVariation_def (X : Ω → ℝ) (μ : Measure Ω) :
    sqCoeffOfVariation X μ = variance X μ / (∫ ω, X ω ∂μ) ^ 2 := by
  rfl

/-- Definitional unfolding of `coeffOfVariation`. -/
lemma coeffOfVariation_def (X : Ω → ℝ) (μ : Measure Ω) :
    coeffOfVariation X μ = √(variance X μ) / ∫ ω, X ω ∂μ := by
  rfl

/-- Almost everywhere equal random variables have equal squared coefficients of variation. -/
theorem sqCoeffOfVariation_congr {μ : Measure Ω} {X Y : Ω → ℝ} (h : X =ᵐ[μ] Y) :
    sqCoeffOfVariation X μ = sqCoeffOfVariation Y μ := by
  rw [sqCoeffOfVariation_def, sqCoeffOfVariation_def, variance_congr h, integral_congr_ae h]

/-- Almost everywhere equal random variables have equal coefficients of variation. -/
theorem coeffOfVariation_congr {μ : Measure Ω} {X Y : Ω → ℝ} (h : X =ᵐ[μ] Y) :
    coeffOfVariation X μ = coeffOfVariation Y μ := by
  rw [coeffOfVariation_def, coeffOfVariation_def, variance_congr h, integral_congr_ae h]

/-- The squared coefficient of variation of the zero random variable vanishes. -/
@[simp, grind =]
theorem sqCoeffOfVariation_zero (μ : Measure Ω) :
    sqCoeffOfVariation (0 : Ω → ℝ) μ = 0 := by
  simp [sqCoeffOfVariation_def]

/-- The coefficient of variation of the zero random variable vanishes. -/
@[simp, grind =]
theorem coeffOfVariation_zero (μ : Measure Ω) :
    coeffOfVariation (0 : Ω → ℝ) μ = 0 := by
  simp [coeffOfVariation_def]

/-- The squared coefficient of variation with respect to the zero measure vanishes. -/
@[simp, grind =]
theorem sqCoeffOfVariation_zero_measure (X : Ω → ℝ) :
    sqCoeffOfVariation X (0 : Measure Ω) = 0 := by
  simp [sqCoeffOfVariation_def]

/-- The coefficient of variation with respect to the zero measure vanishes. -/
@[simp, grind =]
theorem coeffOfVariation_zero_measure (X : Ω → ℝ) :
    coeffOfVariation X (0 : Measure Ω) = 0 := by
  simp [coeffOfVariation_def]

private lemma variance_fun_const_prob {μ : Measure Ω} [IsProbabilityMeasure μ] (c : ℝ) :
    variance (fun _ : Ω ↦ c) μ = 0 := by
  rw [variance_eq_integral aemeasurable_const]
  simp

/-- On a probability space, the squared coefficient of variation of a constant random variable
vanishes. -/
@[simp]
theorem sqCoeffOfVariation_const {μ : Measure Ω} [IsProbabilityMeasure μ] (c : ℝ) :
    sqCoeffOfVariation (fun _ : Ω ↦ c) μ = 0 := by
  rw [sqCoeffOfVariation_def, variance_fun_const_prob, zero_div]

/-- On a probability space, the coefficient of variation of a constant random variable vanishes. -/
@[simp]
theorem coeffOfVariation_const {μ : Measure Ω} [IsProbabilityMeasure μ] (c : ℝ) :
    coeffOfVariation (fun _ : Ω ↦ c) μ = 0 := by
  rw [coeffOfVariation_def, variance_fun_const_prob, Real.sqrt_zero, zero_div]

/-- On a probability space, `sqCoeffOfVariation` of `Function.const Ω c` vanishes. -/
@[simp, grind =]
theorem sqCoeffOfVariation_function_const {μ : Measure Ω} [IsProbabilityMeasure μ] (c : ℝ) :
    sqCoeffOfVariation (Function.const Ω c) μ = 0 :=
  sqCoeffOfVariation_const c

/-- On a probability space, `coeffOfVariation` of `Function.const Ω c` vanishes. -/
@[simp, grind =]
theorem coeffOfVariation_function_const {μ : Measure Ω} [IsProbabilityMeasure μ] (c : ℝ) :
    coeffOfVariation (Function.const Ω c) μ = 0 :=
  coeffOfVariation_const c

/-- The squared coefficient of variation is always nonnegative. -/
theorem sqCoeffOfVariation_nonneg (X : Ω → ℝ) (μ : Measure Ω) :
    0 ≤ sqCoeffOfVariation X μ :=
  div_nonneg (variance_nonneg X μ) (sq_nonneg _)

/-- The coefficient of variation is nonnegative whenever `0 ≤ ∫ ω, X ω ∂μ`. -/
theorem coeffOfVariation_nonneg_of_integral_nonneg {X : Ω → ℝ} {μ : Measure Ω}
    (h : 0 ≤ ∫ ω, X ω ∂μ) :
    0 ≤ coeffOfVariation X μ :=
  div_nonneg (Real.sqrt_nonneg _) h

/-- Squaring `coeffOfVariation` recovers `sqCoeffOfVariation`. -/
@[simp, grind =]
theorem coeffOfVariation_sq (X : Ω → ℝ) (μ : Measure Ω) :
    coeffOfVariation X μ ^ 2 = sqCoeffOfVariation X μ := by
  rw [coeffOfVariation_def, sqCoeffOfVariation_def, div_pow, Real.sq_sqrt (variance_nonneg X μ)]

/-- When `0 ≤ ∫ ω, X ω ∂μ`, the square root of `sqCoeffOfVariation` equals `coeffOfVariation`. -/
theorem sqrt_sqCoeffOfVariation {X : Ω → ℝ} {μ : Measure Ω} (h : 0 ≤ ∫ ω, X ω ∂μ) :
    √(sqCoeffOfVariation X μ) = coeffOfVariation X μ := by
  rw [sqCoeffOfVariation_def, coeffOfVariation_def, Real.sqrt_div (variance_nonneg X μ),
    Real.sqrt_sq h]

/-- Scale invariance of `sqCoeffOfVariation` under multiplication by any nonzero scalar `c ≠ 0`. -/
theorem sqCoeffOfVariation_const_mul {c : ℝ} (hc : c ≠ 0) (X : Ω → ℝ) (μ : Measure Ω) :
    sqCoeffOfVariation (fun ω ↦ c * X ω) μ = sqCoeffOfVariation X μ := by
  rw [sqCoeffOfVariation_def, sqCoeffOfVariation_def, variance_const_mul, integral_const_mul,
    mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Positive scale invariance of `coeffOfVariation` under multiplication by any `0 < c`. -/
theorem coeffOfVariation_const_mul {c : ℝ} (hc : 0 < c) (X : Ω → ℝ) (μ : Measure Ω) :
    coeffOfVariation (fun ω ↦ c * X ω) μ = coeffOfVariation X μ := by
  rw [coeffOfVariation_def, coeffOfVariation_def, variance_const_mul, integral_const_mul,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, mul_div_mul_left _ _ hc.ne']

/-- Negative rescaling reverses the sign of `coeffOfVariation` when `c < 0`. -/
theorem coeffOfVariation_const_mul_of_neg {c : ℝ} (hc : c < 0) (X : Ω → ℝ) (μ : Measure Ω) :
    coeffOfVariation (fun ω ↦ c * X ω) μ = -coeffOfVariation X μ := by
  rw [coeffOfVariation_def, coeffOfVariation_def, variance_const_mul, integral_const_mul,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, abs_of_neg hc, neg_mul, neg_div,
    mul_div_mul_left _ _ hc.ne]

/-- Pointwise negation leaves `sqCoeffOfVariation` unchanged. -/
@[simp]
theorem sqCoeffOfVariation_fun_neg (X : Ω → ℝ) (μ : Measure Ω) :
    sqCoeffOfVariation (fun ω ↦ -X ω) μ = sqCoeffOfVariation X μ := by
  simpa using sqCoeffOfVariation_const_mul (c := -1) (by norm_num) X μ

/-- Pointwise negation reverses the sign of `coeffOfVariation`. -/
@[simp]
theorem coeffOfVariation_fun_neg (X : Ω → ℝ) (μ : Measure Ω) :
    coeffOfVariation (fun ω ↦ -X ω) μ = -coeffOfVariation X μ := by
  simpa using coeffOfVariation_const_mul_of_neg (c := -1) (by norm_num) X μ

/-- Negating a random variable leaves `sqCoeffOfVariation` unchanged. -/
@[simp, grind =]
theorem sqCoeffOfVariation_neg (X : Ω → ℝ) (μ : Measure Ω) :
    sqCoeffOfVariation (-X) μ = sqCoeffOfVariation X μ :=
  sqCoeffOfVariation_fun_neg X μ

/-- Negating a random variable reverses the sign of `coeffOfVariation`. -/
@[simp, grind =]
theorem coeffOfVariation_neg (X : Ω → ℝ) (μ : Measure Ω) :
    coeffOfVariation (-X) μ = -coeffOfVariation X μ :=
  coeffOfVariation_fun_neg X μ

end CoeffOfVariation

/-! ### Bhatia–Davis defect identity, variance bounds, and equality characterizations -/

section BhatiaDavis

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma memLp_two_of_ae_Icc [IsFiniteMeasure μ] {m M : ℝ} {X : Ω → ℝ}
    (hX : AEMeasurable X μ) (hbdd : ∀ᵐ ω ∂μ, m ≤ X ω ∧ X ω ≤ M) :
    MemLp X 2 μ :=
  memLp_of_bounded hbdd hX.aestronglyMeasurable 2

/-- On a probability space, an almost everywhere `[m, M]`-bounded measurable random variable has
expectation in `[m, M]`. -/
theorem integral_mem_Icc_of_ae_Icc [IsProbabilityMeasure μ] {m M : ℝ} {X : Ω → ℝ}
    (hX : AEMeasurable X μ) (hbdd : ∀ᵐ ω ∂μ, m ≤ X ω ∧ X ω ≤ M) :
    m ≤ ∫ ω, X ω ∂μ ∧ ∫ ω, X ω ∂μ ≤ M := by
  have hInt : Integrable X μ := (memLp_two_of_ae_Icc hX hbdd).integrable one_le_two
  constructor
  · calc
      m = ∫ _ : Ω, m ∂μ := by simp
      _ ≤ ∫ ω, X ω ∂μ :=
        integral_mono_ae (integrable_const m) hInt (hbdd.mono fun _ h ↦ h.1)
  · calc
      ∫ ω, X ω ∂μ ≤ ∫ _ : Ω, M ∂μ :=
        integral_mono_ae hInt (integrable_const M) (hbdd.mono fun _ h ↦ h.2)
      _ = M := by simp

/-- **Bhatia–Davis integral defect identity**: for any `μ`-almost everywhere measurable random
variable satisfying `m ≤ X ω ≤ M` almost everywhere on a probability space,
`(M - ∫ X ∂μ) * (∫ X ∂μ - m) - variance X μ = ∫ ω, (M - X ω) * (X ω - m) ∂μ`. -/
theorem sub_mul_sub_sub_variance_eq_integral [IsProbabilityMeasure μ] {m M : ℝ} {X : Ω → ℝ}
    (hX : AEMeasurable X μ) (hbdd : ∀ᵐ ω ∂μ, m ≤ X ω ∧ X ω ≤ M) :
    (M - ∫ ω, X ω ∂μ) * ((∫ ω, X ω ∂μ) - m) - variance X μ =
      ∫ ω, (M - X ω) * (X ω - m) ∂μ := by
  have hLp : MemLp X 2 μ := memLp_two_of_ae_Icc hX hbdd
  have hInt : Integrable X μ := hLp.integrable one_le_two
  have hSq : Integrable (fun ω ↦ X ω ^ 2) μ := hLp.integrable_sq
  have hLin : Integrable (fun ω ↦ (m + M) * X ω) μ := hInt.const_mul (m + M)
  have hDiff : Integrable (fun ω ↦ (m + M) * X ω - X ω ^ 2) μ := hLin.sub hSq
  have hExpand : (fun ω ↦ (M - X ω) * (X ω - m)) =
      fun ω ↦ ((m + M) * X ω - X ω ^ 2) - m * M := by
    ext ω
    ring
  rw [hExpand, integral_sub hDiff (integrable_const (m * M)), integral_sub hLin hSq,
    integral_const_mul, integral_const, probReal_univ, one_smul, variance_eq_sub hLp]
  simp only [Pi.pow_apply]
  ring

/-- **Equality characterization in the Bhatia–Davis inequality**: for an almost everywhere
`[m, M]`-bounded measurable random variable `X` on a probability space,
`variance X μ = (M - ∫ X ∂μ) * (∫ X ∂μ - m)` holds if and only if `X ω = m ∨ X ω = M` for
`μ`-almost every `ω`. -/
theorem variance_eq_sub_mul_sub_iff [IsProbabilityMeasure μ] {m M : ℝ} {X : Ω → ℝ}
    (hX : AEMeasurable X μ) (hbdd : ∀ᵐ ω ∂μ, m ≤ X ω ∧ X ω ≤ M) :
    variance X μ = (M - ∫ ω, X ω ∂μ) * ((∫ ω, X ω ∂μ) - m) ↔
      ∀ᵐ ω ∂μ, X ω = m ∨ X ω = M := by
  have hLp : MemLp X 2 μ := memLp_two_of_ae_Icc hX hbdd
  have hProdInt : Integrable (fun ω ↦ (M - X ω) * (X ω - m)) μ :=
    ((memLp_const M).sub hLp).integrable_mul (hLp.sub (memLp_const m))
  have hNonneg : 0 ≤ᵐ[μ] fun ω ↦ (M - X ω) * (X ω - m) :=
    hbdd.mono fun ω hω ↦ mul_nonneg (sub_nonneg.mpr hω.2) (sub_nonneg.mpr hω.1)
  have hDefect := sub_mul_sub_sub_variance_eq_integral hX hbdd
  have hEqIff : variance X μ = (M - ∫ ω, X ω ∂μ) * ((∫ ω, X ω ∂μ) - m) ↔
      ∫ ω, (M - X ω) * (X ω - m) ∂μ = 0 := by
    constructor <;> intro h <;> linarith
  rw [hEqIff, integral_eq_zero_iff_of_nonneg_ae hNonneg hProdInt]
  refine eventually_congr (Eventually.of_forall fun ω ↦ ?_)
  simp only [Pi.zero_apply, mul_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.elim (fun hM ↦ Or.inr hM.symm) Or.inl,
    fun h ↦ h.elim Or.inr (fun hM ↦ Or.inl hM.symm)⟩

/-- **Equality characterization in Popoviciu's inequality**: equality
`variance X μ = (M - m) ^ 2 / 4` holds if and only if `X` takes values almost everywhere in
`{m, M}` and has midpoint expectation `(m + M) / 2`. -/
theorem variance_eq_sq_sub_div_four_iff [IsProbabilityMeasure μ] {m M : ℝ} {X : Ω → ℝ}
    (hX : AEMeasurable X μ) (hbdd : ∀ᵐ ω ∂μ, m ≤ X ω ∧ X ω ≤ M) :
    variance X μ = (M - m) ^ 2 / 4 ↔
      (∀ᵐ ω ∂μ, X ω = m ∨ X ω = M) ∧ ∫ ω, X ω ∂μ = (m + M) / 2 := by
  have hBD : variance X μ ≤ (M - ∫ ω, X ω ∂μ) * ((∫ ω, X ω ∂μ) - m) :=
    variance_le_sub_mul_sub hbdd hX
  have hSq : 0 ≤ ((∫ ω, X ω ∂μ) - (m + M) / 2) ^ 2 := sq_nonneg _
  have hAlg : (M - m) ^ 2 / 4 - (M - ∫ ω, X ω ∂μ) * ((∫ ω, X ω ∂μ) - m) =
      ((∫ ω, X ω ∂μ) - (m + M) / 2) ^ 2 := by ring
  rw [← variance_eq_sub_mul_sub_iff hX hbdd]
  constructor
  · intro hEq
    have h1 : variance X μ = (M - ∫ ω, X ω ∂μ) * ((∫ ω, X ω ∂μ) - m) := by
      linarith [hBD, hSq, hAlg, hEq]
    have h2 : ((∫ ω, X ω ∂μ) - (m + M) / 2) ^ 2 = 0 := by
      linarith [hBD, hSq, hAlg, hEq]
    exact ⟨h1, sub_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩
  · rintro ⟨h1, h2⟩
    have h3 : ((∫ ω, X ω ∂μ) - (m + M) / 2) ^ 2 = 0 := by simp [h2]
    linarith [hAlg, h1, h3]

end BhatiaDavis

/-! ### Unit-interval `[0, 1]` specialization and coefficient of variation bounds -/

section UnitInterval

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Unit-interval variance bound**: for a random variable `P` on a probability space satisfying
`0 ≤ P ω ≤ 1` almost everywhere, `variance P μ ≤ (∫ ω, P ω ∂μ) * (1 - ∫ ω, P ω ∂μ)`. -/
theorem variance_le_integral_mul_one_sub [IsProbabilityMeasure μ] {P : Ω → ℝ}
    (hP : AEMeasurable P μ) (hbdd : ∀ᵐ ω ∂μ, 0 ≤ P ω ∧ P ω ≤ 1) :
    variance P μ ≤ (∫ ω, P ω ∂μ) * (1 - ∫ ω, P ω ∂μ) := by
  simpa [mul_comm] using variance_le_sub_mul_sub hbdd hP

/-- **Unit-interval Popoviciu bound**: for a random variable `P` on a probability space satisfying
`0 ≤ P ω ≤ 1` almost everywhere, `variance P μ ≤ 1 / 4`. -/
theorem variance_le_one_div_four [IsProbabilityMeasure μ] {P : Ω → ℝ}
    (hP : AEMeasurable P μ) (hbdd : ∀ᵐ ω ∂μ, 0 ≤ P ω ∧ P ω ≤ 1) :
    variance P μ ≤ 1 / 4 :=
  calc
    variance P μ ≤ ((1 - 0) / 2) ^ 2 := variance_le_sq_of_bounded hbdd hP
    _ = 1 / 4 := by norm_num

/-- Equality `variance P μ = (∫ P ∂μ) * (1 - ∫ P ∂μ)` on `[0, 1]` holds if and only if `P` is
almost everywhere `{0, 1}`-valued. -/
theorem variance_eq_integral_mul_one_sub_iff [IsProbabilityMeasure μ] {P : Ω → ℝ}
    (hP : AEMeasurable P μ) (hbdd : ∀ᵐ ω ∂μ, 0 ≤ P ω ∧ P ω ≤ 1) :
    variance P μ = (∫ ω, P ω ∂μ) * (1 - ∫ ω, P ω ∂μ) ↔
      ∀ᵐ ω ∂μ, P ω = 0 ∨ P ω = 1 := by
  simpa [mul_comm] using variance_eq_sub_mul_sub_iff hP hbdd

/-- **Squared coefficient of variation bound on `[0, 1]`**: if `0 ≤ P ω ≤ 1` almost everywhere on
a probability space and `0 < ∫ ω, P ω ∂μ`, then
`sqCoeffOfVariation P μ ≤ (1 - ∫ ω, P ω ∂μ) / ∫ ω, P ω ∂μ`. -/
theorem sqCoeffOfVariation_le_one_sub_div [IsProbabilityMeasure μ] {P : Ω → ℝ}
    (hP : AEMeasurable P μ) (hbdd : ∀ᵐ ω ∂μ, 0 ≤ P ω ∧ P ω ≤ 1)
    (hpos : 0 < ∫ ω, P ω ∂μ) :
    sqCoeffOfVariation P μ ≤ (1 - ∫ ω, P ω ∂μ) / ∫ ω, P ω ∂μ := by
  rw [sqCoeffOfVariation_def]
  calc
    variance P μ / (∫ ω, P ω ∂μ) ^ 2
        ≤ ((∫ ω, P ω ∂μ) * (1 - ∫ ω, P ω ∂μ)) / (∫ ω, P ω ∂μ) ^ 2 :=
      div_le_div_of_nonneg_right (variance_le_integral_mul_one_sub hP hbdd) (sq_nonneg _)
    _ = (1 - ∫ ω, P ω ∂μ) / ∫ ω, P ω ∂μ := by
      rw [sq, mul_div_mul_left _ _ hpos.ne']

/-- **Coefficient of variation bound on `[0, 1]`**: if `0 ≤ P ω ≤ 1` almost everywhere on a
probability space and `0 < ∫ ω, P ω ∂μ`, then
`coeffOfVariation P μ ≤ √((1 - ∫ ω, P ω ∂μ) / ∫ ω, P ω ∂μ)`. -/
theorem coeffOfVariation_le_sqrt_one_sub_div [IsProbabilityMeasure μ] {P : Ω → ℝ}
    (hP : AEMeasurable P μ) (hbdd : ∀ᵐ ω ∂μ, 0 ≤ P ω ∧ P ω ≤ 1)
    (hpos : 0 < ∫ ω, P ω ∂μ) :
    coeffOfVariation P μ ≤ √((1 - ∫ ω, P ω ∂μ) / ∫ ω, P ω ∂μ) := by
  rw [← sqrt_sqCoeffOfVariation hpos.le]
  exact Real.sqrt_le_sqrt (sqCoeffOfVariation_le_one_sub_div hP hbdd hpos)

/-- The relative-error upper-bound envelope `u ↦ (1 - u) / u` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_one_sub_div :
    StrictAntiOn (fun u : ℝ ↦ (1 - u) / u) (Set.Ioi 0) := by
  intro u (hu : 0 < u) v (hv : 0 < v) huv
  have hdiff : (1 - u) / u - (1 - v) / v = (v - u) / (u * v) := by
    field_simp [hu.ne', hv.ne']
    ring
  have hpos : 0 < (v - u) / (u * v) := div_pos (sub_pos.mpr huv) (mul_pos hu hv)
  linarith

end UnitInterval

/-! ### Two-point Bernoulli sharpness and standard uniform strictness witnesses -/

section Witnesses

/-- When `m ≤ M`, the two-point Bernoulli measure `Ber(M, m, p)` concentrates almost everywhere on
`[m, M]`. -/
theorem ae_Icc_bernoulliMeasure {m M : ℝ} (hmM : m ≤ M) (p : unitInterval) :
    ∀ᵐ x ∂Ber(M, m, p), m ≤ x ∧ x ≤ M := by
  rw [ae_iff]
  have hcompl : {x : ℝ | ¬(m ≤ x ∧ x ≤ M)} = (Set.Icc m M)ᶜ := rfl
  rw [hcompl]
  exact bernoulliMeasure_apply_of_notMem_of_notMem p measurableSet_Icc.compl
    (not_not.mpr ⟨hmM, le_rfl⟩) (not_not.mpr ⟨le_rfl, hmM⟩)

/-- The expectation of the identity under the two-point Bernoulli measure `Ber(M, m, p)` is
`p * M + (1 - p) * m`. -/
theorem integral_id_bernoulliMeasure_twoPoint (M m : ℝ) (p : unitInterval) :
    ∫ x, x ∂Ber(M, m, p) = (p : ℝ) * M + (1 - (p : ℝ)) * m := by
  simpa using integral_bernoulliMeasure M m p id

/-- The variance of the identity under the two-point Bernoulli measure `Ber(M, m, p)` is
`p * (1 - p) * (M - m) ^ 2`. -/
theorem variance_id_bernoulliMeasure_twoPoint (M m : ℝ) (p : unitInterval) :
    variance id Ber(M, m, p) = (p : ℝ) * (1 - (p : ℝ)) * (M - m) ^ 2 := by
  rw [variance_eq_integral measurable_id.aemeasurable, integral_bernoulliMeasure]
  simp only [id_eq, integral_id_bernoulliMeasure_twoPoint, smul_eq_mul]
  ring

/-- **Sharpness of the Bhatia–Davis inequality**: for every `M, m : ℝ` and `p ∈ [0, 1]`, the
two-point Bernoulli measure `Ber(M, m, p)` attains exact Bhatia–Davis equality
`variance id Ber(M, m, p) = (M - ∫ x, x ∂Ber(M, m, p)) * ((∫ x, x ∂Ber(M, m, p)) - m)`. -/
theorem variance_id_bernoulliMeasure_eq_sub_mul_sub (M m : ℝ) (p : unitInterval) :
    variance id Ber(M, m, p) =
      (M - ∫ x, x ∂Ber(M, m, p)) * ((∫ x, x ∂Ber(M, m, p)) - m) := by
  rw [variance_id_bernoulliMeasure_twoPoint, integral_id_bernoulliMeasure_twoPoint]
  ring

/-- **Sharpness of the unit-interval squared coefficient of variation bound**: for any
`p : unitInterval` with `0 < p`, `Ber(1, 0, p)` attains exact equality
`sqCoeffOfVariation id Ber(1, 0, p) = (1 - p) / p`. -/
theorem sqCoeffOfVariation_id_bernoulliMeasure {p : unitInterval} (hp : 0 < (p : ℝ)) :
    sqCoeffOfVariation id Ber((1 : ℝ), 0, p) = (1 - (p : ℝ)) / (p : ℝ) := by
  rw [sqCoeffOfVariation_def, TauCeti.Probability.variance_id_bernoulliMeasure]
  simp only [id_eq, TauCeti.Probability.integral_id_bernoulliMeasure]
  rw [sq, mul_div_mul_left _ _ hp.ne']

/-- **Sharpness of the unit-interval coefficient of variation bound**: for any `p : unitInterval`
with `0 < p`, `Ber(1, 0, p)` attains exact equality
`coeffOfVariation id Ber(1, 0, p) = √((1 - p) / p)`. -/
theorem coeffOfVariation_id_bernoulliMeasure {p : unitInterval} (hp : 0 < (p : ℝ)) :
    coeffOfVariation id Ber((1 : ℝ), 0, p) = √((1 - (p : ℝ)) / (p : ℝ)) := by
  have hmean : 0 ≤ ∫ ω, id ω ∂Ber((1 : ℝ), 0, p) := by
    simp only [id_eq, TauCeti.Probability.integral_id_bernoulliMeasure]
    exact hp.le
  rw [← sqrt_sqCoeffOfVariation (X := id) hmean, sqCoeffOfVariation_id_bernoulliMeasure hp]

/-- Non-degenerate joint attainment witness: for every `p ∈ (0, 1)`, there exists a probability
measure `μ` on `ℝ` supported on `[0, 1]` with mean `p`, strictly positive variance `p * (1 - p)`,
exact Bhatia–Davis variance equality, and exact coefficient of variation equality
`sqCoeffOfVariation id μ = (1 - p) / p`. -/
theorem exists_bernoulli_sqCoeffOfVariation_eq {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ᵐ x ∂μ, 0 ≤ x ∧ x ≤ 1) ∧
      ∫ x, x ∂μ = p ∧
      0 < variance id μ ∧
      variance id μ = (∫ x, x ∂μ) * (1 - ∫ x, x ∂μ) ∧
      sqCoeffOfVariation id μ = (1 - p) / p ∧
      coeffOfVariation id μ = √((1 - p) / p) := by
  let q : unitInterval := ⟨p, Set.Ioo_subset_Icc_self hp⟩
  have hq : (q : ℝ) = p := rfl
  refine ⟨Ber((1 : ℝ), 0, q), inferInstance, ae_Icc_bernoulliMeasure zero_le_one q, ?_, ?_, ?_,
    ?_, ?_⟩
  · simp [hq]
  · rw [TauCeti.Probability.variance_id_bernoulliMeasure, hq]
    exact mul_pos hp.1 (sub_pos.mpr hp.2)
  · rw [TauCeti.Probability.variance_id_bernoulliMeasure,
      TauCeti.Probability.integral_id_bernoulliMeasure]
  · simpa [hq] using sqCoeffOfVariation_id_bernoulliMeasure (p := q) (hq ▸ hp.1)
  · simpa [hq] using coeffOfVariation_id_bernoulliMeasure (p := q) (hq ▸ hp.1)

/-- The standard uniform law `TauCeti.Probability.uniformMeasure 0 1` concentrates almost
everywhere on `[0, 1]`. -/
theorem ae_Icc_uniformMeasure_zero_one :
    ∀ᵐ x ∂TauCeti.Probability.uniformMeasure 0 1, 0 ≤ x ∧ x ≤ 1 :=
  TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ hx ↦ ⟨hx.1.le, hx.2⟩

/-- Under `TauCeti.Probability.uniformMeasure 0 1`, the identity variable has variance `1 / 12`. -/
theorem variance_id_uniformMeasure_zero_one :
    variance id (TauCeti.Probability.uniformMeasure 0 1) = 1 / 12 := by
  rw [TauCeti.Probability.variance_id_uniformMeasure zero_le_one]
  norm_num

/-- Strict Popoviciu gap on `TauCeti.Probability.uniformMeasure 0 1`:
`variance id (uniformMeasure 0 1) = 1 / 12 < 1 / 4`. -/
theorem variance_id_uniformMeasure_zero_one_lt_one_div_four :
    variance id (TauCeti.Probability.uniformMeasure 0 1) < 1 / 4 := by
  rw [variance_id_uniformMeasure_zero_one]
  norm_num

/-- Strict Bhatia–Davis gap on `TauCeti.Probability.uniformMeasure 0 1`:
`variance id μ < (∫ x, x ∂μ) * (1 - ∫ x, x ∂μ)`. -/
theorem variance_id_uniformMeasure_zero_one_lt_bhatia_davis :
    variance id (TauCeti.Probability.uniformMeasure 0 1) <
      (∫ x, x ∂TauCeti.Probability.uniformMeasure 0 1) *
        (1 - ∫ x, x ∂TauCeti.Probability.uniformMeasure 0 1) := by
  rw [variance_id_uniformMeasure_zero_one,
    TauCeti.Probability.integral_id_uniformMeasure zero_lt_one]
  norm_num

/-- Under `TauCeti.Probability.uniformMeasure 0 1`, the squared coefficient of variation of `id`
equals `1 / 3`. -/
theorem sqCoeffOfVariation_id_uniformMeasure_zero_one :
    sqCoeffOfVariation id (TauCeti.Probability.uniformMeasure 0 1) = 1 / 3 := by
  rw [sqCoeffOfVariation_def, variance_id_uniformMeasure_zero_one]
  simp only [id_eq, TauCeti.Probability.integral_id_uniformMeasure zero_lt_one]
  norm_num

/-- Strict squared coefficient of variation gap on `TauCeti.Probability.uniformMeasure 0 1`:
`sqCoeffOfVariation id μ = 1 / 3 < 1 = (1 - ∫ x, x ∂μ) / ∫ x, x ∂μ`. -/
theorem sqCoeffOfVariation_id_uniformMeasure_zero_one_lt :
    sqCoeffOfVariation id (TauCeti.Probability.uniformMeasure 0 1) <
      (1 - ∫ x, x ∂TauCeti.Probability.uniformMeasure 0 1) /
        ∫ x, x ∂TauCeti.Probability.uniformMeasure 0 1 := by
  rw [sqCoeffOfVariation_id_uniformMeasure_zero_one,
    TauCeti.Probability.integral_id_uniformMeasure zero_lt_one]
  norm_num

end Witnesses

end PaperLib.ProbabilityTheory
