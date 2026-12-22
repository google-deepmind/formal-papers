module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Martingale Conditional-Density Maximum Likelihood Bounds

This module develops finite-sample concentration bounds for conditional-density maximum likelihood
estimation under both adapted sequential sampling and independent identically distributed sampling
(Zhang, *Annals of Statistics* 34(5) (2006), 2180–2217; van de Geer, *Empirical Processes in
M-Estimation* (2000); Agarwal, Kakade, Krishnamurthy, and Sun, *Advances in Neural Information
Processing Systems* 33 (2020), 20095–20107), proved under standard Lean axioms:

1. **Conditional density `L¹` and squared Hellinger distances**:
   `ProbabilityTheory.condDensityL1Dist`, `ProbabilityTheory.condDensityHellingerSq`, and the
   totalization-guarded half-density likelihood ratio `ProbabilityTheory.condDensityHalfRatio`,
   together with symmetry, nonnegativity, triangle inequality, joint-measurability stability over
   `σ`-finite outcome spaces, and consistency with `InformationTheory.hellingerSq` on weighted
   measures `ν.withDensity (ENNReal.ofReal ∘ f x)`.
2. **Hellinger affinity identity and `L¹`–Hellinger Cauchy–Schwarz inequality**:
   for probability densities `f x` and `g x` with respect to `ν`, the exact affinity relation
   `∫ y, √(f x y * g x y) ∂ν = 1 - (1 / 2) * condDensityHellingerSq ν f g x`, exponential bound
   `∫ y, √(f x y * g x y) ∂ν ≤ exp (-(1 / 2) * condDensityHellingerSq ν f g x)`, and quadratic
   comparison `condDensityL1Dist ν f g x ^ 2 ≤ 4 * condDensityHellingerSq ν f g x`.
3. **Sequential Hellinger exponential expectation bound**:
   inductive conditional-expectation decoupling showing that the cumulative Hellinger-tilted
   half-likelihood ratio has expectation at most `1` along any adapted context-outcome process
   without requiring strict positivity of candidate or ground-truth densities.
4. **Sequential and i.i.d. conditional-density MLE generalization bounds**:
   high-probability `2 log (|F| / δ)` cumulative squared Hellinger bounds and `8 log (|F| / δ)`
   cumulative squared `L¹` bounds under both multiplicative likelihood dominance and additive
   log-likelihood dominance, together with `O(log (|F| / δ) / N)` i.i.d. specializations.
5. **Non-vacuity and misspecification sharpness witnesses**:
   a genuine conditional Bernoulli family on `Bool` with strictly positive `L¹` separation
   satisfying all sequential MLE hypotheses, and a misspecified witness (`fStar ∉ F`) whose
   squared `L¹` risk stays bounded below by `1 / 4` so the `O(1 / N)` rate fails with
   probability `1`.

## Main declarations

- `ProbabilityTheory.condDensityL1Dist`, `ProbabilityTheory.condDensityHellingerSq`,
  `ProbabilityTheory.condDensityHalfRatio`.
- `ProbabilityTheory.condDensityHellingerSq_eq_hellingerSq_withDensity`,
  `ProbabilityTheory.integral_sqrt_mul_eq_one_sub_half_condDensityHellingerSq`,
  `ProbabilityTheory.integral_sqrt_mul_le_exp_neg_half_condDensityHellingerSq`,
  `ProbabilityTheory.sq_condDensityL1Dist_le_four_mul_condDensityHellingerSq`,
  `ProbabilityTheory.div_eight_sq_condDensityL1Dist_le_half_condDensityHellingerSq`.
- `ProbabilityTheory.integral_prod_condDensityHalfRatio_mul_exp_le_one`.
- `ProbabilityTheory.seq_condHellingerSq_le_two_mul_log_div_of_likelihood_le`,
  `ProbabilityTheory.seq_condL1Sq_le_eight_mul_log_div_of_likelihood_le`,
  `ProbabilityTheory.seq_condHellingerSq_le_two_mul_log_div_of_log_likelihood_le`,
  `ProbabilityTheory.seq_condL1Sq_le_eight_mul_log_div_of_log_likelihood_le`,
  `ProbabilityTheory.seq_condL1Sq_le_eight_mul_log_div_of_mle`.
- `ProbabilityTheory.iid_condHellingerSq_le_two_mul_log_div_of_likelihood_le`,
  `ProbabilityTheory.iid_condL1Sq_le_eight_mul_log_div_of_likelihood_le`,
  `ProbabilityTheory.iid_condL1Sq_le_eight_mul_log_div_of_log_likelihood_le`,
  `ProbabilityTheory.iid_condL1Sq_le_eight_mul_log_div_of_mle`.
- `ProbabilityTheory.exists_nontrivial_condDensity_bernoulli_family`,
  `ProbabilityTheory.exists_misspecified_mle_condDensityL1Dist_lower_bound`.

## References

* Yang Hu, Tianyi Chen, Na Li, Kai Wang, Bo Dai, *Primal-Dual Spectral Representation for
  Off-policy Evaluation*, arXiv:2410.17538 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### Conditional density `L¹` distance, squared Hellinger distance, and half-ratio -/

section HalfRatioDefs

variable {X Y : Type*}

/-- Totalization-guarded half-density likelihood ratio
`√(if fStar x y = 0 then 1 else f x y / fStar x y)`, avoiding division by zero on
`{fStar = 0}`. -/
noncomputable def condDensityHalfRatio (f fStar : X → Y → ℝ) (x : X) (y : Y) : ℝ :=
  √(if fStar x y = 0 then 1 else f x y / fStar x y)

theorem condDensityHalfRatio_def (f fStar : X → Y → ℝ) :
    condDensityHalfRatio f fStar =
      fun x y ↦ √(if fStar x y = 0 then 1 else f x y / fStar x y) := by
  rfl

@[simp, grind =]
theorem condDensityHalfRatio_apply (f fStar : X → Y → ℝ) (x : X) (y : Y) :
    condDensityHalfRatio f fStar x y =
      √(if fStar x y = 0 then 1 else f x y / fStar x y) := by
  rfl

/-- Nonnegativity of the half-density likelihood ratio. -/
theorem condDensityHalfRatio_nonneg (f fStar : X → Y → ℝ) (x : X) (y : Y) :
    0 ≤ condDensityHalfRatio f fStar x y :=
  Real.sqrt_nonneg _

private lemma condDensityHalfRatio_mul_eq_sqrt_mul {f fStar : X → Y → ℝ} {x : X} {y : Y}
    (hf_nn : 0 ≤ f x y) (hfStar_nn : 0 ≤ fStar x y) :
    condDensityHalfRatio f fStar x y * fStar x y = √(f x y * fStar x y) := by
  rw [condDensityHalfRatio_apply]
  split_ifs with h0
  · simp [h0]
  · have hpos : 0 < fStar x y := lt_of_le_of_ne hfStar_nn (Ne.symm h0)
    calc
      √(f x y / fStar x y) * fStar x y
          = √(f x y / fStar x y) * √(fStar x y ^ 2) := by rw [Real.sqrt_sq (le_of_lt hpos)]
      _ = √((f x y / fStar x y) * fStar x y ^ 2) :=
          (Real.sqrt_mul (div_nonneg hf_nn (le_of_lt hpos)) _).symm
      _ = √(f x y * fStar x y) := by congr 1; field_simp [ne_of_gt hpos]

end HalfRatioDefs

section CondDensityDistances

variable {X Y : Type*} [MeasurableSpace Y]

/-- Conditional `L¹(ν)` distance `∫ y, |f x y - g x y| ∂ν` between two conditional density
functions `f, g : X → Y → ℝ` at covariate `x : X` with respect to reference measure `ν`. -/
noncomputable def condDensityL1Dist (ν : Measure Y) (f g : X → Y → ℝ) (x : X) : ℝ :=
  ∫ y, |f x y - g x y| ∂ν

theorem condDensityL1Dist_def (ν : Measure Y) (f g : X → Y → ℝ) :
    condDensityL1Dist ν f g = fun x ↦ ∫ y, |f x y - g x y| ∂ν := by
  rfl

@[simp, grind =]
theorem condDensityL1Dist_apply (ν : Measure Y) (f g : X → Y → ℝ) (x : X) :
    condDensityL1Dist ν f g x = ∫ y, |f x y - g x y| ∂ν := by
  rfl

theorem condDensityL1Dist_self (ν : Measure Y) (f : X → Y → ℝ) (x : X) :
    condDensityL1Dist ν f f x = 0 := by
  simp [condDensityL1Dist]

/-- Symmetry of conditional `L¹(ν)` distance. -/
theorem condDensityL1Dist_comm (ν : Measure Y) (f g : X → Y → ℝ) (x : X) :
    condDensityL1Dist ν f g x = condDensityL1Dist ν g f x := by
  simp_rw [condDensityL1Dist, abs_sub_comm]

/-- Nonnegativity of conditional `L¹(ν)` distance. -/
theorem condDensityL1Dist_nonneg (ν : Measure Y) (f g : X → Y → ℝ) (x : X) :
    0 ≤ condDensityL1Dist ν f g x :=
  integral_nonneg fun _ ↦ abs_nonneg _

/-- Triangle inequality for conditional `L¹(ν)` distance under fiberwise integrability. -/
theorem condDensityL1Dist_triangle {ν : Measure Y} {f g h : X → Y → ℝ} {x : X}
    (hfg : Integrable (fun y ↦ f x y - g x y) ν) (hgh : Integrable (fun y ↦ g x y - h x y) ν) :
    condDensityL1Dist ν f h x ≤ condDensityL1Dist ν f g x + condDensityL1Dist ν g h x := by
  rw [condDensityL1Dist_apply, condDensityL1Dist_apply, condDensityL1Dist_apply,
    ← integral_add hfg.abs hgh.abs]
  have hfh : Integrable (fun y ↦ |f x y - h x y|) ν := by
    have heq : (fun y ↦ |f x y - h x y|) = fun y ↦ |(f x y - g x y) + (g x y - h x y)| := by
      ext y; congr 1; ring
    rw [heq]; exact (hfg.add hgh).abs
  exact integral_mono hfh (hfg.abs.add hgh.abs) fun y ↦ abs_sub_le (f x y) (g x y) (h x y)

/-- Conditional squared Hellinger distance `∫ y, (√(f x y) - √(g x y)) ^ 2 ∂ν` between two
conditional density functions `f, g : X → Y → ℝ` at covariate `x : X` with respect to `ν`. -/
noncomputable def condDensityHellingerSq (ν : Measure Y) (f g : X → Y → ℝ) (x : X) : ℝ :=
  ∫ y, (√(f x y) - √(g x y)) ^ 2 ∂ν

theorem condDensityHellingerSq_def (ν : Measure Y) (f g : X → Y → ℝ) :
    condDensityHellingerSq ν f g = fun x ↦ ∫ y, (√(f x y) - √(g x y)) ^ 2 ∂ν := by
  rfl

@[simp, grind =]
theorem condDensityHellingerSq_apply (ν : Measure Y) (f g : X → Y → ℝ) (x : X) :
    condDensityHellingerSq ν f g x = ∫ y, (√(f x y) - √(g x y)) ^ 2 ∂ν := by
  rfl

theorem condDensityHellingerSq_self (ν : Measure Y) (f : X → Y → ℝ) (x : X) :
    condDensityHellingerSq ν f f x = 0 := by
  simp [condDensityHellingerSq]

/-- Symmetry of conditional squared Hellinger distance. -/
theorem condDensityHellingerSq_comm (ν : Measure Y) (f g : X → Y → ℝ) (x : X) :
    condDensityHellingerSq ν f g x = condDensityHellingerSq ν g f x := by
  simp only [condDensityHellingerSq]; congr 1 with y; ring

/-- Nonnegativity of conditional squared Hellinger distance. -/
theorem condDensityHellingerSq_nonneg (ν : Measure Y) (f g : X → Y → ℝ) (x : X) :
    0 ≤ condDensityHellingerSq ν f g x :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Joint measurability of `f` and `g` over a `σ`-finite outcome space implies measurability of
`x ↦ condDensityL1Dist ν f g x`. -/
theorem measurable_condDensityL1Dist [MeasurableSpace X] {ν : Measure Y} [SigmaFinite ν]
    {f g : X → Y → ℝ} (hf : Measurable (uncurry f)) (hg : Measurable (uncurry g)) :
    Measurable (condDensityL1Dist ν f g) := by
  have hfg : StronglyMeasurable (uncurry fun x y ↦ |f x y - g x y|) :=
    (continuous_abs.measurable.comp (hf.sub hg)).stronglyMeasurable
  exact hfg.integral_prod_right.measurable

/-- Joint measurability of `f` and `g` over a `σ`-finite outcome space implies measurability of
`x ↦ condDensityHellingerSq ν f g x`. -/
theorem measurable_condDensityHellingerSq [MeasurableSpace X] {ν : Measure Y} [SigmaFinite ν]
    {f g : X → Y → ℝ} (hf : Measurable (uncurry f)) (hg : Measurable (uncurry g)) :
    Measurable (condDensityHellingerSq ν f g) :=
  ((((Real.continuous_sqrt.measurable.comp hf).sub
    (Real.continuous_sqrt.measurable.comp hg)).pow_const
      2).stronglyMeasurable).integral_prod_right.measurable

/-- Consistency of `condDensityHellingerSq` with `InformationTheory.hellingerSq` on measures given
by nonnegative integrable densities with respect to a `σ`-finite reference measure `ν`. -/
theorem condDensityHellingerSq_eq_hellingerSq_withDensity {ν : Measure Y} [SigmaFinite ν]
    {f g : X → Y → ℝ} {x : X} (hf : Integrable (f x) ν) (hg : Integrable (g x) ν)
    (hf_nn : ∀ y, 0 ≤ f x y) (hg_nn : ∀ y, 0 ≤ g x y) :
    condDensityHellingerSq ν f g x =
      InformationTheory.hellingerSq
        (ν.withDensity fun y ↦ ENNReal.ofReal (f x y))
        (ν.withDensity fun y ↦ ENNReal.ofReal (g x y)) := by
  let μf := ν.withDensity fun y ↦ ENNReal.ofReal (f x y)
  let μg := ν.withDensity fun y ↦ ENNReal.ofReal (g x y)
  have : IsFiniteMeasure μf := isFiniteMeasure_withDensity_ofReal hf.2
  have : IsFiniteMeasure μg := isFiniteMeasure_withDensity_ofReal hg.2
  rw [InformationTheory.hellingerSq_eq_integral_of_ac (withDensity_absolutelyContinuous ν _)
    (withDensity_absolutelyContinuous ν _), condDensityHellingerSq_apply]
  refine integral_congr_ae ?_
  filter_upwards [ν.rnDeriv_withDensity₀ hf.1.aemeasurable.ennreal_ofReal,
    ν.rnDeriv_withDensity₀ hg.1.aemeasurable.ennreal_ofReal] with y hyf hyg
  rw [hyf, hyg, ENNReal.toReal_ofReal (hf_nn y), ENNReal.toReal_ofReal (hg_nn y)]

end CondDensityDistances

/-! ### Hellinger affinity identity and `L¹`–Hellinger Cauchy–Schwarz inequality -/

section AffinityAndCauchySchwarz

variable {X Y : Type*} [MeasurableSpace Y]

private lemma integrable_of_integral_eq_one {ν : Measure Y} {u : Y → ℝ}
    (hu_one : ∫ y, u y ∂ν = 1) : Integrable u ν := by
  by_contra hni; linarith [integral_undef hni]

private lemma integrable_sqrt_mul_of_integrable {ν : Measure Y} {u v : Y → ℝ}
    (hu : Integrable u ν) (hv : Integrable v ν) (hu_nn : ∀ y, 0 ≤ u y) (hv_nn : ∀ y, 0 ≤ v y) :
    Integrable (fun y ↦ √(u y * v y)) ν := by
  refine (hu.add hv).mono' (Real.continuous_sqrt.comp_aestronglyMeasurable (hu.1.mul hv.1))
    (Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith [sq_nonneg (√(u y) - √(v y)), Real.sqrt_mul (hu_nn y) (v y),
    Real.sq_sqrt (hu_nn y), Real.sq_sqrt (hv_nn y)]

/-- **Hellinger affinity identity**: for nonnegative `ν`-densities `f x` and `g x` integrating
to `1`, `∫ y, √(f x y * g x y) ∂ν = 1 - (1 / 2) * condDensityHellingerSq ν f g x`. -/
theorem integral_sqrt_mul_eq_one_sub_half_condDensityHellingerSq {ν : Measure Y}
    {f g : X → Y → ℝ} {x : X} (hf_nn : ∀ y, 0 ≤ f x y) (hg_nn : ∀ y, 0 ≤ g x y)
    (hf_one : ∫ y, f x y ∂ν = 1) (hg_one : ∫ y, g x y ∂ν = 1) :
    ∫ y, √(f x y * g x y) ∂ν = 1 - (1 / 2) * condDensityHellingerSq ν f g x := by
  have hf : Integrable (f x) ν := integrable_of_integral_eq_one hf_one
  have hg : Integrable (g x) ν := integrable_of_integral_eq_one hg_one
  have hfg : Integrable (fun y ↦ f x y + g x y) ν := hf.add hg
  have hsqrt := integrable_sqrt_mul_of_integrable hf hg hf_nn hg_nn
  have hexp : (fun y ↦ (√(f x y) - √(g x y)) ^ 2) =
      fun y ↦ (f x y + g x y) - 2 * √(f x y * g x y) := by
    ext y
    nlinarith [Real.sqrt_mul (hf_nn y) (g x y), Real.sq_sqrt (hf_nn y), Real.sq_sqrt (hg_nn y)]
  have hH : condDensityHellingerSq ν f g x = 2 - 2 * ∫ y, √(f x y * g x y) ∂ν := by
    rw [condDensityHellingerSq_apply, hexp, integral_sub hfg (hsqrt.const_mul 2),
      integral_add hf hg, integral_const_mul, hf_one, hg_one]
    ring
  linarith

/-- Conditional squared Hellinger distance between two probability densities is at most `2`. -/
theorem condDensityHellingerSq_le_two {ν : Measure Y} {f g : X → Y → ℝ} {x : X}
    (hf_nn : ∀ y, 0 ≤ f x y) (hg_nn : ∀ y, 0 ≤ g x y)
    (hf_one : ∫ y, f x y ∂ν = 1) (hg_one : ∫ y, g x y ∂ν = 1) :
    condDensityHellingerSq ν f g x ≤ 2 := by
  have haff := integral_sqrt_mul_eq_one_sub_half_condDensityHellingerSq hf_nn hg_nn hf_one hg_one
  have hnn : 0 ≤ ∫ y, √(f x y * g x y) ∂ν := integral_nonneg fun _ ↦ Real.sqrt_nonneg _
  linarith

/-- **Exponential Hellinger affinity bound**: for nonnegative `ν`-densities `f x` and `g x`
integrating to `1`,
`∫ y, √(f x y * g x y) ∂ν ≤ exp (-(1 / 2) * condDensityHellingerSq ν f g x)`. -/
theorem integral_sqrt_mul_le_exp_neg_half_condDensityHellingerSq {ν : Measure Y}
    {f g : X → Y → ℝ} {x : X} (hf_nn : ∀ y, 0 ≤ f x y) (hg_nn : ∀ y, 0 ≤ g x y)
    (hf_one : ∫ y, f x y ∂ν = 1) (hg_one : ∫ y, g x y ∂ν = 1) :
    ∫ y, √(f x y * g x y) ∂ν ≤ Real.exp (-(1 / 2) * condDensityHellingerSq ν f g x) := by
  rw [integral_sqrt_mul_eq_one_sub_half_condDensityHellingerSq hf_nn hg_nn hf_one hg_one]
  linarith [Real.add_one_le_exp (-(1 / 2) * condDensityHellingerSq ν f g x)]

/-- **Cauchy–Schwarz `L¹`–Hellinger inequality**: for nonnegative `ν`-densities `f x` and `g x`
integrating to `1`, `condDensityL1Dist ν f g x ^ 2 ≤ 4 * condDensityHellingerSq ν f g x`. -/
theorem sq_condDensityL1Dist_le_four_mul_condDensityHellingerSq {ν : Measure Y}
    {f g : X → Y → ℝ} {x : X} (hf_nn : ∀ y, 0 ≤ f x y) (hg_nn : ∀ y, 0 ≤ g x y)
    (hf_one : ∫ y, f x y ∂ν = 1) (hg_one : ∫ y, g x y ∂ν = 1) :
    condDensityL1Dist ν f g x ^ 2 ≤ 4 * condDensityHellingerSq ν f g x := by
  have hf : Integrable (f x) ν := integrable_of_integral_eq_one hf_one
  have hg : Integrable (g x) ν := integrable_of_integral_eq_one hg_one
  let u : Y → ℝ := fun y ↦ |√(f x y) - √(g x y)|
  let v : Y → ℝ := fun y ↦ √(f x y) + √(g x y)
  have hu_aesm : AEStronglyMeasurable u ν :=
    continuous_abs.comp_aestronglyMeasurable
      ((Real.continuous_sqrt.comp_aestronglyMeasurable hf.1).sub
        (Real.continuous_sqrt.comp_aestronglyMeasurable hg.1))
  have hv_aesm : AEStronglyMeasurable v ν :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hf.1).add
      (Real.continuous_sqrt.comp_aestronglyMeasurable hg.1)
  have h2fg : Integrable (fun y ↦ 2 * (f x y + g x y)) ν := (hf.add hg).const_mul 2
  have hu_le : ∀ y, u y ^ 2 ≤ 2 * (f x y + g x y) := fun y ↦ by
    dsimp [u]; rw [sq_abs]
    nlinarith [Real.sq_sqrt (hf_nn y), Real.sq_sqrt (hg_nn y), sq_nonneg (√(f x y) + √(g x y))]
  have hv_le : ∀ y, v y ^ 2 ≤ 2 * (f x y + g x y) := fun y ↦ by
    dsimp [v]
    nlinarith [Real.sq_sqrt (hf_nn y), Real.sq_sqrt (hg_nn y), sq_nonneg (√(f x y) - √(g x y))]
  have hu_int : Integrable (fun y ↦ u y ^ 2) ν :=
    h2fg.mono' (hu_aesm.pow 2) (Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hu_le y)
  have hv_int : Integrable (fun y ↦ v y ^ 2) ν :=
    h2fg.mono' (hv_aesm.pow 2) (Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hv_le y)
  have hfact : (fun y ↦ |f x y - g x y|) = fun y ↦ u y * v y := by
    ext y; dsimp [u, v]
    have hsub : f x y - g x y = (√(f x y) - √(g x y)) * (√(f x y) + √(g x y)) := by
      nlinarith [Real.sq_sqrt (hf_nn y), Real.sq_sqrt (hg_nn y)]
    rw [hsub, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hv_int_le : ∫ y, v y ^ 2 ∂ν ≤ 4 := calc
    ∫ y, v y ^ 2 ∂ν ≤ ∫ y, 2 * (f x y + g x y) ∂ν := integral_mono hv_int h2fg hv_le
    _ = 2 * ((∫ y, f x y ∂ν) + ∫ y, g x y ∂ν) := by rw [integral_const_mul, integral_add hf hg]
    _ = 4 := by rw [hf_one, hg_one]; norm_num
  have hu_int_eq : ∫ y, u y ^ 2 ∂ν = condDensityHellingerSq ν f g x := by
    simp [u, condDensityHellingerSq, sq_abs]
  calc
    condDensityL1Dist ν f g x ^ 2 = (∫ y, u y * v y ∂ν) ^ 2 := by
        rw [condDensityL1Dist_apply, hfact]
    _ ≤ (∫ y, u y ^ 2 ∂ν) * ∫ y, v y ^ 2 ∂ν :=
        TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
          ((memLp_two_iff_integrable_sq hu_aesm).mpr hu_int)
          ((memLp_two_iff_integrable_sq hv_aesm).mpr hv_int)
    _ ≤ condDensityHellingerSq ν f g x * 4 := by
        rw [hu_int_eq]
        exact mul_le_mul_of_nonneg_left hv_int_le (condDensityHellingerSq_nonneg ν f g x)
    _ = 4 * condDensityHellingerSq ν f g x := mul_comm _ _

/-- Rescaled `L¹`–Hellinger comparison `(1 / 8) * condDensityL1Dist ^ 2 ≤ (1 / 2) * H ^ 2`. -/
theorem div_eight_sq_condDensityL1Dist_le_half_condDensityHellingerSq {ν : Measure Y}
    {f g : X → Y → ℝ} {x : X} (hf_nn : ∀ y, 0 ≤ f x y) (hg_nn : ∀ y, 0 ≤ g x y)
    (hf_one : ∫ y, f x y ∂ν = 1) (hg_one : ∫ y, g x y ∂ν = 1) :
    (1 / 8 : ℝ) * condDensityL1Dist ν f g x ^ 2 ≤
      (1 / 2 : ℝ) * condDensityHellingerSq ν f g x := by
  linarith [sq_condDensityL1Dist_le_four_mul_condDensityHellingerSq hf_nn hg_nn hf_one hg_one]

/-- Multiplying the totalization-guarded half-density ratio `condDensityHalfRatio f fStar x y` by
`fStar x y` recovers `√(f x y * fStar x y)` pointwise, without strict positivity hypotheses. -/
theorem integral_condDensityHalfRatio_mul_eq_integral_sqrt_mul {ν : Measure Y}
    {f fStar : X → Y → ℝ} {x : X} (hf_nn : ∀ y, 0 ≤ f x y) (hfStar_nn : ∀ y, 0 ≤ fStar x y) :
    ∫ y, condDensityHalfRatio f fStar x y * fStar x y ∂ν = ∫ y, √(f x y * fStar x y) ∂ν := by
  congr 1 with y
  exact condDensityHalfRatio_mul_eq_sqrt_mul (hf_nn y) (hfStar_nn y)

private lemma integral_sq_condDensityL1Dist_le_four_mul [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [SigmaFinite ν]
    {f g : X → Y → ℝ} (hf_m : Measurable (uncurry f)) (hf_n : ∀ x y, 0 ≤ f x y)
    (hf_1 : ∀ x, ∫ y, f x y ∂ν = 1) (hg_m : Measurable (uncurry g))
    (hg_n : ∀ x y, 0 ≤ g x y) (hg_1 : ∀ x, ∫ y, g x y ∂ν = 1) :
    ∫ x, condDensityL1Dist ν f g x ^ 2 ∂μ ≤ 4 * ∫ x, condDensityHellingerSq ν f g x ∂μ := by
  have hH_int : Integrable (condDensityHellingerSq ν f g) μ :=
    (integrable_const (2 : ℝ)).mono'
      (measurable_condDensityHellingerSq hf_m hg_m).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (condDensityHellingerSq_nonneg _ _ _ _)]
        exact condDensityHellingerSq_le_two (hf_n x) (hg_n x) (hf_1 x) (hg_1 x))
  have hL1_int : Integrable (fun x ↦ condDensityL1Dist ν f g x ^ 2) μ :=
    (hH_int.const_mul 4).mono'
      ((measurable_condDensityL1Dist hf_m hg_m).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_condDensityL1Dist_le_four_mul_condDensityHellingerSq
          (hf_n x) (hg_n x) (hf_1 x) (hg_1 x))
  rw [← integral_const_mul]
  exact integral_mono hL1_int (hH_int.const_mul 4) fun x ↦
    sq_condDensityL1Dist_le_four_mul_condDensityHellingerSq (hf_n x) (hg_n x) (hf_1 x) (hg_1 x)

end AffinityAndCauchySchwarz

/-! ### Sequential Hellinger exponential expectation bound -/

section SequentialExponentialBound

variable {Ω X Y : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace X] [MeasurableSpace Y]

omit [MeasurableSpace Ω] in
private lemma measurable_uncurry_condDensityHalfRatio {f fStar : X → Y → ℝ}
    (hf : Measurable (uncurry f)) (hfStar : Measurable (uncurry fStar)) :
    Measurable (uncurry (condDensityHalfRatio f fStar)) :=
  Real.continuous_sqrt.measurable.comp
    (Measurable.ite (measurableSet_eq_fun hfStar measurable_const)
      measurable_const (hf.div hfStar))

omit [MeasurableSpace Ω] in
private lemma integral_min_condDensityHalfRatio_le_exp
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [SigmaFinite ν] {f fStar : X → Y → ℝ}
    (hf_meas : Measurable (uncurry f)) (hf_nn : ∀ x y, 0 ≤ f x y)
    (hf_one : ∀ x, ∫ y, f x y ∂ν = 1) (hfStar_meas : Measurable (uncurry fStar))
    (hfStar_nn : ∀ x y, 0 ≤ fStar x y) (hfStar_one : ∀ x, ∫ y, fStar x y ∂ν = 1) (n : ℕ) :
    ∫ x, (∫ y, min (n : ℝ) (condDensityHalfRatio f fStar x y) * fStar x y ∂ν) ∂μ ≤
      Real.exp (-(1 / 2) * ∫ x, condDensityHellingerSq ν f fStar x ∂μ) := by
  let hn_fun : X × Y → ℝ := fun z ↦ min (n : ℝ) (condDensityHalfRatio f fStar z.1 z.2)
  have hhn_meas : Measurable hn_fun :=
    measurable_const.min (measurable_uncurry_condDensityHalfRatio hf_meas hfStar_meas)
  have hhn_nn : ∀ z, 0 ≤ hn_fun z := fun _ ↦
    le_min (Nat.cast_nonneg n) (condDensityHalfRatio_nonneg _ _ _ _)
  have hH_nn := condDensityHellingerSq_nonneg ν f fStar
  have hH_int : Integrable (condDensityHellingerSq ν f fStar) μ :=
    (integrable_const (2 : ℝ)).mono'
      (measurable_condDensityHellingerSq hf_meas hfStar_meas).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hH_nn x)]
        exact condDensityHellingerSq_le_two (hf_nn x) (hfStar_nn x) (hf_one x) (hfStar_one x))
  have hinner_le : ∀ x, ∫ y, hn_fun (x, y) * fStar x y ∂ν ≤
      1 - (1 / 2) * condDensityHellingerSq ν f fStar x := fun x ↦ by
    have hfStar_int := integrable_of_integral_eq_one (hfStar_one x)
    have hsqrt_int := integrable_sqrt_mul_of_integrable
      (integrable_of_integral_eq_one (hf_one x)) hfStar_int (hf_nn x) (hfStar_nn x)
    have hhn_f_int : Integrable (fun y ↦ hn_fun (x, y) * fStar x y) ν :=
      hsqrt_int.mono'
        ((hhn_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
          hfStar_int.1)
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hhn_nn (x, y)) (hfStar_nn x y)),
            ← condDensityHalfRatio_mul_eq_sqrt_mul (hf_nn x y) (hfStar_nn x y)]
          exact mul_le_mul_of_nonneg_right (min_le_right _ _) (hfStar_nn x y))
    calc
      ∫ y, hn_fun (x, y) * fStar x y ∂ν ≤ ∫ y, √(f x y * fStar x y) ∂ν := by
        refine integral_mono hhn_f_int hsqrt_int fun y ↦ ?_
        rw [← condDensityHalfRatio_mul_eq_sqrt_mul (hf_nn x y) (hfStar_nn x y)]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (hfStar_nn x y)
      _ = 1 - (1 / 2) * condDensityHellingerSq ν f fStar x :=
        integral_sqrt_mul_eq_one_sub_half_condDensityHellingerSq
          (hf_nn x) (hfStar_nn x) (hf_one x) (hfStar_one x)
  have hlhs_int : Integrable (fun x ↦ ∫ y, hn_fun (x, y) * fStar x y ∂ν) μ :=
    (integrable_const (1 : ℝ)).mono'
      (((hhn_meas.mul hfStar_meas).stronglyMeasurable).integral_prod_right').aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg
          (integral_nonneg fun y ↦ mul_nonneg (hhn_nn (x, y)) (hfStar_nn x y))]
        linarith [hinner_le x, hH_nn x])
  calc
    ∫ x, (∫ y, hn_fun (x, y) * fStar x y ∂ν) ∂μ
        ≤ ∫ x, (1 - (1 / 2) * condDensityHellingerSq ν f fStar x) ∂μ :=
          integral_mono hlhs_int ((integrable_const 1).sub (hH_int.const_mul (1 / 2))) hinner_le
    _ = 1 - (1 / 2) * ∫ x, condDensityHellingerSq ν f fStar x ∂μ := by
        rw [integral_sub (integrable_const 1) (hH_int.const_mul (1 / 2)), integral_const_mul]
        simp
    _ ≤ Real.exp (-(1 / 2) * ∫ x, condDensityHellingerSq ν f fStar x ∂μ) := by
        linarith [Real.add_one_le_exp (-(1 / 2) * ∫ x, condDensityHellingerSq ν f fStar x ∂μ)]

omit [MeasurableSpace Ω] in
private lemma stronglyMeasurable_integral_condHellingerSq
    {m : MeasurableSpace Ω} {D : Ω → Measure X} {ν : Measure Y} [SigmaFinite ν]
    {f fStar : X → Y → ℝ} (hD_meas : ∀ s : Set X, MeasurableSet s → Measurable[m] (fun ω ↦ D ω s))
    (hf : Measurable (uncurry f)) (hfStar : Measurable (uncurry fStar)) :
    StronglyMeasurable[m] (fun ω ↦ ∫ x, condDensityHellingerSq ν f fStar x ∂(D ω)) := by
  let κ : @Kernel Ω X m _ := ⟨D, @Measure.measurable_of_measurable_coe X Ω _ m D hD_meas⟩
  have hH : StronglyMeasurable (condDensityHellingerSq ν f fStar) :=
    (measurable_condDensityHellingerSq hf hfStar).stronglyMeasurable
  exact @StronglyMeasurable.integral_kernel Ω X m _ κ ℝ _ _ _ hH

/-- **Sequential Hellinger exponential expectation bound**: along an adapted sequential process
`(Xseq i, Yseq i)` where `(Xseq i, Yseq i)` has conditional covariate law `D i ω` and conditional
outcome density `fStar` given `ℱ i`, the product of Hellinger-tilted half-density ratios has
expectation at most `1` for any candidate conditional density `f`. -/
theorem integral_prod_condDensityHalfRatio_mul_exp_le_one
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {ν : Measure Y} [SigmaFinite ν]
    {N : ℕ} {Xseq : ℕ → Ω → X} {Yseq : ℕ → Ω → Y} {D : ℕ → Ω → Measure X} {f fStar : X → Y → ℝ}
    (hXY_meas : ∀ i < N, Measurable[ℱ (i + 1)] (fun ω ↦ (Xseq i ω, Yseq i ω)))
    (hD_prob : ∀ i < N, ∀ ω, IsProbabilityMeasure (D i ω))
    (hD_meas : ∀ i < N, ∀ s : Set X, MeasurableSet s → Measurable[ℱ i] (fun ω ↦ D i ω s))
    (hf_meas : Measurable (uncurry f)) (hf_nn : ∀ x y, 0 ≤ f x y)
    (hf_one : ∀ x, ∫ y, f x y ∂ν = 1) (hfStar_meas : Measurable (uncurry fStar))
    (hfStar_nn : ∀ x y, 0 ≤ fStar x y) (hfStar_one : ∀ x, ∫ y, fStar x y ∂ν = 1)
    (hcond : ∀ i < N, ∀ h : X × Y → ℝ, Measurable h → (∀ z, 0 ≤ h z) → (∃ B, ∀ z, h z ≤ B) →
      P[fun ω ↦ h (Xseq i ω, Yseq i ω) | ℱ i] =ᵐ[P]
        fun ω ↦ ∫ x, (∫ y, h (x, y) * fStar x y ∂ν) ∂(D i ω)) :
    Integrable (fun ω ↦ ∏ i ∈ Finset.range N,
      condDensityHalfRatio f fStar (Xseq i ω) (Yseq i ω) *
        Real.exp ((1 / 2) * ∫ x, condDensityHellingerSq ν f fStar x ∂(D i ω))) P ∧
    ∫ ω, (∏ i ∈ Finset.range N,
      condDensityHalfRatio f fStar (Xseq i ω) (Yseq i ω) *
        Real.exp ((1 / 2) * ∫ x, condDensityHellingerSq ν f fStar x ∂(D i ω))) ∂P ≤ 1 := by
  let W : ℕ → Ω → ℝ := fun i ω ↦ condDensityHalfRatio f fStar (Xseq i ω) (Yseq i ω) *
    Real.exp ((1 / 2) * ∫ x, condDensityHellingerSq ν f fStar x ∂(D i ω))
  let M : ℕ → Ω → ℝ := fun k ω ↦ ∏ i ∈ Finset.range k, W i ω
  have hr_meas := measurable_uncurry_condDensityHalfRatio hf_meas hfStar_meas
  have hH_meas := measurable_condDensityHellingerSq (ν := ν) hf_meas hfStar_meas
  suffices hmain : ∀ k ≤ N,
      (∀ ω, 0 ≤ M k ω) ∧ Measurable[ℱ k] (M k) ∧ Integrable (M k) P ∧ ∫ ω, M k ω ∂P ≤ 1 by
    exact ⟨(hmain N le_rfl).2.2.1, (hmain N le_rfl).2.2.2⟩
  intro k hk
  induction k with
  | zero =>
    refine ⟨fun _ ↦ by simp [M], ?_, ?_, by simp [M]⟩
    · simp only [M, Finset.range_zero, Finset.prod_empty]; exact measurable_const
    · simp only [M, Finset.range_zero, Finset.prod_empty]; exact integrable_const 1
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hk
    obtain ⟨hMk_nn, hMk_meas, hMk_int, hMk_le⟩ := ih (Nat.le_of_lt hkN)
    let I_H : Ω → ℝ := fun ω ↦ ∫ x, condDensityHellingerSq ν f fStar x ∂(D k ω)
    let E_k : Ω → ℝ := fun ω ↦ Real.exp ((1 / 2) * I_H ω)
    have hIH_sm :=
      stronglyMeasurable_integral_condHellingerSq (ν := ν) (hD_meas k hkN) hf_meas hfStar_meas
    have hIH_le : ∀ ω, I_H ω ≤ 2 := fun ω ↦ by
      have : IsProbabilityMeasure (D k ω) := hD_prob k hkN ω
      have hH_int : Integrable (condDensityHellingerSq ν f fStar) (D k ω) :=
        (integrable_const (2 : ℝ)).mono' hH_meas.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (condDensityHellingerSq_nonneg _ _ _ _)]
            exact condDensityHellingerSq_le_two (hf_nn x) (hfStar_nn x) (hf_one x) (hfStar_one x))
      calc
        I_H ω ≤ ∫ _, (2 : ℝ) ∂(D k ω) := integral_mono hH_int (integrable_const 2) fun x ↦
          condDensityHellingerSq_le_two (hf_nn x) (hfStar_nn x) (hf_one x) (hfStar_one x)
        _ = 2 := by simp
    have hEk_sm : StronglyMeasurable[ℱ k] E_k :=
      Real.continuous_exp.comp_stronglyMeasurable (hIH_sm.const_mul (1 / 2))
    have hEk_nn : ∀ ω, 0 ≤ E_k ω := fun _ ↦ Real.exp_nonneg _
    have hEk_le : ∀ ω, E_k ω ≤ Real.exp 1 := fun ω ↦ Real.exp_le_exp.mpr (by linarith [hIH_le ω])
    have hMsucc_eq : M (k + 1) = fun ω ↦ M k ω * W k ω := by
      ext ω; simp [M, Finset.prod_range_succ]
    have hMsucc_nn : ∀ ω, 0 ≤ M (k + 1) ω := fun ω ↦ by
      rw [hMsucc_eq]
      exact mul_nonneg (hMk_nn ω) (mul_nonneg (condDensityHalfRatio_nonneg _ _ _ _) (hEk_nn ω))
    have hMsucc_meas : Measurable[ℱ (k + 1)] (M (k + 1)) := by
      rw [hMsucc_eq]
      exact (hMk_meas.mono (ℱ.mono (Nat.le_succ k)) le_rfl).mul
        ((hr_meas.comp (hXY_meas k hkN)).mul
          (hEk_sm.measurable.mono (ℱ.mono (Nat.le_succ k)) le_rfl))
    have hMsucc_mΩ : Measurable (M (k + 1)) := hMsucc_meas.mono (ℱ.le (k + 1)) le_rfl
    let U : ℕ → Ω → ℝ := fun n ω ↦ min (n : ℝ) (M k ω)
    let hn_fun : ℕ → X × Y → ℝ := fun n z ↦ min (n : ℝ) (condDensityHalfRatio f fStar z.1 z.2)
    let Zn : ℕ → Ω → ℝ := fun n ω ↦ hn_fun n (Xseq k ω, Yseq k ω)
    let Fn : ℕ → Ω → ℝ := fun n ω ↦ U n ω * (Zn n ω * E_k ω)
    have hFn_meas : ∀ n, Measurable (Fn n) := fun n ↦
      (measurable_const.min (hMk_meas.mono (ℱ.le k) le_rfl)).mul
        (((measurable_const.min hr_meas).comp
          ((hXY_meas k hkN).mono (ℱ.le (k + 1)) le_rfl)).mul
          (hEk_sm.measurable.mono (ℱ.le k) le_rfl))
    have hFn_nn : ∀ n ω, 0 ≤ Fn n ω := fun n ω ↦
      mul_nonneg (le_min (Nat.cast_nonneg n) (hMk_nn ω))
        (mul_nonneg (le_min (Nat.cast_nonneg n) (condDensityHalfRatio_nonneg _ _ _ _)) (hEk_nn ω))
    have hFn_bdd : ∀ n, Integrable (Fn n) P := fun n ↦ by
      refine (integrable_const ((n : ℝ) * ((n : ℝ) * Real.exp 1))).mono'
        (hFn_meas n).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hFn_nn n ω)]
      refine mul_le_mul (min_le_left _ _) ?_ (mul_nonneg (le_min (Nat.cast_nonneg n)
        (condDensityHalfRatio_nonneg _ _ _ _)) (hEk_nn ω)) (Nat.cast_nonneg n)
      exact mul_le_mul (min_le_left _ _) (hEk_le ω) (hEk_nn ω) (Nat.cast_nonneg n)
    have hFn_int_le : ∀ n, ∫ ω, Fn n ω ∂P ≤ 1 := fun n ↦ by
      let Vn : Ω → ℝ := fun ω ↦ U n ω * E_k ω
      have hVn_sm : StronglyMeasurable[ℱ k] Vn :=
        ((measurable_const.min hMk_meas).stronglyMeasurable).mul hEk_sm
      have hZn_int : Integrable (Zn n) P :=
        (integrable_const (n : ℝ)).mono'
          (((measurable_const.min hr_meas).comp
            ((hXY_meas k hkN).mono (ℱ.le (k + 1)) le_rfl))).aestronglyMeasurable
          (Eventually.of_forall fun _ ↦ by
            rw [Real.norm_eq_abs,
              abs_of_nonneg (le_min (Nat.cast_nonneg n) (condDensityHalfRatio_nonneg _ _ _ _))]
            exact min_le_left _ _)
      have hVZn_eq : Fn n = Vn * Zn n := by ext ω; dsimp [Fn, Vn]; ring
      have hpull := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := ℱ k)
        hVn_sm (hVZn_eq ▸ hFn_bdd n) hZn_int
      have hce := hcond k hkN (hn_fun n) (measurable_const.min hr_meas)
        (fun _ ↦ le_min (Nat.cast_nonneg n) (condDensityHalfRatio_nonneg _ _ _ _))
        ⟨n, fun _ ↦ min_le_left _ _⟩
      have hae_le : P[Vn * Zn n | ℱ k] ≤ᵐ[P] U n := by
        filter_upwards [hpull, hce] with ω h1 h2
        have : IsProbabilityMeasure (D k ω) := hD_prob k hkN ω
        have hstep := integral_min_condDensityHalfRatio_le_exp (μ := D k ω)
          hf_meas hf_nn hf_one hfStar_meas hfStar_nn hfStar_one n
        rw [h1, Pi.mul_apply, h2]
        calc
          Vn ω * ∫ x, (∫ y, hn_fun n (x, y) * fStar x y ∂ν) ∂(D k ω)
              ≤ Vn ω * Real.exp (-(1 / 2) * I_H ω) :=
                mul_le_mul_of_nonneg_left hstep
                  (mul_nonneg (le_min (Nat.cast_nonneg n) (hMk_nn ω)) (hEk_nn ω))
          _ = U n ω * (E_k ω * Real.exp (-(1 / 2) * I_H ω)) := by dsimp [Vn]; ring
          _ = U n ω := by dsimp [E_k]; rw [← Real.exp_add]; ring_nf; simp
      have hUn_int : Integrable (U n) P :=
        hMk_int.mono' (measurable_const.min (hMk_meas.mono (ℱ.le k) le_rfl)).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Nat.cast_nonneg n) (hMk_nn ω))]
            exact min_le_right _ _)
      calc
        ∫ ω, Fn n ω ∂P = ∫ ω, (Vn * Zn n) ω ∂P := by rw [hVZn_eq]
        _ = ∫ ω, P[Vn * Zn n | ℱ k] ω ∂P := (integral_condExp (ℱ.le k)).symm
        _ ≤ ∫ ω, U n ω ∂P := integral_mono_ae integrable_condExp hUn_int hae_le
        _ ≤ ∫ ω, M k ω ∂P := integral_mono hUn_int hMk_int fun _ ↦ min_le_right _ _
        _ ≤ 1 := hMk_le
    have hFn_mono : Monotone fun n ω ↦ ENNReal.ofReal (Fn n ω) := fun m n hmn ω ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have hmnR : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      exact mul_le_mul (min_le_min_right _ hmnR)
        (mul_le_mul_of_nonneg_right (min_le_min_right _ hmnR) (hEk_nn ω))
        (mul_nonneg (le_min (Nat.cast_nonneg m) (condDensityHalfRatio_nonneg _ _ _ _)) (hEk_nn ω))
        (le_min (Nat.cast_nonneg n) (hMk_nn ω))
    have hFn_sup : (fun ω ↦ ENNReal.ofReal (M (k + 1) ω)) =
        fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (Fn n ω) := by
      ext ω; apply le_antisymm
      · obtain ⟨n1, hn1⟩ := exists_nat_ge (M k ω)
        obtain ⟨n2, hn2⟩ := exists_nat_ge (condDensityHalfRatio f fStar (Xseq k ω) (Yseq k ω))
        let N0 := max n1 n2
        have hMk_eq : U N0 ω = M k ω :=
          min_eq_right (hn1.trans (Nat.cast_le.mpr (le_max_left _ _)))
        have hZ_eq : Zn N0 ω = condDensityHalfRatio f fStar (Xseq k ω) (Yseq k ω) :=
          min_eq_right (hn2.trans (Nat.cast_le.mpr (le_max_right _ _)))
        have heq : Fn N0 ω = M (k + 1) ω := by rw [hMsucc_eq]; dsimp [Fn, W]; rw [hMk_eq, hZ_eq]
        rw [← heq]; exact le_iSup (fun n : ℕ ↦ ENNReal.ofReal (Fn n ω)) N0
      · refine iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_
        rw [hMsucc_eq]
        exact mul_le_mul (min_le_right _ _)
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (hEk_nn ω))
          (mul_nonneg (le_min (Nat.cast_nonneg n)
            (condDensityHalfRatio_nonneg _ _ _ _)) (hEk_nn ω))
          (hMk_nn ω)
    have hlintegral_le : ∫⁻ ω, ENNReal.ofReal (M (k + 1) ω) ∂P ≤ 1 := by
      rw [hFn_sup, lintegral_iSup (fun n ↦ (hFn_meas n).ennreal_ofReal) hFn_mono]
      refine iSup_le fun n ↦ ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hFn_bdd n) (Eventually.of_forall (hFn_nn n))]
      exact ENNReal.ofReal_le_one.mpr (hFn_int_le n)
    refine ⟨hMsucc_nn, hMsucc_meas, ⟨hMsucc_mΩ.aestronglyMeasurable, ?_⟩, ?_⟩
    · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hMsucc_nn)]
      exact lt_of_le_of_lt hlintegral_le ENNReal.one_lt_top
    · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hMsucc_nn)
        hMsucc_mΩ.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hlintegral_le)

end SequentialExponentialBound

/-! ### Martingale conditional-density maximum likelihood bounds -/

section MartingaleMLE

variable {Ω X Y : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace X] [MeasurableSpace Y]

private lemma prob_condHellingerSq_le_of_exp_bound
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure Y}
    {N : ℕ} {Xseq : ℕ → Ω → X} {Yseq : ℕ → Ω → Y} {D : ℕ → Ω → Measure X}
    {F : Finset (X → Y → ℝ)} {fStar : X → Y → ℝ} {fHat : Ω → X → Y → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hfHat_mem : ∀ ω, fHat ω ∈ F)
    (hratio_ge : ∀ᵐ ω ∂P,
      1 ≤ ∏ i ∈ Finset.range N, condDensityHalfRatio (fHat ω) fStar (Xseq i ω) (Yseq i ω))
    (hexp : ∀ f ∈ F,
      Integrable (fun ω ↦ ∏ i ∈ Finset.range N,
        condDensityHalfRatio f fStar (Xseq i ω) (Yseq i ω) *
          Real.exp ((1 / 2) * ∫ x, condDensityHellingerSq ν f fStar x ∂(D i ω))) P ∧
      ∫ ω, (∏ i ∈ Finset.range N,
        condDensityHalfRatio f fStar (Xseq i ω) (Yseq i ω) *
          Real.exp ((1 / 2) * ∫ x, condDensityHellingerSq ν f fStar x ∂(D i ω))) ∂P ≤ 1) :
    1 - δ ≤ P.real {ω |
      ∑ i ∈ Finset.range N, ∫ x, condDensityHellingerSq ν (fHat ω) fStar x ∂(D i ω) ≤
        2 * Real.log ((F.card : ℝ) / δ)} := by
  let Mf : (X → Y → ℝ) → Ω → ℝ := fun f ω ↦ ∏ i ∈ Finset.range N,
    condDensityHalfRatio f fStar (Xseq i ω) (Yseq i ω) *
      Real.exp ((1 / 2) * ∫ x, condDensityHellingerSq ν f fStar x ∂(D i ω))
  let S : Ω → ℝ := fun ω ↦ ∑ f ∈ F, Mf f ω
  have hMf_nn : ∀ f ω, 0 ≤ Mf f ω := fun _ _ ↦
    Finset.prod_nonneg fun _ _ ↦
      mul_nonneg (condDensityHalfRatio_nonneg _ _ _ _) (Real.exp_nonneg _)
  have hS_nn : ∀ ω, 0 ≤ S ω := fun ω ↦ Finset.sum_nonneg fun f _ ↦ hMf_nn f ω
  have hfinset_sum : ∀ (G : Finset (X → Y → ℝ)), (∀ f ∈ G, Integrable (Mf f) P ∧
      ∫ ω, Mf f ω ∂P ≤ 1) → Integrable (fun ω ↦ ∑ f ∈ G, Mf f ω) P ∧
        ∫ ω, (∑ f ∈ G, Mf f ω) ∂P ≤ (G.card : ℝ) := by
    intro G; induction G using Finset.cons_induction with
    | empty => intro _; simp
    | cons f₀ G hf₀ ih =>
      intro hG
      have h0 := hG f₀ (Finset.mem_cons_self f₀ G)
      obtain ⟨hGi, hGle⟩ := ih fun f hf ↦ hG f (Finset.mem_cons_of_mem hf)
      have heq : (fun ω ↦ ∑ f ∈ Finset.cons f₀ G hf₀, Mf f ω) =
          fun ω ↦ Mf f₀ ω + ∑ f ∈ G, Mf f ω := by ext ω; simp
      rw [heq, Finset.card_cons, Nat.cast_add, Nat.cast_one]
      exact ⟨h0.1.add hGi, by rw [integral_add h0.1 hGi]; linarith [h0.2]⟩
  obtain ⟨hS_int, hS_int_le⟩ := hfinset_sum F hexp
  obtain ⟨ω₀⟩ := Measure.nonempty_of_neZero P
  have hF_pos : (0 : ℝ) < (F.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨fHat ω₀, hfHat_mem ω₀⟩)
  let c : ℝ := (F.card : ℝ) / δ
  have hc_pos : 0 < c := div_pos hF_pos hδ
  have hmarkov : P.real {ω | c ≤ S ω} ≤ δ := by
    have hmeas_set : NullMeasurableSet {ω | c ≤ S ω} P :=
      nullMeasurableSet_le aemeasurable_const hS_int.1.aemeasurable
    have hmul : c * P.real {ω | c ≤ S ω} ≤ ∫ ω, S ω ∂P := calc
      c * P.real {ω | c ≤ S ω} = ∫ ω, {ω' | c ≤ S ω'}.indicator (fun _ ↦ c) ω ∂P := by
          rw [integral_indicator₀ hmeas_set, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω, S ω ∂P := integral_mono ((integrable_const c).indicator₀ hmeas_set) hS_int
          fun ω ↦ by by_cases hω : c ≤ S ω <;> simp [hω, hS_nn ω]
    have hdiv : (F.card : ℝ) / c = δ := by dsimp [c]; field_simp [ne_of_gt hF_pos, ne_of_gt hδ]
    exact hdiv ▸ (le_div_iff₀' hc_pos).mpr (hmul.trans hS_int_le)
  let A : Set Ω := {ω |
    ∑ i ∈ Finset.range N, ∫ x, condDensityHellingerSq ν (fHat ω) fStar x ∂(D i ω) ≤
      2 * Real.log ((F.card : ℝ) / δ)}
  let E0 : Set Ω := {ω |
    ¬ (1 ≤ ∏ i ∈ Finset.range N, condDensityHalfRatio (fHat ω) fStar (Xseq i ω) (Yseq i ω))}
  have hE0_null : P E0 = 0 := by rwa [ae_iff] at hratio_ge
  have hAc_sub : Aᶜ ⊆ {ω | c ≤ S ω} ∪ E0 := fun ω hωA ↦ by
    by_cases hω0 : ω ∈ E0
    · exact Or.inr hω0
    · left
      have hrat := not_not.mp hω0
      have hgt : 2 * Real.log c <
          ∑ i ∈ Finset.range N, ∫ x, condDensityHellingerSq ν (fHat ω) fStar x ∂(D i ω) :=
        not_le.mp hωA
      have hlog : Real.log c < ∑ i ∈ Finset.range N,
          (1 / 2) * ∫ x, condDensityHellingerSq ν (fHat ω) fStar x ∂(D i ω) := by
        rw [← Finset.mul_sum]; linarith
      have hexp_lt : c < ∏ i ∈ Finset.range N,
          Real.exp ((1 / 2) * ∫ x, condDensityHellingerSq ν (fHat ω) fStar x ∂(D i ω)) := by
        rw [← Real.exp_sum, ← Real.exp_log hc_pos]; exact Real.exp_lt_exp.mpr hlog
      have hc_le_Mf : c ≤ Mf (fHat ω) ω := by
        dsimp [Mf]; rw [Finset.prod_mul_distrib]
        calc
          c = 1 * c := (one_mul c).symm
          _ ≤ (∏ i ∈ Finset.range N, condDensityHalfRatio (fHat ω) fStar (Xseq i ω) (Yseq i ω)) *
                ∏ i ∈ Finset.range N,
                  Real.exp ((1 / 2) * ∫ x, condDensityHellingerSq ν (fHat ω) fStar x ∂(D i ω)) :=
              mul_le_mul hrat (le_of_lt hexp_lt) (le_of_lt hc_pos)
                (Finset.prod_nonneg fun _ _ ↦ condDensityHalfRatio_nonneg _ _ _ _)
      exact hc_le_Mf.trans (Finset.single_le_sum (fun f _ ↦ hMf_nn f ω) (hfHat_mem ω))
  have hPAc_le : P.real Aᶜ ≤ δ := by
    have hP_le : P Aᶜ ≤ P {ω | c ≤ S ω} := calc
      P Aᶜ ≤ P ({ω | c ≤ S ω} ∪ E0) := measure_mono hAc_sub
      _ ≤ P {ω | c ≤ S ω} + P E0 := measure_union_le _ _
      _ = P {ω | c ≤ S ω} := by rw [hE0_null, add_zero]
    exact (ENNReal.toReal_mono (measure_ne_top P _) hP_le).trans hmarkov
  have huniv : (1 : ℝ) ≤ P.real A + P.real Aᶜ := by
    have h1 : (1 : ℝ≥0∞) ≤ P A + P Aᶜ := by
      rw [← measure_univ (μ := P), ← union_compl_self A]; exact measure_union_le A Aᶜ
    have h2 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top P A, measure_ne_top P Aᶜ⟩) h1
    rwa [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top P A) (measure_ne_top P Aᶜ)] at h2
  linarith

private lemma ae_pos_fStar_of_integral_zero
    {P : Measure Ω} [IsProbabilityMeasure P] {Xseq : Ω → X} {Yseq : Ω → Y} {fStar : X → Y → ℝ}
    (hXY_meas : Measurable (fun ω ↦ (Xseq ω, Yseq ω))) (hfStar_meas : Measurable (uncurry fStar))
    (hfStar_nn : ∀ x y, 0 ≤ fStar x y)
    (hint0 : ∫ ω, (if fStar (Xseq ω) (Yseq ω) = 0 then (1 : ℝ) else 0) ∂P = 0) :
    ∀ᵐ ω ∂P, 0 < fStar (Xseq ω) (Yseq ω) := by
  let h0 : X × Y → ℝ := fun z ↦ if uncurry fStar z = 0 then 1 else 0
  have hh0_meas : Measurable h0 :=
    Measurable.ite (measurableSet_eq_fun hfStar_meas measurable_const)
      measurable_const measurable_const
  have hh0_nn : ∀ z, 0 ≤ h0 z := fun z ↦ by dsimp [h0]; split_ifs <;> norm_num
  have hh0_le : ∀ z, h0 z ≤ 1 := fun z ↦ by dsimp [h0]; split_ifs <;> norm_num
  have hZ_int : Integrable (fun ω ↦ h0 (Xseq ω, Yseq ω)) P :=
    (integrable_const (1 : ℝ)).mono' (hh0_meas.comp hXY_meas).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hh0_nn _)]; exact hh0_le _)
  have hae_zero : (fun ω ↦ h0 (Xseq ω, Yseq ω)) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ hh0_nn _) hZ_int).mp hint0
  filter_upwards [hae_zero] with ω hω
  have hne : fStar (Xseq ω) (Yseq ω) ≠ 0 := fun heq ↦ by
    have h1 : h0 (Xseq ω, Yseq ω) = 1 := by simp [h0, uncurry, heq]
    linarith [show h0 (Xseq ω, Yseq ω) = 0 from hω]
  exact lt_of_le_of_ne (hfStar_nn _ _) (Ne.symm hne)

private lemma ae_pos_fStar_of_cond
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {ν : Measure Y}
    {Xseq : Ω → X} {Yseq : Ω → Y} {D : Ω → Measure X} {fStar : X → Y → ℝ} {i : ℕ}
    (hXY_meas : Measurable[ℱ (i + 1)] (fun ω ↦ (Xseq ω, Yseq ω)))
    (hfStar_meas : Measurable (uncurry fStar)) (hfStar_nn : ∀ x y, 0 ≤ fStar x y)
    (hcond_i : ∀ h : X × Y → ℝ, Measurable h → (∀ z, 0 ≤ h z) → (∃ B, ∀ z, h z ≤ B) →
      P[fun ω ↦ h (Xseq ω, Yseq ω) | ℱ i] =ᵐ[P]
        fun ω ↦ ∫ x, (∫ y, h (x, y) * fStar x y ∂ν) ∂(D ω)) :
    ∀ᵐ ω ∂P, 0 < fStar (Xseq ω) (Yseq ω) := by
  refine ae_pos_fStar_of_integral_zero (hXY_meas.mono (ℱ.le (i + 1)) le_rfl)
    hfStar_meas hfStar_nn ?_
  let h0 : X × Y → ℝ := fun z ↦ if uncurry fStar z = 0 then 1 else 0
  have hh0_m : Measurable h0 :=
    Measurable.ite (measurableSet_eq_fun hfStar_meas measurable_const)
      measurable_const measurable_const
  have hce := hcond_i h0 hh0_m (fun _ ↦ by dsimp [h0]; split_ifs <;> norm_num)
    ⟨1, fun _ ↦ by dsimp [h0]; split_ifs <;> norm_num⟩
  have hmul0 : ∀ x y, h0 (x, y) * fStar x y = 0 := fun x y ↦ by
    dsimp [h0, uncurry]; split_ifs with hz <;> simp [hz]
  rw [show (fun ω ↦ if fStar (Xseq ω) (Yseq ω) = 0 then (1 : ℝ) else 0) =
    fun ω ↦ h0 (Xseq ω, Yseq ω) from rfl, ← integral_condExp (ℱ.le i)]
  have hce0 : P[fun ω ↦ h0 (Xseq ω, Yseq ω) | ℱ i] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hce] with ω hω; simp [hω, hmul0]
  rw [integral_congr_ae hce0, integral_const, smul_zero]

omit [MeasurableSpace X] [MeasurableSpace Y] in
private lemma ae_ratio_ge_one_of_likelihood_le
    {P : Measure Ω} {N : ℕ} {Xseq : ℕ → Ω → X} {Yseq : ℕ → Ω → Y}
    {fStar : X → Y → ℝ} {fHat : Ω → X → Y → ℝ}
    (hfHat_nn : ∀ ω i, i < N → 0 ≤ fHat ω (Xseq i ω) (Yseq i ω))
    (hpos : ∀ i < N, ∀ᵐ ω ∂P, 0 < fStar (Xseq i ω) (Yseq i ω))
    (hmle : ∀ᵐ ω ∂P, ∏ i ∈ Finset.range N, fStar (Xseq i ω) (Yseq i ω) ≤
      ∏ i ∈ Finset.range N, fHat ω (Xseq i ω) (Yseq i ω)) :
    ∀ᵐ ω ∂P,
      1 ≤ ∏ i ∈ Finset.range N, condDensityHalfRatio (fHat ω) fStar (Xseq i ω) (Yseq i ω) := by
  have hall_pos : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range N, 0 < fStar (Xseq i ω) (Yseq i ω) :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun i hi ↦ hpos i (Finset.mem_range.mp hi)
  filter_upwards [hall_pos, hmle] with ω hω_pos hω_mle
  have hdiv_ge : 1 ≤ (∏ i ∈ Finset.range N, fHat ω (Xseq i ω) (Yseq i ω)) /
      (∏ i ∈ Finset.range N, fStar (Xseq i ω) (Yseq i ω)) :=
    (one_le_div (Finset.prod_pos hω_pos)).mpr hω_mle
  have hdiv_eq : (∏ i ∈ Finset.range N, fHat ω (Xseq i ω) (Yseq i ω)) /
      (∏ i ∈ Finset.range N, fStar (Xseq i ω) (Yseq i ω)) =
      ∏ i ∈ Finset.range N, (if fStar (Xseq i ω) (Yseq i ω) = 0 then 1
        else fHat ω (Xseq i ω) (Yseq i ω) / fStar (Xseq i ω) (Yseq i ω)) := by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i hi ↦
      (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (ne_of_gt (hω_pos i hi))).symm
  have hsqrt_ge : 1 ≤ √(∏ i ∈ Finset.range N, (if fStar (Xseq i ω) (Yseq i ω) = 0 then 1
      else fHat ω (Xseq i ω) (Yseq i ω) / fStar (Xseq i ω) (Yseq i ω))) := by
    rw [← hdiv_eq, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hdiv_ge
  rwa [Real.sqrt_prod _ fun i hi ↦ by
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (ne_of_gt (hω_pos i hi))]
    exact div_nonneg (hfHat_nn ω i (Finset.mem_range.mp hi)) (le_of_lt (hω_pos i hi))] at hsqrt_ge

omit [MeasurableSpace X] [MeasurableSpace Y] in
private lemma ae_likelihood_le_of_log_likelihood_le
    {P : Measure Ω} {N : ℕ} {Xseq : ℕ → Ω → X} {Yseq : ℕ → Ω → Y}
    {fStar : X → Y → ℝ} {fHat : Ω → X → Y → ℝ}
    (hpos_star : ∀ i < N, ∀ᵐ ω ∂P, 0 < fStar (Xseq i ω) (Yseq i ω))
    (hpos_hat : ∀ᵐ ω ∂P, ∀ i < N, 0 < fHat ω (Xseq i ω) (Yseq i ω))
    (hlog : ∀ᵐ ω ∂P, ∑ i ∈ Finset.range N, Real.log (fStar (Xseq i ω) (Yseq i ω)) ≤
      ∑ i ∈ Finset.range N, Real.log (fHat ω (Xseq i ω) (Yseq i ω))) :
    ∀ᵐ ω ∂P, ∏ i ∈ Finset.range N, fStar (Xseq i ω) (Yseq i ω) ≤
      ∏ i ∈ Finset.range N, fHat ω (Xseq i ω) (Yseq i ω) := by
  have hall_star : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range N, 0 < fStar (Xseq i ω) (Yseq i ω) :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun i hi ↦ hpos_star i (Finset.mem_range.mp hi)
  filter_upwards [hall_star, hpos_hat, hlog] with ω hω_s hω_h hω_log
  rw [← Real.log_le_log_iff (Finset.prod_pos hω_s)
      (Finset.prod_pos fun i hi ↦ hω_h i (Finset.mem_range.mp hi)),
    Real.log_prod fun i hi ↦ ne_of_gt (hω_s i hi),
    Real.log_prod fun i hi ↦ ne_of_gt (hω_h i (Finset.mem_range.mp hi))]
  exact hω_log

/-- **Sequential conditional-density Hellinger MLE bound (multiplicative likelihood form)**:
for any finite family `F` of conditional probability densities and any `F`-valued estimator `fHat`
whose empirical likelihood dominates that of `fStar` almost surely, the cumulative expected
squared Hellinger error across `N` adapted steps is at most `2 log (|F| / δ)` with probability at
least `1 - δ`. -/
theorem seq_condHellingerSq_le_two_mul_log_div_of_likelihood_le
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {ν : Measure Y} [SigmaFinite ν]
    {N : ℕ} {Xseq : ℕ → Ω → X} {Yseq : ℕ → Ω → Y} {D : ℕ → Ω → Measure X}
    {F : Finset (X → Y → ℝ)} {fStar : X → Y → ℝ} {fHat : Ω → X → Y → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hXY_meas : ∀ i < N, Measurable[ℱ (i + 1)] (fun ω ↦ (Xseq i ω, Yseq i ω)))
    (hD_prob : ∀ i < N, ∀ ω, IsProbabilityMeasure (D i ω))
    (hD_meas : ∀ i < N, ∀ s : Set X, MeasurableSet s → Measurable[ℱ i] (fun ω ↦ D i ω s))
    (hF_meas : ∀ f ∈ F, Measurable (uncurry f)) (hF_nn : ∀ f ∈ F, ∀ x y, 0 ≤ f x y)
    (hF_one : ∀ f ∈ F, ∀ x, ∫ y, f x y ∂ν = 1) (hfStar_meas : Measurable (uncurry fStar))
    (hfStar_nn : ∀ x y, 0 ≤ fStar x y) (hfStar_one : ∀ x, ∫ y, fStar x y ∂ν = 1)
    (hcond : ∀ i < N, ∀ h : X × Y → ℝ, Measurable h → (∀ z, 0 ≤ h z) → (∃ B, ∀ z, h z ≤ B) →
      P[fun ω ↦ h (Xseq i ω, Yseq i ω) | ℱ i] =ᵐ[P]
        fun ω ↦ ∫ x, (∫ y, h (x, y) * fStar x y ∂ν) ∂(D i ω))
    (hfHat_mem : ∀ ω, fHat ω ∈ F)
    (hmle : ∀ᵐ ω ∂P, ∏ i ∈ Finset.range N, fStar (Xseq i ω) (Yseq i ω) ≤
      ∏ i ∈ Finset.range N, fHat ω (Xseq i ω) (Yseq i ω)) :
    1 - δ ≤ P.real {ω |
      ∑ i ∈ Finset.range N, ∫ x, condDensityHellingerSq ν (fHat ω) fStar x ∂(D i ω) ≤
        2 * Real.log ((F.card : ℝ) / δ)} := by
  have hpos : ∀ i < N, ∀ᵐ ω ∂P, 0 < fStar (Xseq i ω) (Yseq i ω) := fun i hi ↦
    ae_pos_fStar_of_cond (hXY_meas i hi) hfStar_meas hfStar_nn (hcond i hi)
  have hrat := ae_ratio_ge_one_of_likelihood_le
    (fun ω _ _ ↦ hF_nn (fHat ω) (hfHat_mem ω) _ _) hpos hmle
  refine prob_condHellingerSq_le_of_exp_bound hδ hfHat_mem hrat fun f hf ↦ ?_
  exact integral_prod_condDensityHalfRatio_mul_exp_le_one hXY_meas hD_prob hD_meas
    (hF_meas f hf) (hF_nn f hf) (hF_one f hf) hfStar_meas hfStar_nn hfStar_one hcond

/-- **Sequential conditional-density `L¹` MLE bound (multiplicative likelihood form)**:
under the hypotheses of `seq_condHellingerSq_le_two_mul_log_div_of_likelihood_le`, the cumulative
expected squared `L¹(ν)` error across `N` adapted steps is at most `8 log (|F| / δ)` with
probability at least `1 - δ`. -/
theorem seq_condL1Sq_le_eight_mul_log_div_of_likelihood_le
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {ν : Measure Y} [SigmaFinite ν]
    {N : ℕ} {Xseq : ℕ → Ω → X} {Yseq : ℕ → Ω → Y} {D : ℕ → Ω → Measure X}
    {F : Finset (X → Y → ℝ)} {fStar : X → Y → ℝ} {fHat : Ω → X → Y → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hXY_meas : ∀ i < N, Measurable[ℱ (i + 1)] (fun ω ↦ (Xseq i ω, Yseq i ω)))
    (hD_prob : ∀ i < N, ∀ ω, IsProbabilityMeasure (D i ω))
    (hD_meas : ∀ i < N, ∀ s : Set X, MeasurableSet s → Measurable[ℱ i] (fun ω ↦ D i ω s))
    (hF_meas : ∀ f ∈ F, Measurable (uncurry f)) (hF_nn : ∀ f ∈ F, ∀ x y, 0 ≤ f x y)
    (hF_one : ∀ f ∈ F, ∀ x, ∫ y, f x y ∂ν = 1) (hfStar_meas : Measurable (uncurry fStar))
    (hfStar_nn : ∀ x y, 0 ≤ fStar x y) (hfStar_one : ∀ x, ∫ y, fStar x y ∂ν = 1)
    (hcond : ∀ i < N, ∀ h : X × Y → ℝ, Measurable h → (∀ z, 0 ≤ h z) → (∃ B, ∀ z, h z ≤ B) →
      P[fun ω ↦ h (Xseq i ω, Yseq i ω) | ℱ i] =ᵐ[P]
        fun ω ↦ ∫ x, (∫ y, h (x, y) * fStar x y ∂ν) ∂(D i ω))
    (hfHat_mem : ∀ ω, fHat ω ∈ F)
    (hmle : ∀ᵐ ω ∂P, ∏ i ∈ Finset.range N, fStar (Xseq i ω) (Yseq i ω) ≤
      ∏ i ∈ Finset.range N, fHat ω (Xseq i ω) (Yseq i ω)) :
    1 - δ ≤ P.real {ω |
      ∑ i ∈ Finset.range N, ∫ x, condDensityL1Dist ν (fHat ω) fStar x ^ 2 ∂(D i ω) ≤
        8 * Real.log ((F.card : ℝ) / δ)} := by
  have hH := seq_condHellingerSq_le_two_mul_log_div_of_likelihood_le hδ hXY_meas hD_prob hD_meas
    hF_meas hF_nn hF_one hfStar_meas hfStar_nn hfStar_one hcond hfHat_mem hmle
  refine hH.trans (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω hω ↦ ?_))
  simp only [mem_ofPred_eq] at hω ⊢
  have hsum_le : ∑ i ∈ Finset.range N, ∫ x, condDensityL1Dist ν (fHat ω) fStar x ^ 2 ∂(D i ω) ≤
      4 * ∑ i ∈ Finset.range N, ∫ x, condDensityHellingerSq ν (fHat ω) fStar x ∂(D i ω) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have : IsProbabilityMeasure (D i ω) := hD_prob i (Finset.mem_range.mp hi) ω
    exact integral_sq_condDensityL1Dist_le_four_mul
      (hF_meas (fHat ω) (hfHat_mem ω)) (hF_nn (fHat ω) (hfHat_mem ω))
      (hF_one (fHat ω) (hfHat_mem ω)) hfStar_meas hfStar_nn hfStar_one
  linarith

/-- **Sequential conditional-density Hellinger MLE bound (additive log-likelihood form)**:
when `fHat ω` is strictly positive along observed pairs almost surely and dominates `fStar` in
cumulative log-likelihood, the cumulative expected squared Hellinger error is at most
`2 log (|F| / δ)` with probability at least `1 - δ`. -/
theorem seq_condHellingerSq_le_two_mul_log_div_of_log_likelihood_le
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {ν : Measure Y} [SigmaFinite ν]
    {N : ℕ} {Xseq : ℕ → Ω → X} {Yseq : ℕ → Ω → Y} {D : ℕ → Ω → Measure X}
    {F : Finset (X → Y → ℝ)} {fStar : X → Y → ℝ} {fHat : Ω → X → Y → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hXY_meas : ∀ i < N, Measurable[ℱ (i + 1)] (fun ω ↦ (Xseq i ω, Yseq i ω)))
    (hD_prob : ∀ i < N, ∀ ω, IsProbabilityMeasure (D i ω))
    (hD_meas : ∀ i < N, ∀ s : Set X, MeasurableSet s → Measurable[ℱ i] (fun ω ↦ D i ω s))
    (hF_meas : ∀ f ∈ F, Measurable (uncurry f)) (hF_nn : ∀ f ∈ F, ∀ x y, 0 ≤ f x y)
    (hF_one : ∀ f ∈ F, ∀ x, ∫ y, f x y ∂ν = 1) (hfStar_meas : Measurable (uncurry fStar))
    (hfStar_nn : ∀ x y, 0 ≤ fStar x y) (hfStar_one : ∀ x, ∫ y, fStar x y ∂ν = 1)
    (hcond : ∀ i < N, ∀ h : X × Y → ℝ, Measurable h → (∀ z, 0 ≤ h z) → (∃ B, ∀ z, h z ≤ B) →
      P[fun ω ↦ h (Xseq i ω, Yseq i ω) | ℱ i] =ᵐ[P]
        fun ω ↦ ∫ x, (∫ y, h (x, y) * fStar x y ∂ν) ∂(D i ω))
    (hfHat_mem : ∀ ω, fHat ω ∈ F)
    (hfHat_pos : ∀ᵐ ω ∂P, ∀ i < N, 0 < fHat ω (Xseq i ω) (Yseq i ω))
    (hlog_mle : ∀ᵐ ω ∂P, ∑ i ∈ Finset.range N, Real.log (fStar (Xseq i ω) (Yseq i ω)) ≤
      ∑ i ∈ Finset.range N, Real.log (fHat ω (Xseq i ω) (Yseq i ω))) :
    1 - δ ≤ P.real {ω |
      ∑ i ∈ Finset.range N, ∫ x, condDensityHellingerSq ν (fHat ω) fStar x ∂(D i ω) ≤
        2 * Real.log ((F.card : ℝ) / δ)} :=
  seq_condHellingerSq_le_two_mul_log_div_of_likelihood_le hδ hXY_meas hD_prob hD_meas
    hF_meas hF_nn hF_one hfStar_meas hfStar_nn hfStar_one hcond hfHat_mem
    (ae_likelihood_le_of_log_likelihood_le
      (fun i hi ↦ ae_pos_fStar_of_cond (hXY_meas i hi) hfStar_meas hfStar_nn (hcond i hi))
      hfHat_pos hlog_mle)

/-- **Sequential conditional-density `L¹` MLE bound (additive log-likelihood form)**:
when `fHat ω` is strictly positive along observed pairs almost surely and dominates `fStar` in
cumulative log-likelihood, the cumulative expected squared `L¹(ν)` error is at most
`8 log (|F| / δ)` with probability at least `1 - δ`. -/
theorem seq_condL1Sq_le_eight_mul_log_div_of_log_likelihood_le
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {ν : Measure Y} [SigmaFinite ν]
    {N : ℕ} {Xseq : ℕ → Ω → X} {Yseq : ℕ → Ω → Y} {D : ℕ → Ω → Measure X}
    {F : Finset (X → Y → ℝ)} {fStar : X → Y → ℝ} {fHat : Ω → X → Y → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hXY_meas : ∀ i < N, Measurable[ℱ (i + 1)] (fun ω ↦ (Xseq i ω, Yseq i ω)))
    (hD_prob : ∀ i < N, ∀ ω, IsProbabilityMeasure (D i ω))
    (hD_meas : ∀ i < N, ∀ s : Set X, MeasurableSet s → Measurable[ℱ i] (fun ω ↦ D i ω s))
    (hF_meas : ∀ f ∈ F, Measurable (uncurry f)) (hF_nn : ∀ f ∈ F, ∀ x y, 0 ≤ f x y)
    (hF_one : ∀ f ∈ F, ∀ x, ∫ y, f x y ∂ν = 1) (hfStar_meas : Measurable (uncurry fStar))
    (hfStar_nn : ∀ x y, 0 ≤ fStar x y) (hfStar_one : ∀ x, ∫ y, fStar x y ∂ν = 1)
    (hcond : ∀ i < N, ∀ h : X × Y → ℝ, Measurable h → (∀ z, 0 ≤ h z) → (∃ B, ∀ z, h z ≤ B) →
      P[fun ω ↦ h (Xseq i ω, Yseq i ω) | ℱ i] =ᵐ[P]
        fun ω ↦ ∫ x, (∫ y, h (x, y) * fStar x y ∂ν) ∂(D i ω))
    (hfHat_mem : ∀ ω, fHat ω ∈ F)
    (hfHat_pos : ∀ᵐ ω ∂P, ∀ i < N, 0 < fHat ω (Xseq i ω) (Yseq i ω))
    (hlog_mle : ∀ᵐ ω ∂P, ∑ i ∈ Finset.range N, Real.log (fStar (Xseq i ω) (Yseq i ω)) ≤
      ∑ i ∈ Finset.range N, Real.log (fHat ω (Xseq i ω) (Yseq i ω))) :
    1 - δ ≤ P.real {ω |
      ∑ i ∈ Finset.range N, ∫ x, condDensityL1Dist ν (fHat ω) fStar x ^ 2 ∂(D i ω) ≤
        8 * Real.log ((F.card : ℝ) / δ)} :=
  seq_condL1Sq_le_eight_mul_log_div_of_likelihood_le hδ hXY_meas hD_prob hD_meas
    hF_meas hF_nn hF_one hfStar_meas hfStar_nn hfStar_one hcond hfHat_mem
    (ae_likelihood_le_of_log_likelihood_le
      (fun i hi ↦ ae_pos_fStar_of_cond (hXY_meas i hi) hfStar_meas hfStar_nn (hcond i hi))
      hfHat_pos hlog_mle)

/-- **Realizable sequential empirical maximum-likelihood `L¹` bound**: when `fStar ∈ F` and
`fHat ω ∈ F` maximizes empirical likelihood `∏_{i < N} f (X_i, Y_i)` over `f ∈ F`, the cumulative
expected squared `L¹(ν)` error is at most `8 log (|F| / δ)` with probability at least `1 - δ`. -/
theorem seq_condL1Sq_le_eight_mul_log_div_of_mle
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {ν : Measure Y} [SigmaFinite ν]
    {N : ℕ} {Xseq : ℕ → Ω → X} {Yseq : ℕ → Ω → Y} {D : ℕ → Ω → Measure X}
    {F : Finset (X → Y → ℝ)} {fStar : X → Y → ℝ} {fHat : Ω → X → Y → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hXY_meas : ∀ i < N, Measurable[ℱ (i + 1)] (fun ω ↦ (Xseq i ω, Yseq i ω)))
    (hD_prob : ∀ i < N, ∀ ω, IsProbabilityMeasure (D i ω))
    (hD_meas : ∀ i < N, ∀ s : Set X, MeasurableSet s → Measurable[ℱ i] (fun ω ↦ D i ω s))
    (hF_meas : ∀ f ∈ F, Measurable (uncurry f)) (hF_nn : ∀ f ∈ F, ∀ x y, 0 ≤ f x y)
    (hF_one : ∀ f ∈ F, ∀ x, ∫ y, f x y ∂ν = 1) (hfStar_mem : fStar ∈ F)
    (hcond : ∀ i < N, ∀ h : X × Y → ℝ, Measurable h → (∀ z, 0 ≤ h z) → (∃ B, ∀ z, h z ≤ B) →
      P[fun ω ↦ h (Xseq i ω, Yseq i ω) | ℱ i] =ᵐ[P]
        fun ω ↦ ∫ x, (∫ y, h (x, y) * fStar x y ∂ν) ∂(D i ω))
    (hfHat_mem : ∀ ω, fHat ω ∈ F)
    (hmle : ∀ ω, ∀ f ∈ F, ∏ i ∈ Finset.range N, f (Xseq i ω) (Yseq i ω) ≤
      ∏ i ∈ Finset.range N, fHat ω (Xseq i ω) (Yseq i ω)) :
    1 - δ ≤ P.real {ω |
      ∑ i ∈ Finset.range N, ∫ x, condDensityL1Dist ν (fHat ω) fStar x ^ 2 ∂(D i ω) ≤
        8 * Real.log ((F.card : ℝ) / δ)} :=
  seq_condL1Sq_le_eight_mul_log_div_of_likelihood_le hδ hXY_meas hD_prob hD_meas
    hF_meas hF_nn hF_one (hF_meas fStar hfStar_mem) (hF_nn fStar hfStar_mem)
    (hF_one fStar hfStar_mem) hcond hfHat_mem
    (Eventually.of_forall fun ω ↦ hmle ω fStar hfStar_mem)

end MartingaleMLE

/-! ### Independent identically distributed conditional-density MLE bounds -/

section IIDMLE

variable {Ω X Y : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace X] [MeasurableSpace Y]

private lemma ae_pos_fStar_of_law
    {P : Measure Ω} [IsProbabilityMeasure P] {μX : Measure X} {ν : Measure Y}
    {Xseq : Ω → X} {Yseq : Ω → Y} {fStar : X → Y → ℝ}
    (hXY_meas : Measurable (fun ω ↦ (Xseq ω, Yseq ω)))
    (hfStar_meas : Measurable (uncurry fStar)) (hfStar_nn : ∀ x y, 0 ≤ fStar x y)
    (hlaw_i : ∀ h : X × Y → ℝ, Measurable h → (∀ z, 0 ≤ h z) → (∃ B, ∀ z, h z ≤ B) →
      ∫ ω, h (Xseq ω, Yseq ω) ∂P = ∫ x, (∫ y, h (x, y) * fStar x y ∂ν) ∂μX) :
    ∀ᵐ ω ∂P, 0 < fStar (Xseq ω) (Yseq ω) := by
  refine ae_pos_fStar_of_integral_zero hXY_meas hfStar_meas hfStar_nn ?_
  let h0 : X × Y → ℝ := fun z ↦ if uncurry fStar z = 0 then 1 else 0
  have hh0_m : Measurable h0 :=
    Measurable.ite (measurableSet_eq_fun hfStar_meas measurable_const)
      measurable_const measurable_const
  have hmul0 : ∀ x y, h0 (x, y) * fStar x y = 0 := fun x y ↦ by
    dsimp [h0, uncurry]; split_ifs with hz <;> simp [hz]
  rw [show (fun ω ↦ if fStar (Xseq ω) (Yseq ω) = 0 then (1 : ℝ) else 0) =
    fun ω ↦ h0 (Xseq ω, Yseq ω) from rfl,
    hlaw_i h0 hh0_m (fun _ ↦ by dsimp [h0]; split_ifs <;> norm_num)
      ⟨1, fun _ ↦ by dsimp [h0]; split_ifs <;> norm_num⟩]
  simp [hmul0]

private lemma iid_exp_bound
    {P : Measure Ω} [IsProbabilityMeasure P] {μX : Measure X} [IsProbabilityMeasure μX]
    {ν : Measure Y} [SigmaFinite ν] {N : ℕ} {Xseq : ℕ → Ω → X} {Yseq : ℕ → Ω → Y}
    {f fStar : X → Y → ℝ}
    (hXY_meas : ∀ i < N, Measurable (fun ω ↦ (Xseq i ω, Yseq i ω)))
    (hindep : iIndepFun (fun (i : Fin N) ω ↦ (Xseq i ω, Yseq i ω)) P)
    (hf_meas : Measurable (uncurry f)) (hf_nn : ∀ x y, 0 ≤ f x y)
    (hf_one : ∀ x, ∫ y, f x y ∂ν = 1) (hfStar_meas : Measurable (uncurry fStar))
    (hfStar_nn : ∀ x y, 0 ≤ fStar x y) (hfStar_one : ∀ x, ∫ y, fStar x y ∂ν = 1)
    (hlaw : ∀ i < N, ∀ h : X × Y → ℝ, Measurable h → (∀ z, 0 ≤ h z) → (∃ B, ∀ z, h z ≤ B) →
      ∫ ω, h (Xseq i ω, Yseq i ω) ∂P = ∫ x, (∫ y, h (x, y) * fStar x y ∂ν) ∂μX) :
    Integrable (fun ω ↦ ∏ i ∈ Finset.range N,
      condDensityHalfRatio f fStar (Xseq i ω) (Yseq i ω) *
        Real.exp ((1 / 2) * ∫ x, condDensityHellingerSq ν f fStar x ∂μX)) P ∧
    ∫ ω, (∏ i ∈ Finset.range N,
      condDensityHalfRatio f fStar (Xseq i ω) (Yseq i ω) *
        Real.exp ((1 / 2) * ∫ x, condDensityHellingerSq ν f fStar x ∂μX)) ∂P ≤ 1 := by
  let I_H : ℝ := ∫ x, condDensityHellingerSq ν f fStar x ∂μX
  let E0 : ℝ := Real.exp ((1 / 2) * I_H)
  let g : X × Y → ℝ := fun z ↦ condDensityHalfRatio f fStar z.1 z.2 * E0
  have hr_meas := measurable_uncurry_condDensityHalfRatio hf_meas hfStar_meas
  have hg_meas : Measurable g := hr_meas.mul measurable_const
  have hg_nn : ∀ z, 0 ≤ g z := fun _ ↦
    mul_nonneg (condDensityHalfRatio_nonneg _ _ _ _) (Real.exp_nonneg _)
  have hstep_le : ∀ i : Fin N, ∫⁻ ω, ENNReal.ofReal (g (Xseq i ω, Yseq i ω)) ∂P ≤ 1 := fun i ↦ by
    let hn_fun : ℕ → X × Y → ℝ := fun n z ↦ min (n : ℝ) (condDensityHalfRatio f fStar z.1 z.2)
    let gn : ℕ → Ω → ℝ := fun n ω ↦ hn_fun n (Xseq i ω, Yseq i ω) * E0
    have hgn_meas : ∀ n, Measurable (gn n) := fun n ↦
      ((measurable_const.min hr_meas).comp (hXY_meas i i.isLt)).mul measurable_const
    have hgn_nn : ∀ n ω, 0 ≤ gn n ω := fun n _ ↦
      mul_nonneg (le_min (Nat.cast_nonneg n) (condDensityHalfRatio_nonneg _ _ _ _))
        (Real.exp_nonneg _)
    have hgn_int : ∀ n, Integrable (gn n) P := fun n ↦
      (integrable_const ((n : ℝ) * E0)).mono' (hgn_meas n).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hgn_nn n ω)]
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_nonneg _))
    have hgn_int_le : ∀ n, ∫ ω, gn n ω ∂P ≤ 1 := fun n ↦ by
      have hexp_le : ∫ ω, hn_fun n (Xseq i ω, Yseq i ω) ∂P ≤ Real.exp (-(1 / 2) * I_H) := by
        rw [hlaw i i.isLt (hn_fun n) (measurable_const.min hr_meas)
          (fun _ ↦ le_min (Nat.cast_nonneg n) (condDensityHalfRatio_nonneg _ _ _ _))
          ⟨n, fun _ ↦ min_le_left _ _⟩]
        exact integral_min_condDensityHalfRatio_le_exp
          hf_meas hf_nn hf_one hfStar_meas hfStar_nn hfStar_one n
      calc
        ∫ ω, gn n ω ∂P = (∫ ω, hn_fun n (Xseq i ω, Yseq i ω) ∂P) * E0 := integral_mul_const _ _
        _ ≤ Real.exp (-(1 / 2) * I_H) * E0 :=
          mul_le_mul_of_nonneg_right hexp_le (Real.exp_nonneg _)
        _ = 1 := by dsimp [E0]; rw [← Real.exp_add]; ring_nf; simp
    have hgn_mono : Monotone fun n ω ↦ ENNReal.ofReal (gn n ω) := fun m n hmn _ ↦
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (min_le_min_right _ (Nat.cast_le.mpr hmn)) (Real.exp_nonneg _))
    have hgn_sup : (fun ω ↦ ENNReal.ofReal (g (Xseq i ω, Yseq i ω))) =
        fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (gn n ω) := by
      ext ω; apply le_antisymm
      · obtain ⟨n, hn⟩ := exists_nat_ge (condDensityHalfRatio f fStar (Xseq i ω) (Yseq i ω))
        have heq : gn n ω = g (Xseq i ω, Yseq i ω) := by
          dsimp [gn, g, hn_fun]; rw [min_eq_right hn]
        rw [← heq]; exact le_iSup (fun n : ℕ ↦ ENNReal.ofReal (gn n ω)) n
      · exact iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_nonneg _))
    rw [hgn_sup, lintegral_iSup (fun n ↦ (hgn_meas n).ennreal_ofReal) hgn_mono]
    refine iSup_le fun n ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hgn_int n) (Eventually.of_forall (hgn_nn n))]
    exact ENNReal.ofReal_le_one.mpr (hgn_int_le n)
  let Z : Fin N → Ω → ℝ≥0∞ := fun i ω ↦ ENNReal.ofReal (g (Xseq i ω, Yseq i ω))
  have hZ_indep : iIndepFun Z P :=
    hindep.comp (fun _ z ↦ ENNReal.ofReal (g z)) fun _ ↦ hg_meas.ennreal_ofReal
  have hZ_meas : ∀ i : Fin N, Measurable (Z i) := fun i ↦
    (hg_meas.comp (hXY_meas i i.isLt)).ennreal_ofReal
  have hprod_eq : ∀ ω, ENNReal.ofReal (∏ i ∈ Finset.range N, g (Xseq i ω, Yseq i ω)) =
      ∏ i ∈ Finset.univ, Z i ω := fun ω ↦ by
    rw [← Fin.prod_univ_eq_prod_range (fun i ↦ g (Xseq i ω, Yseq i ω)) N,
      ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ hg_nn _]
  have hlintegral :
      ∫⁻ ω, ENNReal.ofReal (∏ i ∈ Finset.range N, g (Xseq i ω, Yseq i ω)) ∂P ≤ 1 := by
    simp_rw [hprod_eq]
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ Z hZ_indep hZ_meas]
    exact Finset.prod_le_one fun i _ ↦ hstep_le i
  have hprod_meas : Measurable (fun ω ↦ ∏ i ∈ Finset.range N, g (Xseq i ω, Yseq i ω)) :=
    Finset.measurable_prod _ fun i hi ↦ hg_meas.comp (hXY_meas i (Finset.mem_range.mp hi))
  have hprod_nn : ∀ ω, 0 ≤ ∏ i ∈ Finset.range N, g (Xseq i ω, Yseq i ω) := fun _ ↦
    Finset.prod_nonneg fun _ _ ↦ hg_nn _
  refine ⟨⟨hprod_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hprod_nn)).mpr
        (lt_of_le_of_lt hlintegral ENNReal.one_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hprod_nn)
    hprod_meas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hlintegral)

/-- **I.I.D. conditional-density Hellinger MLE bound (multiplicative likelihood form)**:
for `N > 0` independent covariate-outcome pairs drawn from covariate law `μX` and conditional
density `fStar`, any `F`-valued estimator `fHat` whose empirical likelihood dominates that of
`fStar` almost surely achieves expected squared Hellinger error at most `2 log (|F| / δ) / N`
with probability at least `1 - δ`. -/
theorem iid_condHellingerSq_le_two_mul_log_div_of_likelihood_le
    {P : Measure Ω} [IsProbabilityMeasure P] {μX : Measure X} [IsProbabilityMeasure μX]
    {ν : Measure Y} [SigmaFinite ν] {N : ℕ} (hN : 0 < N) {Xseq : ℕ → Ω → X} {Yseq : ℕ → Ω → Y}
    {F : Finset (X → Y → ℝ)} {fStar : X → Y → ℝ} {fHat : Ω → X → Y → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hXY_meas : ∀ i < N, Measurable (fun ω ↦ (Xseq i ω, Yseq i ω)))
    (hindep : iIndepFun (fun (i : Fin N) ω ↦ (Xseq i ω, Yseq i ω)) P)
    (hF_meas : ∀ f ∈ F, Measurable (uncurry f)) (hF_nn : ∀ f ∈ F, ∀ x y, 0 ≤ f x y)
    (hF_one : ∀ f ∈ F, ∀ x, ∫ y, f x y ∂ν = 1) (hfStar_meas : Measurable (uncurry fStar))
    (hfStar_nn : ∀ x y, 0 ≤ fStar x y) (hfStar_one : ∀ x, ∫ y, fStar x y ∂ν = 1)
    (hlaw : ∀ i < N, ∀ h : X × Y → ℝ, Measurable h → (∀ z, 0 ≤ h z) → (∃ B, ∀ z, h z ≤ B) →
      ∫ ω, h (Xseq i ω, Yseq i ω) ∂P = ∫ x, (∫ y, h (x, y) * fStar x y ∂ν) ∂μX)
    (hfHat_mem : ∀ ω, fHat ω ∈ F)
    (hmle : ∀ᵐ ω ∂P, ∏ i ∈ Finset.range N, fStar (Xseq i ω) (Yseq i ω) ≤
      ∏ i ∈ Finset.range N, fHat ω (Xseq i ω) (Yseq i ω)) :
    1 - δ ≤ P.real {ω |
      ∫ x, condDensityHellingerSq ν (fHat ω) fStar x ∂μX ≤
        2 * Real.log ((F.card : ℝ) / δ) / (N : ℝ)} := by
  have hpos : ∀ i < N, ∀ᵐ ω ∂P, 0 < fStar (Xseq i ω) (Yseq i ω) := fun i hi ↦
    ae_pos_fStar_of_law (hXY_meas i hi) hfStar_meas hfStar_nn (hlaw i hi)
  have hrat := ae_ratio_ge_one_of_likelihood_le
    (fun ω _ _ ↦ hF_nn (fHat ω) (hfHat_mem ω) _ _) hpos hmle
  have hsum := prob_condHellingerSq_le_of_exp_bound (D := fun _ _ ↦ μX) hδ hfHat_mem hrat
    fun f hf ↦ iid_exp_bound hXY_meas hindep
      (hF_meas f hf) (hF_nn f hf) (hF_one f hf) hfStar_meas hfStar_nn hfStar_one hlaw
  refine hsum.trans (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω hω ↦ ?_))
  simp only [mem_ofPred_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hω ⊢
  exact (le_div_iff₀' (Nat.cast_pos.mpr hN)).mpr hω

/-- **I.I.D. conditional-density `L¹` MLE bound (multiplicative likelihood form)**:
under the hypotheses of `iid_condHellingerSq_le_two_mul_log_div_of_likelihood_le`, the expected
squared `L¹(ν)` error is at most `8 log (|F| / δ) / N` with probability at least `1 - δ`. -/
theorem iid_condL1Sq_le_eight_mul_log_div_of_likelihood_le
    {P : Measure Ω} [IsProbabilityMeasure P] {μX : Measure X} [IsProbabilityMeasure μX]
    {ν : Measure Y} [SigmaFinite ν] {N : ℕ} (hN : 0 < N) {Xseq : ℕ → Ω → X} {Yseq : ℕ → Ω → Y}
    {F : Finset (X → Y → ℝ)} {fStar : X → Y → ℝ} {fHat : Ω → X → Y → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hXY_meas : ∀ i < N, Measurable (fun ω ↦ (Xseq i ω, Yseq i ω)))
    (hindep : iIndepFun (fun (i : Fin N) ω ↦ (Xseq i ω, Yseq i ω)) P)
    (hF_meas : ∀ f ∈ F, Measurable (uncurry f)) (hF_nn : ∀ f ∈ F, ∀ x y, 0 ≤ f x y)
    (hF_one : ∀ f ∈ F, ∀ x, ∫ y, f x y ∂ν = 1) (hfStar_meas : Measurable (uncurry fStar))
    (hfStar_nn : ∀ x y, 0 ≤ fStar x y) (hfStar_one : ∀ x, ∫ y, fStar x y ∂ν = 1)
    (hlaw : ∀ i < N, ∀ h : X × Y → ℝ, Measurable h → (∀ z, 0 ≤ h z) → (∃ B, ∀ z, h z ≤ B) →
      ∫ ω, h (Xseq i ω, Yseq i ω) ∂P = ∫ x, (∫ y, h (x, y) * fStar x y ∂ν) ∂μX)
    (hfHat_mem : ∀ ω, fHat ω ∈ F)
    (hmle : ∀ᵐ ω ∂P, ∏ i ∈ Finset.range N, fStar (Xseq i ω) (Yseq i ω) ≤
      ∏ i ∈ Finset.range N, fHat ω (Xseq i ω) (Yseq i ω)) :
    1 - δ ≤ P.real {ω |
      ∫ x, condDensityL1Dist ν (fHat ω) fStar x ^ 2 ∂μX ≤
        8 * Real.log ((F.card : ℝ) / δ) / (N : ℝ)} := by
  have hH := iid_condHellingerSq_le_two_mul_log_div_of_likelihood_le hN hδ hXY_meas hindep
    hF_meas hF_nn hF_one hfStar_meas hfStar_nn hfStar_one hlaw hfHat_mem hmle
  refine hH.trans (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω hω ↦ ?_))
  simp only [mem_ofPred_eq] at hω ⊢
  have hle4 := integral_sq_condDensityL1Dist_le_four_mul (μ := μX)
    (hF_meas (fHat ω) (hfHat_mem ω)) (hF_nn (fHat ω) (hfHat_mem ω))
    (hF_one (fHat ω) (hfHat_mem ω)) hfStar_meas hfStar_nn hfStar_one
  calc
    ∫ x, condDensityL1Dist ν (fHat ω) fStar x ^ 2 ∂μX
        ≤ 4 * (2 * Real.log ((F.card : ℝ) / δ) / (N : ℝ)) :=
          hle4.trans (mul_le_mul_of_nonneg_left hω (by norm_num))
    _ = 8 * Real.log ((F.card : ℝ) / δ) / (N : ℝ) := by ring

/-- **I.I.D. conditional-density `L¹` MLE bound (additive log-likelihood form)**:
when `fHat ω` is strictly positive along observed pairs almost surely and dominates `fStar` in
cumulative log-likelihood, the expected squared `L¹(ν)` error is at most `8 log (|F| / δ) / N`
with probability at least `1 - δ`. -/
theorem iid_condL1Sq_le_eight_mul_log_div_of_log_likelihood_le
    {P : Measure Ω} [IsProbabilityMeasure P] {μX : Measure X} [IsProbabilityMeasure μX]
    {ν : Measure Y} [SigmaFinite ν] {N : ℕ} (hN : 0 < N) {Xseq : ℕ → Ω → X} {Yseq : ℕ → Ω → Y}
    {F : Finset (X → Y → ℝ)} {fStar : X → Y → ℝ} {fHat : Ω → X → Y → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hXY_meas : ∀ i < N, Measurable (fun ω ↦ (Xseq i ω, Yseq i ω)))
    (hindep : iIndepFun (fun (i : Fin N) ω ↦ (Xseq i ω, Yseq i ω)) P)
    (hF_meas : ∀ f ∈ F, Measurable (uncurry f)) (hF_nn : ∀ f ∈ F, ∀ x y, 0 ≤ f x y)
    (hF_one : ∀ f ∈ F, ∀ x, ∫ y, f x y ∂ν = 1) (hfStar_meas : Measurable (uncurry fStar))
    (hfStar_nn : ∀ x y, 0 ≤ fStar x y) (hfStar_one : ∀ x, ∫ y, fStar x y ∂ν = 1)
    (hlaw : ∀ i < N, ∀ h : X × Y → ℝ, Measurable h → (∀ z, 0 ≤ h z) → (∃ B, ∀ z, h z ≤ B) →
      ∫ ω, h (Xseq i ω, Yseq i ω) ∂P = ∫ x, (∫ y, h (x, y) * fStar x y ∂ν) ∂μX)
    (hfHat_mem : ∀ ω, fHat ω ∈ F)
    (hfHat_pos : ∀ᵐ ω ∂P, ∀ i < N, 0 < fHat ω (Xseq i ω) (Yseq i ω))
    (hlog_mle : ∀ᵐ ω ∂P, ∑ i ∈ Finset.range N, Real.log (fStar (Xseq i ω) (Yseq i ω)) ≤
      ∑ i ∈ Finset.range N, Real.log (fHat ω (Xseq i ω) (Yseq i ω))) :
    1 - δ ≤ P.real {ω |
      ∫ x, condDensityL1Dist ν (fHat ω) fStar x ^ 2 ∂μX ≤
        8 * Real.log ((F.card : ℝ) / δ) / (N : ℝ)} :=
  iid_condL1Sq_le_eight_mul_log_div_of_likelihood_le hN hδ hXY_meas hindep
    hF_meas hF_nn hF_one hfStar_meas hfStar_nn hfStar_one hlaw hfHat_mem
    (ae_likelihood_le_of_log_likelihood_le
      (fun i hi ↦ ae_pos_fStar_of_law (hXY_meas i hi) hfStar_meas hfStar_nn (hlaw i hi))
      hfHat_pos hlog_mle)

/-- **Realizable i.i.d. empirical maximum-likelihood `L¹` bound**: when `fStar ∈ F` and
`fHat ω ∈ F` maximizes empirical likelihood `∏_{i < N} f (X_i, Y_i)` over `f ∈ F` across `N > 0`
independent samples, the expected squared `L¹(ν)` error is at most `8 log (|F| / δ) / N` with
probability at least `1 - δ`. -/
theorem iid_condL1Sq_le_eight_mul_log_div_of_mle
    {P : Measure Ω} [IsProbabilityMeasure P] {μX : Measure X} [IsProbabilityMeasure μX]
    {ν : Measure Y} [SigmaFinite ν] {N : ℕ} (hN : 0 < N) {Xseq : ℕ → Ω → X} {Yseq : ℕ → Ω → Y}
    {F : Finset (X → Y → ℝ)} {fStar : X → Y → ℝ} {fHat : Ω → X → Y → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hXY_meas : ∀ i < N, Measurable (fun ω ↦ (Xseq i ω, Yseq i ω)))
    (hindep : iIndepFun (fun (i : Fin N) ω ↦ (Xseq i ω, Yseq i ω)) P)
    (hF_meas : ∀ f ∈ F, Measurable (uncurry f)) (hF_nn : ∀ f ∈ F, ∀ x y, 0 ≤ f x y)
    (hF_one : ∀ f ∈ F, ∀ x, ∫ y, f x y ∂ν = 1) (hfStar_mem : fStar ∈ F)
    (hlaw : ∀ i < N, ∀ h : X × Y → ℝ, Measurable h → (∀ z, 0 ≤ h z) → (∃ B, ∀ z, h z ≤ B) →
      ∫ ω, h (Xseq i ω, Yseq i ω) ∂P = ∫ x, (∫ y, h (x, y) * fStar x y ∂ν) ∂μX)
    (hfHat_mem : ∀ ω, fHat ω ∈ F)
    (hmle : ∀ ω, ∀ f ∈ F, ∏ i ∈ Finset.range N, f (Xseq i ω) (Yseq i ω) ≤
      ∏ i ∈ Finset.range N, fHat ω (Xseq i ω) (Yseq i ω)) :
    1 - δ ≤ P.real {ω |
      ∫ x, condDensityL1Dist ν (fHat ω) fStar x ^ 2 ∂μX ≤
        8 * Real.log ((F.card : ℝ) / δ) / (N : ℝ)} :=
  iid_condL1Sq_le_eight_mul_log_div_of_likelihood_le hN hδ hXY_meas hindep
    hF_meas hF_nn hF_one (hF_meas fStar hfStar_mem) (hF_nn fStar hfStar_mem)
    (hF_one fStar hfStar_mem) hlaw hfHat_mem
    (Eventually.of_forall fun ω ↦ hmle ω fStar hfStar_mem)

end IIDMLE

/-! ### Non-vacuity and misspecification sharpness witnesses -/

section Witnesses

private lemma integral_bool_count (g : Bool → ℝ) :
    ∫ y : Bool, g y ∂(Measure.count : Measure Bool) = g true + g false := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  have h1 : (Measure.count : Measure Bool).real {true} = 1 := by simp [Measure.real]
  have h2 : (Measure.count : Measure Bool).real {false} = 1 := by simp [Measure.real]
  rw [h1, h2, one_smul, one_smul]

private noncomputable def bernoulliCondDensity (b : Bool) (x y : Bool) : ℝ :=
  if (x == y) == b then 3 / 4 else 1 / 4

private lemma bernoulliCondDensity_props (b : Bool) :
    Measurable (uncurry (bernoulliCondDensity b)) ∧
      (∀ x y, 0 < bernoulliCondDensity b x y) ∧
      ∀ x, ∫ y, bernoulliCondDensity b x y ∂Measure.count = 1 := by
  refine ⟨measurable_of_countable _, fun x y ↦ ?_, fun x ↦ ?_⟩
  · cases b <;> cases x <;> cases y <;> dsimp [bernoulliCondDensity] <;> norm_num
  · rw [integral_bool_count]
    cases b <;> cases x <;> dsimp [bernoulliCondDensity] <;> norm_num

/-- **Non-vacuity witness**: there exist a two-element conditional Bernoulli density family `F` on
`Bool` with respect to counting measure `ν = Measure.count`, a filtered probability space on
`Bool`, adapted context-outcome observations, and the exact empirical maximum-likelihood estimator
`fHat` satisfying every hypothesis of `seq_condL1Sq_le_eight_mul_log_div_of_mle` with strict
`L¹(ν)` separation `condDensityL1Dist Measure.count f₀ f₁ x = 1 > 0` for all `x : Bool`. -/
theorem exists_nontrivial_condDensity_bernoulli_family :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool))
      (F : Finset (Bool → Bool → ℝ)) (f₀ f₁ : Bool → Bool → ℝ)
      (Xseq Yseq : ℕ → Bool → Bool) (D : ℕ → Bool → Measure Bool)
      (fHat : Bool → Bool → Bool → ℝ),
      IsProbabilityMeasure P ∧ F.card = 2 ∧ f₀ ∈ F ∧ f₁ ∈ F ∧
      (∀ x : Bool, condDensityL1Dist Measure.count f₀ f₁ x = 1) ∧
      (∀ f ∈ F, Measurable (uncurry f) ∧ (∀ x y, 0 < f x y) ∧
        ∀ x, ∫ y, f x y ∂Measure.count = 1) ∧
      (∀ i < 1, Measurable[ℱ (i + 1)] (fun ω ↦ (Xseq i ω, Yseq i ω))) ∧
      (∀ i < 1, ∀ ω, IsProbabilityMeasure (D i ω)) ∧
      (∀ i < 1, ∀ s : Set Bool, MeasurableSet s → Measurable[ℱ i] (fun ω ↦ D i ω s)) ∧
      (∀ i < 1, ∀ h : Bool × Bool → ℝ, Measurable h → (∀ z, 0 ≤ h z) → (∃ B, ∀ z, h z ≤ B) →
        P[fun ω ↦ h (Xseq i ω, Yseq i ω) | ℱ i] =ᵐ[P]
          fun ω ↦ ∫ x, (∫ y, h (x, y) * f₀ x y ∂Measure.count) ∂(D i ω)) ∧
      (∀ ω, fHat ω ∈ F) ∧
      (∀ ω, ∀ f ∈ F, ∏ i ∈ Finset.range 1, f (Xseq i ω) (Yseq i ω) ≤
        ∏ i ∈ Finset.range 1, fHat ω (Xseq i ω) (Yseq i ω)) := by
  classical
  let f₀ := bernoulliCondDensity true
  let f₁ := bernoulliCondDensity false
  let F : Finset (Bool → Bool → ℝ) := {f₀, f₁}
  let P : Measure Bool := (3 / 4 : ℝ≥0) • Measure.dirac true + (1 / 4 : ℝ≥0) • Measure.dirac false
  let ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool) :=
    { seq := fun n ↦ if n = 0 then ⊥ else ⊤
      mono' := fun i j hij ↦ by
        dsimp only
        split_ifs with hi hj
        · exact le_rfl
        · exact bot_le
        · omega
        · exact le_rfl
      le' := fun _ ↦ le_top }
  let Xseq : ℕ → Bool → Bool := fun _ _ ↦ true
  let Yseq : ℕ → Bool → Bool := fun _ ω ↦ ω
  let D : ℕ → Bool → Measure Bool := fun _ _ ↦ Measure.dirac true
  let fHat : Bool → Bool → Bool → ℝ := fun ω ↦ if ω then f₀ else f₁
  have hP_prob : IsProbabilityMeasure P := by
    constructor
    simp only [P, add_apply, smul_apply, Measure.dirac_apply, mem_univ, indicator_of_mem,
      Pi.one_apply, ENNReal.smul_one, ← ENNReal.coe_add]
    exact mod_cast (by norm_num : (3 / 4 : ℝ≥0) + 1 / 4 = 1)
  have hf_ne : f₀ ≠ f₁ := fun h ↦ by
    have hval := congr_fun (congr_fun h true) true
    dsimp [f₀, f₁, bernoulliCondDensity] at hval; norm_num at hval
  refine ⟨P, ℱ, F, f₀, f₁, Xseq, Yseq, D, fHat, hP_prob, Finset.card_pair hf_ne,
    Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
    fun x ↦ ?_, ?_, ?_, fun _ _ _ ↦ inferInstance, fun _ _ _ _ ↦ measurable_const, ?_, ?_, ?_⟩
  · rw [condDensityL1Dist_apply, integral_bool_count]
    cases x <;> dsimp [f₀, f₁, bernoulliCondDensity] <;> norm_num
  · intro f hf; rcases Finset.mem_insert.mp hf with rfl | hf1
    · exact bernoulliCondDensity_props true
    · rw [Finset.mem_singleton.mp hf1]; exact bernoulliCondDensity_props false
  · intro i hi; obtain rfl : i = 0 := by omega
    change @Measurable Bool (Bool × Bool) ⊤ _ _; exact measurable_of_countable _
  · intro i hi h _ _ _; obtain rfl : i = 0 := by omega
    change P[fun ω ↦ h (true, ω) | (⊥ : MeasurableSpace Bool)] =ᵐ[P] _
    rw [condExp_bot]
    refine Eventually.of_forall fun _ ↦ ?_
    have hd1 : Integrable (fun ω : Bool ↦ h (true, ω)) ((3 / 4 : ℝ≥0) • Measure.dirac true) :=
      Integrable.of_finite
    have hd2 : Integrable (fun ω : Bool ↦ h (true, ω)) ((1 / 4 : ℝ≥0) • Measure.dirac false) :=
      Integrable.of_finite
    have hP_def : P = (3 / 4 : ℝ≥0) • Measure.dirac true + (1 / 4 : ℝ≥0) • Measure.dirac false :=
      rfl
    rw [hP_def, integral_add_measure hd1 hd2, integral_smul_nnreal_measure,
      integral_smul_nnreal_measure, integral_dirac, integral_dirac]
    dsimp [D, f₀, bernoulliCondDensity]
    rw [integral_dirac, integral_bool_count, NNReal.smul_def, NNReal.smul_def]
    push_cast; norm_num; ring
  · intro ω; cases ω <;> simp [fHat, F]
  · intro ω f hf
    simp only [Finset.range_one, Finset.prod_singleton, Xseq, Yseq]
    rcases Finset.mem_insert.mp hf with rfl | hf1
    · cases ω <;> dsimp [fHat, f₀, f₁, bernoulliCondDensity] <;> norm_num
    · rw [Finset.mem_singleton.mp hf1]
      cases ω <;> dsimp [fHat, f₀, f₁, bernoulliCondDensity] <;> norm_num

/-- **Misspecification sharpness witness**: realizability (`fStar ∈ F`) is indispensable for the
`O(log (|F| / δ) / N)` rate of `iid_condL1Sq_le_eight_mul_log_div_of_mle`. When `fStar` is the
uniform conditional density on `Bool` (`1 / 2`) and `F = {f₀, f₁}` consists of biased conditional
Bernoulli densities (`3 / 4` vs `1 / 4`) with `fStar ∉ F`, every `F`-valued estimator `fHat` has
pointwise conditional `L¹` error identically `1 / 2`, so for every `δ ∈ (0, 1)` and all large `N`
the bound `8 log (|F| / δ) / N` is positive yet holds with probability `0 < 1 - δ`. -/
theorem exists_misspecified_mle_condDensityL1Dist_lower_bound :
    ∃ (F : Finset (Bool → Bool → ℝ)) (fStar : Bool → Bool → ℝ),
      F.card = 2 ∧ fStar ∉ F ∧
      (∀ f ∈ F, Measurable (uncurry f) ∧ (∀ x y, 0 < f x y) ∧
        ∀ x, ∫ y, f x y ∂Measure.count = 1) ∧
      Measurable (uncurry fStar) ∧ (∀ x y, 0 < fStar x y) ∧
      (∀ x, ∫ y, fStar x y ∂Measure.count = 1) ∧
      (∀ f ∈ F, ∀ x, condDensityL1Dist Measure.count f fStar x = 1 / 2) ∧
      ∀ {δ : ℝ}, 0 < δ → δ < 1 → ∃ N₀ : ℕ, ∀ N ≥ N₀,
        0 < 8 * Real.log ((F.card : ℝ) / δ) / (N : ℝ) ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (μX : Measure Bool) [IsProbabilityMeasure μX] (fHat : Ω → Bool → Bool → ℝ),
          (∀ ω, fHat ω ∈ F) →
          P.real {ω | ∫ x, condDensityL1Dist Measure.count (fHat ω) fStar x ^ 2 ∂μX ≤
            8 * Real.log ((F.card : ℝ) / δ) / (N : ℝ)} = 0 ∧
          P.real {ω | ∫ x, condDensityL1Dist Measure.count (fHat ω) fStar x ^ 2 ∂μX ≤
            8 * Real.log ((F.card : ℝ) / δ) / (N : ℝ)} < 1 - δ := by
  classical
  let f₀ := bernoulliCondDensity true
  let f₁ := bernoulliCondDensity false
  let fStar : Bool → Bool → ℝ := fun _ _ ↦ 1 / 2
  let F : Finset (Bool → Bool → ℝ) := {f₀, f₁}
  have hf_ne : f₀ ≠ f₁ := fun h ↦ by
    have hval := congr_fun (congr_fun h true) true
    dsimp [f₀, f₁, bernoulliCondDensity] at hval; norm_num at hval
  have hcard : F.card = 2 := Finset.card_pair hf_ne
  have hnot_mem : fStar ∉ F := fun hmem ↦ by
    rcases Finset.mem_insert.mp hmem with h0 | h1
    · have hval := congr_fun (congr_fun h0 true) true
      dsimp [fStar, f₀, bernoulliCondDensity] at hval; norm_num at hval
    · have hval := congr_fun (congr_fun (Finset.mem_singleton.mp h1) true) true
      dsimp [fStar, f₁, bernoulliCondDensity] at hval; norm_num at hval
  have hdist : ∀ f ∈ F, ∀ x : Bool, condDensityL1Dist Measure.count f fStar x = 1 / 2 := by
    intro f hf x
    rw [condDensityL1Dist_apply, integral_bool_count]
    rcases Finset.mem_insert.mp hf with rfl | hf1
    · cases x <;> dsimp [f₀, fStar, bernoulliCondDensity] <;> norm_num
    · rw [Finset.mem_singleton.mp hf1]
      cases x <;> dsimp [f₁, fStar, bernoulliCondDensity] <;> norm_num
  refine ⟨F, fStar, hcard, hnot_mem, ?_, measurable_const, fun _ _ ↦ by norm_num, ?_, hdist, ?_⟩
  · intro f hf; rcases Finset.mem_insert.mp hf with rfl | hf1
    · exact bernoulliCondDensity_props true
    · rw [Finset.mem_singleton.mp hf1]; exact bernoulliCondDensity_props false
  · intro _; rw [integral_bool_count]; dsimp [fStar]; norm_num
  · intro δ hδ hδ1
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (32 * Real.log (2 / δ))
    refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hN_gt : 32 * Real.log (2 / δ) < (N : ℝ) :=
      hN₀.trans_le (Nat.cast_le.mpr (le_trans (le_max_left _ _) hN))
    have hlog_pos : 0 < Real.log (2 / δ) :=
      Real.log_pos ((one_lt_div hδ).mpr (by linarith))
    refine ⟨by rw [hcard, Nat.cast_ofNat]; positivity, ?_⟩
    intro Ω _ P _ μX _ fHat hfHat
    have hempty : {ω : Ω | ∫ x, condDensityL1Dist Measure.count (fHat ω) fStar x ^ 2 ∂μX ≤
        8 * Real.log ((F.card : ℝ) / δ) / (N : ℝ)} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      have hconst : (fun x ↦ condDensityL1Dist Measure.count (fHat ω) fStar x ^ 2) =
          fun _ ↦ (1 / 4 : ℝ) := by
        ext x; rw [hdist (fHat ω) (hfHat ω) x]; norm_num
      rw [hconst, integral_const, probReal_univ, one_smul, hcard, Nat.cast_ofNat]
      exact (div_lt_iff₀ hN_pos).mpr (by linarith)
    rw [hempty, measureReal_empty]
    exact ⟨rfl, by linarith⟩

end Witnesses

end ProbabilityTheory
