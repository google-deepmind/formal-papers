module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Energy Score, Squared Energy Distance, and Smooth Radial Logarithms

This module defines the multivariate energy score (`ProbabilityTheory.energyScore`), expected
energy score (`ProbabilityTheory.expectedEnergyScore`), and squared energy distance
(`ProbabilityTheory.energyDistanceSq`) on normed additive commutative groups, together with their
fundamental algebraic, invariance, and finite-first-moment integrability properties, as well as the
smooth radial logarithm construction (`ProbabilityTheory.radialLog`,
`ProbabilityTheory.exists_contDiff_log_of_ne_zero`) for non-vanishing `C^n` complex-valued maps
on real normed spaces.

## Main declarations

- `ProbabilityTheory.energyScore`, `ProbabilityTheory.energyScore_def`: point-to-measure energy
  score $\mathrm{ES}(\mu, y) = \int \|x - y\|\,d\mu(x) -
  \frac{1}{2}\iint \|x - x'\|\,d\mu(x)\,d\mu(x')$.
- `ProbabilityTheory.expectedEnergyScore`, `ProbabilityTheory.expectedEnergyScore_def`: expected
  energy score $\mathbb{E}_\nu[\mathrm{ES}(\mu, Y)]$.
- `ProbabilityTheory.energyDistanceSq`, `ProbabilityTheory.energyDistanceSq_def`: squared energy
  distance $D^2(\mu, \nu) = \iint \|x - y\|\,d\mu(x)\,d\nu(y) -
  \frac{1}{2}\iint \|x - x'\|\,d\mu(x)\,d\mu(x') - \frac{1}{2}\iint \|y - y'\|\,d\nu(y)\,d\nu(y')$.
- `ProbabilityTheory.energyDistanceSq_eq_expectedEnergyScore_sub`,
  `ProbabilityTheory.expectedEnergyScore_eq_integral_energyScore`: proper scoring rule divergence
  identity
  $D^2(\mu, \nu) = \mathbb{E}_\nu[\mathrm{ES}(\mu, Y)] - \mathbb{E}_\nu[\mathrm{ES}(\nu, Y)]$
  and Fubini representation.
- `ProbabilityTheory.energyDistanceSq_self`, `ProbabilityTheory.energyDistanceSq_comm`,
  `ProbabilityTheory.energyDistanceSq_dirac`: self-vanishing, symmetry, and Dirac evaluation.
- `ProbabilityTheory.energyDistanceSq_map_add_const`,
  `ProbabilityTheory.energyDistanceSq_map_const_add`,
  `ProbabilityTheory.energyDistanceSq_map_smul`,
  `ProbabilityTheory.energyDistanceSq_map_smul_of_nonneg`: translation invariance and scaling
  homogeneity under pushforward.
- `ProbabilityTheory.integrable_norm_sub_left`, `ProbabilityTheory.integrable_norm_sub_prod`:
  Bochner integrability of pairwise norm differences under finite first moments.
- `ProbabilityTheory.radialLog`, `ProbabilityTheory.exists_contDiff_log_of_ne_zero`: radial
  line-integral logarithm $U(x) = \int_0^1 \frac{DF(t x)(x)}{F(t x)}\,dt$ preserving $C^n$
  regularity for $1 \le n \le \omega$ on arbitrary real normed spaces.

## References

- T. Gneiting and A. E. Raftery, *Strictly proper scoring rules, prediction, and estimation*,
  J. Amer. Statist. Assoc. 102 (2007), 359–378.
- G. J. Székely and M. L. Rizzo, *Energy statistics: A class of statistics based on distances*,
  J. Statist. Plann. Inference 143 (2013), 1249–1272.
* Ian Langmore, *Moment Expansions of the Energy Distance*, arXiv:2505.20647 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory
open scoped Topology

namespace ProbabilityTheory

/-! ### Energy Score and Squared Energy Distance -/

section EnergyDistance

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The energy score of a measure `μ` at an observation `y : E`, defined by
`∫ x, ‖x - y‖ ∂μ - (1 / 2) * ∫ p : E × E, ‖p.1 - p.2‖ ∂(μ.prod μ)`. -/
noncomputable def energyScore (μ : Measure E) (y : E) : ℝ :=
  (∫ x, ‖x - y‖ ∂μ) - (1 / 2 : ℝ) * ∫ p : E × E, ‖p.1 - p.2‖ ∂(μ.prod μ)

/-- Definitional expansion of `ProbabilityTheory.energyScore`. -/
theorem energyScore_def (μ : Measure E) (y : E) :
    energyScore μ y =
      (∫ x, ‖x - y‖ ∂μ) - (1 / 2 : ℝ) * ∫ p : E × E, ‖p.1 - p.2‖ ∂(μ.prod μ) :=
  rfl

/-- The expected energy score of `μ` under `ν`, defined by
`∫ p : E × E, ‖p.1 - p.2‖ ∂(μ.prod ν) - (1 / 2) * ∫ p : E × E, ‖p.1 - p.2‖ ∂(μ.prod μ)`. -/
noncomputable def expectedEnergyScore (μ ν : Measure E) : ℝ :=
  (∫ p : E × E, ‖p.1 - p.2‖ ∂(μ.prod ν)) -
    (1 / 2 : ℝ) * ∫ p : E × E, ‖p.1 - p.2‖ ∂(μ.prod μ)

/-- Definitional expansion of `ProbabilityTheory.expectedEnergyScore`. -/
theorem expectedEnergyScore_def (μ ν : Measure E) :
    expectedEnergyScore μ ν =
      (∫ p : E × E, ‖p.1 - p.2‖ ∂(μ.prod ν)) -
        (1 / 2 : ℝ) * ∫ p : E × E, ‖p.1 - p.2‖ ∂(μ.prod μ) :=
  rfl

/-- The squared energy distance between two measures `μ` and `ν` on a normed space `E`, defined by
`∫ p, ‖p.1 - p.2‖ ∂(μ.prod ν) - (1 / 2) * ∫ p, ‖p.1 - p.2‖ ∂(μ.prod μ)` minus
`(1 / 2) * ∫ p, ‖p.1 - p.2‖ ∂(ν.prod ν)`. -/
noncomputable def energyDistanceSq (μ ν : Measure E) : ℝ :=
  (∫ p : E × E, ‖p.1 - p.2‖ ∂(μ.prod ν)) -
    (1 / 2 : ℝ) * (∫ p : E × E, ‖p.1 - p.2‖ ∂(μ.prod μ)) -
    (1 / 2 : ℝ) * (∫ p : E × E, ‖p.1 - p.2‖ ∂(ν.prod ν))

/-- Definitional expansion of `ProbabilityTheory.energyDistanceSq`. -/
theorem energyDistanceSq_def (μ ν : Measure E) :
    energyDistanceSq μ ν =
      (∫ p : E × E, ‖p.1 - p.2‖ ∂(μ.prod ν)) -
        (1 / 2 : ℝ) * (∫ p : E × E, ‖p.1 - p.2‖ ∂(μ.prod μ)) -
        (1 / 2 : ℝ) * (∫ p : E × E, ‖p.1 - p.2‖ ∂(ν.prod ν)) :=
  rfl

/-- Proper scoring rule divergence identity: the squared energy distance equals the excess
expected energy score `expectedEnergyScore μ ν - expectedEnergyScore ν ν`. -/
theorem energyDistanceSq_eq_expectedEnergyScore_sub (μ ν : Measure E) :
    energyDistanceSq μ ν = expectedEnergyScore μ ν - expectedEnergyScore ν ν := by
  simp only [energyDistanceSq_def, expectedEnergyScore_def]
  ring

/-- The squared energy distance from a measure to itself is zero. -/
@[simp, grind =]
theorem energyDistanceSq_self (μ : Measure E) : energyDistanceSq μ μ = 0 := by
  simp only [energyDistanceSq_def]
  ring

/-- Symmetry of the squared energy distance for s-finite measures. -/
theorem energyDistanceSq_comm (μ ν : Measure E) [SFinite μ] [SFinite ν] :
    energyDistanceSq μ ν = energyDistanceSq ν μ := by
  simp only [energyDistanceSq_def]
  have hswap : ∫ p : E × E, ‖p.1 - p.2‖ ∂(ν.prod μ) =
      ∫ p : E × E, ‖p.1 - p.2‖ ∂(μ.prod ν) := by
    rw [← integral_prod_swap (μ := μ) (ν := ν) (fun p : E × E ↦ ‖p.1 - p.2‖)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ norm_sub_rev p.1 p.2)
  rw [hswap]
  ring

/-- Energy score of a Dirac measure `Measure.dirac x` at `y` equals `‖x - y‖`. -/
@[simp, grind =]
theorem energyScore_dirac [OpensMeasurableSpace E] (x y : E) :
    energyScore (Measure.dirac x) y = ‖x - y‖ := by
  simp [energyScore_def, Measure.dirac_prod_dirac]

/-- Expected energy score between two Dirac measures equals the norm of their difference. -/
@[simp, grind =]
theorem expectedEnergyScore_dirac [OpensMeasurableSpace E] (x y : E) :
    expectedEnergyScore (Measure.dirac x) (Measure.dirac y) = ‖x - y‖ := by
  simp [expectedEnergyScore_def, Measure.dirac_prod_dirac]

/-- Squared energy distance between two Dirac measures `Measure.dirac x` and `Measure.dirac y`
equals `‖x - y‖`. -/
@[simp, grind =]
theorem energyDistanceSq_dirac [OpensMeasurableSpace E] (x y : E) :
    energyDistanceSq (Measure.dirac x) (Measure.dirac y) = ‖x - y‖ := by
  simp [energyDistanceSq_def, Measure.dirac_prod_dirac]

private lemma integral_norm_sub_prod_map_add_const [BorelSpace E] [SecondCountableTopology E]
    (μ ν : Measure E) [SFinite ν] (c : E) :
    ∫ p : E × E, ‖p.1 - p.2‖ ∂((μ.map (· + c)).prod (ν.map (· + c))) =
      ∫ p : E × E, ‖p.1 - p.2‖ ∂(μ.prod ν) := by
  have hmeas : Measurable (fun x : E ↦ x + c) := (continuous_add_const c).measurable
  rw [Measure.map_prod_map μ ν hmeas hmeas,
    integral_map (f := fun p : E × E ↦ ‖p.1 - p.2‖) (hmeas.prodMap hmeas).aemeasurable
      (continuous_fst.sub continuous_snd).norm.aestronglyMeasurable]
  simp

/-- Translation equivariance of `energyScore` under right translation `· + c`. -/
theorem energyScore_map_add_const [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [SFinite μ] (y c : E) :
    energyScore (μ.map (· + c)) (y + c) = energyScore μ y := by
  simp only [energyScore_def]
  have hmeas : Measurable (fun x : E ↦ x + c) := (continuous_add_const c).measurable
  rw [integral_map (f := fun x : E ↦ ‖x - (y + c)‖) hmeas.aemeasurable
      (continuous_id.sub continuous_const).norm.aestronglyMeasurable,
    integral_norm_sub_prod_map_add_const μ μ c]
  simp

/-- Translation invariance of `energyDistanceSq` under right translation `· + c`. -/
theorem energyDistanceSq_map_add_const [BorelSpace E] [SecondCountableTopology E]
    (μ ν : Measure E) [SFinite μ] [SFinite ν] (c : E) :
    energyDistanceSq (μ.map (· + c)) (ν.map (· + c)) = energyDistanceSq μ ν := by
  simp only [energyDistanceSq_def,
    integral_norm_sub_prod_map_add_const μ ν c,
    integral_norm_sub_prod_map_add_const μ μ c,
    integral_norm_sub_prod_map_add_const ν ν c]

/-- Translation invariance of `energyDistanceSq` under left translation `c + ·`. -/
theorem energyDistanceSq_map_const_add [BorelSpace E] [SecondCountableTopology E]
    (μ ν : Measure E) [SFinite μ] [SFinite ν] (c : E) :
    energyDistanceSq (μ.map (c + ·)) (ν.map (c + ·)) = energyDistanceSq μ ν := by
  simpa only [add_comm c] using energyDistanceSq_map_add_const μ ν c

private lemma integral_norm_sub_prod_map_smul [NormedSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] (μ ν : Measure E) [SFinite ν] (a : ℝ) :
    ∫ p : E × E, ‖p.1 - p.2‖ ∂((μ.map (a • ·)).prod (ν.map (a • ·))) =
      |a| * ∫ p : E × E, ‖p.1 - p.2‖ ∂(μ.prod ν) := by
  have hmeas : Measurable (fun x : E ↦ a • x) := (continuous_const_smul a).measurable
  rw [Measure.map_prod_map μ ν hmeas hmeas,
    integral_map (f := fun p : E × E ↦ ‖p.1 - p.2‖) (hmeas.prodMap hmeas).aemeasurable
      (continuous_fst.sub continuous_snd).norm.aestronglyMeasurable]
  have hcongr : (fun p : E × E ↦ ‖(Prod.map (fun x : E ↦ a • x) (fun x ↦ a • x) p).1 -
      (Prod.map (fun x : E ↦ a • x) (fun x ↦ a • x) p).2‖) =
      fun p : E × E ↦ |a| * ‖p.1 - p.2‖ := by
    funext p
    simp [← smul_sub, norm_smul]
  rw [hcongr, integral_const_mul]

/-- Scaling homogeneity of `energyDistanceSq`: pushing `μ` and `ν` forward by scalar
multiplication `a • ·` scales `energyDistanceSq μ ν` by `|a|`. -/
theorem energyDistanceSq_map_smul [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E]
    (μ ν : Measure E) [SFinite μ] [SFinite ν] (a : ℝ) :
    energyDistanceSq (μ.map (a • ·)) (ν.map (a • ·)) = |a| * energyDistanceSq μ ν := by
  simp only [energyDistanceSq_def,
    integral_norm_sub_prod_map_smul μ ν a,
    integral_norm_sub_prod_map_smul μ μ a,
    integral_norm_sub_prod_map_smul ν ν a]
  ring

/-- Positive homogeneity of `energyDistanceSq`: for `0 ≤ a`, pushing `μ` and `ν` forward by
`a • ·` scales `energyDistanceSq μ ν` by `a`. -/
theorem energyDistanceSq_map_smul_of_nonneg [NormedSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] (μ ν : Measure E) [SFinite μ] [SFinite ν]
    {a : ℝ} (ha : 0 ≤ a) :
    energyDistanceSq (μ.map (a • ·)) (ν.map (a • ·)) = a * energyDistanceSq μ ν := by
  rw [energyDistanceSq_map_smul, abs_of_nonneg ha]

/-- Under a finite measure with finite first moment (`Integrable id μ`), `x ↦ ‖x - y‖` is
Bochner integrable for every `y : E`. -/
theorem integrable_norm_sub_left [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : Integrable id μ) (y : E) :
    Integrable (fun x : E ↦ ‖x - y‖) μ := by
  refine (hμ.norm.add (integrable_const ‖y‖)).mono'
    (continuous_id.sub continuous_const).norm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_sub_le x y

/-- Under finite measures with finite first moments (`Integrable id μ` and `Integrable id ν`),
the pairwise distance `(x, y) ↦ ‖x - y‖` is Bochner integrable with respect to `μ.prod ν`. -/
theorem integrable_norm_sub_prod [OpensMeasurableSpace E] [SecondCountableTopology E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    Integrable (fun p : E × E ↦ ‖p.1 - p.2‖) (μ.prod ν) := by
  refine ((hμ.norm.comp_fst ν).add (hν.norm.comp_snd μ)).mono'
    (continuous_fst.sub continuous_snd).norm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_sub_le p.1 p.2

/-- Fubini representation of `expectedEnergyScore`: for probability measures with finite first
moments, `expectedEnergyScore μ ν` equals the `ν`-expectation of `energyScore μ`. -/
theorem expectedEnergyScore_eq_integral_energyScore [OpensMeasurableSpace E]
    [SecondCountableTopology E] {μ ν : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν) :
    expectedEnergyScore μ ν = ∫ y, energyScore μ y ∂ν := by
  simp only [expectedEnergyScore_def, energyScore_def]
  have hint : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖) (μ.prod ν) :=
    integrable_norm_sub_prod hμ hν
  rw [integral_sub hint.integral_prod_right (integrable_const _),
    integral_prod_symm _ hint, integral_const, probReal_univ, one_smul]

end EnergyDistance

/-! ### Smooth Radial Logarithm on Normed Spaces -/

section RadialLog

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial line-integral logarithm of a function `F : E → ℂ`, defined by
`∫ t in (0 : ℝ)..1, (fderiv ℝ F (t • x) x) / F (t • x)`. -/
noncomputable def radialLog (F : E → ℂ) (x : E) : ℂ :=
  ∫ t in (0 : ℝ)..1, (fderiv ℝ F (t • x) x) / F (t • x)

/-- Definitional expansion of `ProbabilityTheory.radialLog`. -/
theorem radialLog_def (F : E → ℂ) (x : E) :
    radialLog F x = ∫ t in (0 : ℝ)..1, (fderiv ℝ F (t • x) x) / F (t • x) :=
  rfl

/-- `radialLog F` vanishes at the origin. -/
@[simp, grind =]
theorem radialLog_zero (F : E → ℂ) : radialLog F 0 = 0 := by
  simp [radialLog_def]

/-- Continuity of `radialLog F` for any `C¹` non-vanishing map `F : E → ℂ`. -/
theorem continuous_radialLog {F : E → ℂ} (hF : ContDiff ℝ 1 F) (hF_ne : ∀ x, F x ≠ 0) :
    Continuous (radialLog F) := by
  have hF' : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  have hG : Continuous (fun p : E × ℝ ↦ (fderiv ℝ F (p.2 • p.1) p.1) / F (p.2 • p.1)) := by
    refine Continuous.div ?_ (hF.continuous.comp (by fun_prop)) (fun p ↦ hF_ne (p.2 • p.1))
    exact (hF'.comp (by fun_prop)).clm_apply continuous_fst
  exact contDiff_zero.mp ((contDiff_zero.mpr hG).parametric_intervalIntegral)

/-- Exponential recovery: if `F : E → ℂ` is `C¹`, satisfies `F 0 = 1`, and never vanishes, then
`Complex.exp (radialLog F x) = F x` for all `x : E`. -/
theorem exp_radialLog {F : E → ℂ} (hF : ContDiff ℝ 1 F) (hF0 : F 0 = 1)
    (hF_ne : ∀ x, F x ≠ 0) (x : E) :
    Complex.exp (radialLog F x) = F x := by
  have hF_diff : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hF' : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  let φ : ℝ → ℂ := fun r ↦ (fderiv ℝ F (r • x) x) / F (r • x)
  have hφ_cont : Continuous φ := by
    refine Continuous.div ?_ (hF.continuous.comp (by fun_prop)) (fun r ↦ hF_ne (r • x))
    exact (hF'.comp (by fun_prop)).clm_apply continuous_const
  let u : ℝ → ℂ := fun s ↦ ∫ r in (0 : ℝ)..s, φ r
  have hu_eq : ∀ s : ℝ, radialLog F (s • x) = u s := by
    intro s
    rcases eq_or_ne s 0 with rfl | hs
    · simp [u]
    · simp only [radialLog_def]
      have hint : ∫ t in (0 : ℝ)..1, (fderiv ℝ F (t • (s • x)) (s • x)) / F (t • (s • x)) =
          (s : ℂ) * ∫ t in (0 : ℝ)..1, φ (t * s) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        simp only [φ, smul_smul, map_smul, Complex.real_smul]
        ring
      rw [hint, intervalIntegral.integral_comp_mul_right φ hs, zero_mul, one_mul,
        Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs), one_mul]
  have hu_deriv : ∀ s : ℝ, HasDerivAt u (φ s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hφ_cont.intervalIntegrable 0 s)
      (hφ_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hφ_cont.continuousAt
  have hγ_deriv : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ F (r • x)) (fderiv ℝ F (s • x) x) s := fun s ↦
    (hF_diff (s • x)).hasFDerivAt.comp_hasDerivAt s
      (by simpa using (hasDerivAt_id s).smul_const x)
  have hh_deriv : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ ↦ F (r • x) * Complex.exp (-u r)) 0 s := by
    intro s
    refine ((hγ_deriv s).mul ((hu_deriv s).neg.cexp)).congr_deriv ?_
    have hcancel : F (s • x) * φ s = fderiv ℝ F (s • x) x :=
      mul_div_cancel₀ _ (hF_ne (s • x))
    calc
      fderiv ℝ F (s • x) x * Complex.exp (-u s) +
          F (s • x) * (Complex.exp (-u s) * -φ s)
          = fderiv ℝ F (s • x) x * Complex.exp (-u s) -
              (F (s • x) * φ s) * Complex.exp (-u s) := by ring
      _ = 0 := by rw [hcancel, sub_self]
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hh_deriv s).differentiableAt) (fun s ↦ (hh_deriv s).deriv) 1 0
  have h0 : F ((0 : ℝ) • x) * Complex.exp (-u 0) = 1 := by
    simp [u, hF0]
  have h1 : F x * Complex.exp (-radialLog F x) = 1 := by
    have hu1 : u 1 = radialLog F x := by
      have := hu_eq 1
      rwa [one_smul] at this
    rw [← h0]
    simpa [hu1] using hconst
  rw [Complex.exp_neg] at h1
  exact (mul_inv_eq_one₀ (Complex.exp_ne_zero _)).mp h1 |>.symm

/-- Regularity preservation: if `1 ≤ n`, `F : E → ℂ` is `ContDiff ℝ n F`, `F 0 = 1`, and
`∀ x, F x ≠ 0`, then `radialLog F` is also `ContDiff ℝ n`. -/
theorem contDiff_radialLog {n : WithTop ℕ∞} (hn : 1 ≤ n) {F : E → ℂ}
    (hF : ContDiff ℝ n F) (hF0 : F 0 = 1) (hF_ne : ∀ x, F x ≠ 0) :
    ContDiff ℝ n (radialLog F) := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le hn
  have hU_cont : Continuous (radialLog F) := continuous_radialLog hF1 hF_ne
  have hExp : ∀ x, Complex.exp (radialLog F x) = F x := exp_radialLog hF1 hF0 hF_ne
  rw [contDiff_iff_contDiffAt]
  intro x₀
  set z₀ : ℂ := radialLog F x₀
  set c : ℂ := Complex.exp z₀
  have hc : c ≠ 0 := Complex.exp_ne_zero z₀
  let L : ℂ ≃L[ℝ] ℂ :=
    { toFun := fun w ↦ c * w
      invFun := fun w ↦ c⁻¹ * w
      map_add' := fun _ _ ↦ mul_add _ _ _
      map_smul' := fun r w ↦ by simp [Complex.real_smul]; ring
      left_inv := fun w ↦ by simp [hc]
      right_inv := fun w ↦ by simp [hc]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hexp_fderiv : HasFDerivAt Complex.exp (L : ℂ →L[ℝ] ℂ) z₀ := by
    have hd : HasDerivAt Complex.exp c z₀ := Complex.hasDerivAt_exp z₀
    refine hd.complexToReal_fderiv.congr_fderiv ?_
    ext w
    simp [L, mul_comm]
  have hexp_cd : ContDiffAt ℝ n Complex.exp z₀ :=
    (Complex.contDiff_exp (𝕜 := ℂ) (n := n)).restrict_scalars ℝ |>.contDiffAt
  have hn0 : n ≠ 0 := (lt_of_lt_of_le (by norm_num) hn).ne'
  let g : ℂ → ℂ := hexp_cd.localInverse hexp_fderiv hn0
  have hg_cd : ContDiffAt ℝ n g (F x₀) := by
    have := hexp_cd.to_localInverse hexp_fderiv hn0
    rwa [hExp x₀] at this
  have hg_inv : ∀ᶠ z in 𝓝 z₀, g (Complex.exp z) = z :=
    (hexp_cd.hasStrictFDerivAt hexp_fderiv hn0).eventually_left_inverse
  have hev : radialLog F =ᶠ[𝓝 x₀] g ∘ F := by
    filter_upwards [hU_cont.continuousAt.eventually hg_inv] with x hx
    change g (Complex.exp (radialLog F x)) = radialLog F x at hx
    rw [hExp x] at hx
    exact hx.symm
  exact (hg_cd.comp x₀ hF.contDiffAt).congr_of_eventuallyEq hev

/-- Derivative formula for `radialLog F`: `fderiv ℝ (radialLog F) x = (F x)⁻¹ • fderiv ℝ F x`. -/
theorem fderiv_radialLog {F : E → ℂ} (hF : ContDiff ℝ 1 F) (hF0 : F 0 = 1)
    (hF_ne : ∀ x, F x ≠ 0) (x : E) :
    fderiv ℝ (radialLog F) x = (F x)⁻¹ • fderiv ℝ F x := by
  have hU_diff : DifferentiableAt ℝ (radialLog F) x :=
    (contDiff_radialLog le_rfl hF hF0 hF_ne).differentiable one_ne_zero x
  have hExp : Complex.exp ∘ radialLog F = F := funext (exp_radialLog hF hF0 hF_ne)
  have hexp_diff : DifferentiableAt ℝ Complex.exp (radialLog F x) :=
    (Complex.hasDerivAt_exp (radialLog F x)).complexToReal_fderiv.differentiableAt
  have hcomp : fderiv ℝ F x =
      (fderiv ℝ Complex.exp (radialLog F x)).comp (fderiv ℝ (radialLog F) x) := by
    have hc := fderiv_comp x hexp_diff hU_diff
    rwa [hExp] at hc
  have hexp_deriv : fderiv ℝ Complex.exp (radialLog F x) =
      (F x) • (1 : ℂ →L[ℝ] ℂ) := by
    have hd := (Complex.hasDerivAt_exp (radialLog F x)).complexToReal_fderiv
    rw [exp_radialLog hF hF0 hF_ne x] at hd
    exact hd.fderiv
  ext v
  have hv := DFunLike.congr_fun hcomp v
  rw [hexp_deriv, ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self, smul_eq_mul] at hv
  simp only [smul_apply, smul_eq_mul]
  rw [hv, inv_mul_cancel_left₀ (hF_ne x)]

/-- Existence of a smooth global logarithm for any non-vanishing `C^n` map `F : E → ℂ`
with `F 0 = 1` on a real normed space `E` (`1 ≤ n`). -/
theorem exists_contDiff_log_of_ne_zero {n : WithTop ℕ∞} (hn : 1 ≤ n) {F : E → ℂ}
    (hF : ContDiff ℝ n F) (hF0 : F 0 = 1) (hF_ne : ∀ x, F x ≠ 0) :
    ∃ U : E → ℂ, ContDiff ℝ n U ∧ U 0 = 0 ∧
      (∀ x, Complex.exp (U x) = F x) ∧
      (∀ x, fderiv ℝ U x = (F x)⁻¹ • fderiv ℝ F x) :=
  ⟨radialLog F, contDiff_radialLog hn hF hF0 hF_ne, radialLog_zero F,
    exp_radialLog (hF.of_le hn) hF0 hF_ne, fderiv_radialLog (hF.of_le hn) hF0 hF_ne⟩

end RadialLog

end ProbabilityTheory
