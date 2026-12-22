module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Cosine-Squared Priors, Bounded Linear Density Tilts, and Radial Ball Clipping

This module provides the measure-theoretic building blocks for multivariate Bayesian Cramér–Rao
(Van Trees) inequalities and local asymptotic minimax lower bounds over shrinking Kullback–Leibler
balls:

- Smooth cosine-squared prior density `cosSqPriorDensity`, root-density `cosPriorRoot`, and
  probability measure `cosSqPriorMeasure` on `[-r, r]`, with boundary vanishing, unit mass, smooth
  derivatives, exact prior Fisher information `π ^ 2 / r ^ 2`, and `d`-fold cube product
  integration-by-parts and orthogonality identities.
- Bounded zero-mean linear density tilts (`linearTiltWeight`, `linearTiltMeasure`), quadratic
  relative-entropy upper bounds via Pearson `χ²`-divergence (`klDiv_linearTiltMeasure_le`),
  product-measure density factorization (`pi_linearTiltMeasure`), and normalized score mean and
  second-moment bounds.
- Radial Hilbert-space ball clipping (`ballClip`), proving continuity, norm domination, convergence
  as the clipping radius tends to `∞`, and non-expansiveness toward every point in the closed ball.

## Main declarations

- `InformationTheory.cosSqPriorDensity`, `InformationTheory.cosPriorRoot`,
  `InformationTheory.cosSqPriorMeasure`, `InformationTheory.integral_cosSqPriorDensity`,
  `InformationTheory.isProbabilityMeasure_cosSqPriorMeasure`,
  `InformationTheory.four_mul_integral_sq_deriv_cosPriorRoot`.
- `InformationTheory.cubeLebesgue`, `InformationTheory.pi_cosSqPriorMeasure_eq_withDensity`,
  `InformationTheory.priorRootPartial`,
  `InformationTheory.four_mul_integral_sq_sum_priorRootPartial`.
- `InformationTheory.linearTiltWeight`, `InformationTheory.linearTiltMeasure`,
  `InformationTheory.isProbabilityMeasure_linearTiltMeasure`,
  `InformationTheory.klDiv_linearTiltMeasure_le`, `InformationTheory.pi_linearTiltMeasure`,
  `InformationTheory.integral_pi_linearTilt_score_sum_eq_zero`,
  `InformationTheory.integral_pi_linearTilt_score_sum_sq_le`.
- `InformationTheory.ballClip`, `InformationTheory.continuous_ballClip`,
  `InformationTheory.norm_ballClip_le`, `InformationTheory.norm_ballClip_le_norm`,
  `InformationTheory.tendsto_ballClip_atTop`, `InformationTheory.norm_ballClip_sub_le`.

## References

* Koulik Khamaru, *Stochastic Optimization with Constraints: A Non-asymptotic Instance-Dependent
  Analysis*, arXiv:2404.00042 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace

namespace InformationTheory

private lemma continuous_finset_prod_aux {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Smooth Cosine-Squared Prior on `[-r, r]` -/

section CosSqPrior

/-- Smooth cosine-squared prior density `r⁻¹ * cos(π t / (2 r)) ^ 2` on `[-r, r]`. -/
noncomputable def cosSqPriorDensity (r t : ℝ) : ℝ :=
  r⁻¹ * Real.cos (Real.pi * t / (2 * r)) ^ 2

/-- Definitional unfolding of `cosSqPriorDensity`. -/
lemma cosSqPriorDensity_def (r t : ℝ) :
    cosSqPriorDensity r t = r⁻¹ * Real.cos (Real.pi * t / (2 * r)) ^ 2 := by rfl

/-- Root-density `√(r⁻¹) * cos(π t / (2 r))` of the smooth cosine-squared prior on `[-r, r]`. -/
noncomputable def cosPriorRoot (r t : ℝ) : ℝ :=
  √r⁻¹ * Real.cos (Real.pi * t / (2 * r))

/-- Definitional unfolding of `cosPriorRoot`. -/
lemma cosPriorRoot_def (r t : ℝ) :
    cosPriorRoot r t = √r⁻¹ * Real.cos (Real.pi * t / (2 * r)) := by rfl

/-- Smooth cosine-squared prior measure supported on `Set.Icc (-r) r`. -/
noncomputable def cosSqPriorMeasure (r : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc (-r) r)).withDensity fun t ↦ ENNReal.ofReal (cosSqPriorDensity r t)

/-- Definitional unfolding of `cosSqPriorMeasure`. -/
lemma cosSqPriorMeasure_def (r : ℝ) :
    cosSqPriorMeasure r =
      (volume.restrict (Set.Icc (-r) r)).withDensity
        fun t ↦ ENNReal.ofReal (cosSqPriorDensity r t) := by rfl

/-- For `0 < r`, `cosSqPriorDensity r t` is nonnegative everywhere. -/
theorem cosSqPriorDensity_nonneg {r : ℝ} (hr : 0 < r) (t : ℝ) :
    0 ≤ cosSqPriorDensity r t := by
  rw [cosSqPriorDensity_def]
  positivity

/-- At `t = 0`, `cosSqPriorDensity r 0 = r⁻¹`. -/
@[simp, grind =]
theorem cosSqPriorDensity_zero (r : ℝ) : cosSqPriorDensity r 0 = r⁻¹ := by
  simp [cosSqPriorDensity_def]

/-- For `0 ≤ r`, squaring `cosPriorRoot r t` recovers `cosSqPriorDensity r t`. -/
theorem cosPriorRoot_sq {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    cosPriorRoot r t ^ 2 = cosSqPriorDensity r t := by
  rw [cosPriorRoot_def, cosSqPriorDensity_def, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hr)]

@[simp, grind =]
theorem cosPriorRoot_neg_self (r : ℝ) : cosPriorRoot r (-r) = 0 := by
  rw [cosPriorRoot_def]
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have harg : Real.pi * -r / (2 * r) = -(Real.pi / 2) := by field_simp [hr]
    rw [harg, Real.cos_neg, Real.cos_pi_div_two, mul_zero]

@[simp, grind =]
theorem cosPriorRoot_self (r : ℝ) : cosPriorRoot r r = 0 := by
  rw [cosPriorRoot_def]
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have harg : Real.pi * r / (2 * r) = Real.pi / 2 := by field_simp [hr]
    rw [harg, Real.cos_pi_div_two, mul_zero]

/-- Boundary vanishing of `cosSqPriorDensity r` at `-r`. -/
@[simp, grind =]
theorem cosSqPriorDensity_neg_self (r : ℝ) : cosSqPriorDensity r (-r) = 0 := by
  rw [cosSqPriorDensity_def]
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have harg : Real.pi * -r / (2 * r) = -(Real.pi / 2) := by field_simp [hr]
    rw [harg, Real.cos_neg, Real.cos_pi_div_two]; simp

/-- Boundary vanishing of `cosSqPriorDensity r` at `r`. -/
@[simp, grind =]
theorem cosSqPriorDensity_self (r : ℝ) : cosSqPriorDensity r r = 0 := by
  rw [cosSqPriorDensity_def]
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have harg : Real.pi * r / (2 * r) = Real.pi / 2 := by field_simp [hr]
    rw [harg, Real.cos_pi_div_two]; simp

/-- Continuity of the cosine-squared root-density `cosPriorRoot r`. -/
@[fun_prop]
theorem continuous_cosPriorRoot (r : ℝ) : Continuous (cosPriorRoot r) := by
  rw [show cosPriorRoot r = fun t ↦ √r⁻¹ * Real.cos (Real.pi * t / (2 * r)) from rfl]
  fun_prop

/-- Continuity of the cosine-squared prior density `cosSqPriorDensity r`. -/
@[fun_prop]
theorem continuous_cosSqPriorDensity (r : ℝ) : Continuous (cosSqPriorDensity r) := by
  rw [show cosSqPriorDensity r = fun t ↦ r⁻¹ * Real.cos (Real.pi * t / (2 * r)) ^ 2 from rfl]
  fun_prop

private lemma hasDerivAt_pi_mul_div_two_mul (r t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.pi * x / (2 * r)) (Real.pi / (2 * r)) t := by
  have heq : (fun x : ℝ ↦ Real.pi * x / (2 * r)) = fun x : ℝ ↦ (Real.pi / (2 * r)) * x := by
    ext x; ring
  rw [heq]
  simpa using (hasDerivAt_id t).const_mul (Real.pi / (2 * r))

/-- Pointwise derivative of the root-density `cosPriorRoot r`. -/
theorem hasDerivAt_cosPriorRoot (r t : ℝ) :
    HasDerivAt (cosPriorRoot r)
      (-(√r⁻¹ * (Real.pi / (2 * r)) * Real.sin (Real.pi * t / (2 * r)))) t := by
  rw [show cosPriorRoot r = fun x ↦ √r⁻¹ * Real.cos (Real.pi * x / (2 * r)) from rfl]
  refine (((hasDerivAt_pi_mul_div_two_mul r t).cos).const_mul √r⁻¹).congr_deriv ?_
  ring

/-- Pointwise derivative of `cosSqPriorDensity r`. -/
theorem hasDerivAt_cosSqPriorDensity (r t : ℝ) :
    HasDerivAt (cosSqPriorDensity r)
      (-(r⁻¹ * (Real.pi / r) * Real.cos (Real.pi * t / (2 * r)) *
          Real.sin (Real.pi * t / (2 * r)))) t := by
  rw [show cosSqPriorDensity r = fun x ↦ r⁻¹ * Real.cos (Real.pi * x / (2 * r)) ^ 2 from rfl]
  refine ((((hasDerivAt_pi_mul_div_two_mul r t).cos).pow 2).const_mul r⁻¹).congr_deriv ?_
  norm_num
  ring

/-- For `0 ≤ r`, `hasDerivAt_cosSqPriorDensity` factors as `2 * cosPriorRoot r t * deriv ...`. -/
theorem hasDerivAt_cosSqPriorDensity_eq_mul_deriv_cosPriorRoot {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    HasDerivAt (cosSqPriorDensity r) (2 * cosPriorRoot r t * deriv (cosPriorRoot r) t) t := by
  have heq : cosSqPriorDensity r = fun x ↦ cosPriorRoot r x ^ 2 :=
    funext fun x ↦ (cosPriorRoot_sq hr x).symm
  rw [heq, (hasDerivAt_cosPriorRoot r t).deriv]
  refine ((hasDerivAt_cosPriorRoot r t).pow 2).congr_deriv ?_
  norm_num

/-- Unit-mass identity `∫ t in (-r)..r, cosSqPriorDensity r t = 1` for `0 < r`. -/
theorem integral_cosSqPriorDensity {r : ℝ} (hr : 0 < r) :
    ∫ t in (-r)..r, cosSqPriorDensity r t = 1 := by
  let F : ℝ → ℝ := fun t ↦ t / (2 * r) + (2 * Real.pi)⁻¹ * Real.sin (Real.pi * t / r)
  have hderiv : ∀ t ∈ Set.uIcc (-r) r, HasDerivAt F (cosSqPriorDensity r t) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ x / (2 * r)) (1 / (2 * r)) t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const (2 * r)⁻¹
    have hlin : HasDerivAt (fun x : ℝ ↦ Real.pi * x / r) (Real.pi / r) t := by
      have heq : (fun x : ℝ ↦ Real.pi * x / r) = fun x : ℝ ↦ (Real.pi / r) * x := by ext x; ring
      rw [heq]; simpa using (hasDerivAt_id t).const_mul (Real.pi / r)
    have h2 := (hlin.sin).const_mul (2 * Real.pi)⁻¹
    refine (h1.add h2).congr_deriv ?_
    have h2arg : Real.pi * t / r = 2 * (Real.pi * t / (2 * r)) := by ring
    rw [h2arg, Real.cos_two_mul, cosSqPriorDensity_def]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hr.ne', hpi]
    ring
  have hcont : Continuous (cosSqPriorDensity r) := by
    rw [show cosSqPriorDensity r = fun t ↦ r⁻¹ * Real.cos (Real.pi * t / (2 * r)) ^ 2 from rfl]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-r) r)]
  dsimp [F]
  have hr1 : Real.pi * r / r = Real.pi := by field_simp [hr.ne']
  have hr2 : Real.pi * -r / r = -Real.pi := by field_simp [hr.ne']
  rw [hr1, hr2, Real.sin_pi, Real.sin_neg, Real.sin_pi]
  field_simp [hr.ne']
  ring

/-- For `0 < r`, `cosSqPriorMeasure r` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_cosSqPriorMeasure {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (cosSqPriorMeasure r) := by
  refine ⟨?_⟩
  have hcont : Continuous (cosSqPriorDensity r) := by
    rw [show cosSqPriorDensity r = fun t ↦ r⁻¹ * Real.cos (Real.pi * t / (2 * r)) ^ 2 from rfl]
    fun_prop
  have hint : Integrable (cosSqPriorDensity r) (volume.restrict (Set.Icc (-r) r)) :=
    hcont.continuousOn.integrableOn_Icc
  rw [cosSqPriorMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (cosSqPriorDensity_nonneg hr)),
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -r ≤ r),
    integral_cosSqPriorDensity hr, ENNReal.ofReal_one]

/-- Exact prior Fisher information identity `4 * ∫ t in (-r)..r, (deriv (cosPriorRoot r) t) ^ 2 =
π ^ 2 / r ^ 2` for `0 < r`. -/
theorem four_mul_integral_sq_deriv_cosPriorRoot {r : ℝ} (hr : 0 < r) :
    4 * ∫ t in (-r)..r, deriv (cosPriorRoot r) t ^ 2 = Real.pi ^ 2 / r ^ 2 := by
  have hsq : ∀ t : ℝ, 4 * deriv (cosPriorRoot r) t ^ 2 =
      (Real.pi ^ 2 / r ^ 2) * (r⁻¹ * Real.sin (Real.pi * t / (2 * r)) ^ 2) := by
    intro t
    rw [(hasDerivAt_cosPriorRoot r t).deriv]
    have hsqrt : √r⁻¹ ^ 2 = r⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hr.le)
    calc 4 * (-(√r⁻¹ * (Real.pi / (2 * r)) * Real.sin (Real.pi * t / (2 * r)))) ^ 2
        = 4 * (√r⁻¹ ^ 2 * (Real.pi / (2 * r)) ^ 2 * Real.sin (Real.pi * t / (2 * r)) ^ 2) := by
            ring
      _ = 4 * (r⁻¹ * (Real.pi / (2 * r)) ^ 2 * Real.sin (Real.pi * t / (2 * r)) ^ 2) := by
            rw [hsqrt]
      _ = (Real.pi ^ 2 / r ^ 2) * (r⁻¹ * Real.sin (Real.pi * t / (2 * r)) ^ 2) := by
            field_simp [hr.ne']; ring
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [hsq]
  rw [intervalIntegral.integral_const_mul]
  suffices hint1 : ∫ t in (-r)..r, r⁻¹ * Real.sin (Real.pi * t / (2 * r)) ^ 2 = 1 by
    rw [hint1, mul_one]
  let G : ℝ → ℝ := fun t ↦ t / (2 * r) - (2 * Real.pi)⁻¹ * Real.sin (Real.pi * t / r)
  have hderiv : ∀ t ∈ Set.uIcc (-r) r,
      HasDerivAt G (r⁻¹ * Real.sin (Real.pi * t / (2 * r)) ^ 2) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ x / (2 * r)) (1 / (2 * r)) t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const (2 * r)⁻¹
    have hlin : HasDerivAt (fun x : ℝ ↦ Real.pi * x / r) (Real.pi / r) t := by
      have heq : (fun x : ℝ ↦ Real.pi * x / r) = fun x : ℝ ↦ (Real.pi / r) * x := by ext x; ring
      rw [heq]; simpa using (hasDerivAt_id t).const_mul (Real.pi / r)
    have h2 := (hlin.sin).const_mul (2 * Real.pi)⁻¹
    refine (h1.sub h2).congr_deriv ?_
    have h2arg : Real.pi * t / r = 2 * (Real.pi * t / (2 * r)) := by ring
    rw [h2arg, Real.cos_two_mul', Real.cos_sq']
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hr.ne', hpi]
    ring
  have hcont : Continuous (fun t : ℝ ↦ r⁻¹ * Real.sin (Real.pi * t / (2 * r)) ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-r) r)]
  dsimp [G]
  have hr1 : Real.pi * r / r = Real.pi := by field_simp [hr.ne']
  have hr2 : Real.pi * -r / r = -Real.pi := by field_simp [hr.ne']
  rw [hr1, hr2, Real.sin_pi, Real.sin_neg, Real.sin_pi]
  field_simp [hr.ne']
  ring

end CosSqPrior

/-! ### Cube Product Cosine-Squared Prior Identities -/

section CubeCosSqPrior

/-- Restricted Lebesgue product measure on the cube `[-r, r] ^ d`. -/
noncomputable def cubeLebesgue (d : ℕ) (r : ℝ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc (-r) r)

/-- Definitional unfolding of `cubeLebesgue`. -/
lemma cubeLebesgue_def (d : ℕ) (r : ℝ) :
    cubeLebesgue d r = Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc (-r) r) := by rfl

instance instIsFiniteMeasureCubeLebesgue (d : ℕ) (r : ℝ) :
    IsFiniteMeasure (cubeLebesgue d r) := by
  have : Fact (volume (Set.Icc (-r) r) < ∞) := ⟨measure_Icc_lt_top⟩
  rw [cubeLebesgue_def]
  infer_instance

/-- Almost every point under `cubeLebesgue d r` has all coordinates in `Set.Icc (-r) r`. -/
theorem ae_mem_cube_cubeLebesgue (d : ℕ) (r : ℝ) :
    ∀ᵐ s ∂cubeLebesgue d r, ∀ k : Fin d, s k ∈ Set.Icc (-r) r := by
  have : Fact (volume (Set.Icc (-r) r) < ∞) := ⟨measure_Icc_lt_top⟩
  rw [cubeLebesgue_def]
  exact Filter.eventually_all.mpr fun k ↦
    Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem measurableSet_Icc)

/-- Every continuous function on `Fin d → ℝ` is integrable under `cubeLebesgue d r`. -/
theorem integrable_cubeLebesgue_of_continuous {d : ℕ} {r : ℝ} {G : (Fin d → ℝ) → ℝ}
    (hG : Continuous G) : Integrable G (cubeLebesgue d r) := by
  let K : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Icc (-r) r
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  refine Integrable.of_bound hG.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_cube_cubeLebesgue d r] with s hs
  exact hC s (fun k _ ↦ hs k)

/-- Product factorization of `(cosSqPriorMeasure r) ^ d` as a `withDensity` measure over
`cubeLebesgue d r`. -/
theorem pi_cosSqPriorMeasure_eq_withDensity (d : ℕ) {r : ℝ} (hr : 0 < r) :
    Measure.pi (fun _ : Fin d ↦ cosSqPriorMeasure r) =
      (cubeLebesgue d r).withDensity
        fun s ↦ ENNReal.ofReal (∏ k : Fin d, cosSqPriorDensity r (s k)) := by
  have : Fact (volume (Set.Icc (-r) r) < ∞) := ⟨measure_Icc_lt_top⟩
  have : IsProbabilityMeasure (cosSqPriorMeasure r) := isProbabilityMeasure_cosSqPriorMeasure hr
  have hmeas : Measurable fun t : ℝ ↦ ENNReal.ofReal (cosSqPriorDensity r t) := by
    rw [show cosSqPriorDensity r = fun t ↦ r⁻¹ * Real.cos (Real.pi * t / (2 * r)) ^ 2 from rfl]
    fun_prop
  rw [show (fun _ : Fin d ↦ cosSqPriorMeasure r) =
      fun _ : Fin d ↦ (volume.restrict (Set.Icc (-r) r)).withDensity
        (fun t ↦ ENNReal.ofReal (cosSqPriorDensity r t)) from rfl,
    TauCeti.pi_withDensity (fun _ : Fin d ↦ volume.restrict (Set.Icc (-r) r)) (fun _ ↦ hmeas),
    ← cubeLebesgue_def]
  congr 1 with s
  rw [ENNReal.ofReal_prod_of_nonneg fun k _ ↦ cosSqPriorDensity_nonneg hr (s k)]

/-- Unit-mass identity for the product cosine-squared prior density over `cubeLebesgue d r`. -/
theorem integral_cubeLebesgue_prod_cosSqPriorDensity (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ s, (∏ k : Fin d, cosSqPriorDensity r (s k)) ∂cubeLebesgue d r = 1 := by
  have : Fact (volume (Set.Icc (-r) r) < ∞) := ⟨measure_Icc_lt_top⟩
  rw [cubeLebesgue_def, MeasureTheory.integral_fintype_prod_eq_prod]
  convert Finset.prod_const_one with k _
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -r ≤ r),
    integral_cosSqPriorDensity hr]

/-- Coordinatewise fundamental-theorem-of-calculus identity on `cubeLebesgue d r`: if `F` vanishes
on the boundary faces `s j = ±r` and has partial derivative `G` along coordinate `j`, then
`∫ s, G s ∂cubeLebesgue d r = 0`. -/
theorem integral_cubeLebesgue_eq_zero_of_hasDerivAt_update {d : ℕ} {r : ℝ} (hr : 0 < r)
    (j : Fin d) (F : (Fin d → ℝ) → ℝ) {G : (Fin d → ℝ) → ℝ} (hG : Continuous G)
    (h_neg : ∀ s, F (Function.update s j (-r)) = 0)
    (h_pos : ∀ s, F (Function.update s j r) = 0)
    (h_deriv : ∀ s, HasDerivAt (fun t : ℝ ↦ F (Function.update s j t)) (G s) (s j)) :
    ∫ s, G s ∂cubeLebesgue d r = 0 := by
  have : Fact (volume (Set.Icc (-r) r) < ∞) := ⟨measure_Icc_lt_top⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos j).ne'
  set μ1 : Measure ℝ := volume.restrict (Set.Icc (-r) r)
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j).symm
  have hmp : MeasurePreserving e (μ1.prod (Measure.pi fun _ : Fin n ↦ μ1))
      (Measure.pi fun _ : Fin (n + 1) ↦ μ1) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ1) j).symm
  have hG_int : Integrable G (cubeLebesgue (n + 1) r) := integrable_cubeLebesgue_of_continuous hG
  have hprod_int : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ G (e p))
      (μ1.prod (Measure.pi fun _ : Fin n ↦ μ1)) :=
    hmp.integrable_comp_of_integrable hG_int
  rw [cubeLebesgue_def, ← hmp.integral_comp',
    integral_prod_symm (fun p : ℝ × (Fin n → ℝ) ↦ G (e p)) hprod_int]
  suffices h0 : ∀ s' : Fin n → ℝ, ∫ t, G (@Fin.insertNth n (fun _ ↦ ℝ) j t s') ∂μ1 = 0 by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, h0]
  intro s'
  let ins : ℝ → (Fin (n + 1) → ℝ) := fun τ ↦ @Fin.insertNth n (fun _ ↦ ℝ) j τ s'
  have hupd : ∀ t τ : ℝ, Function.update (ins t) j τ = ins τ := by
    intro t τ
    ext k
    exact j.succAboveCases (by simp [ins]) (fun i ↦ by simp [ins, Fin.succAbove_ne]) k
  have hd : ∀ t ∈ Set.uIcc (-r) r,
      HasDerivAt (fun τ : ℝ ↦ F (ins τ)) (G (ins t)) t := by
    intro t _
    have h1 := h_deriv (ins t)
    have hsame : ins t j = t := by simp [ins]
    rw [hsame] at h1
    simpa only [hupd t] using h1
  have hins_cont : Continuous ins := by
    rw [continuous_pi_iff]
    refine j.succAboveCases ?_ fun i ↦ ?_
    · simpa [ins] using continuous_id'
    · simpa [ins] using continuous_const
  have hcont_t : Continuous (fun t : ℝ ↦ G (ins t)) := hG.comp hins_cont
  rw [show ∫ t, G (ins t) ∂μ1 = ∫ t in (-r)..r, G (ins t) by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_t.intervalIntegrable (-r) r),
    ← hupd 0 r, ← hupd 0 (-r), h_pos, h_neg, sub_zero]

/-- Partial derivative along coordinate `j` of the product cosine root-density on `Fin d → ℝ`. -/
noncomputable def priorRootPartial {d : ℕ} (r : ℝ) (j : Fin d) (s : Fin d → ℝ) : ℝ :=
  ∏ ℓ : Fin d, if ℓ = j then deriv (cosPriorRoot r) (s ℓ) else cosPriorRoot r (s ℓ)

/-- Definitional unfolding of `priorRootPartial`. -/
lemma priorRootPartial_def {d : ℕ} (r : ℝ) (j : Fin d) (s : Fin d → ℝ) :
    priorRootPartial r j s =
      ∏ ℓ : Fin d, if ℓ = j then deriv (cosPriorRoot r) (s ℓ) else cosPriorRoot r (s ℓ) := by rfl

/-- Continuity of `priorRootPartial r j`. -/
theorem continuous_priorRootPartial {d : ℕ} (r : ℝ) (j : Fin d) :
    Continuous (priorRootPartial r j) := by
  rw [show priorRootPartial r j = fun s ↦ ∏ ℓ : Fin d,
      if ℓ = j then deriv (cosPriorRoot r) (s ℓ) else cosPriorRoot r (s ℓ) from rfl]
  refine continuous_finset_prod_aux Finset.univ fun ℓ _ ↦ ?_
  by_cases hℓ : ℓ = j
  · simp only [hℓ, ↓reduceIte]
    have hd : deriv (cosPriorRoot r) =
        fun t ↦ -(√r⁻¹ * (Real.pi / (2 * r)) * Real.sin (Real.pi * t / (2 * r))) :=
      funext fun t ↦ (hasDerivAt_cosPriorRoot r t).deriv
    rw [hd]; fun_prop
  · simp only [hℓ, ↓reduceIte, cosPriorRoot_def]; fun_prop

/-- Orthogonality and Fisher-information normalization of `priorRootPartial` on `cubeLebesgue d r`.
-/
theorem four_mul_integral_priorRootPartial_mul {d : ℕ} {r : ℝ} (hr : 0 < r)
    (j k : Fin d) :
    4 * ∫ s, priorRootPartial r j s * priorRootPartial r k s ∂cubeLebesgue d r =
      if j = k then Real.pi ^ 2 / r ^ 2 else 0 := by
  have : Fact (volume (Set.Icc (-r) r) < ∞) := ⟨measure_Icc_lt_top⟩
  let f : Fin d → ℝ → ℝ := fun ℓ t ↦
    (if ℓ = j then deriv (cosPriorRoot r) t else cosPriorRoot r t) *
      (if ℓ = k then deriv (cosPriorRoot r) t else cosPriorRoot r t)
  have hprod : ∀ s : Fin d → ℝ,
      priorRootPartial r j s * priorRootPartial r k s = ∏ ℓ : Fin d, f ℓ (s ℓ) := fun s ↦ by
    rw [priorRootPartial_def, priorRootPartial_def, ← Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [cubeLebesgue_def, MeasureTheory.integral_fintype_prod_eq_prod]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    have hj_mem : j ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ j
    rw [← Finset.mul_prod_erase Finset.univ (fun ℓ ↦ ∫ t in Set.Icc (-r) r, f ℓ t) hj_mem,
      ← mul_assoc]
    have hrest : ∏ ℓ ∈ Finset.univ.erase j, ∫ t in Set.Icc (-r) r, f ℓ t = 1 := by
      refine Finset.prod_eq_one fun ℓ hℓ ↦ ?_
      have hne : ℓ ≠ j := Finset.ne_of_mem_erase hℓ
      have hfℓ : f ℓ = cosSqPriorDensity r := by
        ext t; simp [f, hne, ← sq, cosPriorRoot_sq hr.le]
      rw [hfℓ, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : -r ≤ r),
        integral_cosSqPriorDensity hr]
    have hj_val : 4 * ∫ t in Set.Icc (-r) r, f j t = Real.pi ^ 2 / r ^ 2 := by
      have hfj : f j = fun t ↦ deriv (cosPriorRoot r) t ^ 2 := by ext t; simp [f, sq]
      rw [hfj, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : -r ≤ r),
        four_mul_integral_sq_deriv_cosPriorRoot hr]
    rw [hrest, mul_one, hj_val]
  · simp only [hjk, ↓reduceIte]
    suffices h0 : ∫ t in Set.Icc (-r) r, f j t = 0 by
      rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, mul_zero]
    have hfj : f j = fun t ↦ (2⁻¹ : ℝ) * (2 * cosPriorRoot r t * deriv (cosPriorRoot r) t) := by
      ext t; simp [f, hjk]; ring
    rw [hfj, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -r ≤ r),
      intervalIntegral.integral_const_mul]
    have hd : ∀ t ∈ Set.uIcc (-r) r,
        HasDerivAt (cosSqPriorDensity r) (2 * cosPriorRoot r t * deriv (cosPriorRoot r) t) t :=
      fun t _ ↦ hasDerivAt_cosSqPriorDensity_eq_mul_deriv_cosPriorRoot hr.le t
    have hcont : Continuous (fun t ↦ 2 * cosPriorRoot r t * deriv (cosPriorRoot r) t) := by
      have hd' : deriv (cosPriorRoot r) =
          fun t ↦ -(√r⁻¹ * (Real.pi / (2 * r)) * Real.sin (Real.pi * t / (2 * r))) :=
        funext fun t ↦ (hasDerivAt_cosPriorRoot r t).deriv
      rw [hd']; unfold cosPriorRoot; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable (-r) r),
      cosSqPriorDensity_self, cosSqPriorDensity_neg_self, sub_zero, mul_zero]

/-- Quadratic-form identity for linear combinations of `priorRootPartial` on `cubeLebesgue d r`. -/
theorem four_mul_integral_sq_sum_priorRootPartial {d : ℕ} {r : ℝ} (hr : 0 < r)
    (c : Fin d → ℝ) :
    4 * ∫ s, (∑ j : Fin d, c j * priorRootPartial r j s) ^ 2 ∂cubeLebesgue d r =
      (Real.pi ^ 2 / r ^ 2) * ∑ j : Fin d, c j ^ 2 := by
  have hexp : (fun s ↦ (∑ j : Fin d, c j * priorRootPartial r j s) ^ 2) =
      fun s ↦ ∑ j : Fin d, ∑ k : Fin d,
        (c j * c k) * (priorRootPartial r j s * priorRootPartial r k s) := by
    ext s
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hint : ∀ j k : Fin d, Integrable
      (fun s ↦ (c j * c k) * (priorRootPartial r j s * priorRootPartial r k s))
      (cubeLebesgue d r) := fun j k ↦
    integrable_cubeLebesgue_of_continuous <| by
      have := continuous_priorRootPartial r j
      have := continuous_priorRootPartial r k
      fun_prop
  rw [hexp, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint j k,
    Finset.mul_sum]
  have hrow : ∀ j : Fin d,
      4 * ∫ s, (∑ k : Fin d, (c j * c k) *
          (priorRootPartial r j s * priorRootPartial r k s)) ∂cubeLebesgue d r =
        (Real.pi ^ 2 / r ^ 2) * c j ^ 2 := by
    intro j
    rw [integral_finsetSum _ fun k _ ↦ hint j k, Finset.mul_sum]
    have hterm : ∀ k : Fin d,
        4 * ∫ s, (c j * c k) * (priorRootPartial r j s * priorRootPartial r k s)
            ∂cubeLebesgue d r =
          if j = k then (Real.pi ^ 2 / r ^ 2) * c j ^ 2 else 0 := by
      intro k
      rw [integral_const_mul, ← mul_assoc, mul_comm 4 (c j * c k), mul_assoc,
        four_mul_integral_priorRootPartial_mul hr j k]
      split_ifs with hjk
      · subst hjk; ring
      · ring
    simp_rw [hterm]
    simp
  simp_rw [hrow, ← Finset.mul_sum]

end CubeCosSqPrior

/-! ### Bounded Linear Density Tilt Family -/

section LinearTilt

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise linear density tilt weight `1 + ⟪u, Δ z⟫_ℝ`. -/
def linearTiltWeight (Δ : Ω → E) (u : E) (z : Ω) : ℝ :=
  1 + ⟪u, Δ z⟫_ℝ

/-- Definitional unfolding of `linearTiltWeight`. -/
lemma linearTiltWeight_def (Δ : Ω → E) (u : E) (z : Ω) :
    linearTiltWeight Δ u z = 1 + ⟪u, Δ z⟫_ℝ := by rfl

@[simp, grind =]
theorem linearTiltWeight_zero_left (Δ : Ω → E) (z : Ω) :
    linearTiltWeight Δ 0 z = 1 := by
  simp [linearTiltWeight_def]

@[simp, grind =]
theorem linearTiltWeight_zero_right (u : E) (z : Ω) :
    linearTiltWeight (0 : Ω → E) u z = 1 := by
  simp [linearTiltWeight_def]

/-- Continuity of `u ↦ linearTiltWeight Δ u z` in the tilt parameter `u`. -/
@[fun_prop]
theorem continuous_linearTiltWeight_left (Δ : Ω → E) (z : Ω) :
    Continuous fun u ↦ linearTiltWeight Δ u z := by
  rw [show (fun u ↦ linearTiltWeight Δ u z) = fun u ↦ 1 + ⟪u, Δ z⟫_ℝ from rfl]
  fun_prop

/-- Lower bound `1 - B * ‖u‖ ≤ linearTiltWeight Δ u z` when `∀ z, ‖Δ z‖ ≤ B`. -/
theorem one_sub_le_linearTiltWeight {Δ : Ω → E} {B : ℝ} (hB : ∀ z, ‖Δ z‖ ≤ B)
    (u : E) (z : Ω) :
    1 - B * ‖u‖ ≤ linearTiltWeight Δ u z := by
  have habs : |⟪u, Δ z⟫_ℝ| ≤ B * ‖u‖ := by
    calc |⟪u, Δ z⟫_ℝ| ≤ ‖u‖ * ‖Δ z‖ := abs_real_inner_le_norm u (Δ z)
      _ ≤ ‖u‖ * B := mul_le_mul_of_nonneg_left (hB z) (norm_nonneg u)
      _ = B * ‖u‖ := mul_comm _ _
  rw [linearTiltWeight_def]
  linarith [(abs_le.mp habs).1]

/-- Upper bound `linearTiltWeight Δ u z ≤ 1 + B * ‖u‖` when `∀ z, ‖Δ z‖ ≤ B`. -/
theorem linearTiltWeight_le_one_add {Δ : Ω → E} {B : ℝ} (hB : ∀ z, ‖Δ z‖ ≤ B)
    (u : E) (z : Ω) :
    linearTiltWeight Δ u z ≤ 1 + B * ‖u‖ := by
  have habs : |⟪u, Δ z⟫_ℝ| ≤ B * ‖u‖ := by
    calc |⟪u, Δ z⟫_ℝ| ≤ ‖u‖ * ‖Δ z‖ := abs_real_inner_le_norm u (Δ z)
      _ ≤ ‖u‖ * B := mul_le_mul_of_nonneg_left (hB z) (norm_nonneg u)
      _ = B * ‖u‖ := mul_comm _ _
  rw [linearTiltWeight_def]
  linarith [(abs_le.mp habs).2]

/-- Uniform lower bound `1 / 2 ≤ linearTiltWeight Δ u z` when `∀ z, ‖Δ z‖ ≤ B` and
`B * ‖u‖ ≤ 1 / 2`. -/
theorem half_le_linearTiltWeight {Δ : Ω → E} {B : ℝ} (hB : ∀ z, ‖Δ z‖ ≤ B)
    {u : E} (hu : B * ‖u‖ ≤ 1 / 2) (z : Ω) :
    1 / 2 ≤ linearTiltWeight Δ u z :=
  by linarith [one_sub_le_linearTiltWeight hB u z]

/-- Uniform upper bound `linearTiltWeight Δ u z ≤ 3 / 2` when `∀ z, ‖Δ z‖ ≤ B` and
`B * ‖u‖ ≤ 1 / 2`. -/
theorem linearTiltWeight_le_three_halves {Δ : Ω → E} {B : ℝ} (hB : ∀ z, ‖Δ z‖ ≤ B)
    {u : E} (hu : B * ‖u‖ ≤ 1 / 2) (z : Ω) :
    linearTiltWeight Δ u z ≤ 3 / 2 :=
  by linarith [linearTiltWeight_le_one_add hB u z]

section Measure

variable [MeasurableSpace Ω]

/-- Linearly tilted measure `P₀.withDensity (fun z ↦ ENNReal.ofReal (linearTiltWeight Δ u z))`. -/
noncomputable def linearTiltMeasure (P₀ : Measure Ω) (Δ : Ω → E) (u : E) : Measure Ω :=
  P₀.withDensity fun z ↦ ENNReal.ofReal (linearTiltWeight Δ u z)

/-- Definitional unfolding of `linearTiltMeasure`. -/
lemma linearTiltMeasure_def (P₀ : Measure Ω) (Δ : Ω → E) (u : E) :
    linearTiltMeasure P₀ Δ u =
      P₀.withDensity fun z ↦ ENNReal.ofReal (linearTiltWeight Δ u z) := by rfl

@[simp, grind =]
theorem linearTiltMeasure_zero (P₀ : Measure Ω) (Δ : Ω → E) :
    linearTiltMeasure P₀ Δ 0 = P₀ := by
  have h1 : (fun z : Ω ↦ ENNReal.ofReal (linearTiltWeight Δ 0 z)) = 1 := by
    ext z; simp
  rw [linearTiltMeasure_def, h1, withDensity_one]

@[simp, grind =]
theorem linearTiltMeasure_zero_score (P₀ : Measure Ω) (u : E) :
    linearTiltMeasure P₀ (0 : Ω → E) u = P₀ := by
  have h1 : (fun z : Ω ↦ ENNReal.ofReal (linearTiltWeight (0 : Ω → E) u z)) = 1 := by
    ext z; simp
  rw [linearTiltMeasure_def, h1, withDensity_one]

private lemma aestronglyMeasurable_linearTiltWeight {P₀ : Measure Ω} {Δ : Ω → E}
    (hΔ : AEStronglyMeasurable Δ P₀) (u : E) :
    AEStronglyMeasurable (linearTiltWeight Δ u) P₀ := by
  rw [show linearTiltWeight Δ u = fun z ↦ 1 + (innerSL ℝ u) (Δ z) from rfl]
  exact aestronglyMeasurable_const.add ((innerSL ℝ u).continuous.comp_aestronglyMeasurable hΔ)

private lemma integrable_linearTiltWeight {P₀ : Measure Ω} [IsFiniteMeasure P₀] {Δ : Ω → E}
    (hΔ : AEStronglyMeasurable Δ P₀) {B : ℝ} (hB : ∀ z, ‖Δ z‖ ≤ B) (u : E) :
    Integrable (linearTiltWeight Δ u) P₀ := by
  have hΔ_int : Integrable Δ P₀ := Integrable.of_bound hΔ B (ae_of_all _ hB)
  rw [show linearTiltWeight Δ u = fun z ↦ 1 + (innerSL ℝ u) (Δ z) from rfl]
  exact (integrable_const 1).add ((innerSL ℝ u).integrable_comp hΔ_int)

/-- When `Δ` is bounded, zero-mean under `P₀`, and `B * ‖u‖ ≤ 1 / 2`, `linearTiltMeasure P₀ Δ u`
is a probability measure. -/
theorem isProbabilityMeasure_linearTiltMeasure [CompleteSpace E]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {Δ : Ω → E} (hΔ_meas : AEStronglyMeasurable Δ P₀) {B : ℝ} (hB : ∀ z, ‖Δ z‖ ≤ B)
    (hΔ_zero : ∫ z, Δ z ∂P₀ = 0) {u : E} (hu : B * ‖u‖ ≤ 1 / 2) :
    IsProbabilityMeasure (linearTiltMeasure P₀ Δ u) := by
  refine ⟨?_⟩
  have hΔ_int : Integrable Δ P₀ := Integrable.of_bound hΔ_meas B (ae_of_all _ hB)
  have hw_int : Integrable (linearTiltWeight Δ u) P₀ :=
    integrable_linearTiltWeight hΔ_meas hB u
  have hw_nonneg : ∀ z, 0 ≤ linearTiltWeight Δ u z := fun z ↦
    by linarith [half_le_linearTiltWeight hB hu z]
  have hint_one : ∫ z, linearTiltWeight Δ u z ∂P₀ = 1 := by
    rw [show linearTiltWeight Δ u = fun z ↦ (1 : ℝ) + (innerSL ℝ u) (Δ z) from rfl,
      integral_add (integrable_const 1) ((innerSL ℝ u).integrable_comp hΔ_int),
      integral_const, probReal_univ, one_smul]
    have hcomm := (innerSL ℝ u).integral_comp_comm hΔ_int
    change ∫ z, (innerSL ℝ u) (Δ z) ∂P₀ = (innerSL ℝ u) (∫ z, Δ z ∂P₀) at hcomm
    rw [hcomm, hΔ_zero, map_zero, add_zero]
  rw [linearTiltMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hw_int (ae_of_all _ hw_nonneg), hint_one,
    ENNReal.ofReal_one]

/-- Quadratic relative-entropy bound `klDiv (linearTiltMeasure P₀ Δ u) P₀ ≤
ENNReal.ofReal (B ^ 2 * ‖u‖ ^ 2)` for bounded zero-mean linear tilts. -/
theorem klDiv_linearTiltMeasure_le [CompleteSpace E]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {Δ : Ω → E} (hΔ_meas : AEStronglyMeasurable Δ P₀) {B : ℝ} (hB : ∀ z, ‖Δ z‖ ≤ B)
    (hΔ_zero : ∫ z, Δ z ∂P₀ = 0) {u : E} (hu : B * ‖u‖ ≤ 1 / 2) :
    klDiv (linearTiltMeasure P₀ Δ u) P₀ ≤ ENNReal.ofReal (B ^ 2 * ‖u‖ ^ 2) := by
  have : IsProbabilityMeasure (linearTiltMeasure P₀ Δ u) :=
    isProbabilityMeasure_linearTiltMeasure hΔ_meas hB hΔ_zero hu
  have hac : linearTiltMeasure P₀ Δ u ≪ P₀ := withDensity_absolutelyContinuous _ _
  have hw_aemeas : AEMeasurable (fun z ↦ ENNReal.ofReal (linearTiltWeight Δ u z)) P₀ :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (aestronglyMeasurable_linearTiltWeight hΔ_meas u).aemeasurable
  have hrn : (linearTiltMeasure P₀ Δ u).rnDeriv P₀ =ᵐ[P₀]
      fun z ↦ ENNReal.ofReal (linearTiltWeight Δ u z) :=
    Measure.rnDeriv_withDensity₀ P₀ hw_aemeas
  have hklFun_le_sq : ∀ t : ℝ, 0 ≤ t → klFun t ≤ (t - 1) ^ 2 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hpos
    · simp [klFun]
    · have hlog := Real.log_le_sub_one_of_pos hpos
      have hmul : t * Real.log t ≤ t * (t - 1) := mul_le_mul_of_nonneg_left hlog ht
      rw [klFun]
      nlinarith
  calc klDiv (linearTiltMeasure P₀ Δ u) P₀
      = ∫⁻ z, ENNReal.ofReal (klFun ((linearTiltMeasure P₀ Δ u).rnDeriv P₀ z).toReal) ∂P₀ :=
        klDiv_eq_lintegral_klFun_of_ac hac
    _ ≤ ∫⁻ z, ENNReal.ofReal ((((linearTiltMeasure P₀ Δ u).rnDeriv P₀ z).toReal - 1) ^ 2) ∂P₀ :=
        lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hklFun_le_sq _ ENNReal.toReal_nonneg)
    _ ≤ ∫⁻ _ : Ω, ENNReal.ofReal (B ^ 2 * ‖u‖ ^ 2) ∂P₀ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hrn] with z hz
        have hw_nn : 0 ≤ linearTiltWeight Δ u z := by linarith [half_le_linearTiltWeight hB hu z]
        rw [hz, ENNReal.toReal_ofReal hw_nn, linearTiltWeight_def, add_sub_cancel_left]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcs : |⟪u, Δ z⟫_ℝ| ≤ B * ‖u‖ := by
          calc |⟪u, Δ z⟫_ℝ| ≤ ‖u‖ * ‖Δ z‖ := abs_real_inner_le_norm u (Δ z)
            _ ≤ ‖u‖ * B := mul_le_mul_of_nonneg_left (hB z) (norm_nonneg u)
            _ = B * ‖u‖ := mul_comm _ _
        calc ⟪u, Δ z⟫_ℝ ^ 2 = |⟪u, Δ z⟫_ℝ| ^ 2 := (sq_abs _).symm
          _ ≤ (B * ‖u‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
          _ = B ^ 2 * ‖u‖ ^ 2 := mul_pow B ‖u‖ 2
    _ = ENNReal.ofReal (B ^ 2 * ‖u‖ ^ 2) := by simp

/-- Product measure density factorization for `Fin N` i.i.d. copies of
`linearTiltMeasure P₀ Δ u`. -/
theorem pi_linearTiltMeasure {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {Δ : Ω → E} (hΔ_meas : AEStronglyMeasurable Δ P₀) {B : ℝ} (hB : ∀ z, ‖Δ z‖ ≤ B)
    {u : E} (hu : B * ‖u‖ ≤ 1 / 2) (N : ℕ) :
    Measure.pi (fun _ : Fin N ↦ linearTiltMeasure P₀ Δ u) =
      (Measure.pi fun _ : Fin N ↦ P₀).withDensity
        fun z ↦ ENNReal.ofReal (∏ i : Fin N, linearTiltWeight Δ u (z i)) := by
  let f : Ω → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (linearTiltWeight Δ u z)
  have hf : AEMeasurable f P₀ :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (aestronglyMeasurable_linearTiltWeight hΔ_meas u).aemeasurable
  have hfin : IsFiniteMeasure (P₀.withDensity f) := by
    refine isFiniteMeasure_withDensity ?_
    have hle : ∀ z, f z ≤ ENNReal.ofReal (3 / 2) := fun z ↦
      ENNReal.ofReal_le_ofReal (linearTiltWeight_le_three_halves hB hu z)
    have hlt : ∫⁻ z, f z ∂P₀ ≤ ENNReal.ofReal (3 / 2) :=
      (lintegral_mono hle).trans_eq (by simp)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlt
  rw [show (fun _ : Fin N ↦ linearTiltMeasure P₀ Δ u) = fun _ : Fin N ↦ P₀.withDensity f from rfl,
    TauCeti.pi_withDensity₀ (fun _ : Fin N ↦ P₀) (fun _ ↦ hf)]
  congr 1 with z
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by linarith [half_le_linearTiltWeight hB hu (z i)]]

/-- Zero-mean property of the directional linear-tilt score `⟪v, Δ ω⟫_ℝ / linearTiltWeight Δ u ω`
under `linearTiltMeasure P₀ Δ u`. -/
theorem integral_linearTilt_score_eq_zero [CompleteSpace E]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {Δ : Ω → E} (hΔ_meas : StronglyMeasurable Δ) {B : ℝ} (hB : ∀ ω, ‖Δ ω‖ ≤ B)
    (hΔ_zero : ∫ ω, Δ ω ∂P₀ = 0) {u : E} (hu : B * ‖u‖ ≤ 1 / 2) (v : E) :
    ∫ ω, ⟪v, Δ ω⟫_ℝ / linearTiltWeight Δ u ω ∂linearTiltMeasure P₀ Δ u = 0 := by
  have hw_meas : Measurable fun ω ↦ ENNReal.ofReal (linearTiltWeight Δ u ω) := by
    have h1 : Measurable fun ω ↦ linearTiltWeight Δ u ω := by
      rw [show linearTiltWeight Δ u = fun ω ↦ 1 + (innerSL ℝ u) (Δ ω) from rfl]
      exact measurable_const.add
        (((innerSL ℝ u).continuous.comp_stronglyMeasurable hΔ_meas).measurable)
    exact ENNReal.measurable_ofReal.comp h1
  have hw_lt : ∀ ω, ENNReal.ofReal (linearTiltWeight Δ u ω) < ∞ := fun _ ↦ ENNReal.ofReal_lt_top
  rw [linearTiltMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hw_meas (ae_of_all _ hw_lt)]
  have hcongr : (fun ω ↦ (ENNReal.ofReal (linearTiltWeight Δ u ω)).toReal •
      (⟪v, Δ ω⟫_ℝ / linearTiltWeight Δ u ω)) = fun ω ↦ (innerSL ℝ v) (Δ ω) := by
    ext ω
    have hw_pos : 0 < linearTiltWeight Δ u ω := by linarith [half_le_linearTiltWeight hB hu ω]
    rw [ENNReal.toReal_ofReal hw_pos.le, smul_eq_mul, mul_div_cancel₀ _ hw_pos.ne']
    rfl
  rw [hcongr]
  have hΔ_int : Integrable Δ P₀ :=
    Integrable.of_bound hΔ_meas.aestronglyMeasurable B (ae_of_all _ hB)
  have hcomm := (innerSL ℝ v).integral_comp_comm hΔ_int
  change ∫ ω, (innerSL ℝ v) (Δ ω) ∂P₀ = (innerSL ℝ v) (∫ ω, Δ ω ∂P₀) at hcomm
  rw [hcomm, hΔ_zero, map_zero]

/-- Zero-mean property of the normalized `N`-sample linear-tilt score sum under `P_u ^ N`. -/
theorem integral_pi_linearTilt_score_sum_eq_zero [CompleteSpace E]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {Δ : Ω → E} (hΔ_meas : StronglyMeasurable Δ) {B : ℝ} (hB : ∀ ω, ‖Δ ω‖ ≤ B)
    (hΔ_zero : ∫ ω, Δ ω ∂P₀ = 0) {u : E} (hu : B * ‖u‖ ≤ 1 / 2) (N : ℕ) (v : E) :
    ∫ z, ((√(N : ℝ))⁻¹ * ∑ i : Fin N, ⟪v, Δ (z i)⟫_ℝ / linearTiltWeight Δ u (z i))
      ∂Measure.pi (fun _ : Fin N ↦ linearTiltMeasure P₀ Δ u) = 0 := by
  set P_u := linearTiltMeasure P₀ Δ u
  have : IsProbabilityMeasure P_u :=
    isProbabilityMeasure_linearTiltMeasure hΔ_meas.aestronglyMeasurable hB hΔ_zero hu
  let σ : Ω → ℝ := fun ω ↦ ⟪v, Δ ω⟫_ℝ / linearTiltWeight Δ u ω
  have hσ_meas : Measurable σ := by
    have hnum : Measurable fun ω ↦ ⟪v, Δ ω⟫_ℝ :=
      ((innerSL ℝ v).continuous.comp_stronglyMeasurable hΔ_meas).measurable
    have hden : Measurable fun ω ↦ linearTiltWeight Δ u ω :=
      measurable_const.add
        (((innerSL ℝ u).continuous.comp_stronglyMeasurable hΔ_meas).measurable)
    exact hnum.div hden
  have h0B : 0 ≤ B := by
    obtain ⟨ω₀⟩ := P₀.nonempty_of_neZero
    exact le_trans (norm_nonneg (Δ ω₀)) (hB ω₀)
  have hσ_bdd : ∀ ω, ‖σ ω‖ ≤ 2 * (‖v‖ * B) := by
    intro ω
    have hw : 1 / 2 ≤ linearTiltWeight Δ u ω := half_le_linearTiltWeight hB hu ω
    have hw_pos : 0 < linearTiltWeight Δ u ω := by linarith
    rw [Real.norm_eq_abs]
    dsimp [σ]
    rw [abs_div, abs_of_pos hw_pos, div_le_iff₀ hw_pos]
    have hcs : |⟪v, Δ ω⟫_ℝ| ≤ ‖v‖ * B :=
      (abs_real_inner_le_norm v (Δ ω)).trans
        (mul_le_mul_of_nonneg_left (hB ω) (norm_nonneg v))
    have hnn : 0 ≤ ‖v‖ * B := mul_nonneg (norm_nonneg v) h0B
    nlinarith
  have hcoord_int : ∀ i : Fin N, Integrable (fun z : Fin N → Ω ↦ σ (z i))
      (Measure.pi fun _ : Fin N ↦ P_u) := fun i ↦
    Integrable.of_bound (hσ_meas.comp (measurable_pi_apply i)).aestronglyMeasurable
      (2 * (‖v‖ * B)) (ae_of_all _ fun z ↦ hσ_bdd (z i))
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hcoord_int i]
  suffices hall : ∀ i : Fin N, ∫ z, σ (z i) ∂Measure.pi (fun _ : Fin N ↦ P_u) = 0 by
    simp [hall]
  intro i
  have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ P_u) i
  have hmap := integral_map (μ := Measure.pi fun _ : Fin N ↦ P_u)
    hmp.measurable.aemeasurable hσ_meas.aestronglyMeasurable
  rw [hmp.map_eq] at hmap
  rw [← hmap]
  exact integral_linearTilt_score_eq_zero hΔ_meas hB hΔ_zero hu v

/-- Second-moment upper bound `(1 - ε)⁻¹ * ∫ ⟪v, Δ ω⟫_ℝ ^ 2 ∂P₀` for the normalized `N`-sample
linear-tilt score sum under `P_u ^ N` when `1 - ε ≤ linearTiltWeight Δ u ω`. -/
theorem integral_pi_linearTilt_score_sum_sq_le [CompleteSpace E]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {Δ : Ω → E} (hΔ_meas : StronglyMeasurable Δ) {B : ℝ} (hB : ∀ ω, ‖Δ ω‖ ≤ B)
    (hΔ_zero : ∫ ω, Δ ω ∂P₀ = 0) {u : E} (hu : B * ‖u‖ ≤ 1 / 2)
    {ε : ℝ} (hε_lt : ε < 1) (hw_ge : ∀ ω, 1 - ε ≤ linearTiltWeight Δ u ω)
    {N : ℕ} (hN : 1 ≤ N) (v : E) :
    ∫ z, ((√(N : ℝ))⁻¹ * ∑ i : Fin N, ⟪v, Δ (z i)⟫_ℝ / linearTiltWeight Δ u (z i)) ^ 2
        ∂Measure.pi (fun _ : Fin N ↦ linearTiltMeasure P₀ Δ u) ≤
      (1 / (1 - ε)) * ∫ ω, ⟪v, Δ ω⟫_ℝ ^ 2 ∂P₀ := by
  set P_u := linearTiltMeasure P₀ Δ u
  set Q_u := Measure.pi fun _ : Fin N ↦ P_u
  have : IsProbabilityMeasure P_u :=
    isProbabilityMeasure_linearTiltMeasure hΔ_meas.aestronglyMeasurable hB hΔ_zero hu
  let σ : Ω → ℝ := fun ω ↦ ⟪v, Δ ω⟫_ℝ / linearTiltWeight Δ u ω
  have hσ_meas : Measurable σ :=
    (((innerSL ℝ v).continuous.comp_stronglyMeasurable hΔ_meas).measurable).div
      (measurable_const.add
        (((innerSL ℝ u).continuous.comp_stronglyMeasurable hΔ_meas).measurable))
  have h0B : 0 ≤ B := by
    obtain ⟨ω₀⟩ := P₀.nonempty_of_neZero
    exact le_trans (norm_nonneg (Δ ω₀)) (hB ω₀)
  have hσ_bdd : ∀ ω, ‖σ ω‖ ≤ 2 * (‖v‖ * B) := by
    intro ω
    have hw : 1 / 2 ≤ linearTiltWeight Δ u ω := half_le_linearTiltWeight hB hu ω
    have hw_pos : 0 < linearTiltWeight Δ u ω := by linarith
    rw [Real.norm_eq_abs]
    dsimp [σ]
    rw [abs_div, abs_of_pos hw_pos, div_le_iff₀ hw_pos]
    have hcs : |⟪v, Δ ω⟫_ℝ| ≤ ‖v‖ * B :=
      (abs_real_inner_le_norm v (Δ ω)).trans
        (mul_le_mul_of_nonneg_left (hB ω) (norm_nonneg v))
    have hnn : 0 ≤ ‖v‖ * B := mul_nonneg (norm_nonneg v) h0B
    nlinarith
  have hprod_int : ∀ i k : Fin N, Integrable (fun z : Fin N → Ω ↦ σ (z i) * σ (z k)) Q_u :=
    fun i k ↦ Integrable.of_bound
      (((hσ_meas.comp (measurable_pi_apply i)).mul
        (hσ_meas.comp (measurable_pi_apply k))).aestronglyMeasurable)
      ((2 * (‖v‖ * B)) ^ 2) (ae_of_all _ fun z ↦ by
        rw [norm_mul, sq]
        exact mul_le_mul (hσ_bdd (z i)) (hσ_bdd (z k)) (norm_nonneg _) (by positivity))
  have hexp : (fun z : Fin N → Ω ↦ ((√(N : ℝ))⁻¹ * ∑ i : Fin N, σ (z i)) ^ 2) =
      fun z ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ k : Fin N, σ (z i) * σ (z k) := by
    ext z
    rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N), sq (∑ i, σ (z i)), Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  change ∫ z, ((√(N : ℝ))⁻¹ * ∑ i : Fin N, σ (z i)) ^ 2 ∂Q_u ≤ _
  rw [hexp, integral_const_mul,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ hprod_int i k]
  have hmean0 : ∫ ω, σ ω ∂P_u = 0 := integral_linearTilt_score_eq_zero hΔ_meas hB hΔ_zero hu v
  have hoff : ∀ i k : Fin N, i ≠ k → ∫ z, σ (z i) * σ (z k) ∂Q_u = 0 := by
    intro i k hik
    rw [TauCeti.integral_pi_eq_integral_integral_update (fun _ : Fin N ↦ P_u) i k (hprod_int i k)]
    simp_rw [Function.update_of_ne hik, Function.update_self, integral_prod_mul, hmean0, mul_zero,
      integral_zero]
  have hdiag : ∀ i : Fin N, ∫ z, σ (z i) * σ (z i) ∂Q_u = ∫ ω, σ ω ^ 2 ∂P_u := by
    intro i
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ P_u) i
    have hmap := integral_map (μ := Q_u) hmp.measurable.aemeasurable
      (hσ_meas.pow_const 2).aestronglyMeasurable
    rw [hmp.map_eq] at hmap
    simpa [sq] using hmap.symm
  have hsum_eq : (∑ i : Fin N, ∫ z, (∑ k : Fin N, σ (z i) * σ (z k)) ∂Q_u) =
      (N : ℝ) * ∫ ω, σ ω ^ 2 ∂P_u := by
    have hrow : ∀ i : Fin N, ∫ z, (∑ k : Fin N, σ (z i) * σ (z k)) ∂Q_u = ∫ ω, σ ω ^ 2 ∂P_u := by
      intro i
      rw [integral_finsetSum _ fun k _ ↦ hprod_int i k]
      rw [Finset.sum_eq_single i (fun k _ hki ↦ hoff i k hki.symm) (by simp), hdiag i]
    simp [hrow]
  rw [hsum_eq, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
  have hw_meas : Measurable fun ω ↦ ENNReal.ofReal (linearTiltWeight Δ u ω) :=
    ENNReal.measurable_ofReal.comp (measurable_const.add
      (((innerSL ℝ u).continuous.comp_stronglyMeasurable hΔ_meas).measurable))
  rw [show P_u = P₀.withDensity (fun ω ↦ ENNReal.ofReal (linearTiltWeight Δ u ω)) from rfl,
    integral_withDensity_eq_integral_toReal_smul hw_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have h1ε_pos : 0 < 1 - ε := by linarith
  have hnum_int : Integrable (fun ω ↦ (1 / (1 - ε)) * ⟪v, Δ ω⟫_ℝ ^ 2) P₀ :=
    Integrable.of_bound
      ((((innerSL ℝ v).continuous.comp_stronglyMeasurable hΔ_meas).pow 2).const_mul
        _).aestronglyMeasurable
      ((1 / (1 - ε)) * (‖v‖ * B) ^ 2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ⟪v, Δ ω⟫_ℝ ^ 2 = |⟪v, Δ ω⟫_ℝ| ^ 2 := (sq_abs _).symm
          _ ≤ (‖v‖ * B) ^ 2 := pow_le_pow_left₀ (abs_nonneg _)
              ((abs_real_inner_le_norm v (Δ ω)).trans
                (mul_le_mul_of_nonneg_left (hB ω) (norm_nonneg v))) 2)
  have hlhs_int : Integrable
      (fun ω ↦ (ENNReal.ofReal (linearTiltWeight Δ u ω)).toReal • σ ω ^ 2) P₀ := by
    refine hnum_int.mono' ?_ (ae_of_all _ fun ω ↦ ?_)
    · exact (((ENNReal.measurable_toReal.comp hw_meas).smul
        (hσ_meas.pow_const 2))).aestronglyMeasurable
    · have hw_pos : 0 < linearTiltWeight Δ u ω := lt_of_lt_of_le h1ε_pos (hw_ge ω)
      rw [ENNReal.toReal_ofReal hw_pos.le, smul_eq_mul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      dsimp [σ]
      have hsimpl : linearTiltWeight Δ u ω * (⟪v, Δ ω⟫_ℝ / linearTiltWeight Δ u ω) ^ 2 =
          ⟪v, Δ ω⟫_ℝ ^ 2 / linearTiltWeight Δ u ω := by field_simp [hw_pos.ne']
      rw [hsimpl, div_eq_inv_mul, one_div]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ h1ε_pos (hw_ge ω)) (sq_nonneg _)
  rw [← integral_const_mul]
  refine integral_mono hlhs_int hnum_int fun ω ↦ ?_
  have hw_pos : 0 < linearTiltWeight Δ u ω := lt_of_lt_of_le h1ε_pos (hw_ge ω)
  rw [ENNReal.toReal_ofReal hw_pos.le, smul_eq_mul]
  dsimp [σ]
  have hsimpl : linearTiltWeight Δ u ω * (⟪v, Δ ω⟫_ℝ / linearTiltWeight Δ u ω) ^ 2 =
      ⟪v, Δ ω⟫_ℝ ^ 2 / linearTiltWeight Δ u ω := by field_simp [hw_pos.ne']
  rw [hsimpl, div_eq_inv_mul, one_div]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ h1ε_pos (hw_ge ω)) (sq_nonneg _)

end Measure

end LinearTilt

/-! ### Radial Ball Clipping -/

section BallClip

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Radial ball clipping onto the closed ball of radius `R` around `0`. -/
noncomputable def ballClip (R : ℝ) (y : F) : F :=
  if ‖y‖ ≤ R then y else (R / ‖y‖) • y

/-- Definitional unfolding of `ballClip`. -/
lemma ballClip_def (R : ℝ) (y : F) :
    ballClip R y = if ‖y‖ ≤ R then y else (R / ‖y‖) • y := by rfl

/-- Inside the closed ball of radius `R`, `ballClip R` acts as the identity. -/
theorem ballClip_of_norm_le {R : ℝ} {y : F} (hy : ‖y‖ ≤ R) :
    ballClip R y = y := by
  simp [ballClip_def, hy]

/-- Outside the closed ball of radius `R`, `ballClip R` rescales `y` radially to norm `R`. -/
theorem ballClip_of_lt_norm {R : ℝ} {y : F} (hy : R < ‖y‖) :
    ballClip R y = (R / ‖y‖) • y := by
  simp [ballClip_def, not_le.mpr hy]

@[simp, grind =]
theorem ballClip_zero_right {R : ℝ} (hR : 0 ≤ R) :
    ballClip R (0 : F) = 0 :=
  ballClip_of_norm_le (by simpa using hR)

/-- Norm bound `‖ballClip R y‖ ≤ R` for `0 ≤ R`. -/
theorem norm_ballClip_le {R : ℝ} (hR : 0 ≤ R) (y : F) :
    ‖ballClip R y‖ ≤ R := by
  rw [ballClip_def]
  split_ifs with hy
  · exact hy
  · have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt hR (not_le.mp hy)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR hy_pos.le),
      div_mul_cancel₀ R hy_pos.ne']

/-- Norm contraction `‖ballClip R y‖ ≤ ‖y‖` for `0 ≤ R`. -/
theorem norm_ballClip_le_norm {R : ℝ} (hR : 0 ≤ R) (y : F) :
    ‖ballClip R y‖ ≤ ‖y‖ := by
  by_cases hy : ‖y‖ ≤ R
  · rw [ballClip_of_norm_le hy]
  · exact (norm_ballClip_le hR y).trans (le_of_not_ge hy)

/-- Pointwise convergence `ballClip R y → y` as `R → ∞`. -/
theorem tendsto_ballClip_atTop (y : F) :
    Tendsto (fun R : ℝ ↦ ballClip R y) atTop (𝓝 y) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop ‖y‖).mono fun _ hR ↦
    (ballClip_of_norm_le hR).symm)

/-- Continuity of `ballClip R` for `0 ≤ R`. -/
theorem continuous_ballClip {R : ℝ} (hR : 0 ≤ R) :
    Continuous (ballClip R : F → F) := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · have h0 : (ballClip 0 : F → F) = fun _ ↦ 0 := by
      ext y
      rw [ballClip_def]
      split_ifs with hy
      · exact norm_le_zero_iff.mp hy
      · simp
    rw [h0]
    exact continuous_const
  · have heq : (ballClip R : F → F) = fun y ↦ (R / max R ‖y‖) • y := by
      ext y
      rw [ballClip_def]
      split_ifs with hy
      · rw [max_eq_left hy, div_self hR_pos.ne', one_smul]
      · rw [max_eq_right (le_of_not_ge hy)]
    rw [heq]
    have hden : ∀ y : F, max R ‖y‖ ≠ 0 := fun y ↦ (lt_of_lt_of_le hR_pos (le_max_left R ‖y‖)).ne'
    exact (continuous_const.div (continuous_const.max continuous_norm) hden).smul continuous_id

/-- Borel measurability of `ballClip R` for `0 ≤ R`. -/
theorem measurable_ballClip [MeasurableSpace F] [BorelSpace F] {R : ℝ} (hR : 0 ≤ R) :
    Measurable (ballClip R : F → F) :=
  (continuous_ballClip hR).measurable

end BallClip

section BallClipInner

/-- Hilbert-space non-expansiveness of `ballClip R` toward every point `x` in the closed ball
`‖x‖ ≤ R`: `‖ballClip R y - x‖ ≤ ‖y - x‖`. -/
theorem norm_ballClip_sub_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {R : ℝ} {x : F} (hx : ‖x‖ ≤ R) (y : F) :
    ‖ballClip R y - x‖ ≤ ‖y - x‖ := by
  have hR : 0 ≤ R := le_trans (norm_nonneg x) hx
  by_cases hy : ‖y‖ ≤ R
  · rw [ballClip_of_norm_le hy]
  · have hy_lt : R < ‖y‖ := not_le.mp hy
    have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt hR hy_lt
    set z : F := ballClip R y
    have hz_eq : z = (R / ‖y‖) • y := ballClip_of_lt_norm hy_lt
    have hyz : y - z = (1 - R / ‖y‖) • y := by
      rw [hz_eq, sub_smul, one_smul]
    have hα_nn : 0 ≤ 1 - R / ‖y‖ := sub_nonneg.mpr ((div_le_one hy_pos).mpr hy_lt.le)
    have hinner_nn : 0 ≤ ⟪y - z, z - x⟫_ℝ := by
      rw [hyz, inner_sub_right, real_inner_smul_left, real_inner_smul_left, hz_eq,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
      have h1 : (R / ‖y‖) * ‖y‖ ^ 2 = R * ‖y‖ := by field_simp [hy_pos.ne']
      have hcs : ⟪y, x⟫_ℝ ≤ R * ‖y‖ := by
        calc ⟪y, x⟫_ℝ ≤ ‖y‖ * ‖x‖ := real_inner_le_norm y x
          _ ≤ ‖y‖ * R := mul_le_mul_of_nonneg_left hx (norm_nonneg y)
          _ = R * ‖y‖ := mul_comm _ _
      nlinarith
    have hsplit : y - x = (y - z) + (z - x) := by abel
    have hsq : ‖z - x‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by
      have hexp : ‖y - x‖ ^ 2 = ‖y - z‖ ^ 2 + 2 * ⟪y - z, z - x⟫_ℝ + ‖z - x‖ ^ 2 := by
        rw [hsplit]
        simpa [sq] using norm_add_sq_real (y - z) (z - x)
      nlinarith [sq_nonneg ‖y - z‖]
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)

end BallClipInner

end InformationTheory
