module

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Beta.Uniform

/-!
# Optimal Sub-Gaussian Concentration for Beta Distributions

This module establishes the Marchal–Arbel optimal sub-Gaussian moment-generating function bound
and symmetry optimality for Beta distributions `betaMeasure α β` with positive shape parameters
`α, β > 0`:

1. **Optimal sub-Gaussian variance proxy (`ProbabilityTheory.betaSubgaussianProxy`)**:
   - `betaSubgaussianProxy α β = ⟨max 0 (4 * (α + β + 1))⁻¹, le_max_left _ _⟩`, equal to
     `(4 * (α + β + 1))⁻¹` whenever `0 ≤ α + β + 1`.
2. **Marchal–Arbel sub-Gaussian MGF bound (`ProbabilityTheory.hasSubgaussianMGF_betaMeasure`)**:
   - For all `α > 0` and `β > 0`, the centered Beta variable `x ↦ x - α / (α + β)` under
     `betaMeasure α β` satisfies `HasSubgaussianMGF` with variance proxy
     `betaSubgaussianProxy α β`, i.e.
     `mgf (fun x ↦ x - α / (α + β)) (betaMeasure α β) t ≤ exp (t ^ 2 / (8 * (α + β + 1)))`
     for all `t : ℝ`.
   - Unlike Hoeffding's bounded-support proxy `1 / 4`, `betaSubgaussianProxy α β` captures the
     concentration rate `O(1 / (α + β))` as `α + β → ∞` and is proved via Kummer's differential
     identity for exponential moments and an integrating-factor comparison on `[0, ∞)` together
     with reflection symmetry `1 - X ~ Beta(β, α)` for `t < 0`.
   - Includes `HasLaw.subgaussianMGF_betaMeasure` and two-sided Chernoff tail inequalities
     `measureReal_abs_sub_mean_ge_le_of_betaMeasure`,
     `measureReal_abs_sub_mean_gt_le_of_betaMeasure`, and their `HasLaw` counterparts.
3. **Variance lower bound and symmetry optimality**:
   - `ProbabilityTheory.variance_le_of_hasSubgaussianMGF`: any random variable on a probability
     space with sub-Gaussian variance proxy `c` satisfies `Var[Y; P] ≤ c`.
   - `ProbabilityTheory.betaSubgaussianProxy_le_of_hasSubgaussianMGF_symm`: for symmetric Beta
     laws `betaMeasure α α` (`α > 0`), `betaSubgaussianProxy α α = (4 * (2 * α + 1))⁻¹` equals
     the variance and is the sharp minimal sub-Gaussian variance proxy.
4. **Concrete positive and negative sharpness witnesses**:
   - `betaMeasure 1 1` (`uniformMeasure 0 1`) is `1 / 12`-sub-Gaussian around `1 / 2` and fails
     sub-Gaussianity for every `c < 1 / 12`; `betaMeasure 1 3` is `1 / 20`-sub-Gaussian around
     `1 / 4` (strictly improving on Hoeffding's `1 / 4` proxy).

## Main declarations

* `ProbabilityTheory.betaSubgaussianProxy`
* `ProbabilityTheory.betaSubgaussianProxy_def`
* `ProbabilityTheory.coe_betaSubgaussianProxy`
* `ProbabilityTheory.coe_betaSubgaussianProxy_of_nonpos`
* `ProbabilityTheory.betaSubgaussianProxy_comm`
* `ProbabilityTheory.betaSubgaussianProxy_pos`
* `ProbabilityTheory.betaSubgaussianProxy_one_one`
* `ProbabilityTheory.hasSubgaussianMGF_betaMeasure`
* `ProbabilityTheory.hasSubgaussianMGF_betaMeasure_symm`
* `ProbabilityTheory.cgf_sub_mean_betaMeasure_le`
* `ProbabilityTheory.HasLaw.subgaussianMGF_betaMeasure`
* `ProbabilityTheory.measureReal_abs_sub_mean_ge_le_of_betaMeasure`
* `ProbabilityTheory.measureReal_abs_sub_mean_gt_le_of_betaMeasure`
* `ProbabilityTheory.measureReal_abs_sub_half_ge_le_of_betaMeasure_symm`
* `ProbabilityTheory.HasLaw.measureReal_abs_sub_mean_ge_le_of_betaMeasure`
* `ProbabilityTheory.HasLaw.measureReal_abs_sub_mean_gt_le_of_betaMeasure`
* `ProbabilityTheory.variance_le_of_hasSubgaussianMGF`
* `ProbabilityTheory.betaSubgaussianProxy_le_of_hasSubgaussianMGF_symm`
* `ProbabilityTheory.not_hasSubgaussianMGF_betaMeasure_symm_of_lt`
* `ProbabilityTheory.hasSubgaussianMGF_betaMeasure_one_one`
* `ProbabilityTheory.hasSubgaussianMGF_uniformMeasure_zero_one`
* `ProbabilityTheory.measureReal_abs_sub_half_ge_le_of_betaMeasure_one_one`
* `ProbabilityTheory.not_hasSubgaussianMGF_betaMeasure_one_one_of_lt`
* `ProbabilityTheory.not_hasSubgaussianMGF_uniformMeasure_zero_one_of_lt`
* `ProbabilityTheory.hasSubgaussianMGF_betaMeasure_one_three`
* `ProbabilityTheory.exists_betaMeasure_subgaussian_sharpness_witness`

## References

* Tyler Chen, Thomas Trogdon, Shashanka Ubaru, *Analysis of stochastic Lanczos quadrature for
  spectrum approximation*, arXiv:2105.06595 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Optimal sub-Gaussian variance proxy for Beta distributions -/

section Proxy

/-- Optimal sub-Gaussian variance proxy `(4 * (α + β + 1))⁻¹` (clamped at `0` when
`α + β + 1 ≤ 0`) for the Beta distribution `betaMeasure α β`. -/
def betaSubgaussianProxy (α β : ℝ) : ℝ≥0 :=
  ⟨max 0 (4 * (α + β + 1))⁻¹, le_max_left _ _⟩

/-- Definitional unfolding of `betaSubgaussianProxy`. -/
theorem betaSubgaussianProxy_def (α β : ℝ) :
    betaSubgaussianProxy α β = ⟨max 0 (4 * (α + β + 1))⁻¹, le_max_left _ _⟩ :=
  rfl

/-- Real coercion of `betaSubgaussianProxy α β` whenever `0 ≤ α + β + 1`. -/
@[simp, grind =]
theorem coe_betaSubgaussianProxy {α β : ℝ} (h : 0 ≤ α + β + 1) :
    (betaSubgaussianProxy α β : ℝ) = (4 * (α + β + 1))⁻¹ :=
  max_eq_right (inv_nonneg.mpr (by linarith))

/-- Real coercion of `betaSubgaussianProxy α β` vanishes when `α + β + 1 ≤ 0`. -/
theorem coe_betaSubgaussianProxy_of_nonpos {α β : ℝ} (h : α + β + 1 ≤ 0) :
    (betaSubgaussianProxy α β : ℝ) = 0 :=
  max_eq_left (inv_nonpos.mpr (by linarith))

/-- Symmetry of `betaSubgaussianProxy` in the two shape parameters. -/
theorem betaSubgaussianProxy_comm (α β : ℝ) :
    betaSubgaussianProxy α β = betaSubgaussianProxy β α := by
  ext
  simp [betaSubgaussianProxy_def, add_comm α β]

/-- Strict positivity of `betaSubgaussianProxy α β` whenever `0 < α + β + 1`. -/
theorem betaSubgaussianProxy_pos {α β : ℝ} (h : 0 < α + β + 1) :
    0 < betaSubgaussianProxy α β := by
  rw [← NNReal.coe_pos, coe_betaSubgaussianProxy h.le]
  positivity

/-- Concrete evaluation of `betaSubgaussianProxy` at shape parameters `(1, 1)`. -/
@[simp, grind =]
theorem betaSubgaussianProxy_one_one :
    betaSubgaussianProxy 1 1 = ⟨1 / 12, by norm_num⟩ := by
  ext
  rw [coe_betaSubgaussianProxy (by norm_num)]
  norm_num
  rfl

end Proxy

/-! ### 2. Exponential moments, Kummer's identity, and differential comparison -/

section MarchalArbel

private def betaExpMoment (α β : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ x, x ^ k * Real.exp (t * x) ∂betaMeasure α β

private lemma betaExpMoment_zero_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    betaExpMoment α β 0 0 = 1 := by
  have _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  simp [betaExpMoment]

private lemma betaExpMoment_one_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    betaExpMoment α β 1 0 = α / (α + β) := by
  simp [betaExpMoment, integral_id_betaMeasure hα hβ]

private lemma betaExpMoment_zero_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    0 < betaExpMoment α β 0 t := by
  have _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  have hint : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (betaMeasure α β) := by
    have hmem : t ∈ integrableExpSet id (betaMeasure α β) := by
      simp [integrableExpSet_id_betaMeasure hα hβ]
    simpa [integrableExpSet] using hmem
  simpa [betaExpMoment, mgf] using mgf_pos hint

private lemma hasDerivAt_betaExpMoment {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) (t : ℝ) :
    HasDerivAt (betaExpMoment α β k) (betaExpMoment α β (k + 1) t) t := by
  have ht : t ∈ interior (integrableExpSet id (betaMeasure α β)) := by
    simp [integrableExpSet_id_betaMeasure hα hβ]
  change HasDerivAt (fun s ↦ ∫ x, x ^ k * Real.exp (s * x) ∂betaMeasure α β)
    (∫ x, x ^ (k + 1) * Real.exp (t * x) ∂betaMeasure α β) t
  simpa using hasDerivAt_integral_pow_mul_exp_real ht k

private lemma betaExpMoment_eq_one_div_beta_mul {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (k : ℕ) (t : ℝ) :
    betaExpMoment α β k t =
      (1 / beta α β) *
        ∫ x in (0 : ℝ)..1, (x ^ (α - 1) * (1 - x) ^ (β - 1)) * (x ^ k * Real.exp (t * x)) := by
  rw [betaExpMoment, integral_betaMeasure_eq_one_div_beta_smul hα hβ, smul_eq_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [smul_eq_mul]

private lemma kummer_betaExpMoment {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    t * betaExpMoment α β 2 t + (α + β - t) * betaExpMoment α β 1 t -
      α * betaExpMoment α β 0 t = 0 := by
  let φ : ℝ → ℝ := fun x ↦ x ^ α * (1 - x) ^ β * Real.exp (t * x)
  let φ' : ℝ → ℝ := fun x ↦
    (x ^ (α - 1) * (1 - x) ^ (β - 1)) *
      (α * Real.exp (t * x) - (α + β - t) * (x * Real.exp (t * x)) -
        t * (x ^ 2 * Real.exp (t * x)))
  have hcont : ContinuousOn φ (Icc 0 1) := by
    refine ContinuousOn.mul ?_ (by fun_prop)
    exact (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα.le).mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hβ.le)
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (φ' x) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ α) (α * x ^ (α - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
    have h2 : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ β) (β * (1 - x) ^ (β - 1) * (-1)) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx1.ne')).comp x ((hasDerivAt_id x).const_sub 1)
    have h3 : HasDerivAt (fun y : ℝ ↦ Real.exp (t * y)) (t * Real.exp (t * x)) x :=
      (((hasDerivAt_id x).const_mul t).exp).congr_deriv (by simp only [id_eq]; ring)
    refine ((h1.mul h2).mul h3).congr_deriv ?_
    have hxα : x ^ α = x ^ (α - 1) * x :=
      (div_eq_iff hx0.ne').mp (Real.rpow_sub_one hx0.ne' α).symm
    have hxβ : (1 - x) ^ β = (1 - x) ^ (β - 1) * (1 - x) :=
      (div_eq_iff hx1.ne').mp (Real.rpow_sub_one hx1.ne' β).symm
    simp only [φ', Pi.mul_apply]
    rw [hxα, hxβ]
    ring
  have hbase : IntervalIntegrable (fun x : ℝ ↦ x ^ (α - 1) * (1 - x) ^ (β - 1)) volume 0 1 :=
    intervalIntegrable_rpow_mul_one_sub_rpow hα hβ
  have hint : IntervalIntegrable φ' volume 0 1 :=
    hbase.mul_continuousOn (by fun_prop)
  have hftc : ∫ x in (0 : ℝ)..1, φ' x = φ 1 - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint
  have hbdry : φ 1 - φ 0 = 0 := by
    simp [φ, Real.zero_rpow hα.ne', Real.zero_rpow hβ.ne']
  have hi0 : IntervalIntegrable
      (fun x : ℝ ↦ (x ^ (α - 1) * (1 - x) ^ (β - 1)) * (x ^ 0 * Real.exp (t * x))) volume 0 1 :=
    hbase.mul_continuousOn (by fun_prop)
  have hi1 : IntervalIntegrable
      (fun x : ℝ ↦ (x ^ (α - 1) * (1 - x) ^ (β - 1)) * (x ^ 1 * Real.exp (t * x))) volume 0 1 :=
    hbase.mul_continuousOn (by fun_prop)
  have hi2 : IntervalIntegrable
      (fun x : ℝ ↦ (x ^ (α - 1) * (1 - x) ^ (β - 1)) * (x ^ 2 * Real.exp (t * x))) volume 0 1 :=
    hbase.mul_continuousOn (by fun_prop)
  have hsplit : (∫ x in (0 : ℝ)..1, φ' x) =
      α * (∫ x in (0 : ℝ)..1, (x ^ (α - 1) * (1 - x) ^ (β - 1)) * (x ^ 0 * Real.exp (t * x))) -
      (α + β - t) *
        (∫ x in (0 : ℝ)..1, (x ^ (α - 1) * (1 - x) ^ (β - 1)) * (x ^ 1 * Real.exp (t * x))) -
      t * (∫ x in (0 : ℝ)..1, (x ^ (α - 1) * (1 - x) ^ (β - 1)) * (x ^ 2 * Real.exp (t * x))) := by
    have hfun : φ' = fun x ↦
        (α * ((x ^ (α - 1) * (1 - x) ^ (β - 1)) * (x ^ 0 * Real.exp (t * x))) -
          (α + β - t) * ((x ^ (α - 1) * (1 - x) ^ (β - 1)) * (x ^ 1 * Real.exp (t * x)))) -
        t * ((x ^ (α - 1) * (1 - x) ^ (β - 1)) * (x ^ 2 * Real.exp (t * x))) := by
      ext x
      simp only [φ', pow_zero, one_mul, pow_one]
      ring
    rw [hfun, intervalIntegral.integral_sub ((hi0.const_mul α).sub (hi1.const_mul (α + β - t)))
      (hi2.const_mul t), intervalIntegral.integral_sub (hi0.const_mul α)
      (hi1.const_mul (α + β - t)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hzero : ∫ x in (0 : ℝ)..1, φ' x = 0 := hftc.trans hbdry
  rw [hsplit] at hzero
  have hbpos : beta α β ≠ 0 := (beta_pos hα hβ).ne'
  have hm0 : ∫ x in (0 : ℝ)..1, (x ^ (α - 1) * (1 - x) ^ (β - 1)) * (x ^ 0 * Real.exp (t * x)) =
      beta α β * betaExpMoment α β 0 t := by
    rw [betaExpMoment_eq_one_div_beta_mul hα hβ 0 t, one_div, mul_inv_cancel_left₀ hbpos]
  have hm1 : ∫ x in (0 : ℝ)..1, (x ^ (α - 1) * (1 - x) ^ (β - 1)) * (x ^ 1 * Real.exp (t * x)) =
      beta α β * betaExpMoment α β 1 t := by
    rw [betaExpMoment_eq_one_div_beta_mul hα hβ 1 t, one_div, mul_inv_cancel_left₀ hbpos]
  have hm2 : ∫ x in (0 : ℝ)..1, (x ^ (α - 1) * (1 - x) ^ (β - 1)) * (x ^ 2 * Real.exp (t * x)) =
      beta α β * betaExpMoment α β 2 t := by
    rw [betaExpMoment_eq_one_div_beta_mul hα hβ 2 t, one_div, mul_inv_cancel_left₀ hbpos]
  rw [hm0, hm1, hm2] at hzero
  have hzero' : beta α β * (α * betaExpMoment α β 0 t - (α + β - t) * betaExpMoment α β 1 t -
      t * betaExpMoment α β 2 t) = 0 := by
    linear_combination hzero
  have hzero'' : α * betaExpMoment α β 0 t - (α + β - t) * betaExpMoment α β 1 t -
      t * betaExpMoment α β 2 t = 0 :=
    (mul_eq_zero.mp hzero').resolve_left hbpos
  linarith

private lemma ratio_betaExpMoment_le_of_nonneg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {t : ℝ} (ht : 0 ≤ t) :
    betaExpMoment α β 1 t / betaExpMoment α β 0 t ≤
      α / (α + β) + (4 * (α + β + 1))⁻¹ * t := by
  let S : ℝ := α + β
  let μ : ℝ := α / S
  let σ2 : ℝ := (4 * (S + 1))⁻¹
  let m : ℝ → ℝ := fun s ↦ betaExpMoment α β 1 s / betaExpMoment α β 0 s
  let m' : ℝ → ℝ := fun s ↦
    (betaExpMoment α β 2 s * betaExpMoment α β 0 s -
      betaExpMoment α β 1 s * betaExpMoment α β 1 s) / betaExpMoment α β 0 s ^ 2
  let u : ℝ → ℝ := fun s ↦ μ + σ2 * s
  let w : ℝ → ℝ := fun s ↦ m s - u s
  have hS : 0 < S := add_pos hα hβ
  have hS1 : 0 < 4 * (S + 1) := by positivity
  have hm_deriv : ∀ s : ℝ, HasDerivAt m (m' s) s := fun s ↦
    (hasDerivAt_betaExpMoment hα hβ 1 s).div (hasDerivAt_betaExpMoment hα hβ 0 s)
      (betaExpMoment_zero_pos hα hβ s).ne'
  have hm_cont : Continuous m :=
    continuous_iff_continuousAt.mpr fun s ↦ (hm_deriv s).continuousAt
  have hw_deriv : ∀ s : ℝ, HasDerivAt w (m' s - σ2) s := fun s ↦ by
    have hu : HasDerivAt u σ2 s :=
      (((hasDerivAt_id s).const_mul σ2).const_add μ).congr_deriv (by ring)
    exact (hm_deriv s).sub hu
  have hw_cont : Continuous w :=
    continuous_iff_continuousAt.mpr fun s ↦ (hw_deriv s).continuousAt
  have hode : ∀ s : ℝ,
      s * (m' s - σ2) + (S - s * (1 - m s - u s)) * w s =
        -s * (1 / 2 - μ - σ2 * s) ^ 2 := by
    intro s
    have hk := kummer_betaExpMoment hα hβ s
    have hM0 : betaExpMoment α β 0 s ≠ 0 := (betaExpMoment_zero_pos hα hβ s).ne'
    have hsM2 : s * betaExpMoment α β 2 s =
        α * betaExpMoment α β 0 s - (α + β - s) * betaExpMoment α β 1 s := by
      linarith
    simp only [m', m, w, u, μ, σ2, S]
    have hnum : s * (betaExpMoment α β 2 s * betaExpMoment α β 0 s -
        betaExpMoment α β 1 s * betaExpMoment α β 1 s) =
        (α * betaExpMoment α β 0 s - (α + β - s) * betaExpMoment α β 1 s) *
          betaExpMoment α β 0 s - s * betaExpMoment α β 1 s * betaExpMoment α β 1 s := by
      rw [← hsM2]
      ring
    rw [mul_sub, mul_div_assoc', hnum]
    field_simp [hM0, hS.ne', hS1.ne']
    ring
  let g : ℝ → ℝ := fun s ↦ 1 - m s - u s
  have hg_cont : Continuous g := by
    have hu_cont : Continuous u := by fun_prop
    exact (continuous_const.sub hm_cont).sub hu_cont
  let I : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, g r
  have hI_cont : Continuous I :=
    (intervalIntegral.differentiable_integral_of_continuous hg_cont).continuous
  let H : ℝ → ℝ := fun s ↦ s ^ S * Real.exp (-I s) * w s
  have hH_cont : ContinuousOn H (Ici 0) := by
    have hp : Continuous (fun s : ℝ ↦ s ^ S) :=
      continuous_id.rpow_const fun _ ↦ Or.inr hS.le
    exact ((hp.mul (Real.continuous_exp.comp hI_cont.neg)).mul hw_cont).continuousOn
  have hH_deriv : ∀ s ∈ interior (Ici (0 : ℝ)),
      HasDerivAt H (s ^ (S - 1) * Real.exp (-I s) * (-s * (1 / 2 - μ - σ2 * s) ^ 2)) s := by
    intro s hs
    rw [interior_Ici] at hs
    have hp : HasDerivAt (fun r : ℝ ↦ r ^ S) (S * s ^ (S - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs.ne')
    have hI : HasDerivAt I (g s) s :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 s)
        hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-I r)) (-g s * Real.exp (-I s)) s :=
      (hI.neg.exp).congr_deriv (by simp only [Pi.neg_apply]; ring)
    refine ((hp.mul hexp).mul (hw_deriv s)).congr_deriv ?_
    have hsS : s ^ S = s ^ (S - 1) * s :=
      (div_eq_iff hs.ne').mp (Real.rpow_sub_one hs.ne' S).symm
    have hcalc : ((S * s ^ (S - 1)) * Real.exp (-I s) +
        s ^ S * (-g s * Real.exp (-I s))) * w s + (s ^ S * Real.exp (-I s)) * (m' s - σ2) =
        s ^ (S - 1) * Real.exp (-I s) * (s * (m' s - σ2) + (S - s * g s) * w s) := by
      rw [hsS]
      ring
    simp only [Pi.mul_apply]
    rw [hcalc, hode s]
  have hH_nonpos : ∀ s ∈ interior (Ici (0 : ℝ)),
      s ^ (S - 1) * Real.exp (-I s) * (-s * (1 / 2 - μ - σ2 * s) ^ 2) ≤ 0 := by
    intro s hs
    rw [interior_Ici] at hs
    have h1 : 0 ≤ s ^ (S - 1) * Real.exp (-I s) :=
      mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_nonneg _)
    have h2 : -s * (1 / 2 - μ - σ2 * s) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) (sq_nonneg _)
    exact mul_nonpos_of_nonneg_of_nonpos h1 h2
  have hH_anti : AntitoneOn H (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hH_cont
      (fun s hs ↦ (hH_deriv s hs).hasDerivWithinAt) hH_nonpos
  have hH0 : H 0 = 0 := by
    simp [H, Real.zero_rpow hS.ne']
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [betaExpMoment_zero_zero hα hβ, betaExpMoment_one_zero hα hβ]
  · have hle : H t ≤ H 0 := hH_anti self_mem_Ici ht ht
    rw [hH0] at hle
    have hpref : 0 < t ^ S * Real.exp (-I t) :=
      mul_pos (Real.rpow_pos_of_pos ht_pos S) (Real.exp_pos _)
    have hw_le : w t ≤ 0 :=
      nonpos_of_mul_nonpos_right (by simpa [H, mul_assoc] using hle) hpref
    change m t ≤ u t
    linarith

private lemma mgf_sub_mean_betaMeasure_le_of_nonneg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {t : ℝ} (ht : 0 ≤ t) :
    mgf (fun x ↦ x - α / (α + β)) (betaMeasure α β) t ≤
      Real.exp ((betaSubgaussianProxy α β : ℝ) * t ^ 2 / 2) := by
  let μ : ℝ := α / (α + β)
  let σ2 : ℝ := (4 * (α + β + 1))⁻¹
  let m : ℝ → ℝ := fun s ↦ betaExpMoment α β 1 s / betaExpMoment α β 0 s
  have hm_deriv : ∀ s : ℝ, HasDerivAt m
      ((betaExpMoment α β 2 s * betaExpMoment α β 0 s -
        betaExpMoment α β 1 s * betaExpMoment α β 1 s) / betaExpMoment α β 0 s ^ 2) s := fun s ↦
    (hasDerivAt_betaExpMoment hα hβ 1 s).div (hasDerivAt_betaExpMoment hα hβ 0 s)
      (betaExpMoment_zero_pos hα hβ s).ne'
  have hm_cont : Continuous m :=
    continuous_iff_continuousAt.mpr fun s ↦ (hm_deriv s).continuousAt
  have hm_int : IntervalIntegrable m volume 0 t := hm_cont.intervalIntegrable 0 t
  have hlog_deriv : ∀ s : ℝ, HasDerivAt (fun r ↦ Real.log (betaExpMoment α β 0 r)) (m s) s :=
    fun s ↦ (hasDerivAt_betaExpMoment hα hβ 0 s).log (betaExpMoment_zero_pos hα hβ s).ne'
  have hlog_eq : ∫ s in (0 : ℝ)..t, m s = Real.log (betaExpMoment α β 0 t) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hlog_deriv s) hm_int,
      betaExpMoment_zero_zero hα hβ, Real.log_one, sub_zero]
  have hu_deriv : ∀ s : ℝ, HasDerivAt (fun r ↦ μ * r + σ2 * r ^ 2 / 2) (μ + σ2 * s) s :=
    fun s ↦ (((hasDerivAt_id s).const_mul μ).add
      (((hasDerivAt_pow 2 s).const_mul σ2).div_const 2)).congr_deriv (by ring)
  have hu_int : IntervalIntegrable (fun s ↦ μ + σ2 * s) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have hu_eq : ∫ s in (0 : ℝ)..t, (μ + σ2 * s) = μ * t + σ2 * t ^ 2 / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hu_deriv s) hu_int]
    simp
  have hint_mono : ∫ s in (0 : ℝ)..t, m s ≤ ∫ s in (0 : ℝ)..t, (μ + σ2 * s) :=
    intervalIntegral.integral_mono_on ht hm_int hu_int fun s hs ↦
      ratio_betaExpMoment_le_of_nonneg hα hβ hs.1
  have hlog_le : Real.log (betaExpMoment α β 0 t) ≤ μ * t + σ2 * t ^ 2 / 2 := by
    linarith
  have hM_le : betaExpMoment α β 0 t ≤ Real.exp (μ * t + σ2 * t ^ 2 / 2) := by
    rw [← Real.exp_log (betaExpMoment_zero_pos hα hβ t)]
    exact Real.exp_le_exp.mpr hlog_le
  have hmgf_eq : mgf (fun x ↦ x - μ) (betaMeasure α β) t =
      Real.exp (-(t * μ)) * betaExpMoment α β 0 t := by
    rw [mgf, betaExpMoment, ← integral_const_mul]
    congr 1
    ext x
    rw [pow_zero, one_mul, ← Real.exp_add]
    ring_nf
  rw [hmgf_eq, coe_betaSubgaussianProxy (by linarith)]
  calc
    Real.exp (-(t * μ)) * betaExpMoment α β 0 t
        ≤ Real.exp (-(t * μ)) * Real.exp (μ * t + σ2 * t ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hM_le (Real.exp_nonneg _)
    _ = Real.exp (σ2 * t ^ 2 / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- **Marchal–Arbel optimal sub-Gaussian MGF inequality for Beta distributions**: for all shape
parameters `α > 0` and `β > 0`, the centered Beta variable `x ↦ x - α / (α + β)` under
`betaMeasure α β` has sub-Gaussian moment-generating function with variance proxy
`betaSubgaussianProxy α β`. -/
theorem hasSubgaussianMGF_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    HasSubgaussianMGF (fun x ↦ x - α / (α + β)) (betaSubgaussianProxy α β) (betaMeasure α β) where
  integrable_exp_mul t := by
    have hmem : t ∈ integrableExpSet id (betaMeasure α β) := by
      simp [integrableExpSet_id_betaMeasure hα hβ]
    have hint : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (betaMeasure α β) := by
      simpa [integrableExpSet] using hmem
    refine (hint.const_mul (Real.exp (-(t * (α / (α + β)))))).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← Real.exp_add]
    ring_nf
  mgf_le t := by
    rcases le_total 0 t with ht | ht
    · exact mgf_sub_mean_betaMeasure_le_of_nonneg hα hβ ht
    · have hneg_t : 0 ≤ -t := neg_nonneg.mpr ht
      have hsym := mgf_sub_mean_betaMeasure_le_of_nonneg hβ hα hneg_t
      have hmap : mgf (fun x ↦ x - α / (α + β)) (betaMeasure α β) t =
          mgf (fun y ↦ y - β / (β + α)) (betaMeasure β α) (-t) := by
        rw [← betaMeasure_map_one_sub β α, mgf_map (by fun_prop) (by fun_prop)]
        simp only [mgf, Function.comp_def]
        congr 1
        ext y
        have hab : α + β ≠ 0 := (add_pos hα hβ).ne'
        have hid : t * (1 - y - α / (α + β)) = -t * (y - β / (β + α)) := by
          field_simp [hab]
          ring
        rw [hid]
      rw [hmap, betaSubgaussianProxy_comm α β]
      simpa [neg_sq] using hsym

/-- Marchal–Arbel sub-Gaussian MGF bound specialized to symmetric Beta laws `betaMeasure α α`
(`α > 0`), centered at `1 / 2`. -/
theorem hasSubgaussianMGF_betaMeasure_symm {α : ℝ} (hα : 0 < α) :
    HasSubgaussianMGF (fun x ↦ x - 1 / 2) (betaSubgaussianProxy α α) (betaMeasure α α) := by
  have h := hasSubgaussianMGF_betaMeasure hα hα
  have hmean : α / (α + α) = 1 / 2 := by
    field_simp [hα.ne']
    ring
  rwa [hmean] at h

/-- Explicit cumulant-generating function bound for a centered Beta variable with shapes
`α, β > 0`. -/
theorem cgf_sub_mean_betaMeasure_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    cgf (fun x ↦ x - α / (α + β)) (betaMeasure α β) t ≤ t ^ 2 / (8 * (α + β + 1)) := by
  have h := (hasSubgaussianMGF_betaMeasure hα hβ).cgf_le t
  rw [coe_betaSubgaussianProxy (by linarith)] at h
  refine h.trans_eq ?_
  have hne : α + β + 1 ≠ 0 := by linarith
  field_simp [hne]
  ring

/-- Any random variable distributed as `betaMeasure α β` (`α, β > 0`) is sub-Gaussian around its
mean `α / (α + β)` with variance proxy `betaSubgaussianProxy α β`. -/
theorem HasLaw.subgaussianMGF_betaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hX : HasLaw X (betaMeasure α β) P) :
    HasSubgaussianMGF (fun ω ↦ X ω - α / (α + β)) (betaSubgaussianProxy α β) P := by
  have h := hasSubgaussianMGF_betaMeasure hα hβ
  rw [← hX.map_eq] at h
  exact h.of_map hX.aemeasurable

/-- Two-sided Chernoff concentration inequality for `betaMeasure α β` (`α, β > 0`) on closed
deviation events `t ≤ |x - α / (α + β)|`. -/
theorem measureReal_abs_sub_mean_ge_le_of_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {t : ℝ} (ht : 0 ≤ t) :
    (betaMeasure α β).real {x | t ≤ |x - α / (α + β)|} ≤
      2 * Real.exp (-2 * (α + β + 1) * t ^ 2) := by
  have h := hasSubgaussianMGF_betaMeasure hα hβ
  have h1 := h.measure_ge_le ht
  have h2 := h.neg.measure_ge_le ht
  have hexp : -t ^ 2 / (2 * (betaSubgaussianProxy α β : ℝ)) = -2 * (α + β + 1) * t ^ 2 := by
    rw [coe_betaSubgaussianProxy (by linarith)]
    field_simp
    ring
  rw [hexp] at h1 h2
  calc
    (betaMeasure α β).real {x | t ≤ |x - α / (α + β)|}
        ≤ (betaMeasure α β).real {x | t ≤ x - α / (α + β)} +
          (betaMeasure α β).real {x | t ≤ -(x - α / (α + β))} :=
      measureReal_le_abs_le_add
    _ ≤ Real.exp (-2 * (α + β + 1) * t ^ 2) + Real.exp (-2 * (α + β + 1) * t ^ 2) :=
      add_le_add h1 h2
    _ = 2 * Real.exp (-2 * (α + β + 1) * t ^ 2) := by ring

/-- Two-sided Chernoff concentration inequality for `betaMeasure α β` (`α, β > 0`) on strict
deviation events `t < |x - α / (α + β)|`. -/
theorem measureReal_abs_sub_mean_gt_le_of_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {t : ℝ} (ht : 0 ≤ t) :
    (betaMeasure α β).real {x | t < |x - α / (α + β)|} ≤
      2 * Real.exp (-2 * (α + β + 1) * t ^ 2) := by
  have _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  exact (measureReal_mono (fun _ hx ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hx)))
    (measure_ne_top _ _)).trans (measureReal_abs_sub_mean_ge_le_of_betaMeasure hα hβ ht)

/-- Two-sided Chernoff tail bound for symmetric Beta laws `betaMeasure α α` (`α > 0`) around
`1 / 2`: `(betaMeasure α α).real {x | t ≤ |x - 1 / 2|} ≤ 2 * exp (-2 * (2 * α + 1) * t ^ 2)`
for `0 ≤ t`. -/
theorem measureReal_abs_sub_half_ge_le_of_betaMeasure_symm {α : ℝ} (hα : 0 < α)
    {t : ℝ} (ht : 0 ≤ t) :
    (betaMeasure α α).real {x | t ≤ |x - 1 / 2|} ≤ 2 * Real.exp (-2 * (2 * α + 1) * t ^ 2) := by
  have h := measureReal_abs_sub_mean_ge_le_of_betaMeasure hα hα ht
  have hmean : α / (α + α) = 1 / 2 := by
    field_simp [hα.ne']
    ring
  rw [hmean] at h
  refine h.trans_eq ?_
  congr 2
  ring

/-- Two-sided Chernoff concentration inequality for any random variable with law `betaMeasure α β`
(`α, β > 0`) on closed deviation events `t ≤ |X ω - α / (α + β)|`. -/
theorem HasLaw.measureReal_abs_sub_mean_ge_le_of_betaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hX : HasLaw X (betaMeasure α β) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |X ω - α / (α + β)|} ≤ 2 * Real.exp (-2 * (α + β + 1) * t ^ 2) := by
  have h := hX.subgaussianMGF_betaMeasure hα hβ
  have h1 := h.measure_ge_le ht
  have h2 := h.neg.measure_ge_le ht
  have hexp : -t ^ 2 / (2 * (betaSubgaussianProxy α β : ℝ)) = -2 * (α + β + 1) * t ^ 2 := by
    rw [coe_betaSubgaussianProxy (by linarith)]
    field_simp
    ring
  rw [hexp] at h1 h2
  calc
    P.real {ω | t ≤ |X ω - α / (α + β)|}
        ≤ P.real {ω | t ≤ X ω - α / (α + β)} + P.real {ω | t ≤ -(X ω - α / (α + β))} :=
      measureReal_le_abs_le_add
    _ ≤ Real.exp (-2 * (α + β + 1) * t ^ 2) + Real.exp (-2 * (α + β + 1) * t ^ 2) :=
      add_le_add h1 h2
    _ = 2 * Real.exp (-2 * (α + β + 1) * t ^ 2) := by ring

/-- Two-sided Chernoff concentration inequality for any random variable with law `betaMeasure α β`
(`α, β > 0`) on strict deviation events `t < |X ω - α / (α + β)|`. -/
theorem HasLaw.measureReal_abs_sub_mean_gt_le_of_betaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hX : HasLaw X (betaMeasure α β) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |X ω - α / (α + β)|} ≤ 2 * Real.exp (-2 * (α + β + 1) * t ^ 2) := by
  have _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  exact (measureReal_mono (fun _ hx ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hx)))
    (measure_ne_top _ _)).trans (hX.measureReal_abs_sub_mean_ge_le_of_betaMeasure hα hβ ht)

end MarchalArbel

/-! ### 3. Variance lower bound and symmetry optimality -/

section Optimality

private lemma integral_eq_zero_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {c : ℝ≥0}
    (hc : HasSubgaussianMGF Y c P) :
    P[Y] = 0 := by
  have hset : integrableExpSet Y P = Set.univ := hc.integrableExpSet_eq_univ
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet Y P) := by simp [hset]
  have hdiff : Differentiable ℝ (cgf Y P) :=
    fun t ↦ (analyticAt_cgf (by simp [hset])).differentiableAt
  have hcont_deriv : ContinuousAt (deriv (cgf Y P)) 0 :=
    (analyticAt_cgf h0).deriv.continuousAt
  have hpos_seq : ∀ n : ℕ, ∃ u ∈ Ioo (0 : ℝ) ((n + 1 : ℝ)⁻¹),
      deriv (cgf Y P) u ≤ (c : ℝ) * ((n + 1 : ℝ)⁻¹) / 2 := by
    intro n
    set t : ℝ := (n + 1 : ℝ)⁻¹
    have ht : 0 < t := by positivity
    obtain ⟨u, hu, huv⟩ := exists_deriv_eq_slope (cgf Y P) ht
      hdiff.continuous.continuousOn (fun x _ ↦ (hdiff x).differentiableWithinAt)
    refine ⟨u, hu, ?_⟩
    rw [huv, cgf_zero, sub_zero, sub_zero]
    have hle := hc.cgf_le t
    calc
      cgf Y P t / t ≤ ((c : ℝ) * t ^ 2 / 2) / t := div_le_div_of_nonneg_right hle ht.le
      _ = (c : ℝ) * t / 2 := by
        field_simp [ht.ne']
  have hneg_seq : ∀ n : ℕ, ∃ v ∈ Ioo (-(n + 1 : ℝ)⁻¹) (0 : ℝ),
      (c : ℝ) * (-(n + 1 : ℝ)⁻¹) / 2 ≤ deriv (cgf Y P) v := by
    intro n
    set s : ℝ := -(n + 1 : ℝ)⁻¹
    have hs : s < 0 := by
      have : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
      linarith
    obtain ⟨v, hv, hvu⟩ := exists_deriv_eq_slope (cgf Y P) hs
      hdiff.continuous.continuousOn (fun x _ ↦ (hdiff x).differentiableWithinAt)
    refine ⟨v, hv, ?_⟩
    rw [hvu, cgf_zero, zero_sub, zero_sub]
    have hle := hc.cgf_le s
    have hns : 0 < -s := neg_pos.mpr hs
    calc
      (c : ℝ) * s / 2 = -((c : ℝ) * s ^ 2 / 2) / (-s) := by
        field_simp [hns.ne']
      _ ≤ -cgf Y P s / (-s) :=
        div_le_div_of_nonneg_right (neg_le_neg hle) hns.le
  choose u hu_mem hu_le using hpos_seq
  choose v hv_mem hv_ge using hneg_seq
  have hinv_tendsto : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hu_tendsto : Tendsto u atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hu_mem n).1.le) (fun n ↦ (hu_mem n).2.le) hinv_tendsto
  have hv_tendsto : Tendsto v atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hinv_tendsto.neg)
      tendsto_const_nhds (fun n ↦ (hv_mem n).1.le) (fun n ↦ (hv_mem n).2.le)
  have hderiv_nonpos : deriv (cgf Y P) 0 ≤ 0 := by
    have hlim_rhs : Tendsto (fun n : ℕ ↦ (c : ℝ) * (n + 1 : ℝ)⁻¹ / 2) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hinv_tendsto).div_const 2
    exact le_of_tendsto_of_tendsto (hcont_deriv.tendsto.comp hu_tendsto) hlim_rhs
      (Eventually.of_forall hu_le)
  have hderiv_nonneg : 0 ≤ deriv (cgf Y P) 0 := by
    have hlim_lhs : Tendsto (fun n : ℕ ↦ (c : ℝ) * (-(n + 1 : ℝ)⁻¹) / 2) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hinv_tendsto.neg).div_const 2
    exact le_of_tendsto_of_tendsto hlim_lhs (hcont_deriv.tendsto.comp hv_tendsto)
      (Eventually.of_forall hv_ge)
  have hderiv0 : deriv (cgf Y P) 0 = 0 := le_antisymm hderiv_nonpos hderiv_nonneg
  rw [deriv_cgf_zero h0, probReal_univ, div_one] at hderiv0
  exact hderiv0

/-- Any random variable on a probability space with sub-Gaussian variance proxy `c` has variance at
most `c`. -/
theorem variance_le_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {c : ℝ≥0} (hc : HasSubgaussianMGF Y c P) :
    Var[Y; P] ≤ c := by
  have hmean : P[Y] = 0 := integral_eq_zero_of_hasSubgaussianMGF hc
  have hset : integrableExpSet Y P = Set.univ := hc.integrableExpSet_eq_univ
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet Y P) := by simp [hset]
  have hseq : ∀ n : ℕ, ∃ u ∈ Ioo (0 : ℝ) ((n + 1 : ℝ)⁻¹),
      iteratedDeriv 2 (cgf Y P) u ≤ c := by
    intro n
    set t : ℝ := (n + 1 : ℝ)⁻¹
    have ht : 0 < t := by positivity
    obtain ⟨u, hu, hcu⟩ := exists_cgf_eq_iteratedDeriv_two_cgf_mul ht hmean (by simp [hset])
    refine ⟨u, hu, ?_⟩
    have hle : iteratedDeriv 2 (cgf Y P) u * (t ^ 2 / 2) ≤ (c : ℝ) * (t ^ 2 / 2) := by
      rw [← mul_div_assoc, ← mul_div_assoc]
      exact hcu ▸ hc.cgf_le t
    have ht2 : 0 < t ^ 2 / 2 := by positivity
    exact le_of_mul_le_mul_right hle ht2
  choose u hu_mem hu_le using hseq
  have hinv_tendsto : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hu_tendsto : Tendsto u atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hu_mem n).1.le) (fun n ↦ (hu_mem n).2.le) hinv_tendsto
  have han : AnalyticOnNhd ℝ (iteratedDeriv 2 (cgf Y P)) (interior (integrableExpSet Y P)) := by
    rw [iteratedDeriv_eq_iterate]
    exact analyticOnNhd_cgf.iterated_deriv 2
  have hcont : ContinuousAt (iteratedDeriv 2 (cgf Y P)) 0 := (han 0 h0).continuousAt
  have hderiv2_le : iteratedDeriv 2 (cgf Y P) 0 ≤ c :=
    le_of_tendsto (hcont.tendsto.comp hu_tendsto) (Eventually.of_forall hu_le)
  have hderiv2_eq : iteratedDeriv 2 (cgf Y P) 0 = Var[Y; P] := by
    rw [iteratedDeriv_two_cgf h0, mgf_zero, div_one, deriv_cgf_zero h0, hmean, zero_div]
    simp only [zero_mul, Real.exp_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero]
    rw [variance_eq_sub (hc.memLp 2), hmean]
    simp
  linarith

/-- **Symmetry optimality of the Marchal–Arbel proxy**: for every symmetric Beta distribution
`betaMeasure α α` (`α > 0`), any valid sub-Gaussian variance proxy `c` for `x ↦ x - 1 / 2`
satisfies `betaSubgaussianProxy α α ≤ c`. -/
theorem betaSubgaussianProxy_le_of_hasSubgaussianMGF_symm {α : ℝ} (hα : 0 < α) {c : ℝ≥0}
    (hc : HasSubgaussianMGF (fun x ↦ x - 1 / 2) c (betaMeasure α α)) :
    betaSubgaussianProxy α α ≤ c := by
  have _ : IsProbabilityMeasure (betaMeasure α α) := isProbabilityMeasureBeta hα hα
  have hvar_le : Var[fun x : ℝ ↦ x - 1 / 2; betaMeasure α α] ≤ c :=
    variance_le_of_hasSubgaussianMGF hc
  have hvar_eq : Var[fun x : ℝ ↦ x - 1 / 2; betaMeasure α α] =
      (betaSubgaussianProxy α α : ℝ) := by
    have hshift : Var[fun x : ℝ ↦ x - 1 / 2; betaMeasure α α] =
        Var[id; betaMeasure α α] := by
      simpa [sub_eq_add_neg] using
        variance_add_const (μ := betaMeasure α α) measurable_id.aestronglyMeasurable
          (-(1 / 2 : ℝ))
    rw [hshift, variance_id_betaMeasure hα hα, coe_betaSubgaussianProxy (by linarith)]
    field_simp [hα.ne']
    ring
  rw [← NNReal.coe_le_coe]
  linarith

/-- For every `α > 0` and every `c < betaSubgaussianProxy α α`, the centered symmetric Beta law
`betaMeasure α α` is not `c`-sub-Gaussian. -/
theorem not_hasSubgaussianMGF_betaMeasure_symm_of_lt {α : ℝ} (hα : 0 < α) {c : ℝ≥0}
    (hc : c < betaSubgaussianProxy α α) :
    ¬ HasSubgaussianMGF (fun x ↦ x - 1 / 2) c (betaMeasure α α) :=
  fun h ↦ not_le_of_gt hc (betaSubgaussianProxy_le_of_hasSubgaussianMGF_symm hα h)

end Optimality

/-! ### 4. Concrete positive and negative sharpness witnesses -/

section Witnesses

/-- Positive witness on `Uniform[0, 1]` (`betaMeasure 1 1`): `x ↦ x - 1 / 2` has sub-Gaussian
MGF with variance proxy `1 / 12`. -/
theorem hasSubgaussianMGF_betaMeasure_one_one :
    HasSubgaussianMGF (fun x ↦ x - 1 / 2) ⟨1 / 12, by norm_num⟩ (betaMeasure 1 1) := by
  have h := hasSubgaussianMGF_betaMeasure zero_lt_one zero_lt_one
  have hmean : (1 : ℝ) / (1 + 1) = 1 / 2 := by norm_num
  simpa [hmean, betaSubgaussianProxy_one_one] using h

/-- Positive witness on `uniformMeasure 0 1`: `x ↦ x - 1 / 2` has sub-Gaussian MGF with variance
proxy `1 / 12`. -/
theorem hasSubgaussianMGF_uniformMeasure_zero_one :
    HasSubgaussianMGF (fun x ↦ x - 1 / 2) ⟨1 / 12, by norm_num⟩ (uniformMeasure 0 1) := by
  rw [← betaMeasure_one_one]
  exact hasSubgaussianMGF_betaMeasure_one_one

/-- Concrete two-sided Chernoff tail bound on `betaMeasure 1 1`:
`(betaMeasure 1 1).real {x | t ≤ |x - 1 / 2|} ≤ 2 * exp (-6 * t ^ 2)` for `0 ≤ t`. -/
theorem measureReal_abs_sub_half_ge_le_of_betaMeasure_one_one {t : ℝ} (ht : 0 ≤ t) :
    (betaMeasure 1 1).real {x | t ≤ |x - 1 / 2|} ≤ 2 * Real.exp (-6 * t ^ 2) := by
  have h := measureReal_abs_sub_mean_ge_le_of_betaMeasure zero_lt_one zero_lt_one ht
  have hmean : (1 : ℝ) / (1 + 1) = 1 / 2 := by norm_num
  rw [hmean] at h
  refine h.trans_eq ?_
  congr 2
  ring

/-- Negative sharpness witness on `betaMeasure 1 1`: no `c < 1 / 12` is a valid sub-Gaussian
variance proxy for `x ↦ x - 1 / 2`. -/
theorem not_hasSubgaussianMGF_betaMeasure_one_one_of_lt {c : ℝ≥0} (hc : (c : ℝ) < 1 / 12) :
    ¬ HasSubgaussianMGF (fun x ↦ x - 1 / 2) c (betaMeasure 1 1) := by
  refine not_hasSubgaussianMGF_betaMeasure_symm_of_lt zero_lt_one ?_
  rw [← NNReal.coe_lt_coe, coe_betaSubgaussianProxy (by norm_num)]
  linarith

/-- Negative sharpness witness on `uniformMeasure 0 1`: no `c < 1 / 12` is a valid sub-Gaussian
variance proxy for `x ↦ x - 1 / 2`. -/
theorem not_hasSubgaussianMGF_uniformMeasure_zero_one_of_lt {c : ℝ≥0} (hc : (c : ℝ) < 1 / 12) :
    ¬ HasSubgaussianMGF (fun x ↦ x - 1 / 2) c (uniformMeasure 0 1) := by
  rw [← betaMeasure_one_one]
  exact not_hasSubgaussianMGF_betaMeasure_one_one_of_lt hc

/-- Asymmetric positive witness on `betaMeasure 1 3`: `x ↦ x - 1 / 4` has sub-Gaussian MGF with
variance proxy `1 / 20`, strictly tighter than Hoeffding's bounded-support proxy `1 / 4`. -/
theorem hasSubgaussianMGF_betaMeasure_one_three :
    HasSubgaussianMGF (fun x ↦ x - 1 / 4) ⟨1 / 20, by norm_num⟩ (betaMeasure 1 3) := by
  have h := hasSubgaussianMGF_betaMeasure zero_lt_one (by norm_num : (0 : ℝ) < 3)
  have hmean : (1 : ℝ) / (1 + 3) = 1 / 4 := by norm_num
  have hproxy : betaSubgaussianProxy 1 3 = ⟨1 / 20, by norm_num⟩ := by
    ext
    rw [coe_betaSubgaussianProxy (by norm_num)]
    norm_num
    rfl
  rw [hmean, hproxy] at h
  exact h

/-- Concrete positive and negative sharpness witness on `ℝ`: `betaMeasure 1 1` (`Uniform[0, 1]`)
is sub-Gaussian around `1 / 2` with variance proxy `1 / 12` and admits no strictly smaller
sub-Gaussian variance proxy. -/
theorem exists_betaMeasure_subgaussian_sharpness_witness :
    ∃ (α β : ℝ) (_ : 0 < α) (_ : 0 < β),
      HasSubgaussianMGF (fun x ↦ x - α / (α + β)) (betaSubgaussianProxy α β)
        (betaMeasure α β) ∧
      ∀ c : ℝ≥0, c < betaSubgaussianProxy α β →
        ¬ HasSubgaussianMGF (fun x ↦ x - α / (α + β)) c (betaMeasure α β) := by
  refine ⟨1, 1, zero_lt_one, zero_lt_one, hasSubgaussianMGF_betaMeasure zero_lt_one zero_lt_one,
    fun c hc ↦ ?_⟩
  have hmean : (1 : ℝ) / (1 + 1) = 1 / 2 := by norm_num
  rw [hmean]
  exact not_hasSubgaussianMGF_betaMeasure_symm_of_lt zero_lt_one hc

end Witnesses

end ProbabilityTheory
