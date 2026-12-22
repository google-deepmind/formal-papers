module

public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.Probability.Moments.SubGaussian.Vector

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Sub-Gaussian Moment-Generating Bounds for Beta and Uniform Sphere Laws

This module develops sharp variance-proxy moment-generating function bounds for Beta distributions
(`ProbabilityTheory.betaMeasure`) and uniform probability laws on Euclidean unit spheres
(`TauCeti.Probability.uniformSphereMeasure`):

1. **Exponentially tilted Beta variance bound (`0 < β ≤ α`, `0 ≤ u`)**: using integration by parts
   on `(0, 1)` and a four-sign reflection decomposition around `1 / 2`, we prove that the variance
   of `id` under `(betaMeasure α β).tilted (u * ·)` is bounded above by the untitled Beta variance
   `Var[id; betaMeasure α β] = α * β / ((α + β) ^ 2 * (α + β + 1))`.
2. **One-sided asymmetric Beta sub-Gaussian MGF bounds**: integrating the second derivative of the
   cumulant-generating function yields the exact variance-proxy MGF bound for `0 < β ≤ α` and
   `0 ≤ t`, together with its reflected counterpart for `0 < α ≤ β` and `t ≤ 0` via
   `x ↦ 1 - x`, `HasLaw` transfers, and one-sided Chernoff tail inequalities.
3. **Symmetric Beta sub-Gaussianity (`α = β = a > 0`)**: combining both one-sided bounds at
   `α = β = a` gives `HasSubgaussianMGF` for `x ↦ x - 1 / 2` under `betaMeasure a a` with exact
   optimal variance proxy `1 / (4 * (2 * a + 1))`, and for `id` under
   `(betaMeasure a a).map (fun x ↦ -1 + 2 * x)` on `[-1, 1]` with optimal proxy `1 / (2 * a + 1)`.
4. **Skewness counterexamples (`α > β > 0`)**: explicit refutations showing that on
   `betaMeasure 2 1` (`mean = 2 / 3`, `Var = 1 / 18`) the centered MGF at `t = -3` strictly exceeds
   `exp (Var * (-3) ^ 2 / 2)` (driven by negative skewness `-1 / 135`), while on `betaMeasure 4 1`
   even the fourth central moment strictly exceeds the Gaussian fourth-order Taylor bound
   `3 * Var ^ 2`.
5. **Uniform sphere sub-Gaussianity (`TauCeti.IsSubgaussianVector`) in arbitrary finite dimension**:
   for every finite-dimensional Borel real inner product space `E`, the canonical inclusion of the
   unit sphere `Metric.sphere (0 : E) 1 → E` is `(1 / dim E)`-sub-Gaussian under
   `uniformSphereMeasure E`, and `1 / dim E` is optimal whenever `Nontrivial E`.

## Main declarations

- `ProbabilityTheory.variance_id_tilted_betaMeasure_le_of_le_of_nonneg`: tilted variance upper
  bound `Var[id; (betaMeasure α β).tilted (u * ·)] ≤ Var[id; betaMeasure α β]` for `0 < β ≤ α` and
  `0 ≤ u`.
- `ProbabilityTheory.mgf_sub_mean_betaMeasure_le_of_le_of_nonneg`,
  `ProbabilityTheory.integral_exp_mul_sub_mean_betaMeasure_le_of_le_of_nonneg`,
  `ProbabilityTheory.mgf_sub_mean_betaMeasure_le_of_le_of_nonpos`,
  `ProbabilityTheory.integral_exp_mul_sub_mean_betaMeasure_le_of_le_of_nonpos`,
  `ProbabilityTheory.HasLaw.mgf_sub_mean_betaMeasure_le_of_le_of_nonneg`,
  `ProbabilityTheory.HasLaw.mgf_sub_mean_betaMeasure_le_of_le_of_nonpos`,
  `ProbabilityTheory.measureReal_sub_mean_ge_betaMeasure_le`,
  `ProbabilityTheory.measureReal_mean_sub_ge_betaMeasure_le`: one-sided variance-proxy MGF and
  Chernoff tail bounds for asymmetric Beta laws.
- `ProbabilityTheory.hasSubgaussianMGF_sub_half_betaMeasure_self`,
  `ProbabilityTheory.hasSubgaussianMGF_centered_betaMeasure_self`,
  `ProbabilityTheory.hasSubgaussianMGF_id_map_centered_betaMeasure`,
  `ProbabilityTheory.HasLaw.hasSubgaussianMGF_sub_half_betaMeasure_self`,
  `ProbabilityTheory.HasLaw.hasSubgaussianMGF_map_centered_betaMeasure`,
  `ProbabilityTheory.le_of_hasSubgaussianMGF_sub_half_betaMeasure_self`,
  `ProbabilityTheory.le_of_hasSubgaussianMGF_id_map_centered_betaMeasure`: two-sided optimal
  sub-Gaussian MGF bounds for symmetric Beta laws on `[0, 1]` and `[-1, 1]`.
- `ProbabilityTheory.integral_sub_mean_pow_three_betaMeasure_two_one`,
  `ProbabilityTheory.integral_sub_mean_pow_four_betaMeasure_two_one`,
  `ProbabilityTheory.mgf_sub_mean_betaMeasure_two_one_neg_three`,
  `ProbabilityTheory.exp_variance_lt_mgf_sub_mean_betaMeasure_two_one`,
  `ProbabilityTheory.not_hasSubgaussianMGF_sub_mean_betaMeasure_two_one`,
  `ProbabilityTheory.variance_sq_div_eight_lt_fourth_central_moment_betaMeasure_four_one`:
  left-tail MGF and fourth-moment counterexamples for skewed Beta laws.
- `ProbabilityTheory.isSubgaussianVector_coe_uniformSphereMeasure`,
  `ProbabilityTheory.hasSubgaussianMGF_inner_uniformSphereMeasure`,
  `ProbabilityTheory.hasSubgaussianMGF_inner_uniformSphereMeasure_mul`,
  `ProbabilityTheory.HasLaw.isSubgaussianVector_uniformSphereMeasure`,
  `ProbabilityTheory.HasLaw.isSubgaussianVector_map_coe_uniformSphereMeasure`,
  `ProbabilityTheory.HasLaw.hasSubgaussianMGF_inner_uniformSphereMeasure`,
  `ProbabilityTheory.isSubgaussianVector_coe_uniformSphereMeasure_euclideanSpace`,
  `ProbabilityTheory.isSubgaussianVector_coe_uniformSphereMeasure_fin`,
  `ProbabilityTheory.HasLaw.isSubgaussianVector_uniformSphereMeasure_fin`,
  `ProbabilityTheory.le_of_isSubgaussianVector_coe_uniformSphereMeasure`: sub-Gaussianity and proxy
  optimality for the uniform law on unit spheres in arbitrary finite dimension.

## References

* Yingru Li, *Probability Tools for Sequential Random Projection*, arXiv:2402.14026 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Metric Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Tilted Moment Recurrences and Tilted Variance of Beta Laws -/

section TiltedBetaVariance

private lemma integral_quartic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (c₄ c₃ c₂ c₁ c₀ : ℝ) :
    ∫ x, (c₄ * x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀) ∂μ =
      c₄ * (∫ x, x ^ 4 ∂μ) + c₃ * (∫ x, x ^ 3 ∂μ) + c₂ * (∫ x, x ^ 2 ∂μ) +
        c₁ * (∫ x, x ∂μ) + c₀ := by
  have hx : Integrable (fun x : ℝ ↦ x) μ := (h 1).congr (ae_of_all _ fun x ↦ pow_one x)
  have ht4 : Integrable (fun x : ℝ ↦ c₄ * x ^ 4) μ := (h 4).const_mul c₄
  have ht3 : Integrable (fun x : ℝ ↦ c₃ * x ^ 3) μ := (h 3).const_mul c₃
  have ht2 : Integrable (fun x : ℝ ↦ c₂ * x ^ 2) μ := (h 2).const_mul c₂
  have ht1 : Integrable (fun x : ℝ ↦ c₁ * x) μ := hx.const_mul c₁
  have ht0 : Integrable (fun _ : ℝ ↦ c₀) μ := integrable_const c₀
  have hs43 : Integrable (fun x : ℝ ↦ c₄ * x ^ 4 + c₃ * x ^ 3) μ := ht4.add ht3
  have hs42 : Integrable (fun x : ℝ ↦ c₄ * x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2) μ := hs43.add ht2
  have hs41 : Integrable (fun x : ℝ ↦ c₄ * x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x) μ :=
    hs42.add ht1
  rw [integral_add hs41 ht0, integral_add hs42 ht1, integral_add hs43 ht2, integral_add ht4 ht3,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul]

private lemma integrable_exp_mul_betaMeasure (α β u : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    Integrable (fun x : ℝ ↦ Real.exp (u * x)) (betaMeasure α β) := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  exact integrable_exp_mul_of_mem_Icc measurable_id.aemeasurable (ae_mem_Icc_betaMeasure α β)

private lemma isProbabilityMeasure_tilted_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (u : ℝ) : IsProbabilityMeasure ((betaMeasure α β).tilted (u * ·)) := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  exact isProbabilityMeasure_tilted (integrable_exp_mul_betaMeasure α β u hα hβ)

private lemma ae_mem_Icc_tilted_betaMeasure (α β u : ℝ) :
    ∀ᵐ x ∂(betaMeasure α β).tilted (u * ·), x ∈ Icc (0 : ℝ) 1 :=
  tilted_absolutelyContinuous (betaMeasure α β) (u * ·) (ae_mem_Icc_betaMeasure α β)

private lemma integrable_continuous_tilted_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (u : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable φ ((betaMeasure α β).tilted (u * ·)) := by
  let _ : IsProbabilityMeasure ((betaMeasure α β).tilted (u * ·)) :=
    isProbabilityMeasure_tilted_betaMeasure hα hβ u
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hφ.continuousOn
  refine Integrable.of_bound hφ.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_Icc_tilted_betaMeasure α β u] with x hx using hC x hx

/-- Normalized Lebesgue density of `(betaMeasure α β).tilted (u * ·)` on `(0, 1)`. -/
private noncomputable def tiltedBetaDensity (α β u x : ℝ) : ℝ :=
  betaPDFReal α β x * Real.exp (u * x) / mgf id (betaMeasure α β) u

private lemma tiltedBetaDensity_nonneg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (u x : ℝ) :
    0 ≤ tiltedBetaDensity α β u x := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  have hZ : 0 < mgf id (betaMeasure α β) u :=
    integral_exp_pos (integrable_exp_mul_betaMeasure α β u hα hβ)
  exact div_nonneg (mul_nonneg (betaPDFReal_nonneg hα hβ x) (Real.exp_pos _).le) hZ.le

private lemma integrable_tiltedBetaDensity_mul {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (u : ℝ)
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable (fun x ↦ tiltedBetaDensity α β u x * φ x) volume := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  have hcont : Continuous (fun x ↦ (Real.exp (u * x) / mgf id (betaMeasure α β) u) * φ x) := by
    fun_prop
  obtain ⟨C, hC⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hcont.continuousOn
  have hβint : Integrable (fun x ↦ (Real.exp (u * x) / mgf id (betaMeasure α β) u) * φ x)
      (betaMeasure α β) := by
    refine Integrable.of_bound hcont.aestronglyMeasurable C ?_
    filter_upwards [ae_mem_Icc_betaMeasure α β] with x hx using hC x hx
  have hvol := (integrable_betaMeasure_iff hα hβ).mp hβint
  refine hvol.congr (ae_of_all _ fun x ↦ ?_)
  simp only [tiltedBetaDensity, smul_eq_mul]
  ring

private lemma integral_tilted_betaMeasure_eq_intervalIntegral {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (u : ℝ) (φ : ℝ → ℝ) :
    ∫ x, φ x ∂(betaMeasure α β).tilted (u * ·) =
      ∫ x in (0 : ℝ)..1, tiltedBetaDensity α β u x * φ x := by
  rw [show (u * ·) = (fun x : ℝ ↦ u * id x) from rfl, integral_tilted_mul_eq_mgf,
    integral_betaMeasure_eq hα hβ]
  have hfun : (fun x ↦ betaPDFReal α β x • ((Real.exp (u * id x) / mgf id (betaMeasure α β) u) •
      φ x)) = (Ioo (0 : ℝ) 1).indicator (fun x ↦ tiltedBetaDensity α β u x * φ x) := by
    ext x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hx]
      simp only [tiltedBetaDensity, smul_eq_mul, id_eq]
      ring
    · have hx' : ¬ (0 < x ∧ x < 1) := hx
      rw [indicator_of_notMem hx, show betaPDFReal α β x = 0 by
        rw [betaPDFReal, ite_eq_right hx']]
      simp
  rw [hfun, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]

/-- Integration-by-parts recurrence for polynomial moments under `(betaMeasure α β).tilted (u * ·)`:
applying FTC on `[0, 1]` to `x ↦ x ^ (α + k) * (1 - x) ^ β * exp (u * x)` yields exact identities
connecting consecutive moments. -/
private lemma integral_tilted_betaMeasure_recurrence {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (u : ℝ) (k : ℕ) :
    ∫ x, ((α + k) * x ^ k * (1 - x) - β * x ^ (k + 1) + u * x ^ (k + 1) * (1 - x))
      ∂(betaMeasure α β).tilted (u * ·) = 0 := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  let p : ℝ := α + k
  have hp : 0 < p := add_pos_of_pos_of_nonneg hα (Nat.cast_nonneg k)
  let h : ℝ → ℝ := fun x ↦ (x ^ p * (1 - x) ^ β) * Real.exp (u * x)
  let P : ℝ → ℝ :=
    fun x ↦ (α + k) * x ^ k * (1 - x) - β * x ^ (k + 1) + u * x ^ (k + 1) * (1 - x)
  let h' : ℝ → ℝ := fun x ↦ (x ^ (α - 1) * (1 - x) ^ (β - 1)) * (Real.exp (u * x) * P x)
  have hcont : ContinuousOn h (Icc 0 1) := by
    refine ((ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hp.le).mul
      (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun _ _ ↦ Or.inr hβ.le)).mul ?_
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt h (h' x) x := fun x hx ↦ by
    have hd1 := TauCeti.hasDerivAt_rpow_mul_one_sub_rpow p β (Or.inl hx.1.ne') (Or.inl hx.2.ne)
    have hd2 : HasDerivAt (fun y : ℝ ↦ Real.exp (u * y)) (Real.exp (u * x) * u) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul u).exp
    refine (hd1.mul hd2).congr_deriv ?_
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hx_pm1 : x ^ (p - 1) = x ^ (α - 1) * x ^ k := by
      rw [show p - 1 = (α - 1) + (k : ℝ) by dsimp [p]; ring, Real.rpow_add hx.1, Real.rpow_natCast]
    have hx_p : x ^ p = x ^ (α - 1) * x ^ (k + 1) := by
      rw [show p = (α - 1) + ((k + 1 : ℕ) : ℝ) by dsimp [p]; push_cast; ring, Real.rpow_add hx.1,
        Real.rpow_natCast]
    have h1x_b : (1 - x) ^ β = (1 - x) ^ (β - 1) * (1 - x) := by
      rw [← Real.rpow_add_one h1x.ne', sub_add_cancel]
    simp only [h', P, hx_pm1, hx_p, h1x_b, p]
    ring
  have hint : IntervalIntegrable h' volume 0 1 :=
    (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hα hβ).mul_continuousOn
      (by fun_prop : Continuous fun x ↦ Real.exp (u * x) * P x).continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint
  have hh0 : h 0 = 0 := by simp [h, Real.zero_rpow hp.ne']
  have hh1 : h 1 = 0 := by simp [h, Real.zero_rpow hβ.ne']
  rw [hh1, hh0, sub_zero] at hftc
  rw [integral_tilted_betaMeasure_eq_intervalIntegral hα hβ u P]
  have hcongr : ∫ x in (0 : ℝ)..1, tiltedBetaDensity α β u x * P x =
      (1 / (beta α β * mgf id (betaMeasure α β) u)) * ∫ x in (0 : ℝ)..1, h' x := by
    rw [← intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    simp only [tiltedBetaDensity, betaPDFReal, ite_eq_left (show 0 < x ∧ x < 1 from hx), h']
    ring
  rw [hcongr, hftc, mul_zero]

/-- Folding an interval integral over `0..1` across the midpoint `1 / 2`. -/
private lemma intervalIntegral_zero_one_eq_half_fold {F : ℝ → ℝ} (hF : Integrable F volume) :
    ∫ w in (0 : ℝ)..1, F w =
      ∫ s in (0 : ℝ)..(1 / 2), (F (1 / 2 + s) + F (1 / 2 - s)) := by
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := 1 / 2) (c := 1) hF.intervalIntegrable hF.intervalIntegrable).symm
  have hleft : ∫ s in (0 : ℝ)..(1 / 2), F (1 / 2 - s) = ∫ w in (0 : ℝ)..(1 / 2), F w := by
    calc ∫ s in (0 : ℝ)..(1 / 2), F (1 / 2 - s)
      _ = ∫ w in (1 / 2 : ℝ) - 1 / 2..(1 / 2 : ℝ) - 0, F w :=
        intervalIntegral.integral_comp_sub_left F (1 / 2)
      _ = ∫ w in (0 : ℝ)..(1 / 2), F w := by norm_num
  have hright : ∫ s in (0 : ℝ)..(1 / 2), F (1 / 2 + s) = ∫ w in (1 / 2 : ℝ)..1, F w := by
    calc ∫ s in (0 : ℝ)..(1 / 2), F (1 / 2 + s)
      _ = ∫ s in (0 : ℝ)..(1 / 2), F (s + 1 / 2) := by simp_rw [add_comm]
      _ = ∫ w in (0 : ℝ) + 1 / 2..(1 / 2 : ℝ) + 1 / 2, F w :=
        intervalIntegral.integral_comp_add_right F (1 / 2)
      _ = ∫ w in (1 / 2 : ℝ)..1, F w := by norm_num
  have hint1 : IntervalIntegrable (fun s ↦ F (1 / 2 + s)) volume 0 (1 / 2) := by
    simpa [add_comm] using (hF.comp_add_right (1 / 2 : ℝ)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun s ↦ F (1 / 2 - s)) volume 0 (1 / 2) :=
    (hF.comp_sub_left (1 / 2 : ℝ)).intervalIntegrable
  rw [hsplit, ← hleft, ← hright, add_comm, intervalIntegral.integral_add hint1 hint2]

private lemma tiltedBetaDensity_cross_le_of_le {α β u s r : ℝ}
    (hβ : 0 < β) (hβα : β ≤ α) (hu : 0 ≤ u)
    (hs : s ∈ Ico (0 : ℝ) (1 / 2)) (hr : r ∈ Ico (0 : ℝ) (1 / 2)) (hrs : r ≤ s) :
    tiltedBetaDensity α β u (1 / 2 - s) * tiltedBetaDensity α β u (1 / 2 + r) ≤
      tiltedBetaDensity α β u (1 / 2 + s) * tiltedBetaDensity α β u (1 / 2 - r) := by
  have hα : 0 < α := hβ.trans_le hβα
  let c : ℝ := 1 / (beta α β * mgf id (betaMeasure α β) u)
  have hsp : 0 < 1 / 2 + s := by linarith [hs.1]
  have hsm : 0 < 1 / 2 - s := by linarith [hs.2]
  have hrp : 0 < 1 / 2 + r := by linarith [hr.1]
  have hrm : 0 < 1 / 2 - r := by linarith [hr.2]
  let A : ℝ := (1 / 2 + s) * (1 / 2 - r)
  let B : ℝ := (1 / 2 - s) * (1 / 2 + r)
  have hA : 0 < A := mul_pos hsp hrm
  have hB : 0 < B := mul_pos hsm hrp
  have hsp_mem : 0 < 1 / 2 + s ∧ 1 / 2 + s < 1 := ⟨hsp, by linarith [hs.2]⟩
  have hsm_mem : 0 < 1 / 2 - s ∧ 1 / 2 - s < 1 := ⟨hsm, by linarith [hs.1]⟩
  have hrp_mem : 0 < 1 / 2 + r ∧ 1 / 2 + r < 1 := ⟨hrp, by linarith [hr.2]⟩
  have hrm_mem : 0 < 1 / 2 - r ∧ 1 / 2 - r < 1 := ⟨hrm, by linarith [hr.1]⟩
  have hfac1 : A ^ (α - 1) * B ^ (β - 1) = (A * B) ^ (β - 1) * A ^ (α - β) := by
    rw [Real.mul_rpow hA.le hB.le, mul_right_comm, ← Real.rpow_add hA]; congr 2; ring
  have hfac2 : B ^ (α - 1) * A ^ (β - 1) = (A * B) ^ (β - 1) * B ^ (α - β) := by
    rw [Real.mul_rpow hA.le hB.le, mul_assoc, ← Real.rpow_add hB, mul_comm]; congr 2; ring
  have hcore : B ^ (α - β) * Real.exp (u * (1 - s + r)) ≤
      A ^ (α - β) * Real.exp (u * (1 + s - r)) :=
    mul_le_mul (Real.rpow_le_rpow hB.le (by dsimp [A, B]; nlinarith) (sub_nonneg.mpr hβα))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hu))
      (Real.exp_pos _).le (Real.rpow_nonneg hA.le _)
  have hmul := mul_le_mul_of_nonneg_left hcore
    (mul_nonneg (sq_nonneg c) (Real.rpow_nonneg (mul_pos hA hB).le (β - 1)))
  have hlhs : tiltedBetaDensity α β u (1 / 2 - s) * tiltedBetaDensity α β u (1 / 2 + r) =
      (c ^ 2 * (A * B) ^ (β - 1)) * (B ^ (α - β) * Real.exp (u * (1 - s + r))) := by
    simp only [tiltedBetaDensity, betaPDFReal, ite_eq_left hsm_mem, ite_eq_left hrp_mem, c]
    rw [show 1 - (1 / 2 - s) = 1 / 2 + s by ring, show 1 - (1 / 2 + r) = 1 / 2 - r by ring]
    have hpowB := (Real.mul_rpow hsm.le hrp.le (z := α - 1)).symm
    have hpowA := (Real.mul_rpow hsp.le hrm.le (z := β - 1)).symm
    have hexpB : Real.exp (u * (1 / 2 - s)) * Real.exp (u * (1 / 2 + r)) =
        Real.exp (u * (1 - s + r)) := by rw [← Real.exp_add]; congr 1; ring
    linear_combination (norm := ring)
      (1 / (beta α β * mgf id (betaMeasure α β) u)) ^ 2 * ((1 / 2 + s) ^ (β - 1) *
        (1 / 2 - r) ^ (β - 1) * Real.exp (u * (1 / 2 - s)) * Real.exp (u * (1 / 2 + r))) * hpowB +
      (1 / (beta α β * mgf id (betaMeasure α β) u)) ^ 2 * B ^ (α - 1) *
        Real.exp (u * (1 / 2 - s)) * Real.exp (u * (1 / 2 + r)) * hpowA +
      (1 / (beta α β * mgf id (betaMeasure α β) u)) ^ 2 * B ^ (α - 1) * A ^ (β - 1) * hexpB +
      (1 / (beta α β * mgf id (betaMeasure α β) u)) ^ 2 * Real.exp (u * (1 - s + r)) * hfac2
  have hrhs : tiltedBetaDensity α β u (1 / 2 + s) * tiltedBetaDensity α β u (1 / 2 - r) =
      (c ^ 2 * (A * B) ^ (β - 1)) * (A ^ (α - β) * Real.exp (u * (1 + s - r))) := by
    simp only [tiltedBetaDensity, betaPDFReal, ite_eq_left hsp_mem, ite_eq_left hrm_mem, c]
    rw [show 1 - (1 / 2 + s) = 1 / 2 - s by ring, show 1 - (1 / 2 - r) = 1 / 2 + r by ring]
    have hpowA := (Real.mul_rpow hsp.le hrm.le (z := α - 1)).symm
    have hpowB := (Real.mul_rpow hsm.le hrp.le (z := β - 1)).symm
    have hexpA : Real.exp (u * (1 / 2 + s)) * Real.exp (u * (1 / 2 - r)) =
        Real.exp (u * (1 + s - r)) := by rw [← Real.exp_add]; congr 1; ring
    linear_combination (norm := ring)
      (1 / (beta α β * mgf id (betaMeasure α β) u)) ^ 2 * ((1 / 2 - s) ^ (β - 1) *
        (1 / 2 + r) ^ (β - 1) * Real.exp (u * (1 / 2 + s)) * Real.exp (u * (1 / 2 - r))) * hpowA +
      (1 / (beta α β * mgf id (betaMeasure α β) u)) ^ 2 * A ^ (α - 1) *
        Real.exp (u * (1 / 2 + s)) * Real.exp (u * (1 / 2 - r)) * hpowB +
      (1 / (beta α β * mgf id (betaMeasure α β) u)) ^ 2 * A ^ (α - 1) * B ^ (β - 1) * hexpA +
      (1 / (beta α β * mgf id (betaMeasure α β) u)) ^ 2 * Real.exp (u * (1 + s - r)) * hfac1
  rwa [hlhs, hrhs]

private lemma tiltedBetaDensity_half_sub_le_half_add {α β u s : ℝ}
    (hβ : 0 < β) (hβα : β ≤ α) (hu : 0 ≤ u) (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) :
    tiltedBetaDensity α β u (1 / 2 - s) ≤ tiltedBetaDensity α β u (1 / 2 + s) := by
  have hα : 0 < α := hβ.trans_le hβα
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  have h0 := tiltedBetaDensity_cross_le_of_le hβ hβα hu ⟨hs.1.le, hs.2⟩
    ⟨le_rfl, by norm_num⟩ hs.1.le
  simp only [add_zero, sub_zero] at h0
  have hpos : 0 < tiltedBetaDensity α β u (1 / 2) :=
    div_pos (mul_pos (betaPDFReal_pos (by norm_num) (by norm_num) hα hβ) (Real.exp_pos _))
      (integral_exp_pos (integrable_exp_mul_betaMeasure α β u hα hβ))
  exact le_of_mul_le_mul_right h0 hpos

private noncomputable def fourSignKernel (α β u s r : ℝ) : ℝ :=
  let φ := fun x z : ℝ ↦ (x - z) ^ 2 * (x + z - 1)
  let g := tiltedBetaDensity α β u
  g (1 / 2 + s) * (g (1 / 2 + r) * φ (1 / 2 + s) (1 / 2 + r) +
      g (1 / 2 - r) * φ (1 / 2 + s) (1 / 2 - r)) +
    g (1 / 2 - s) * (g (1 / 2 + r) * φ (1 / 2 - s) (1 / 2 + r) +
      g (1 / 2 - r) * φ (1 / 2 - s) (1 / 2 - r))

private lemma fourSignKernel_nonneg_of_le {α β u s r : ℝ}
    (hβ : 0 < β) (hβα : β ≤ α) (hu : 0 ≤ u)
    (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) (hr : r ∈ Ioo (0 : ℝ) (1 / 2)) (hrs : r ≤ s) :
    0 ≤ fourSignKernel α β u s r := by
  have hα : 0 < α := hβ.trans_le hβα
  have hgs_le := tiltedBetaDensity_half_sub_le_half_add hβ hβα hu hs
  have hgr_le := tiltedBetaDensity_half_sub_le_half_add hβ hβα hu hr
  have hgs0 := tiltedBetaDensity_nonneg hα hβ u (1 / 2 - s)
  have hgr0 := tiltedBetaDensity_nonneg hα hβ u (1 / 2 - r)
  have hprod : tiltedBetaDensity α β u (1 / 2 - s) * tiltedBetaDensity α β u (1 / 2 - r) ≤
      tiltedBetaDensity α β u (1 / 2 + s) * tiltedBetaDensity α β u (1 / 2 + r) :=
    mul_le_mul hgs_le hgr_le hgr0 (hgs0.trans hgs_le)
  have hcross := tiltedBetaDensity_cross_le_of_le hβ hβα hu ⟨hs.1.le, hs.2⟩ ⟨hr.1.le, hr.2⟩ hrs
  have hform : fourSignKernel α β u s r =
      (s - r) ^ 2 * (s + r) *
        (tiltedBetaDensity α β u (1 / 2 + s) * tiltedBetaDensity α β u (1 / 2 + r) -
          tiltedBetaDensity α β u (1 / 2 - s) * tiltedBetaDensity α β u (1 / 2 - r)) +
      (s + r) ^ 2 * (s - r) *
        (tiltedBetaDensity α β u (1 / 2 + s) * tiltedBetaDensity α β u (1 / 2 - r) -
          tiltedBetaDensity α β u (1 / 2 - s) * tiltedBetaDensity α β u (1 / 2 + r)) := by
    dsimp [fourSignKernel]; ring
  rw [hform]
  refine add_nonneg ?_ ?_
  · exact mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith [hs.1, hr.1])) (sub_nonneg.mpr hprod)
  · exact mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hrs)) (sub_nonneg.mpr hcross)

private lemma fourSignKernel_nonneg {α β u s r : ℝ}
    (hβ : 0 < β) (hβα : β ≤ α) (hu : 0 ≤ u)
    (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) (hr : r ∈ Ioo (0 : ℝ) (1 / 2)) :
    0 ≤ fourSignKernel α β u s r := by
  rcases le_total r s with hrs | hsr
  · exact fourSignKernel_nonneg_of_le hβ hβα hu hs hr hrs
  · have hsymm : fourSignKernel α β u s r = fourSignKernel α β u r s := by
      dsimp [fourSignKernel]; ring
    rw [hsymm]
    exact fourSignKernel_nonneg_of_le hβ hβα hu hr hs hsr

private lemma tilted_beta_covariance_term_nonpos {α β u : ℝ}
    (hβ : 0 < β) (hβα : β ≤ α) (hu : 0 ≤ u) :
    let ν := (betaMeasure α β).tilted (u * ·)
    (∫ x, x ^ 2 ∂ν - ∫ x, x ^ 3 ∂ν) - (∫ x, x ∂ν) * (∫ x, x ∂ν - ∫ x, x ^ 2 ∂ν) ≤ 0 := by
  have hα : 0 < α := hβ.trans_le hβα
  let ν := (betaMeasure α β).tilted (u * ·)
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_tilted_betaMeasure hα hβ u
  let m₁ : ℝ := ∫ x, x ∂ν
  let m₂ : ℝ := ∫ x, x ^ 2 ∂ν
  let m₃ : ℝ := ∫ x, x ^ 3 ∂ν
  have hi (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k) ν :=
    integrable_continuous_tilted_betaMeasure hα hβ u (continuous_pow k)
  let φ : ℝ → ℝ → ℝ := fun x z ↦ (x - z) ^ 2 * (x + z - 1)
  let ψ : ℝ → ℝ := fun x ↦ ∫ z, φ x z ∂ν
  have hψ_poly : ∀ x, ψ x =
      0 * x ^ 4 + 1 * x ^ 3 + (-1 - m₁) * x ^ 2 + (2 * m₁ - m₂) * x + (m₃ - m₂) := by
    intro x
    have hexp : (fun z ↦ φ x z) = fun z ↦
        0 * z ^ 4 + 1 * z ^ 3 + (-1 - x) * z ^ 2 + (2 * x - x ^ 2) * z + (x ^ 3 - x ^ 2) := by
      ext z; dsimp [φ]; ring
    change ∫ z, φ x z ∂ν = _
    rw [hexp, integral_quartic hi]
    dsimp [m₁, m₂, m₃]; ring
  have hψ_cont : Continuous ψ := by
    have : ψ = fun x ↦
        0 * x ^ 4 + 1 * x ^ 3 + (-1 - m₁) * x ^ 2 + (2 * m₁ - m₂) * x + (m₃ - m₂) :=
      funext hψ_poly
    rw [this]; fun_prop
  have houter_alg : ∫ x, ψ x ∂ν = -2 * ((m₂ - m₃) - m₁ * (m₁ - m₂)) := by
    simp_rw [hψ_poly]
    rw [integral_quartic hi]
    dsimp [m₁, m₂, m₃]; ring
  have hinner_fold : ∀ x, ψ x = ∫ r in (0 : ℝ)..(1 / 2),
      (tiltedBetaDensity α β u (1 / 2 + r) * φ x (1 / 2 + r) +
        tiltedBetaDensity α β u (1 / 2 - r) * φ x (1 / 2 - r)) := fun x ↦ by
    have hφc : Continuous (φ x) := by dsimp [φ]; fun_prop
    rw [show ψ x = ∫ z, φ x z ∂ν from rfl,
      integral_tilted_betaMeasure_eq_intervalIntegral hα hβ u (φ x),
      intervalIntegral_zero_one_eq_half_fold (integrable_tiltedBetaDensity_mul hα hβ u hφc)]
  have houter_fold : ∫ x, ψ x ∂ν =
      ∫ s in (0 : ℝ)..(1 / 2), ∫ r in (0 : ℝ)..(1 / 2), fourSignKernel α β u s r := by
    rw [integral_tilted_betaMeasure_eq_intervalIntegral hα hβ u ψ,
      intervalIntegral_zero_one_eq_half_fold (integrable_tiltedBetaDensity_mul hα hβ u hψ_cont)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hint_r (x : ℝ) : IntervalIntegrable (fun r ↦
        tiltedBetaDensity α β u (1 / 2 + r) * φ x (1 / 2 + r) +
          tiltedBetaDensity α β u (1 / 2 - r) * φ x (1 / 2 - r)) volume 0 (1 / 2) := by
      have hφc : Continuous (φ x) := by dsimp [φ]; fun_prop
      have hF := integrable_tiltedBetaDensity_mul hα hβ u hφc
      have h1 : IntervalIntegrable (fun r ↦ tiltedBetaDensity α β u (1 / 2 + r) * φ x (1 / 2 + r))
          volume 0 (1 / 2) := by
        simpa [add_comm] using (hF.comp_add_right (1 / 2 : ℝ)).intervalIntegrable
      have h2 : IntervalIntegrable (fun r ↦ tiltedBetaDensity α β u (1 / 2 - r) * φ x (1 / 2 - r))
          volume 0 (1 / 2) := (hF.comp_sub_left (1 / 2 : ℝ)).intervalIntegrable
      exact h1.add h2
    rw [hinner_fold (1 / 2 + s), hinner_fold (1 / 2 - s),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hint_r (1 / 2 + s)).const_mul _)
        ((hint_r (1 / 2 - s)).const_mul _)]
    rfl
  have houter_nonneg : 0 ≤ ∫ x, ψ x ∂ν := by
    rw [houter_fold, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun r hr ↦ fourSignKernel_nonneg hβ hβα hu hs hr
  change (m₂ - m₃) - m₁ * (m₁ - m₂) ≤ 0
  linarith

/-- **Tilted Beta variance bound**: for `0 < β ≤ α` and `0 ≤ u`, the variance of `id` under the
exponentially tilted law `(betaMeasure α β).tilted (u * ·)` is bounded above by the untitled
Beta variance `Var[id; betaMeasure α β]`. -/
theorem variance_id_tilted_betaMeasure_le_of_le_of_nonneg {α β u : ℝ}
    (hβ : 0 < β) (hβα : β ≤ α) (hu : 0 ≤ u) :
    Var[id; (betaMeasure α β).tilted (u * ·)] ≤ Var[id; betaMeasure α β] := by
  have hα : 0 < α := hβ.trans_le hβα
  have hαβ : 0 < α + β := add_pos hα hβ
  let ν := (betaMeasure α β).tilted (u * ·)
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_tilted_betaMeasure hα hβ u
  have hmem : MemLp id 2 ν :=
    memLp_of_bounded (ae_mem_Icc_tilted_betaMeasure α β u) measurable_id.aestronglyMeasurable 2
  let m₁ : ℝ := ∫ x, x ∂ν
  let m₂ : ℝ := ∫ x, x ^ 2 ∂ν
  let m₃ : ℝ := ∫ x, x ^ 3 ∂ν
  have hi (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k) ν :=
    integrable_continuous_tilted_betaMeasure hα hβ u (continuous_pow k)
  have hrec0 : α * (1 - m₁) - β * m₁ + u * (m₁ - m₂) = 0 := by
    have h0 := integral_tilted_betaMeasure_recurrence hα hβ u 0
    have heq : (fun x : ℝ ↦ (α + (0 : ℕ)) * x ^ 0 * (1 - x) - β * x ^ (0 + 1) +
        u * x ^ (0 + 1) * (1 - x)) =
        fun x ↦ 0 * x ^ 4 + 0 * x ^ 3 + (-u) * x ^ 2 + (u - α - β) * x + α := by
      ext x; simp; ring
    change ∫ x, _ ∂ν = 0 at h0
    rw [heq, integral_quartic hi] at h0
    dsimp [m₁, m₂]
    linarith
  have hrec1 : (α + 1) * (m₁ - m₂) - β * m₂ + u * (m₂ - m₃) = 0 := by
    have h1 := integral_tilted_betaMeasure_recurrence hα hβ u 1
    have heq : (fun x : ℝ ↦ (α + (1 : ℕ)) * x ^ 1 * (1 - x) - β * x ^ (1 + 1) +
        u * x ^ (1 + 1) * (1 - x)) =
        fun x ↦ 0 * x ^ 4 + (-u) * x ^ 3 + (u - α - 1 - β) * x ^ 2 + (α + 1) * x + 0 := by
      ext x; simp; ring
    change ∫ x, _ ∂ν = 0 at h1
    rw [heq, integral_quartic hi] at h1
    dsimp [m₁, m₂, m₃]
    linarith
  have hvar_id : (α + β + 1) * (m₂ - m₁ ^ 2) =
      m₁ * (1 - m₁) + u * ((m₂ - m₃) - m₁ * (m₁ - m₂)) := by
    linear_combination m₁ * hrec0 - hrec1
  have hm12_nonneg : 0 ≤ m₁ - m₂ := by
    have hi1 : Integrable (fun x : ℝ ↦ x) ν :=
      integrable_continuous_tilted_betaMeasure hα hβ u continuous_id
    have hsub : m₁ - m₂ = ∫ x, (x - x ^ 2) ∂ν := (integral_sub hi1 (hi 2)).symm
    rw [hsub]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_mem_Icc_tilted_betaMeasure α β u] with x hx
    change 0 ≤ x - x ^ 2
    nlinarith [hx.1, hx.2]
  have hm1_ge : α / (α + β) ≤ m₁ := by
    rw [div_le_iff₀ hαβ]
    have : 0 ≤ u * (m₁ - m₂) := mul_nonneg hu hm12_nonneg
    linarith
  have hm1_prod_le : m₁ * (1 - m₁) ≤ α * β / (α + β) ^ 2 := by
    let p : ℝ := α / (α + β)
    have hp_prod : p * (1 - p) = α * β / (α + β) ^ 2 := by
      dsimp [p]; field_simp [hαβ.ne']; ring
    have hp_half : 1 / 2 ≤ p := by
      dsimp [p]; rw [div_le_div_iff₀ two_pos hαβ]; linarith
    have hdiff : 0 ≤ p * (1 - p) - m₁ * (1 - m₁) := by
      have : p * (1 - p) - m₁ * (1 - m₁) = (m₁ - p) * (m₁ + p - 1) := by ring
      rw [this]
      exact mul_nonneg (sub_nonneg.mpr hm1_ge) (by linarith)
    linarith
  have hcov_nonpos : (m₂ - m₃) - m₁ * (m₁ - m₂) ≤ 0 :=
    tilted_beta_covariance_term_nonpos hβ hβα hu
  have hu_cov_nonpos : u * ((m₂ - m₃) - m₁ * (m₁ - m₂)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hu hcov_nonpos
  have hvar_eq : Var[id; ν] = m₂ - m₁ ^ 2 := by
    rw [variance_eq_sub hmem]; rfl
  rw [hvar_eq, variance_id_betaMeasure hα hβ]
  rw [le_div_iff₀ (by positivity : 0 < (α + β) ^ 2 * (α + β + 1))]
  have hbound : (α + β + 1) * (m₂ - m₁ ^ 2) ≤ α * β / (α + β) ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hbound (sq_nonneg (α + β))
  calc (m₂ - m₁ ^ 2) * ((α + β) ^ 2 * (α + β + 1))
    _ = (α + β) ^ 2 * ((α + β + 1) * (m₂ - m₁ ^ 2)) := by ring
    _ ≤ (α + β) ^ 2 * (α * β / (α + β) ^ 2) := hmul
    _ = α * β := by field_simp [hαβ.ne']

end TiltedBetaVariance

/-! ### 2. One-Sided Asymmetric Beta Sub-Gaussian MGF and Tail Bounds -/

section AsymmetricBetaSubgaussian

private lemma tilted_mul_sub_const_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (u c : ℝ)
    (hX : Integrable (fun ω ↦ Real.exp (u * X ω)) μ) :
    μ.tilted (fun ω ↦ u * (X ω - c)) = μ.tilted (u * X ·) := by
  let _ : IsProbabilityMeasure (μ.tilted (u * X ·)) := isProbabilityMeasure_tilted hX
  have heq : (fun ω ↦ u * (X ω - c)) = (u * X ·) + fun _ ↦ -u * c := by ext ω; simp; ring
  rw [heq, ← tilted_tilted hX, tilted_const]

/-- **One-sided variance-proxy MGF bound for right-skewed / symmetric Beta laws**: when
`0 < β ≤ α` and `0 ≤ t`, the moment-generating function of the centered Beta variable
`x ↦ x - α / (α + β)` is bounded by `exp (Var[id; betaMeasure α β] * t ^ 2 / 2)`. -/
theorem mgf_sub_mean_betaMeasure_le_of_le_of_nonneg {α β t : ℝ}
    (hβ : 0 < β) (hβα : β ≤ α) (ht : 0 ≤ t) :
    mgf (fun x ↦ x - α / (α + β)) (betaMeasure α β) t ≤
      Real.exp (Var[id; betaMeasure α β] * t ^ 2 / 2) := by
  have hα : 0 < α := hβ.trans_le hβα
  let μ := betaMeasure α β
  let _ : IsProbabilityMeasure μ := isProbabilityMeasureBeta hα hβ
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · let c : ℝ := α / (α + β)
    let X : ℝ → ℝ := fun x ↦ x - c
    have hb : ∀ᵐ x ∂μ, X x ∈ Icc (-c) (1 - c) := by
      filter_upwards [ae_mem_Icc_betaMeasure α β] with x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hi (u : ℝ) : Integrable (fun x ↦ Real.exp (u * X x)) μ :=
      integrable_exp_mul_of_mem_Icc (by fun_prop) hb
    have hs : Icc 0 t ⊆ interior (integrableExpSet X μ) := by simp [hi, integrableExpSet]
    have hmean : μ[X] = 0 := by
      have hid : Integrable id μ :=
        (integrable_pow_betaMeasure hα hβ 1).congr (ae_of_all _ (by simp))
      rw [show X = fun x ↦ id x - c from rfl, integral_sub hid (integrable_const c),
        integral_const, probReal_univ, one_smul]
      simp [μ, c, integral_id_betaMeasure hα hβ]
    obtain ⟨u, hu, hcgf⟩ := exists_cgf_eq_iteratedDeriv_two_cgf_mul ht_pos hmean hs
    rw [← exp_cgf (hi t), Real.exp_le_exp, hcgf]
    have hderiv2 : iteratedDeriv 2 (cgf X μ) u ≤ Var[id; μ] := by
      rw [← variance_tilted_mul (hs (mem_Icc_of_Ioo hu))]
      have htilted : μ.tilted (u * X ·) = μ.tilted (u * ·) :=
        tilted_mul_sub_const_eq u c (integrable_exp_mul_betaMeasure α β u hα hβ)
      let _ : IsProbabilityMeasure (μ.tilted (u * ·)) :=
        isProbabilityMeasure_tilted_betaMeasure hα hβ u
      rw [htilted, show X = fun x ↦ id x - c from rfl,
        variance_sub_const aestronglyMeasurable_id c]
      exact variance_id_tilted_betaMeasure_le_of_le_of_nonneg hβ hβα hu.1.le
    gcongr

/-- Explicit integral form of `mgf_sub_mean_betaMeasure_le_of_le_of_nonneg`. -/
theorem integral_exp_mul_sub_mean_betaMeasure_le_of_le_of_nonneg {α β t : ℝ}
    (hβ : 0 < β) (hβα : β ≤ α) (ht : 0 ≤ t) :
    ∫ x, Real.exp (t * (x - α / (α + β))) ∂betaMeasure α β ≤
      Real.exp (t ^ 2 * (α * β / ((α + β) ^ 2 * (α + β + 1))) / 2) := by
  have h := mgf_sub_mean_betaMeasure_le_of_le_of_nonneg hβ hβα ht
  rwa [mgf, variance_id_betaMeasure (hβ.trans_le hβα) hβ, mul_comm _ (t ^ 2)] at h

/-- **Reflected one-sided variance-proxy MGF bound**: when `0 < α ≤ β` and `t ≤ 0`, the
moment-generating function of `x ↦ x - α / (α + β)` under `betaMeasure α β` is bounded by
`exp (Var[id; betaMeasure α β] * t ^ 2 / 2)`. -/
theorem mgf_sub_mean_betaMeasure_le_of_le_of_nonpos {α β t : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (ht : t ≤ 0) :
    mgf (fun x ↦ x - α / (α + β)) (betaMeasure α β) t ≤
      Real.exp (Var[id; betaMeasure α β] * t ^ 2 / 2) := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hsum : 0 < α + β := add_pos hα hβ
  have hmap : mgf (fun x ↦ x - α / (α + β)) (betaMeasure α β) t =
      mgf (fun y ↦ y - β / (β + α)) (betaMeasure β α) (-t) := by
    rw [mgf, mgf, ← betaMeasure_map_one_sub α β,
      integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    congr 1
    field_simp [hsum.ne', (show β + α ≠ 0 by linarith)]
    ring
  have hvar : Var[id; betaMeasure β α] = Var[id; betaMeasure α β] := by
    rw [variance_id_betaMeasure hβ hα, variance_id_betaMeasure hα hβ]
    ring
  rw [hmap]
  calc mgf (fun y ↦ y - β / (β + α)) (betaMeasure β α) (-t)
    _ ≤ Real.exp (Var[id; betaMeasure β α] * (-t) ^ 2 / 2) :=
      mgf_sub_mean_betaMeasure_le_of_le_of_nonneg hα hαβ (neg_nonneg.mpr ht)
    _ = Real.exp (Var[id; betaMeasure α β] * t ^ 2 / 2) := by rw [hvar, neg_sq]

/-- Explicit integral form of `mgf_sub_mean_betaMeasure_le_of_le_of_nonpos`. -/
theorem integral_exp_mul_sub_mean_betaMeasure_le_of_le_of_nonpos {α β t : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (ht : t ≤ 0) :
    ∫ x, Real.exp (t * (x - α / (α + β))) ∂betaMeasure α β ≤
      Real.exp (t ^ 2 * (α * β / ((α + β) ^ 2 * (α + β + 1))) / 2) := by
  have h := mgf_sub_mean_betaMeasure_le_of_le_of_nonpos hα hαβ ht
  rwa [mgf, variance_id_betaMeasure hα (hα.trans_le hαβ), mul_comm _ (t ^ 2)] at h

/-- `HasLaw` transfer of the one-sided Beta sub-Gaussian MGF bound for `0 < β ≤ α` and `0 ≤ t`. -/
theorem HasLaw.mgf_sub_mean_betaMeasure_le_of_le_of_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} {α β t : ℝ} (hX : HasLaw X (betaMeasure α β) P)
    (hβ : 0 < β) (hβα : β ≤ α) (ht : 0 ≤ t) :
    mgf (fun ω ↦ X ω - α / (α + β)) P t ≤
      Real.exp (Var[id; betaMeasure α β] * t ^ 2 / 2) := by
  have hcomp : mgf (fun ω ↦ X ω - α / (α + β)) P t =
      mgf (fun x ↦ x - α / (α + β)) (betaMeasure α β) t := by
    rw [← hX.map_eq]
    symm
    exact mgf_map hX.aemeasurable (by fun_prop)
  rw [hcomp]
  exact ProbabilityTheory.mgf_sub_mean_betaMeasure_le_of_le_of_nonneg hβ hβα ht

/-- `HasLaw` transfer of the reflected one-sided Beta sub-Gaussian MGF bound for `0 < α ≤ β`
and `t ≤ 0`. -/
theorem HasLaw.mgf_sub_mean_betaMeasure_le_of_le_of_nonpos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} {α β t : ℝ} (hX : HasLaw X (betaMeasure α β) P)
    (hα : 0 < α) (hαβ : α ≤ β) (ht : t ≤ 0) :
    mgf (fun ω ↦ X ω - α / (α + β)) P t ≤
      Real.exp (Var[id; betaMeasure α β] * t ^ 2 / 2) := by
  have hcomp : mgf (fun ω ↦ X ω - α / (α + β)) P t =
      mgf (fun x ↦ x - α / (α + β)) (betaMeasure α β) t := by
    rw [← hX.map_eq]
    symm
    exact mgf_map hX.aemeasurable (by fun_prop)
  rw [hcomp]
  exact ProbabilityTheory.mgf_sub_mean_betaMeasure_le_of_le_of_nonpos hα hαβ ht

/-- Upper-tail Chernoff bound with variance proxy `Var[id; betaMeasure α β]` for `0 < β ≤ α`. -/
theorem measureReal_sub_mean_ge_betaMeasure_le {α β ε : ℝ}
    (hβ : 0 < β) (hβα : β ≤ α) (hε : 0 ≤ ε) :
    (betaMeasure α β).real {x | ε ≤ x - α / (α + β)} ≤
      Real.exp (-ε ^ 2 / (2 * Var[id; betaMeasure α β])) := by
  have hα : 0 < α := hβ.trans_le hβα
  let μ := betaMeasure α β
  let _ : IsProbabilityMeasure μ := isProbabilityMeasureBeta hα hβ
  let v : ℝ := Var[id; μ]
  have hv : 0 < v := by
    dsimp [v, μ]; rw [variance_id_betaMeasure hα hβ]; positivity
  let X : ℝ → ℝ := fun x ↦ x - α / (α + β)
  have hb : ∀ᵐ x ∂μ, X x ∈ Icc (-(α / (α + β))) (1 - α / (α + β)) := by
    filter_upwards [ae_mem_Icc_betaMeasure α β] with x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hint : Integrable (fun x ↦ Real.exp ((ε / v) * X x)) μ :=
    integrable_exp_mul_of_mem_Icc (by fun_prop) hb
  calc μ.real {x | ε ≤ X x}
    _ ≤ Real.exp (-(ε / v) * ε) * mgf X μ (ε / v) :=
      measure_ge_le_exp_mul_mgf ε (div_nonneg hε hv.le) hint
    _ ≤ Real.exp (-(ε / v) * ε) * Real.exp (v * (ε / v) ^ 2 / 2) := by
      gcongr
      exact mgf_sub_mean_betaMeasure_le_of_le_of_nonneg hβ hβα (div_nonneg hε hv.le)
    _ = Real.exp (-ε ^ 2 / (2 * v)) := by
      rw [← Real.exp_add]; congr 1; field_simp [hv.ne']; ring

/-- Lower-tail Chernoff bound with variance proxy `Var[id; betaMeasure α β]` for `0 < α ≤ β`. -/
theorem measureReal_mean_sub_ge_betaMeasure_le {α β ε : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hε : 0 ≤ ε) :
    (betaMeasure α β).real {x | ε ≤ α / (α + β) - x} ≤
      Real.exp (-ε ^ 2 / (2 * Var[id; betaMeasure α β])) := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hsum : 0 < α + β := add_pos hα hβ
  have hvar : Var[id; betaMeasure β α] = Var[id; betaMeasure α β] := by
    rw [variance_id_betaMeasure hβ hα, variance_id_betaMeasure hα hβ]; ring
  have hlaw : HasLaw (fun x ↦ 1 - x) (betaMeasure β α) (betaMeasure α β) :=
    ⟨by fun_prop, betaMeasure_map_one_sub α β⟩
  have hset : {x : ℝ | ε ≤ α / (α + β) - x} = {x : ℝ | ε ≤ (1 - x) - β / (β + α)} := by
    ext x; simp only [mem_ofPred_eq]
    have hmean : α / (α + β) - x = (1 - x) - β / (β + α) := by
      field_simp [hsum.ne', (show β + α ≠ 0 by linarith)]; ring
    rw [hmean]
  have hmeas : MeasurableSet {y : ℝ | ε ≤ y - β / (β + α)} :=
    measurableSet_Ici.preimage (by fun_prop : Measurable fun y : ℝ ↦ y - β / (β + α))
  rw [hset, hlaw.measureReal_eq (p := fun y ↦ ε ≤ y - β / (β + α)) hmeas, ← hvar]
  exact measureReal_sub_mean_ge_betaMeasure_le hα hαβ hε

end AsymmetricBetaSubgaussian

/-! ### 3. Two-Sided Exact Sub-Gaussianity of Symmetric Beta Laws -/

section SymmetricBetaSubgaussian

/-- **Symmetric Beta sub-Gaussian MGF**: for `0 < a`, the centered variable `x ↦ x - 1 / 2` has a
sub-Gaussian moment-generating function under `betaMeasure a a` with exact variance proxy
`1 / (4 * (2 * a + 1))`. -/
theorem hasSubgaussianMGF_sub_half_betaMeasure_self {a : ℝ} (ha : 0 < a) :
    HasSubgaussianMGF (fun x ↦ x - 1 / 2) ⟨1 / (4 * (2 * a + 1)), by positivity⟩
      (betaMeasure a a) where
  integrable_exp_mul t := by
    let _ : IsProbabilityMeasure (betaMeasure a a) := isProbabilityMeasureBeta ha ha
    refine integrable_exp_mul_of_mem_Icc (by fun_prop) (a := -(1 / 2)) (b := 1 / 2) ?_
    filter_upwards [ae_mem_Icc_betaMeasure a a] with x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  mgf_le t := by
    have hmean : a / (a + a) = 1 / 2 := by field_simp [ha.ne']; ring
    have hvar : Var[id; betaMeasure a a] = 1 / (4 * (2 * a + 1)) := by
      rw [variance_id_betaMeasure ha ha]
      field_simp [ha.ne']; ring
    rw [← hmean]
    rcases le_total 0 t with ht | ht
    · exact (mgf_sub_mean_betaMeasure_le_of_le_of_nonneg ha le_rfl ht).trans_eq (by rw [hvar]; rfl)
    · exact (mgf_sub_mean_betaMeasure_le_of_le_of_nonpos ha le_rfl ht).trans_eq (by rw [hvar]; rfl)

/-- Under `betaMeasure a a` (`0 < a`), the rescaled variable `x ↦ -1 + 2 * x` on `[-1, 1]` has a
sub-Gaussian MGF with variance proxy `1 / (2 * a + 1)`. -/
theorem hasSubgaussianMGF_centered_betaMeasure_self {a : ℝ} (ha : 0 < a) :
    HasSubgaussianMGF (fun x ↦ -1 + 2 * x) ⟨1 / (2 * a + 1), by positivity⟩
      (betaMeasure a a) := by
  refine (((hasSubgaussianMGF_sub_half_betaMeasure_self ha).const_mul 2).mono ?_).congr
    (ae_of_all _ fun x ↦ by ring)
  change (2 : ℝ) ^ 2 * (1 / (4 * (2 * a + 1))) ≤ 1 / (2 * a + 1)
  exact le_of_eq (by field_simp [show (2 * a + 1) ≠ 0 by positivity]; ring)

/-- **Centered `[-1, 1]` symmetric Beta sub-Gaussian MGF**: for `0 < a`, the pushforward measure
`(betaMeasure a a).map (fun x ↦ -1 + 2 * x)` is `(1 / (2 * a + 1))`-sub-Gaussian. -/
theorem hasSubgaussianMGF_id_map_centered_betaMeasure {a : ℝ} (ha : 0 < a) :
    HasSubgaussianMGF id ⟨1 / (2 * a + 1), by positivity⟩
      ((betaMeasure a a).map (fun x ↦ -1 + 2 * x)) :=
  (HasSubgaussianMGF.id_map_iff (by fun_prop)).mpr (hasSubgaussianMGF_centered_betaMeasure_self ha)

/-- `HasLaw` transfer of `hasSubgaussianMGF_sub_half_betaMeasure_self`. -/
theorem HasLaw.hasSubgaussianMGF_sub_half_betaMeasure_self {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} {a : ℝ} (hX : HasLaw X (betaMeasure a a) P) (ha : 0 < a) :
    HasSubgaussianMGF (fun ω ↦ X ω - 1 / 2) ⟨1 / (4 * (2 * a + 1)), by positivity⟩ P := by
  refine HasSubgaussianMGF.of_map hX.aemeasurable (X := fun x ↦ x - 1 / 2) ?_
  rw [hX.map_eq]
  exact ProbabilityTheory.hasSubgaussianMGF_sub_half_betaMeasure_self ha

/-- `HasLaw` transfer of `hasSubgaussianMGF_id_map_centered_betaMeasure`. -/
theorem HasLaw.hasSubgaussianMGF_map_centered_betaMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Z : Ω → ℝ} {a : ℝ}
    (hZ : HasLaw Z ((betaMeasure a a).map (fun x ↦ -1 + 2 * x)) P) (ha : 0 < a) :
    HasSubgaussianMGF Z ⟨1 / (2 * a + 1), by positivity⟩ P := by
  refine (HasSubgaussianMGF.id_map_iff hZ.aemeasurable).mp ?_
  rw [hZ.map_eq]
  exact hasSubgaussianMGF_id_map_centered_betaMeasure ha

private lemma hasSubgaussianMGF_variance_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c μ) :
    Var[X; μ] ≤ (c : ℝ) := by
  rw [variance_eq_integral hX.aemeasurable, hX.integral_eq_zero]
  simpa using hX.integral_sq_le

/-- Optimality of the variance proxy `1 / (4 * (2 * a + 1))` for `x ↦ x - 1 / 2` under
`betaMeasure a a`. -/
theorem le_of_hasSubgaussianMGF_sub_half_betaMeasure_self {a : ℝ} (ha : 0 < a) {c : ℝ≥0}
    (hc : HasSubgaussianMGF (fun x ↦ x - 1 / 2) c (betaMeasure a a)) :
    1 / (4 * (2 * a + 1)) ≤ (c : ℝ) := by
  let _ : IsProbabilityMeasure (betaMeasure a a) := isProbabilityMeasureBeta ha ha
  have hv := hasSubgaussianMGF_variance_le hc
  have hvar : Var[fun x ↦ x - 1 / 2; betaMeasure a a] = 1 / (4 * (2 * a + 1)) := by
    rw [show (fun x : ℝ ↦ x - 1 / 2) = fun x ↦ id x - 1 / 2 from rfl,
      variance_sub_const aestronglyMeasurable_id, variance_id_betaMeasure ha ha]
    field_simp [ha.ne']; ring
  rwa [hvar] at hv

/-- Optimality of the variance proxy `1 / (2 * a + 1)` for `id` under
`(betaMeasure a a).map (fun x ↦ -1 + 2 * x)`. -/
theorem le_of_hasSubgaussianMGF_id_map_centered_betaMeasure {a : ℝ} (ha : 0 < a) {c : ℝ≥0}
    (hc : HasSubgaussianMGF id c ((betaMeasure a a).map (fun x ↦ -1 + 2 * x))) :
    1 / (2 * a + 1) ≤ (c : ℝ) := by
  have hc' : HasSubgaussianMGF (fun x ↦ -1 + 2 * x) c (betaMeasure a a) :=
    (HasSubgaussianMGF.id_map_iff (by fun_prop)).mp hc
  have hsub : HasSubgaussianMGF (fun x ↦ x - 1 / 2)
      (NNReal.mk ((1 / 2 : ℝ) ^ 2) (sq_nonneg _) * c) (betaMeasure a a) :=
    (hc'.const_mul (1 / 2)).congr (ae_of_all _ fun x ↦ by ring)
  have hle := le_of_hasSubgaussianMGF_sub_half_betaMeasure_self ha hsub
  change 1 / (4 * (2 * a + 1)) ≤ (1 / 2 : ℝ) ^ 2 * (c : ℝ) at hle
  have h4 : 1 / (4 * (2 * a + 1)) = (1 / 4) * (1 / (2 * a + 1)) := by
    field_simp [show (2 * a + 1) ≠ 0 by positivity]
  rw [h4, show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num] at hle
  linarith

end SymmetricBetaSubgaussian

/-! ### 4. Skewness Counterexamples Refuting Two-Sided Variance-Proxy Sub-Gaussianity -/

section SkewnessCounterexamples

private lemma integral_pow_betaMeasure_one_right {α : ℝ} (hα : 0 < α) (n : ℕ) :
    ∫ x, x ^ n ∂betaMeasure α 1 = α / ((n : ℝ) + α) := by
  induction n with
  | zero =>
    let _ : IsProbabilityMeasure (betaMeasure α 1) := isProbabilityMeasureBeta hα one_pos
    simp [hα.ne']
  | succ k ih =>
    rw [integral_pow_betaMeasure_eq_prod hα one_pos (k + 1), Finset.prod_range_succ,
      ← integral_pow_betaMeasure_eq_prod hα one_pos k, ih]
    have hk1 : ((k : ℝ) + α) ≠ 0 := by positivity
    have hk2 : (α + 1 + k) ≠ 0 := by positivity
    push_cast
    field_simp [hk1, hk2]
    ring

/-- The third central moment of `betaMeasure 2 1` is strictly negative (`-1 / 135`), witnessing
left skewness (`α = 2 > 1 = β`). -/
theorem integral_sub_mean_pow_three_betaMeasure_two_one :
    ∫ x, (x - (betaMeasure 2 1)[id]) ^ 3 ∂betaMeasure 2 1 = -1 / 135 := by
  let μ := betaMeasure 2 1
  let _ : IsProbabilityMeasure μ := isProbabilityMeasureBeta two_pos one_pos
  have hm : μ[id] = 2 / 3 := by
    change ∫ x, x ∂betaMeasure 2 1 = 2 / 3; rw [integral_id_betaMeasure two_pos one_pos]; norm_num
  have hi (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k) μ := integrable_pow_betaMeasure two_pos one_pos k
  have hexp : (fun x : ℝ ↦ (x - 2 / 3) ^ 3) =
      fun x ↦ 0 * x ^ 4 + 1 * x ^ 3 + (-2) * x ^ 2 + (4 / 3) * x + (-8 / 27) := by ext x; ring
  change ∫ x, (x - μ[id]) ^ 3 ∂μ = -1 / 135
  rw [hm]; simp_rw [hexp]; rw [integral_quartic hi]
  have hp1 := integral_pow_betaMeasure_one_right two_pos 1; simp only [pow_one] at hp1
  change 0 * (∫ x, x ^ 4 ∂betaMeasure 2 1) + 1 * (∫ x, x ^ 3 ∂betaMeasure 2 1) +
    (-2) * (∫ x, x ^ 2 ∂betaMeasure 2 1) + 4 / 3 * (∫ x, x ∂betaMeasure 2 1) + (-8 / 27) = -1 / 135
  rw [integral_pow_betaMeasure_one_right two_pos 4, integral_pow_betaMeasure_one_right two_pos 3,
    integral_pow_betaMeasure_one_right two_pos 2, hp1]
  norm_num

/-- Exact fourth central moment of `betaMeasure 2 1` (`1 / 135`). -/
theorem integral_sub_mean_pow_four_betaMeasure_two_one :
    ∫ x, (x - (betaMeasure 2 1)[id]) ^ 4 ∂betaMeasure 2 1 = 1 / 135 := by
  let μ := betaMeasure 2 1
  let _ : IsProbabilityMeasure μ := isProbabilityMeasureBeta two_pos one_pos
  have hm : μ[id] = 2 / 3 := by
    change ∫ x, x ∂betaMeasure 2 1 = 2 / 3; rw [integral_id_betaMeasure two_pos one_pos]; norm_num
  have hi (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k) μ := integrable_pow_betaMeasure two_pos one_pos k
  have hexp : (fun x : ℝ ↦ (x - 2 / 3) ^ 4) =
      fun x ↦ 1 * x ^ 4 + (-8 / 3) * x ^ 3 + (8 / 3) * x ^ 2 + (-32 / 27) * x + 16 / 81 := by
    ext x; ring
  change ∫ x, (x - μ[id]) ^ 4 ∂μ = 1 / 135
  rw [hm]; simp_rw [hexp]; rw [integral_quartic hi]
  have hp1 := integral_pow_betaMeasure_one_right two_pos 1; simp only [pow_one] at hp1
  change 1 * (∫ x, x ^ 4 ∂betaMeasure 2 1) + (-8 / 3) * (∫ x, x ^ 3 ∂betaMeasure 2 1) +
    8 / 3 * (∫ x, x ^ 2 ∂betaMeasure 2 1) + (-32 / 27) * (∫ x, x ∂betaMeasure 2 1) + 16 / 81 =
    1 / 135
  rw [integral_pow_betaMeasure_one_right two_pos 4, integral_pow_betaMeasure_one_right two_pos 3,
    integral_pow_betaMeasure_one_right two_pos 2, hp1]
  norm_num

/-- Exact value of the centered moment-generating function of `betaMeasure 2 1` at `t = -3`. -/
theorem mgf_sub_mean_betaMeasure_two_one_neg_three :
    mgf (fun x ↦ x - (betaMeasure 2 1)[id]) (betaMeasure 2 1) (-3) =
      (2 / 9) * (Real.exp 2 - 4 * Real.exp (-1)) := by
  have hm : (betaMeasure 2 1)[id] = 2 / 3 := by
    change ∫ x, x ∂betaMeasure 2 1 = 2 / 3
    rw [integral_id_betaMeasure two_pos one_pos]; norm_num
  rw [mgf, hm, integral_betaMeasure_eq_one_div_beta_smul two_pos one_pos]
  have hbeta : beta 2 1 = 1 / 2 := beta_one_right zero_le_two
  rw [hbeta]
  simp_rw [smul_eq_mul]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hcongr : ∫ x in (0 : ℝ)..1,
      (x ^ ((2 : ℝ) - 1) * (1 - x) ^ ((1 : ℝ) - 1)) * Real.exp (-3 * (x - 2 / 3)) =
      ∫ x in (0 : ℝ)..1, x * Real.exp (2 - 3 * x) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x _ ↦ ?_)
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, sub_self, Real.rpow_zero, mul_one]
    congr 1; congr 1; ring
  rw [hcongr]
  let F : ℝ → ℝ := fun x ↦ -((3 * x + 1) / 9) * Real.exp (2 - 3 * x)
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F (x * Real.exp (2 - 3 * x)) x := fun x _ ↦ by
    have hd1 : HasDerivAt (fun y : ℝ ↦ -((3 * y + 1) / 9)) (-1 / 3) x :=
      ((((hasDerivAt_id x).const_mul 3).add_const 1).div_const 9).fun_neg.congr_deriv (by ring)
    have hd2 : HasDerivAt (fun y : ℝ ↦ Real.exp (2 - 3 * y)) (Real.exp (2 - 3 * x) * (-3)) x :=
      (((hasDerivAt_const x (2 : ℝ)).fun_sub ((hasDerivAt_id x).const_mul 3)).exp).congr_deriv
        (by dsimp only [id_eq]; ring)
    exact (hd1.mul hd2).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun x ↦ x * Real.exp (2 - 3 * x)) volume 0 1 :=
    (by fun_prop : Continuous fun x ↦ x * Real.exp (2 - 3 * x)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  norm_num
  ring

/-- **Left-tail MGF counterexample for `Beta(2, 1)`**: at `t = -3 < 0`, the centered MGF of
`betaMeasure 2 1` strictly exceeds `exp (Var[id; betaMeasure 2 1] * (-3) ^ 2 / 2)`, proving that
the one-sided bound of `mgf_sub_mean_betaMeasure_le_of_le_of_nonneg` cannot extend to `t < 0` when
`α > β > 0`. -/
theorem exp_variance_lt_mgf_sub_mean_betaMeasure_two_one :
    Real.exp (Var[id; betaMeasure 2 1] * (-3) ^ 2 / 2) <
      mgf (fun x ↦ x - (betaMeasure 2 1)[id]) (betaMeasure 2 1) (-3) := by
  have hvar : Var[id; betaMeasure 2 1] = 1 / 18 := by
    rw [variance_id_betaMeasure two_pos one_pos]; norm_num
  rw [hvar, show (1 / 18 : ℝ) * (-3) ^ 2 / 2 = 1 / 4 by norm_num,
    mgf_sub_mean_betaMeasure_two_one_neg_three]
  have hexp2 : (109 / 15 : ℝ) ≤ Real.exp 2 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    exact h
  have hexp1 : (65 / 24 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg zero_le_one 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    exact h
  have hexp_neg1 : Real.exp (-1) ≤ 24 / 65 := by
    rw [Real.exp_neg]
    calc (Real.exp 1)⁻¹ ≤ (65 / 24 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp1
      _ = 24 / 65 := by norm_num
  have hexp_quarter : Real.exp (1 / 4) ≤ 10519 / 8192 := by
    have h := Real.exp_bound' (x := 1 / 4) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    exact h
  linarith

/-- The centered `Beta(2, 1)` variable does not have a variance-proxy (`1 / 18`) sub-Gaussian MGF
on all of `ℝ`. -/
theorem not_hasSubgaussianMGF_sub_mean_betaMeasure_two_one :
    ¬ HasSubgaussianMGF (fun x ↦ x - (betaMeasure 2 1)[id]) ⟨1 / 18, by norm_num⟩
      (betaMeasure 2 1) := by
  intro h
  have hle : mgf (fun x ↦ x - (betaMeasure 2 1)[id]) (betaMeasure 2 1) (-3) ≤
      Real.exp ((1 / 18 : ℝ) * (-3) ^ 2 / 2) := h.mgf_le (-3)
  have hvar : Var[id; betaMeasure 2 1] = 1 / 18 := by
    rw [variance_id_betaMeasure two_pos one_pos]; norm_num
  have hlt := exp_variance_lt_mgf_sub_mean_betaMeasure_two_one
  rw [hvar] at hlt
  linarith

/-- **Fourth-central-moment excess kurtosis witness for `Beta(4, 1)`**: on `betaMeasure 4 1`
(`mean = 4 / 5`, `Var = 2 / 75`), the normalized fourth central moment
`(∫ x, (x - mean) ^ 4) / 24 = 23 / 210000` strictly exceeds the Gaussian fourth-order Taylor
coefficient `Var ^ 2 / 8 = 1 / 11250`. -/
theorem variance_sq_div_eight_lt_fourth_central_moment_betaMeasure_four_one :
    Var[id; betaMeasure 4 1] ^ 2 / 8 <
      (∫ x, (x - (betaMeasure 4 1)[id]) ^ 4 ∂betaMeasure 4 1) / 24 := by
  let μ := betaMeasure 4 1
  let _ : IsProbabilityMeasure μ := isProbabilityMeasureBeta (by norm_num) one_pos
  have hvar : Var[id; betaMeasure 4 1] = 2 / 75 := by
    rw [variance_id_betaMeasure (by norm_num) one_pos]; norm_num
  have hm : μ[id] = 4 / 5 := by
    change ∫ x, x ∂betaMeasure 4 1 = 4 / 5
    rw [integral_id_betaMeasure (by norm_num) one_pos]; norm_num
  have hi (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k) μ :=
    integrable_pow_betaMeasure (by norm_num) one_pos k
  have hexp : (fun x : ℝ ↦ (x - 4 / 5) ^ 4) =
      fun x ↦ 1 * x ^ 4 + (-16 / 5) * x ^ 3 + (96 / 25) * x ^ 2 + (-256 / 125) * x +
        256 / 625 := by
    ext x; ring
  have hfourth : ∫ x, (x - μ[id]) ^ 4 ∂μ = 23 / 8750 := by
    have h4 : (0 : ℝ) < 4 := by norm_num
    rw [hm]; simp_rw [hexp]; rw [integral_quartic hi]
    have hp1 := integral_pow_betaMeasure_one_right h4 1; simp only [pow_one] at hp1
    change 1 * (∫ x, x ^ 4 ∂betaMeasure 4 1) + (-16 / 5) * (∫ x, x ^ 3 ∂betaMeasure 4 1) +
      96 / 25 * (∫ x, x ^ 2 ∂betaMeasure 4 1) + (-256 / 125) * (∫ x, x ∂betaMeasure 4 1) +
      256 / 625 = 23 / 8750
    rw [integral_pow_betaMeasure_one_right h4 4, integral_pow_betaMeasure_one_right h4 3,
      integral_pow_betaMeasure_one_right h4 2, hp1]
    norm_num
  rw [hvar]
  change (2 / 75 : ℝ) ^ 2 / 8 < (∫ x, (x - μ[id]) ^ 4 ∂μ) / 24
  rw [hfourth]
  norm_num

end SkewnessCounterexamples

/-! ### 5. Sub-Gaussianity of the Uniform Law on the Unit Sphere -/

section UniformSphereSubgaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Optimal sub-Gaussianity of the uniform sphere law**: on any finite-dimensional Borel real
inner product space `E`, the canonical embedding `Metric.sphere (0 : E) 1 → E` is a
`(1 / Module.finrank ℝ E)`-sub-Gaussian random vector under `uniformSphereMeasure E` (with
`1 / 0 = 0` on the empty-sphere zero measure when `Module.finrank ℝ E = 0`). -/
theorem isSubgaussianVector_coe_uniformSphereMeasure :
    TauCeti.IsSubgaussianVector ((↑) : Metric.sphere (0 : E) 1 → E)
      ⟨1 / (Module.finrank ℝ E : ℝ), by positivity⟩ (uniformSphereMeasure E) := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hd0 | hd_pos
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd0
    have hzero : uniformSphereMeasure E = 0 := Subsingleton.elim _ _
    rw [hzero]
    exact TauCeti.isSubgaussianVector_zero_measure
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_pos) with hd1 | hd2
    · have hd1' : Module.finrank ℝ E = 1 := hd1.symm
      have : Nontrivial E := Module.nontrivial_of_finrank_pos hd_pos
      obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
      let e : Metric.sphere (0 : E) 1 := ⟨‖v₀‖⁻¹ • v₀, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]⟩
      refine TauCeti.isSubgaussianVector_def.mpr fun u ↦ ⟨fun t ↦ ?_, fun t ↦ ?_⟩
      · have h := integrable_exp_inner_uniformSphereMeasure (t • u)
        exact h.congr (ae_of_all _ fun x ↦ by dsimp only; rw [real_inner_smul_left])
      · have hmgf : mgf (fun x : Metric.sphere (0 : E) 1 ↦ inner ℝ u (x : E))
            (uniformSphereMeasure E) t = Real.cosh (inner ℝ (t • u) (e : E)) := by
          rw [mgf, ← integral_exp_inner_uniformSphereMeasure_of_finrank_eq_one hd1' (t • u) e]
          exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [real_inner_smul_left])
        have hcs : (inner ℝ (t • u) (e : E)) ^ 2 ≤ ‖u‖ ^ 2 * t ^ 2 := by
          have habs := abs_real_inner_le_norm (t • u) (e : E)
          rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere e, mul_one] at habs
          calc (inner ℝ (t • u) (e : E)) ^ 2 = |inner ℝ (t • u) (e : E)| ^ 2 := (sq_abs _).symm
            _ ≤ (|t| * ‖u‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
            _ = ‖u‖ ^ 2 * t ^ 2 := by rw [mul_pow, sq_abs, mul_comm]
        rw [hmgf]
        refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr ?_)
        have hgoal : (1 / (Module.finrank ℝ E : ℝ)) * ‖u‖ ^ 2 = ‖u‖ ^ 2 := by
          rw [hd1', Nat.cast_one, div_one, one_mul]
        change (inner ℝ (t • u) (e : E)) ^ 2 / 2 ≤
          ((1 / (Module.finrank ℝ E : ℝ)) * ‖u‖ ^ 2) * t ^ 2 / 2
        rw [hgoal]
        exact div_le_div_of_nonneg_right hcs zero_le_two
    · let d := Module.finrank ℝ E
      have hd2' : 2 ≤ d := hd2
      have ha : 0 < ((d : ℝ) - 1) / 2 :=
        div_pos (sub_pos.mpr (by exact_mod_cast (lt_of_lt_of_le one_lt_two hd2'))) two_pos
      refine TauCeti.isSubgaussianVector_def.mpr fun u ↦ ?_
      refine (HasSubgaussianMGF.id_map_iff (by fun_prop)).mp ?_
      rw [map_inner_uniformSphereMeasure hd2' u]
      have hmap : (betaMeasure (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2)).map
          (fun x ↦ ‖u‖ * (-1 + 2 * x)) =
          ((betaMeasure (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2)).map
            (fun x ↦ -1 + 2 * x)).map (fun z ↦ ‖u‖ * z) := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
      rw [hmap]
      refine (HasSubgaussianMGF.id_map_iff (by fun_prop)).mpr ?_
      refine ((hasSubgaussianMGF_id_map_centered_betaMeasure ha).const_mul ‖u‖).mono ?_
      rw [← NNReal.coe_le_coe]
      change ‖u‖ ^ 2 * (1 / (2 * (((d : ℝ) - 1) / 2) + 1)) ≤ (1 / (d : ℝ)) * ‖u‖ ^ 2
      have hden : 2 * (((d : ℝ) - 1) / 2) + 1 = (d : ℝ) := by ring
      rw [hden, mul_comm]

/-- Every unit-ball linear observable `‖v‖ ≤ 1` on `Metric.sphere (0 : E) 1` is
`(1 / Module.finrank ℝ E)`-sub-Gaussian under `uniformSphereMeasure E`. -/
theorem hasSubgaussianMGF_inner_uniformSphereMeasure {v : E} (hv : ‖v‖ ≤ 1) :
    HasSubgaussianMGF (fun x : Metric.sphere (0 : E) 1 ↦ inner ℝ v (x : E))
      ⟨1 / (Module.finrank ℝ E : ℝ), by positivity⟩ (uniformSphereMeasure E) :=
  (isSubgaussianVector_coe_uniformSphereMeasure.hasSubgaussianMGF_inner v).mono
    (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le (by exact_mod_cast hv)))

/-- Every linear observable `v : E` on `Metric.sphere (0 : E) 1` has a
`(1 / Module.finrank ℝ E * ‖v‖ ^ 2)`-sub-Gaussian MGF under `uniformSphereMeasure E`. -/
theorem hasSubgaussianMGF_inner_uniformSphereMeasure_mul (v : E) :
    HasSubgaussianMGF (fun x : Metric.sphere (0 : E) 1 ↦ inner ℝ v (x : E))
      (⟨1 / (Module.finrank ℝ E : ℝ), by positivity⟩ * ‖v‖₊ ^ 2) (uniformSphereMeasure E) :=
  isSubgaussianVector_coe_uniformSphereMeasure.hasSubgaussianMGF_inner v

/-- `HasLaw` transfer: if `X : Ω → Metric.sphere (0 : E) 1` has law `uniformSphereMeasure E` under
`P`, then its ambient embedding `fun ω ↦ (X ω : E)` is `(1 / Module.finrank ℝ E)`-sub-Gaussian. -/
theorem HasLaw.isSubgaussianVector_uniformSphereMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → Metric.sphere (0 : E) 1}
    (hX : HasLaw X (uniformSphereMeasure E) P) :
    TauCeti.IsSubgaussianVector (fun ω ↦ (X ω : E))
      ⟨1 / (Module.finrank ℝ E : ℝ), by positivity⟩ P := by
  refine TauCeti.isSubgaussianVector_def.mpr fun u ↦ ?_
  refine HasSubgaussianMGF.of_map hX.aemeasurable
    (X := fun x : Metric.sphere (0 : E) 1 ↦ inner ℝ u (x : E)) ?_
  rw [hX.map_eq]
  exact isSubgaussianVector_coe_uniformSphereMeasure.hasSubgaussianMGF_inner u

/-- `HasLaw` transfer for an ambient random vector `Z : Ω → E` whose law is the pushforward
`(uniformSphereMeasure E).map (↑)`. -/
theorem HasLaw.isSubgaussianVector_map_coe_uniformSphereMeasure {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Z : Ω → E}
    (hZ : HasLaw Z ((uniformSphereMeasure E).map ((↑) : Metric.sphere (0 : E) 1 → E)) P) :
    TauCeti.IsSubgaussianVector Z ⟨1 / (Module.finrank ℝ E : ℝ), by positivity⟩ P := by
  refine TauCeti.isSubgaussianVector_def.mpr fun u ↦ ?_
  have hinner : HasSubgaussianMGF (fun y : E ↦ inner ℝ u y)
      (⟨1 / (Module.finrank ℝ E : ℝ), by positivity⟩ * ‖u‖₊ ^ 2)
      ((uniformSphereMeasure E).map ((↑) : Metric.sphere (0 : E) 1 → E)) := by
    have hmap : ((uniformSphereMeasure E).map ((↑) : Metric.sphere (0 : E) 1 → E)).map
        (fun y : E ↦ inner ℝ u y) =
        (uniformSphereMeasure E).map (fun x : Metric.sphere (0 : E) 1 ↦ inner ℝ u (x : E)) := by
      rw [Measure.map_map (by fun_prop) measurable_subtypeVal]; rfl
    refine (HasSubgaussianMGF.id_map_iff (by fun_prop)).mp ?_
    rw [hmap]
    exact (HasSubgaussianMGF.id_map_iff (by fun_prop)).mpr
      (isSubgaussianVector_coe_uniformSphereMeasure.hasSubgaussianMGF_inner u)
  refine HasSubgaussianMGF.of_map hZ.aemeasurable (X := fun y : E ↦ inner ℝ u y) ?_
  rwa [hZ.map_eq]

/-- `HasLaw` transfer for unit-ball projections `‖v‖ ≤ 1` of a uniform random unit vector. -/
theorem HasLaw.hasSubgaussianMGF_inner_uniformSphereMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → Metric.sphere (0 : E) 1}
    (hX : HasLaw X (uniformSphereMeasure E) P) {v : E} (hv : ‖v‖ ≤ 1) :
    HasSubgaussianMGF (fun ω ↦ inner ℝ v (X ω : E))
      ⟨1 / (Module.finrank ℝ E : ℝ), by positivity⟩ P :=
  (hX.isSubgaussianVector_uniformSphereMeasure.hasSubgaussianMGF_inner v).mono
    (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le (by exact_mod_cast hv)))

/-- Optimality of the `1 / Module.finrank ℝ E` sub-Gaussian variance proxy on the unit sphere in
every positive dimension (`[Nontrivial E]`). -/
theorem le_of_isSubgaussianVector_coe_uniformSphereMeasure [Nontrivial E] {c : ℝ≥0}
    (hc : TauCeti.IsSubgaussianVector ((↑) : Metric.sphere (0 : E) 1 → E) c
      (uniformSphereMeasure E)) :
    1 / (Module.finrank ℝ E : ℝ) ≤ (c : ℝ) := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let u : E := ‖v₀‖⁻¹ • v₀
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  have hu_nn : ‖u‖₊ = 1 := NNReal.eq hu
  have hsub : HasSubgaussianMGF (fun x : Metric.sphere (0 : E) 1 ↦ inner ℝ u (x : E)) c
      (uniformSphereMeasure E) := by
    simpa [hu_nn] using hc.hasSubgaussianMGF_inner u
  have hv := hasSubgaussianMGF_variance_le hsub
  rwa [variance_inner_uniformSphereMeasure, hu, one_pow] at hv

end UniformSphereSubgaussian

section EuclideanSphereCorollaries

/-- Uniform sphere sub-Gaussianity on `EuclideanSpace ℝ ι` with variance proxy
`1 / Fintype.card ι`. -/
theorem isSubgaussianVector_coe_uniformSphereMeasure_euclideanSpace {ι : Type*} [Fintype ι] :
    TauCeti.IsSubgaussianVector
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → EuclideanSpace ℝ ι)
      ⟨1 / (Fintype.card ι : ℝ), by positivity⟩
      (uniformSphereMeasure (EuclideanSpace ℝ ι)) := by
  refine (isSubgaussianVector_coe_uniformSphereMeasure (E := EuclideanSpace ℝ ι)).mono ?_
  change 1 / (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) ≤ 1 / (Fintype.card ι : ℝ)
  rw [finrank_euclideanSpace]

/-- Uniform sphere sub-Gaussianity on `EuclideanSpace ℝ (Fin M)` with variance proxy `1 / M`. -/
theorem isSubgaussianVector_coe_uniformSphereMeasure_fin (M : ℕ) :
    TauCeti.IsSubgaussianVector
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin M)) 1 → EuclideanSpace ℝ (Fin M))
      ⟨1 / (M : ℝ), by positivity⟩ (uniformSphereMeasure (EuclideanSpace ℝ (Fin M))) := by
  refine (isSubgaussianVector_coe_uniformSphereMeasure_euclideanSpace (ι := Fin M)).mono ?_
  change 1 / (Fintype.card (Fin M) : ℝ) ≤ 1 / (M : ℝ)
  rw [Fintype.card_fin]

/-- `HasLaw` transfer of `isSubgaussianVector_coe_uniformSphereMeasure_fin` on
`EuclideanSpace ℝ (Fin M)`. -/
theorem HasLaw.isSubgaussianVector_uniformSphereMeasure_fin {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {M : ℕ} {X : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin M)) 1}
    (hX : HasLaw X (uniformSphereMeasure (EuclideanSpace ℝ (Fin M))) P) :
    TauCeti.IsSubgaussianVector (fun ω ↦ (X ω : EuclideanSpace ℝ (Fin M)))
      ⟨1 / (M : ℝ), by positivity⟩ P := by
  refine hX.isSubgaussianVector_uniformSphereMeasure.mono ?_
  change 1 / (Module.finrank ℝ (EuclideanSpace ℝ (Fin M)) : ℝ) ≤ 1 / (M : ℝ)
  rw [finrank_euclideanSpace, Fintype.card_fin]

end EuclideanSphereCorollaries

end ProbabilityTheory
