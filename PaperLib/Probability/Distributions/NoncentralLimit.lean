module

public import PaperLib.Probability.CentralLimitTheorem.MgfConvergence
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Moments

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Asymptotic Normality and Skewness Decay of Noncentral Chi-Squared Laws

This module develops exact third moments, skewness, standardized moment-generating function
asymptotics, weak convergence in `ProbabilityMeasure ℝ`, and uniform Kolmogorov–Smirnov / CDF
normal approximations for `TauCeti.Probability.noncentralChiSquaredMeasure`:

1. **Standardization and skewness**:
   - `ProbabilityTheory.noncentralChiSquaredStd`: the affine standardization
     `x ↦ (x - (k + l)) / √(2 * (k + 2 * l))` centering and scaling by the exact mean `k + l` and
     variance `2 * (k + 2 * l)`.
   - `ProbabilityTheory.skewness`: the third standardized central moment
     `centralMoment X 3 μ / variance X μ ^ (3 / 2 : ℝ)`.
   - `ProbabilityTheory.integral_pow_three_noncentralChiSquaredMeasure`,
     `ProbabilityTheory.centralMoment_three_noncentralChiSquaredMeasure`,
     `ProbabilityTheory.skewness_noncentralChiSquaredMeasure`, and
     `ProbabilityTheory.tendsto_skewness_noncentralChiSquaredMeasure`: exact evaluation of the
     third moment, third central moment `8 * (k + 3 * l)`, and skewness
     `2 ^ (3 / 2 : ℝ) * (k + 3 * l) / (k + 2 * l) ^ (3 / 2 : ℝ)` for all `k ≥ 0` and `l : ℝ≥0`,
     together with `O(l⁻¹/²)` convergence to `0` as `l → ∞`.
2. **Standardized MGF asymptotics and central limit theorems**:
   - `ProbabilityTheory.mgf_noncentralChiSquaredStd` and
     `ProbabilityTheory.abs_log_mgf_noncentralChiSquaredStd_sub_le`: closed-form standardized MGF
     and the uniform quantitative cumulant bound
     `|log (mgf ...) - t ^ 2 / 2| ≤ 2 * √2 * |t| ^ 3 / √(k + 2 * l)` for
     `4 * |t| ≤ √(2 * (k + 2 * l))`.
   - `ProbabilityTheory.tendsto_mgf_noncentralChiSquaredStd`,
     `ProbabilityTheory.tendsto_probabilityMeasure_noncentralChiSquaredStd_seq`, and
     `ProbabilityTheory.tendstoInDistribution_hasLaw_noncentralChiSquaredStd`: pointwise MGF
     convergence to `exp (t ^ 2 / 2)`, weak convergence in `ProbabilityMeasure ℝ`, and
     `TendstoInDistribution` to `gaussianReal 0 1` whenever `k n + 2 * l n → ∞`.
   - `ProbabilityTheory.tendsto_probabilityMeasure_noncentralChiSquaredStd`,
     `ProbabilityTheory.tendsto_kolmogorovSmirnovDist_noncentralChiSquaredStd`,
     `ProbabilityTheory.tendsto_kolmogorovSmirnovDist_noncentralChiSquared_gaussianReal`, and
     `ProbabilityTheory.tendsto_cdf_noncentralChiSquared_sub_gaussianReal`: continuous-parameter
     weak convergence in `ProbabilityMeasure ℝ` as `l : ℝ≥0 → ∞`, uniform Kolmogorov–Smirnov
     convergence of both the standardized law to `gaussianReal 0 1` and the unstandardized law to
     `gaussianReal (k + l) (2 * (k + 2 * l)).toNNReal`, and pointwise CDF approximation.
3. **Non-vacuity and sharpness witnesses**:
   - `ProbabilityTheory.exists_nontrivial_noncentralChiSquared_limit_witness`: concrete
     `[Nontrivial]` witness at `k = 2` combining skewness decay, Kolmogorov–Smirnov convergence,
     and weak convergence to `gaussianReal 0 1`.
   - `ProbabilityTheory.not_tendsto_noncentralChiSquaredStd_const`: sharpness counterexample showing
     that at fixed `k = 2, l = 0`, the standardized law does not converge to `gaussianReal 0 1`.

## Main declarations

* `ProbabilityTheory.noncentralChiSquaredStd`, `ProbabilityTheory.noncentralChiSquaredStd_def`
* `ProbabilityTheory.skewness`, `ProbabilityTheory.skewness_def`
* `ProbabilityTheory.integral_pow_three_noncentralChiSquaredMeasure`
* `ProbabilityTheory.centralMoment_three_noncentralChiSquaredMeasure`
* `ProbabilityTheory.skewness_noncentralChiSquaredMeasure`
* `ProbabilityTheory.tendsto_skewness_noncentralChiSquaredMeasure`
* `ProbabilityTheory.mgf_noncentralChiSquaredStd`
* `ProbabilityTheory.abs_log_mgf_noncentralChiSquaredStd_sub_le`
* `ProbabilityTheory.tendsto_mgf_noncentralChiSquaredStd`
* `ProbabilityTheory.tendsto_probabilityMeasure_noncentralChiSquaredStd_seq`
* `ProbabilityTheory.tendstoInDistribution_hasLaw_noncentralChiSquaredStd`
* `ProbabilityTheory.tendsto_probabilityMeasure_noncentralChiSquaredStd`
* `ProbabilityTheory.tendsto_kolmogorovSmirnovDist_noncentralChiSquaredStd`
* `ProbabilityTheory.tendsto_kolmogorovSmirnovDist_noncentralChiSquared_gaussianReal`
* `ProbabilityTheory.tendsto_cdf_noncentralChiSquared_sub_gaussianReal`
* `ProbabilityTheory.exists_nontrivial_noncentralChiSquared_limit_witness`
* `ProbabilityTheory.not_tendsto_noncentralChiSquaredStd_const`

## References

* Konstantinos Ntontin, Symeon Chatzinotas, *A Tight Channel-Capacity Lower Bound for the
  Simultaneous Wireless Information and Power Transfer Integrated Receiver*, arXiv:2604.18986
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Standardization, skewness, and exact third central moment -/

section ThirdMomentAndSkewness

/-- Affine standardization of a noncentral chi-squared variable with `k` degrees of freedom and
noncentrality `l`: `x ↦ (x - (k + l)) / √(2 * (k + 2 * l))`. -/
noncomputable def noncentralChiSquaredStd (k : ℝ) (l : ℝ≥0) (x : ℝ) : ℝ :=
  (x - (k + l)) / √(2 * (k + 2 * l))

/-- Definitional unfolding of `noncentralChiSquaredStd`. -/
theorem noncentralChiSquaredStd_def (k : ℝ) (l : ℝ≥0) (x : ℝ) :
    noncentralChiSquaredStd k l x = (x - (k + l)) / √(2 * (k + 2 * l)) :=
  rfl

/-- `noncentralChiSquaredStd k l` is Borel measurable. -/
@[fun_prop]
theorem measurable_noncentralChiSquaredStd (k : ℝ) (l : ℝ≥0) :
    Measurable (noncentralChiSquaredStd k l) := by
  unfold noncentralChiSquaredStd
  fun_prop

/-- Pushing `noncentralChiSquaredMeasure k l` forward along `noncentralChiSquaredStd k l`
yields a probability measure for every `k ≥ 0` and `l : ℝ≥0`. -/
theorem isProbabilityMeasure_map_noncentralChiSquaredStd {k : ℝ} (hk : 0 ≤ k) (l : ℝ≥0) :
    IsProbabilityMeasure ((noncentralChiSquaredMeasure k l).map (noncentralChiSquaredStd k l)) := by
  let _ := isProbabilityMeasure_noncentralChiSquaredMeasure hk l
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- The skewness of a real random variable `X` under `μ`, defined as
`centralMoment X 3 μ / variance X μ ^ (3 / 2 : ℝ)`. -/
noncomputable def skewness {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  centralMoment X 3 μ / variance X μ ^ (3 / 2 : ℝ)

/-- Definitional unfolding of `skewness`. -/
theorem skewness_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω) :
    skewness X μ = centralMoment X 3 μ / variance X μ ^ (3 / 2 : ℝ) :=
  rfl

/-- Skewness is invariant under `μ`-almost-everywhere equality of random variables. -/
theorem skewness_congr_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}
    (hXY : X =ᵐ[μ] Y) : skewness X μ = skewness Y μ := by
  rw [skewness_def, skewness_def, centralMoment_congr_ae hXY, variance_congr hXY]

private lemma zero_mem_interior_integrableExpSet_noncentral {k : ℝ} (hk : 0 ≤ k) (l : ℝ≥0) :
    0 ∈ interior (integrableExpSet id (noncentralChiSquaredMeasure k l)) := by
  rw [integrableExpSet_id_noncentralChiSquaredMeasure hk]
  split_ifs <;> norm_num

private lemma hasDerivAt_mgf_formula {k : ℝ} (l : ℝ≥0) {t : ℝ} (ht : 1 - 2 * t ≠ 0) :
    let f : ℝ → ℝ := fun u ↦ (1 - 2 * u) ^ (-(k / 2)) * Real.exp (l * u / (1 - 2 * u))
    let g : ℝ → ℝ := fun u ↦ k / (1 - 2 * u) + l / (1 - 2 * u) ^ 2
    HasDerivAt f (f t * g t) t := by
  intro f g
  have hd : HasDerivAt (fun u : ℝ ↦ 1 - 2 * u) (-2) t := by
    simpa using ((hasDerivAt_id t).const_mul 2).const_sub 1
  have hpow : HasDerivAt (fun u : ℝ ↦ (1 - 2 * u) ^ (-(k / 2)))
      ((-(k / 2)) * (1 - 2 * t) ^ (-(k / 2) - 1) * (-2)) t := by
    convert hd.rpow_const (Or.inl ht) using 1
    ring
  have harg : HasDerivAt (fun u : ℝ ↦ (l : ℝ) * u / (1 - 2 * u))
      ((l : ℝ) / (1 - 2 * t) ^ 2) t := by
    convert ((hasDerivAt_id' t).const_mul (l : ℝ)).div hd ht using 1
    field_simp
    ring
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp ((l : ℝ) * u / (1 - 2 * u)))
      (Real.exp ((l : ℝ) * t / (1 - 2 * t)) * ((l : ℝ) / (1 - 2 * t) ^ 2)) t :=
    harg.exp
  convert hpow.mul hexp using 1
  dsimp only [f, g]
  have hterm : -(k / 2) * (1 - 2 * t) ^ (-(k / 2) - 1) * (-2) =
      (1 - 2 * t) ^ (-(k / 2)) * (k / (1 - 2 * t)) := by
    rw [Real.rpow_sub_one ht]
    field_simp
  rw [hterm]
  ring

private lemma hasDerivAt_g_formula (k : ℝ) (l : ℝ≥0) {t : ℝ} (ht : 1 - 2 * t ≠ 0) :
    let g : ℝ → ℝ := fun u ↦ k / (1 - 2 * u) + l / (1 - 2 * u) ^ 2
    let g' : ℝ → ℝ := fun u ↦ 2 * k / (1 - 2 * u) ^ 2 + 4 * l / (1 - 2 * u) ^ 3
    HasDerivAt g (g' t) t := by
  intro g g'
  have hd : HasDerivAt (fun u : ℝ ↦ 1 - 2 * u) (-2) t := by
    simpa using ((hasDerivAt_id t).const_mul 2).const_sub 1
  convert ((hasDerivAt_const t k).div hd ht).add
    ((hasDerivAt_const t (l : ℝ)).div (hd.pow 2) (pow_ne_zero 2 ht)) using 1
  dsimp only [g', Pi.pow_apply]
  field_simp
  ring

private lemma hasDerivAt_g'_formula (k : ℝ) (l : ℝ≥0) {t : ℝ} (ht : 1 - 2 * t ≠ 0) :
    let g' : ℝ → ℝ := fun u ↦ 2 * k / (1 - 2 * u) ^ 2 + 4 * l / (1 - 2 * u) ^ 3
    let g'' : ℝ → ℝ := fun u ↦ 8 * k / (1 - 2 * u) ^ 3 + 24 * l / (1 - 2 * u) ^ 4
    HasDerivAt g' (g'' t) t := by
  intro g' g''
  have hd : HasDerivAt (fun u : ℝ ↦ 1 - 2 * u) (-2) t := by
    simpa using ((hasDerivAt_id t).const_mul 2).const_sub 1
  convert ((hasDerivAt_const t (2 * k)).div (hd.pow 2) (pow_ne_zero 2 ht)).add
    ((hasDerivAt_const t (4 * (l : ℝ))).div (hd.pow 3) (pow_ne_zero 3 ht)) using 1
  dsimp only [g'', Pi.pow_apply]
  field_simp
  ring

/-- The third raw moment of `noncentralChiSquaredMeasure k l` for `k ≥ 0` and `l : ℝ≥0` equals
`(k + l) ^ 3 + 3 * (k + l) * (2 * k + 4 * l) + 8 * (k + 3 * l)`. -/
theorem integral_pow_three_noncentralChiSquaredMeasure {k : ℝ} (hk : 0 ≤ k) (l : ℝ≥0) :
    ∫ x : ℝ, x ^ 3 ∂noncentralChiSquaredMeasure k l =
      (k + l) ^ 3 + 3 * (k + l) * (2 * k + 4 * l) + 8 * (k + 3 * l) := by
  let μ := noncentralChiSquaredMeasure k l
  let _ := isProbabilityMeasure_noncentralChiSquaredMeasure hk l
  let f : ℝ → ℝ := fun u ↦ (1 - 2 * u) ^ (-(k / 2)) * Real.exp (l * u / (1 - 2 * u))
  let g : ℝ → ℝ := fun u ↦ k / (1 - 2 * u) + l / (1 - 2 * u) ^ 2
  let g' : ℝ → ℝ := fun u ↦ 2 * k / (1 - 2 * u) ^ 2 + 4 * l / (1 - 2 * u) ^ 3
  let g'' : ℝ → ℝ := fun u ↦ 8 * k / (1 - 2 * u) ^ 3 + 24 * l / (1 - 2 * u) ^ 4
  have h1 : ∀ t < (2⁻¹ : ℝ), HasDerivAt f (f t * g t) t :=
    fun t ht ↦ hasDerivAt_mgf_formula l (by linarith)
  have h2 : ∀ t < (2⁻¹ : ℝ), HasDerivAt (fun u ↦ f u * g u)
      ((f t * g t) * g t + f t * g' t) t :=
    fun t ht ↦ (h1 t ht).mul (hasDerivAt_g_formula k l (by linarith))
  have h3 : HasDerivAt (fun u ↦ (f u * g u) * g u + f u * g' u)
      (((f 0 * g 0) * g 0 + f 0 * g' 0) * g 0 + (f 0 * g 0) * g' 0 +
        ((f 0 * g 0) * g' 0 + f 0 * g'' 0)) 0 :=
    ((h2 0 (by norm_num)).mul (hasDerivAt_g_formula k l (by norm_num))).add
      ((h1 0 (by norm_num)).mul (hasDerivAt_g'_formula k l (by norm_num)))
  have hd2 : deriv (deriv (mgf id μ)) =ᶠ[𝓝 0] fun u ↦ (f u * g u) * g u + f u * g' u := by
    filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 2⁻¹)] with t ht
    have hloc : deriv (mgf id μ) =ᶠ[𝓝 t] fun u ↦ f u * g u := by
      filter_upwards [Iio_mem_nhds ht] with u hu
      have hloc' : mgf id μ =ᶠ[𝓝 u] f := by
        filter_upwards [Iio_mem_nhds hu] with v hv
        exact mgf_id_noncentralChiSquaredMeasure hk l hv
      rw [hloc'.deriv_eq, (h1 u hu).deriv]
    rw [hloc.deriv_eq, (h2 t ht).deriv]
  have hiter : iteratedDeriv 3 (mgf id μ) 0 =
      (((f 0 * g 0) * g 0 + f 0 * g' 0) * g 0 + (f 0 * g 0) * g' 0 +
        ((f 0 * g 0) * g' 0 + f 0 * g'' 0)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd2.deriv_eq, h3.deriv]
  have hm3 : ∫ x : ℝ, x ^ 3 ∂μ = iteratedDeriv 3 (mgf id μ) 0 := by
    simpa [Pi.pow_apply, id_eq] using
      (iteratedDeriv_mgf_zero (zero_mem_interior_integrableExpSet_noncentral hk l) 3).symm
  change ∫ x : ℝ, x ^ 3 ∂μ = _
  rw [hm3, hiter]
  have hf0 : f 0 = 1 := by simp [f]
  have hg0 : g 0 = k + l := by simp [g]
  have hg'0 : g' 0 = 2 * k + 4 * l := by simp [g']
  have hg''0 : g'' 0 = 8 * k + 24 * l := by simp [g'']
  rw [hf0, hg0, hg'0, hg''0]
  ring

/-- The third central moment of `noncentralChiSquaredMeasure k l` for `k ≥ 0` and `l : ℝ≥0`
equals `8 * (k + 3 * l)` (including `0` at the double-zero Dirac boundary `k = 0, l = 0`). -/
theorem centralMoment_three_noncentralChiSquaredMeasure {k : ℝ} (hk : 0 ≤ k) (l : ℝ≥0) :
    centralMoment id 3 (noncentralChiSquaredMeasure k l) = 8 * (k + 3 * l) := by
  let μ := noncentralChiSquaredMeasure k l
  let _ := isProbabilityMeasure_noncentralChiSquaredMeasure hk l
  rw [centralMoment]
  simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
  rw [integral_id_noncentralChiSquaredMeasure hk l]
  have hi0 : Integrable (fun _ : ℝ ↦ ((k + l : ℝ) ^ 3)) μ :=
    integrable_const ((k + (l : ℝ)) ^ 3)
  have hi1 : Integrable (fun x : ℝ ↦ 3 * (k + l) ^ 2 * x) μ := by
    simpa only [pow_one] using
      (integrable_pow_noncentralChiSquaredMeasure k l 1).const_mul (3 * (k + (l : ℝ)) ^ 2)
  have hi2 : Integrable (fun x : ℝ ↦ 3 * (k + l) * x ^ 2) μ :=
    (integrable_pow_noncentralChiSquaredMeasure k l 2).const_mul (3 * (k + (l : ℝ)))
  have hi3 : Integrable (fun x : ℝ ↦ x ^ 3) μ :=
    integrable_pow_noncentralChiSquaredMeasure k l 3
  have hexpand : (fun x : ℝ ↦ (x - (k + l)) ^ 3) =
      fun x : ℝ ↦ x ^ 3 - 3 * (k + l) * x ^ 2 + 3 * (k + l) ^ 2 * x - (k + l) ^ 3 := by
    funext x; ring
  change ∫ x : ℝ, (x - (k + l)) ^ 3 ∂μ = _
  rw [hexpand,
    integral_sub (f := fun x ↦ x ^ 3 - 3 * (k + l) * x ^ 2 + 3 * (k + l) ^ 2 * x)
      ((hi3.sub hi2).add hi1) hi0,
    integral_add (f := fun x ↦ x ^ 3 - 3 * (k + l) * x ^ 2) (hi3.sub hi2) hi1,
    integral_sub (f := fun x ↦ x ^ 3) hi3 hi2,
    integral_const_mul, integral_const_mul, integral_const]
  have hm1 : ∫ x : ℝ, x ∂μ = k + l := integral_id_noncentralChiSquaredMeasure hk l
  have hm2 : ∫ x : ℝ, x ^ 2 ∂μ = 2 * (k + 2 * l) + (k + l) ^ 2 := by
    have hvar := variance_eq_sub (memLp_of_mem_interior_integrableExpSet
      (zero_mem_interior_integrableExpSet_noncentral hk l) 2)
    rw [variance_id_noncentralChiSquaredMeasure hk l] at hvar
    change 2 * (k + 2 * (l : ℝ)) = ∫ x : ℝ, x ^ 2 ∂μ - (∫ x : ℝ, x ∂μ) ^ 2 at hvar
    rw [hm1] at hvar
    linarith
  have hm3 : ∫ x : ℝ, x ^ 3 ∂μ =
      (k + l) ^ 3 + 3 * (k + l) * (2 * k + 4 * l) + 8 * (k + 3 * l) :=
    integral_pow_three_noncentralChiSquaredMeasure hk l
  simp only [probReal_univ, smul_eq_mul, one_mul, hm1, hm2, hm3]
  ring

/-- The skewness of `noncentralChiSquaredMeasure k l` for `k ≥ 0` and `l : ℝ≥0` equals
`2 ^ (3 / 2 : ℝ) * (k + 3 * l) / (k + 2 * l) ^ (3 / 2 : ℝ)`
(evaluating to `0` at `k = 0, l = 0`). -/
theorem skewness_noncentralChiSquaredMeasure {k : ℝ} (hk : 0 ≤ k) (l : ℝ≥0) :
    skewness id (noncentralChiSquaredMeasure k l) =
      2 ^ (3 / 2 : ℝ) * (k + 3 * l) / (k + 2 * l) ^ (3 / 2 : ℝ) := by
  rw [skewness_def, centralMoment_three_noncentralChiSquaredMeasure hk l,
    variance_id_noncentralChiSquaredMeasure hk l]
  have hnonneg : 0 ≤ k + 2 * (l : ℝ) := by positivity
  rw [Real.mul_rpow zero_le_two hnonneg]
  have h8 : (8 : ℝ) = 2 ^ (3 / 2 : ℝ) * 2 ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add zero_lt_two]
    norm_num
  rw [h8]
  rcases eq_or_lt_of_le hnonneg with h0 | hpos
  · rw [← h0, Real.zero_rpow (by norm_num)]
    simp
  · have hden : (k + 2 * (l : ℝ)) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
    have h2ne : (2 : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
    field_simp [hden, h2ne]

/-- General filter decay of skewness for `noncentralChiSquaredMeasure (k i) (l i)` whenever
`0 ≤ k i`, `k i ≤ C * l i` eventually, and `(l i : ℝ) → ∞` (covering fixed `k ≥ 0` as `l → ∞`). -/
theorem tendsto_skewness_noncentralChiSquaredMeasure_of_tendsto {ι : Type*} {F : Filter ι}
    {k : ι → ℝ} {l : ι → ℝ≥0} (hk : ∀ᶠ i in F, 0 ≤ k i)
    (hk_le : ∃ C : ℝ, ∀ᶠ i in F, k i ≤ C * (l i : ℝ))
    (hl : Tendsto (fun i ↦ (l i : ℝ)) F atTop) :
    Tendsto (fun i ↦ skewness id (noncentralChiSquaredMeasure (k i) (l i))) F (𝓝 0) := by
  obtain ⟨C, hC⟩ := hk_le
  let M : ℝ := 2 ^ (3 / 2 : ℝ) * (max C 0 + 3) / 2 ^ (3 / 2 : ℝ)
  have hbound : ∀ᶠ i in F,
      |skewness id (noncentralChiSquaredMeasure (k i) (l i))| ≤ M / √(l i : ℝ) := by
    filter_upwards [hk, hC, hl.eventually_gt_atTop (0 : ℝ)] with i hki hki_le hli
    rw [skewness_noncentralChiSquaredMeasure hki (l i)]
    have hnonneg : 0 ≤ 2 ^ (3 / 2 : ℝ) * (k i + 3 * (l i : ℝ)) /
        (k i + 2 * (l i : ℝ)) ^ (3 / 2 : ℝ) := by positivity
    rw [abs_of_nonneg hnonneg]
    have hnum : k i + 3 * (l i : ℝ) ≤ (max C 0 + 3) * (l i : ℝ) := by
      nlinarith [le_max_left C 0]
    have hden_ge : (2 * (l i : ℝ)) ^ (3 / 2 : ℝ) ≤ (k i + 2 * (l i : ℝ)) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have hden_pos : 0 < (2 * (l i : ℝ)) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    have hpow_eq : (2 * (l i : ℝ)) ^ (3 / 2 : ℝ) =
        2 ^ (3 / 2 : ℝ) * ((l i : ℝ) * √(l i : ℝ)) := by
      rw [Real.mul_rpow zero_le_two hli.le,
        show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add hli, Real.rpow_one, ← Real.sqrt_eq_rpow]
    calc 2 ^ (3 / 2 : ℝ) * (k i + 3 * (l i : ℝ)) / (k i + 2 * (l i : ℝ)) ^ (3 / 2 : ℝ)
        ≤ 2 ^ (3 / 2 : ℝ) * ((max C 0 + 3) * (l i : ℝ)) / (2 * (l i : ℝ)) ^ (3 / 2 : ℝ) := by
          gcongr
      _ = M / √(l i : ℝ) := by
          rw [hpow_eq]
          dsimp only [M]
          have hsq : √(l i : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hli).ne'
          have h2ne : (2 : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
          field_simp [hsq, h2ne, hli.ne']
  have hlim0 : Tendsto (fun i ↦ M / √(l i : ℝ)) F (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hl)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by
    simpa only [Real.norm_eq_abs] using
      squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) hbound hlim0)

/-- As the noncentrality parameter `l : ℝ≥0 → ∞` (for any fixed `k ≥ 0`), the skewness of
`noncentralChiSquaredMeasure k l` converges to `0`. -/
theorem tendsto_skewness_noncentralChiSquaredMeasure {k : ℝ} (hk : 0 ≤ k) :
    Tendsto (fun l : ℝ≥0 ↦ skewness id (noncentralChiSquaredMeasure k l)) atTop (𝓝 0) := by
  have hcoe : Tendsto (fun l : ℝ≥0 ↦ (l : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b.toNNReal, fun x hx ↦ Real.toNNReal_le_iff_le_coe.mp hx⟩
  refine tendsto_skewness_noncentralChiSquaredMeasure_of_tendsto
    (Eventually.of_forall fun _ ↦ hk) ⟨k, ?_⟩ hcoe
  filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with l hl
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  nlinarith

end ThirdMomentAndSkewness

/-! ### 2. Standardized MGF asymptotics and central limit theorems -/

section AsymptoticNormality

/-- Exponential integrability of `t * noncentralChiSquaredStd k l x` under
`noncentralChiSquaredMeasure k l` whenever `t < √(2 * (k + 2 * l)) / 2`. -/
theorem integrable_exp_mul_noncentralChiSquaredStd {k : ℝ} (hk : 0 ≤ k) (l : ℝ≥0) {t : ℝ}
    (ht : t < √(2 * (k + 2 * l)) / 2) :
    Integrable (fun x : ℝ ↦ Real.exp (t * noncentralChiSquaredStd k l x))
      (noncentralChiSquaredMeasure k l) := by
  let σ : ℝ := √(2 * (k + 2 * l))
  have hl_nn : (0 : ℝ) ≤ (l : ℝ) := l.coe_nonneg
  rcases eq_or_lt_of_le (by positivity : 0 ≤ k + 2 * (l : ℝ)) with h0 | hpos
  · have hk0 : k = 0 := by linarith
    have hl0' : (l : ℝ) = 0 := by linarith
    have hl0 : l = 0 := NNReal.eq hl0'
    subst hk0 hl0
    rw [noncentralChiSquaredMeasure_zero_noncentrality, chiSquaredMeasure_zero]
    exact integrable_dirac (by simp)
  · have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
    have ht' : t / σ < 2⁻¹ := by
      rw [div_lt_iff₀ hσ_pos]
      simpa [σ, div_eq_mul_inv, mul_comm] using ht
    have hexp (x : ℝ) :
        Real.exp (t * noncentralChiSquaredStd k l x) =
          Real.exp (-(t * (k + l) / σ)) * Real.exp ((t / σ) * x) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [noncentralChiSquaredStd, σ]
      ring
    simp_rw [hexp]
    exact (integrable_exp_mul_noncentralChiSquaredMeasure l ht').const_mul _

/-- Closed-form moment-generating function of `noncentralChiSquaredStd k l` under
`noncentralChiSquaredMeasure k l` for `t < √(2 * (k + 2 * l)) / 2`. -/
theorem mgf_noncentralChiSquaredStd {k : ℝ} (hk : 0 ≤ k) (l : ℝ≥0) {t : ℝ}
    (ht : t < √(2 * (k + 2 * l)) / 2) :
    mgf (noncentralChiSquaredStd k l) (noncentralChiSquaredMeasure k l) t =
      Real.exp (-(t * (k + l) / √(2 * (k + 2 * l)))) *
        (1 - 2 * (t / √(2 * (k + 2 * l)))) ^ (-(k / 2)) *
        Real.exp (l * (t / √(2 * (k + 2 * l))) / (1 - 2 * (t / √(2 * (k + 2 * l))))) := by
  let σ : ℝ := √(2 * (k + 2 * l))
  have hl_nn : (0 : ℝ) ≤ (l : ℝ) := l.coe_nonneg
  rcases eq_or_lt_of_le (by positivity : 0 ≤ k + 2 * (l : ℝ)) with h0 | hpos
  · have hk0 : k = 0 := by linarith
    have hl0' : (l : ℝ) = 0 := by linarith
    have hl0 : l = 0 := NNReal.eq hl0'
    subst hk0 hl0
    simp [noncentralChiSquaredStd, mgf]
  · have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
    have ht' : t / σ < 2⁻¹ := by
      rw [div_lt_iff₀ hσ_pos]
      simpa [σ, div_eq_mul_inv, mul_comm] using ht
    have hexp (x : ℝ) :
        Real.exp (t * noncentralChiSquaredStd k l x) =
          Real.exp (-(t * (k + l) / σ)) * Real.exp ((t / σ) * x) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [noncentralChiSquaredStd, σ]
      ring
    rw [mgf]
    simp_rw [hexp]
    rw [integral_const_mul]
    change Real.exp (-(t * (k + l) / σ)) * mgf id (noncentralChiSquaredMeasure k l) (t / σ) = _
    rw [mgf_id_noncentralChiSquaredMeasure hk l ht', mul_assoc]

private lemma abs_log_one_sub_add_linear_quad_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 - u) + u + u ^ 2 / 2| ≤ 2 * |u| ^ 3 := by
  let φ : ℝ → ℝ := fun x ↦ Real.log (1 - x) + x + x ^ 2 / 2
  have hconv : Convex ℝ (Set.Icc (-|u|) |u|) := convex_Icc _ _
  have hderiv : ∀ x ∈ Set.Icc (-|u|) |u|, ‖deriv φ x‖ ≤ 2 * |u| ^ 2 := by
    intro x hx
    have hx_abs : |x| ≤ |u| := abs_le.mpr hx
    have hx_half : |x| ≤ 1 / 2 := hx_abs.trans hu
    have h1x : 1 / 2 ≤ 1 - x := by linarith [(abs_le.mp hx_half).2]
    have h1x_pos : 0 < 1 - x := by linarith
    have hd1 : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have hd : HasDerivAt φ (-x ^ 2 / (1 - x)) x := by
      dsimp only [φ]
      convert ((hd1.log h1x_pos.ne').add (hasDerivAt_id x)).add
        ((hasDerivAt_pow 2 x).div_const 2) using 1
      · funext z; simp only [Pi.add_apply, id_eq]
      · norm_num; field_simp [h1x_pos.ne']; ring
    rw [hd.deriv, Real.norm_eq_abs, abs_div, abs_neg, abs_sq, abs_of_pos h1x_pos]
    have hinv : (1 - x)⁻¹ ≤ 2 := (inv_le_comm₀ h1x_pos two_pos).mpr (by norm_num; linarith)
    rw [div_eq_mul_inv]
    calc x ^ 2 * (1 - x)⁻¹ ≤ |u| ^ 2 * 2 :=
          mul_le_mul (sq_le_sq.mpr (by simpa [abs_abs] using hx_abs)) hinv
            (inv_nonneg.mpr h1x_pos.le) (sq_nonneg _)
      _ = 2 * |u| ^ 2 := by ring
  have h0 : (0 : ℝ) ∈ Set.Icc (-|u|) |u| := ⟨neg_nonpos.mpr (abs_nonneg u), abs_nonneg u⟩
  have hu_mem : u ∈ Set.Icc (-|u|) |u| := abs_le.mp le_rfl
  have hmvt := hconv.norm_image_sub_le_of_norm_deriv_le
    (fun x hx ↦ ?_) hderiv h0 hu_mem
  · have hφ0 : φ 0 = 0 := by dsimp only [φ]; norm_num
    rw [hφ0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
    calc |φ u| ≤ 2 * |u| ^ 2 * |u| := hmvt
      _ = 2 * |u| ^ 3 := by ring
  · have hx_half : |x| ≤ 1 / 2 := (abs_le.mpr hx).trans hu
    have h1x_pos : 0 < 1 - x := by linarith [(abs_le.mp hx_half).2]
    exact (((differentiableAt_id.const_sub 1).log h1x_pos.ne').add differentiableAt_id).add
      ((differentiableAt_pow 2).div_const 2)

/-- Quantitative cumulant remainder bound for standardized noncentral chi-squared laws:
whenever `k ≥ 0`, `k + 2 * l > 0`, and `4 * |t| ≤ √(2 * (k + 2 * l))`,
`|log (mgf (noncentralChiSquaredStd k l) (noncentralChiSquaredMeasure k l) t) - t ^ 2 / 2| ≤
2 * √2 * |t| ^ 3 / √(k + 2 * l)`. -/
theorem abs_log_mgf_noncentralChiSquaredStd_sub_le {k : ℝ} (hk : 0 ≤ k) (l : ℝ≥0)
    (hpos : 0 < k + 2 * l) {t : ℝ} (ht : 4 * |t| ≤ √(2 * (k + 2 * l))) :
    |Real.log (mgf (noncentralChiSquaredStd k l) (noncentralChiSquaredMeasure k l) t) -
        t ^ 2 / 2| ≤
      2 * √2 * |t| ^ 3 / √(k + 2 * l) := by
  let σ : ℝ := √(2 * (k + 2 * l))
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ_sq : σ ^ 2 = 2 * (k + 2 * (l : ℝ)) := Real.sq_sqrt (by positivity)
  let u : ℝ := 2 * t / σ
  have hu_abs : |u| ≤ 1 / 2 := by
    dsimp only [u]
    rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hσ_pos, div_le_iff₀ hσ_pos]
    linarith
  have hu_lt : u < 1 := (abs_lt.mp (hu_abs.trans_lt (by norm_num : (1 / 2 : ℝ) < 1))).2
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu_lt
  have h1u_ge : 1 / 2 ≤ 1 - u := by linarith [(abs_le.mp hu_abs).2]
  have ht_lt : t < σ / 2 := by
    have h1 : t ≤ |t| := le_abs_self t
    linarith
  rw [mgf_noncentralChiSquaredStd hk l ht_lt]
  have h2t_eq : 2 * (t / σ) = u := by dsimp only [u]; ring
  rw [h2t_eq]
  have hrpow : (1 - u) ^ (-(k / 2)) = Real.exp (-(k / 2) * Real.log (1 - u)) := by
    rw [Real.rpow_def_of_pos h1u_pos, mul_comm]
  rw [hrpow, ← Real.exp_add, ← Real.exp_add, Real.log_exp]
  have hdecomp :
      -(t * (k + l) / σ) + -(k / 2) * Real.log (1 - u) +
          (l : ℝ) * (t / σ) / (1 - u) - t ^ 2 / 2 =
        -(k / 2) * (Real.log (1 - u) + u + u ^ 2 / 2) +
          (l : ℝ) * u ^ 3 / (2 * (1 - u)) := by
    set L : ℝ := Real.log (1 - u)
    set τ : ℝ := 2 * t
    have h1u_ne : 1 - u ≠ 0 := h1u_pos.ne'
    have hσ_sub : σ - τ ≠ 0 := fun h ↦ h1u_ne (by dsimp only [u, τ]; rw [sub_eq_zero]; linarith)
    have h1u_eq : 1 - u = (σ - τ) / σ := by
      dsimp only [u, τ]
      field_simp [hσ_pos.ne']
    have ht_eq : t = τ / 2 := by dsimp only [τ]; ring
    have hl_eq : (l : ℝ) = σ ^ 2 / 4 - k / 2 := by linarith
    dsimp only [u]
    rw [← show τ = 2 * t from rfl, h1u_eq, hl_eq, ht_eq]
    field_simp [hσ_pos.ne', hσ_sub]
    ring
  rw [hdecomp]
  have hlog_bound := abs_log_one_sub_add_linear_quad_le hu_abs
  have h1 : |-(k / 2) * (Real.log (1 - u) + u + u ^ 2 / 2)| ≤ k * |u| ^ 3 := by
    rw [abs_mul, abs_neg, abs_div, abs_of_nonneg hk, abs_of_pos two_pos]
    calc k / 2 * |Real.log (1 - u) + u + u ^ 2 / 2|
        ≤ k / 2 * (2 * |u| ^ 3) := mul_le_mul_of_nonneg_left hlog_bound (by positivity)
      _ = k * |u| ^ 3 := by ring
  have h2 : |(l : ℝ) * u ^ 3 / (2 * (1 - u))| ≤ (l : ℝ) * |u| ^ 3 := by
    rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (NNReal.coe_nonneg l),
      abs_of_pos (by positivity : 0 < 2 * (1 - u))]
    have hden1 : (1 : ℝ) ≤ 2 * (1 - u) := by linarith
    exact div_le_self (by positivity) hden1
  have hu3 : |u| ^ 3 = 2 * √2 * |t| ^ 3 / ((k + 2 * (l : ℝ)) * √(k + 2 * (l : ℝ))) := by
    have hu_eq : |u| = √2 * |t| / √(k + 2 * (l : ℝ)) := by
      dsimp only [u, σ]
      rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
        Real.sqrt_mul zero_le_two]
      have h2eq : (2 : ℝ) = √2 * √2 := (Real.mul_self_sqrt zero_le_two).symm
      nth_rw 1 [h2eq]
      have hsq2 : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      field_simp [hsq2]
    rw [hu_eq, div_pow, mul_pow]
    have hsq_2 : √2 ^ 3 = 2 * √2 := by
      calc √2 ^ 3 = √2 ^ 2 * √2 := by ring
        _ = 2 * √2 := by rw [Real.sq_sqrt zero_le_two]
    have hsq_kl : √(k + 2 * (l : ℝ)) ^ 3 = (k + 2 * (l : ℝ)) * √(k + 2 * (l : ℝ)) := by
      calc √(k + 2 * (l : ℝ)) ^ 3 = √(k + 2 * (l : ℝ)) ^ 2 * √(k + 2 * (l : ℝ)) := by ring
        _ = (k + 2 * (l : ℝ)) * √(k + 2 * (l : ℝ)) := by rw [Real.sq_sqrt hpos.le]
    rw [hsq_2, hsq_kl]
  calc |-(k / 2) * (Real.log (1 - u) + u + u ^ 2 / 2) + (l : ℝ) * u ^ 3 / (2 * (1 - u))|
      ≤ |-(k / 2) * (Real.log (1 - u) + u + u ^ 2 / 2)| + |(l : ℝ) * u ^ 3 / (2 * (1 - u))| :=
        abs_add_le _ _
    _ ≤ k * |u| ^ 3 + (l : ℝ) * |u| ^ 3 := add_le_add h1 h2
    _ ≤ (k + 2 * (l : ℝ)) * |u| ^ 3 := by
        have hu3_nn : 0 ≤ |u| ^ 3 := by positivity
        nlinarith [NNReal.coe_nonneg l]
    _ = 2 * √2 * |t| ^ 3 / √(k + 2 * (l : ℝ)) := by
        rw [hu3]
        have hne : k + 2 * (l : ℝ) ≠ 0 := hpos.ne'
        field_simp [hne]

/-- Pointwise convergence of standardized noncentral chi-squared MGFs to `exp (t ^ 2 / 2)`
whenever `0 ≤ k i` eventually and `k i + 2 * l i → ∞`. -/
theorem tendsto_mgf_noncentralChiSquaredStd {ι : Type*} {F : Filter ι}
    {k : ι → ℝ} {l : ι → ℝ≥0} (hk : ∀ᶠ i in F, 0 ≤ k i)
    (hlim : Tendsto (fun i ↦ k i + 2 * (l i : ℝ)) F atTop) (t : ℝ) :
    Tendsto (fun i ↦ mgf (noncentralChiSquaredStd (k i) (l i))
      (noncentralChiSquaredMeasure (k i) (l i)) t) F (𝓝 (Real.exp (t ^ 2 / 2))) := by
  have h_err : Tendsto (fun i ↦ 2 * √2 * |t| ^ 3 / √(k i + 2 * (l i : ℝ))) F (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hlim)
  have h_bound : ∀ᶠ i in F,
      |Real.log (mgf (noncentralChiSquaredStd (k i) (l i))
        (noncentralChiSquaredMeasure (k i) (l i)) t) - t ^ 2 / 2| ≤
        2 * √2 * |t| ^ 3 / √(k i + 2 * (l i : ℝ)) := by
    have h_sqrt : Tendsto (fun i ↦ √(2 * (k i + 2 * (l i : ℝ)))) F atTop :=
      Real.tendsto_sqrt_atTop.comp (Filter.Tendsto.const_mul_atTop two_pos hlim)
    filter_upwards [hk, hlim.eventually_gt_atTop (0 : ℝ),
      h_sqrt.eventually_ge_atTop (4 * |t|)] with i hki hpos h4t
    exact abs_log_mgf_noncentralChiSquaredStd_sub_le hki (l i) hpos h4t
  have h_log : Tendsto (fun i ↦ Real.log (mgf (noncentralChiSquaredStd (k i) (l i))
      (noncentralChiSquaredMeasure (k i) (l i)) t) - t ^ 2 / 2) F (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [Real.norm_eq_abs] using
        squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) h_bound h_err)
  have h_arg : Tendsto (fun i ↦ Real.log (mgf (noncentralChiSquaredStd (k i) (l i))
      (noncentralChiSquaredMeasure (k i) (l i)) t)) F (𝓝 (t ^ 2 / 2)) := by
    have hadd := h_log.add_const (t ^ 2 / 2)
    simpa only [sub_add_cancel, zero_add] using hadd
  refine ((Real.continuous_exp.tendsto _).comp h_arg).congr' ?_
  filter_upwards [hk, hlim.eventually_gt_atTop (0 : ℝ),
    (Real.tendsto_sqrt_atTop.comp
      (Filter.Tendsto.const_mul_atTop two_pos hlim)).eventually_gt_atTop (4 * |t|)] with
    i hki hpos h4t
  have h_sqrt_val : 4 * |t| < √(2 * (k i + 2 * (l i : ℝ))) := h4t
  have ht_lt : t < √(2 * (k i + 2 * (l i : ℝ))) / 2 := by
    have h1 : t ≤ |t| := le_abs_self t
    have h2 : 0 ≤ |t| := abs_nonneg t
    linarith
  have hpos_mgf : 0 < mgf (noncentralChiSquaredStd (k i) (l i))
      (noncentralChiSquaredMeasure (k i) (l i)) t := by
    rw [mgf_noncentralChiSquaredStd hki (l i) ht_lt]
    have hσ_pos : 0 < √(2 * (k i + 2 * (l i : ℝ))) := Real.sqrt_pos.mpr (by positivity)
    have hbase : 0 < 1 - 2 * (t / √(2 * (k i + 2 * (l i : ℝ)))) := by
      have hmul : 2 * t < √(2 * (k i + 2 * (l i : ℝ))) := by linarith
      rw [sub_pos, mul_div_assoc', div_lt_one hσ_pos]
      exact hmul
    positivity
  exact Real.exp_log hpos_mgf

/-- **Noncentral chi-squared central limit theorem (sequential `ProbabilityMeasure` form)**: if
`0 ≤ k n` and `k n + 2 * l n → ∞`, then the standardized noncentral chi-squared probability
measures converge weakly in `ProbabilityMeasure ℝ` to `gaussianReal 0 1`. -/
theorem tendsto_probabilityMeasure_noncentralChiSquaredStd_seq
    {k : ℕ → ℝ} {l : ℕ → ℝ≥0} (hk : ∀ n, 0 ≤ k n)
    (hlim : Tendsto (fun n ↦ k n + 2 * (l n : ℝ)) atTop atTop) :
    Tendsto
      (fun n ↦ @Measure.toProbabilityMeasure ℝ _
        ((noncentralChiSquaredMeasure (k n) (l n)).map (noncentralChiSquaredStd (k n) (l n)))
        (isProbabilityMeasure_map_noncentralChiSquaredStd (hk n) (l n)))
      atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) := by
  let _ : ∀ n, IsProbabilityMeasure (noncentralChiSquaredMeasure (k n) (l n)) :=
    fun n ↦ isProbabilityMeasure_noncentralChiSquaredMeasure (hk n) (l n)
  let μ : ℕ → ProbabilityMeasure ℝ := fun n ↦ @Measure.toProbabilityMeasure ℝ _
    ((noncentralChiSquaredMeasure (k n) (l n)).map (noncentralChiSquaredStd (k n) (l n)))
    (isProbabilityMeasure_map_noncentralChiSquaredStd (hk n) (l n))
  have hμ_int : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, ∀ᶠ n in atTop,
      Integrable (fun x : ℝ ↦ Real.exp (t * x)) (μ n : Measure ℝ) := by
    intro t _
    have h_sqrt := Real.tendsto_sqrt_atTop.comp (Filter.Tendsto.const_mul_atTop two_pos hlim)
    filter_upwards [h_sqrt.eventually_gt_atTop (2 * |t|)] with n hn
    have hn_val : 2 * |t| < √(2 * (k n + 2 * (l n : ℝ))) := hn
    change Integrable (fun x : ℝ ↦ Real.exp (t * x))
      ((noncentralChiSquaredMeasure (k n) (l n)).map (noncentralChiSquaredStd (k n) (l n)))
    rw [integrable_map_measure (by fun_prop)
      (measurable_noncentralChiSquaredStd (k n) (l n)).aemeasurable]
    have ht' : t < √(2 * (k n + 2 * (l n : ℝ))) / 2 := by
      have h1 : t ≤ |t| := le_abs_self t
      linarith
    exact integrable_exp_mul_noncentralChiSquaredStd (hk n) (l n) ht'
  have hμ_mgf : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      Tendsto (fun n ↦ mgf id (μ n : Measure ℝ) t) atTop (𝓝 (Real.exp (t ^ 2 / 2))) := by
    intro t _
    refine (tendsto_mgf_noncentralChiSquaredStd (Eventually.of_forall hk) hlim t).congr fun n ↦ ?_
    have hcoe_eq : (μ n : Measure ℝ) =
        (noncentralChiSquaredMeasure (k n) (l n)).map (noncentralChiSquaredStd (k n) (l n)) := rfl
    rw [hcoe_eq, ← mgf_id_map (measurable_noncentralChiSquaredStd (k n) (l n)).aemeasurable]
  exact (tendsto_gaussianReal_and_moments_of_tendsto_mgf zero_lt_one hμ_int hμ_mgf).1

/-- **Noncentral chi-squared central limit theorem (`HasLaw` random-variable form)**: if
`HasLaw (X n) (noncentralChiSquaredMeasure (k n) (l n)) (P n)` with `0 ≤ k n` and
`k n + 2 * l n → ∞`, then `(X n - (k n + l n)) / √(2 * (k n + 2 * l n))` converges in distribution
to `Z ~ gaussianReal 0 1`. -/
theorem tendstoInDistribution_hasLaw_noncentralChiSquaredStd
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ} {k : ℕ → ℝ} {l : ℕ → ℝ≥0}
    (hk : ∀ n, 0 ≤ k n) (hX : ∀ n, HasLaw (X n) (noncentralChiSquaredMeasure (k n) (l n)) (P n))
    (hZ : HasLaw Z (gaussianReal 0 1) P')
    (hlim : Tendsto (fun n ↦ k n + 2 * (l n : ℝ)) atTop atTop) :
    TendstoInDistribution (fun n ω ↦ noncentralChiSquaredStd (k n) (l n) (X n ω))
      atTop Z P P' := by
  have hbase := tendsto_probabilityMeasure_noncentralChiSquaredStd_seq hk hlim
  refine ⟨fun n ↦ (measurable_noncentralChiSquaredStd (k n) (l n)).comp_aemeasurable
    (hX n).aemeasurable, hZ.aemeasurable, ?_⟩
  have hmap1 : (fun n ↦
      ((P n).map (fun ω ↦ noncentralChiSquaredStd (k n) (l n) (X n ω))).toProbabilityMeasure) =
      fun n ↦ @Measure.toProbabilityMeasure ℝ _
        ((noncentralChiSquaredMeasure (k n) (l n)).map (noncentralChiSquaredStd (k n) (l n)))
        (isProbabilityMeasure_map_noncentralChiSquaredStd (hk n) (l n)) := by
    funext n
    apply ProbabilityMeasure.toMeasure_injective
    simp only [Measure.coe_toProbabilityMeasure]
    change (P n).map (noncentralChiSquaredStd (k n) (l n) ∘ X n) = _
    rw [← AEMeasurable.map_map_of_aemeasurable
      (measurable_noncentralChiSquaredStd (k n) (l n)).aemeasurable (hX n).aemeasurable,
      (hX n).map_eq]
  have hmap2 : (P'.map Z).toProbabilityMeasure = (gaussianReal 0 1).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    simpa only [Measure.coe_toProbabilityMeasure] using hZ.map_eq
  rw [hmap1, hmap2]
  exact hbase

/-- **Continuous-parameter weak convergence (`l : ℝ≥0 → ∞`)**: for any fixed `k ≥ 0`, the
standardized noncentral chi-squared law converges weakly in `ProbabilityMeasure ℝ` to
`gaussianReal 0 1` as `l → ∞`. -/
theorem tendsto_probabilityMeasure_noncentralChiSquaredStd {k : ℝ} (hk : 0 ≤ k) :
    Tendsto
      (fun l : ℝ≥0 ↦ @Measure.toProbabilityMeasure ℝ _
        ((noncentralChiSquaredMeasure k l).map (noncentralChiSquaredStd k l))
        (isProbabilityMeasure_map_noncentralChiSquaredStd hk l))
      atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) := by
  refine tendsto_of_seq_tendsto fun l hlim ↦ ?_
  have hcoe : Tendsto (fun n ↦ (l n : ℝ)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop b.toNNReal)
    exact ⟨N, fun n hn ↦ Real.toNNReal_le_iff_le_coe.mp (hN n hn)⟩
  have hadd : Tendsto (fun n ↦ k + 2 * (l n : ℝ)) atTop atTop :=
    tendsto_const_nhds.add_atTop (Filter.Tendsto.const_mul_atTop two_pos hcoe)
  exact tendsto_probabilityMeasure_noncentralChiSquaredStd_seq (fun _ ↦ hk) hadd

/-- **Uniform Kolmogorov–Smirnov convergence (standardized)**: for any fixed `k ≥ 0`,
`kolmogorovSmirnovDist ((noncentralChiSquaredMeasure k l).map (noncentralChiSquaredStd k l))
(gaussianReal 0 1) → 0` as `l : ℝ≥0 → ∞`. -/
theorem tendsto_kolmogorovSmirnovDist_noncentralChiSquaredStd {k : ℝ} (hk : 0 ≤ k) :
    Tendsto
      (fun l : ℝ≥0 ↦ kolmogorovSmirnovDist
        ((noncentralChiSquaredMeasure k l).map (noncentralChiSquaredStd k l)) (gaussianReal 0 1))
      atTop (𝓝 0) := by
  refine tendsto_of_seq_tendsto fun l hlim ↦ ?_
  let _ : ∀ n, IsProbabilityMeasure (noncentralChiSquaredMeasure k (l n)) :=
    fun n ↦ isProbabilityMeasure_noncentralChiSquaredMeasure hk (l n)
  have hcoe : Tendsto (fun n ↦ (l n : ℝ)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop b.toNNReal)
    exact ⟨N, fun n hn ↦ Real.toNNReal_le_iff_le_coe.mp (hN n hn)⟩
  have hadd : Tendsto (fun n ↦ k + 2 * (l n : ℝ)) atTop atTop :=
    tendsto_const_nhds.add_atTop (Filter.Tendsto.const_mul_atTop two_pos hcoe)
  have hdist : TendstoInDistribution (fun n ↦ noncentralChiSquaredStd k (l n))
      atTop (id : ℝ → ℝ) (fun n ↦ noncentralChiSquaredMeasure k (l n)) (gaussianReal 0 1) :=
    tendstoInDistribution_hasLaw_noncentralChiSquaredStd (fun _ ↦ hk)
      (fun n ↦ ⟨aemeasurable_id, Measure.map_id⟩) HasLaw.id hadd
  exact (tendstoInDistribution_gaussianReal_iff_tendsto_kolmogorovSmirnovDist
    (fun n ↦ (measurable_noncentralChiSquaredStd k (l n)).aemeasurable)).mp hdist

/-- **Uniform Kolmogorov–Smirnov convergence (unstandardized)**: for any fixed `k ≥ 0`,
the unstandardized noncentral chi-squared law `noncentralChiSquaredMeasure k l` converges
uniformly in CDF (in `kolmogorovSmirnovDist`) to `gaussianReal (k + l) (2 * (k + 2 * l)).toNNReal`
as `l : ℝ≥0 → ∞`. -/
theorem tendsto_kolmogorovSmirnovDist_noncentralChiSquared_gaussianReal {k : ℝ} (hk : 0 ≤ k) :
    Tendsto
      (fun l : ℝ≥0 ↦ kolmogorovSmirnovDist (noncentralChiSquaredMeasure k l)
        (gaussianReal (k + l) (2 * (k + 2 * l)).toNNReal))
      atTop (𝓝 0) := by
  refine (tendsto_kolmogorovSmirnovDist_noncentralChiSquaredStd hk).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with l hl
  have hl_pos : 0 < (l : ℝ) := NNReal.coe_pos.mpr hl
  let σ : ℝ := √(2 * (k + 2 * (l : ℝ)))
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hgauss_eq :
      (gaussianReal (k + l) (2 * (k + 2 * l)).toNNReal).map (noncentralChiSquaredStd k l) =
        gaussianReal 0 1 := by
    have hfn : noncentralChiSquaredStd k l =
        (fun y : ℝ ↦ y + (-(k + l) / σ)) ∘ (fun x : ℝ ↦ σ⁻¹ * x) := by
      funext x; dsimp only [Function.comp_apply, noncentralChiSquaredStd, σ]; ring
    rw [hfn, ← Measure.map_map (by fun_prop) (by fun_prop),
      gaussianReal_map_const_mul, gaussianReal_map_add_const]
    congr 1
    · ring
    · ext
      have hvar_coe : ((2 * (k + 2 * (l : ℝ))).toNNReal : ℝ) = σ ^ 2 := by
        rw [Real.coe_toNNReal _ (by positivity)]
        exact (Real.sq_sqrt (by positivity : 0 ≤ 2 * (k + 2 * (l : ℝ)))).symm
      simp [hvar_coe, hσ_pos.ne']
  let _ := isProbabilityMeasure_noncentralChiSquaredMeasure hk l
  let _ := isProbabilityMeasure_map_noncentralChiSquaredStd hk l
  have hcdf_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
      cdf (μ.map (noncentralChiSquaredStd k l)) (noncentralChiSquaredStd k l x) = cdf μ x := by
    rw [Measure.cdf_map _ _ (measurable_noncentralChiSquaredStd k l).aemeasurable, cdf_eq_real]
    congr 1
    ext z
    simp only [Set.mem_preimage, Set.mem_Iic, noncentralChiSquaredStd_def]
    exact (div_le_div_iff_of_pos_right hσ_pos).trans (sub_le_sub_iff_right _)
  rw [← hgauss_eq, kolmogorovSmirnovDist_def, kolmogorovSmirnovDist_def]
  congr 1
  ext r
  simp only [Set.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨k + l + σ * y, ?_⟩
    have hy : noncentralChiSquaredStd k l (k + l + σ * y) = y := by
      simp only [noncentralChiSquaredStd_def, σ]
      field_simp [hσ_pos.ne']
      ring
    conv_rhs => rw [← hy, hcdf_eq, hcdf_eq]
  · rintro ⟨x, rfl⟩
    refine ⟨noncentralChiSquaredStd k l x, ?_⟩
    rw [hcdf_eq, hcdf_eq]

/-- **Pointwise CDF approximation (unstandardized)**: for any fixed `k ≥ 0` and any `x : ℝ`,
`|cdf (noncentralChiSquaredMeasure k l) x -
cdf (gaussianReal (k + l) (2 * (k + 2 * l)).toNNReal) x| → 0` as `l : ℝ≥0 → ∞`. -/
theorem tendsto_cdf_noncentralChiSquared_sub_gaussianReal {k : ℝ} (hk : 0 ≤ k) (x : ℝ) :
    Tendsto
      (fun l : ℝ≥0 ↦ |cdf (noncentralChiSquaredMeasure k l) x -
        cdf (gaussianReal (k + l) (2 * (k + 2 * l)).toNNReal) x|)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun l ↦ ?_)
    (tendsto_kolmogorovSmirnovDist_noncentralChiSquared_gaussianReal hk)
  let _ := isProbabilityMeasure_noncentralChiSquaredMeasure hk l
  exact abs_cdf_sub_le_kolmogorovSmirnovDist
    (noncentralChiSquaredMeasure k l) (gaussianReal (k + l) (2 * (k + 2 * l)).toNNReal) x

end AsymptoticNormality

/-! ### 3. Active non-vacuity and sharpness witnesses -/

section Witnesses

/-- Active `[Nontrivial]` witness at `k = 2` degrees of freedom combining skewness convergence
to `0`, uniform Kolmogorov–Smirnov convergence to `gaussianReal 0 1`, and weak convergence
as noncentrality grows (`l n = n`). -/
theorem exists_nontrivial_noncentralChiSquared_limit_witness :
    Nontrivial ℝ ∧
      (∀ (n : ℕ),
        skewness id (noncentralChiSquaredMeasure 2 (n : ℝ≥0)) =
          2 ^ (3 / 2 : ℝ) * (2 + 3 * (n : ℝ)) / (2 + 2 * (n : ℝ)) ^ (3 / 2 : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ skewness id (noncentralChiSquaredMeasure 2 (n : ℝ≥0)))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ kolmogorovSmirnovDist
        ((noncentralChiSquaredMeasure 2 (n : ℝ≥0)).map (noncentralChiSquaredStd 2 (n : ℝ≥0)))
        (gaussianReal 0 1)) atTop (𝓝 0) ∧
      Tendsto
        (fun n : ℕ ↦ @Measure.toProbabilityMeasure ℝ _
          ((noncentralChiSquaredMeasure 2 (n : ℝ≥0)).map (noncentralChiSquaredStd 2 (n : ℝ≥0)))
          (isProbabilityMeasure_map_noncentralChiSquaredStd zero_le_two (n : ℝ≥0)))
        atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) := by
  have hk : (0 : ℝ) ≤ 2 := zero_le_two
  have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ) + 2 * ((n : ℝ≥0) : ℝ)) atTop atTop :=
    tendsto_const_nhds.add_atTop
      (Filter.Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop)
  refine ⟨inferInstance, fun n ↦ skewness_noncentralChiSquaredMeasure hk (n : ℝ≥0), ?_, ?_,
    tendsto_probabilityMeasure_noncentralChiSquaredStd_seq (fun _ ↦ hk) hlim⟩
  · exact (tendsto_skewness_noncentralChiSquaredMeasure hk).comp tendsto_natCast_atTop_atTop
  · exact (tendsto_kolmogorovSmirnovDist_noncentralChiSquaredStd hk).comp
      tendsto_natCast_atTop_atTop

/-- Sharpness counterexample: when both degree `k = 2` and noncentrality `l = 0` are held fixed
(so `k + 2 * l` does not diverge), the standardized law has skewness `2 ≠ 0` and fails to
converge weakly to `gaussianReal 0 1`. -/
theorem not_tendsto_noncentralChiSquaredStd_const :
    skewness id (noncentralChiSquaredMeasure 2 0) = 2 ∧
      ¬ Tendsto
        (fun _ : ℕ ↦ @Measure.toProbabilityMeasure ℝ _
          ((noncentralChiSquaredMeasure 2 0).map (noncentralChiSquaredStd 2 0))
          (isProbabilityMeasure_map_noncentralChiSquaredStd zero_le_two 0))
        atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) := by
  have hskew : skewness id (noncentralChiSquaredMeasure 2 0) = 2 := by
    rw [skewness_noncentralChiSquaredMeasure zero_le_two 0]
    simp only [NNReal.coe_zero, mul_zero, add_zero]
    exact mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos zero_lt_two _).ne'
  refine ⟨hskew, fun htend ↦ ?_⟩
  set p₀ : ProbabilityMeasure ℝ := @Measure.toProbabilityMeasure ℝ _
    ((noncentralChiSquaredMeasure 2 0).map (noncentralChiSquaredStd 2 0))
    (isProbabilityMeasure_map_noncentralChiSquaredStd zero_le_two 0)
  have hconst : (gaussianReal 0 1).toProbabilityMeasure = p₀ :=
    tendsto_nhds_unique htend tendsto_const_nhds
  have hmeas : gaussianReal 0 1 =
      (noncentralChiSquaredMeasure 2 0).map (noncentralChiSquaredStd 2 0) :=
    congrArg ProbabilityMeasure.toMeasure hconst
  have hskew_map : skewness id
      ((noncentralChiSquaredMeasure 2 0).map (noncentralChiSquaredStd 2 0)) = 2 := by
    have hvar : variance id (noncentralChiSquaredMeasure 2 0) = 4 := by
      rw [variance_id_noncentralChiSquaredMeasure zero_le_two]; norm_num
    have hmean : ∫ x : ℝ, x ∂noncentralChiSquaredMeasure 2 0 = 2 := by
      rw [integral_id_noncentralChiSquaredMeasure zero_le_two]; norm_num
    have hcm : centralMoment id 3 (noncentralChiSquaredMeasure 2 0) = 16 := by
      rw [centralMoment_three_noncentralChiSquaredMeasure zero_le_two 0]; norm_num
    have hstd_fn : noncentralChiSquaredStd 2 0 = fun x : ℝ ↦ (x - 2) / 2 := by
      funext x
      simp only [noncentralChiSquaredStd, NNReal.coe_zero, add_zero, mul_zero]
      rw [show (2 * 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    let _ := isProbabilityMeasure_noncentralChiSquaredMeasure zero_le_two 0
    have hmean_map : ∫ x : ℝ, x ∂((noncentralChiSquaredMeasure 2 0).map
        (noncentralChiSquaredStd 2 0)) = 0 := by
      change ∫ x : ℝ, id x ∂((noncentralChiSquaredMeasure 2 0).map
        (noncentralChiSquaredStd 2 0)) = 0
      rw [integral_map (measurable_noncentralChiSquaredStd 2 0).aemeasurable
        aestronglyMeasurable_id]
      simp_rw [id_eq, hstd_fn, sub_div]
      have hi : Integrable (fun x : ℝ ↦ x) (noncentralChiSquaredMeasure 2 0) :=
        integrable_id_noncentralChiSquaredMeasure 2 0
      rw [integral_sub (hi.div_const _) (integrable_const _), integral_div, hmean, integral_const,
        probReal_univ, smul_eq_mul, one_mul, div_self two_ne_zero, sub_self]
    have hvar_map : variance id
        ((noncentralChiSquaredMeasure 2 0).map (noncentralChiSquaredStd 2 0)) = 1 := by
      have hlaw : HasLaw (noncentralChiSquaredStd 2 0)
          ((noncentralChiSquaredMeasure 2 0).map (noncentralChiSquaredStd 2 0))
          (noncentralChiSquaredMeasure 2 0) :=
        ⟨(measurable_noncentralChiSquaredStd 2 0).aemeasurable, rfl⟩
      rw [← hlaw.variance_eq,
        show noncentralChiSquaredStd 2 0 = fun x : ℝ ↦ (2⁻¹ : ℝ) * x + (-1) from by
          funext x; rw [hstd_fn]; ring,
        variance_add_const (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ (2⁻¹ : ℝ) * x) _) _,
        variance_const_mul]
      change 2⁻¹ ^ 2 * variance id (noncentralChiSquaredMeasure 2 0) = 1
      rw [hvar]
      norm_num
    have hcm_map : centralMoment id 3
        ((noncentralChiSquaredMeasure 2 0).map (noncentralChiSquaredStd 2 0)) = 2 := by
      simp only [centralMoment, Pi.pow_apply, Pi.sub_apply, id_eq]
      rw [hmean_map]
      simp only [sub_zero]
      change ∫ x : ℝ, (fun y : ℝ ↦ y ^ 3) x ∂((noncentralChiSquaredMeasure 2 0).map
        (noncentralChiSquaredStd 2 0)) = 2
      rw [integral_map (measurable_noncentralChiSquaredStd 2 0).aemeasurable (by fun_prop)]
      simp_rw [hstd_fn, div_pow, show (2 : ℝ) ^ 3 = 8 by norm_num, div_eq_mul_inv,
        integral_mul_const]
      have h3' : ∫ x : ℝ, (x - 2) ^ 3 ∂noncentralChiSquaredMeasure 2 0 = 16 := by
        simpa [centralMoment, hmean] using hcm
      rw [h3']
      norm_num
    rw [skewness_def, hcm_map, hvar_map, Real.one_rpow, div_one]
  have hskew_gauss : skewness id (gaussianReal 0 1) = 0 := by
    rw [skewness_def, centralMoment]
    simp only [Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal, sub_zero]
    have hodd : ∫ x : ℝ, x ^ 3 ∂gaussianReal 0 1 = 0 := by
      have hneg : (gaussianReal (0 : ℝ) 1).map Neg.neg = gaussianReal 0 1 := by
        rw [show (Neg.neg : ℝ → ℝ) = fun x : ℝ ↦ (-1 : ℝ) * x by funext x; ring,
          gaussianReal_map_const_mul]
        simp
      have h1 : ∫ x : ℝ, (-x) ^ 3 ∂gaussianReal 0 1 = ∫ x : ℝ, x ^ 3 ∂gaussianReal 0 1 := by
        conv_rhs => rw [← hneg]
        rw [integral_map (by fun_prop) (by fun_prop)]
      have h2 : ∫ x : ℝ, (-x) ^ 3 ∂gaussianReal 0 1 = -∫ x : ℝ, x ^ 3 ∂gaussianReal 0 1 := by
        simp_rw [show ∀ x : ℝ, (-x) ^ 3 = -(x ^ 3) by intro x; ring, integral_neg]
      linarith
    rw [hodd, zero_div]
  rw [← hmeas, hskew_gauss] at hskew_map
  norm_num at hskew_map

end Witnesses

end ProbabilityTheory
