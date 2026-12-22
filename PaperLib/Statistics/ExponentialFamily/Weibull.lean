/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Statistics.ExponentialFamily.Basic
public import PaperLib.Probability.Distributions.MultivariateWeibull

/-!
# Multivariate Weibull Exponential Family Bridge

Connects the multivariate independent Weibull distribution
`ProbabilityTheory.multivariateWeibullMeasure` to the general canonical exponential family
infrastructure (`ProbabilityTheory.expFamilyMeasure`, `ProbabilityTheory.IsMinimalExpFamily`, and
`ProbabilityTheory.weightedExpFamilyLogLik`) on the open negative orthant `(-∞, 0)^d`.

## Main declarations

- Negative orthant domain: `ProbabilityTheory.weibullNegOrthant`,
  `ProbabilityTheory.weibullNegOrthant_def`, `ProbabilityTheory.mem_weibullNegOrthant_iff`,
  `ProbabilityTheory.isOpen_weibullNegOrthant`, `ProbabilityTheory.convex_weibullNegOrthant`,
  `ProbabilityTheory.weibullNaturalParam_mem_weibullNegOrthant`,
  `ProbabilityTheory.injOn_weibullNaturalParam`,
  `ProbabilityTheory.weibullNegOrthant_subset_naturalParamDomain`.
- Partition function, density, and measure bridge: `ProbabilityTheory.partitionFn_weibull_eq`,
  `ProbabilityTheory.logPartition_weibull_eq`, `ProbabilityTheory.expFamilyPDFReal_weibull_eq`,
  `ProbabilityTheory.expFamilyMeasure_weibull_eq`.
- Mean parameter, diagonal covariance, and minimality:
  `ProbabilityTheory.expFamilyMeanParam_weibull_eq`,
  `ProbabilityTheory.expFamilyMeanParam_weibull_naturalParam`,
  `ProbabilityTheory.expFamilyCovMatrix_weibull_eq`,
  `ProbabilityTheory.isMinimalExpFamily_weibull`.
- Reparameterized weighted maximum likelihood in scale parameters:
  `ProbabilityTheory.weibullWeightedLogLik`, `ProbabilityTheory.weibullWeightedLogLik_def`,
  `ProbabilityTheory.weibullWeightedLogLik_apply`,
  `ProbabilityTheory.isMaxOn_weibullWeightedLogLik_iff`,
  `ProbabilityTheory.unique_isMaxOn_weibullWeightedLogLik`,
  `ProbabilityTheory.existsUnique_isMaxOn_weibullWeightedLogLik`.
- Concrete three-dimensional witness: `ProbabilityTheory.witness_fin_three_weibullBridge`,
  `ProbabilityTheory.witness_fin_three_weibullWeightedMLE`.

## References

* Djemel Ziou, Issam Fakir, *Deriving Lehmer and H\"older means as maximum weighted likelihood
  estimates for the multivariate exponential family*, arXiv:2405.00964 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Filter Metric Set
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

open TauCeti.Probability

/-! ### Negative orthant natural parameter domain -/

section DomainAndPartition

/-- The open negative orthant `(-∞, 0)^d` in `Fin d → ℝ`. -/
def weibullNegOrthant (d : ℕ) : Set (Fin d → ℝ) := {η | ∀ j, η j < 0}

lemma weibullNegOrthant_def (d : ℕ) :
    weibullNegOrthant d = {η : Fin d → ℝ | ∀ j, η j < 0} := rfl

@[simp, grind =]
lemma mem_weibullNegOrthant_iff {d : ℕ} (η : Fin d → ℝ) :
    η ∈ weibullNegOrthant d ↔ ∀ j, η j < 0 := Iff.rfl

/-- The negative orthant `weibullNegOrthant d` is open in `Fin d → ℝ`. -/
theorem isOpen_weibullNegOrthant (d : ℕ) : IsOpen (weibullNegOrthant d) := by
  have hpi : weibullNegOrthant d = Set.univ.pi fun _ : Fin d ↦ Set.Iio (0 : ℝ) := by
    ext η
    simp
  rw [hpi]
  exact isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Iio

/-- The negative orthant `weibullNegOrthant d` is convex. -/
theorem convex_weibullNegOrthant (d : ℕ) : Convex ℝ (weibullNegOrthant d) := by
  intro η₀ hη₀ η₁ hη₁ u v hu hv huv j
  rw [mem_weibullNegOrthant_iff] at hη₀ hη₁
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases lt_or_eq_of_le hu with hu_pos | rfl
  · have h0 : u * η₀ j < 0 := mul_neg_of_pos_of_neg hu_pos (hη₀ j)
    have h1 : v * η₁ j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv (hη₁ j).le
    linarith
  · have hv_one : v = 1 := by linarith
    rw [hv_one, zero_mul, zero_add, one_mul]
    exact hη₁ j

/-- For strictly positive scale parameters `lam`, `weibullNaturalParam k lam` belongs to
`weibullNegOrthant d`. -/
lemma weibullNaturalParam_mem_weibullNegOrthant {d : ℕ} (k : Fin d → ℝ)
    {lam : Fin d → ℝ} (hlam : ∀ j, 0 < lam j) :
    weibullNaturalParam k lam ∈ weibullNegOrthant d :=
  (mem_weibullNegOrthant_iff _).mpr (weibullNaturalParam_neg k hlam)

private lemma exists_weibullNaturalParam_eq {d : ℕ} {k : Fin d → ℝ} (hk : ∀ j, 0 < k j)
    {η : Fin d → ℝ} (hη : η ∈ weibullNegOrthant d) :
    ∃ lam : Fin d → ℝ, (∀ j, 0 < lam j) ∧ weibullNaturalParam k lam = η := by
  refine ⟨fun j ↦ (-η j) ^ (-(1 / k j)), fun j ↦
    Real.rpow_pos_of_pos (neg_pos.mpr ((mem_weibullNegOrthant_iff η).mp hη j)) _, ?_⟩
  ext j
  have hpos : 0 < -η j := neg_pos.mpr ((mem_weibullNegOrthant_iff η).mp hη j)
  rw [weibullNaturalParam_apply, ← Real.rpow_mul hpos.le]
  have hexp : -(1 / k j) * -k j = 1 := by
    have hne : k j ≠ 0 := (hk j).ne'
    field_simp
  rw [hexp, Real.rpow_one, neg_neg]

/-- Injectivity of `weibullNaturalParam k` on the positive orthant `{lam | ∀ j, 0 < lam j}` when
all shape parameters `k j` are strictly positive. -/
theorem injOn_weibullNaturalParam {d : ℕ} {k : Fin d → ℝ} (hk : ∀ j, 0 < k j) :
    Set.InjOn (weibullNaturalParam k) {lam | ∀ j, 0 < lam j} := by
  intro lam₁ hlam₁ lam₂ hlam₂ heq
  ext j
  have hj : -(lam₁ j ^ (-k j)) = -(lam₂ j ^ (-k j)) := by
    simpa only [weibullNaturalParam_apply] using congrFun heq j
  have hpow : lam₁ j ^ (-k j) = lam₂ j ^ (-k j) := neg_inj.mp hj
  have h1 : 0 < lam₁ j := hlam₁ j
  have h2 : 0 < lam₂ j := hlam₂ j
  have hexp : -k j * -(1 / k j) = 1 := by
    have hne : k j ≠ 0 := (hk j).ne'
    field_simp
  calc lam₁ j = lam₁ j ^ (-k j * -(1 / k j)) := by rw [hexp, Real.rpow_one]
    _ = (lam₁ j ^ (-k j)) ^ (-(1 / k j)) := Real.rpow_mul h1.le (-k j) (-(1 / k j))
    _ = (lam₂ j ^ (-k j)) ^ (-(1 / k j)) := by rw [hpow]
    _ = lam₂ j ^ (-k j * -(1 / k j)) := (Real.rpow_mul h2.le (-k j) (-(1 / k j))).symm
    _ = lam₂ j := by rw [hexp, Real.rpow_one]

/-- Closed-form evaluation of `partitionFn volume (weibullBaseA k) (weibullSuffStat k) η` on the
negative orthant `weibullNegOrthant d`. -/
theorem partitionFn_weibull_eq {d : ℕ} {k : Fin d → ℝ} (hk : ∀ j, 0 < k j)
    {η : Fin d → ℝ} (hη : η ∈ weibullNegOrthant d) :
    partitionFn volume (weibullBaseA k) (weibullSuffStat k) η =
      Real.exp (weibullLogPartition k η) := by
  rw [partitionFn_apply]
  exact integral_weibullBaseA_mul_exp_eq hk ((mem_weibullNegOrthant_iff η).mp hη)

/-- When all shape parameters are strictly positive, the open negative orthant `weibullNegOrthant d`
is contained in `naturalParamDomain volume (weibullBaseA k) (weibullSuffStat k)`. -/
theorem weibullNegOrthant_subset_naturalParamDomain {d : ℕ} {k : Fin d → ℝ}
    (hk : ∀ j, 0 < k j) :
    weibullNegOrthant d ⊆ naturalParamDomain volume (weibullBaseA k) (weibullSuffStat k) := by
  intro η hη
  rw [mem_naturalParamDomain_iff]
  set Z : ℝ := Real.exp (weibullLogPartition k η)
  have hZ_pos : 0 < Z := Real.exp_pos _
  have hpart : partitionFn volume (weibullBaseA k) (weibullSuffStat k) η = Z :=
    partitionFn_weibull_eq hk hη
  refine ⟨?_, hpart ▸ hZ_pos⟩
  have hint_norm :
      Integrable (fun x ↦ Z⁻¹ * expFamilyIntegrand (weibullBaseA k) (weibullSuffStat k) η x)
        volume := by
    have h_int1 :
        ∫ x, Z⁻¹ * expFamilyIntegrand (weibullBaseA k) (weibullSuffStat k) η x = 1 := by
      rw [integral_const_mul, ← partitionFn_apply, hpart, inv_mul_cancel₀ hZ_pos.ne']
    exact integrable_of_integral_eq_one h_int1
  have h_eq : expFamilyIntegrand (weibullBaseA k) (weibullSuffStat k) η =
      fun x ↦ Z * (Z⁻¹ * expFamilyIntegrand (weibullBaseA k) (weibullSuffStat k) η x) := by
    ext x
    rw [← mul_assoc, mul_inv_cancel₀ hZ_pos.ne', one_mul]
  rw [h_eq]
  exact hint_norm.const_mul Z

/-- On `weibullNegOrthant d`, `logPartition volume (weibullBaseA k) (weibullSuffStat k) η` equals
`weibullLogPartition k η`. -/
theorem logPartition_weibull_eq {d : ℕ} {k : Fin d → ℝ} (hk : ∀ j, 0 < k j)
    {η : Fin d → ℝ} (hη : η ∈ weibullNegOrthant d) :
    logPartition volume (weibullBaseA k) (weibullSuffStat k) η = weibullLogPartition k η := by
  rw [logPartition_apply, partitionFn_weibull_eq hk hη, Real.log_exp]

end DomainAndPartition

/-! ### Measure identification, moments, covariance, and minimality -/

section MeasureMomentsMinimality

/-- Pointwise density identity between `expFamilyPDFReal volume (weibullBaseA k) (weibullSuffStat k)
(weibullNaturalParam k lam)` and `multivariateWeibullPDFReal k lam` on `Fin d → ℝ`. -/
theorem expFamilyPDFReal_weibull_eq {d : ℕ} {k lam : Fin d → ℝ}
    (hk : ∀ j, 0 < k j) (hlam : ∀ j, 0 < lam j) (x : Fin d → ℝ) :
    expFamilyPDFReal volume (weibullBaseA k) (weibullSuffStat k)
      (weibullNaturalParam k lam) x = multivariateWeibullPDFReal k lam x := by
  by_cases hx : ∀ j, 0 < x j
  · rw [expFamilyPDFReal_apply,
      logPartition_weibull_eq hk (weibullNaturalParam_mem_weibullNegOrthant k hlam)]
    exact (multivariateWeibullPDFReal_eq_expForm hk hlam hx).symm
  · have hbase : weibullBaseA k x = 0 := by simp [weibullBaseA_apply, hx]
    obtain ⟨j₀, hj₀⟩ := not_forall.mp hx
    have hpdf0 : weibullPDFReal (k j₀) (lam j₀) (x j₀) = 0 :=
      weibullPDFReal_of_nonpos (not_lt.mp hj₀) (k j₀) (lam j₀)
    have hmpdf0 : multivariateWeibullPDFReal k lam x = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) hpdf0
    rw [expFamilyPDFReal_apply, hbase, zero_mul, hmpdf0]

/-- For strictly positive shape and scale vectors `k` and `lam`, the canonical exponential-family
measure at `weibullNaturalParam k lam` equals `multivariateWeibullMeasure k lam`. -/
theorem expFamilyMeasure_weibull_eq {d : ℕ} {k lam : Fin d → ℝ}
    (hk : ∀ j, 0 < k j) (hlam : ∀ j, 0 < lam j) :
    expFamilyMeasure volume (weibullBaseA k) (weibullSuffStat k) (weibullNaturalParam k lam) =
      multivariateWeibullMeasure k lam := by
  rw [expFamilyMeasure_def, multivariateWeibullMeasure_eq_withDensity]
  congr 1
  ext x
  rw [expFamilyPDFReal_weibull_eq hk hlam x, multivariateWeibullPDF_eq_ofReal]

/-- On `weibullNegOrthant d`, the `j`-th mean parameter of the fixed-shape multivariate Weibull
exponential family equals `-1 / η j`. -/
theorem expFamilyMeanParam_weibull_eq {d : ℕ} {k : Fin d → ℝ} (hk : ∀ j, 0 < k j)
    {η : Fin d → ℝ} (hη : η ∈ weibullNegOrthant d) (j : Fin d) :
    expFamilyMeanParam volume (weibullBaseA k) (weibullSuffStat k) η j = -1 / η j := by
  have hderiv_exp := partialDeriv_logPartition_eq_meanParam
    (measurable_weibullBaseA k) (weibullBaseA_nonneg k) (measurable_weibullSuffStat k)
    (isOpen_weibullNegOrthant d) (weibullNegOrthant_subset_naturalParamDomain hk) hη j
  have hη_neg : ∀ m, η m < 0 := (mem_weibullNegOrthant_iff η).mp hη
  have hderiv_weibull := partialDeriv_weibullLogPartition k hη_neg j
  have hev : (fun t ↦ logPartition volume (weibullBaseA k) (weibullSuffStat k)
      (Function.update η j t)) =ᶠ[𝓝 (η j)]
      fun t ↦ weibullLogPartition k (Function.update η j t) := by
    filter_upwards [Iio_mem_nhds (hη_neg j)] with t ht
    have ht_mem : Function.update η j t ∈ weibullNegOrthant d := by
      intro m
      by_cases hm : m = j
      · subst hm
        simpa using ht
      · simp [hm, hη_neg m]
    exact logPartition_weibull_eq hk ht_mem
  exact (hderiv_exp.congr_of_eventuallyEq hev.symm).unique hderiv_weibull

/-- At `η = weibullNaturalParam k lam` with `∀ j, 0 < lam j`, the `j`-th mean parameter equals
`lam j ^ k j`. -/
theorem expFamilyMeanParam_weibull_naturalParam {d : ℕ} {k lam : Fin d → ℝ}
    (hk : ∀ j, 0 < k j) (hlam : ∀ j, 0 < lam j) (j : Fin d) :
    expFamilyMeanParam volume (weibullBaseA k) (weibullSuffStat k)
      (weibullNaturalParam k lam) j = lam j ^ k j := by
  rw [expFamilyMeanParam_weibull_eq hk (weibullNaturalParam_mem_weibullNegOrthant k hlam) j,
    neg_one_div_weibullNaturalParam k hlam j]

/-- On `weibullNegOrthant d`, the covariance matrix of the fixed-shape multivariate Weibull
exponential family is diagonal with `(i, j)`-entry `if i = j then 1 / η j ^ 2 else 0`. -/
theorem expFamilyCovMatrix_weibull_eq {d : ℕ} {k : Fin d → ℝ} (hk : ∀ j, 0 < k j)
    {η : Fin d → ℝ} (hη : η ∈ weibullNegOrthant d) (i j : Fin d) :
    expFamilyCovMatrix volume (weibullBaseA k) (weibullSuffStat k) η i j =
      if i = j then 1 / η j ^ 2 else 0 := by
  have hderiv_cov := partialDeriv_expFamilyMeanParam_eq_cov
    (measurable_weibullBaseA k) (weibullBaseA_nonneg k) (measurable_weibullSuffStat k)
    (isOpen_weibullNegOrthant d) (weibullNegOrthant_subset_naturalParamDomain hk) hη i j
  have hη_neg : ∀ m, η m < 0 := (mem_weibullNegOrthant_iff η).mp hη
  have hev : (fun t ↦ expFamilyMeanParam volume (weibullBaseA k) (weibullSuffStat k)
      (Function.update η i t) j) =ᶠ[𝓝 (η i)]
      fun t ↦ -1 / Function.update η i t j := by
    filter_upwards [Iio_mem_nhds (hη_neg i)] with t ht
    have ht_mem : Function.update η i t ∈ weibullNegOrthant d := by
      intro m
      by_cases hm : m = i
      · subst hm
        simpa using ht
      · simp [hm, hη_neg m]
    exact expFamilyMeanParam_weibull_eq hk ht_mem j
  by_cases hij : i = j
  · subst hij
    have hev' : (fun t ↦ expFamilyMeanParam volume (weibullBaseA k) (weibullSuffStat k)
        (Function.update η i t) i) =ᶠ[𝓝 (η i)] fun t : ℝ ↦ -1 / t :=
      hev.mono fun t ht ↦ by simpa using ht
    have hinv : HasDerivAt (fun t : ℝ ↦ -1 / t) (1 / η i ^ 2) (η i) := by
      have hne : η i ≠ 0 := (hη_neg i).ne
      have h0 : HasDerivAt (fun t : ℝ ↦ -t⁻¹) (-(-(η i ^ 2)⁻¹)) (η i) :=
        (hasDerivAt_inv hne).neg
      have hfun : (fun t : ℝ ↦ -t⁻¹) = fun t : ℝ ↦ -1 / t := by
        ext t
        ring
      rw [hfun] at h0
      refine h0.congr_deriv ?_
      field_simp
    simp only [↓reduceIte]
    exact (hderiv_cov.congr_of_eventuallyEq hev'.symm).unique hinv
  · have hev' : (fun t ↦ expFamilyMeanParam volume (weibullBaseA k) (weibullSuffStat k)
        (Function.update η i t) j) =ᶠ[𝓝 (η i)] fun _ : ℝ ↦ -1 / η j :=
      hev.mono fun t ht ↦ by simpa [Function.update_of_ne (Ne.symm hij)] using ht
    simp only [hij, ↓reduceIte]
    exact (hderiv_cov.congr_of_eventuallyEq hev'.symm).unique (hasDerivAt_const (η i) (-1 / η j))

/-- The fixed-shape multivariate independent Weibull exponential family is minimal on
`weibullNegOrthant d` whenever all shape parameters are strictly positive. -/
theorem isMinimalExpFamily_weibull {d : ℕ} {k : Fin d → ℝ} (hk : ∀ j, 0 < k j) :
    IsMinimalExpFamily volume (weibullBaseA k) (weibullSuffStat k) (weibullNegOrthant d) := by
  rw [isMinimalExpFamily_iff]
  intro η hη y ⟨c, hc⟩
  obtain ⟨lam, hlam, hnat⟩ := exists_weibullNaturalParam_eq hk hη
  rw [← hnat, expFamilyMeasure_weibull_eq hk hlam] at hc
  exact weibullSuffStat_affine_indep hk hlam hc

end MeasureMomentsMinimality

/-! ### Reparameterized weighted maximum likelihood in scale parameters -/

section WeightedMLE

/-- Reparameterized weighted log-likelihood for the fixed-shape multivariate independent Weibull
family in terms of the scale parameter vector `lam : Fin d → ℝ`. -/
noncomputable def weibullWeightedLogLik {ι : Type*} {d : ℕ} (k : Fin d → ℝ) (w : ι → ℝ)
    (x : ι → Fin d → ℝ) (s : Finset ι) (lam : Fin d → ℝ) : ℝ :=
  weightedExpFamilyLogLik volume (weibullBaseA k) (weibullSuffStat k) w x s
    (weibullNaturalParam k lam)

lemma weibullWeightedLogLik_def {ι : Type*} {d : ℕ} (k : Fin d → ℝ) (w : ι → ℝ)
    (x : ι → Fin d → ℝ) (s : Finset ι) :
    weibullWeightedLogLik k w x s = fun lam ↦
      weightedExpFamilyLogLik volume (weibullBaseA k) (weibullSuffStat k) w x s
        (weibullNaturalParam k lam) := rfl

@[simp, grind =]
lemma weibullWeightedLogLik_apply {ι : Type*} {d : ℕ} (k : Fin d → ℝ) (w : ι → ℝ)
    (x : ι → Fin d → ℝ) (s : Finset ι) (lam : Fin d → ℝ) :
    weibullWeightedLogLik k w x s lam =
      weightedExpFamilyLogLik volume (weibullBaseA k) (weibullSuffStat k) w x s
        (weibullNaturalParam k lam) := rfl

private lemma isMaxOn_weibullWeightedLogLik_iff_naturalParam {ι : Type*} {d : ℕ}
    {k : Fin d → ℝ} (hk : ∀ j, 0 < k j) (w : ι → ℝ) (x : ι → Fin d → ℝ) (s : Finset ι)
    {lam : Fin d → ℝ} :
    IsMaxOn (weibullWeightedLogLik k w x s) {lam' | ∀ j, 0 < lam' j} lam ↔
      IsMaxOn (weightedExpFamilyLogLik volume (weibullBaseA k) (weibullSuffStat k) w x s)
        (weibullNegOrthant d) (weibullNaturalParam k lam) := by
  constructor
  · intro hmax η hη
    obtain ⟨lam', hlam', hnat⟩ := exists_weibullNaturalParam_eq hk hη
    rw [← hnat]
    exact hmax hlam'
  · intro hmax lam' hlam'
    exact hmax (weibullNaturalParam_mem_weibullNegOrthant k hlam')

private lemma weighted_shape_moment_pos {ι : Type*} {d : ℕ} (k : Fin d → ℝ) (w : ι → ℝ)
    (x : ι → Fin d → ℝ) (s : Finset ι) (hw : ∀ i ∈ s, 0 ≤ w i) (hW : 0 < ∑ i ∈ s, w i)
    (hx : ∀ i ∈ s, ∀ j, 0 < x i j) (j : Fin d) :
    0 < (∑ i ∈ s, w i * x i j ^ k j) / ∑ i ∈ s, w i := by
  have hex : ∃ i₀ ∈ s, 0 < w i₀ := by
    by_contra! hle
    have hsum : ∑ i ∈ s, w i ≤ 0 := Finset.sum_nonpos hle
    linarith
  obtain ⟨i₀, hi₀, hw_pos⟩ := hex
  have hterm_pos : 0 < w i₀ * x i₀ j ^ k j :=
    mul_pos hw_pos (Real.rpow_pos_of_pos (hx i₀ hi₀ j) (k j))
  have hterm_nn : ∀ i ∈ s, 0 ≤ w i * x i j ^ k j :=
    fun i hi ↦ mul_nonneg (hw i hi) (Real.rpow_nonneg (hx i hi j).le (k j))
  have hnum_pos : 0 < ∑ i ∈ s, w i * x i j ^ k j :=
    lt_of_lt_of_le hterm_pos (Finset.single_le_sum hterm_nn hi₀)
  exact div_pos hnum_pos hW

/-- Closed-form characterization of weighted maximum likelihood scale parameters for the
fixed-shape multivariate independent Weibull family: under nonnegative weights with positive total
weight and positive observations, `lam` with `∀ j, 0 < lam j` maximizes `weibullWeightedLogLik`
over `{lam' | ∀ j, 0 < lam' j}` if and only if
`∀ j, lam j = ((∑ i ∈ s, w i * x i j ^ k j) / ∑ i ∈ s, w i) ^ (1 / k j)`. -/
theorem isMaxOn_weibullWeightedLogLik_iff {ι : Type*} {d : ℕ} {k : Fin d → ℝ}
    (hk : ∀ j, 0 < k j) (w : ι → ℝ) (x : ι → Fin d → ℝ) (s : Finset ι)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hW : 0 < ∑ i ∈ s, w i) (hx : ∀ i ∈ s, ∀ j, 0 < x i j)
    {lam : Fin d → ℝ} (hlam : ∀ j, 0 < lam j) :
    IsMaxOn (weibullWeightedLogLik k w x s) {lam' | ∀ j, 0 < lam' j} lam ↔
      ∀ j, lam j = ((∑ i ∈ s, w i * x i j ^ k j) / ∑ i ∈ s, w i) ^ (1 / k j) := by
  rw [isMaxOn_weibullWeightedLogLik_iff_naturalParam hk w x s,
    isMaxOn_weightedExpFamilyLogLik_iff_meanParam_eq (measurable_weibullBaseA k)
      (weibullBaseA_nonneg k) (measurable_weibullSuffStat k) (isOpen_weibullNegOrthant d)
      (convex_weibullNegOrthant d) (weibullNegOrthant_subset_naturalParamDomain hk) w x s hW
      (weibullNaturalParam_mem_weibullNegOrthant k hlam)]
  rw [funext_iff]
  refine forall_congr' fun j ↦ ?_
  rw [expFamilyMeanParam_weibull_naturalParam hk hlam j]
  simp_rw [weibullSuffStat_apply]
  set R : ℝ := (∑ i ∈ s, w i * x i j ^ k j) / ∑ i ∈ s, w i
  have hR_pos : 0 < R := weighted_shape_moment_pos k w x s hw hW hx j
  have hkj_ne : k j ≠ 0 := (hk j).ne'
  constructor
  · intro heq
    calc lam j = lam j ^ (k j * (1 / k j)) := by
          rw [mul_one_div_cancel hkj_ne, Real.rpow_one]
      _ = (lam j ^ k j) ^ (1 / k j) := Real.rpow_mul (hlam j).le (k j) (1 / k j)
      _ = R ^ (1 / k j) := by rw [heq]
  · intro heq
    calc lam j ^ k j = (R ^ (1 / k j)) ^ k j := by rw [heq]
      _ = R ^ ((1 / k j) * k j) := (Real.rpow_mul hR_pos.le (1 / k j) (k j)).symm
      _ = R := by rw [one_div_mul_cancel hkj_ne, Real.rpow_one]

/-- Uniqueness of the weighted maximum likelihood scale parameter vector on
`{lam' | ∀ j, 0 < lam' j}` when `∀ j, 0 < k j` and `0 < ∑ i ∈ s, w i`. -/
theorem unique_isMaxOn_weibullWeightedLogLik {ι : Type*} {d : ℕ} {k : Fin d → ℝ}
    (hk : ∀ j, 0 < k j) (w : ι → ℝ) (x : ι → Fin d → ℝ) (s : Finset ι)
    (hW : 0 < ∑ i ∈ s, w i) {lam₁ lam₂ : Fin d → ℝ}
    (hlam₁ : ∀ j, 0 < lam₁ j) (hlam₂ : ∀ j, 0 < lam₂ j)
    (hmax₁ : IsMaxOn (weibullWeightedLogLik k w x s) {lam' | ∀ j, 0 < lam' j} lam₁)
    (hmax₂ : IsMaxOn (weibullWeightedLogLik k w x s) {lam' | ∀ j, 0 < lam' j} lam₂) :
    lam₁ = lam₂ := by
  have hnat₁ := (isMaxOn_weibullWeightedLogLik_iff_naturalParam hk w x s).mp hmax₁
  have hnat₂ := (isMaxOn_weibullWeightedLogLik_iff_naturalParam hk w x s).mp hmax₂
  have heq_nat : weibullNaturalParam k lam₁ = weibullNaturalParam k lam₂ :=
    unique_isMaxOn_weightedExpFamilyLogLik_of_minimal (measurable_weibullBaseA k)
      (weibullBaseA_nonneg k) (measurable_weibullSuffStat k) (isOpen_weibullNegOrthant d)
      (convex_weibullNegOrthant d) (weibullNegOrthant_subset_naturalParamDomain hk)
      (isMinimalExpFamily_weibull hk) w x s hW
      (weibullNaturalParam_mem_weibullNegOrthant k hlam₁)
      (weibullNaturalParam_mem_weibullNegOrthant k hlam₂) hnat₁ hnat₂
  exact injOn_weibullNaturalParam hk hlam₁ hlam₂ heq_nat

/-- Existence and uniqueness of the weighted maximum likelihood scale parameter vector on
`{lam' | ∀ j, 0 < lam' j}` under nonnegative weights with positive sum and positive
observations. -/
theorem existsUnique_isMaxOn_weibullWeightedLogLik {ι : Type*} {d : ℕ} {k : Fin d → ℝ}
    (hk : ∀ j, 0 < k j) (w : ι → ℝ) (x : ι → Fin d → ℝ) (s : Finset ι)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hW : 0 < ∑ i ∈ s, w i) (hx : ∀ i ∈ s, ∀ j, 0 < x i j) :
    ∃! lam : Fin d → ℝ, (∀ j, 0 < lam j) ∧
      IsMaxOn (weibullWeightedLogLik k w x s) {lam' | ∀ j, 0 < lam' j} lam := by
  let lam_hat : Fin d → ℝ := fun j ↦ ((∑ i ∈ s, w i * x i j ^ k j) / ∑ i ∈ s, w i) ^ (1 / k j)
  have hlam_hat : ∀ j, 0 < lam_hat j :=
    fun j ↦ Real.rpow_pos_of_pos (weighted_shape_moment_pos k w x s hw hW hx j) _
  refine ⟨lam_hat, ⟨hlam_hat, (isMaxOn_weibullWeightedLogLik_iff hk w x s hw hW hx hlam_hat).mpr
    (fun _ ↦ rfl)⟩, ?_⟩
  intro lam ⟨hlam, hmax⟩
  exact unique_isMaxOn_weibullWeightedLogLik hk w x s hW hlam hlam_hat hmax
    ((isMaxOn_weibullWeightedLogLik_iff hk w x s hw hW hx hlam_hat).mpr (fun _ ↦ rfl))

end WeightedMLE

/-! ### Concrete three-dimensional witnesses -/

section ConcreteWitness

private lemma witness_k_pos : ∀ j : Fin 3, 0 < (![1, 2, 3] : Fin 3 → ℝ) j := by
  intro j
  fin_cases j <;> norm_num

private lemma witness_lam_pos : ∀ j : Fin 3, 0 < (![2, 3, 5] : Fin 3 → ℝ) j := by
  intro j
  fin_cases j <;> norm_num

/-- Concrete `d = 3` bridge witness for `k = ![1, 2, 3]` and `lam = ![2, 3, 5]`: measure
identification, mean parameter vector `![2, 9, 125]`, diagonal covariance entries, and
minimality on `weibullNegOrthant 3`. -/
theorem witness_fin_three_weibullBridge :
    let k : Fin 3 → ℝ := ![1, 2, 3]
    let lam : Fin 3 → ℝ := ![2, 3, 5]
    let η : Fin 3 → ℝ := weibullNaturalParam k lam
    expFamilyMeasure volume (weibullBaseA k) (weibullSuffStat k) η =
      multivariateWeibullMeasure k lam ∧
    expFamilyMeanParam volume (weibullBaseA k) (weibullSuffStat k) η = ![2, 9, 125] ∧
    expFamilyCovMatrix volume (weibullBaseA k) (weibullSuffStat k) η 0 0 = 4 ∧
    expFamilyCovMatrix volume (weibullBaseA k) (weibullSuffStat k) η 1 1 = 81 ∧
    expFamilyCovMatrix volume (weibullBaseA k) (weibullSuffStat k) η 2 2 = 15625 ∧
    expFamilyCovMatrix volume (weibullBaseA k) (weibullSuffStat k) η 0 1 = 0 ∧
    IsMinimalExpFamily volume (weibullBaseA k) (weibullSuffStat k) (weibullNegOrthant 3) := by
  have hk := witness_k_pos
  have hlam := witness_lam_pos
  have hη := weibullNaturalParam_mem_weibullNegOrthant ![1, 2, 3] hlam
  refine ⟨expFamilyMeasure_weibull_eq hk hlam, ?_, ?_, ?_, ?_, ?_,
    isMinimalExpFamily_weibull hk⟩
  · ext j
    rw [expFamilyMeanParam_weibull_naturalParam hk hlam j]
    fin_cases j <;> norm_num
  · rw [expFamilyCovMatrix_weibull_eq hk hη 0 0]
    simp [weibullNaturalParam_apply]
    norm_num
  · rw [expFamilyCovMatrix_weibull_eq hk hη 1 1]
    simp [weibullNaturalParam_apply]
    norm_num
  · rw [expFamilyCovMatrix_weibull_eq hk hη 2 2]
    simp [weibullNaturalParam_apply]
    norm_num
  · rw [expFamilyCovMatrix_weibull_eq hk hη 0 1]
    simp

/-- Concrete `d = 3` weighted MLE witness with two observations `![1, 2, 2]` and `![3, 4, 4]` and
weights `![1, 3]`: the unique positive maximizer of `weibullWeightedLogLik` is
`![5 / 2, √13, (50 : ℝ) ^ (1 / 3 : ℝ)]`. -/
theorem witness_fin_three_weibullWeightedMLE :
    let k : Fin 3 → ℝ := ![1, 2, 3]
    let w : Fin 2 → ℝ := ![1, 3]
    let x : Fin 2 → Fin 3 → ℝ := ![![1, 2, 2], ![3, 4, 4]]
    let lam_hat : Fin 3 → ℝ := ![5 / 2, √13, (50 : ℝ) ^ (1 / 3 : ℝ)]
    IsMaxOn (weibullWeightedLogLik k w x Finset.univ) {lam' | ∀ j, 0 < lam' j} lam_hat := by
  have hk := witness_k_pos
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ (![1, 3] : Fin 2 → ℝ) i := by
    intro i _
    fin_cases i <;> norm_num
  have hW : 0 < ∑ i ∈ (Finset.univ : Finset (Fin 2)), (![1, 3] : Fin 2 → ℝ) i := by
    norm_num [Fin.sum_univ_two]
  have hx : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ j : Fin 3,
      0 < (![![1, 2, 2], ![3, 4, 4]] : Fin 2 → Fin 3 → ℝ) i j := by
    intro i _ j
    fin_cases i <;> fin_cases j <;> norm_num
  have hlam : ∀ j : Fin 3, 0 < (![5 / 2, √13, (50 : ℝ) ^ (1 / 3 : ℝ)] : Fin 3 → ℝ) j := by
    intro j
    fin_cases j
    · norm_num
    · exact Real.sqrt_pos.mpr (by norm_num)
    · exact Real.rpow_pos_of_pos (by norm_num) _
  rw [isMaxOn_weibullWeightedLogLik_iff hk _ _ Finset.univ hw hW hx hlam]
  intro j
  fin_cases j
  · simp [Fin.sum_univ_two]
    norm_num
  · simp [Fin.sum_univ_two, Real.sqrt_eq_rpow]
    norm_num
  · simp [Fin.sum_univ_two]
    norm_num

end ConcreteWitness

end ProbabilityTheory
