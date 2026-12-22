module

public import PaperLib.Probability.Distributions.PanjerRecursion
public import PaperLib.Probability.Distributions.SizeBias
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.Probability.Distributions.Poisson.Mixed.Basic

import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral

/-!
# Shifted Count Size Biasing, Discrete Weak Convergence, and Truncation Limits

Asymptotic, generating-function, and weak-convergence theory for discrete count laws on `ℕ` and
`ProbabilityMeasure ℕ`:
- **Shifted count size biasing** (`ProbabilityTheory.shiftedNatSizeBias`): pushing
  `natSizeBias μ` along `Nat.pred`, normalizing `X* - 1`, computing the mixed-Poisson PGF without
  finiteness of `ρ`, and proving continuity under mass plus positive-mean convergence.
- **PGF remainder bounds & 5-way weak convergence over arbitrary filters**:
  `tfae_tendsto_probabilityMeasure_nat` proves equivalence of weak convergence, `tvDist → 0`,
  singleton mass convergence, upper-tail convergence on `Set.Ici k`, and PGF convergence on `(0, 1)`
  over **any** filter `l`, plus `MeasureTheory.TendstoInDistribution` bridges.
- **Compound count, mixed-Poisson, and compound-Poisson PGFs & continuity**:
  PGF composition and joint continuity over upstream
  `MeasureTheory.Measure.pgf_convolutionPower_of_abs_le_one`
  (`TauCeti.Probability.GeneratingFunction`).
- **First-moment tightness, two-stage `EReal` truncation squeeze, and witnesses**: uniform
  first-moment bounds prevent mass loss, and general `EReal` squeezes control truncated tails.

## Main declarations

- `ProbabilityTheory.shiftedNatSizeBias`, `ProbabilityTheory.shiftedNatSizeBias_poissonMeasure`,
  `ProbabilityTheory.pgf_shiftedNatSizeBias_mixedPoissonMeasure`,
  `ProbabilityTheory.tendsto_shiftedNatSizeBias`,
  `ProbabilityTheory.tendsto_tvDist_shiftedNatSizeBias`.
- `ProbabilityTheory.pgf_sub_sum_range_div_pow_sub_real_singleton`,
  `ProbabilityTheory.tendsto_real_singleton_of_tendsto_pgf_Ioo`,
  `ProbabilityTheory.tvDist_le_two_mul_finset_sum_abs_add`,
  `ProbabilityTheory.tfae_tendsto_probabilityMeasure_nat`,
  `ProbabilityTheory.tendstoInDistribution_nat_iff_forall_tendsto_probReal_singleton`,
  `ProbabilityTheory.tendstoInDistribution_nat_iff_forall_tendsto_probReal_Ici`,
  `ProbabilityTheory.tendstoInDistribution_nat_of_tendsto_pgf_Ioo`.
- `ProbabilityTheory.pgf_compoundCountMeasure_of_abs_le_one`,
  `ProbabilityTheory.pgf_compoundPoissonMeasure_of_abs_le_one`,
  `ProbabilityTheory.tendsto_poissonMeasure`,
  `ProbabilityTheory.tendsto_mixedPoissonMeasure_of_tendsto_laplace`,
  `ProbabilityTheory.tendsto_compoundCountMeasure`,
  `ProbabilityTheory.tendsto_compoundPoissonMeasure`.
- `ProbabilityTheory.isProbabilityMeasure_of_tendsto_real_singleton_of_integral_le`,
  `ProbabilityTheory.tendsto_of_eventually_truncation_sandwich`,
  `ProbabilityTheory.tendsto_measureReal_of_truncation_sandwich_family`,
  `ProbabilityTheory.tendsto_measureReal_of_truncation_sandwich`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set BoundedContinuousFunction
open PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal NNReal Nat Topology

namespace ProbabilityTheory

/-! ### Private summation and bounded-power helpers -/

private lemma hasSum_measureReal_singleton (μ : Measure ℕ) [IsFiniteMeasure μ] :
    HasSum (fun k : ℕ ↦ μ.real {k}) (μ.real Set.univ) := by
  simpa only [TauCeti.Probability.pgf_one, one_pow, mul_one] using
    TauCeti.Probability.hasSum_pgf μ (t := 1) (by norm_num)

private lemma hasSum_measureReal_singleton_prob (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    HasSum (fun k : ℕ ↦ μ.real {k}) 1 := by
  simpa only [probReal_univ] using hasSum_measureReal_singleton μ

private noncomputable def bcfPow {t : ℝ} (ht : |t| ≤ 1) : ℕ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfDiscrete (fun k : ℕ ↦ t ^ k) 2 fun j k ↦ by
    have hle (n : ℕ) : |t ^ n| ≤ 1 := by simpa only [abs_pow] using pow_le_one₀ (abs_nonneg t) ht
    rw [Real.dist_eq]; linarith [abs_sub (t ^ j) (t ^ k), hle j, hle k]

private lemma integral_bcfPow {t : ℝ} (ht : |t| ≤ 1) (μ : Measure ℕ) :
    ∫ k : ℕ, bcfPow ht k ∂μ = TauCeti.Probability.pgf id μ t := by
  rw [TauCeti.Probability.pgf_def]; rfl

/-! ### Shifted count size biasing -/

/-- Shifted count size-biased measure of `μ : Measure ℕ`, pushing `natSizeBias μ` along `Nat.pred`
(modeling `X* - 1` when `0 < m₁(μ) < ∞`, totalized to `0` otherwise). -/
noncomputable def shiftedNatSizeBias (μ : Measure ℕ) : Measure ℕ := (natSizeBias μ).map Nat.pred

/-- Definitional unfolding of `ProbabilityTheory.shiftedNatSizeBias`. -/
lemma shiftedNatSizeBias_def (μ : Measure ℕ) :
    shiftedNatSizeBias μ = (natSizeBias μ).map Nat.pred := rfl

/-- At every `j : ℕ`, `shiftedNatSizeBias μ {j} = natSizeBias μ {j + 1}`. -/
@[simp, grind =]
theorem shiftedNatSizeBias_singleton (μ : Measure ℕ) (j : ℕ) :
    shiftedNatSizeBias μ {j} = natSizeBias μ {j + 1} := by
  rw [shiftedNatSizeBias_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton j)]
  cases j with
  | zero =>
    rw [show Nat.pred ⁻¹' {0} = {0} ∪ {1} by ext k; cases k <;> simp,
      measure_union (by simp) (measurableSet_singleton 1), natSizeBias_singleton_zero, zero_add]
  | succ j =>
    rw [show Nat.pred ⁻¹' {j + 1} = {j + 2} by
      ext k; cases k with | zero => simp | succ m => rcases m with _ | m <;> simp [Nat.add_assoc]]

/-- Real singleton evaluation of `shiftedNatSizeBias` in terms of `natSizeBias`. -/
theorem shiftedNatSizeBias_real_singleton (μ : Measure ℕ) (j : ℕ) :
    (shiftedNatSizeBias μ).real {j} = (natSizeBias μ).real {j + 1} := by
  simp only [Measure.real, shiftedNatSizeBias_singleton]

/-- Under first-moment integrability, `(shiftedNatSizeBias μ).real {j}` equals
`((j + 1 : ℕ) : ℝ) * μ.real {j + 1} / ∫ k, (k : ℝ) ∂μ` (including when the mean vanishes). -/
theorem shiftedNatSizeBias_real_singleton_of_integrable {μ : Measure ℕ}
    (h1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) (j : ℕ) :
    (shiftedNatSizeBias μ).real {j} =
      ((j + 1 : ℕ) : ℝ) * μ.real {j + 1} / ∫ k : ℕ, (k : ℝ) ∂μ := by
  rw [shiftedNatSizeBias_real_singleton]
  have hL : (natSizeBias μ).real {j + 1} =
      ∫ k : ℕ, Set.indicator {j + 1} (fun _ ↦ (1 : ℝ)) k ∂natSizeBias μ := by
    simpa only [Pi.one_def] using (integral_indicator_one (measurableSet_singleton (j + 1))).symm
  have hR : ∫ k : ℕ, (k : ℝ) * Set.indicator {j + 1} (fun _ ↦ (1 : ℝ)) k ∂μ =
      ((j + 1 : ℕ) : ℝ) * μ.real {j + 1} := by
    rw [show (fun k : ℕ ↦ (k : ℝ) * Set.indicator {j + 1} (fun _ ↦ (1 : ℝ)) k) =
        Set.indicator {j + 1} (fun _ ↦ ((j + 1 : ℕ) : ℝ)) by
          funext k; by_cases hk : k = j + 1 <;> simp [hk],
      integral_indicator_const _ (measurableSet_singleton (j + 1)), smul_eq_mul, mul_comm]
  rw [hL, integral_natSizeBias_of_integrable h1, hR, div_eq_inv_mul]

/-- Shifted count size-biasing the zero measure gives `0`. -/
@[simp, grind =] lemma shiftedNatSizeBias_zero : shiftedNatSizeBias (0 : Measure ℕ) = 0 := by
  rw [shiftedNatSizeBias_def, natSizeBias_zero, Measure.map_zero]

/-- Shifted count size-biasing `Measure.dirac 0` gives `0`. -/
@[simp, grind =]
lemma shiftedNatSizeBias_dirac_zero : shiftedNatSizeBias (Measure.dirac 0) = 0 := by
  rw [shiftedNatSizeBias_def, natSizeBias_dirac_zero, Measure.map_zero]

/-- Shifted count size-biasing `poissonMeasure r` gives `0` at `r = 0` and `poissonMeasure r` for
`r ≠ 0`. -/
@[simp, grind =]
theorem shiftedNatSizeBias_poissonMeasure (r : ℝ≥0) :
    shiftedNatSizeBias (poissonMeasure r) = if r = 0 then 0 else poissonMeasure r := by
  rw [shiftedNatSizeBias_def, natSizeBias_poissonMeasure]
  split_ifs with hr
  · simp
  · rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    have hcomp : Nat.pred ∘ Nat.succ = id := funext fun _ ↦ rfl
    simp [hcomp]

/-- `shiftedNatSizeBias μ` is always either `0` or a probability measure. -/
instance isZeroOrProbabilityMeasure_shiftedNatSizeBias (μ : Measure ℕ) :
    IsZeroOrProbabilityMeasure (shiftedNatSizeBias μ) := by
  have hz : IsZeroOrProbabilityMeasure (natSizeBias μ) := by
    rw [natSizeBias_def]; exact Measure.isZeroOrProbabilityMeasure_weighted
  rw [shiftedNatSizeBias_def]; infer_instance

/-- Positive finite extended first moment makes `shiftedNatSizeBias μ` a probability measure. -/
theorem isProbabilityMeasure_shiftedNatSizeBias {μ : Measure ℕ}
    (hpos : 0 < ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ) (hfin : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ) ≠ ∞) :
    IsProbabilityMeasure (shiftedNatSizeBias μ) := by
  have hprob := isProbabilityMeasure_natSizeBias hpos hfin
  rw [shiftedNatSizeBias_def]; infer_instance

/-- Integrable first moment with positive mean makes `shiftedNatSizeBias μ` a probability law. -/
theorem isProbabilityMeasure_shiftedNatSizeBias_of_integrable {μ : Measure ℕ}
    (h1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) (hpos : 0 < ∫ k : ℕ, (k : ℝ) ∂μ) :
    IsProbabilityMeasure (shiftedNatSizeBias μ) := by
  have hlin : ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ = ENNReal.ofReal (∫ k : ℕ, (k : ℝ) ∂μ) := by
    rw [show (fun k : ℕ ↦ (k : ℝ≥0∞)) = fun k : ℕ ↦ ENNReal.ofReal (k : ℝ) from by funext k; simp,
      ← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun k ↦ Nat.cast_nonneg k)]
  exact isProbabilityMeasure_shiftedNatSizeBias
    (hlin ▸ ENNReal.ofReal_pos.mpr hpos) (hlin ▸ ENNReal.ofReal_ne_top)

/-- First-moment integrability of `ρ : Measure ℝ≥0` implies `x ↦ (x : ℝ) * exp ((t - 1) * x)` is
`ρ`-integrable for all `|t| ≤ 1` (without assuming `IsFiniteMeasure ρ`). -/
theorem integrable_coe_mul_exp_of_abs_le_one {ρ : Measure ℝ≥0}
    (hρ : Integrable (fun x : ℝ≥0 ↦ (x : ℝ)) ρ) {t : ℝ} (ht : |t| ≤ 1) :
    Integrable (fun x : ℝ≥0 ↦ (x : ℝ) * Real.exp ((t - 1) * (x : ℝ))) ρ := by
  refine hρ.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  have hexp : Real.exp ((t - 1) * (x : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (abs_le.mp ht).2) x.coe_nonneg)
  rw [Real.norm_of_nonneg (mul_nonneg x.coe_nonneg (Real.exp_pos _).le)]
  exact mul_le_of_le_one_right x.coe_nonneg hexp

/-- Generating function of `shiftedNatSizeBias (mixedPoissonMeasure ρ)` without assuming
`IsFiniteMeasure ρ`. -/
theorem pgf_shiftedNatSizeBias_mixedPoissonMeasure {ρ : Measure ℝ≥0}
    (hρ : Integrable (fun x : ℝ≥0 ↦ (x : ℝ)) ρ) (hpos : 0 < ∫ x : ℝ≥0, (x : ℝ) ∂ρ)
    {t : ℝ} (ht : |t| ≤ 1) :
    TauCeti.Probability.pgf id
        (shiftedNatSizeBias (TauCeti.Probability.mixedPoissonMeasure ρ)) t =
      (∫ x : ℝ≥0, (x : ℝ) * Real.exp ((t - 1) * (x : ℝ)) ∂ρ) /
        ∫ x : ℝ≥0, (x : ℝ) ∂ρ := by
  set μ : Measure ℕ := TauCeti.Probability.mixedPoissonMeasure ρ
  have hμ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ :=
    TauCeti.Probability.integrable_natCast_mixedPoissonMeasure_iff.mpr hρ
  have hμmean : ∫ k : ℕ, (k : ℝ) ∂μ = ∫ x : ℝ≥0, (x : ℝ) ∂ρ :=
    TauCeti.Probability.integral_natCast_mixedPoissonMeasure ρ
  have hprob : IsProbabilityMeasure (shiftedNatSizeBias μ) :=
    isProbabilityMeasure_shiftedNatSizeBias_of_integrable hμ1 (hμmean ▸ hpos)
  let bound : ℕ → ℝ≥0 → ℝ := fun j x ↦ (x : ℝ) * (Real.exp (-(x : ℝ)) * (x : ℝ) ^ j / (j ! : ℝ))
  let F : ℕ → ℝ≥0 → ℝ := fun j x ↦ bound j x * t ^ j
  have hterm (j : ℕ) : (shiftedNatSizeBias μ).real {j} * t ^ j =
      (∫ x : ℝ≥0, F j x ∂ρ) / ∫ x : ℝ≥0, (x : ℝ) ∂ρ := by
    rw [shiftedNatSizeBias_real_singleton_of_integrable hμ1 j, hμmean,
      TauCeti.Probability.mixedPoissonMeasure_real_singleton ρ (j + 1),
      div_mul_eq_mul_div, ← integral_const_mul, ← integral_mul_const]
    refine congrArg (· / ∫ x : ℝ≥0, (x : ℝ) ∂ρ) (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [F, bound]; rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']; field_simp
  have hbound_sum (x : ℝ≥0) : HasSum (fun j : ℕ ↦ bound j x) (x : ℝ) := by
    simpa only [bound, mul_one] using
      (ProbabilityTheory.hasSum_one_poissonMeasure x).mul_left (x : ℝ)
  have hdom : HasSum (fun j : ℕ ↦ ∫ x : ℝ≥0, F j x ∂ρ)
      (∫ x : ℝ≥0, (x : ℝ) * Real.exp ((t - 1) * (x : ℝ)) ∂ρ) :=
    hasSum_integral_of_dominated_convergence bound (fun j ↦ by fun_prop)
      (fun j ↦ ae_of_all _ fun x ↦ by
        have hbn : 0 ≤ bound j x := by dsimp only [bound]; positivity
        rw [show F j x = bound j x * t ^ j from rfl, norm_mul, Real.norm_of_nonneg hbn,
          norm_pow, Real.norm_eq_abs]
        exact mul_le_of_le_one_right hbn (pow_le_one₀ (abs_nonneg t) ht))
      (ae_of_all _ fun x ↦ (hbound_sum x).summable)
      (by
        have htsum : (fun x : ℝ≥0 ↦ ∑' j : ℕ, bound j x) = fun x : ℝ≥0 ↦ (x : ℝ) :=
          funext fun x ↦ (hbound_sum x).tsum_eq
        simpa only [htsum] using hρ)
      (ae_of_all _ fun x ↦ by
        simpa only [F, bound, mul_assoc] using
          (TauCeti.Probability.hasSum_pow_poissonMeasure x t).mul_left (x : ℝ))
  rw [TauCeti.Probability.pgf_eq_tsum (shiftedNatSizeBias μ) ht]
  simp_rw [hterm, div_eq_mul_inv, tsum_mul_right, hdom.tsum_eq]

/-- Pointwise mass continuity of `shiftedNatSizeBias` under singleton mass convergence and
first-moment convergence to a positive finite mean. -/
theorem tendsto_real_singleton_shiftedNatSizeBias {ι : Type*} {l : Filter ι}
    {μ : ι → Measure ℕ} {ν : Measure ℕ}
    (hμ1 : ∀ᶠ i in l, Integrable (fun k : ℕ ↦ (k : ℝ)) (μ i))
    (hν1 : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) (hνpos : 0 < ∫ k : ℕ, (k : ℝ) ∂ν)
    (hmass : ∀ k : ℕ, Tendsto (fun i ↦ (μ i).real {k}) l (𝓝 (ν.real {k})))
    (hmean : Tendsto (fun i ↦ ∫ k : ℕ, (k : ℝ) ∂μ i) l (𝓝 (∫ k : ℕ, (k : ℝ) ∂ν))) (j : ℕ) :
    Tendsto (fun i ↦ (shiftedNatSizeBias (μ i)).real {j}) l
      (𝓝 ((shiftedNatSizeBias ν).real {j})) := by
  have hlim := ((hmass (j + 1)).const_mul ((j + 1 : ℕ) : ℝ)).div hmean hνpos.ne'
  rw [shiftedNatSizeBias_real_singleton_of_integrable hν1 j]
  exact hlim.congr'
    (hμ1.mono fun i hi ↦ (shiftedNatSizeBias_real_singleton_of_integrable hi j).symm)

/-! ### Generating-function remainder bounds and 5-way weak convergence on `ℕ` -/

/-- Elementary PGF remainder bound for any finite measure `μ` on `ℕ`, `k : ℕ`, and `t ∈ (0, 1)`:
`0 ≤ (pgf id μ t - ∑ j < k, μ.real {j} * t ^ j) / t ^ k - μ.real {k} ≤ t * μ.real Set.univ`. -/
theorem pgf_sub_sum_range_div_pow_sub_real_singleton (μ : Measure ℕ) [IsFiniteMeasure μ]
    (k : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ (TauCeti.Probability.pgf id μ t - ∑ j ∈ Finset.range k, μ.real {j} * t ^ j) /
          t ^ k - μ.real {k} ∧
      (TauCeti.Probability.pgf id μ t - ∑ j ∈ Finset.range k, μ.real {j} * t ^ j) /
          t ^ k - μ.real {k} ≤ t * μ.real Set.univ := by
  have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
  have hshift := (hasSum_nat_add_iff' (k + 1)).mpr (TauCeti.Probability.hasSum_pgf μ ht_abs)
  have htk_pos : 0 < t ^ k := pow_pos ht.1 k
  have hrem : HasSum (fun n : ℕ ↦ μ.real {n + (k + 1)} * t ^ (n + 1))
      ((TauCeti.Probability.pgf id μ t - ∑ j ∈ Finset.range k, μ.real {j} * t ^ j) / t ^ k -
        μ.real {k}) := by
    have hdiff :
        (TauCeti.Probability.pgf id μ t -
            ∑ j ∈ Finset.range (k + 1), μ.real {j} * t ^ j) / t ^ k =
          (TauCeti.Probability.pgf id μ t - ∑ j ∈ Finset.range k, μ.real {j} * t ^ j) / t ^ k -
            μ.real {k} := by
      rw [Finset.sum_range_succ]; field_simp [htk_pos.ne']; ring
    rw [← hdiff]
    convert hshift.div_const (t ^ k) using 1
    funext n
    have hpow : t ^ (n + (k + 1)) = t ^ (n + 1) * t ^ k := by rw [← pow_add]; congr 1; omega
    rw [hpow]; field_simp [htk_pos.ne']
  have hnonneg := hrem.nonneg fun n ↦ mul_nonneg measureReal_nonneg (pow_nonneg ht.1.le _)
  have htail := ((hasSum_nat_add_iff' (k + 1)).mpr (hasSum_measureReal_singleton μ)).mul_left t
  have hle_tail :
      (TauCeti.Probability.pgf id μ t - ∑ j ∈ Finset.range k, μ.real {j} * t ^ j) / t ^ k -
          μ.real {k} ≤ t * (μ.real Set.univ - ∑ j ∈ Finset.range (k + 1), μ.real {j}) := by
    refine hasSum_le (fun n ↦ ?_) hrem htail
    have hpow_le : t ^ (n + 1) ≤ t := by
      simpa only [one_mul, pow_succ] using
        mul_le_mul_of_nonneg_right (pow_le_one₀ ht.1.le ht.2.le (n := n)) ht.1.le
    exact (mul_le_mul_of_nonneg_left hpow_le measureReal_nonneg).trans_eq (mul_comm _ _)
  exact ⟨hnonneg, hle_tail.trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)) ht.1.le)⟩

/-- Pointwise convergence of PGFs on `(0, δ) ⊆ (0, 1)`, with eventually bounded total masses,
implies pointwise convergence of all singleton masses along **any** filter `l`. -/
theorem tendsto_real_singleton_of_tendsto_pgf_Ioo {ι : Type*} {l : Filter ι}
    {μ : ι → Measure ℕ} [∀ i, IsFiniteMeasure (μ i)] {ν : Measure ℕ} [IsFiniteMeasure ν]
    {C : ℝ} (hC : ∀ᶠ i in l, (μ i).real Set.univ ≤ C)
    (hpgf : ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) δ,
      Tendsto (fun i ↦ TauCeti.Probability.pgf id (μ i) t) l
        (𝓝 (TauCeti.Probability.pgf id ν t))) :
    ∀ k : ℕ, Tendsto (fun i ↦ (μ i).real {k}) l (𝓝 (ν.real {k})) := by
  obtain ⟨δ, hδ, hpgf⟩ := hpgf
  set M : ℝ := max C (ν.real Set.univ) + 1
  have hM_pos : 0 < M := by
    linarith [measureReal_nonneg (μ := ν) (s := Set.univ), le_max_right C (ν.real Set.univ)]
  have hM_ν : ν.real Set.univ ≤ M := by linarith [le_max_right C (ν.real Set.univ)]
  have hM_μ : ∀ᶠ i in l, (μ i).real Set.univ ≤ M :=
    hC.mono fun i hi ↦ hi.trans (by linarith [le_max_left C (ν.real Set.univ)])
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [Metric.tendsto_nhds]; intro ε hε
    let t : ℝ := min (δ / 2) (ε / (4 * M))
    have ht_pos : 0 < t := lt_min (half_pos hδ.1) (div_pos hε (by positivity))
    have ht_δ : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ.1)
    have ht_one : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht_pos, ht_δ.trans hδ.2⟩
    have ht_M : t * M ≤ ε / 4 := (mul_le_mul_of_nonneg_right (min_le_right _ _)
      hM_pos.le).trans_eq (by field_simp [hM_pos.ne'])
    let Q : ι → ℝ := fun i ↦
      (TauCeti.Probability.pgf id (μ i) t - ∑ j ∈ Finset.range k, (μ i).real {j} * t ^ j) / t ^ k
    let Qν : ℝ :=
      (TauCeti.Probability.pgf id ν t - ∑ j ∈ Finset.range k, ν.real {j} * t ^ j) / t ^ k
    have hQ_tend : Tendsto Q l (𝓝 Qν) := ((hpgf t ⟨ht_pos, ht_δ⟩).sub
      (tendsto_finsetSum (Finset.range k) fun j hj ↦
        (ih j (Finset.mem_range.mp hj)).mul_const (t ^ j))).div_const _
    filter_upwards [(Metric.tendsto_nhds.mp hQ_tend) (ε / 4) (by positivity), hM_μ] with i hiQ hiM
    have hμ_rem := pgf_sub_sum_range_div_pow_sub_real_singleton (μ i) k ht_one
    have hν_rem := pgf_sub_sum_range_div_pow_sub_real_singleton ν k ht_one
    have h1 : |(μ i).real {k} - Q i| ≤ ε / 4 := by
      rw [abs_sub_comm, abs_of_nonneg hμ_rem.1]
      exact hμ_rem.2.trans ((mul_le_mul_of_nonneg_left hiM ht_pos.le).trans ht_M)
    have h2 : |Qν - ν.real {k}| ≤ ε / 4 := by
      rw [abs_of_nonneg hν_rem.1]
      exact hν_rem.2.trans ((mul_le_mul_of_nonneg_left hM_ν ht_pos.le).trans ht_M)
    have h3 : |Q i - Qν| < ε / 4 := by simpa only [Real.dist_eq] using hiQ
    have htri1 : |(μ i).real {k} - Qν| ≤ |(μ i).real {k} - Q i| + |Q i - Qν| := by
      simpa only [sub_add_sub_cancel] using abs_add_le ((μ i).real {k} - Q i) (Q i - Qν)
    have htri2 : |(μ i).real {k} - ν.real {k}| ≤ |(μ i).real {k} - Qν| + |Qν - ν.real {k}| := by
      simpa only [sub_add_sub_cancel] using abs_add_le ((μ i).real {k} - Qν) (Qν - ν.real {k})
    rw [Real.dist_eq]; linarith

private lemma measureReal_Ici_eq_one_sub_sum_range (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (N : ℕ) : μ.real (Set.Ici N) = 1 - ∑ k ∈ Finset.range N, μ.real {k} := by
  have hcompl : (Finset.range N : Set ℕ)ᶜ = Set.Ici N := by ext k; simp
  have hadd := measureReal_add_measureReal_compl (μ := μ) (Finset.measurableSet (Finset.range N))
  rw [probReal_univ, hcompl, ← sum_measureReal_singleton] at hadd; linarith

/-- Quantitative finite-cutoff bound for total-variation distance between probability measures on
`ℕ`: `tvDist μ ν ≤ 2 * ∑ k ∈ range N, |μ.real {k} - ν.real {k}| + 2 * ν.real (Ici N)`. -/
theorem tvDist_le_two_mul_finset_sum_abs_add (μ ν : Measure ℕ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (N : ℕ) :
    tvDist μ ν ≤ 2 * (∑ k ∈ Finset.range N, |μ.real {k} - ν.real {k}|) +
      2 * ν.real (Set.Ici N) := by
  have hsum_diff : Summable (fun k : ℕ ↦ |μ.real {k} - ν.real {k}|) :=
    summable_abs_measureReal_singleton_sub
  have hμ_s := (hasSum_nat_add_iff' N).mpr (hasSum_measureReal_singleton_prob μ)
  have hν_s := (hasSum_nat_add_iff' N).mpr (hasSum_measureReal_singleton_prob ν)
  have htail_le : ∑' n : ℕ, |μ.real {n + N} - ν.real {n + N}| ≤
      μ.real (Set.Ici N) + ν.real (Set.Ici N) := by
    have hpt (n : ℕ) : |μ.real {n + N} - ν.real {n + N}| ≤ μ.real {n + N} + ν.real {n + N} := by
      simpa only [abs_of_nonneg measureReal_nonneg] using abs_sub (μ.real {n + N}) (ν.real {n + N})
    calc ∑' n : ℕ, |μ.real {n + N} - ν.real {n + N}|
        ≤ ∑' n : ℕ, (μ.real {n + N} + ν.real {n + N}) :=
          (hsum_diff.comp_injective (add_left_injective N)).tsum_le_tsum hpt
            (hμ_s.summable.add hν_s.summable)
      _ = μ.real (Set.Ici N) + ν.real (Set.Ici N) := by
          rw [hμ_s.summable.tsum_add hν_s.summable, hμ_s.tsum_eq, hν_s.tsum_eq,
            measureReal_Ici_eq_one_sub_sum_range, measureReal_Ici_eq_one_sub_sum_range]
  have hμ_minus_ν : μ.real (Set.Ici N) - ν.real (Set.Ici N) ≤
      ∑ k ∈ Finset.range N, |μ.real {k} - ν.real {k}| := by
    rw [measureReal_Ici_eq_one_sub_sum_range, measureReal_Ici_eq_one_sub_sum_range,
      sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    exact (Finset.sum_le_sum fun k _ ↦ le_abs_self _).trans_eq
      (Finset.sum_congr rfl fun k _ ↦ abs_sub_comm _ _)
  rw [tvDist_eq_tsum_abs_singleton, ← hsum_diff.sum_add_tsum_nat_add N]; linarith

/-- Pointwise convergence of singleton masses of probability measures on `ℕ` implies `tvDist → 0`
along **any** filter `l` (no `[l.IsCountablyGenerated]` needed). -/
theorem tendsto_tvDist_zero_of_forall_tendsto_singleton {ι : Type*} {l : Filter ι}
    {μ : ι → Measure ℕ} [∀ i, IsProbabilityMeasure (μ i)] {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (h : ∀ k : ℕ, Tendsto (fun i ↦ (μ i).real {k}) l (𝓝 (ν.real {k}))) :
    Tendsto (fun i ↦ tvDist (μ i) ν) l (𝓝 0) := by
  have htail0 : Tendsto (fun N : ℕ ↦ 2 * ν.real (Set.Ici N)) atTop (𝓝 0) := by
    simp_rw [measureReal_Ici_eq_one_sub_sum_range]
    simpa only [sub_self, mul_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (hasSum_measureReal_singleton_prob ν).tendsto_sum_nat).const_mul (2 : ℝ)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp htail0) (ε / 2) (by positivity))
  have htailN : 2 * ν.real (Set.Ici N) < ε / 2 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg zero_le_two measureReal_nonneg)]
      using hN N le_rfl
  have hhead : Tendsto (fun i ↦ 2 * ∑ k ∈ Finset.range N, |(μ i).real {k} - ν.real {k}|) l
      (𝓝 0) := by
    have h0 : (∑ _k ∈ Finset.range N, (0 : ℝ)) = 0 := by simp
    have hsum : Tendsto (fun i ↦ ∑ k ∈ Finset.range N, |(μ i).real {k} - ν.real {k}|) l (𝓝 0) :=
      h0 ▸ tendsto_finsetSum (Finset.range N) fun k _ ↦ by
        simpa only [sub_self, abs_zero] using ((h k).sub_const (ν.real {k})).abs
    simpa only [mul_zero] using hsum.const_mul (2 : ℝ)
  filter_upwards [(Metric.tendsto_nhds.mp hhead) (ε / 2) (by positivity)] with i hi
  have hnn : 0 ≤ 2 * ∑ k ∈ Finset.range N, |(μ i).real {k} - ν.real {k}| :=
    mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg]
  linarith [tvDist_le_two_mul_finset_sum_abs_add (μ i) ν N]

/-- For finite measures `μ, ν` on `ℕ` and `|t| ≤ 1`, `|pgf id μ t - pgf id ν t| ≤ tvDist μ ν`. -/
theorem abs_pgf_sub_pgf_le_tvDist (μ ν : Measure ℕ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {t : ℝ} (ht : |t| ≤ 1) :
    |TauCeti.Probability.pgf id μ t - TauCeti.Probability.pgf id ν t| ≤ tvDist μ ν := by
  rw [TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def]
  have hbd (m : Measure ℕ) : ∀ᵐ k : ℕ ∂m, ‖t ^ k‖ ≤ 1 :=
    ae_of_all _ fun k ↦ by simpa [Real.norm_eq_abs, abs_pow] using pow_le_one₀ (abs_nonneg t) ht
  simpa only [id_eq, Real.norm_eq_abs, one_mul] using
    norm_integral_sub_integral_le_mul_tvDist (μ := μ) (ν := ν) (f := fun k : ℕ ↦ t ^ k) (C := 1)
      AEStronglyMeasurable.of_discrete AEStronglyMeasurable.of_discrete (hbd μ) (hbd ν)

/-- Five-way equivalence for weak convergence in `ProbabilityMeasure ℕ` over **any** filter `l`
(without `[l.IsCountablyGenerated]`): weak convergence, `tvDist → 0`, singleton mass convergence,
upper tail convergence on `Set.Ici k`, and PGF convergence on `(0, 1)`. -/
theorem tfae_tendsto_probabilityMeasure_nat {ι : Type*} (μ : ι → ProbabilityMeasure ℕ)
    (ν : ProbabilityMeasure ℕ) (l : Filter ι) :
    List.TFAE
      [Tendsto μ l (𝓝 ν),
        Tendsto (fun i ↦ tvDist (μ i : Measure ℕ) (ν : Measure ℕ)) l (𝓝 0),
        ∀ k : ℕ, Tendsto (fun i ↦ (μ i : Measure ℕ).real {k}) l (𝓝 ((ν : Measure ℕ).real {k})),
        ∀ k : ℕ, Tendsto (fun i ↦ (μ i : Measure ℕ).real (Set.Ici k)) l
          (𝓝 ((ν : Measure ℕ).real (Set.Ici k))),
        ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          Tendsto (fun i ↦ TauCeti.Probability.pgf id (μ i : Measure ℕ) t) l
            (𝓝 (TauCeti.Probability.pgf id (ν : Measure ℕ) t))] := by
  have h15 : Tendsto μ l (𝓝 ν) → ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun i ↦ TauCeti.Probability.pgf id (μ i : Measure ℕ) t) l
        (𝓝 (TauCeti.Probability.pgf id (ν : Measure ℕ) t)) := fun h t ht ↦ by
    have htab : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
    simpa only [integral_bcfPow htab] using
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h) (bcfPow htab)
  have h53 : (∀ t ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun i ↦ TauCeti.Probability.pgf id (μ i : Measure ℕ) t) l
        (𝓝 (TauCeti.Probability.pgf id (ν : Measure ℕ) t))) →
      ∀ k : ℕ, Tendsto (fun i ↦ (μ i : Measure ℕ).real {k}) l (𝓝 ((ν : Measure ℕ).real {k})) :=
    fun hpgf ↦ tendsto_real_singleton_of_tendsto_pgf_Ioo (C := 1)
      (Eventually.of_forall fun _ ↦ probReal_univ.le)
      ⟨1 / 2, by constructor <;> norm_num, fun t ht ↦ hpgf t ⟨ht.1, ht.2.trans (by norm_num)⟩⟩
  have h34 : (∀ k : ℕ, Tendsto (fun i ↦ (μ i : Measure ℕ).real {k}) l
        (𝓝 ((ν : Measure ℕ).real {k}))) →
      ∀ k : ℕ, Tendsto (fun i ↦ (μ i : Measure ℕ).real (Set.Ici k)) l
        (𝓝 ((ν : Measure ℕ).real (Set.Ici k))) := fun h k ↦ by
    simp_rw [measureReal_Ici_eq_one_sub_sum_range]
    exact tendsto_const_nhds.sub (tendsto_finsetSum (Finset.range k) fun j _ ↦ h j)
  have h43 : (∀ k : ℕ, Tendsto (fun i ↦ (μ i : Measure ℕ).real (Set.Ici k)) l
        (𝓝 ((ν : Measure ℕ).real (Set.Ici k)))) →
      ∀ k : ℕ, Tendsto (fun i ↦ (μ i : Measure ℕ).real {k}) l
        (𝓝 ((ν : Measure ℕ).real {k})) := fun h k ↦ by
    have hsdiff (m : Measure ℕ) [IsFiniteMeasure m] :
        m.real {k} = m.real (Set.Ici k) - m.real (Set.Ici (k + 1)) := by
      have hset : Set.Ici k \ Set.Ici (k + 1) = {k} := by
        ext j; simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff]; omega
      rw [← hset, measureReal_sdiff (fun _ hj ↦ Nat.le_of_succ_le hj) measurableSet_Ici]
    simp_rw [hsdiff]; exact (h k).sub (h (k + 1))
  have h21 : Tendsto (fun i ↦ tvDist (μ i : Measure ℕ) (ν : Measure ℕ)) l (𝓝 0) →
      Tendsto μ l (𝓝 ν) := fun htv ↦
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ by
      have hzero : Tendsto (fun i ↦ ‖f‖ * tvDist (μ i : Measure ℕ) (ν : Measure ℕ)) l (𝓝 0) := by
        simpa only [mul_zero] using htv.const_mul ‖f‖
      rw [Metric.tendsto_nhds] at hzero ⊢; intro ε hε
      filter_upwards [hzero ε hε] with i hi
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg f) tvDist_nonneg)] at hi
      rw [Real.dist_eq]
      have hbd : |∫ k : ℕ, f k ∂(μ i : Measure ℕ) - ∫ k : ℕ, f k ∂(ν : Measure ℕ)| ≤
          ‖f‖ * tvDist (μ i : Measure ℕ) (ν : Measure ℕ) := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_sub_integral_le_mul_tvDist (μ := (μ i : Measure ℕ)) (ν := (ν : Measure ℕ))
            (f := fun k : ℕ ↦ f k) (C := ‖f‖)
            AEStronglyMeasurable.of_discrete AEStronglyMeasurable.of_discrete
            (ae_of_all _ fun k ↦ f.norm_coe_le_norm k) (ae_of_all _ fun k ↦ f.norm_coe_le_norm k)
      exact hbd.trans_lt hi
  tfae_have 1 → 5 := h15; tfae_have 5 → 3 := h53; tfae_have 3 → 4 := h34
  tfae_have 4 → 3 := h43; tfae_have 3 → 2 := tendsto_tvDist_zero_of_forall_tendsto_singleton
  tfae_have 2 → 1 := h21; tfae_finish

/-- Weak convergence in `ProbabilityMeasure ℕ` along **any** filter `l` is equivalent to
pointwise convergence of every singleton real mass. -/
theorem tendsto_iff_forall_tendsto_singleton_anyFilter {ι : Type*}
    {μ : ι → ProbabilityMeasure ℕ} {ν : ProbabilityMeasure ℕ} {l : Filter ι} :
    Tendsto μ l (𝓝 ν) ↔
      ∀ k : ℕ, Tendsto (fun i ↦ (μ i : Measure ℕ).real {k}) l (𝓝 ((ν : Measure ℕ).real {k})) :=
  (tfae_tendsto_probabilityMeasure_nat μ ν l).out 1 3

/-- Convergence of PGFs on `(0, δ)` (`0 < δ`) implies weak convergence in `ProbabilityMeasure ℕ`
along **any** filter `l`. -/
theorem tendsto_probabilityMeasure_nat_of_tendsto_pgf_Ioo {ι : Type*}
    {μ : ι → ProbabilityMeasure ℕ} {ν : ProbabilityMeasure ℕ} {l : Filter ι}
    (hpgf : ∃ δ > (0 : ℝ), ∀ t ∈ Set.Ioo (0 : ℝ) δ,
      Tendsto (fun i ↦ TauCeti.Probability.pgf id (μ i : Measure ℕ) t) l
        (𝓝 (TauCeti.Probability.pgf id (ν : Measure ℕ) t))) :
    Tendsto μ l (𝓝 ν) := by
  obtain ⟨δ, hδpos, hpgf⟩ := hpgf
  exact tendsto_iff_forall_tendsto_singleton_anyFilter.mpr
    (tendsto_real_singleton_of_tendsto_pgf_Ioo (μ := fun i ↦ (μ i : Measure ℕ))
      (ν := (ν : Measure ℕ)) (C := 1) (Eventually.of_forall fun _ ↦ probReal_univ.le)
      ⟨min (δ / 2) (1 / 2), ⟨lt_min (half_pos hδpos) (by norm_num),
        (min_le_right _ _).trans_lt (by norm_num)⟩,
        fun t ht ↦ hpgf t ⟨ht.1, ht.2.trans_le ((min_le_left _ _).trans
          (half_le_self hδpos.le))⟩⟩)

section TendstoInDistributionNat

variable {ι Ω' : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
  {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
  {X : (i : ι) → Ω i → ℕ} {Z : Ω' → ℕ} {l : Filter ι}

/-- Characterization of `TendstoInDistribution` on `ℕ` along **any** filter `l` via singleton
event probabilities. -/
theorem tendstoInDistribution_nat_iff_forall_tendsto_probReal_singleton
    (hX : ∀ i, AEMeasurable (X i) (μ i)) (hZ : AEMeasurable Z μ') :
    TendstoInDistribution X l Z μ μ' ↔
      ∀ k : ℕ, Tendsto (fun i ↦ (μ i).real (X i ⁻¹' {k})) l (𝓝 (μ'.real (Z ⁻¹' {k}))) := by
  let laws : ι → ProbabilityMeasure ℕ := fun i ↦ ⟨(μ i).map (X i), inferInstance⟩
  let lawZ : ProbabilityMeasure ℕ := ⟨μ'.map Z, inferInstance⟩
  have hmap_i (i : ι) (k : ℕ) : (laws i : Measure ℕ).real {k} = (μ i).real (X i ⁻¹' {k}) :=
    MeasureTheory.map_measureReal_apply_of_aemeasurable (hX i) (measurableSet_singleton k)
  have hmap_Z (k : ℕ) : (lawZ : Measure ℕ).real {k} = μ'.real (Z ⁻¹' {k}) :=
    MeasureTheory.map_measureReal_apply_of_aemeasurable hZ (measurableSet_singleton k)
  have htfae := tendsto_iff_forall_tendsto_singleton_anyFilter (μ := laws) (ν := lawZ) (l := l)
  exact ⟨fun h k ↦ by simpa only [hmap_i, hmap_Z] using htfae.mp h.tendsto k,
    fun h ↦ ⟨hX, hZ, htfae.mpr fun k ↦ by simpa only [hmap_i, hmap_Z] using h k⟩⟩

/-- Characterization of `TendstoInDistribution` on `ℕ` along **any** filter `l` via upper tail
probabilities `P(k ≤ X_i)`. -/
theorem tendstoInDistribution_nat_iff_forall_tendsto_probReal_Ici
    (hX : ∀ i, AEMeasurable (X i) (μ i)) (hZ : AEMeasurable Z μ') :
    TendstoInDistribution X l Z μ μ' ↔
      ∀ k : ℕ, Tendsto (fun i ↦ (μ i).real {ω | k ≤ X i ω}) l (𝓝 (μ'.real {ω | k ≤ Z ω})) := by
  let laws : ι → ProbabilityMeasure ℕ := fun i ↦ ⟨(μ i).map (X i), inferInstance⟩
  let lawZ : ProbabilityMeasure ℕ := ⟨μ'.map Z, inferInstance⟩
  have hmap_i (i : ι) (k : ℕ) : (laws i : Measure ℕ).real (Set.Ici k) =
      (μ i).real {ω | k ≤ X i ω} :=
    MeasureTheory.map_measureReal_apply_of_aemeasurable (hX i) measurableSet_Ici
  have hmap_Z (k : ℕ) : (lawZ : Measure ℕ).real (Set.Ici k) = μ'.real {ω | k ≤ Z ω} :=
    MeasureTheory.map_measureReal_apply_of_aemeasurable hZ measurableSet_Ici
  have htfae := (tfae_tendsto_probabilityMeasure_nat laws lawZ l).out 1 4
  exact ⟨fun h k ↦ by simpa only [hmap_i, hmap_Z] using htfae.mp h.tendsto k,
    fun h ↦ ⟨hX, hZ, htfae.mpr fun k ↦ by simpa only [hmap_i, hmap_Z] using h k⟩⟩

/-- Convergence of PGFs on `(0, δ)` (`0 < δ`) implies `TendstoInDistribution` on `ℕ` along **any**
filter `l`. -/
theorem tendstoInDistribution_nat_of_tendsto_pgf_Ioo
    (hX : ∀ i, AEMeasurable (X i) (μ i)) (hZ : AEMeasurable Z μ')
    (hpgf : ∃ δ > (0 : ℝ), ∀ t ∈ Set.Ioo (0 : ℝ) δ,
      Tendsto (fun i ↦ TauCeti.Probability.pgf (X i) (μ i) t) l
        (𝓝 (TauCeti.Probability.pgf Z μ' t))) :
    TendstoInDistribution X l Z μ μ' := by
  refine ⟨hX, hZ, tendsto_probabilityMeasure_nat_of_tendsto_pgf_Ioo ?_⟩
  obtain ⟨δ, hδ, hpgf⟩ := hpgf
  exact ⟨δ, hδ, fun t ht ↦ by
    simpa only [Measure.coe_toProbabilityMeasure, TauCeti.Probability.pgf_map (hX _),
      TauCeti.Probability.pgf_map hZ] using hpgf t ht⟩

end TendstoInDistributionNat

/-! ### PGFs and continuity of compound count, mixed Poisson, and compound Poisson laws -/

/-- Mixing convolution powers of a probability jump measure against a finite primary count measure
yields a finite measure on `ℕ`. -/
instance isFiniteMeasure_compoundCountMeasure (ν ξ : Measure ℕ) [IsFiniteMeasure ν]
    [IsProbabilityMeasure ξ] : IsFiniteMeasure (compoundCountMeasure ν ξ) := by
  rw [compoundCountMeasure_def]; constructor
  rw [Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]
  simp only [measure_univ, lintegral_one]; exact measure_lt_top ν Set.univ

/-- On `[-1, 1]`, the PGF of `compoundCountMeasure ν ξ` composes the PGFs of `ν` and `ξ`. -/
theorem pgf_compoundCountMeasure_of_abs_le_one (ν ξ : Measure ℕ) [IsFiniteMeasure ν]
    [IsProbabilityMeasure ξ] {t : ℝ} (ht : |t| ≤ 1) :
    TauCeti.Probability.pgf id (compoundCountMeasure ν ξ) t =
      TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id ξ t) := by
  have hint : Integrable (fun k : ℕ ↦ t ^ k) (compoundCountMeasure ν ξ) :=
    TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id ht
  rw [TauCeti.Probability.pgf_def, compoundCountMeasure_def]; simp only [id_eq]
  rw [compoundCountMeasure_def] at hint
  rw [Measure.integral_bind Measurable.of_discrete.aemeasurable hint]
  have hterm (n : ℕ) : ∫ k : ℕ, t ^ k ∂ξ.convolutionPower n =
      (TauCeti.Probability.pgf id ξ t) ^ n := by
    simpa only [TauCeti.Probability.pgf_def, id_eq] using
      Measure.pgf_convolutionPower_of_abs_le_one ξ n ht
  simp_rw [hterm, TauCeti.Probability.pgf_def, id_eq]

/-- On `[-1, 1]`, the PGF of `compoundPoissonMeasure r ξ` equals `exp (r * (pgf id ξ t - 1))`. -/
theorem pgf_compoundPoissonMeasure_of_abs_le_one (r : ℝ≥0) (ξ : Measure ℕ)
    [IsProbabilityMeasure ξ] {t : ℝ} (ht : |t| ≤ 1) :
    TauCeti.Probability.pgf id (TauCeti.Probability.compoundPoissonMeasure r ξ) t =
      Real.exp ((r : ℝ) * (TauCeti.Probability.pgf id ξ t - 1)) := by
  rw [← compoundCountMeasure_poissonMeasure_eq, pgf_compoundCountMeasure_of_abs_le_one _ _ ht,
    TauCeti.Probability.pgf_poissonMeasure]

/-- Continuity of the Poisson family `r ↦ poissonMeasure r` in `ProbabilityMeasure ℕ`. -/
theorem tendsto_poissonMeasure {ι : Type*} {l : Filter ι} {r : ι → ℝ≥0} {r₀ : ℝ≥0}
    (hr : Tendsto r l (𝓝 r₀)) :
    Tendsto (fun i ↦ (poissonMeasure (r i)).toProbabilityMeasure) l
      (𝓝 (poissonMeasure r₀).toProbabilityMeasure) := by
  refine tendsto_iff_forall_tendsto_singleton_anyFilter.mpr fun k ↦ ?_
  simp only [Measure.coe_toProbabilityMeasure, poissonMeasure_real_singleton]
  have hcoe : Tendsto (fun i ↦ (r i : ℝ)) l (𝓝 (r₀ : ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hr
  exact ((Real.continuous_exp.tendsto _).comp hcoe.neg).mul (hcoe.pow k) |>.div_const (k ! : ℝ)

/-- Convergence of Laplace transforms on `(-1, 0)` implies weak convergence of mixed Poisson laws
in `ProbabilityMeasure ℕ`. -/
theorem tendsto_mixedPoissonMeasure_of_tendsto_laplace {ι : Type*} {l : Filter ι}
    {ρ : ι → Measure ℝ≥0} [∀ i, IsProbabilityMeasure (ρ i)]
    {ρ₀ : Measure ℝ≥0} [IsProbabilityMeasure ρ₀]
    (hlap : ∀ s ∈ Set.Ioo (-1 : ℝ) 0,
      Tendsto (fun i ↦ mgf (fun x : ℝ≥0 ↦ (x : ℝ)) (ρ i) s) l
        (𝓝 (mgf (fun x : ℝ≥0 ↦ (x : ℝ)) ρ₀ s))) :
    Tendsto (fun i ↦ (TauCeti.Probability.mixedPoissonMeasure (ρ i)).toProbabilityMeasure) l
      (𝓝 (TauCeti.Probability.mixedPoissonMeasure ρ₀).toProbabilityMeasure) := by
  refine ((tfae_tendsto_probabilityMeasure_nat
    (fun i ↦ (TauCeti.Probability.mixedPoissonMeasure (ρ i)).toProbabilityMeasure)
    (TauCeti.Probability.mixedPoissonMeasure ρ₀).toProbabilityMeasure l).out 5 1).mp
      fun t ht ↦ ?_
  simp only [Measure.coe_toProbabilityMeasure,
    TauCeti.Probability.pgf_mixedPoissonMeasure _ ht.1.le]
  exact hlap (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Joint continuity of `compoundCountMeasure` in both primary count law `ν` and jump law `ξ` in
`ProbabilityMeasure ℕ`, with no moment assumptions. -/
theorem tendsto_compoundCountMeasure {ι : Type*} {l : Filter ι}
    {ν : ι → ProbabilityMeasure ℕ} {ν₀ : ProbabilityMeasure ℕ}
    {ξ : ι → ProbabilityMeasure ℕ} {ξ₀ : ProbabilityMeasure ℕ}
    (hν : Tendsto ν l (𝓝 ν₀)) (hξ : Tendsto ξ l (𝓝 ξ₀)) :
    Tendsto
      (fun i ↦ (compoundCountMeasure (ν i : Measure ℕ) (ξ i : Measure ℕ)).toProbabilityMeasure)
      l (𝓝 (compoundCountMeasure (ν₀ : Measure ℕ) (ξ₀ : Measure ℕ)).toProbabilityMeasure) := by
  have htv := ((tfae_tendsto_probabilityMeasure_nat ν ν₀ l).out 1 2).mp hν
  have hξ_pgf := ((tfae_tendsto_probabilityMeasure_nat ξ ξ₀ l).out 1 5).mp hξ
  let compLaw : ι → ProbabilityMeasure ℕ :=
    fun i ↦ (compoundCountMeasure (ν i : Measure ℕ) (ξ i : Measure ℕ)).toProbabilityMeasure
  let compLim : ProbabilityMeasure ℕ :=
    (compoundCountMeasure (ν₀ : Measure ℕ) (ξ₀ : Measure ℕ)).toProbabilityMeasure
  refine ((tfae_tendsto_probabilityMeasure_nat compLaw compLim l).out 5 1).mp fun t ht ↦ ?_
  have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
  let u : ι → ℝ := fun i ↦ TauCeti.Probability.pgf id (ξ i : Measure ℕ) t
  let u₀ : ℝ := TauCeti.Probability.pgf id (ξ₀ : Measure ℕ) t
  have hu_le (i : ι) : |u i| ≤ 1 :=
    (TauCeti.Probability.abs_pgf_le id ht_abs).trans_eq probReal_univ
  have hu₀_mem : u₀ ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp ((TauCeti.Probability.abs_pgf_le id ht_abs).trans_eq probReal_univ)
  have hcomp_nu0 : Tendsto (fun i ↦ TauCeti.Probability.pgf id (ν₀ : Measure ℕ) (u i)) l
      (𝓝 (TauCeti.Probability.pgf id (ν₀ : Measure ℕ) u₀)) :=
    (TauCeti.Probability.continuousOn_pgf (ν₀ : Measure ℕ) u₀ hu₀_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hξ_pgf t ht)
        (Eventually.of_forall fun i ↦ abs_le.mp (hu_le i)))
  have herr_zero : Tendsto (fun i ↦ TauCeti.Probability.pgf id (ν i : Measure ℕ) (u i) -
      TauCeti.Probability.pgf id (ν₀ : Measure ℕ) (u i)) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp htv) ε hε] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg] at hi; rw [Real.dist_eq, sub_zero]
    exact (abs_pgf_sub_pgf_le_tvDist (ν i : Measure ℕ) (ν₀ : Measure ℕ) (hu_le i)).trans_lt hi
  simpa only [compLaw, compLim, Measure.coe_toProbabilityMeasure,
    pgf_compoundCountMeasure_of_abs_le_one _ _ ht_abs, sub_add_cancel, zero_add] using
    herr_zero.add hcomp_nu0

/-- Joint continuity of `TauCeti.Probability.compoundPoissonMeasure` in both rate `r` and jump law
`ξ` in `ProbabilityMeasure ℕ`. -/
theorem tendsto_compoundPoissonMeasure {ι : Type*} {l : Filter ι}
    {r : ι → ℝ≥0} {r₀ : ℝ≥0} {ξ : ι → ProbabilityMeasure ℕ} {ξ₀ : ProbabilityMeasure ℕ}
    (hr : Tendsto r l (𝓝 r₀)) (hξ : Tendsto ξ l (𝓝 ξ₀)) :
    Tendsto (fun i ↦
        (TauCeti.Probability.compoundPoissonMeasure (r i) (ξ i : Measure ℕ)).toProbabilityMeasure)
      l (𝓝 (TauCeti.Probability.compoundPoissonMeasure r₀
        (ξ₀ : Measure ℕ)).toProbabilityMeasure) := by
  simpa only [← compoundCountMeasure_poissonMeasure_eq, Measure.coe_toProbabilityMeasure] using
    tendsto_compoundCountMeasure (tendsto_poissonMeasure hr) hξ

/-- Weak continuity of `shiftedNatSizeBias` in `ProbabilityMeasure ℕ` under mass convergence and
first-moment convergence to a positive finite mean. -/
theorem tendsto_shiftedNatSizeBias {ι : Type*} {l : Filter ι} {μ : ι → Measure ℕ} {ν : Measure ℕ}
    (hμ1 : ∀ i, Integrable (fun k : ℕ ↦ (k : ℝ)) (μ i)) (hμpos : ∀ i, 0 < ∫ k : ℕ, (k : ℝ) ∂μ i)
    (hν1 : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) (hνpos : 0 < ∫ k : ℕ, (k : ℝ) ∂ν)
    (hmass : ∀ k : ℕ, Tendsto (fun i ↦ (μ i).real {k}) l (𝓝 (ν.real {k})))
    (hmean : Tendsto (fun i ↦ ∫ k : ℕ, (k : ℝ) ∂μ i) l (𝓝 (∫ k : ℕ, (k : ℝ) ∂ν))) :
    Tendsto (β := ProbabilityMeasure ℕ)
      (fun i ↦ ⟨shiftedNatSizeBias (μ i),
        isProbabilityMeasure_shiftedNatSizeBias_of_integrable (hμ1 i) (hμpos i)⟩) l
      (𝓝 ⟨shiftedNatSizeBias ν,
        isProbabilityMeasure_shiftedNatSizeBias_of_integrable hν1 hνpos⟩) :=
  tendsto_iff_forall_tendsto_singleton_anyFilter.mpr fun j ↦
    tendsto_real_singleton_shiftedNatSizeBias (Eventually.of_forall hμ1) hν1 hνpos hmass hmean j

/-- Total-variation continuity of `shiftedNatSizeBias` under eventual integrability of first
moments and mass plus first-moment convergence to a positive finite limit. -/
theorem tendsto_tvDist_shiftedNatSizeBias {ι : Type*} {l : Filter ι}
    {μ : ι → Measure ℕ} {ν : Measure ℕ}
    (hμ1 : ∀ᶠ i in l, Integrable (fun k : ℕ ↦ (k : ℝ)) (μ i))
    (hν1 : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) (hνpos : 0 < ∫ k : ℕ, (k : ℝ) ∂ν)
    (hmass : ∀ k : ℕ, Tendsto (fun i ↦ (μ i).real {k}) l (𝓝 (ν.real {k})))
    (hmean : Tendsto (fun i ↦ ∫ k : ℕ, (k : ℝ) ∂μ i) l (𝓝 (∫ k : ℕ, (k : ℝ) ∂ν))) :
    Tendsto (fun i ↦ tvDist (shiftedNatSizeBias (μ i)) (shiftedNatSizeBias ν)) l (𝓝 0) := by
  classical
  have hev_pos : ∀ᶠ i in l, 0 < ∫ k : ℕ, (k : ℝ) ∂μ i := hmean.eventually (Ioi_mem_nhds hνpos)
  have hprob_ν := isProbabilityMeasure_shiftedNatSizeBias_of_integrable hν1 hνpos
  let μ' : ι → Measure ℕ := fun i ↦
    if Integrable (fun k : ℕ ↦ (k : ℝ)) (μ i) ∧ 0 < ∫ k : ℕ, (k : ℝ) ∂μ i
      then shiftedNatSizeBias (μ i) else shiftedNatSizeBias ν
  have hprob_μ' (i : ι) : IsProbabilityMeasure (μ' i) := by
    dsimp only [μ']; split_ifs with hi
    · exact isProbabilityMeasure_shiftedNatSizeBias_of_integrable hi.1 hi.2
    · exact hprob_ν
  have heq : ∀ᶠ i in l, μ' i = shiftedNatSizeBias (μ i) := by
    filter_upwards [hμ1, hev_pos] with i hi1 hipos
    simp only [μ', hi1, hipos, and_self, ↓reduceIte]
  have hsing' (k : ℕ) : Tendsto (fun i ↦ (μ' i).real {k}) l
      (𝓝 ((shiftedNatSizeBias ν).real {k})) :=
    (tendsto_real_singleton_shiftedNatSizeBias hμ1 hν1 hνpos hmass hmean k).congr'
      (heq.mono fun i hi ↦ congrArg (fun m : Measure ℕ ↦ m.real {k}) hi.symm)
  exact (tendsto_tvDist_zero_of_forall_tendsto_singleton (μ := μ') hsing').congr'
    (heq.mono fun i hi ↦ congrArg (tvDist · _) hi)

/-! ### First-moment tightness, two-stage `EReal` truncation squeeze, and witnesses -/

/-- **First-moment tightness on `ℕ`**: uniformly bounded first moments along a nontrivial filter
prevent mass loss to infinity under masswise convergence to a finite limit `ν`. -/
theorem isProbabilityMeasure_of_tendsto_real_singleton_of_integral_le
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {μ : ι → Measure ℕ} [∀ i, IsProbabilityMeasure (μ i)]
    (h1 : ∀ i, Integrable (fun k : ℕ ↦ (k : ℝ)) (μ i))
    {C : ℝ} (hC : ∀ᶠ i in l, ∫ k : ℕ, (k : ℝ) ∂μ i ≤ C)
    {ν : Measure ℕ} [IsFiniteMeasure ν]
    (hmass : ∀ k : ℕ, Tendsto (fun i ↦ (μ i).real {k}) l (𝓝 (ν.real {k}))) :
    IsProbabilityMeasure ν := by
  have hν_le_one : ν.real Set.univ ≤ 1 := by
    have hpartial (N : ℕ) : ∑ k ∈ Finset.range N, ν.real {k} ≤ 1 :=
      le_of_tendsto (tendsto_finsetSum (Finset.range N) fun k _ ↦ hmass k)
        (Eventually.of_forall fun i ↦ by
          rw [sum_measureReal_singleton]
          exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    exact le_of_tendsto_of_tendsto (hasSum_measureReal_singleton ν).tendsto_sum_nat
      tendsto_const_nhds (Eventually.of_forall hpartial)
  have hν_ge_one : 1 ≤ ν.real Set.univ := by
    have hmarkov (N : ℕ) (hN : 0 < N) : 1 - C / (N : ℝ) ≤ ν.real Set.univ := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hpart_ge : ∀ᶠ i in l, 1 - C / (N : ℝ) ≤ ∑ k ∈ Finset.range N, (μ i).real {k} := by
        filter_upwards [hC] with i hiC
        have htail_le : (μ i).real (Set.Ici N) ≤ C / (N : ℝ) := by
          have hIci_le : (N : ℝ) * (μ i).real (Set.Ici N) ≤ ∫ k : ℕ, (k : ℝ) ∂μ i := by
            rw [show (N : ℝ) * (μ i).real (Set.Ici N) = ∫ _ in Set.Ici N, (N : ℝ) ∂μ i by
              rw [setIntegral_const, smul_eq_mul, mul_comm]]
            exact (setIntegral_mono_on (integrableOn_const (C := (N : ℝ))) (h1 i).integrableOn
              measurableSet_Ici fun k hk ↦ Nat.cast_le.mpr hk).trans
                (setIntegral_le_integral (h1 i) (ae_of_all _ fun k ↦ Nat.cast_nonneg k))
          exact (le_div_iff₀' hN_pos).mpr (hIci_le.trans hiC)
        rw [measureReal_Ici_eq_one_sub_sum_range (μ i) N] at htail_le; linarith
      have hsum_ge := ge_of_tendsto (tendsto_finsetSum (Finset.range N) fun k _ ↦ hmass k) hpart_ge
      exact hsum_ge.trans (by
        rw [sum_measureReal_singleton]; exact measureReal_mono (Set.subset_univ _))
    have hlim_sub : Tendsto (fun N : ℕ ↦ 1 - C / (N : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop)
    exact le_of_tendsto hlim_sub (eventually_atTop.mpr ⟨1, hmarkov⟩)
  exact isProbabilityMeasure_iff_real.mpr (le_antisymm hν_le_one hν_ge_one)

section ERealSqueeze

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} [m.NeBot]
  {a : ι → EReal} {b c : κ → ι → EReal} {L U : κ → EReal} {A : EReal}

/-- Two-stage `EReal` lower squeeze: `b k i ≤ a i`, `b k i → L k`, and `L k → A` imply
`A ≤ liminf a l`. -/
theorem liminf_ereal_ge_of_eventually_ge_of_tendsto (hle : ∀ k : κ, ∀ᶠ i in l, b k i ≤ a i)
    (hb : ∀ k : κ, Tendsto (b k) l (𝓝 (L k))) (hL : Tendsto L m (𝓝 A)) : A ≤ liminf a l := by
  rcases l.eq_or_neBot with rfl | _
  · rw [liminf_bot]; exact le_top
  exact le_of_tendsto hL (Eventually.of_forall fun k ↦ by
    rw [← (hb k).liminf_eq]; exact liminf_le_liminf (hle k))

/-- Two-stage `EReal` upper squeeze with `limsup` control at each truncation level. -/
theorem limsup_ereal_le_of_eventually_le_of_limsup_le (hle : ∀ k : κ, ∀ᶠ i in l, a i ≤ c k i)
    (hc : ∀ k : κ, limsup (c k) l ≤ U k) (hU : Tendsto U m (𝓝 A)) : limsup a l ≤ A := by
  rcases l.eq_or_neBot with rfl | _
  · rw [limsup_bot]; exact bot_le
  exact ge_of_tendsto hU (Eventually.of_forall fun k ↦ (limsup_le_limsup (hle k)).trans (hc k))

/-- Two-stage `EReal` upper squeeze: `a i ≤ c k i`, `c k i → U k`, and `U k → A` imply
`limsup a l ≤ A`. -/
theorem limsup_ereal_le_of_eventually_le_of_tendsto (hle : ∀ k : κ, ∀ᶠ i in l, a i ≤ c k i)
    (hc : ∀ k : κ, Tendsto (c k) l (𝓝 (U k))) (hU : Tendsto U m (𝓝 A)) : limsup a l ≤ A :=
  limsup_ereal_le_of_eventually_le_of_limsup_le hle (fun k ↦ by
    rcases l.eq_or_neBot with rfl | _
    · rw [limsup_bot]; exact bot_le
    · exact (hc k).limsup_eq.le) hU

/-- General two-stage `EReal` truncation sandwich convergence. -/
theorem tendsto_of_eventually_truncation_sandwich
    (hb_le : ∀ k : κ, ∀ᶠ i in l, b k i ≤ a i) (hc_le : ∀ k : κ, ∀ᶠ i in l, a i ≤ c k i)
    (hb : ∀ k : κ, Tendsto (b k) l (𝓝 (L k))) (hc : ∀ k : κ, Tendsto (c k) l (𝓝 (U k)))
    (hL : Tendsto L m (𝓝 A)) (hU : Tendsto U m (𝓝 A)) : Tendsto a l (𝓝 A) :=
  tendsto_of_le_liminf_of_limsup_le
    (liminf_ereal_ge_of_eventually_ge_of_tendsto hb_le hb hL)
    (limsup_ereal_le_of_eventually_le_of_tendsto hc_le hc hU)

end ERealSqueeze

/-- Tail-event truncation sandwich on a family of finite measure spaces `(Ω i, μ i)`. -/
theorem tendsto_measureReal_of_truncation_sandwich_family
    {ι κ : Type*} {Ω : ι → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)}
    {l : Filter ι} {m : Filter κ} [m.NeBot]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsFiniteMeasure (μ i)]
    (A : ∀ i, Ω i → ℕ) (dHat dCheck : κ → ∀ i, Ω i → ℕ) (k : ℕ) {L err : κ → ℝ} {c : ℝ}
    (hle : ∀ r : κ, ∀ᶠ i in l, ∀ᵐ ω ∂μ i, dHat r i ω ≤ A i ω)
    (hadd : ∀ r : κ, ∀ᶠ i in l, ∀ᵐ ω ∂μ i, A i ω ≤ dHat r i ω + dCheck r i ω)
    (hdHat_lim : ∀ r : κ, Tendsto (fun i ↦ (μ i).real {ω | k ≤ dHat r i ω}) l (𝓝 (L r)))
    (hL_lim : Tendsto L m (𝓝 c))
    (herr : ∀ r : κ,
      limsup (fun i ↦ ((μ i).real {ω | 1 ≤ dCheck r i ω} : EReal)) l ≤ (err r : EReal))
    (herr_lim : Tendsto err m (𝓝 0)) :
    Tendsto (fun i ↦ (μ i).real {ω | k ≤ A i ω}) l (𝓝 c) := by
  have hb_le (r : κ) : ∀ᶠ i in l,
      ((μ i).real {ω | k ≤ dHat r i ω} : EReal) ≤ ((μ i).real {ω | k ≤ A i ω} : EReal) :=
    (hle r).mono fun i hi ↦ EReal.coe_le_coe_iff.mpr <|
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (hi.mono fun ω hω hk ↦ hk.trans hω))
  have hc_le (r : κ) : ∀ᶠ i in l, ((μ i).real {ω | k ≤ A i ω} : EReal) ≤
      ((μ i).real {ω | k ≤ dHat r i ω} : EReal) +
        ((μ i).real {ω | 1 ≤ dCheck r i ω} : EReal) := by
    filter_upwards [hadd r] with i hi
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have hset : {ω | k ≤ A i ω} ≤ᵐ[μ i] {ω | k ≤ dHat r i ω} ∪ {ω | 1 ≤ dCheck r i ω} :=
      hi.mono fun ω hω hk ↦ (Nat.eq_zero_or_pos (dCheck r i ω)).elim
        (fun hz ↦ Or.inl (hk.trans (by simpa only [hz, add_zero] using hω))) Or.inr
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hset)).trans
      (measureReal_union_le _ _)
  have hinf : (c : EReal) ≤ liminf (fun i ↦ ((μ i).real {ω | k ≤ A i ω} : EReal)) l :=
    liminf_ereal_ge_of_eventually_ge_of_tendsto hb_le
      (fun r ↦ EReal.tendsto_coe.mpr (hdHat_lim r)) (EReal.tendsto_coe.mpr hL_lim)
  have hsup_rhs (r : κ) : limsup (fun i ↦ ((μ i).real {ω | k ≤ dHat r i ω} : EReal) +
      ((μ i).real {ω | 1 ≤ dCheck r i ω} : EReal)) l ≤ (L r : EReal) + (err r : EReal) := by
    rcases l.eq_or_neBot with rfl | _
    · rw [limsup_bot]; exact bot_le
    have hd_lim : limsup (fun i ↦ ((μ i).real {ω | k ≤ dHat r i ω} : EReal)) l = (L r : EReal) :=
      (EReal.tendsto_coe.mpr (hdHat_lim r)).limsup_eq
    exact (EReal.limsup_add_le
      (u := fun i ↦ ((μ i).real {ω | k ≤ dHat r i ω} : EReal))
      (v := fun i ↦ ((μ i).real {ω | 1 ≤ dCheck r i ω} : EReal))
      (Or.inl (hd_lim ▸ EReal.coe_ne_bot _)) (Or.inl (hd_lim ▸ EReal.coe_ne_top _))).trans
        (add_le_add hd_lim.le (herr r))
  have hU : Tendsto (fun r ↦ (L r : EReal) + (err r : EReal)) m (𝓝 (c : EReal)) :=
    (EReal.tendsto_coe.mpr (by simpa only [add_zero] using hL_lim.add herr_lim)).congr
      fun r ↦ EReal.coe_add _ _
  exact EReal.tendsto_coe.mp (tendsto_of_le_liminf_of_limsup_le hinf
    (limsup_ereal_le_of_eventually_le_of_limsup_le hc_le hsup_rhs hU))

/-- Tail-event truncation sandwich on a fixed finite measure space `(Ω, μ)`. -/
theorem tendsto_measureReal_of_truncation_sandwich
    {ι κ Ω : Type*} [MeasurableSpace Ω] {l : Filter ι} {m : Filter κ} [m.NeBot]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A : ι → Ω → ℕ) (dHat dCheck : κ → ι → Ω → ℕ) (k : ℕ)
    {L err : κ → ℝ} {c : ℝ} (hle : ∀ r : κ, ∀ᶠ i in l, ∀ᵐ ω ∂μ, dHat r i ω ≤ A i ω)
    (hadd : ∀ r : κ, ∀ᶠ i in l, ∀ᵐ ω ∂μ, A i ω ≤ dHat r i ω + dCheck r i ω)
    (hdHat_lim : ∀ r : κ, Tendsto (fun i ↦ μ.real {ω | k ≤ dHat r i ω}) l (𝓝 (L r)))
    (hL_lim : Tendsto L m (𝓝 c))
    (herr : ∀ r : κ,
      limsup (fun i ↦ (μ.real {ω | 1 ≤ dCheck r i ω} : EReal)) l ≤ (err r : EReal))
    (herr_lim : Tendsto err m (𝓝 0)) : Tendsto (fun i ↦ μ.real {ω | k ≤ A i ω}) l (𝓝 c) :=
  tendsto_measureReal_of_truncation_sandwich_family (fun _ ↦ μ) A dHat dCheck k hle hadd
    hdHat_lim hL_lim herr herr_lim

/-- Positive witness: `shiftedNatSizeBias (Measure.dirac 2) = Measure.dirac 1`. -/
theorem shiftedNatSizeBias_dirac_two : shiftedNatSizeBias (Measure.dirac 2) = Measure.dirac 1 := by
  refine Measure.ext_of_singleton fun j ↦ ?_
  rw [shiftedNatSizeBias_singleton, natSizeBias_def,
    Measure.weighted_apply _ _ (measurableSet_singleton (j + 1)), lintegral_singleton]
  have hden : ∫⁻ k : ℕ, ((k : ℝ≥0) : ℝ≥0∞) ∂Measure.dirac 2 = 2 := by simp
  rw [hden]
  by_cases hj : j = 1
  · subst hj; simp [ENNReal.inv_mul_cancel]
  · have hne : (2 : ℕ) ∉ ({j + 1} : Set ℕ) := by simp; omega
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne, Ne.symm hj]

/-- Fixed-point witness: `shiftedNatSizeBias (poissonMeasure 1) = poissonMeasure 1`. -/
theorem shiftedNatSizeBias_poissonMeasure_one :
    shiftedNatSizeBias (poissonMeasure 1) = poissonMeasure 1 := by simp

/-- Non-convergence witness: `(Measure.dirac n).real {k} → 0` for all `k : ℕ`, yet `Measure.dirac n`
has no limit in `ProbabilityMeasure ℕ`. -/
theorem tendsto_dirac_nat_singleton_zero :
    (∀ k : ℕ, Tendsto (fun n : ℕ ↦ (Measure.dirac n).real {k}) atTop (𝓝 0)) ∧
      ∀ ν : ProbabilityMeasure ℕ,
        ¬ Tendsto (fun n : ℕ ↦ (Measure.dirac n).toProbabilityMeasure) atTop (𝓝 ν) := by
  have hsing (k : ℕ) : Tendsto (fun n : ℕ ↦ (Measure.dirac n).real {k}) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k + 1, fun n hn ↦ ?_⟩)
    simp only [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton k),
      Set.indicator_of_notMem (show n ∉ ({k} : Set ℕ) by simp only [Set.mem_singleton_iff]; omega),
      ENNReal.toReal_zero]
  refine ⟨hsing, fun ν hν ↦ ?_⟩
  have hzero (k : ℕ) : (ν : Measure ℕ).real {k} = 0 := tendsto_nhds_unique (by
    simpa only [Measure.coe_toProbabilityMeasure] using
      tendsto_iff_forall_tendsto_singleton_anyFilter.mp hν k) (hsing k)
  have hsum := hasSum_measureReal_singleton_prob (ν : Measure ℕ)
  rw [show (fun k : ℕ ↦ (ν : Measure ℕ).real {k}) = 0 from funext hzero] at hsum
  exact one_ne_zero (hsum.unique hasSum_zero)

end ProbabilityTheory
