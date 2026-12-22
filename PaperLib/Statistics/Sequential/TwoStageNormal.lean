/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Two-Stage Simultaneous Normal Estimation and Indifference-Zone Ranking

This module formalizes the two-stage sequential procedure of Stein (1945) and Bechhofer,
Dunnett, and Sobel (1954) for simultaneous fixed-width confidence estimation and
indifference-zone ranking of normal population means with heterogeneous known variance weights
$a_j > 0$ and an unknown common noise scale $\sigma \ge 0$, under standard Lean axioms.

## Main definitions

- `ProbabilityTheory.stageOneSampleMean`: stage-one sample mean
  $\bar{y}_j^{(1)} = r_0^{-1} \sum_{r=0}^{r_0-1} y_{j,r}$ for population $j$.
- `ProbabilityTheory.pooledWeightedSampleVar`: pooled weighted stage-one sample variance
  $S_0^2 = (d(r_0 - 1))^{-1} \sum_j a_j^{-1} \sum_{r=0}^{r_0-1} (y_{j,r} - \bar{y}_j^{(1)})^2$.
- `ProbabilityTheory.twoStageRepCount`: data-dependent total replication count
  $R_j = \max(r_0, \lceil a_j h^2 \max(s^2, 0) / \Delta^2 \rceil_+)$.
- `ProbabilityTheory.twoStageSampleMean`: two-stage sample mean estimator
  $\hat{\mu}_j = R_j^{-1} \sum_{r=0}^{R_j-1} y_{j,r}$.
- `ProbabilityTheory.twoStageCriticalConst`: variance-free critical multiplier
  $h(d, r_0, \alpha) > 0$.

## Main results

- `ProbabilityTheory.indepFun_stageOneSampleMean_pooledWeightedSampleVar`,
  `ProbabilityTheory.indepFun_stageOne_stageTwoInnovations`,
  `ProbabilityTheory.indepFun_pooledWeightedSampleVar_stageOneMean_and_stageTwo`:
  Cochran stage-one independence of sample means, pooled sample variance, and stage-two
  innovations via orthogonal projection of `stdGaussian`.
- `ProbabilityTheory.hasLaw_pooledWeightedSampleVar_chiSquared`: chi-squared law
  $\chi^2_{d(r_0 - 1)}$ of $d(r_0 - 1) S_0^2 / \sigma^2$.
- `ProbabilityTheory.measureReal_forall_abs_twoStageSampleMean_sub_lt_ge` and
  `ProbabilityTheory.measureReal_twoStageSampleMean_ranking_ge`: Stein simultaneous
  fixed-width confidence and Bechhofer–Dunnett–Sobel indifference-zone ranking guarantees of
  coverage at least $1 - \alpha$ for all $\sigma \ge 0$.
- `ProbabilityTheory.exists_sigma_fixedSampleMean_measureReal_lt`: Dantzig (1940)
  fixed-sample impossibility showing no deterministic sample size achieves uniform coverage.

## References

* G. B. Dantzig (1940), *On the non-existence of tests of "Student's" hypothesis having power
  functions independent of $\sigma$*, Ann. Math. Statist. 11(2), 186–192,
  DOI `10.1214/aoms/1177731912`.
* C. Stein (1945), *A two-sample test for a linear hypothesis whose power is independent of the
  variance*, Ann. Math. Statist. 16(3), 243–258, DOI `10.1214/aoms/1177731088`.
* R. E. Bechhofer, C. W. Dunnett, and M. Sobel (1954), *A two-sample multiple decision procedure
  for ranking means of normal populations with a common unknown variance*, Biometrika 41(1/2),
  170–176, DOI `10.2307/2333014`.
* D. Siegmund (1985), *Sequential Analysis: Tests and Confidence Intervals*, Springer Series in
  Statistics, Springer, New York, DOI `10.1007/978-1-4757-1862-1`.
* E. L. Lehmann and J. P. Romano (2005), *Testing Statistical Hypotheses*, 3rd ed., Springer Texts
  in Statistics, Springer, New York, DOI `10.1007/0-387-27605-x`.
* Hao Huang, Zelda B. Zabinsky, *Non-linear Multi-objective Optimization with Probabilistic
  Branch and Bound*, arXiv:2506.04554 (2025) (source licensed under CC BY 4.0).

## Tags

sequential analysis, Stein two-stage procedure, simultaneous confidence intervals,
indifference-zone ranking, Cochran theorem, Dantzig impossibility
-/

public section

open Filter Finset Function MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

section Definitions

private lemma measurable_uncurry_nat {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (f : ℕ → X → Y) (hf : ∀ n, Measurable (f n)) : Measurable (fun p : ℕ × X ↦ f p.1 p.2) := by
  intro s hs
  rw [show (fun p : ℕ × X ↦ f p.1 p.2) ⁻¹' s = ⋃ n : ℕ, ({n} : Set ℕ) ×ˢ (f n ⁻¹' s) by
    ext ⟨n, x⟩; simp]
  exact MeasurableSet.iUnion fun n ↦ (MeasurableSet.singleton n).prod (hf n hs)

/-- Stage-one sample mean $\bar{y}_j^{(1)} = r_0^{-1} \sum_{r=0}^{r_0-1} y_{j,r}$ of population
$j$ from its first $r_0$ observations. -/
@[expose] noncomputable def stageOneSampleMean {ι : Type*} (r₀ : ℕ) (y : ι → ℕ → ℝ) (j : ι) :
    ℝ :=
  (r₀ : ℝ)⁻¹ * ∑ r ∈ Finset.range r₀, y j r

/-- Evaluation formula for `ProbabilityTheory.stageOneSampleMean`. -/
@[simp, grind =]
lemma stageOneSampleMean_apply {ι : Type*} (r₀ : ℕ) (y : ι → ℕ → ℝ) (j : ι) :
    stageOneSampleMean r₀ y j = (r₀ : ℝ)⁻¹ * ∑ r ∈ Finset.range r₀, y j r := rfl

/-- Pooled weighted stage-one sample variance estimator
$S_0^2 = (d(r_0 - 1))^{-1} \sum_j a_j^{-1} \sum_{r=0}^{r_0-1} (y_{j,r} - \bar{y}_j^{(1)})^2$. -/
@[expose] noncomputable def pooledWeightedSampleVar {ι : Type*} [Fintype ι] (r₀ : ℕ) (a : ι → ℝ)
    (y : ι → ℕ → ℝ) : ℝ :=
  ((Fintype.card ι * (r₀ - 1) : ℕ) : ℝ)⁻¹ *
    ∑ j : ι, (a j)⁻¹ * ∑ r ∈ Finset.range r₀, (y j r - stageOneSampleMean r₀ y j) ^ 2

/-- For nonnegative weights $a_j \ge 0$, `pooledWeightedSampleVar` is nonnegative. -/
theorem pooledWeightedSampleVar_nonneg {ι : Type*} [Fintype ι] (r₀ : ℕ) {a : ι → ℝ}
    (ha : ∀ j, 0 ≤ a j) (y : ι → ℕ → ℝ) : 0 ≤ pooledWeightedSampleVar r₀ a y :=
  mul_nonneg (by positivity) <| Finset.sum_nonneg fun j _ ↦
    mul_nonneg (inv_nonneg.mpr (ha j)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Total replication count $R_j = \max(r_0, \lceil a_j h^2 \max(s^2, 0) / \Delta^2 \rceil_+)$
for population $j$ given stage-one variance estimate $s^2$. -/
@[expose] noncomputable def twoStageRepCount {ι : Type*} (r₀ : ℕ) (h Δ : ℝ) (a : ι → ℝ)
    (sSq : ℝ) (j : ι) : ℕ :=
  max r₀ ⌈a j * (h ^ 2 * max sSq 0) / Δ ^ 2⌉₊

/-- Evaluation formula for `ProbabilityTheory.twoStageRepCount`. -/
@[simp, grind =]
lemma twoStageRepCount_apply {ι : Type*} (r₀ : ℕ) (h Δ : ℝ) (a : ι → ℝ) (sSq : ℝ) (j : ι) :
    twoStageRepCount r₀ h Δ a sSq j = max r₀ ⌈a j * (h ^ 2 * max sSq 0) / Δ ^ 2⌉₊ := rfl

/-- Every population receives at least $r_0$ total replications. -/
theorem le_twoStageRepCount {ι : Type*} (r₀ : ℕ) (h Δ : ℝ) (a : ι → ℝ) (sSq : ℝ) (j : ι) :
    r₀ ≤ twoStageRepCount r₀ h Δ a sSq j := le_max_left _ _

/-- The total replication count dominates the rounded variance-adaptive target. -/
theorem ceil_le_twoStageRepCount {ι : Type*} (r₀ : ℕ) (h Δ : ℝ) (a : ι → ℝ) (sSq : ℝ) (j : ι) :
    ⌈a j * (h ^ 2 * max sSq 0) / Δ ^ 2⌉₊ ≤ twoStageRepCount r₀ h Δ a sSq j := le_max_right _ _

/-- Two-stage sample mean $\hat{\mu}_j = R_j^{-1} \sum_{r=0}^{R_j-1} y_{j,r}$ using
`pooledWeightedSampleVar` to determine `twoStageRepCount`. -/
@[expose] noncomputable def twoStageSampleMean {ι : Type*} [Fintype ι] (r₀ : ℕ) (h Δ : ℝ)
    (a : ι → ℝ) (y : ι → ℕ → ℝ) (j : ι) : ℝ :=
  let R := twoStageRepCount r₀ h Δ a (pooledWeightedSampleVar r₀ a y) j
  (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R, y j r

/-- Evaluation formula for `ProbabilityTheory.twoStageSampleMean`. -/
lemma twoStageSampleMean_apply {ι : Type*} [Fintype ι] (r₀ : ℕ) (h Δ : ℝ) (a : ι → ℝ)
    (y : ι → ℕ → ℝ) (j : ι) :
    twoStageSampleMean r₀ h Δ a y j =
      (twoStageRepCount r₀ h Δ a (pooledWeightedSampleVar r₀ a y) j : ℝ)⁻¹ *
        ∑ r ∈ Finset.range (twoStageRepCount r₀ h Δ a (pooledWeightedSampleVar r₀ a y) j),
          y j r := rfl

/-- Variance-free critical constant $h(d, r_0, \alpha)$ depending only on the number of
populations $d$, initial sample size $r_0$, and error tolerance $\alpha$. -/
@[expose] noncomputable def twoStageCriticalConst (d r₀ : ℕ) (α : ℝ) : ℝ :=
  if 0 < d ∧ 2 ≤ r₀ ∧ α ∈ Set.Ioo 0 1 then
    2 * √(2 * Real.log (4 * (d : ℝ) / α)) / √(α ^ 2 / (16 * ((d * (r₀ - 1) : ℕ) : ℝ)))
  else 1

/-- Unfolding formula for `ProbabilityTheory.twoStageCriticalConst`. -/
lemma twoStageCriticalConst_def (d r₀ : ℕ) (α : ℝ) :
    twoStageCriticalConst d r₀ α =
      if 0 < d ∧ 2 ≤ r₀ ∧ α ∈ Set.Ioo 0 1 then
        2 * √(2 * Real.log (4 * (d : ℝ) / α)) / √(α ^ 2 / (16 * ((d * (r₀ - 1) : ℕ) : ℝ)))
      else 1 := rfl

end Definitions

end ProbabilityTheory

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

section DefinitionsAPI

/-- At stage-one sample size `0`, `stageOneSampleMean` vanishes. -/
theorem stageOneSampleMean_zero {ι : Type*} (y : ι → ℕ → ℝ) (j : ι) :
    stageOneSampleMean 0 y j = 0 := by
  simp

/-- For `1 ≤ r₀`, the stage-one sample mean of a replication-constant sequence equals `c j`. -/
theorem stageOneSampleMean_const {ι : Type*} {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (c : ι → ℝ) (j : ι) :
    stageOneSampleMean r₀ (fun i _ ↦ c i) j = c j := by
  have hr₀_ne : (r₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [inv_mul_cancel_left₀ hr₀_ne]

/-- Additivity of `stageOneSampleMean` in the observation array. -/
theorem stageOneSampleMean_add {ι : Type*} (r₀ : ℕ) (y₁ y₂ : ι → ℕ → ℝ) (j : ι) :
    stageOneSampleMean r₀ (fun i r ↦ y₁ i r + y₂ i r) j =
      stageOneSampleMean r₀ y₁ j + stageOneSampleMean r₀ y₂ j := by
  simp only [stageOneSampleMean_apply, Finset.sum_add_distrib, mul_add]

/-- Coordinatewise homogeneity of `stageOneSampleMean`. -/
theorem stageOneSampleMean_smul {ι : Type*} (r₀ : ℕ) (c : ι → ℝ) (y : ι → ℕ → ℝ) (j : ι) :
    stageOneSampleMean r₀ (fun i r ↦ c i * y i r) j = c j * stageOneSampleMean r₀ y j := by
  simp only [stageOneSampleMean_apply, ← Finset.mul_sum]; ring

/-- Affine transformation law for `stageOneSampleMean` when `1 ≤ r₀`. -/
theorem stageOneSampleMean_affine {ι : Type*} {r₀ : ℕ} (hr₀ : 1 ≤ r₀)
    (μ a : ι → ℝ) (σ : ℝ) (z : ι → ℕ → ℝ) (j : ι) :
    stageOneSampleMean r₀ (fun i r ↦ μ i + √(a i) * σ * z i r) j =
      μ j + √(a j) * σ * stageOneSampleMean r₀ z j := by
  rw [stageOneSampleMean_add, stageOneSampleMean_const hr₀, stageOneSampleMean_smul]

/-- Measurability of `stageOneSampleMean` for measurable observation processes. -/
@[fun_prop]
theorem measurable_stageOneSampleMean {ι Ω : Type*} [MeasurableSpace Ω] (r₀ : ℕ)
    {Y : ι → ℕ → Ω → ℝ} (hY : ∀ j r, Measurable (Y j r)) (j : ι) :
    Measurable (fun ω ↦ stageOneSampleMean r₀ (fun i r ↦ Y i r ω) j) :=
  measurable_const.mul (Finset.measurable_sum _ fun r _ ↦ hY j r)

/-- Evaluation formula for `ProbabilityTheory.pooledWeightedSampleVar`. -/
theorem pooledWeightedSampleVar_apply {ι : Type*} [Fintype ι] (r₀ : ℕ) (a : ι → ℝ)
    (y : ι → ℕ → ℝ) :
    pooledWeightedSampleVar r₀ a y = ((Fintype.card ι * (r₀ - 1) : ℕ) : ℝ)⁻¹ *
      ∑ j : ι, (a j)⁻¹ * ∑ r ∈ Finset.range r₀, (y j r - stageOneSampleMean r₀ y j) ^ 2 := rfl

/-- For `1 ≤ r₀`, the pooled weighted sample variance of a replication-constant sequence is `0`. -/
theorem pooledWeightedSampleVar_const {ι : Type*} [Fintype ι] {r₀ : ℕ} (hr₀ : 1 ≤ r₀)
    (a c : ι → ℝ) : pooledWeightedSampleVar r₀ a (fun i _ ↦ c i) = 0 := by
  rw [pooledWeightedSampleVar_apply]
  simp_rw [stageOneSampleMean_const hr₀]
  simp

/-- Affine transformation law for `pooledWeightedSampleVar` with positive weights `a j > 0`. -/
theorem pooledWeightedSampleVar_affine {ι : Type*} [Fintype ι] {r₀ : ℕ} (hr₀ : 1 ≤ r₀)
    (μ a : ι → ℝ) (ha : ∀ j, 0 < a j) (σ : ℝ) (z : ι → ℕ → ℝ) :
    pooledWeightedSampleVar r₀ a (fun i r ↦ μ i + √(a i) * σ * z i r) =
      σ ^ 2 * ((Fintype.card ι * (r₀ - 1) : ℕ) : ℝ)⁻¹ *
        ∑ j : ι, ∑ r ∈ Finset.range r₀, (z j r - stageOneSampleMean r₀ z j) ^ 2 := by
  rw [pooledWeightedSampleVar_apply]
  have hterm : ∀ j : ι, (a j)⁻¹ * ∑ r ∈ Finset.range r₀, (μ j + √(a j) * σ * z j r -
        stageOneSampleMean r₀ (fun i s ↦ μ i + √(a i) * σ * z i s) j) ^ 2 =
      σ ^ 2 * ∑ r ∈ Finset.range r₀, (z j r - stageOneSampleMean r₀ z j) ^ 2 := fun j ↦ by
    have hsum : ∑ r ∈ Finset.range r₀, (μ j + √(a j) * σ * z j r -
          stageOneSampleMean r₀ (fun i s ↦ μ i + √(a i) * σ * z i s) j) ^ 2 =
        ∑ r ∈ Finset.range r₀, (a j * σ ^ 2) * (z j r - stageOneSampleMean r₀ z j) ^ 2 :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [stageOneSampleMean_affine hr₀ μ a σ z j]
        linear_combination
          (σ ^ 2 * (z j r - stageOneSampleMean r₀ z j) ^ 2) * Real.sq_sqrt (ha j).le
    rw [hsum, ← Finset.mul_sum]; field_simp [(ha j).ne']
  simp_rw [hterm, ← Finset.mul_sum]; ring

/-- Measurability of `pooledWeightedSampleVar` for measurable observation processes. -/
@[fun_prop]
theorem measurable_pooledWeightedSampleVar {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (r₀ : ℕ) (a : ι → ℝ) {Y : ι → ℕ → Ω → ℝ} (hY : ∀ j r, Measurable (Y j r)) :
    Measurable (fun ω ↦ pooledWeightedSampleVar r₀ a (fun i r ↦ Y i r ω)) :=
  measurable_const.mul <| Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul <| Finset.measurable_sum _ fun r _ ↦
      ((hY j r).sub (measurable_stageOneSampleMean r₀ hY j)).pow_const 2

/-- When `0 < r₀`, the total replication count is strictly positive. -/
theorem twoStageRepCount_pos {ι : Type*} {r₀ : ℕ} (hr₀ : 0 < r₀) (h Δ : ℝ) (a : ι → ℝ)
    (sSq : ℝ) (j : ι) : 0 < twoStageRepCount r₀ h Δ a sSq j :=
  lt_of_lt_of_le hr₀ (le_twoStageRepCount r₀ h Δ a sSq j)

/-- When the variance estimate is nonpositive (`sSq ≤ 0`), `twoStageRepCount` equals `r₀`. -/
theorem twoStageRepCount_of_nonpos {ι : Type*} (r₀ : ℕ) (h Δ : ℝ) (a : ι → ℝ) {sSq : ℝ}
    (hs : sSq ≤ 0) (j : ι) : twoStageRepCount r₀ h Δ a sSq j = r₀ := by
  simp [max_eq_right hs]

/-- For nonnegative weight `a j ≥ 0`, `twoStageRepCount` is monotone in `sSq`. -/
@[gcongr]
theorem twoStageRepCount_mono_sSq {ι : Type*} (r₀ : ℕ) (h Δ : ℝ) {a : ι → ℝ} (j : ι)
    (ha : 0 ≤ a j) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    twoStageRepCount r₀ h Δ a s₁ j ≤ twoStageRepCount r₀ h Δ a s₂ j := by
  simp only [twoStageRepCount_apply]
  refine max_le_max le_rfl (Nat.ceil_mono ?_)
  gcongr

/-- Measurability of `twoStageRepCount` in the stage-one variance estimate `sSq`. -/
@[fun_prop]
theorem measurable_twoStageRepCount {ι : Type*} (r₀ : ℕ) (h Δ : ℝ) (a : ι → ℝ) (j : ι) :
    Measurable (fun sSq : ℝ ↦ twoStageRepCount r₀ h Δ a sSq j) :=
  measurable_const.max (Nat.ceil_mono.measurable.comp ((measurable_const.mul
    (measurable_const.mul (measurable_id.max measurable_const))).div measurable_const))

/-- For `1 ≤ r₀`, the two-stage sample mean of a replication-constant sequence equals `c j`. -/
theorem twoStageSampleMean_const {ι : Type*} [Fintype ι] {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (h Δ : ℝ)
    (a c : ι → ℝ) (j : ι) : twoStageSampleMean r₀ h Δ a (fun i _ ↦ c i) j = c j := by
  have hR_ne : (twoStageRepCount r₀ h Δ a
      (pooledWeightedSampleVar r₀ a fun i _ ↦ c i) j : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (twoStageRepCount_pos (by omega) h Δ a _ j)).ne'
  rw [twoStageSampleMean_apply, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    inv_mul_cancel_left₀ hR_ne]

/-- Measurability of `twoStageSampleMean` for measurable observation processes. -/
@[fun_prop]
theorem measurable_twoStageSampleMean {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] (r₀ : ℕ)
    (h Δ : ℝ) (a : ι → ℝ) {Y : ι → ℕ → Ω → ℝ} (hY : ∀ j r, Measurable (Y j r)) (j : ι) :
    Measurable (fun ω ↦ twoStageSampleMean r₀ h Δ a (fun i r ↦ Y i r ω) j) := by
  have hR : Measurable fun ω ↦
      twoStageRepCount r₀ h Δ a (pooledWeightedSampleVar r₀ a fun i r ↦ Y i r ω) j :=
    (measurable_twoStageRepCount r₀ h Δ a j).comp (measurable_pooledWeightedSampleVar r₀ a hY)
  have hsum := (measurable_uncurry_nat
    (fun n (ω : Ω) ↦ ∑ r ∈ Finset.range n, Y j r ω)
    fun _ ↦ Finset.measurable_sum _ fun r _ ↦ hY j r).comp (hR.prodMk measurable_id)
  exact Measurable.mul ((measurable_from_nat (f := fun n : ℕ ↦ (n : ℝ)⁻¹)).comp hR) hsum

/-- Formula for `twoStageCriticalConst` on the valid parameter domain. -/
theorem twoStageCriticalConst_eq {d r₀ : ℕ} (hd : 0 < d) (hr₀ : 2 ≤ r₀) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) :
    twoStageCriticalConst d r₀ α =
      2 * √(2 * Real.log (4 * (d : ℝ) / α)) / √(α ^ 2 / (16 * ((d * (r₀ - 1) : ℕ) : ℝ))) := by
  simp [twoStageCriticalConst, hd, hr₀, hα]

/-- Fallback value `1` for `twoStageCriticalConst` outside its valid parameter domain. -/
theorem twoStageCriticalConst_of_not_mem {d r₀ : ℕ} {α : ℝ}
    (hnot : ¬(0 < d ∧ 2 ≤ r₀ ∧ α ∈ Set.Ioo 0 1)) :
    twoStageCriticalConst d r₀ α = 1 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hnot

end DefinitionsAPI

end PaperLib.ProbabilityTheory

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory

/-- `ProbabilityTheory.twoStageCriticalConst` is strictly positive for all arguments. -/
theorem twoStageCriticalConst_pos (d r₀ : ℕ) (α : ℝ) : 0 < twoStageCriticalConst d r₀ α := by
  by_cases hcond : 0 < d ∧ 2 ≤ r₀ ∧ α ∈ Set.Ioo 0 1
  · rcases hcond with ⟨hd, hr₀, hα0, hα1⟩
    rw [twoStageCriticalConst_eq hd hr₀ ⟨hα0, hα1⟩]
    have hν : (0 : ℝ) < (d * (r₀ - 1) : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hd (by omega))
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hlog : 0 < Real.log (4 * (d : ℝ) / α) :=
      Real.log_pos ((one_lt_div hα0).mpr (by linarith))
    exact div_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr (by positivity)))
      (Real.sqrt_pos.mpr (by positivity))
  · rw [twoStageCriticalConst_of_not_mem hcond]; exact zero_lt_one

section CochranStageOne

private noncomputable def rowConstEmbed (ι : Type*) (r₀ : ℕ) :
    (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (ι × Fin r₀) where
  toFun v := WithLp.toLp 2 fun p ↦ v p.1
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private noncomputable def rowMeanVec {ι : Type*} (r₀ : ℕ)
    (x : EuclideanSpace ℝ (ι × Fin r₀)) : EuclideanSpace ℝ (ι × Fin r₀) :=
  rowConstEmbed ι r₀ fun j ↦ (r₀ : ℝ)⁻¹ * ∑ s : Fin r₀, x (j, s)

private lemma sub_rowMeanVec_mem_orthogonal {ι : Type*} [Fintype ι] {r₀ : ℕ} (hr₀ : 1 ≤ r₀)
    (x : EuclideanSpace ℝ (ι × Fin r₀)) :
    x - rowMeanVec r₀ x ∈ (LinearMap.range (rowConstEmbed ι r₀))ᗮ := by
  have hr₀_ne : (r₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Submodule.mem_orthogonal]; rintro _ ⟨v, rfl⟩
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hinner : ∀ s : Fin r₀, ⟪rowConstEmbed ι r₀ v (j, s), (x - rowMeanVec r₀ x) (j, s)⟫ =
      v j * (x (j, s) - (r₀ : ℝ)⁻¹ * ∑ t : Fin r₀, x (j, t)) := fun s ↦ by
    simp [rowConstEmbed, rowMeanVec, mul_comm]
  simp_rw [hinner, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel_left₀ hr₀_ne, sub_self, mul_zero]

private lemma orthogonalProjection_rowConst_eq {ι : Type*} [Fintype ι] {r₀ : ℕ} (hr₀ : 1 ≤ r₀)
    (x : EuclideanSpace ℝ (ι × Fin r₀)) :
    ((LinearMap.range (rowConstEmbed ι r₀)).orthogonalProjectionOnto x :
        EuclideanSpace ℝ (ι × Fin r₀)) = rowMeanVec r₀ x := by
  have hmem : rowMeanVec r₀ x ∈ LinearMap.range (rowConstEmbed ι r₀) := ⟨_, rfl⟩
  conv_lhs => rw [show x = rowMeanVec r₀ x + (x - rowMeanVec r₀ x) from (add_sub_cancel _ _).symm]
  rw [map_add, Submodule.coe_add,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨rowMeanVec r₀ x, hmem⟩,
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
      (sub_rowMeanVec_mem_orthogonal hr₀ x), ZeroMemClass.coe_zero, add_zero]

private lemma orthogonalProjection_rowConst_orth_eq {ι : Type*} [Fintype ι] {r₀ : ℕ}
    (hr₀ : 1 ≤ r₀) (x : EuclideanSpace ℝ (ι × Fin r₀)) :
    ((LinearMap.range (rowConstEmbed ι r₀))ᗮ.orthogonalProjectionOnto x :
        EuclideanSpace ℝ (ι × Fin r₀)) = x - rowMeanVec r₀ x := by
  have hmem : rowMeanVec r₀ x ∈ LinearMap.range (rowConstEmbed ι r₀) := ⟨_, rfl⟩
  conv_lhs => rw [show x = rowMeanVec r₀ x + (x - rowMeanVec r₀ x) from (add_sub_cancel _ _).symm]
  rw [map_add, Submodule.coe_add,
    Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero hmem,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      ⟨x - rowMeanVec r₀ x, sub_rowMeanVec_mem_orthogonal hr₀ x⟩, ZeroMemClass.coe_zero, zero_add]

private lemma finrank_rowConst_orth {ι : Type*} [Fintype ι] {r₀ : ℕ} (hr₀ : 1 ≤ r₀) :
    Module.finrank ℝ (LinearMap.range (rowConstEmbed ι r₀))ᗮ = Fintype.card ι * (r₀ - 1) := by
  have hinj : Function.Injective (rowConstEmbed ι r₀) := fun u v huv ↦
    funext fun j ↦ congr_arg (fun w : EuclideanSpace ℝ (ι × Fin r₀) ↦ w (j, ⟨0, by omega⟩)) huv
  have htot := Submodule.finrank_add_finrank_orthogonal (LinearMap.range (rowConstEmbed ι r₀))
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, finrank_euclideanSpace,
    Fintype.card_prod, Fintype.card_fin] at htot
  have : Fintype.card ι + Fintype.card ι * (r₀ - 1) = Fintype.card ι * r₀ := by
    cases r₀ with | zero => omega | succ k => simp [Nat.mul_succ, Nat.add_comm]
  omega

private lemma exists_measurable_gaussianFamily {α Ω : Type*} [Countable α] [MeasurableSpace Ω]
    {P : Measure Ω} {Z : α → Ω → ℝ} (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ p, HasLaw (Z p) (gaussianReal 0 1) P) :
    ∃ Z' : α → Ω → ℝ, (∀ p, Measurable (Z' p)) ∧ iIndepFun Z' P ∧
      (∀ p, HasLaw (Z' p) (gaussianReal 0 1) P) ∧ (∀ᵐ ω ∂P, ∀ p, Z p ω = Z' p ω) := by
  let Z' : α → Ω → ℝ := fun p ↦ ((hZ_law p).aemeasurable).mk (Z p)
  have hae : ∀ p, Z p =ᵐ[P] Z' p := fun p ↦ ((hZ_law p).aemeasurable).ae_eq_mk
  exact ⟨Z', fun p ↦ ((hZ_law p).aemeasurable).measurable_mk, hZ_indep.congr hae,
    fun p ↦ (hZ_law p).congr (hae p).symm, ae_all_iff.mpr hae⟩

private lemma hasLaw_stageOneVec_stdGaussian {ι : Type*} [Fintype ι] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (r₀ : ℕ) {Z : ι × ℕ → Ω → ℝ}
    (hZ_indep : iIndepFun Z P) (hZ_law : ∀ p, HasLaw (Z p) (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (fun p : ι × Fin r₀ ↦ Z (p.1, p.2.val) ω))
      (stdGaussian (EuclideanSpace ℝ (ι × Fin r₀))) P := by
  have hemb : Function.Injective (fun p : ι × Fin r₀ ↦ (p.1, p.2.val)) := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
    simp only [Prod.mk.injEq, Fin.val_inj] at h; exact Prod.ext h.1 h.2
  exact (HasLaw.mk (PiLp.continuous_toLp 2 _).measurable.aemeasurable
    map_pi_eq_stdGaussian).fun_comp
      ((hZ_indep.precomp hemb).hasLaw_pi fun p ↦ hZ_law (p.1, p.2.val))

private lemma indepFun_stageOneVec_stageTwo {ι Ω : Type*} [Finite ι] [MeasurableSpace Ω]
    {P : Measure Ω} (r₀ : ℕ) {Z : ι × ℕ → Ω → ℝ} (hZ_meas : ∀ p, Measurable (Z p))
    (hZ_indep : iIndepFun Z P) :
    IndepFun (fun ω ↦ WithLp.toLp 2 (fun p : ι × Fin r₀ ↦ Z (p.1, p.2.val) ω))
      (fun ω (p : ι × ℕ) ↦ Z (p.1, r₀ + p.2) ω) P := by
  let S : Set (ι × ℕ) := {p | p.2 < r₀}
  let T : Set (ι × ℕ) := {p | r₀ ≤ p.2}
  have hST : Disjoint S T :=
    Set.disjoint_left.mpr fun _ (h₁ : _ < r₀) (h₂ : r₀ ≤ _) ↦ not_lt_of_ge h₂ h₁
  have hφ : Measurable (fun u : S → ℝ ↦
      WithLp.toLp 2 (fun p : ι × Fin r₀ ↦ u ⟨(p.1, p.2.val), p.2.isLt⟩)) :=
    (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  have hψ : Measurable (fun v : T → ℝ ↦
      fun p : ι × ℕ ↦ v ⟨(p.1, r₀ + p.2), Nat.le_add_right _ _⟩) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  exact (hZ_indep.indepFun_set S T hST hZ_meas).comp hφ hψ

private lemma indepFun_snd_prod_of_indepFun_comp {Ω α β₁ β₂ γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β₁] [MeasurableSpace β₂] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {W : Ω → γ} {f : α → β₁} {g : α → β₂}
    (hU : Measurable U) (hW : Measurable W) (hf : Measurable f) (hg : Measurable g)
    (hUW : IndepFun U W P) (hfg : IndepFun (fun ω ↦ f (U ω)) (fun ω ↦ g (U ω)) P) :
    IndepFun (fun ω ↦ g (U ω)) (fun ω ↦ (f (U ω), W ω)) P := by
  have hm_fU : Measurable fun ω ↦ f (U ω) := hf.comp hU
  have hm_gU : Measurable fun ω ↦ g (U ω) := hg.comp hU
  refine (indepFun_iff_map_prod_eq_prod_map_map hm_gU.aemeasurable
    (hm_fU.prodMk hW).aemeasurable).mpr ?_
  have hmap_fW := (indepFun_iff_map_prod_eq_prod_map_map hm_fU.aemeasurable hW.aemeasurable).mp
    (hUW.comp hf measurable_id)
  have hmap_triple : P.map (fun ω ↦ ((f (U ω), g (U ω)), W ω)) =
      ((P.map fun ω ↦ f (U ω)).prod (P.map fun ω ↦ g (U ω))).prod (P.map W) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hm_fU.prodMk hm_gU).aemeasurable
      hW.aemeasurable).mp (hUW.comp (hf.prodMk hg) measurable_id),
      (indepFun_iff_map_prod_eq_prod_map_map hm_fU.aemeasurable hm_gU.aemeasurable).mp hfg]
  let e : (β₁ × β₂) × γ → β₂ × (β₁ × γ) := MeasurableEquiv.prodAssoc ∘ Prod.map Prod.swap id
  have he_meas : Measurable e :=
    MeasurableEquiv.prodAssoc.measurable.comp (measurable_swap.prodMap measurable_id)
  change P.map (e ∘ fun ω ↦ ((f (U ω), g (U ω)), W ω)) = _
  rw [← Measure.map_map he_meas ((hm_fU.prodMk hm_gU).prodMk hW), hmap_triple,
    ← Measure.map_map MeasurableEquiv.prodAssoc.measurable
      (measurable_swap.prodMap measurable_id),
    ← Measure.map_prod_map _ _ measurable_swap measurable_id, Measure.prod_swap, Measure.map_id,
    Measure.prodAssoc_prod, hmap_fW]

private lemma stageOneMean_and_var_from_proj {ι : Type*} [Fintype ι] {r₀ : ℕ} (hr₀ : 1 ≤ r₀)
    (μ a : ι → ℝ) (ha : ∀ j, 0 < a j) (σ : ℝ) (z : ι → ℕ → ℝ) :
    let u : EuclideanSpace ℝ (ι × Fin r₀) := WithLp.toLp 2 fun p : ι × Fin r₀ ↦ z p.1 p.2.val
    let M := LinearMap.range (rowConstEmbed ι r₀)
    (fun j ↦ stageOneSampleMean r₀ (fun i r ↦ μ i + √(a i) * σ * z i r) j) =
        (fun j ↦ μ j + √(a j) * σ *
          (M.orthogonalProjectionOnto u : EuclideanSpace ℝ (ι × Fin r₀)) (j, ⟨0, by omega⟩)) ∧
      pooledWeightedSampleVar r₀ a (fun i r ↦ μ i + √(a i) * σ * z i r) =
        σ ^ 2 * ((Fintype.card ι * (r₀ - 1) : ℕ) : ℝ)⁻¹ *
          ‖Mᗮ.orthogonalProjectionOnto u‖ ^ 2 := by
  intro u M; constructor
  · funext j; rw [stageOneSampleMean_affine hr₀ μ a σ z j, orthogonalProjection_rowConst_eq hr₀ u]
    simp only [u, rowMeanVec, rowConstEmbed, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      stageOneSampleMean_apply]
    rw [← Fin.sum_univ_eq_sum_range (fun s ↦ z j s) r₀]
  · rw [pooledWeightedSampleVar_affine hr₀ μ a ha σ z, ← Submodule.norm_coe,
      orthogonalProjection_rowConst_orth_eq hr₀ u, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Fin.sum_univ_eq_sum_range (fun r ↦ (z j r - stageOneSampleMean r₀ z j) ^ 2) r₀]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [u, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, rowMeanVec, rowConstEmbed,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [Fin.sum_univ_eq_sum_range (fun s ↦ z j s) r₀, stageOneSampleMean_apply]

/-- **Stage-one variance independence from stage-one means and stage-two innovations**:
`pooledWeightedSampleVar` is independent of the pair consisting of the stage-one sample mean
vector and all stage-two standard Gaussian innovations. -/
theorem indepFun_pooledWeightedSampleVar_stageOneMean_and_stageTwo
    {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (μ a : ι → ℝ) (ha : ∀ j, 0 < a j)
    (σ : ℝ) {Z : ι × ℕ → Ω → ℝ} (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ p, HasLaw (Z p) (gaussianReal 0 1) P) :
    IndepFun
      (fun ω ↦ pooledWeightedSampleVar r₀ a (fun i r ↦ μ i + √(a i) * σ * Z (i, r) ω))
      (fun ω ↦ (fun j ↦ stageOneSampleMean r₀ (fun i r ↦ μ i + √(a i) * σ * Z (i, r) ω) j,
        fun p : ι × ℕ ↦ Z (p.1, r₀ + p.2) ω)) P := by
  -- Step 1: Pass to measurable representatives and split stage-one `U` from stage-two `W`.
  rcases exists_measurable_gaussianFamily hZ_indep hZ_law with
    ⟨Z', hZ'_meas, hZ'_ind, hZ'_law, hae⟩
  let U : Ω → EuclideanSpace ℝ (ι × Fin r₀) :=
    fun ω ↦ WithLp.toLp 2 fun p : ι × Fin r₀ ↦ Z' (p.1, p.2.val) ω
  let W : Ω → (ι × ℕ → ℝ) := fun ω p ↦ Z' (p.1, r₀ + p.2) ω
  have hU_meas : Measurable U := (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun p ↦ hZ'_meas (p.1, p.2.val))
  have hW_meas : Measurable W := measurable_pi_iff.mpr fun p ↦ hZ'_meas (p.1, r₀ + p.2)
  -- Step 2: Apply Cochran orthogonal projection independence for `U` onto `M` and `Mᗮ`.
  let M := LinearMap.range (rowConstEmbed ι r₀)
  let K : Bool → Submodule ℝ (EuclideanSpace ℝ (ι × Fin r₀)) := fun b ↦ if b then M else Mᗮ
  have hK : Pairwise fun b₁ b₂ ↦ K b₁ ⟂ K b₂ := fun b₁ b₂ hb ↦ by
    cases b₁ <;> cases b₂
    · exact absurd rfl hb
    · exact (Submodule.isOrtho_orthogonal_right M).symm
    · exact Submodule.isOrtho_orthogonal_right M
    · exact absurd rfl hb
  have hproj : IndepFun (fun ω ↦ M.orthogonalProjectionOnto (U ω))
      (fun ω ↦ Mᗮ.orthogonalProjectionOnto (U ω)) P := by
    have hind := (hasLaw_stageOneVec_stdGaussian r₀ hZ'_ind
      hZ'_law).iIndepFun_orthogonalProjectionOnto_stdGaussian K hK
    rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t hs ht
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind
    let sets : (b : Bool) → Set (K b) := Bool.rec t s
    have hsets : ∀ b ∈ ({true, false} : Finset Bool), MeasurableSet (sets b) := by
      rintro (_ | _) _; exacts [ht, hs]
    have hprod := hind {true, false} hsets
    simp only [Finset.mem_insert, Finset.mem_singleton, iInter_iInter_eq_or_left,
      iInter_iInter_eq_left, Finset.prod_pair (by decide : true ≠ false), sets] at hprod
    exact hprod
  -- Step 3: Compose with measurable projections and transfer back along `Z =ᵐ Z'`.
  let h0 : Fin r₀ := ⟨0, by omega⟩
  let fMean : M → (ι → ℝ) := fun m j ↦
    μ j + √(a j) * σ * (m : EuclideanSpace ℝ (ι × Fin r₀)) (j, h0)
  let fVar : Mᗮ → ℝ := fun q ↦ σ ^ 2 * ((Fintype.card ι * (r₀ - 1) : ℕ) : ℝ)⁻¹ * ‖q‖ ^ 2
  have hfMean : Measurable fMean := measurable_pi_iff.mpr fun j ↦
    measurable_const.add (measurable_const.mul ((measurable_pi_apply (j, h0)).comp
      ((PiLp.continuous_ofLp 2 _).measurable.comp continuous_subtypeVal.measurable)))
  have hfVar : Measurable fVar := measurable_const.mul (continuous_norm.measurable.pow_const 2)
  refine (indepFun_snd_prod_of_indepFun_comp hU_meas hW_meas
    (hfMean.comp M.orthogonalProjectionOnto.continuous.measurable)
    (hfVar.comp Mᗮ.orthogonalProjectionOnto.continuous.measurable)
    (indepFun_stageOneVec_stageTwo r₀ hZ'_meas hZ'_ind) (hproj.comp hfMean hfVar)).congr ?_ ?_
  · filter_upwards [hae] with ω hω
    rw [show (fun i r ↦ μ i + √(a i) * σ * Z (i, r) ω) =
      fun i r ↦ μ i + √(a i) * σ * Z' (i, r) ω by ext i r; rw [hω (i, r)]]
    exact (stageOneMean_and_var_from_proj hr₀ μ a ha σ (fun i r ↦ Z' (i, r) ω)).2.symm
  · filter_upwards [hae] with ω hω
    rw [show (fun i r ↦ μ i + √(a i) * σ * Z (i, r) ω) =
      fun i r ↦ μ i + √(a i) * σ * Z' (i, r) ω by ext i r; rw [hω (i, r)]]
    exact Prod.ext (stageOneMean_and_var_from_proj hr₀ μ a ha σ (fun i r ↦ Z' (i, r) ω)).1.symm
      (funext fun p ↦ (hω (p.1, r₀ + p.2)).symm)

/-- **Cochran stage-one independence**: the stage-one sample mean vector and
`pooledWeightedSampleVar` are independent. -/
theorem indepFun_stageOneSampleMean_pooledWeightedSampleVar
    {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (μ a : ι → ℝ) (ha : ∀ j, 0 < a j)
    (σ : ℝ) {Z : ι × ℕ → Ω → ℝ} (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ p, HasLaw (Z p) (gaussianReal 0 1) P) :
    IndepFun
      (fun ω j ↦ stageOneSampleMean r₀ (fun i r ↦ μ i + √(a i) * σ * Z (i, r) ω) j)
      (fun ω ↦ pooledWeightedSampleVar r₀ a (fun i r ↦ μ i + √(a i) * σ * Z (i, r) ω)) P :=
  (indepFun_pooledWeightedSampleVar_stageOneMean_and_stageTwo hr₀ μ a ha σ hZ_indep
    hZ_law).symm.comp measurable_fst measurable_id

/-- Joint independence of `(stageOneSampleMean, pooledWeightedSampleVar)` from all stage-two
standard Gaussian innovations `(j, k) ↦ Z (j, r₀ + k)`. -/
theorem indepFun_stageOne_stageTwoInnovations
    {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (μ a : ι → ℝ) (ha : ∀ j, 0 < a j)
    (σ : ℝ) {Z : ι × ℕ → Ω → ℝ} (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ p, HasLaw (Z p) (gaussianReal 0 1) P) :
    IndepFun
      (fun ω ↦ (fun j ↦ stageOneSampleMean r₀ (fun i r ↦ μ i + √(a i) * σ * Z (i, r) ω) j,
        pooledWeightedSampleVar r₀ a (fun i r ↦ μ i + √(a i) * σ * Z (i, r) ω)))
      (fun ω (p : ι × ℕ) ↦ Z (p.1, r₀ + p.2) ω) P := by
  rcases exists_measurable_gaussianFamily hZ_indep hZ_law with ⟨Z', hZ'_meas, hZ'_ind, _, hae⟩
  let M := LinearMap.range (rowConstEmbed ι r₀)
  let h0 : Fin r₀ := ⟨0, by omega⟩
  have hprojM : Measurable fun u ↦
      (M.orthogonalProjectionOnto u : EuclideanSpace ℝ (ι × Fin r₀)) :=
    continuous_subtypeVal.measurable.comp M.orthogonalProjectionOnto.continuous.measurable
  let fg : EuclideanSpace ℝ (ι × Fin r₀) → (ι → ℝ) × ℝ := fun u ↦
    (fun j ↦ μ j + √(a j) * σ *
      (M.orthogonalProjectionOnto u : EuclideanSpace ℝ (ι × Fin r₀)) (j, h0),
      σ ^ 2 * ((Fintype.card ι * (r₀ - 1) : ℕ) : ℝ)⁻¹ * ‖Mᗮ.orthogonalProjectionOnto u‖ ^ 2)
  have hfg : Measurable fg :=
    (measurable_pi_iff.mpr fun j ↦ measurable_const.add (measurable_const.mul
      ((measurable_pi_apply (j, h0)).comp
        ((PiLp.continuous_ofLp 2 _).measurable.comp hprojM)))).prodMk
      (measurable_const.mul
        ((continuous_norm.comp Mᗮ.orthogonalProjectionOnto.continuous).measurable.pow_const 2))
  refine ((indepFun_stageOneVec_stageTwo r₀ hZ'_meas hZ'_ind).comp hfg measurable_id).congr ?_ ?_
  · filter_upwards [hae] with ω hω
    have heq := stageOneMean_and_var_from_proj hr₀ μ a ha σ (fun i r ↦ Z' (i, r) ω)
    rw [show (fun i r ↦ μ i + √(a i) * σ * Z (i, r) ω) =
      fun i r ↦ μ i + √(a i) * σ * Z' (i, r) ω by ext i r; rw [hω (i, r)]]
    exact Prod.ext heq.1.symm heq.2.symm
  · filter_upwards [hae] with ω hω; exact funext fun p ↦ (hω (p.1, r₀ + p.2)).symm

/-- **Chi-squared law of the pooled weighted stage-one variance**: for nonempty finite $\iota$,
$r_0 \ge 2$, weights $a_j > 0$, and $\sigma > 0$, the scaled statistic
$d(r_0 - 1) S_0^2 / \sigma^2$ has law `chiSquaredMeasure (Fintype.card ι * (r₀ - 1))`. -/
theorem hasLaw_pooledWeightedSampleVar_chiSquared
    {ι : Type*} [Fintype ι] [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r₀ : ℕ} (hr₀ : 2 ≤ r₀) (μ a : ι → ℝ) (ha : ∀ j, 0 < a j) {σ : ℝ} (hσ : 0 < σ)
    {Z : ι × ℕ → Ω → ℝ} (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ p, HasLaw (Z p) (gaussianReal 0 1) P) :
    HasLaw
      (fun ω ↦ ((Fintype.card ι * (r₀ - 1) : ℕ) : ℝ) *
        pooledWeightedSampleVar r₀ a (fun i r ↦ μ i + √(a i) * σ * Z (i, r) ω) / σ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure ((Fintype.card ι * (r₀ - 1) : ℕ) : ℝ)) P := by
  have : IsProbabilityMeasure P := hZ_indep.isProbabilityMeasure
  rcases exists_measurable_gaussianFamily hZ_indep hZ_law with ⟨Z', _, hZ'_ind, hZ'_law, hae⟩
  have hr₀1 : 1 ≤ r₀ := by omega
  have hchi := (hasLaw_stageOneVec_stdGaussian r₀ hZ'_ind
    hZ'_law).norm_sq_orthogonalProjectionOnto_stdGaussian (LinearMap.range (rowConstEmbed ι r₀))ᗮ
  rw [finrank_rowConst_orth hr₀1] at hchi
  have hν_ne : ((Fintype.card ι * (r₀ - 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos Fintype.card_pos (by omega)).ne'
  refine hchi.congr ?_; filter_upwards [hae] with ω hω
  rw [show (fun i r ↦ μ i + √(a i) * σ * Z (i, r) ω) =
    fun i r ↦ μ i + √(a i) * σ * Z' (i, r) ω by ext i r; rw [hω (i, r)],
    (stageOneMean_and_var_from_proj hr₀1 μ a ha σ (fun i r ↦ Z' (i, r) ω)).2]
  have hσ_ne : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'; field_simp [hν_ne, hσ_ne]

end CochranStageOne

section TwoStageGuarantees

private lemma chiSquaredMeasure_real_Iic_le {ν c : ℝ} (hν : 1 ≤ ν) (hc : 0 < c) :
    (TauCeti.Probability.chiSquaredMeasure ν).real (Set.Iic (ν * c)) ≤ 2 * √(ν * c) := by
  set u := ν * c; have hu : 0 < u := by positivity
  have hν0 : 0 ≤ ν := by linarith
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ν) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hν0
  set t := -(2 * u)⁻¹
  have ht_le : t ≤ 0 := neg_nonpos.mpr (by positivity)
  have ht_lt : t < 1 / 2 := lt_of_le_of_lt ht_le (by norm_num)
  have ht_lt' : t < 2⁻¹ := by norm_num at ht_lt ⊢; exact ht_lt
  have hint : Integrable (fun x ↦ Real.exp (t * x))
      (TauCeti.Probability.chiSquaredMeasure ν) := by
    change t ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure ν)
    rwa [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure (by linarith)]
  have hchern := measure_le_le_exp_mul_mgf (μ := TauCeti.Probability.chiSquaredMeasure ν)
    (X := id) u ht_le hint
  rw [TauCeti.Probability.mgf_id_chiSquaredMeasure hν0 ht_lt',
    show -t * u = 1 / 2 by simp only [t, neg_neg]; field_simp [hu.ne'],
    show 1 - 2 * t = 1 + u⁻¹ by simp only [t]; ring] at hchern
  have hexp_half : Real.exp (1 / 2) ≤ 2 := by
    have hsq : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
      rw [← exp_natCast_mul]; norm_num; exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith [Real.exp_pos (1 / 2)]
  have hrpow : (1 + u⁻¹) ^ (-(ν / 2)) ≤ √u := by
    have h1u : 1 ≤ 1 + u⁻¹ := by have : 0 < u⁻¹ := inv_pos.mpr hu; linarith
    refine (Real.rpow_le_rpow_of_exponent_le h1u (by linarith : -(ν / 2) ≤ -(1 / 2 : ℝ))).trans ?_
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    simpa using inv_anti₀ (inv_pos.mpr (Real.sqrt_pos.mpr hu))
      ((Real.sqrt_inv u).symm.trans_le (Real.sqrt_le_sqrt (by linarith)))
  exact hchern.trans (mul_le_mul hexp_half hrpow (Real.rpow_nonneg (by positivity) _) zero_le_two)

private lemma measureReal_abs_sum_range_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ r, HasLaw (X r) (gaussianReal 0 1) P) {R : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |∑ r ∈ Finset.range R, X r ω|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * (R : ℝ))) := by
  have : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  have hsubG : ∀ r, HasSubgaussianMGF (X r) 1 P := fun r ↦
    ⟨fun t ↦ (hX_law r).integrable_comp (integrable_exp_mul_gaussianReal t),
      fun t ↦ by rw [mgf_gaussianReal (hX_law r) t]; simp⟩
  have hpos := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun (n := R) hX_indep
    (fun r _ ↦ hsubG r) hε
  have hneg := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun (n := R)
    (hX_indep.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg) (fun r _ ↦ (hsubG r).neg) hε
  simp only [NNReal.coe_one, mul_one, Function.comp_apply] at hpos hneg
  have hsub : {ω | ε ≤ |∑ r ∈ Finset.range R, X r ω|} ⊆
      {ω | ε ≤ ∑ r ∈ Finset.range R, X r ω} ∪ {ω | ε ≤ ∑ r ∈ Finset.range R, -X r ω} :=
    fun _ hω ↦ by simpa [Finset.sum_neg_distrib, le_abs] using hω
  linarith [measureReal_mono hsub (measure_ne_top P _), measureReal_union_le (μ := P)
    {ω | ε ≤ ∑ r ∈ Finset.range R, X r ω} {ω | ε ≤ ∑ r ∈ Finset.range R, -X r ω}]

private lemma stageOneVar_bad_measure_le
    {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r₀ : ℕ} (hr₀ : 2 ≤ r₀) {α σ : ℝ} (hα0 : 0 < α) (hσ_pos : 0 < σ)
    (μ a : ι → ℝ) (ha : ∀ j, 0 < a j) {Z' : ι × ℕ → Ω → ℝ}
    (hZ'_meas : ∀ p, Measurable (Z' p)) (hZ'_ind : iIndepFun Z' P)
    (hZ'_law : ∀ p, HasLaw (Z' p) (gaussianReal 0 1) P) :
    let S : Ω → ℝ := fun ω ↦
      pooledWeightedSampleVar r₀ a fun i r ↦ μ i + √(a i) * σ * Z' (i, r) ω
    let c : ℝ := α ^ 2 / (16 * ((Fintype.card ι * (r₀ - 1) : ℕ) : ℝ))
    (P.map S) (Set.Iic (c * σ ^ 2)) ≤ ENNReal.ofReal (α / 2) := by
  intro S c
  set d := Fintype.card ι
  set ν : ℝ := ((d * (r₀ - 1) : ℕ) : ℝ)
  have hν_ge_one : 1 ≤ ν := Nat.one_le_cast.mpr (Nat.mul_pos Fintype.card_pos (by omega))
  have hν_pos : 0 < ν := by linarith
  have hc_pos : 0 < c := by positivity
  have hS_meas : Measurable S := measurable_pooledWeightedSampleVar r₀ a fun j r ↦
    measurable_const.add (measurable_const.mul (hZ'_meas (j, r)))
  have hchi_law := hasLaw_pooledWeightedSampleVar_chiSquared hr₀ μ a ha hσ_pos hZ'_ind hZ'_law
  have hset_eq : S ⁻¹' Set.Iic (c * σ ^ 2) = {ω | ν * S ω / σ ^ 2 ≤ ν * c} := by
    ext ω; change S ω ≤ c * σ ^ 2 ↔ ν * S ω / σ ^ 2 ≤ ν * c
    rw [div_le_iff₀ (sq_pos_of_pos hσ_pos)]; exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  have hmeas_S_bad : (P.map S).real (Set.Iic (c * σ ^ 2)) ≤ α / 2 := by
    rw [show (P.map S).real (Set.Iic (c * σ ^ 2)) = P.real (S ⁻¹' Set.Iic (c * σ ^ 2)) by
      simp only [measureReal_def, Measure.map_apply hS_meas measurableSet_Iic], hset_eq]
    have hlaw_eq := hchi_law.measureReal_eq (p := fun x ↦ x ≤ ν * c) measurableSet_Iic
    change P.real {ω | ν * S ω / σ ^ 2 ≤ ν * c} =
      (TauCeti.Probability.chiSquaredMeasure ν).real (Set.Iic (ν * c)) at hlaw_eq
    have htail := chiSquaredMeasure_real_Iic_le hν_ge_one hc_pos
    have hvc : ν * c = (α / 4) ^ 2 := by
      dsimp only [c, ν, d] at hν_pos ⊢; field_simp [hν_pos.ne']; ring
    rw [hlaw_eq, hvc]; rw [hvc, Real.sqrt_sq (by positivity)] at htail; linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top (P.map S) _)]
  exact ENNReal.ofReal_le_ofReal hmeas_S_bad

private lemma slice_fail_measureReal_le
    {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r₀ : ℕ} (hr₀ : 2 ≤ r₀) {h Δ α σ s : ℝ}
    (hh_ge : 2 * √(2 * Real.log (4 * (Fintype.card ι : ℝ) / α)) /
      √(α ^ 2 / (16 * ((Fintype.card ι * (r₀ - 1) : ℕ) : ℝ))) ≤ h)
    (hΔ : 0 < Δ) (hα : α ∈ Set.Ioo 0 1) (hσ_pos : 0 < σ)
    (hs : α ^ 2 / (16 * ((Fintype.card ι * (r₀ - 1) : ℕ) : ℝ)) * σ ^ 2 < s)
    (a : ι → ℝ) (ha : ∀ j, 0 < a j) {Z' : ι × ℕ → Ω → ℝ}
    (hZ'_ind : iIndepFun Z' P) (hZ'_law : ∀ p, HasLaw (Z' p) (gaussianReal 0 1) P) :
    P.real {ω | ∃ j : ι, Δ / 2 ≤ |(√(a j) * σ / (twoStageRepCount r₀ h Δ a s j : ℝ)) *
      ∑ r ∈ Finset.range (twoStageRepCount r₀ h Δ a s j), Z' (j, r) ω|} ≤ α / 2 := by
  set d := Fintype.card ι
  have hd_pos : 0 < d := Fintype.card_pos
  have hα0 : 0 < α := hα.1
  set ν : ℝ := ((d * (r₀ - 1) : ℕ) : ℝ)
  have hν_pos : 0 < ν := Nat.cast_pos.mpr (Nat.mul_pos hd_pos (by omega))
  set c : ℝ := α ^ 2 / (16 * ν); have hc_pos : 0 < c := by positivity
  set z : ℝ := √(2 * Real.log (4 * (d : ℝ) / α))
  have hs_pos : 0 < s := lt_trans (by positivity) hs
  have h4d : 1 < 4 * (d : ℝ) / α := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
    exact (one_lt_div hα0).mpr (by linarith [hα.2])
  have hfail_sub : {ω | ∃ j : ι, Δ / 2 ≤
        |(√(a j) * σ / (twoStageRepCount r₀ h Δ a s j : ℝ)) *
          ∑ r ∈ Finset.range (twoStageRepCount r₀ h Δ a s j), Z' (j, r) ω|} ⊆
      ⋃ j ∈ (Finset.univ : Finset ι),
        {ω | Δ * (twoStageRepCount r₀ h Δ a s j : ℝ) / (2 * √(a j) * σ) ≤
          |∑ r ∈ Finset.range (twoStageRepCount r₀ h Δ a s j), Z' (j, r) ω|} := by
    rintro ω ⟨j, hj⟩; refine Set.mem_biUnion (Finset.mem_univ j) ?_
    set R := twoStageRepCount r₀ h Δ a s j
    have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr (twoStageRepCount_pos (by omega) h Δ a s j)
    rw [abs_mul, abs_of_pos (div_pos (mul_pos (Real.sqrt_pos.mpr (ha j)) hσ_pos) hR_pos)] at hj
    change Δ * (R : ℝ) / (2 * √(a j) * σ) ≤ |∑ r ∈ Finset.range R, Z' (j, r) ω|
    rw [div_le_iff₀ (mul_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr (ha j))) hσ_pos)]
    have := mul_le_mul_of_nonneg_left hj (mul_nonneg zero_le_two hR_pos.le)
    field_simp [hR_pos.ne'] at this; linarith
  calc
    P.real {ω | ∃ j : ι, Δ / 2 ≤ |(√(a j) * σ / (twoStageRepCount r₀ h Δ a s j : ℝ)) *
          ∑ r ∈ Finset.range (twoStageRepCount r₀ h Δ a s j), Z' (j, r) ω|}
        ≤ ∑ j ∈ (Finset.univ : Finset ι),
            P.real {ω | Δ * (twoStageRepCount r₀ h Δ a s j : ℝ) / (2 * √(a j) * σ) ≤
              |∑ r ∈ Finset.range (twoStageRepCount r₀ h Δ a s j), Z' (j, r) ω|} :=
      (measureReal_mono hfail_sub (measure_ne_top P _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ _j ∈ (Finset.univ : Finset ι), 2 * Real.exp (-z ^ 2 / 2) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      set R := twoStageRepCount r₀ h Δ a s j; set ε := Δ * (R : ℝ) / (2 * √(a j) * σ)
      have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr (twoStageRepCount_pos (by omega) h Δ a s j)
      have hε_nn : 0 ≤ ε := div_nonneg (mul_nonneg hΔ.le hR_pos.le)
        (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hσ_pos.le)
      refine (measureReal_abs_sum_range_ge_le
        (hZ'_ind.precomp fun _ _ heq ↦ (Prod.mk.inj heq).2)
        (fun r ↦ hZ'_law (j, r)) hε_nn (R := R)).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
      have hR_ceil : a j * (h ^ 2 * s) / Δ ^ 2 ≤ R := by
        have hc1 := (Nat.le_ceil _).trans
          (Nat.cast_le.mpr (ceil_le_twoStageRepCount r₀ h Δ a s j))
        rwa [max_eq_left hs_pos.le] at hc1
      have hh2c : 4 * z ^ 2 ≤ h ^ 2 * c := by
        have hmul := mul_le_mul_of_nonneg_right hh_ge (Real.sqrt_nonneg c)
        rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hc_pos).ne'] at hmul
        have hsq := pow_le_pow_left₀ (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hmul 2
        rw [mul_pow, mul_pow, Real.sq_sqrt hc_pos.le] at hsq; linarith
      have hR_lb : 4 * a j * σ ^ 2 * z ^ 2 ≤ Δ ^ 2 * (R : ℝ) := by
        have h1 : 4 * a j * σ ^ 2 * z ^ 2 ≤ a j * (h ^ 2 * s) := by
          have := mul_le_mul_of_nonneg_left hs.le (sq_nonneg h)
          have := mul_le_mul_of_nonneg_right hh2c (sq_nonneg σ); nlinarith [ha j]
        have := (div_le_iff₀ (sq_pos_of_pos hΔ)).mp
          ((div_le_div_of_nonneg_right h1 (sq_nonneg Δ)).trans hR_ceil)
        linarith
      have hsimp : ε ^ 2 / (2 * (R : ℝ)) = Δ ^ 2 * (R : ℝ) / (8 * a j * σ ^ 2) := by
        simp only [ε]; field_simp [hR_pos.ne', (Real.sqrt_pos.mpr (ha j)).ne',
          (ha j).ne', hσ_pos.ne']
        rw [Real.sq_sqrt (ha j).le]; ring
      have hexp_ge : z ^ 2 / 2 ≤ ε ^ 2 / (2 * (R : ℝ)) := by
        rw [hsimp, le_div_iff₀ (mul_pos (mul_pos (by norm_num) (ha j)) (sq_pos_of_pos hσ_pos))]
        nlinarith
      rw [neg_div, neg_div]; exact neg_le_neg hexp_ge
    _ = α / 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hz_sq : z ^ 2 = 2 * Real.log (4 * (d : ℝ) / α) :=
        Real.sq_sqrt (mul_nonneg zero_le_two (Real.log_nonneg h4d.le))
      have hneg : -(2 * Real.log (4 * (d : ℝ) / α)) / 2 = Real.log (α / (4 * (d : ℝ))) := by
        rw [show -(2 * Real.log (4 * (d : ℝ) / α)) / 2 = -Real.log (4 * (d : ℝ) / α) by ring,
          ← Real.log_inv, inv_div]
      rw [hz_sq, hneg,
        Real.exp_log (div_pos hα0 (mul_pos (by norm_num) (Nat.cast_pos.mpr hd_pos)))]
      dsimp only [d]; have hd_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      field_simp [hd_ne]; ring

/-- **Stein simultaneous two-stage confidence bound (monotonicity in $h$)**: for any critical
multiplier $h \ge \mathrm{twoStageCriticalConst}\ |\iota|\ r_0\ \alpha$, stage-one size
$r_0 \ge 2$, precision $\Delta > 0$, confidence parameter $\alpha \in (0, 1)$, weights
$a_j > 0$, and **arbitrary unknown $\sigma \ge 0$**, the two-stage sample means simultaneously
estimate all $\mu_j$ within $\Delta / 2$ with probability at least $1 - \alpha$. -/
theorem measureReal_forall_abs_twoStageSampleMean_sub_lt_ge_of_ge
    {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r₀ : ℕ} (hr₀ : 2 ≤ r₀) {h Δ α σ : ℝ}
    (hh : twoStageCriticalConst (Fintype.card ι) r₀ α ≤ h) (hΔ : 0 < Δ)
    (hα : α ∈ Set.Ioo 0 1) (hσ : 0 ≤ σ) (μ a : ι → ℝ) (ha : ∀ j, 0 < a j)
    {Z : ι × ℕ → Ω → ℝ} (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ p, HasLaw (Z p) (gaussianReal 0 1) P) :
    1 - α ≤ P.real {ω | ∀ j : ι,
      |twoStageSampleMean r₀ h Δ a
        (fun i r ↦ μ i + √(a i) * σ * Z (i, r) ω) j - μ j| < Δ / 2} := by
  -- Step 1: Handle degenerate empty-index and noiseless (`σ = 0`) regimes.
  rcases isEmpty_or_nonempty ι with hEmpty | _
  · have huniv : {ω : Ω | ∀ j : ι, |twoStageSampleMean r₀ h Δ a
        (fun i r ↦ μ i + √(a i) * σ * Z (i, r) ω) j - μ j| < Δ / 2} = Set.univ :=
      Set.eq_univ_of_forall fun _ j ↦ hEmpty.elim j
    rw [huniv, probReal_univ]; linarith [hα.1]
  rcases hσ.eq_or_lt' with rfl | hσ_pos
  · have huniv : {ω : Ω | ∀ j : ι, |twoStageSampleMean r₀ h Δ a
        (fun i r ↦ μ i + √(a i) * 0 * Z (i, r) ω) j - μ j| < Δ / 2} = Set.univ :=
      Set.eq_univ_of_forall fun ω j ↦ by
        simp only [mul_zero, zero_mul, add_zero, twoStageSampleMean_const (by omega : 1 ≤ r₀),
          sub_self, abs_zero]
        linarith
    rw [huniv, probReal_univ]; linarith [hα.1]
  -- Step 2: Pass to measurable representatives and decompose error via `(S, M₁, W)`.
  rcases exists_measurable_gaussianFamily hZ_indep hZ_law with
    ⟨Z', hZ'_meas, hZ'_ind, hZ'_law, hae⟩
  set d := Fintype.card ι
  have hd_pos : 0 < d := Fintype.card_pos
  have hr₀1 : 1 ≤ r₀ := by omega
  have hα0 : 0 < α := hα.1
  set ν : ℝ := ((d * (r₀ - 1) : ℕ) : ℝ)
  set c : ℝ := α ^ 2 / (16 * ν)
  have hh_ge : 2 * √(2 * Real.log (4 * (d : ℝ) / α)) / √c ≤ h := by
    rwa [twoStageCriticalConst_eq hd_pos hr₀ hα] at hh
  let Y' : ι → ℕ → Ω → ℝ := fun i r ω ↦ μ i + √(a i) * σ * Z' (i, r) ω
  let S : Ω → ℝ := fun ω ↦ pooledWeightedSampleVar r₀ a fun i r ↦ Y' i r ω
  let M₁ : Ω → (ι → ℝ) := fun ω j ↦ stageOneSampleMean r₀ (fun i r ↦ Y' i r ω) j
  let W : Ω → (ι × ℕ → ℝ) := fun ω p ↦ Z' (p.1, r₀ + p.2) ω
  have hmY : ∀ j r, Measurable (Y' j r) := fun j r ↦
    measurable_const.add (measurable_const.mul (hZ'_meas (j, r)))
  have hS_meas : Measurable S := measurable_pooledWeightedSampleVar r₀ a hmY
  have hM₁_meas : Measurable M₁ := measurable_pi_iff.mpr fun j ↦
    measurable_stageOneSampleMean r₀ hmY j
  have hW_meas : Measurable W := measurable_pi_iff.mpr fun p ↦ hZ'_meas (p.1, r₀ + p.2)
  let errFn : ℝ × ((ι → ℝ) × (ι × ℕ → ℝ)) → ι → ℝ := fun q j ↦
    let R := twoStageRepCount r₀ h Δ a q.1 j
    (R : ℝ)⁻¹ * ((r₀ : ℝ) * (q.2.1 j - μ j) +
      √(a j) * σ * ∑ k ∈ Finset.range (R - r₀), q.2.2 (j, k))
  have herrFn_meas : ∀ j, Measurable (fun q ↦ errFn q j) := fun j ↦ by
    have hR_m : Measurable (fun q : ℝ × ((ι → ℝ) × (ι × ℕ → ℝ)) ↦
        twoStageRepCount r₀ h Δ a q.1 j) :=
      (measurable_twoStageRepCount r₀ h Δ a j).comp measurable_fst
    have hsum_m := measurable_uncurry_nat
      (fun n (w : ι × ℕ → ℝ) ↦ ∑ k ∈ Finset.range (n - r₀), w (j, k))
      fun _ ↦ Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply (j, k)
    exact ((measurable_from_nat (f := fun n : ℕ ↦ (n : ℝ)⁻¹)).comp hR_m).mul
      ((measurable_const.mul (((measurable_pi_apply j).comp
        (measurable_fst.comp measurable_snd)).sub measurable_const)).add (measurable_const.mul
          (hsum_m.comp (hR_m.prodMk (measurable_snd.comp measurable_snd)))))
  let B : Set (ℝ × ((ι → ℝ) × (ι × ℕ → ℝ))) := {q | ∃ j : ι, Δ / 2 ≤ |errFn q j|}
  have hB_meas : MeasurableSet B := by
    rw [show B = ⋃ j : ι, {q | Δ / 2 ≤ |errFn q j|} by ext; simp [B]]
    exact MeasurableSet.iUnion fun j ↦
      measurableSet_Ici.preimage (continuous_abs.measurable.comp (herrFn_meas j))
  have herr_sum : ∀ s ω j,
      errFn (s, (M₁ ω, W ω)) j = (√(a j) * σ / (twoStageRepCount r₀ h Δ a s j : ℝ)) *
        ∑ r ∈ Finset.range (twoStageRepCount r₀ h Δ a s j), Z' (j, r) ω := fun s ω j ↦ by
    dsimp only [errFn, M₁, W]
    set R := twoStageRepCount r₀ h Δ a s j
    have hR_ge : r₀ ≤ R := le_twoStageRepCount r₀ h Δ a s j
    have hr₀_ne : (r₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1_eq : (r₀ : ℝ) * (stageOneSampleMean r₀ (fun i r ↦ Y' i r ω) j - μ j) =
        √(a j) * σ * ∑ r ∈ Finset.range r₀, Z' (j, r) ω := by
      rw [stageOneSampleMean_affine hr₀1 μ a σ (fun i r ↦ Z' (i, r) ω) j,
        stageOneSampleMean_apply]
      field_simp [hr₀_ne]; ring
    have hsplit : ∑ r ∈ Finset.range R, Z' (j, r) ω =
        ∑ r ∈ Finset.range r₀, Z' (j, r) ω + ∑ k ∈ Finset.range (R - r₀), Z' (j, r₀ + k) ω := by
      conv_lhs => rw [← Nat.add_sub_of_le hR_ge]
      exact Finset.sum_range_add _ _ _
    rw [hsplit, hm1_eq]; ring
  have herr_ident : ∀ ω j, twoStageSampleMean r₀ h Δ a (fun i r ↦ Y' i r ω) j - μ j =
      errFn (S ω, (M₁ ω, W ω)) j := fun ω j ↦ by
    rw [herr_sum (S ω) ω j, twoStageSampleMean_apply]
    set R := twoStageRepCount r₀ h Δ a (S ω) j
    have hR_ne : (R : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (twoStageRepCount_pos (by omega) h Δ a (S ω) j)).ne'
    simp only [Y', Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    field_simp [hR_ne]; ring
  -- Step 3: Factor the joint law by Cochran independence and bound the bad `S` and good slices.
  let μS := P.map S; let μMW := P.map fun ω ↦ (M₁ ω, W ω)
  have : IsProbabilityMeasure μS := inferInstance
  have : IsProbabilityMeasure μMW := inferInstance
  have hmap_prod : P.map (fun ω ↦ (S ω, (M₁ ω, W ω))) = μS.prod μMW :=
    (indepFun_iff_map_prod_eq_prod_map_map hS_meas.aemeasurable
      (hM₁_meas.prodMk hW_meas).aemeasurable).mp
        (indepFun_pooledWeightedSampleVar_stageOneMean_and_stageTwo hr₀1 μ a ha σ hZ'_ind hZ'_law)
  have hslice_good : ∀ {s : ℝ}, c * σ ^ 2 < s →
      μMW (Prod.mk s ⁻¹' B) ≤ ENNReal.ofReal (α / 2) := fun {s} hs ↦ by
    rw [Measure.map_apply (hM₁_meas.prodMk hW_meas) (hB_meas.preimage measurable_prodMk_left)]
    have hset_eq : (fun ω ↦ (M₁ ω, W ω)) ⁻¹' (Prod.mk s ⁻¹' B) =
        {ω | ∃ j : ι, Δ / 2 ≤ |(√(a j) * σ / (twoStageRepCount r₀ h Δ a s j : ℝ)) *
          ∑ r ∈ Finset.range (twoStageRepCount r₀ h Δ a s j), Z' (j, r) ω|} := by
      ext ω; simp [B, herr_sum s ω]
    rw [hset_eq, ← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal
      (slice_fail_measureReal_le hr₀ hh_ge hΔ hα hσ_pos hs a ha hZ'_ind hZ'_law)
  have hS_bad : μS (Set.Iic (c * σ ^ 2)) ≤ ENNReal.ofReal (α / 2) :=
    stageOneVar_bad_measure_le hr₀ hα0 hσ_pos μ a ha hZ'_meas hZ'_ind hZ'_law
  -- Step 4: Integrate slice bounds via Tonelli (`Measure.prod_apply`) to bound total failure ≤ α.
  let failZ' : Set Ω := (fun ω ↦ (S ω, (M₁ ω, W ω))) ⁻¹' B
  have hfailZ'_meas : MeasurableSet failZ' :=
    hB_meas.preimage (hS_meas.prodMk (hM₁_meas.prodMk hW_meas))
  have hP_fail : P failZ' ≤ ENNReal.ofReal α := by
    rw [← Measure.map_apply (hS_meas.prodMk (hM₁_meas.prodMk hW_meas)) hB_meas, hmap_prod,
      Measure.prod_apply hB_meas]
    have hpt : ∀ s : ℝ, μMW (Prod.mk s ⁻¹' B) ≤
        (Set.Iic (c * σ ^ 2)).indicator 1 s + ENNReal.ofReal (α / 2) := fun s ↦ by
      by_cases hs : s ≤ c * σ ^ 2
      · rw [Set.indicator_of_mem hs, Pi.one_apply]; exact prob_le_one.trans le_self_add
      · rw [Set.indicator_of_notMem hs]; simpa using hslice_good (lt_of_not_ge hs)
    calc
      ∫⁻ s, μMW (Prod.mk s ⁻¹' B) ∂μS
          ≤ ∫⁻ s, ((Set.Iic (c * σ ^ 2)).indicator 1 s + ENNReal.ofReal (α / 2)) ∂μS :=
        lintegral_mono hpt
      _ = μS (Set.Iic (c * σ ^ 2)) + ENNReal.ofReal (α / 2) := by
        rw [lintegral_add_right _ measurable_const, lintegral_indicator_one measurableSet_Iic,
          lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (α / 2) + ENNReal.ofReal (α / 2) := add_le_add hS_bad le_rfl
      _ = ENNReal.ofReal α := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have hP_real_fail : P.real failZ' ≤ α :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_fail).trans_eq (ENNReal.toReal_ofReal hα0.le)
  -- Step 5: Complement to `goodZ'` and transfer back from `Z'` to `Z`.
  let goodZ' : Set Ω := {ω | ∀ j : ι,
    |twoStageSampleMean r₀ h Δ a (fun i r ↦ Y' i r ω) j - μ j| < Δ / 2}
  have hgood_compl : goodZ' = failZ'ᶜ := by
    ext ω; simp only [goodZ', failZ', B, Set.mem_compl_iff, Set.mem_preimage]
    change (∀ j, |twoStageSampleMean r₀ h Δ a (fun i r ↦ Y' i r ω) j - μ j| < Δ / 2) ↔
      ¬∃ j, Δ / 2 ≤ |errFn (S ω, M₁ ω, W ω) j|
    simp only [not_exists, not_le, herr_ident ω]
  have hgood_ae : goodZ' =ᵐ[P] {ω | ∀ j : ι,
      |twoStageSampleMean r₀ h Δ a
        (fun i r ↦ μ i + √(a i) * σ * Z (i, r) ω) j - μ j| < Δ / 2} := by
    filter_upwards [hae] with ω hω
    have hYeq : (fun i r ↦ μ i + √(a i) * σ * Z (i, r) ω) = fun i r ↦ Y' i r ω := by
      ext i r; simp [Y', hω (i, r)]
    simp [goodZ', hYeq]
  rw [← measureReal_congr hgood_ae, hgood_compl, measureReal_def,
    prob_compl_eq_one_sub hfailZ'_meas, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one, ← measureReal_def]
  linarith

/-- **Stein simultaneous two-stage confidence guarantee**: with critical constant
`twoStageCriticalConst (Fintype.card ι) r₀ α`, stage-one size $r_0 \ge 2$, precision $\Delta > 0$,
error level $\alpha \in (0, 1)$, weights $a_j > 0$, and **arbitrary unknown $\sigma \ge 0$**, all
two-stage sample means simultaneously lie within $\Delta / 2$ of $\mu_j$ with probability at least
$1 - \alpha$. -/
theorem measureReal_forall_abs_twoStageSampleMean_sub_lt_ge
    {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r₀ : ℕ} (hr₀ : 2 ≤ r₀) {Δ α σ : ℝ} (hΔ : 0 < Δ)
    (hα : α ∈ Set.Ioo 0 1) (hσ : 0 ≤ σ) (μ a : ι → ℝ) (ha : ∀ j, 0 < a j)
    {Z : ι × ℕ → Ω → ℝ} (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ p, HasLaw (Z p) (gaussianReal 0 1) P) :
    1 - α ≤ P.real {ω | ∀ j : ι,
      |twoStageSampleMean r₀ (twoStageCriticalConst (Fintype.card ι) r₀ α) Δ a
        (fun i r ↦ μ i + √(a i) * σ * Z (i, r) ω) j - μ j| < Δ / 2} :=
  measureReal_forall_abs_twoStageSampleMean_sub_lt_ge_of_ge hr₀ le_rfl hΔ hα hσ μ a ha
    hZ_indep hZ_law

/-- **Bechhofer–Dunnett–Sobel indifference-zone ranking guarantee (monotonicity in $h$)**:
for any $h \ge \mathrm{twoStageCriticalConst}\ |\iota|\ r_0\ \alpha$ and unknown $\sigma \ge 0$,
every pair satisfying $\mu_{j_1} + \Delta \le \mu_{j_2}$ is strictly ordered by
`twoStageSampleMean` simultaneously with probability at least $1 - \alpha$. -/
theorem measureReal_twoStageSampleMean_ranking_ge_of_ge
    {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r₀ : ℕ} (hr₀ : 2 ≤ r₀) {h Δ α σ : ℝ}
    (hh : twoStageCriticalConst (Fintype.card ι) r₀ α ≤ h) (hΔ : 0 < Δ)
    (hα : α ∈ Set.Ioo 0 1) (hσ : 0 ≤ σ) (μ a : ι → ℝ) (ha : ∀ j, 0 < a j)
    {Z : ι × ℕ → Ω → ℝ} (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ p, HasLaw (Z p) (gaussianReal 0 1) P) :
    1 - α ≤ P.real {ω | ∀ j₁ j₂ : ι, μ j₁ + Δ ≤ μ j₂ →
      twoStageSampleMean r₀ h Δ a (fun i r ↦ μ i + √(a i) * σ * Z (i, r) ω) j₁ <
        twoStageSampleMean r₀ h Δ a (fun i r ↦ μ i + √(a i) * σ * Z (i, r) ω) j₂} := by
  refine (measureReal_forall_abs_twoStageSampleMean_sub_lt_ge_of_ge hr₀ hh hΔ hα hσ μ a ha
    hZ_indep hZ_law).trans (measureReal_mono fun ω hω j₁ j₂ hsep ↦ ?_)
  linarith [abs_lt.mp (hω j₁), abs_lt.mp (hω j₂)]

/-- **Bechhofer–Dunnett–Sobel indifference-zone ranking guarantee**: with critical constant
`twoStageCriticalConst (Fintype.card ι) r₀ α` and arbitrary unknown $\sigma \ge 0$, every pair
satisfying $\mu_{j_1} + \Delta \le \mu_{j_2}$ is strictly ordered by `twoStageSampleMean`
simultaneously with probability at least $1 - \alpha$. -/
theorem measureReal_twoStageSampleMean_ranking_ge
    {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r₀ : ℕ} (hr₀ : 2 ≤ r₀) {Δ α σ : ℝ} (hΔ : 0 < Δ)
    (hα : α ∈ Set.Ioo 0 1) (hσ : 0 ≤ σ) (μ a : ι → ℝ) (ha : ∀ j, 0 < a j)
    {Z : ι × ℕ → Ω → ℝ} (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ p, HasLaw (Z p) (gaussianReal 0 1) P) :
    1 - α ≤ P.real {ω | ∀ j₁ j₂ : ι, μ j₁ + Δ ≤ μ j₂ →
      twoStageSampleMean r₀ (twoStageCriticalConst (Fintype.card ι) r₀ α) Δ a
        (fun i r ↦ μ i + √(a i) * σ * Z (i, r) ω) j₁ <
      twoStageSampleMean r₀ (twoStageCriticalConst (Fintype.card ι) r₀ α) Δ a
        (fun i r ↦ μ i + √(a i) * σ * Z (i, r) ω) j₂} :=
  measureReal_twoStageSampleMean_ranking_ge_of_ge hr₀ le_rfl hΔ hα hσ μ a ha hZ_indep hZ_law

end TwoStageGuarantees

section SharpnessAndWitnesses

private lemma hasLaw_sum_range_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX_meas : ∀ r, Measurable (X r))
    (hX_indep : iIndepFun X P) (hX_law : ∀ r, HasLaw (X r) (gaussianReal 0 1) P) (m : ℕ) :
    HasLaw (fun ω ↦ ∑ r ∈ Finset.range m, X r ω) (gaussianReal 0 m) P := by
  induction m with
  | zero =>
    simpa [gaussianReal_zero_var] using
      hasLaw_dirac_of_ae_eq (P := P) (x := (0 : ℝ)) (Filter.Eventually.of_forall fun _ ↦ rfl)
  | succ k ih =>
    have hind : IndepFun (fun ω ↦ ∑ r ∈ Finset.range k, X r ω) (X k) P :=
      ((hX_indep.indepFun_finset (Finset.range k) {k} (by simp) hX_meas).comp
        (Finset.measurable_sum Finset.univ fun r : Finset.range k ↦ fun _ ↦ measurable_pi_apply r)
        (measurable_pi_apply ⟨k, Finset.mem_singleton_self k⟩)).congr
          (Filter.Eventually.of_forall fun ω ↦ Finset.sum_coe_sort (Finset.range k) fun r ↦ X r ω)
          (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hmap := gaussianReal_add_gaussianReal_of_indepFun hind ih (hX_law k)
    rw [add_zero, ← Nat.cast_add_one] at hmap
    refine ⟨((Finset.measurable_sum _ fun r _ ↦ hX_meas r).add (hX_meas k)).aemeasurable.congr
      (Filter.Eventually.of_forall fun _ ↦ (Finset.sum_range_succ _ _).symm), ?_⟩
    convert hmap using 2; ext ω; exact Finset.sum_range_succ _ _

private lemma gaussianReal_real_abs_lt_le {δ : ℝ} (hδ : 0 < δ) :
    (gaussianReal 0 1).real {x : ℝ | |x| < δ} ≤ δ := by
  rw [show {x : ℝ | |x| < δ} = Set.Ioo (-δ) δ by ext; simp [abs_lt],
    measureReal_def, gaussianReal_apply 0 one_ne_zero]
  have hpdf_le : ∀ x : ℝ, gaussianPDF 0 1 x ≤ ENNReal.ofReal (1 / 2) := fun x ↦ by
    rw [gaussianPDF_def]; refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
    have hsqrt_ge : 2 ≤ √(2 * Real.pi) :=
      Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi])
    have hinv_le : (√(2 * Real.pi))⁻¹ ≤ 1 / 2 := by
      simpa using inv_anti₀ zero_lt_two hsqrt_ge
    exact (mul_le_mul hinv_le (Real.exp_le_one_iff.mpr (by have := sq_nonneg x; linarith))
      (Real.exp_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hlint : ∫⁻ x in Set.Ioo (-δ) δ, gaussianPDF 0 1 x ≤ ENNReal.ofReal δ := by
    refine (lintegral_mono hpdf_le).trans_eq ?_
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by positivity)]; ring_nf
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq (ENNReal.toReal_ofReal hδ.le)

/-- **Dantzig fixed-sample impossibility**: for any nonempty population family $\iota$,
deterministic positive sample counts $R_j \ge 1$, precision $\Delta > 0$, error tolerance
$\alpha \in (0, 1)$, means $\mu$, and weights $a_j > 0$, there exists $\sigma > 0$ under which
the fixed-sample mean fails to achieve simultaneous $\Delta / 2$ accuracy with probability
$1 - \alpha$. -/
theorem exists_sigma_fixedSampleMean_measureReal_lt
    {ι : Type*} [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R : ι → ℕ} (hR : ∀ j, 1 ≤ R j) {Δ α : ℝ} (hΔ : 0 < Δ)
    (hα : α ∈ Set.Ioo 0 1) (μ a : ι → ℝ) (ha : ∀ j, 0 < a j) {Z : ι × ℕ → Ω → ℝ}
    (hZ_indep : iIndepFun Z P) (hZ_law : ∀ p, HasLaw (Z p) (gaussianReal 0 1) P) :
    ∃ σ > 0, P.real {ω | ∀ j : ι,
      |(R j : ℝ)⁻¹ * ∑ r ∈ Finset.range (R j),
        (μ j + √(a j) * σ * Z (j, r) ω) - μ j| < Δ / 2} < 1 - α := by
  let j₀ : ι := Classical.arbitrary ι
  rcases exists_measurable_gaussianFamily
      (hZ_indep.precomp fun _ _ heq ↦ (Prod.mk.inj heq).2) (fun r ↦ hZ_law (j₀, r)) with
    ⟨X', hX'_meas, hX'_ind, hX'_law, hX'_ae⟩
  set m := R j₀
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by have := hR j₀; omega)
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have ha₀ : 0 < √(a j₀) := Real.sqrt_pos.mpr (ha j₀)
  set σ := Δ * √(m : ℝ) / ((1 - α) * √(a j₀))
  refine ⟨σ, div_pos (mul_pos hΔ (Real.sqrt_pos.mpr hm_pos)) (mul_pos h1α ha₀), ?_⟩
  have hmul := gaussianReal_const_mul (hasLaw_sum_range_gaussianReal hX'_meas hX'_ind hX'_law m)
    (√(m : ℝ))⁻¹
  have hvar : NNReal.mk (((√(m : ℝ))⁻¹) ^ 2) (sq_nonneg _) * (m : ℝ≥0) = 1 := by
    ext; simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_natCast, NNReal.coe_one, inv_pow,
      Real.sq_sqrt hm_pos.le]
    exact inv_mul_cancel₀ hm_pos.ne'
  rw [hvar] at hmul
  have hstd_law : HasLaw (fun ω ↦ (√(m : ℝ))⁻¹ * ∑ r ∈ Finset.range m, X' r ω)
      (gaussianReal 0 1) P := by simpa using hmul
  set δ := (1 - α) / 2
  have hE₀_prob : P.real {ω | |((√(m : ℝ))⁻¹ * ∑ r ∈ Finset.range m, X' r ω)| < δ} ≤ δ := by
    rw [hstd_law.measureReal_eq (p := fun x ↦ |x| < δ)
      (measurableSet_Iio.preimage continuous_abs.measurable)]
    exact gaussianReal_real_abs_lt_le (half_pos h1α)
  have hj₀_sub : {ω | ∀ j : ι, |(R j : ℝ)⁻¹ * ∑ r ∈ Finset.range (R j),
        (μ j + √(a j) * σ * Z (j, r) ω) - μ j| < Δ / 2} ⊆
      {ω | |(m : ℝ)⁻¹ * ∑ r ∈ Finset.range m, (μ j₀ + √(a j₀) * σ * Z (j₀, r) ω) - μ j₀| <
        Δ / 2} := fun ω hω ↦ hω j₀
  have hj₀_ae : {ω | |(m : ℝ)⁻¹ * ∑ r ∈ Finset.range m,
        (μ j₀ + √(a j₀) * σ * Z (j₀, r) ω) - μ j₀| < Δ / 2} =ᵐ[P]
      {ω | |((√(m : ℝ))⁻¹ * ∑ r ∈ Finset.range m, X' r ω)| < δ} := by
    filter_upwards [hX'_ae] with ω hω
    have herr : (m : ℝ)⁻¹ * ∑ r ∈ Finset.range m, (μ j₀ + √(a j₀) * σ * Z (j₀, r) ω) - μ j₀ =
        (Δ / (1 - α)) * ((√(m : ℝ))⁻¹ * ∑ r ∈ Finset.range m, X' r ω) := by
      rw [show ∑ r ∈ Finset.range m, (μ j₀ + √(a j₀) * σ * Z (j₀, r) ω) =
          (m : ℝ) * μ j₀ + √(a j₀) * σ * ∑ r ∈ Finset.range m, X' r ω by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum, hω]]
      simp only [σ]; field_simp [hm_pos.ne', h1α.ne', ha₀.ne', (Real.sqrt_pos.mpr hm_pos).ne']
      linear_combination (Δ * ∑ x ∈ Finset.range m, X' x ω) * Real.mul_self_sqrt hm_pos.le
    rw [herr, abs_mul, abs_of_pos (div_pos hΔ h1α), ← lt_div_iff₀' (div_pos hΔ h1α),
      show Δ / 2 / (Δ / (1 - α)) = δ by simp only [δ]; field_simp [hΔ.ne', h1α.ne']]
  exact ((measureReal_mono hj₀_sub).trans_eq (measureReal_congr hj₀_ae)).trans_lt
    (hE₀_prob.trans_lt (by simp [δ]; linarith))

/-- **Concrete `Fin 2` non-vacuity and sharpness witness**: on the canonical infinite product
Gaussian space over `Fin 2 × ℕ` with $r_0 = 2$, $\Delta = 1$, $\alpha = 1 / 10$, weights
$a = (1, 4)$, and means $\mu = (0, 2)$, the two-stage procedure achieves both simultaneous
$< 1 / 2$ accuracy and strict ranking $\hat{\mu}_0 < \hat{\mu}_1$ with probability at least
$9 / 10$ for every $\sigma \ge 0$, whereas the fixed-sample estimator with $R = (2, 2)$ fails
for some $\sigma > 0$. -/
theorem exists_twoStageNormal_fin_two_witness :
    ∃ (P : Measure (Fin 2 × ℕ → ℝ)) (_ : IsProbabilityMeasure P),
      let Z : Fin 2 × ℕ → (Fin 2 × ℕ → ℝ) → ℝ := fun p ω ↦ ω p
      let μ : Fin 2 → ℝ := ![0, 2]
      let a : Fin 2 → ℝ := ![1, 4]
      let h : ℝ := twoStageCriticalConst 2 2 (1 / 10)
      iIndepFun Z P ∧ (∀ p, HasLaw (Z p) (gaussianReal 0 1) P) ∧ 0 < h ∧
      (∀ {σ : ℝ}, 0 ≤ σ →
        9 / 10 ≤ P.real {ω | ∀ j : Fin 2,
          |twoStageSampleMean 2 h 1 a
            (fun i r ↦ μ i + √(a i) * σ * Z (i, r) ω) j - μ j| < 1 / 2} ∧
        9 / 10 ≤ P.real {ω |
          twoStageSampleMean 2 h 1 a (fun i r ↦ μ i + √(a i) * σ * Z (i, r) ω) 0 <
            twoStageSampleMean 2 h 1 a (fun i r ↦ μ i + √(a i) * σ * Z (i, r) ω) 1}) ∧
      ∃ σ > 0, P.real {ω | ∀ j : Fin 2,
        |(2 : ℝ)⁻¹ * ∑ r ∈ Finset.range 2,
          (μ j + √(a j) * σ * Z (j, r) ω) - μ j| < 1 / 2} < 9 / 10 := by
  let P : Measure (Fin 2 × ℕ → ℝ) := Measure.infinitePi fun _ : Fin 2 × ℕ ↦ gaussianReal 0 1
  refine ⟨P, inferInstance, ?_⟩; dsimp only
  let Z : Fin 2 × ℕ → (Fin 2 × ℕ → ℝ) → ℝ := fun p ω ↦ ω p
  let μ : Fin 2 → ℝ := ![0, 2]; let a : Fin 2 → ℝ := ![1, 4]
  have hZ_indep : iIndepFun Z P := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hZ_law : ∀ p, HasLaw (Z p) (gaussianReal 0 1) P :=
    fun p ↦ (measurePreserving_eval_infinitePi (fun _ : Fin 2 × ℕ ↦ gaussianReal 0 1) p).hasLaw
  have ha : ∀ j : Fin 2, 0 < a j := fun j ↦ by fin_cases j <;> simp [a]
  have hα : (1 / 10 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have h910 : (1 : ℝ) - 1 / 10 = 9 / 10 := by norm_num
  refine ⟨hZ_indep, hZ_law, twoStageCriticalConst_pos 2 2 (1 / 10), fun {σ} hσ ↦ ?_, ?_⟩
  · have hconf := measureReal_forall_abs_twoStageSampleMean_sub_lt_ge
      (ι := Fin 2) (by norm_num : 2 ≤ 2) one_pos hα hσ μ a ha hZ_indep hZ_law
    have hrank := measureReal_twoStageSampleMean_ranking_ge
      (ι := Fin 2) (by norm_num : 2 ≤ 2) one_pos hα hσ μ a ha hZ_indep hZ_law
    simp only [Fintype.card_fin, h910] at hconf hrank
    exact ⟨hconf, hrank.trans (measureReal_mono fun ω hω ↦ hω 0 1 (by simp [μ]))⟩
  · have hdant := exists_sigma_fixedSampleMean_measureReal_lt
      (ι := Fin 2) (R := fun _ ↦ 2) (fun _ ↦ by norm_num) one_pos hα μ a ha hZ_indep hZ_law
    rwa [h910] at hdant

end SharpnessAndWitnesses

end ProbabilityTheory
