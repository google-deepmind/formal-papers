/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Sequential.ChangePoint
public import PaperLib.Statistics.Sequential.WaldIdentity
public import PaperLib.Probability.Coupling.StochasticOrder
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Independence.InfinitePi

/-!
# Pathwise Monotonicity, Stochastic Dominance, and Asymptotic Bounds for CUSUM and Random Walks

This module develops pathwise monotonicity, stochastic-order comparisons, unbounded-increment
delay asymptotics, and first-passage finiteness criteria for Page's cumulative sum (CUSUM)
procedure and discrete-time random walks, all proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Pathwise monotonicity**: pointwise and almost-everywhere increment inequalities
   `Z₁ k ω ≤ Z₂ k ω` propagate monotonically to `cusumProcess` and antitonicity to
   `cusumStoppingTime`.
2. **Stochastic dominance comparisons**: for independent and identically distributed sequences on
   `ℕ → ℝ`, first-order stochastic dominance `IsStochasticallyDominated ν₁ ν₂` reverses expected
   CUSUM stopping times and preserves the nonnegativity persistence probability
   `P {ω | ∀ n, 0 ≤ partialSumProcess _ n ω}`, characterized pathwise via suffix-sum maxima.
3. **Unbounded-increment Lorden CUSUM delay asymptotic**: for integrable i.i.d. increments with
   strictly positive drift `μ = ∫ Z 0 ∂P₁ > 0`, upper truncation at `M` plus dominated convergence
   yields `limsup_{A → ∞} E₁[τ_CUSUM(A)] / A ≤ 1 / μ` without requiring bounded increments.
4. **Positive-drift random walk persistence**: by the strong law of large numbers and block
   independence on infinite product spaces, an i.i.d. random walk with `∫ Z 0 ∂P > 0` remains
   nonnegative forever (`∀ n, 0 ≤ S_n`) with strictly positive probability.
5. **First negative passage and Kullback–Leibler truncation**: for an i.i.d. random walk whose
   lower-truncated increment `max (Z 0) (-M)` has negative expectation, the first strict negative
   passage time `firstNegPassage Z` has finite `ℝ≥0∞` expectation; this applies in particular
   to the log-likelihood ratio `MeasureTheory.llr Gbar F` whenever
   `0 < InformationTheory.klDiv Gbar F`.

## Main definitions

* `ProbabilityTheory.firstNegPassage`: first positive time `n ≥ 1` at which
  `partialSumProcess Z n ω < 0` in `WithTop ℕ`.

## Main results

* `ProbabilityTheory.cusumProcess_mono`, `ProbabilityTheory.cusumStoppingTime_anti`,
  `ProbabilityTheory.cusumProcess_le_of_le_ae`, `ProbabilityTheory.cusumStoppingTime_le_of_le_ae`:
  pointwise and almost-everywhere monotonicity of `cusumProcess` and antitonicity of
  `cusumStoppingTime`.
* `ProbabilityTheory.lintegral_cusumStoppingTime_le_of_isStochasticallyDominated`,
  `ProbabilityTheory.measure_forall_nonneg_partialSum_le_of_isStochasticallyDominated`,
  `ProbabilityTheory.forall_nonneg_partialSum_iff_forall_suffix_max_nonneg`: stochastic-dominance
  comparisons on `ℕ → ℝ` and pathwise suffix-sum characterization of persistence.
* `ProbabilityTheory.exists_bound_lintegral_cusumStoppingTime_of_integrable`,
  `ProbabilityTheory.eventually_toReal_lintegral_cusumStoppingTime_div_le`: Lorden's first-order
  CUSUM detection-delay asymptotic for integrable i.i.d. increments.
* `ProbabilityTheory.pos_measure_forall_nonneg_partialSumProcess`,
  `ProbabilityTheory.exists_nontrivial_positive_drift_persistence`: positive-drift random walk
  nonnegativity persistence and explicit Bernoulli `(3/4)` witness.
* `ProbabilityTheory.firstNegPassage_def`, `ProbabilityTheory.firstNegPassage_eq_hittingAfter`,
  `ProbabilityTheory.one_le_firstNegPassage`, `ProbabilityTheory.firstNegPassage_le_iff`,
  `ProbabilityTheory.firstNegPassage_eq_top_iff`,
  `ProbabilityTheory.isStoppingTime_firstNegPassage`,
  `ProbabilityTheory.lintegral_firstNegPassage_lt_top`: stopping-time API and finite expected
  first negative passage under negative lower-truncated drift.
* `ProbabilityTheory.exists_trunc_neg_of_klDiv_pos`: negative lower-truncated expectation of the
  log-likelihood ratio from strictly positive Kullback–Leibler divergence.

## References

* G. Lorden, *Procedures for reacting to a change in distribution*, Ann. Math. Stat. **42**
  (1971), no. 6, 1897–1908, `doi:10.1214/aoms/1177693055`.
* D. Siegmund, *Sequential Analysis: Tests and Confidence Intervals*, Springer Series in
  Statistics, Springer, New York, 1985, `doi:10.1007/978-1-4757-1862-1`.
* A. Tartakovsky, I. Nikiforov, and M. Basseville, *Sequential Analysis: Hypothesis Testing and
  Changepoint Detection*, Chapman and Hall/CRC, 2014, `doi:10.1201/b17279`.
* Patrick Vincent Lubenia, Taposh Banerjee, *Robust Quickest Change Detection with
  Cost-Efficient Experiment Design and Unknown Post-Change Model*, arXiv:2610.16055 (2026)
  (source licensed under CC BY 4.0).

## Tags

CUSUM, sequential change-point detection, random walk, first passage time, stochastic dominance,
Lorden asymptotic, Kullback–Leibler divergence
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Pathwise CUSUM monotonicity -/

section PathwiseMonotonicity

private lemma natCast_eq_some : ∀ m : ℕ, (m : WithTop ℕ) = WithTop.some m
  | 0 => rfl
  | m + 1 => by rw [Nat.cast_succ, natCast_eq_some m]; rfl

private lemma cusumProcess_mono_at {Ω : Type*} {Z₁ Z₂ : ℕ → Ω → ℝ} {ω : Ω}
    (h : ∀ k, Z₁ k ω ≤ Z₂ k ω) : ∀ n : ℕ, cusumProcess Z₁ n ω ≤ cusumProcess Z₂ n ω
  | 0 => le_rfl
  | n + 1 => max_le_max (add_le_add (cusumProcess_mono_at h n) (h n)) le_rfl

private lemma cusumStoppingTime_anti_at {Ω : Type*} {Z₁ Z₂ : ℕ → Ω → ℝ} {ω : Ω}
    (h : ∀ k, Z₁ k ω ≤ Z₂ k ω) (A : ℝ) :
    cusumStoppingTime Z₂ A ω ≤ cusumStoppingTime Z₁ A ω := by
  by_cases htop : cusumStoppingTime Z₁ A ω = ⊤
  · simp [htop]
  · lift cusumStoppingTime Z₁ A ω to ℕ using htop with n hn
    obtain ⟨k, hkn, hkA⟩ := cusumStoppingTime_le_iff.mp hn.symm.le
    exact cusumStoppingTime_le_iff.mpr ⟨k, hkn, hkA.trans (cusumProcess_mono_at h k)⟩

/-- Pointwise monotonicity of Page's additive CUSUM process in the increment sequence. -/
theorem cusumProcess_mono {Ω : Type*} {Z₁ Z₂ : ℕ → Ω → ℝ}
    (h : ∀ k ω, Z₁ k ω ≤ Z₂ k ω) (n : ℕ) (ω : Ω) :
    cusumProcess Z₁ n ω ≤ cusumProcess Z₂ n ω :=
  cusumProcess_mono_at (fun k ↦ h k ω) n

/-- Pointwise antitonicity of Page's CUSUM stopping time in the increment sequence. -/
theorem cusumStoppingTime_anti {Ω : Type*} {Z₁ Z₂ : ℕ → Ω → ℝ}
    (h : ∀ k ω, Z₁ k ω ≤ Z₂ k ω) (A : ℝ) (ω : Ω) :
    cusumStoppingTime Z₂ A ω ≤ cusumStoppingTime Z₁ A ω :=
  cusumStoppingTime_anti_at (fun k ↦ h k ω) A

/-- Almost-everywhere monotonicity of `cusumProcess` under `Z₁ k ≤ᵐ[P] Z₂ k`. -/
theorem cusumProcess_le_of_le_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z₁ Z₂ : ℕ → Ω → ℝ} (h : ∀ k, Z₁ k ≤ᵐ[P] Z₂ k) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, cusumProcess Z₁ n ω ≤ cusumProcess Z₂ n ω := by
  filter_upwards [ae_all_iff.mpr h] with ω hω n using cusumProcess_mono_at hω n

/-- Almost-everywhere antitonicity of `cusumStoppingTime` under `Z₁ k ≤ᵐ[P] Z₂ k`. -/
theorem cusumStoppingTime_le_of_le_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z₁ Z₂ : ℕ → Ω → ℝ} (h : ∀ k, Z₁ k ≤ᵐ[P] Z₂ k) :
    ∀ᵐ ω ∂P, ∀ A : ℝ, cusumStoppingTime Z₂ A ω ≤ cusumStoppingTime Z₁ A ω := by
  filter_upwards [ae_all_iff.mpr h] with ω hω A using cusumStoppingTime_anti_at hω A

end PathwiseMonotonicity

/-! ### Stochastic dominance comparison for i.i.d. CUSUM and walk persistence -/

section StochasticDominanceComparison

private lemma cusumProcess_comp_pi {α : Type*} (f : ℕ → α → ℝ) (x : ℕ → α) :
    ∀ n : ℕ, cusumProcess (fun k y ↦ y k) n (fun k ↦ f k (x k)) =
      cusumProcess (fun k y ↦ f k (y k)) n x
  | 0 => rfl
  | n + 1 => by
    simp only [cusumProcess_succ, cusumProcess_comp_pi f x n]

private lemma cusumStoppingTime_comp_pi {α : Type*} (f : ℕ → α → ℝ) (A : ℝ) (x : ℕ → α) :
    cusumStoppingTime (fun k y ↦ y k) A (fun k ↦ f k (x k)) =
      cusumStoppingTime (fun k y ↦ f k (y k)) A x := by
  simp only [cusumStoppingTime_def, cusumProcess_comp_pi]

private lemma measurable_toENNReal_cusumStoppingTime_coord (A : ℝ) :
    Measurable (fun x : ℕ → ℝ ↦
      ENat.toENNReal (cusumStoppingTime (fun k (y : ℕ → ℝ) ↦ y k) A x)) := by
  have hτ := isStoppingTime_cusumStoppingTime
    (fun k ↦ (measurable_prefixFiltration_succ (fun j (y : ℕ → ℝ) ↦ y j)
      (fun j ↦ measurable_pi_apply j) k).stronglyMeasurable) A
  exact (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp hτ.measurable'

private lemma measurableSet_forall_nonneg_partialSum_coord :
    MeasurableSet
      {x : ℕ → ℝ | ∀ n : ℕ, 0 ≤ partialSumProcess (fun k (y : ℕ → ℝ) ↦ y k) n x} := by
  have heq : {x : ℕ → ℝ | ∀ n : ℕ, 0 ≤ partialSumProcess (fun k (y : ℕ → ℝ) ↦ y k) n x} =
      ⋂ n : ℕ, {x : ℕ → ℝ | 0 ≤ partialSumProcess (fun k (y : ℕ → ℝ) ↦ y k) n x} := by
    ext x; simp
  rw [heq]
  refine MeasurableSet.iInter fun n ↦ measurableSet_le measurable_const ?_
  rw [partialSumProcess_def]
  exact Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k

/-- **Stochastic-dominance order reversal for i.i.d. CUSUM stopping times**: if `ν₁` is
first-order stochastically dominated by `ν₂`, then the canonical i.i.d. CUSUM stopping time at
threshold `A` has smaller or equal expected value under `ν₂` than under `ν₁`. -/
theorem lintegral_cusumStoppingTime_le_of_isStochasticallyDominated
    {ν₁ ν₂ : Measure ℝ} [IsProbabilityMeasure ν₁]
    (hdom : IsStochasticallyDominated ν₁ ν₂) (A : ℝ) :
    ∫⁻ ω, ENat.toENNReal (cusumStoppingTime (fun k x ↦ x k) A ω)
        ∂(Measure.infinitePi fun _ : ℕ ↦ ν₂) ≤
      ∫⁻ ω, ENat.toENNReal (cusumStoppingTime (fun k x ↦ x k) A ω)
        ∂(Measure.infinitePi fun _ : ℕ ↦ ν₁) := by
  let _ : IsProbabilityMeasure ν₂ := hdom.isProbabilityMeasure_right
  obtain ⟨π, hπ⟩ := (exists_isMonotoneCoupling_iff_isStochasticallyDominated_real ν₁ ν₂).mpr hdom
  let _ : IsProbabilityMeasure π := hπ.isCoupling.isProbabilityMeasure
  let Pπ : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi fun _ : ℕ ↦ π
  let proj₁ : (ℕ → ℝ × ℝ) → (ℕ → ℝ) := fun z k ↦ (z k).1
  let proj₂ : (ℕ → ℝ × ℝ) → (ℕ → ℝ) := fun z k ↦ (z k).2
  have hproj₁ : Measurable proj₁ :=
    Measurable.of_eval fun k ↦ measurable_fst.comp (measurable_pi_apply k)
  have hproj₂ : Measurable proj₂ :=
    Measurable.of_eval fun k ↦ measurable_snd.comp (measurable_pi_apply k)
  have hmap₁ : Pπ.map proj₁ = Measure.infinitePi fun _ : ℕ ↦ ν₁ := by
    simpa only [Pπ, proj₁, hπ.isCoupling.measurePreserving_fst.map_eq] using
      Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ π) (fun _ : ℕ ↦ measurable_fst)
  have hmap₂ : Pπ.map proj₂ = Measure.infinitePi fun _ : ℕ ↦ ν₂ := by
    simpa only [Pπ, proj₂, hπ.isCoupling.measurePreserving_snd.map_eq] using
      Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ π) (fun _ : ℕ ↦ measurable_snd)
  have hae_le : ∀ k : ℕ, (fun z : ℕ → ℝ × ℝ ↦ (z k).1) ≤ᵐ[Pπ] fun z ↦ (z k).2 := fun k ↦ by
    have heval : Pπ.map (fun z : ℕ → ℝ × ℝ ↦ z k) = π :=
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ π) k
    exact (ae_map_iff (measurable_pi_apply k).aemeasurable
      (measurableSet_le measurable_fst measurable_snd)).mp (heval.symm ▸ hπ.ae_le)
  rw [← hmap₂, ← hmap₁,
    lintegral_map (measurable_toENNReal_cusumStoppingTime_coord A) hproj₂,
    lintegral_map (measurable_toENNReal_cusumStoppingTime_coord A) hproj₁]
  refine lintegral_mono_ae ?_
  filter_upwards [cusumStoppingTime_le_of_le_ae hae_le] with z hz
  simp only [proj₁, proj₂, cusumStoppingTime_comp_pi]
  exact ENat.toENNReal_mono (hz A)

/-- **Stochastic-dominance monotonicity of random-walk nonnegativity persistence**: if `ν₁` is
first-order stochastically dominated by `ν₂`, then the probability that all partial sums stay
nonnegative is at least as large under `ν₂^ℕ` as under `ν₁^ℕ`. -/
theorem measure_forall_nonneg_partialSum_le_of_isStochasticallyDominated
    {ν₁ ν₂ : Measure ℝ} [IsProbabilityMeasure ν₁]
    (hdom : IsStochasticallyDominated ν₁ ν₂) :
    Measure.infinitePi (fun _ : ℕ ↦ ν₁)
        {ω | ∀ n : ℕ, 0 ≤ partialSumProcess (fun k x ↦ x k) n ω} ≤
      Measure.infinitePi (fun _ : ℕ ↦ ν₂)
        {ω | ∀ n : ℕ, 0 ≤ partialSumProcess (fun k x ↦ x k) n ω} := by
  let _ : IsProbabilityMeasure ν₂ := hdom.isProbabilityMeasure_right
  obtain ⟨π, hπ⟩ := (exists_isMonotoneCoupling_iff_isStochasticallyDominated_real ν₁ ν₂).mpr hdom
  let _ : IsProbabilityMeasure π := hπ.isCoupling.isProbabilityMeasure
  let Pπ : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi fun _ : ℕ ↦ π
  let proj₁ : (ℕ → ℝ × ℝ) → (ℕ → ℝ) := fun z k ↦ (z k).1
  let proj₂ : (ℕ → ℝ × ℝ) → (ℕ → ℝ) := fun z k ↦ (z k).2
  have hproj₁ : Measurable proj₁ :=
    Measurable.of_eval fun k ↦ measurable_fst.comp (measurable_pi_apply k)
  have hproj₂ : Measurable proj₂ :=
    Measurable.of_eval fun k ↦ measurable_snd.comp (measurable_pi_apply k)
  have hmap₁ : Pπ.map proj₁ = Measure.infinitePi fun _ : ℕ ↦ ν₁ := by
    simpa only [Pπ, proj₁, hπ.isCoupling.measurePreserving_fst.map_eq] using
      Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ π) (fun _ : ℕ ↦ measurable_fst)
  have hmap₂ : Pπ.map proj₂ = Measure.infinitePi fun _ : ℕ ↦ ν₂ := by
    simpa only [Pπ, proj₂, hπ.isCoupling.measurePreserving_snd.map_eq] using
      Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ π) (fun _ : ℕ ↦ measurable_snd)
  have hae_coord : ∀ᵐ z ∂Pπ, ∀ k : ℕ, (z k).1 ≤ (z k).2 := ae_all_iff.mpr fun k ↦ by
    have heval : Pπ.map (fun z : ℕ → ℝ × ℝ ↦ z k) = π :=
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ π) k
    exact (ae_map_iff (measurable_pi_apply k).aemeasurable
      (measurableSet_le measurable_fst measurable_snd)).mp (heval.symm ▸ hπ.ae_le)
  rw [← hmap₁, ← hmap₂,
    Measure.map_apply hproj₁ measurableSet_forall_nonneg_partialSum_coord,
    Measure.map_apply hproj₂ measurableSet_forall_nonneg_partialSum_coord]
  refine measure_mono_ae ?_
  filter_upwards [hae_coord] with z hz hnonneg n
  have hle : partialSumProcess (fun k (y : ℕ → ℝ) ↦ y k) n (proj₁ z) ≤
      partialSumProcess (fun k (y : ℕ → ℝ) ↦ y k) n (proj₂ z) :=
    Finset.sum_le_sum fun k _ ↦ hz k
  exact (hnonneg n).trans hle

/-- **Pathwise equivalence between all-time nonnegativity of partial sums and nonnegativity of
all nonempty suffix-sum maxima**: `∀ n, 0 ≤ S_n(ω)` holds if and only if for every `n : ℕ`,
`max_{0 ≤ k ≤ n} ∑_{i = k}^n Z_i(ω) ≥ 0`. -/
theorem forall_nonneg_partialSum_iff_forall_suffix_max_nonneg {Ω : Type*}
    (Z : ℕ → Ω → ℝ) (ω : Ω) :
    (∀ n : ℕ, 0 ≤ partialSumProcess Z n ω) ↔
      ∀ n : ℕ, 0 ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ ∑ i ∈ Finset.Ico k (n + 1), Z i ω) := by
  refine ⟨fun h n ↦ ?_, fun h m ↦ ?_⟩
  · have hk0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ n)
    have h0 : ∑ i ∈ Finset.Ico 0 (n + 1), Z i ω = partialSumProcess Z (n + 1) ω := by
      rw [partialSumProcess_def]; simp
    calc (0 : ℝ) ≤ partialSumProcess Z (n + 1) ω := h (n + 1)
      _ = ∑ i ∈ Finset.Ico 0 (n + 1), Z i ω := h0.symm
      _ ≤ _ := Finset.le_sup' (fun k ↦ ∑ i ∈ Finset.Ico k (n + 1), Z i ω) hk0
  · induction m using Nat.strong_induction_on with
    | _ m ih =>
      cases m with
      | zero => simp
      | succ n =>
        obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_sup'
          Finset.nonempty_range_add_one (fun k ↦ ∑ i ∈ Finset.Ico k (n + 1), Z i ω)
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
        have hsplit : partialSumProcess Z (n + 1) ω =
            partialSumProcess Z k ω + ∑ i ∈ Finset.Ico k (n + 1), Z i ω := by
          rw [partialSumProcess_def, partialSumProcess_def,
            Finset.sum_range_add_sum_Ico (fun i ↦ Z i ω) (Nat.le_succ_of_le hkn)]
        rw [hsplit, ← hk_eq]
        exact add_nonneg (ih k (Nat.lt_succ_of_le hkn)) (h n)

end StochasticDominanceComparison

/-! ### Unbounded-increment Lorden CUSUM delay asymptotic -/

section UnboundedLordenDelay

private lemma integrable_min_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z₀ : Ω → ℝ} (hZ₀_int : Integrable Z₀ P) (M : ℝ) (hM : 0 ≤ M) :
    Integrable (fun ω ↦ min (Z₀ ω) M) P := by
  refine hZ₀_int.norm.mono' (hZ₀_int.aestronglyMeasurable.inf aestronglyMeasurable_const)
    (Eventually.of_forall fun ω ↦ ?_)
  simp only [Real.norm_eq_abs]
  by_cases hle : Z₀ ω ≤ M
  · rw [min_eq_left hle]
  · push Not at hle
    rw [min_eq_right hle.le, abs_of_nonneg hM, abs_of_pos (hM.trans_lt hle)]
    exact hle.le

private lemma tendsto_integral_min_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z₀ : Ω → ℝ} (hZ₀_int : Integrable Z₀ P) :
    Tendsto (fun m : ℕ ↦ ∫ ω, min (Z₀ ω) (m : ℝ) ∂P) atTop (𝓝 (∫ ω, Z₀ ω ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ |Z₀ ω|)
    (fun m ↦ hZ₀_int.aestronglyMeasurable.inf aestronglyMeasurable_const) hZ₀_int.norm
    (fun m ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun ω ↦ ?_)
  · rw [Real.norm_eq_abs]
    by_cases hle : Z₀ ω ≤ (m : ℝ)
    · rw [min_eq_left hle]
    · push Not at hle
      rw [min_eq_right hle.le, abs_of_nonneg (Nat.cast_nonneg m),
        abs_of_pos ((Nat.cast_nonneg m).trans_lt hle)]
      exact hle.le
  · obtain ⟨N, hN⟩ := exists_nat_ge (Z₀ ω)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    exact (min_eq_left (hN.trans (Nat.cast_le.mpr hm))).symm

/-- **Upper-truncated Lorden CUSUM delay bound for integrable i.i.d. increments**: if `(Z_k)` is
i.i.d. with `Z_0 ∈ L¹(P₁)` and `μ = ∫ Z_0 ∂P₁ > 0`, then for every `ε ∈ (0, μ)` there exists
`M ≥ 0` such that `E₁[τ_CUSUM(A)] ≤ (A + M) / (μ - ε)` for all `A > 0`. -/
theorem exists_bound_lintegral_cusumStoppingTime_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P₁ : Measure Ω} [IsProbabilityMeasure P₁] {Z : ℕ → Ω → ℝ}
    (hZ_meas : ∀ k, Measurable (Z k)) (hindep : iIndepFun Z P₁)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) P₁ P₁)
    (hZ0_int : Integrable (Z 0) P₁)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < ∫ ω, Z 0 ω ∂P₁) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ A : ℝ, 0 < A →
      ∫⁻ ω, ENat.toENNReal (cusumStoppingTime Z A ω) ∂P₁ ≤
        ENNReal.ofReal ((A + M) / (∫ ω, Z 0 ω ∂P₁ - ε)) := by
  let μ := ∫ ω, Z 0 ω ∂P₁
  -- Step 1: Choose an integer upper cutoff `M₀` with truncated drift above `μ - ε`.
  have hlim := tendsto_integral_min_nat hZ0_int
  obtain ⟨M₀, hM₀⟩ := ((tendsto_order.mp hlim).1 (μ - ε) (sub_lt_self μ hε_pos)).exists
  let M : ℝ := (M₀ : ℝ)
  let Zt : ℕ → Ω → ℝ := fun k ω ↦ min (Z k ω) M
  let ℱ := prefixFiltration Z hZ_meas
  have hZt_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Zt k) := fun k ↦
    ((measurable_id.min measurable_const).comp
      (measurable_prefixFiltration_succ Z hZ_meas k)).stronglyMeasurable
  have hZt0_int : Integrable (Zt 0) P₁ := integrable_min_nat hZ0_int M (Nat.cast_nonneg M₀)
  have hZt_ident : ∀ k, IdentDistrib (Zt k) (Zt 0) P₁ P₁ := fun k ↦
    (hident k).comp (measurable_id.min measurable_const)
  have hZt_int : ∀ k, Integrable (Zt k) P₁ := fun k ↦
    (hZt_ident k).symm.integrable_snd hZt0_int
  -- Step 2: Check positive conditional drift and apply Lorden's bounded-increment delay bound.
  have hZt_drift : ∀ k, (fun _ : Ω ↦ μ - ε) ≤ᵐ[P₁] P₁[Zt k | ℱ k] := fun k ↦ by
    filter_upwards [condExp_comp_of_indep hZt_meas (fun j ↦ by
      refine indep_of_indep_of_le_right (hindep.indep_prefixFiltration hZ_meas j) ?_
      change MeasurableSpace.comap ((fun x ↦ min x M) ∘ Z j) inferInstance ≤
        MeasurableSpace.comap (Z j) inferInstance
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_id.min measurable_const).comap_le)
      id measurable_id k] with ω hω
    change μ - ε ≤ P₁[fun ω' ↦ id (Zt k ω') | ℱ k] ω
    rw [hω]
    simp only [id_eq]
    rw [(hZt_ident k).integral_eq]
    exact hM₀.le
  refine ⟨M, Nat.cast_nonneg M₀, fun A hA ↦ ?_⟩
  have hbound := lintegral_cusumStoppingTime_le_ofReal_div hA (sub_pos.mpr hε_lt)
    (Nat.cast_nonneg M₀) hZt_meas hZt_int hZt_drift
    (fun k ↦ Eventually.of_forall fun ω ↦ min_le_right (Z k ω) M)
  refine (lintegral_mono fun ω ↦ ENat.toENNReal_mono
    (cusumStoppingTime_anti (fun k ω' ↦ min_le_left (Z k ω') M) A ω)).trans hbound

/-- **Lorden's first-order CUSUM detection-delay asymptotic** for integrable i.i.d. increments:
when `μ = ∫ Z_0 ∂P₁ > 0`, `(E₁[τ_CUSUM(A)]) / A ≤ 1 / μ + ε` eventually as `A → ∞`. -/
theorem eventually_toReal_lintegral_cusumStoppingTime_div_le {Ω : Type*} [MeasurableSpace Ω]
    {P₁ : Measure Ω} [IsProbabilityMeasure P₁] {Z : ℕ → Ω → ℝ}
    (hZ_meas : ∀ k, Measurable (Z k)) (hindep : iIndepFun Z P₁)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) P₁ P₁)
    (hZ0_int : Integrable (Z 0) P₁) (hμ_pos : 0 < ∫ ω, Z 0 ω ∂P₁) :
    ∀ ε > 0, ∀ᶠ A in Filter.atTop,
      (∫⁻ ω, ENat.toENNReal (cusumStoppingTime Z A ω) ∂P₁).toReal / A ≤
        1 / (∫ ω, Z 0 ω ∂P₁) + ε := by
  intro ε hε
  let μ := ∫ ω, Z 0 ω ∂P₁
  let δ := min (μ / 2) (ε * μ ^ 2 / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hμ_pos) (by positivity)
  have hδ_le_half : δ ≤ μ / 2 := min_le_left _ _
  have hδ_lt : δ < μ := hδ_le_half.trans_lt (half_lt_self hμ_pos)
  have hμδ_pos : 0 < μ - δ := sub_pos.mpr hδ_lt
  have hinv_diff : 1 / (μ - δ) - 1 / μ ≤ ε / 2 := by
    have h1 : 1 / (μ - δ) - 1 / μ = δ / (μ * (μ - δ)) := by
      calc 1 / (μ - δ) - 1 / μ = (μ - (μ - δ)) / ((μ - δ) * μ) := by
            rw [div_sub_div _ _ hμδ_pos.ne' hμ_pos.ne']; ring
        _ = δ / (μ * (μ - δ)) := by ring
    rw [h1, div_le_iff₀ (mul_pos hμ_pos hμδ_pos)]
    have hδ_le2 : δ ≤ ε * μ ^ 2 / 4 := min_le_right _ _
    nlinarith [sq_nonneg μ]
  obtain ⟨M, hM, hbound⟩ := exists_bound_lintegral_cusumStoppingTime_of_integrable
    hZ_meas hindep hident hZ0_int hδ_pos hδ_lt
  filter_upwards [eventually_ge_atTop (max 1 (2 * M / ((μ - δ) * ε)))] with A hA
  have hA1 : 1 ≤ A := (le_max_left _ _).trans hA
  have hA_pos : 0 < A := zero_lt_one.trans_le hA1
  have hAM : 2 * M / ((μ - δ) * ε) ≤ A := (le_max_right _ _).trans hA
  have hM_term : M / (A * (μ - δ)) ≤ ε / 2 := by
    rw [div_le_iff₀ (mul_pos hA_pos hμδ_pos)]
    rw [div_le_iff₀ (mul_pos hμδ_pos hε)] at hAM
    nlinarith
  have htoReal : (∫⁻ ω, ENat.toENNReal (cusumStoppingTime Z A ω) ∂P₁).toReal ≤
      (A + M) / (μ - δ) := by
    have hpos : 0 ≤ (A + M) / (μ - δ) := div_nonneg (by linarith) hμδ_pos.le
    have h1 : (∫⁻ ω, ENat.toENNReal (cusumStoppingTime Z A ω) ∂P₁).toReal ≤
        (ENNReal.ofReal ((A + M) / (μ - δ))).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound A hA_pos)
    rwa [ENNReal.toReal_ofReal hpos] at h1
  calc (∫⁻ ω, ENat.toENNReal (cusumStoppingTime Z A ω) ∂P₁).toReal / A
      ≤ ((A + M) / (μ - δ)) / A := div_le_div_of_nonneg_right htoReal hA_pos.le
    _ = 1 / (μ - δ) + M / (A * (μ - δ)) := by
        field_simp [hμδ_pos.ne', hA_pos.ne']
    _ ≤ (1 / μ + ε / 2) + ε / 2 := by linarith
    _ = 1 / μ + ε := by ring

end UnboundedLordenDelay

/-! ### Positive-drift random walk persistence -/

section PositiveDriftPersistence

private lemma exists_pos_measure_Ici_of_integral_pos {ν : Measure ℝ}
    (hint : Integrable id ν) (hpos : 0 < ∫ y, y ∂ν) :
    ∃ δ : ℝ, 0 < δ ∧ 0 < ν (Set.Ici δ) := by
  by_contra! hall
  have hnull : ν (Set.Ioi (0 : ℝ)) = 0 := by
    have hu : Set.Ioi (0 : ℝ) = ⋃ m : ℕ, Set.Ici (1 / ((m : ℝ) + 1)) := by
      ext y
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ici]
      refine ⟨fun hy ↦ ?_,
        fun ⟨m, hm⟩ ↦ (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)).trans_le hm⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hy
      exact ⟨m, by linarith⟩
    rw [hu]
    exact measure_iUnion_null fun m ↦ nonpos_iff_eq_zero.mp (hall _ (by positivity))
  have hae : ∀ᵐ y ∂ν, y ≤ 0 := by
    rw [ae_iff, show {y : ℝ | ¬ y ≤ 0} = Set.Ioi 0 by ext y; simp]
    exact hnull
  have hint_le : ∫ y, y ∂ν ≤ 0 := by
    simpa only [id_eq, Pi.zero_apply, integral_zero] using
      integral_mono_ae hint (integrable_zero _ _ ν) hae
  linarith

private lemma partialSumProcess_shift_split (x : ℕ → ℝ) {m₀ n : ℕ} (hn : m₀ < n) :
    partialSumProcess (fun k y ↦ y k) n x =
      partialSumProcess (fun k y ↦ y k) m₀ x +
        partialSumProcess (fun k y ↦ y k) (n - m₀) (fun k ↦ x (m₀ + k)) := by
  simp only [partialSumProcess_def]
  rw [← Finset.sum_range_add_sum_Ico (fun i ↦ x i) hn.le]
  congr 1
  refine Finset.sum_bij (fun i _ ↦ i - m₀) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Ico] at hi
    exact Finset.mem_range.mpr (by omega)
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_Ico] at hi₁ hi₂
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    exact ⟨m₀ + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi
    rw [Finset.mem_Ico] at hi
    simp [Nat.add_sub_of_le hi.1]

private lemma ae_exists_nat_neg_le_partialSumProcess_of_pos_mean {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν_int : Integrable id ν) (hμ_pos : 0 < ∫ y, y ∂ν) :
    (Measure.infinitePi fun _ : ℕ ↦ ν)
        (⋃ K : ℕ, {x : ℕ → ℝ | ∀ n : ℕ, -(K : ℝ) ≤ partialSumProcess (fun k y ↦ y k) n x}) =
      1 := by
  let P_pi : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ν
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k x ↦ x k
  have hX0_int : Integrable (X 0) P_pi := by
    have hev : P_pi.map (X 0) = ν := Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ ν) 0
    exact (integrable_map_measure aestronglyMeasurable_id
      (measurable_pi_apply 0).aemeasurable).mp (hev.symm ▸ hν_int)
  have hX0_mean : ∫ x, X 0 x ∂P_pi = ∫ y, y ∂ν := by
    have hev : P_pi.map (X 0) = ν := Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ ν) 0
    calc ∫ x, X 0 x ∂P_pi = ∫ y, y ∂(P_pi.map (X 0)) :=
          (integral_map (μ := P_pi) (φ := X 0) (f := id)
            (measurable_pi_apply 0).aemeasurable aestronglyMeasurable_id).symm
      _ = ∫ y, y ∂ν := by rw [hev]
  have hX_pair : Pairwise ((· ⟂ᵢ[P_pi] ·) on X) := fun i j hij ↦
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ν)).indepFun hij
  have hslln := strong_law_ae X hX0_int hX_pair fun i ↦ Measure.identDistrib_eval_infinitePi ν i 0
  let B : ℕ → Set (ℕ → ℝ) := fun K ↦ {x | ∀ n : ℕ, -(K : ℝ) ≤ partialSumProcess X n x}
  have hB_meas : ∀ K : ℕ, MeasurableSet (B K) := fun K ↦ by
    have heq : B K = ⋂ n : ℕ, {x : ℕ → ℝ | -(K : ℝ) ≤ partialSumProcess X n x} := by
      ext x; simp [B]
    rw [heq]
    refine MeasurableSet.iInter fun n ↦ measurableSet_le measurable_const ?_
    rw [partialSumProcess_def]
    exact Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k
  have hcompl : (⋃ K : ℕ, B K)ᶜ = {x : ℕ → ℝ | ¬ ∃ K : ℕ, x ∈ B K} := by
    ext x; simp
  rw [← prob_compl_eq_zero_iff (MeasurableSet.iUnion hB_meas), hcompl, ← ae_iff]
  filter_upwards [hslln] with x hx
  rw [hX0_mean] at hx
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp hx).1 ((∫ y, y ∂ν) / 2) (half_lt_self hμ_pos))
  let L := (Finset.range (N + 1)).inf' Finset.nonempty_range_add_one
    (fun n ↦ partialSumProcess X n x)
  obtain ⟨K, hK⟩ := exists_nat_ge (-L)
  refine ⟨K, fun n ↦ ?_⟩
  by_cases hn : n ≤ N
  · have hL_le : L ≤ partialSumProcess X n x :=
      Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    linarith
  · push Not at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
    have havg : 0 < (n : ℝ)⁻¹ * partialSumProcess X n x := by
      simpa [partialSumProcess_def, smul_eq_mul] using (half_pos hμ_pos).trans (hN n hn.le)
    have hS_pos : 0 < partialSumProcess X n x :=
      pos_of_mul_pos_right havg (inv_nonneg.mpr hn_pos.le)
    linarith [Nat.cast_nonneg (α := ℝ) K]

/-- **Positive-drift random walk persistence**: for i.i.d. integrable real random variables
`(Z_k)` with `∫ Z_0 ∂P > 0`, the random walk `S_n = ∑_{k < n} Z_k` remains nonnegative for all
`n : ℕ` with strictly positive probability. -/
theorem pos_measure_forall_nonneg_partialSumProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ}
    (hZ_meas : ∀ k, Measurable (Z k)) (hindep : iIndepFun Z P)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hZ0_int : Integrable (Z 0) P) (hμ_pos : 0 < ∫ ω, Z 0 ω ∂P) :
    0 < P {ω | ∀ n : ℕ, 0 ≤ partialSumProcess Z n ω} := by
  -- Step 1: Push forward `(Z_k)` to the canonical i.i.d. coordinate law `P_pi = ν^ℕ`.
  let ν : Measure ℝ := P.map (Z 0)
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply (hZ_meas 0) MeasurableSet.univ]; simp⟩
  let P_pi : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ν
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k x ↦ x k
  have hZ_map : P.map (fun ω k ↦ Z k ω) = P_pi := by
    rw [hindep.map_fun_eq_infinitePi_map hZ_meas]
    exact congrArg Measure.infinitePi (funext fun k ↦ (hident k).map_eq)
  have hZ_meas_pi : Measurable (fun ω (k : ℕ) ↦ Z k ω) := Measurable.of_eval hZ_meas
  rw [show {ω | ∀ n : ℕ, 0 ≤ partialSumProcess Z n ω} =
      (fun ω k ↦ Z k ω) ⁻¹' {x : ℕ → ℝ | ∀ n : ℕ, 0 ≤ partialSumProcess X n x} from rfl,
    ← Measure.map_apply hZ_meas_pi measurableSet_forall_nonneg_partialSum_coord, hZ_map]
  have hν_int : Integrable id ν :=
    (integrable_map_measure aestronglyMeasurable_id (hZ_meas 0).aemeasurable).mpr hZ0_int
  have hν_mean : ∫ y, y ∂ν = ∫ ω, Z 0 ω ∂P :=
    integral_map (hZ_meas 0).aemeasurable aestronglyMeasurable_id
  -- Step 2: By SLLN, choose `K` so the tail walk stays above `-K` with probability `> 1 / 2`.
  let B : ℕ → Set (ℕ → ℝ) := fun K ↦ {x | ∀ n : ℕ, -(K : ℝ) ≤ partialSumProcess X n x}
  have hB_meas : ∀ K : ℕ, MeasurableSet (B K) := fun K ↦ by
    have heq : B K = ⋂ n : ℕ, {x : ℕ → ℝ | -(K : ℝ) ≤ partialSumProcess X n x} := by
      ext x; simp [B]
    rw [heq]
    refine MeasurableSet.iInter fun n ↦ measurableSet_le measurable_const ?_
    rw [partialSumProcess_def]
    exact Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k
  have hB_mono : Monotone B := fun K₁ K₂ hK x hx n ↦
    (neg_le_neg (Nat.cast_le.mpr hK)).trans (hx n)
  have hunion : P_pi (⋃ K : ℕ, B K) = 1 :=
    ae_exists_nat_neg_le_partialSumProcess_of_pos_mean hν_int (hν_mean ▸ hμ_pos)
  have hlim_B : Tendsto (fun K : ℕ ↦ P_pi (B K)) atTop (𝓝 1) :=
    hunion ▸ tendsto_measure_iUnion_atTop hB_mono
  obtain ⟨K, hK⟩ := ((tendsto_order.mp hlim_B).1 (1 / 2)
    (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top)).exists
  -- Step 3: Build a positive-probability prefix cylinder `(∀ j < m₀, x_j ≥ δ)` with `m₀ * δ ≥ K`.
  obtain ⟨δ, hδ_pos, hδ_meas⟩ := exists_pos_measure_Ici_of_integral_pos hν_int (hν_mean ▸ hμ_pos)
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge ((K : ℝ) / δ)
  have hm₀_bound : (K : ℝ) ≤ (m₀ : ℝ) * δ := (div_le_iff₀ hδ_pos).mp hm₀
  let φ₁ : (ℕ → ℝ) → (Fin m₀ → ℝ) := fun x j ↦ x j.val
  let φ₂ : (ℕ → ℝ) → (ℕ → ℝ) := fun x k ↦ x (m₀ + k)
  have hdisj : Disjoint (Set.range (Fin.val : Fin m₀ → ℕ)) (Set.range (fun k : ℕ ↦ m₀ + k)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨j, rfl⟩ ⟨k, hk⟩
    dsimp only at hk
    exact Nat.not_lt.mpr (Nat.le_add_right m₀ k) (hk ▸ j.isLt)
  have hpair := TauCeti.Probability.infinitePi_map_pair_comp (fun _ : ℕ ↦ ν)
    (add_right_injective m₀) hdisj
  have hmap_φ₁ : P_pi.map φ₁ = Measure.infinitePi fun _ : Fin m₀ ↦ ν :=
    Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective
  let A₁ : Set (Fin m₀ → ℝ) := Set.univ.pi fun _ ↦ Set.Ici δ
  have hA₁_meas : MeasurableSet A₁ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici
  have hφ_meas : Measurable (fun x : ℕ → ℝ ↦ (φ₁ x, φ₂ x)) :=
    (Measurable.of_eval fun j ↦ measurable_pi_apply j.val).prodMk
      (Measurable.of_eval fun k ↦ measurable_pi_apply (m₀ + k))
  -- Step 4: Conclude by independence of the prefix block `A₁` and shifted tail event `B K`.
  have hsub : (fun x : ℕ → ℝ ↦ (φ₁ x, φ₂ x)) ⁻¹' (A₁ ×ˢ B K) ⊆
      {x : ℕ → ℝ | ∀ n : ℕ, 0 ≤ partialSumProcess X n x} := by
    rintro x ⟨hx₁, hx₂⟩ n
    by_cases hn : n ≤ m₀
    · have hsum : (n : ℝ) * δ ≤ partialSumProcess X n x := by
        rw [partialSumProcess_def]
        simpa using
          Finset.sum_le_sum fun i hi ↦ hx₁ ⟨i, (Finset.mem_range.mp hi).trans_le hn⟩ trivial
      exact (mul_nonneg (Nat.cast_nonneg n) hδ_pos.le).trans hsum
    · push Not at hn
      have hsplit := partialSumProcess_shift_split x hn
      have hhead : (m₀ : ℝ) * δ ≤ partialSumProcess X m₀ x := by
        rw [partialSumProcess_def]
        simpa using Finset.sum_le_sum fun i hi ↦ hx₁ ⟨i, Finset.mem_range.mp hi⟩ trivial
      have htail : -(K : ℝ) ≤ partialSumProcess X (n - m₀) (φ₂ x) := hx₂ (n - m₀)
      linarith
  have hprod_pos : 0 < P_pi ((fun x : ℕ → ℝ ↦ (φ₁ x, φ₂ x)) ⁻¹' (A₁ ×ˢ B K)) := by
    rw [← Measure.map_apply hφ_meas (hA₁_meas.prod (hB_meas K)), hpair, hmap_φ₁,
      Measure.prod_prod, Measure.infinitePi_pi_univ (μ := fun _ : Fin m₀ ↦ ν)
        fun _ ↦ measurableSet_Ici,
      tprod_eq_prod (s := Finset.univ) fun i hi ↦ (hi (Finset.mem_univ i)).elim,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact ENNReal.mul_pos (ENNReal.pow_pos hδ_meas _).ne'
      ((ENNReal.half_pos (a := (1 : ℝ≥0∞)) one_ne_zero).trans hK).ne'
  exact hprod_pos.trans_le (measure_mono hsub)

end PositiveDriftPersistence

/-! ### First negative passage and Kullback–Leibler truncation -/

section FirstNegativePassage

/-- The first positive time `n ≥ 1` at which `partialSumProcess Z n ω < 0` in `WithTop ℕ`. -/
noncomputable def firstNegPassage {Ω : Type*} (Z : ℕ → Ω → ℝ) (ω : Ω) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ partialSumProcess Z n ω < 0})

/-- Definitional formula for `firstNegPassage`. -/
theorem firstNegPassage_def {Ω : Type*} (Z : ℕ → Ω → ℝ) (ω : Ω) :
    firstNegPassage Z ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ partialSumProcess Z n ω < 0}) := by
  rw [firstNegPassage]

/-- `firstNegPassage Z` coincides with
`fun ω ↦ Function.hittingAfter (partialSumProcess Z · ω) (Set.Iio 0) 1`. -/
theorem firstNegPassage_eq_hittingAfter {Ω : Type*} (Z : ℕ → Ω → ℝ) :
    firstNegPassage Z =
      fun ω ↦ Function.hittingAfter (partialSumProcess Z · ω) (Set.Iio 0) 1 := by
  ext ω
  classical
  rw [firstNegPassage_def, Function.hittingAfter_def]
  simp only [Set.mem_Iio]
  split_ifs with h
  · refine le_antisymm (natCast_eq_some _ ▸
      sInf_le (Set.mem_image_of_mem (Nat.cast : ℕ → WithTop ℕ) (Nat.sInf_mem h))) (le_sInf ?_)
    rintro _ ⟨k, hk, rfl⟩
    exact natCast_eq_some k ▸ WithTop.coe_le_coe.mpr (Nat.sInf_le hk)
  · have hemp : {n : ℕ | 1 ≤ n ∧ partialSumProcess Z n ω < 0} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun n hn ↦ h ⟨n, hn⟩
    simp [hemp]

/-- `firstNegPassage Z ω` is always at least `1`. -/
theorem one_le_firstNegPassage {Ω : Type*} (Z : ℕ → Ω → ℝ) (ω : Ω) :
    (1 : WithTop ℕ) ≤ firstNegPassage Z ω := by
  refine le_sInf ?_
  rintro _ ⟨k, ⟨hk1, _⟩, rfl⟩
  exact Nat.cast_le.mpr hk1

/-- `firstNegPassage Z ω ≤ n` iff some partial sum at time `1 ≤ k ≤ n` is strictly negative. -/
@[simp, grind =]
theorem firstNegPassage_le_iff {Ω : Type*} {Z : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω} :
    firstNegPassage Z ω ≤ (n : WithTop ℕ) ↔
      ∃ k ≤ n, 1 ≤ k ∧ partialSumProcess Z k ω < 0 := by
  rw [firstNegPassage_eq_hittingAfter, natCast_eq_some, Function.hittingAfter_le_iff]
  simp only [Set.mem_Iio]
  exact ⟨fun ⟨k, ⟨hk1, hkn⟩, hklt⟩ ↦ ⟨k, hkn, hk1, hklt⟩,
    fun ⟨k, hkn, hk1, hklt⟩ ↦ ⟨k, ⟨hk1, hkn⟩, hklt⟩⟩

/-- `firstNegPassage Z ω = ⊤` iff `0 ≤ partialSumProcess Z n ω` for all `n ≥ 1`. -/
@[simp, grind =]
theorem firstNegPassage_eq_top_iff {Ω : Type*} {Z : ℕ → Ω → ℝ} {ω : Ω} :
    firstNegPassage Z ω = ⊤ ↔ ∀ n, 1 ≤ n → 0 ≤ partialSumProcess Z n ω := by
  rw [firstNegPassage_eq_hittingAfter, Function.hittingAfter_eq_top_iff]
  simp

/-- `firstNegPassage Z` is an `ℱ`-stopping time whenever `Z n` is
`ℱ (n + 1)`-strongly measurable. -/
theorem isStoppingTime_firstNegPassage {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {Z : ℕ → Ω → ℝ}
    (hZ : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Z n)) :
    IsStoppingTime ℱ (firstNegPassage Z) :=
  firstNegPassage_eq_hittingAfter Z ▸
    (stronglyAdapted_partialSumProcess hZ).adapted.isStoppingTime_hittingAfter measurableSet_Iio

private lemma partialSumProcess_nonneg_of_lt_firstNegPassage {Ω : Type*} {Z : ℕ → Ω → ℝ}
    {k : ℕ} {ω : Ω} (hk : (k : WithTop ℕ) < firstNegPassage Z ω) :
    0 ≤ partialSumProcess Z k ω := by
  cases k with
  | zero => simp
  | succ m =>
    rw [firstNegPassage_eq_hittingAfter, natCast_eq_some] at hk
    exact not_lt.mp (Function.notMem_of_lt_hittingAfter (Nat.succ_pos m) hk)

private lemma firstNegPassage_mono_of_le {Ω : Type*} {Z₁ Z₂ : ℕ → Ω → ℝ} {ω : Ω}
    (h : ∀ k, Z₁ k ω ≤ Z₂ k ω) :
    firstNegPassage Z₁ ω ≤ firstNegPassage Z₂ ω := by
  refine sInf_le_sInf (Set.image_mono ?_)
  rintro n ⟨hn1, hn_lt⟩
  refine ⟨hn1, lt_of_le_of_lt ?_ hn_lt⟩
  exact Finset.sum_le_sum fun k _ ↦ h k

/-- **Finite expectation of the first negative-passage time**: if `(Z_k)` is i.i.d. and some
lower truncation `max (Z_0) (-M)` (`M > 0`) is integrable with strictly negative expectation, then
`∫⁻ ω, ENat.toENNReal (firstNegPassage Z ω) ∂P < ⊤`. -/
theorem lintegral_firstNegPassage_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ}
    (hZ_meas : ∀ k, Measurable (Z k)) (hindep : iIndepFun Z P)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    {M : ℝ} (hM_pos : 0 < M)
    (hZM_int : Integrable (fun ω ↦ max (Z 0 ω) (-M)) P)
    (hZM_neg : ∫ ω, max (Z 0 ω) (-M) ∂P < 0) :
    ∫⁻ ω, ENat.toENNReal (firstNegPassage Z ω) ∂P < ⊤ := by
  let ZM : ℕ → Ω → ℝ := fun k ω ↦ max (Z k ω) (-M)
  have hZM_meas : ∀ k, Measurable (ZM k) := fun k ↦ (hZ_meas k).max measurable_const
  have hZM_indep : iIndepFun ZM P :=
    hindep.comp (fun _ x ↦ max x (-M)) (fun _ ↦ measurable_id.max measurable_const)
  have hZM_ident : ∀ k, IdentDistrib (ZM k) (ZM 0) P P := fun k ↦
    (hident k).comp (measurable_id.max measurable_const)
  let ℱ := prefixFiltration ZM hZM_meas
  let τ := firstNegPassage ZM
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_firstNegPassage fun k ↦
    (measurable_prefixFiltration_succ ZM hZM_meas k).stronglyMeasurable
  let μM := ∫ ω, ZM 0 ω ∂P
  have hμM_neg : μM < 0 := hZM_neg
  have hneg_μM : 0 < -μM := neg_pos.mpr hμM_neg
  have hstep : ∀ N : ℕ,
      ∫⁻ ω, ENat.toENNReal (min (τ ω) (N : WithTop ℕ)) ∂P ≤ ENNReal.ofReal (M / (-μM)) := by
    intro N
    let τN : Ω → WithTop ℕ := fun ω ↦ min (τ ω) (N : WithTop ℕ)
    -- Step 1: Apply Wald's first identity to `τN = τ ∧ N`.
    have hwald := integral_stoppedValue_partialSumProcess_of_le
      (fun k ↦ (measurable_prefixFiltration_succ ZM hZM_meas k).stronglyMeasurable)
      (fun k ↦ (hZM_ident k).symm.integrable_snd hZM_int)
      (fun k ↦ by
        filter_upwards [condExp_comp_of_indep
          (fun j ↦ (measurable_prefixFiltration_succ ZM hZM_meas j).stronglyMeasurable)
          (hZM_indep.indep_prefixFiltration hZM_meas) id measurable_id k] with ω hω
        simpa [(hZM_ident k).integral_eq] using hω)
      (hτ.min_const N) (fun _ ↦ min_le_right _ _)
    change ∫ ω, stoppedValue (partialSumProcess ZM) τN ω ∂P =
      μM * (∫⁻ ω, ENat.toENNReal (τN ω) ∂P).toReal at hwald
    -- Step 2: Overshoot bound `-M ≤ S_{τN}(ZM)` since `ZM ≥ -M` and pre-passage sums are `≥ 0`.
    have hlow : ∀ ω : Ω, -M ≤ stoppedValue (partialSumProcess ZM) τN ω := by
      intro ω
      change -M ≤ partialSumProcess ZM (τN ω).untopA ω
      cases hk : (τN ω).untopA with
      | zero =>
        simp only [partialSumProcess_zero]
        linarith
      | succ m =>
        have hlt_τ : ((m + 1 : ℕ) : WithTop ℕ) ≤ τ ω := by
          have hle_τN : ((m + 1 : ℕ) : WithTop ℕ) ≤ τN ω := by
            have hne : τN ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
            lift τN ω to ℕ using hne with r hr
            exact WithTop.coe_le_coe.mpr hk.ge
          exact hle_τN.trans (min_le_left _ _)
        have hm_lt : (m : WithTop ℕ) < τ ω :=
          lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self m)) hlt_τ
        rw [partialSumProcess_succ]
        linarith [partialSumProcess_nonneg_of_lt_firstNegPassage hm_lt,
          le_max_right (Z m ω) (-M)]
    have hint_ge : -M ≤ ∫ ω, stoppedValue (partialSumProcess ZM) τN ω ∂P := by
      have h1 := integral_mono (integrable_const (-M))
        (integrable_stoppedValue ℕ (hτ.min_const N)
          (integrable_partialSumProcess (fun k ↦ (hZM_ident k).symm.integrable_snd hZM_int))
          (fun _ ↦ min_le_right _ _)) hlow
      simpa using h1
    have htoReal_le : (∫⁻ ω, ENat.toENNReal (τN ω) ∂P).toReal ≤ M / (-μM) := by
      rw [le_div_iff₀ hneg_μM]
      nlinarith
    have hfin_N : ∫⁻ ω, ENat.toENNReal (τN ω) ∂P ≠ ⊤ := by
      have hle_N : ∀ ω, ENat.toENNReal (τN ω) ≤ (N : ℝ≥0∞) := fun ω ↦
        (ENat.toENNReal_mono (min_le_right (τ ω) (N : WithTop ℕ))).trans_eq (ENat.toENNReal_coe N)
      exact ((lintegral_mono hle_N).trans (by simp)).trans_lt (ENNReal.natCast_lt_top N) |>.ne
    change ∫⁻ ω, ENat.toENNReal (τN ω) ∂P ≤ ENNReal.ofReal (M / (-μM))
    rw [← ENNReal.ofReal_toReal hfin_N]
    exact ENNReal.ofReal_le_ofReal htoReal_le
  -- Step 3: Pass to the limit `N → ∞` and compare `firstNegPassage Z ≤ firstNegPassage ZM`.
  have hτ_le : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≤ ENNReal.ofReal (M / (-μM)) :=
    le_of_tendsto' (hτ.tendsto_lintegral_min_toENNReal P) hstep
  have hmono_Z : ∫⁻ ω, ENat.toENNReal (firstNegPassage Z ω) ∂P ≤
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂P :=
    lintegral_mono fun ω ↦ ENat.toENNReal_mono
      (firstNegPassage_mono_of_le fun k ↦ le_max_left (Z k ω) (-M))
  exact (hmono_Z.trans hτ_le).trans_lt ENNReal.ofReal_lt_top

private lemma add_one_lt_exp_of_ne_zero {y : ℝ} (hy : y ≠ 0) : y + 1 < Real.exp y := by
  have hhalf : y / 2 + 1 ≤ Real.exp (y / 2) := Real.add_one_le_exp _
  have hexp_sq : Real.exp y = Real.exp (y / 2) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  by_cases hneg : y / 2 + 1 ≤ 0
  · linarith [Real.exp_pos y]
  · push Not at hneg
    have hsq_pos : 0 < (y / 2) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hy two_ne_zero)
    nlinarith [sq_nonneg (Real.exp (y / 2) - (y / 2 + 1))]

private lemma integrable_max_zero_and_neg_cut {α : Type*} [MeasurableSpace α]
    {F : Measure α} [IsFiniteMeasure F] {Z₀ : α → ℝ} (hZ₀_meas : Measurable Z₀)
    (hexp_int : Integrable (fun x ↦ Real.exp (Z₀ x)) F) :
    Integrable (fun x ↦ max (Z₀ x) 0) F ∧
      ∀ M : ℝ, 0 ≤ M → Integrable (fun x ↦ max (Z₀ x) (-M)) F := by
  have hpos_int : Integrable (fun x ↦ max (Z₀ x) 0) F := by
    refine hexp_int.mono' (hZ₀_meas.max measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    by_cases hx : Z₀ x ≤ 0
    · rw [max_eq_right hx]
      exact (Real.exp_pos _).le
    · push Not at hx
      rw [max_eq_left hx.le]
      linarith [Real.add_one_le_exp (Z₀ x)]
  refine ⟨hpos_int, fun M hM ↦ ?_⟩
  refine (hpos_int.add (integrable_const M)).mono'
    (hZ₀_meas.max measurable_const).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs]
  by_cases hx1 : Z₀ x ≤ -M
  · rw [max_eq_right hx1, abs_neg, abs_of_nonneg hM]
    linarith [le_max_right (Z₀ x) 0]
  · push Not at hx1
    rw [max_eq_left hx1.le]
    by_cases hx2 : Z₀ x ≤ 0
    · rw [abs_of_nonpos hx2]
      linarith [le_max_right (Z₀ x) 0]
    · push Not at hx2
      rw [abs_of_pos hx2, max_eq_left hx2.le]
      linarith

private lemma integral_llr_lt_zero_of_integrable {α : Type*} [MeasurableSpace α]
    {F Gbar : Measure α} [IsProbabilityMeasure F] [IsProbabilityMeasure Gbar]
    (hGF : Gbar ≪ F) (hkl : 0 < InformationTheory.klDiv Gbar F)
    (hexp_int : Integrable (fun x ↦ Real.exp (MeasureTheory.llr Gbar F x)) F)
    (hexp_integral : ∫ x, Real.exp (MeasureTheory.llr Gbar F x) ∂F = 1)
    (hZ₀_int : Integrable (MeasureTheory.llr Gbar F) F) :
    ∫ x, MeasureTheory.llr Gbar F x ∂F < 0 := by
  let Z₀ := MeasureTheory.llr Gbar F
  have hint_le_zero : ∫ x, Z₀ x ∂F ≤ 0 := by
    have h1 : ∫ x, Z₀ x ∂F ≤ ∫ x, (Real.exp (Z₀ x) - 1) ∂F :=
      integral_mono hZ₀_int (hexp_int.sub (integrable_const 1))
        fun x ↦ by linarith [Real.add_one_le_exp (Z₀ x)]
    rw [integral_sub hexp_int (integrable_const 1), hexp_integral] at h1
    simpa using h1
  have hint_ne_zero : ∫ x, Z₀ x ∂F ≠ 0 := by
    intro hzero
    have hdiff_nn : 0 ≤ᵐ[F] fun x ↦ (Real.exp (Z₀ x) - 1) - Z₀ x :=
      Eventually.of_forall fun x ↦ by
        dsimp only [Pi.zero_apply]
        linarith [Real.add_one_le_exp (Z₀ x)]
    have hdiff_int : ∫ x, ((Real.exp (Z₀ x) - 1) - Z₀ x) ∂F = 0 := by
      have h1 : ∫ x, ((Real.exp (Z₀ x) - 1) - Z₀ x) ∂F =
          (∫ x, (Real.exp (Z₀ x) - 1) ∂F) - ∫ x, Z₀ x ∂F :=
        integral_sub (hexp_int.sub (integrable_const 1)) hZ₀_int
      rw [h1, integral_sub hexp_int (integrable_const 1), hexp_integral, hzero]
      simp
    have hae_Z₀ : Z₀ =ᵐ[F] 0 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hdiff_nn
        ((hexp_int.sub (integrable_const 1)).sub hZ₀_int)).mp hdiff_int] with x hx
      simp only [Pi.zero_apply] at hx ⊢
      by_contra hne
      linarith [add_one_lt_exp_of_ne_zero hne]
    have hae_G : Z₀ =ᵐ[Gbar] 0 := hGF.ae_le hae_Z₀
    have hkl0 : InformationTheory.klDiv Gbar F = 0 := by
      rw [InformationTheory.klDiv_of_ac_of_integrable hGF
        ((integrable_zero _ _ Gbar).congr hae_G.symm),
        integral_congr_ae hae_G]
      simp
    exact hkl.ne' hkl0
  exact lt_of_le_of_ne hint_le_zero hint_ne_zero

private lemma tendsto_integral_max_neg_nat {α : Type*} [MeasurableSpace α]
    {F : Measure α} {Z₀ : α → ℝ} (hZ₀_meas : Measurable Z₀) (hZ₀_int : Integrable Z₀ F) :
    Tendsto (fun m : ℕ ↦ ∫ x, max (Z₀ x) (-(m : ℝ)) ∂F) atTop (𝓝 (∫ x, Z₀ x ∂F)) := by
  refine tendsto_integral_of_dominated_convergence (fun x ↦ |Z₀ x|)
    (fun m ↦ (hZ₀_meas.max measurable_const).aestronglyMeasurable) hZ₀_int.norm
    (fun m ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
  · rw [Real.norm_eq_abs]
    by_cases hle : -(m : ℝ) ≤ Z₀ x
    · rw [max_eq_left hle]
    · push Not at hle
      rw [max_eq_right hle.le, abs_neg, abs_of_nonneg (Nat.cast_nonneg m),
        abs_of_neg (hle.trans_le (neg_nonpos.mpr (Nat.cast_nonneg m)))]
      linarith
  · obtain ⟨N, hN⟩ := exists_nat_ge (-Z₀ x)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    have hle : -(m : ℝ) ≤ Z₀ x := by
      have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      linarith
    exact (max_eq_left hle).symm

private lemma exists_trunc_neg_of_not_integrable {α : Type*} [MeasurableSpace α]
    {F : Measure α} [IsFiniteMeasure F] {Z₀ : α → ℝ} (hZ₀_meas : Measurable Z₀)
    (hpos_int : Integrable (fun x ↦ max (Z₀ x) 0) F)
    (htrunc_int : ∀ M : ℝ, 0 ≤ M → Integrable (fun x ↦ max (Z₀ x) (-M)) F)
    (hZ₀_int : ¬ Integrable Z₀ F) :
    ∃ M : ℝ, 0 < M ∧ Integrable (fun x ↦ max (Z₀ x) (-M)) F ∧
      ∫ x, max (Z₀ x) (-M) ∂F < 0 := by
  have hneg_not_int : ¬ Integrable (fun x ↦ max (-Z₀ x) 0) F := by
    intro hneg_int
    have heq : Z₀ = fun x ↦ max (Z₀ x) 0 - max (-Z₀ x) 0 := by
      ext x
      by_cases hx : 0 ≤ Z₀ x
      · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
      · push Not at hx
        simp [max_eq_right hx.le, max_eq_left (neg_nonneg.mpr hx.le)]
    exact hZ₀_int (heq ▸ hpos_int.sub hneg_int)
  let g : ℕ → α → ℝ := fun m x ↦ min (max (-Z₀ x) 0) (m : ℝ)
  have hg_int : ∀ m : ℕ, Integrable (g m) F := fun m ↦
    Integrable.of_bound
      ((hZ₀_meas.neg.max measurable_const).min measurable_const).aestronglyMeasurable
      (m : ℝ) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (le_min (le_max_right _ _) (Nat.cast_nonneg m))]
        exact min_le_right _ _)
  have hg_lint_top : ⨆ m : ℕ, ∫⁻ x, ENNReal.ofReal (g m x) ∂F = ⊤ := by
    have hsup_lint : ⨆ m : ℕ, ∫⁻ x, ENNReal.ofReal (g m x) ∂F =
        ∫⁻ x, ⨆ m : ℕ, ENNReal.ofReal (g m x) ∂F :=
      (lintegral_iSup
        (fun m ↦ ((hZ₀_meas.neg.max measurable_const).min measurable_const).ennreal_ofReal)
        (fun _ _ hm _ ↦
          ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hm)))).symm
    rw [hsup_lint]
    have hsup_eq : (fun x ↦ ⨆ m : ℕ, ENNReal.ofReal (g m x)) =
        fun x ↦ ENNReal.ofReal (max (-Z₀ x) 0) := by
      ext x
      refine le_antisymm (iSup_le fun m ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
      obtain ⟨m, hm⟩ := exists_nat_ge (max (-Z₀ x) 0)
      exact le_iSup_of_le m (by simp [g, min_eq_left hm])
    rw [hsup_eq]
    by_contra hne_top
    have h_int := integrable_toReal_of_lintegral_ne_top
      (hZ₀_meas.neg.max measurable_const).ennreal_ofReal.aemeasurable hne_top
    have heq_fn : (fun x ↦ (ENNReal.ofReal (max (-Z₀ x) 0)).toReal) =
        fun x ↦ max (-Z₀ x) 0 := by
      ext x; exact ENNReal.toReal_ofReal (le_max_right _ _)
    exact hneg_not_int (heq_fn ▸ h_int)
  have hlim_g : Tendsto (fun m : ℕ ↦ ∫ x, g m x ∂F) atTop atTop := by
    rw [tendsto_atTop]
    intro B
    obtain ⟨N, hN⟩ := exists_nat_ge (max B 1)
    have hlt : ENNReal.ofReal (N : ℝ) < ⨆ m : ℕ, ∫⁻ x, ENNReal.ofReal (g m x) ∂F := by
      rw [hg_lint_top]; exact ENNReal.ofReal_lt_top
    obtain ⟨m₀, hm₀⟩ := lt_iSup_iff.mp hlt
    filter_upwards [eventually_ge_atTop m₀] with m hm
    have hmono_int : ∫⁻ x, ENNReal.ofReal (g m₀ x) ∂F ≤ ∫⁻ x, ENNReal.ofReal (g m x) ∂F :=
      lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hm))
    rw [← ofReal_integral_eq_lintegral_ofReal (hg_int m)
      (Eventually.of_forall fun _ ↦ le_min (le_max_right _ _) (Nat.cast_nonneg m))] at hmono_int
    have hN_le : (N : ℝ) ≤ ∫ x, g m x ∂F :=
      (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦
        le_min (le_max_right _ _) (Nat.cast_nonneg m))).mp (hm₀.le.trans hmono_int)
    exact (le_max_left B 1).trans (hN.trans hN_le)
  obtain ⟨m, hm⟩ := (tendsto_atTop.mp hlim_g ((∫ x, max (Z₀ x) 0 ∂F) + 1)).exists
  let M : ℝ := (m : ℝ) + 1
  refine ⟨M, by positivity, htrunc_int M (by positivity), ?_⟩
  have hdecomp : (fun x ↦ max (Z₀ x) (-(m : ℝ))) = fun x ↦ max (Z₀ x) 0 - g m x := by
    ext x
    dsimp [g]
    by_cases hx1 : Z₀ x ≤ -(m : ℝ)
    · have hx0 : Z₀ x ≤ 0 := hx1.trans (neg_nonpos.mpr (Nat.cast_nonneg m))
      have hxm : (m : ℝ) ≤ -Z₀ x := by linarith
      rw [max_eq_right hx1, max_eq_right hx0, max_eq_left (neg_nonneg.mpr hx0), min_eq_right hxm]
      ring
    · push Not at hx1
      rw [max_eq_left hx1.le]
      by_cases hx0 : Z₀ x ≤ 0
      · have hxm : -Z₀ x ≤ (m : ℝ) := by linarith
        rw [max_eq_right hx0, max_eq_left (neg_nonneg.mpr hx0), min_eq_left hxm]
        ring
      · push Not at hx0
        rw [max_eq_left hx0.le, max_eq_right (neg_nonpos.mpr hx0.le),
          min_eq_left (Nat.cast_nonneg m)]
        ring
  have hint_m : ∫ x, max (Z₀ x) (-(m : ℝ)) ∂F < 0 := by
    rw [hdecomp, integral_sub hpos_int (hg_int m)]
    linarith
  refine (integral_mono (htrunc_int M (by positivity))
    (htrunc_int (m : ℝ) (Nat.cast_nonneg m)) fun x ↦ ?_).trans_lt hint_m
  exact max_le_max_left (Z₀ x) (by linarith : -((m : ℝ) + 1) ≤ -(m : ℝ))

/-- **Negative lower-truncated log-likelihood expectation from positive KL divergence**:
whenever mutually absolutely continuous probability measures `F` and `Gbar` satisfy
`0 < InformationTheory.klDiv Gbar F`, the log-likelihood ratio `Z₀ = MeasureTheory.llr Gbar F`
takes strictly negative values with positive `F`-measure and admits `M > 0` such that
`max (Z₀ ·) (-M)` is `F`-integrable with strictly negative `F`-integral. -/
theorem exists_trunc_neg_of_klDiv_pos {α : Type*} [MeasurableSpace α]
    {F Gbar : Measure α} [IsProbabilityMeasure F] [IsProbabilityMeasure Gbar]
    (hFG : F ≪ Gbar) (hGF : Gbar ≪ F) (hkl : 0 < InformationTheory.klDiv Gbar F) :
    0 < F {x | MeasureTheory.llr Gbar F x < 0} ∧
      ∃ M : ℝ, 0 < M ∧
        Integrable (fun x ↦ max (MeasureTheory.llr Gbar F x) (-M)) F ∧
        ∫ x, max (MeasureTheory.llr Gbar F x) (-M) ∂F < 0 := by
  let Z₀ := MeasureTheory.llr Gbar F
  have hZ₀_meas : Measurable Z₀ := MeasureTheory.measurable_llr Gbar F
  have hexp_ae : (fun x ↦ Real.exp (Z₀ x)) =ᵐ[F] fun x ↦ (Gbar.rnDeriv F x).toReal :=
    MeasureTheory.exp_llr_of_ac' Gbar F hFG
  have hexp_int : Integrable (fun x ↦ Real.exp (Z₀ x)) F :=
    (Measure.integrable_toReal_rnDeriv).congr hexp_ae.symm
  have hexp_integral : ∫ x, Real.exp (Z₀ x) ∂F = 1 := by
    rw [integral_congr_ae hexp_ae, Measure.integral_toReal_rnDeriv hGF]
    simp
  -- Step 1: Every lower truncation `max (Z₀ ·) (-M)` (`M ≥ 0`) is `F`-integrable.
  obtain ⟨hpos_int, htrunc_int⟩ := integrable_max_zero_and_neg_cut hZ₀_meas hexp_int
  -- Step 2: Find `M > 0` with negative truncated integral, splitting on `Integrable Z₀ F`.
  have hex_trunc : ∃ M : ℝ, 0 < M ∧
      Integrable (fun x ↦ max (Z₀ x) (-M)) F ∧ ∫ x, max (Z₀ x) (-M) ∂F < 0 := by
    by_cases hZ₀_int : Integrable Z₀ F
    · have hint_neg : ∫ x, Z₀ x ∂F < 0 :=
        integral_llr_lt_zero_of_integrable hGF hkl hexp_int hexp_integral hZ₀_int
      have hlim := tendsto_integral_max_neg_nat hZ₀_meas hZ₀_int
      obtain ⟨m, hm⟩ := ((tendsto_order.mp hlim).2 0 hint_neg).exists
      refine ⟨(m : ℝ) + 1, by positivity, htrunc_int _ (by positivity), ?_⟩
      refine (integral_mono (htrunc_int _ (by positivity))
        (htrunc_int (m : ℝ) (Nat.cast_nonneg m)) fun x ↦ ?_).trans_lt hm
      exact max_le_max_left (Z₀ x) (by linarith : -((m : ℝ) + 1) ≤ -(m : ℝ))
    · exact exists_trunc_neg_of_not_integrable hZ₀_meas hpos_int htrunc_int hZ₀_int
  -- Step 3: Deduce `0 < F {x | Z₀ x < 0}` from negative truncated expectation.
  refine ⟨?_, hex_trunc⟩
  obtain ⟨M, _, _, hM_neg⟩ := hex_trunc
  by_contra! hzero
  have hnull : F {x | Z₀ x < 0} = 0 := nonpos_iff_eq_zero.mp hzero
  have hae_nn : ∀ᵐ x ∂F, 0 ≤ max (Z₀ x) (-M) := by
    have hae : ∀ᵐ x ∂F, 0 ≤ Z₀ x := by
      rw [ae_iff]; simpa only [not_le] using hnull
    filter_upwards [hae] with x hx using hx.trans (le_max_left _ _)
  have hint_nn : 0 ≤ ∫ x, max (Z₀ x) (-M) ∂F := integral_nonneg_of_ae hae_nn
  linarith

end FirstNegativePassage

/-! ### Nontrivial Bernoulli witness for positive-drift persistence -/

section Witness

private noncomputable def bernoulliBool (p q : ℝ≥0) : Measure Bool :=
  (p : ℝ≥0∞) • Measure.dirac true + (q : ℝ≥0∞) • Measure.dirac false

/-- **Nontrivial infinite-horizon Bernoulli persistence witness** on `Ω = ℕ → Bool`: under
i.i.d. Bernoulli `(3/4)` increments `Z_k(ω) = ± Real.log 3`, the mean drift is `Real.log 3 / 2 > 0`
and the all-time nonnegativity probability lies strictly in `(0, 1)`. -/
theorem exists_nontrivial_positive_drift_persistence :
    Nontrivial (ℕ → Bool) ∧ ∃ (P : Measure (ℕ → Bool)) (Z : ℕ → (ℕ → Bool) → ℝ),
      IsProbabilityMeasure P ∧ (∀ k, Measurable (Z k)) ∧ iIndepFun Z P ∧
      (∀ k, IdentDistrib (Z k) (Z 0) P P) ∧ Integrable (Z 0) P ∧
      0 < ∫ ω, Z 0 ω ∂P ∧
      0 < P {ω | ∀ n : ℕ, 0 ≤ partialSumProcess Z n ω} ∧
      P {ω | ∀ n : ℕ, 0 ≤ partialSumProcess Z n ω} < 1 := by
  let ν := bernoulliBool (3 / 4) (1 / 4)
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    dsimp only [ν, bernoulliBool]
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, ← ENNReal.coe_add]
    norm_num⟩
  let P : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ ν
  let gZ (b : Bool) : ℝ := if b then Real.log 3 else -Real.log 3
  let Z (k : ℕ) (ω : ℕ → Bool) : ℝ := gZ (ω k)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦
    (measurable_of_countable gZ).comp (measurable_pi_apply k)
  have hZ_indep : iIndepFun Z P :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ν)).comp
      (fun _ ↦ gZ) (fun _ ↦ measurable_of_countable gZ)
  have hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) P P := fun k ↦
    (Measure.identDistrib_eval_infinitePi ν k 0).comp (measurable_of_countable gZ)
  have hZ0_int : Integrable (Z 0) P :=
    Integrable.of_bound (hZ_meas 0).aestronglyMeasurable (Real.log 3)
      (Eventually.of_forall fun ω ↦ by
        cases h : ω 0 <;> simp [Z, gZ, h, abs_of_pos hlog3_pos])
  have hZ0_mean : ∫ ω, Z 0 ω ∂P = Real.log 3 / 2 := by
    have heval : P.map (fun ω : ℕ → Bool ↦ ω 0) = ν :=
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ ν) 0
    calc ∫ ω, Z 0 ω ∂P = ∫ b, gZ b ∂(P.map (fun ω : ℕ → Bool ↦ ω 0)) :=
          (integral_map (μ := P) (φ := fun ω : ℕ → Bool ↦ ω 0) (f := gZ)
            (measurable_pi_apply 0).aemeasurable
            (measurable_of_countable gZ).aestronglyMeasurable).symm
      _ = ∫ b, gZ b ∂ν := by rw [heval]
      _ = Real.log 3 / 2 := by
          dsimp only [ν, bernoulliBool]
          rw [integral_add_measure
            (Integrable.of_finite.smul_measure ENNReal.coe_ne_top)
            (Integrable.of_finite.smul_measure ENNReal.coe_ne_top),
            integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
          simp [gZ]
          ring
  have hμ_pos : 0 < ∫ ω, Z 0 ω ∂P := hZ0_mean ▸ half_pos hlog3_pos
  have hlt_one : P {ω | ∀ n : ℕ, 0 ≤ partialSumProcess Z n ω} < 1 := by
    have hsub : {ω : ℕ → Bool | ∀ n : ℕ, 0 ≤ partialSumProcess Z n ω} ⊆
        {ω : ℕ → Bool | ω 0 = false}ᶜ := by
      intro ω hω h0
      have h0' : ω 0 = false := h0
      have h1 := hω 1
      simp only [partialSumProcess_one, Z, gZ, h0', Bool.false_eq_true, ↓reduceIte] at h1
      linarith
    have hfalse : P {ω : ℕ → Bool | ω 0 = false} = 1 / 4 := by
      have heval : P.map (fun ω : ℕ → Bool ↦ ω 0) = ν :=
        Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ ν) 0
      rw [show {ω : ℕ → Bool | ω 0 = false} = (fun ω : ℕ → Bool ↦ ω 0) ⁻¹' {false} from rfl,
        ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton false), heval]
      dsimp only [ν, bernoulliBool]
      simp
    have hmeas0 : MeasurableSet {ω : ℕ → Bool | ω 0 = false} :=
      measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
    have h14 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
      rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    calc P {ω | ∀ n : ℕ, 0 ≤ partialSumProcess Z n ω}
        ≤ P ({ω : ℕ → Bool | ω 0 = false}ᶜ) := measure_mono hsub
      _ = 1 - P {ω : ℕ → Bool | ω 0 = false} := prob_compl_eq_one_sub hmeas0
      _ = ENNReal.ofReal (3 / 4) := by
          rw [hfalse, h14, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
          norm_num
      _ < ENNReal.ofReal 1 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
      _ = 1 := ENNReal.ofReal_one
  exact ⟨⟨⟨fun _ ↦ true, fun _ ↦ false, fun h ↦ by simpa using congrFun h 0⟩⟩,
    P, Z, inferInstance, hZ_meas, hZ_indep, hZ_ident, hZ0_int, hμ_pos,
    pos_measure_forall_nonneg_partialSumProcess hZ_meas hZ_indep hZ_ident hZ0_int hμ_pos,
    hlt_one⟩

end Witness

end ProbabilityTheory
