module

public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import PaperLib.Probability.CentralLimitTheorem.MDependentProcess
public import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Stationary $m$-Dependent Central Limit Theorem

This module proves the stationary $m$-dependent central limit theorem (Brockwell and Davis,
*Time Series: Theory and Methods*, Theorem 6.4.2) on top of the discrete-time $m$-dependence and
two-sided strict stationarity infrastructure in
`PaperLib.Probability.CentralLimitTheorem.MDependentProcess`:

1. **Bounded stationary $m$-dependent CLT**:
   - Big-block / small-block decomposition with block lengths $b_N = \lfloor N^{1/4} \rfloor$ and
     period $b_N + m$, applying `ProbabilityTheory.IsLindebergArray.tendstoInDistribution_sum` to
     separated block sums and Chebyshev/variance decay to small-block and remainder terms.
2. **General $L^2(\mu)$ stationary $m$-dependent CLT**:
   - Symmetric truncation $X_t^{(K)} = \tau_K(X_t) - \mathbb{E}[\tau_K(X_0)]$, uniform-in-$N$
     characteristic-function $L^2$ tail control via the stationary $m$-dependent variance bound,
     and Lévy continuity (`ProbabilityMeasure.tendsto_of_tendsto_charFun`).
3. **Non-vacuity and sharpness witnesses**:
   - Positive witness: the first-order moving-average Rademacher process `maOneCoordProcess` on
     `ℤ → Bool` converges in distribution to `gaussianReal 0 4`.
   - Sharpness witness: a strictly stationary centered unit-variance Rademacher process on `Bool`
     that fails $m$-dependence for every $m \in \mathbb{N}$ and has no Gaussian weak limit.

## Main declarations

* `ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_Icc_of_isMDependentProcess_of_bound`,
  `ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_Icc_of_isMDependentProcess`.
* `ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_Icc_maOneCoordProcess`,
  `ProbabilityTheory.exists_nontrivial_mDependentCLT_witness`,
  `ProbabilityTheory.exists_nontrivial_isIntStationary_nonGaussian_without_mDependence`.

## References

* Colin Gallagher, Rebecca Killick, Robert Lund, Xueheng Shi, *Autocovariance Estimation in the
  Presence of Changepoints*, arXiv:2102.10669 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (a : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x t hx ih =>
    have heq : (fun n ↦ ∑ i ∈ insert x t, f i n) = fun n ↦ f x n + ∑ i ∈ t, f i n := by
      ext n; exact Finset.sum_insert hx
    rw [heq, Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Stationary $m$-Dependent Central Limit Theorem -/

section StationaryMDependentCLT

private lemma sum_Icc_partition_blocks (f : ℤ → ℝ) (m b k N : ℕ) (hk : k * (b + m) ≤ N) :
    ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), f t =
      (∑ j ∈ Finset.range k,
        ∑ t ∈ Finset.Icc (1 + (j : ℤ) * ((b + m : ℕ) : ℤ))
          (1 + (j : ℤ) * ((b + m : ℕ) : ℤ) + (b : ℤ) - 1), f t) +
      ((∑ j ∈ Finset.range k,
        ∑ t ∈ Finset.Icc (1 + (j : ℤ) * ((b + m : ℕ) : ℤ) + (b : ℤ))
          (1 + (j : ℤ) * ((b + m : ℕ) : ℤ) + (b : ℤ) + (m : ℤ) - 1), f t) +
       ∑ t ∈ Finset.Icc (1 + (k : ℤ) * ((b + m : ℕ) : ℤ)) (N : ℤ), f t) := by
  have hperiod : ∀ j : ℕ,
      (∑ t ∈ Finset.Icc (1 + (j : ℤ) * ((b + m : ℕ) : ℤ))
          (1 + (j : ℤ) * ((b + m : ℕ) : ℤ) + (b : ℤ) - 1), f t) +
      (∑ t ∈ Finset.Icc (1 + (j : ℤ) * ((b + m : ℕ) : ℤ) + (b : ℤ))
          (1 + (j : ℤ) * ((b + m : ℕ) : ℤ) + (b : ℤ) + (m : ℤ) - 1), f t) =
      ∑ t ∈ Finset.Icc (1 + (j : ℤ) * ((b + m : ℕ) : ℤ))
          (1 + ((j + 1 : ℕ) : ℤ) * ((b + m : ℕ) : ℤ) - 1), f t := by
    intro j
    rw [← Finset.sum_union]
    · congr 1; ext t
      simp only [Finset.mem_union, Finset.mem_Icc, Nat.cast_add, Nat.cast_one]
      have : ((j : ℤ) + 1) * ((b : ℤ) + (m : ℤ)) =
          (j : ℤ) * ((b : ℤ) + (m : ℤ)) + (b : ℤ) + (m : ℤ) := by ring
      rw [this]; omega
    · rw [Finset.disjoint_left]; intro t ht1 ht2
      simp only [Finset.mem_Icc] at ht1 ht2; omega
  have hprefix : ∀ r : ℕ,
      (∑ j ∈ Finset.range r,
        ∑ t ∈ Finset.Icc (1 + (j : ℤ) * ((b + m : ℕ) : ℤ))
          (1 + ((j + 1 : ℕ) : ℤ) * ((b + m : ℕ) : ℤ) - 1), f t) =
      ∑ t ∈ Finset.Icc (1 : ℤ) ((r : ℤ) * ((b + m : ℕ) : ℤ)), f t := by
    intro r
    induction r with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul]
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    | succ r ihr =>
      rw [Finset.sum_range_succ, ihr, ← Finset.sum_union]
      · congr 1; ext t
        simp only [Finset.mem_union, Finset.mem_Icc]
        push_cast
        have hr : (0 : ℤ) ≤ (r : ℤ) * ((b : ℤ) + (m : ℤ)) := by positivity
        have : ((r : ℤ) + 1) * ((b : ℤ) + (m : ℤ)) =
            (r : ℤ) * ((b : ℤ) + (m : ℤ)) + ((b : ℤ) + (m : ℤ)) := by ring
        rw [this]; omega
      · rw [Finset.disjoint_left]; intro t ht1 ht2
        simp only [Finset.mem_Icc] at ht1 ht2
        push_cast at ht1 ht2
        omega
  have hcomb :
      (∑ j ∈ Finset.range k,
        ∑ t ∈ Finset.Icc (1 + (j : ℤ) * ((b + m : ℕ) : ℤ))
          (1 + (j : ℤ) * ((b + m : ℕ) : ℤ) + (b : ℤ) - 1), f t) +
      (∑ j ∈ Finset.range k,
        ∑ t ∈ Finset.Icc (1 + (j : ℤ) * ((b + m : ℕ) : ℤ) + (b : ℤ))
          (1 + (j : ℤ) * ((b + m : ℕ) : ℤ) + (b : ℤ) + (m : ℤ) - 1), f t) =
      ∑ t ∈ Finset.Icc (1 : ℤ) ((k : ℤ) * ((b + m : ℕ) : ℤ)), f t := by
    rw [← Finset.sum_add_distrib]; simp_rw [hperiod]; exact hprefix k
  rw [← add_assoc, hcomb, ← Finset.sum_union]
  · congr 1; ext t
    simp only [Finset.mem_union, Finset.mem_Icc]
    have hk' : (k : ℤ) * ((b + m : ℕ) : ℤ) ≤ (N : ℤ) := by exact_mod_cast hk
    omega
  · rw [Finset.disjoint_left]; intro t ht1 ht2
    simp only [Finset.mem_Icc] at ht1 ht2; omega

private lemma measureReal_abs_ge_le_inv_sq_mul_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → ℝ} (hW : MemLp W 2 μ) {ε : ℝ}
    (hε : 0 < ε) :
    μ.real {ω | ε ≤ |W ω|} ≤ (ε ^ 2)⁻¹ * ∫ ω, W ω ^ 2 ∂μ := by
  let W' : Ω → ℝ := hW.aestronglyMeasurable.mk W
  have hW'_meas : Measurable W' := hW.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let s : Set Ω := {ω | ε ≤ |W' ω|}
  have hs : MeasurableSet s := measurableSet_Ici.preimage (continuous_abs.measurable.comp hW'_meas)
  have h_ae : {ω | ε ≤ |W ω|} =ᵐ[μ] s := by
    filter_upwards [hW.aestronglyMeasurable.ae_eq_mk] with ω hω
    simp only [s, W', Set.mem_ofPred_eq, hω]
  have h1 : ∫ ω, s.indicator (fun _ ↦ ε ^ 2) ω ∂μ ≤ ∫ ω, W ω ^ 2 ∂μ := by
    refine integral_mono_ae ((integrable_const (ε ^ 2)).indicator hs) hW.integrable_sq ?_
    filter_upwards [hW.aestronglyMeasurable.ae_eq_mk] with ω hω
    by_cases hω' : ε ≤ |W' ω|
    · rw [Set.indicator_of_mem hω']
      have hω'' : ε ≤ |W ω| := by dsimp only [W'] at hω'; rwa [hω]
      exact (sq_le_sq.mpr (by rwa [abs_of_pos hε, abs_abs])).trans_eq (sq_abs (W ω))
    · rw [Set.indicator_of_notMem hω']; exact sq_nonneg (W ω)
  rw [integral_indicator_const (ε ^ 2) hs, smul_eq_mul, mul_comm, ← measureReal_congr h_ae] at h1
  exact (le_inv_mul_iff₀ (sq_pos_of_pos hε)).mpr h1

private lemma abs_covariance_le_sqrt_variance {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A B : Ω → ℝ}
    (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) :
    |cov[A, B; μ]| ≤ √Var[A; μ] * √Var[B; μ] := by
  let a : ℝ := √Var[A; μ]
  let b : ℝ := √Var[B; μ]
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = Var[A; μ] := Real.sq_sqrt (variance_nonneg A μ)
  have hb2 : b ^ 2 = Var[B; μ] := Real.sq_sqrt (variance_nonneg B μ)
  have hA0 : MemLp (fun ω ↦ A ω - μ[A]) 2 μ := hA.sub (memLp_const _)
  have hB0 : MemLp (fun ω ↦ B ω - μ[B]) 2 μ := hB.sub (memLp_const _)
  have h_quad : ∀ t : ℝ, 0 ≤ t ^ 2 * a ^ 2 + 2 * t * cov[A, B; μ] + b ^ 2 := by
    intro t
    have hnonneg : 0 ≤ ∫ ω, (t * (A ω - μ[A]) + (B ω - μ[B])) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have h1 : Integrable (fun ω ↦ t ^ 2 * (A ω - μ[A]) ^ 2) μ := hA0.integrable_sq.const_mul _
    have h2 : Integrable (fun ω ↦ 2 * t * ((A ω - μ[A]) * (B ω - μ[B]))) μ :=
      (hA0.integrable_mul hB0).const_mul _
    have h12 : Integrable (fun ω ↦ t ^ 2 * (A ω - μ[A]) ^ 2 +
        2 * t * ((A ω - μ[A]) * (B ω - μ[B]))) μ := h1.add h2
    have h3 : Integrable (fun ω ↦ (B ω - μ[B]) ^ 2) μ := hB0.integrable_sq
    have hint_eq : ∫ ω, (t * (A ω - μ[A]) + (B ω - μ[B])) ^ 2 ∂μ =
        t ^ 2 * a ^ 2 + 2 * t * cov[A, B; μ] + b ^ 2 := by
      calc ∫ ω, (t * (A ω - μ[A]) + (B ω - μ[B])) ^ 2 ∂μ
          = ∫ ω, ((t ^ 2 * (A ω - μ[A]) ^ 2 + 2 * t * ((A ω - μ[A]) * (B ω - μ[B]))) +
              (B ω - μ[B]) ^ 2) ∂μ :=
            integral_congr_ae (.of_forall fun ω ↦ by ring)
        _ = (∫ ω, t ^ 2 * (A ω - μ[A]) ^ 2 ∂μ) +
              (∫ ω, 2 * t * ((A ω - μ[A]) * (B ω - μ[B])) ∂μ) +
              (∫ ω, (B ω - μ[B]) ^ 2 ∂μ) := by
            rw [integral_add h12 h3, integral_add h1 h2]
        _ = t ^ 2 * a ^ 2 + 2 * t * cov[A, B; μ] + b ^ 2 := by
            rw [integral_const_mul, integral_const_mul,
              show ∫ ω, (A ω - μ[A]) ^ 2 ∂μ = a ^ 2 by
                rw [ha2, variance_eq_integral hA.aemeasurable],
              show ∫ ω, (A ω - μ[A]) * (B ω - μ[B]) ∂μ = cov[A, B; μ] from rfl,
              show ∫ ω, (B ω - μ[B]) ^ 2 ∂μ = b ^ 2 by
                rw [hb2, variance_eq_integral hB.aemeasurable]]
    rwa [hint_eq] at hnonneg
  rcases eq_or_lt_of_le ha with ha0 | ha_pos
  · have hA_ae : A =ᵐ[μ] fun _ ↦ μ[A] :=
      ae_eq_integral_of_variance_eq_zero hA (by rw [← ha2, ← ha0, sq, zero_mul])
    have hcov0 : cov[A, B; μ] = 0 := by
      rw [covariance]; refine integral_eq_zero_of_ae ?_
      filter_upwards [hA_ae] with ω hω; simp [hω]
    rw [hcov0, abs_zero]; exact mul_nonneg ha hb
  · have hpos := h_quad (-cov[A, B; μ] / a ^ 2)
    have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha_pos
    have hsimp : (-cov[A, B; μ] / a ^ 2) ^ 2 * a ^ 2 +
        2 * (-cov[A, B; μ] / a ^ 2) * cov[A, B; μ] + b ^ 2 =
        b ^ 2 - (cov[A, B; μ]) ^ 2 / a ^ 2 := by field_simp [ha2_pos.ne']; ring
    rw [hsimp, sub_nonneg, div_le_iff₀ ha2_pos] at hpos
    have h1 := sq_le_sq.mp (show |cov[A, B; μ]| ^ 2 ≤ (a * b) ^ 2 by rw [sq_abs, mul_pow]; linarith)
    rwa [abs_of_nonneg (abs_nonneg _), abs_of_nonneg (mul_nonneg ha hb)] at h1

private lemma memLp_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x t hx ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert x t, f i ω) = fun ω ↦ f x ω + ∑ i ∈ t, f i ω := by
      ext ω; exact Finset.sum_insert hx
    rw [heq]
    exact (hf x (Finset.mem_insert_self x t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x t hx ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert x t, f i ω) = fun ω ↦ f x ω + ∑ i ∈ t, f i ω := by
      ext ω; exact Finset.sum_insert hx
    rw [heq]
    exact (hf x (Finset.mem_insert_self x t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ)
    (h0 : ∀ i ∈ s, ∫ ω, f i ω ∂μ = 0) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x t hx ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert x t, f i ω) = fun ω ↦ f x ω + ∑ i ∈ t, f i ω := by
      ext ω; exact Finset.sum_insert hx
    rw [heq, integral_add (hf x (Finset.mem_insert_self x t))
      (integrable_finset_sum_fun t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      h0 x (Finset.mem_insert_self x t),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)), add_zero]

private def blockLen (N : ℕ) : ℕ := Nat.sqrt (Nat.sqrt N)

private lemma blockLen_pow4_le (N : ℕ) : (blockLen N) ^ 4 ≤ N := by
  have h1 : (blockLen N) ^ 2 ≤ Nat.sqrt N := by
    simpa only [blockLen, sq] using Nat.sqrt_le (Nat.sqrt N)
  calc (blockLen N) ^ 4 = ((blockLen N) ^ 2) ^ 2 := by ring
    _ ≤ (Nat.sqrt N) ^ 2 := Nat.pow_le_pow_left h1 2
    _ ≤ N := by simpa only [sq] using Nat.sqrt_le N

private lemma tendsto_blockLen_atTop : Tendsto blockLen atTop atTop :=
  tendsto_atTop_atTop.mpr fun M ↦ ⟨(M * M) * (M * M), fun _ hN ↦
    Nat.le_sqrt.mpr (Nat.le_sqrt.mpr hN)⟩

private lemma tendsto_blockLen_div_sqrt :
    Tendsto (fun N : ℕ ↦ (blockLen N : ℝ) / Real.sqrt N) atTop (𝓝 0) := by
  have hsq : Tendsto (fun N : ℕ ↦ ((blockLen N : ℝ) / Real.sqrt N) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun N ↦ ?_)
      (tendsto_one_div_atTop_nhds_zero_nat.comp
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_blockLen_atTop))
    rcases eq_or_ne (blockLen N) 0 with hb0 | hb_ne
    · simp [hb0]
    · have hN_ge : ((blockLen N : ℝ) ^ 4) ≤ (N : ℝ) := by exact_mod_cast blockLen_pow4_le N
      have hb_pos' : (0 : ℝ) < (blockLen N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb_ne)
      have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
      dsimp only [Function.comp_apply]
      rw [div_pow, Real.sq_sqrt hN_pos.le, div_le_div_iff₀ hN_pos (by positivity), one_mul]
      push_cast
      nlinarith [sq_nonneg (blockLen N : ℝ)]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) (by simpa using Filter.Tendsto.sqrt hsq)
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]

private lemma tendsto_blockLen_add_div_self (m : ℕ) :
    Tendsto (fun N : ℕ ↦ ((blockLen N + m : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have hcub : Tendsto (fun N : ℕ ↦ ((blockLen N : ℝ) ^ 3)⁻¹) atTop (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat.comp
      ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_blockLen_atTop)).congr fun N ↦ by
      simp
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
    (by simpa using hcub.const_mul 2)
  filter_upwards [tendsto_blockLen_atTop.eventually (eventually_gt_atTop m)] with N hbm
  have hb_pos' : (0 : ℝ) < (blockLen N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge : ((blockLen N : ℝ) ^ 4) ≤ (N : ℝ) := by exact_mod_cast blockLen_pow4_le N
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hp_le : ((blockLen N + m : ℕ) : ℝ) ≤ 2 * (blockLen N : ℝ) := by
    push_cast; linarith [show (m : ℝ) ≤ (blockLen N : ℝ) by exact_mod_cast hbm.le]
  calc ((blockLen N + m : ℕ) : ℝ) / (N : ℝ)
      ≤ (2 * (blockLen N : ℝ)) / ((blockLen N : ℝ) ^ 4) :=
        div_le_div₀ (by positivity) hp_le (by positivity) hN_ge
    _ = 2 * ((blockLen N : ℝ) ^ 3)⁻¹ := by field_simp [hb_pos'.ne']

private lemma tendsto_blockCount_mul_blockLen_div_self (m : ℕ) :
    Tendsto (fun N : ℕ ↦
      (((N / (blockLen N + m) : ℕ) : ℝ) * (blockLen N : ℝ)) / (N : ℝ)) atTop (𝓝 1) := by
  have hb_pos : ∀ᶠ N in atTop, 1 ≤ blockLen N :=
    tendsto_blockLen_atTop.eventually (eventually_ge_atTop 1)
  have hkp : Tendsto (fun N : ℕ ↦
      (((N / (blockLen N + m) : ℕ) : ℝ) * ((blockLen N + m : ℕ) : ℝ)) / (N : ℝ)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_blockLen_add_div_self m))
      tendsto_const_nhds ?_ ?_
    · filter_upwards [hb_pos] with N hb1
      have hp_pos : 0 < blockLen N + m := by omega
      have hN_ge : ((blockLen N : ℝ) ^ 4) ≤ (N : ℝ) := by exact_mod_cast blockLen_pow4_le N
      have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (pow_pos (Nat.cast_pos.mpr hb1) 4) hN_ge
      have hlt : N < (blockLen N + m) * (N / (blockLen N + m) + 1) := Nat.lt_mul_div_succ N hp_pos
      have hlt' : (N : ℝ) < ((blockLen N + m : ℕ) : ℝ) *
          (((N / (blockLen N + m) : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
      have hsub : (N : ℝ) - ((blockLen N + m : ℕ) : ℝ) ≤
          ((N / (blockLen N + m) : ℕ) : ℝ) * ((blockLen N + m : ℕ) : ℝ) := by linarith
      calc 1 - ((blockLen N : ℝ) + (m : ℝ)) / (N : ℝ)
          = ((N : ℝ) - ((blockLen N + m : ℕ) : ℝ)) / (N : ℝ) := by
            push_cast; rw [sub_div, div_self hN_pos.ne']
        _ ≤ (((N / (blockLen N + m) : ℕ) : ℝ) * ((blockLen N + m : ℕ) : ℝ)) / (N : ℝ) :=
            (div_le_div_iff_of_pos_right hN_pos).mpr hsub
    · filter_upwards [hb_pos] with N hb1
      have hN_ge : ((blockLen N : ℝ) ^ 4) ≤ (N : ℝ) := by exact_mod_cast blockLen_pow4_le N
      have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (pow_pos (Nat.cast_pos.mpr hb1) 4) hN_ge
      rw [div_le_one hN_pos]
      exact_mod_cast Nat.div_mul_le_self N (blockLen N + m)
  have hb_div_p : Tendsto (fun N : ℕ ↦ (blockLen N : ℝ) / ((blockLen N + m : ℕ) : ℝ))
      atTop (𝓝 1) := by
    have hm_div_b : Tendsto (fun N : ℕ ↦ (m : ℝ) / (blockLen N : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (m : ℝ)).comp tendsto_blockLen_atTop
    have hden : Tendsto (fun N : ℕ ↦ 1 + (m : ℝ) / (blockLen N : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hm_div_b
    have hdiv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (1 + (m : ℝ) / (blockLen N : ℝ))) atTop (𝓝 1) := by
      have hdiv' : Tendsto ((fun _ : ℕ ↦ (1 : ℝ)) / fun N ↦ 1 + (m : ℝ) / (blockLen N : ℝ))
          atTop (𝓝 1) := by
        simpa only [div_one] using (tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero
      exact hdiv'
    refine hdiv.congr' ?_
    filter_upwards [hb_pos] with N hb1
    have hb_pos' : (0 : ℝ) < (blockLen N : ℝ) := Nat.cast_pos.mpr hb1
    push_cast
    field_simp [hb_pos'.ne']
  have hprod := hkp.mul hb_div_p
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [hb_pos] with N hb1
  have hp_pos : (0 : ℝ) < ((blockLen N + m : ℕ) : ℝ) := by positivity
  field_simp [hp_pos.ne']

private noncomputable def bigBlockVar {Ω : Type*}
    (X : ℤ → Ω → ℝ) (m N j : ℕ) (ω : Ω) : ℝ :=
  (Real.sqrt N)⁻¹ *
    ∑ t ∈ Finset.Icc (1 + (j : ℤ) * ((blockLen N + m : ℕ) : ℤ))
      (1 + (j : ℤ) * ((blockLen N + m : ℕ) : ℤ) + (blockLen N : ℤ) - 1), X t ω

private noncomputable def smallBlockSum {Ω : Type*}
    (X : ℤ → Ω → ℝ) (m N j : ℕ) (ω : Ω) : ℝ :=
  ∑ t ∈ Finset.Icc (1 + (j : ℤ) * ((blockLen N + m : ℕ) : ℤ) + (blockLen N : ℤ))
    (1 + (j : ℤ) * ((blockLen N + m : ℕ) : ℤ) + (blockLen N : ℤ) + (m : ℤ) - 1), X t ω

private noncomputable def remBlockSum {Ω : Type*}
    (X : ℤ → Ω → ℝ) (m N : ℕ) (ω : Ω) : ℝ :=
  ∑ t ∈ Finset.Icc (1 + ((N / (blockLen N + m) : ℕ) : ℤ) * ((blockLen N + m : ℕ) : ℤ)) (N : ℤ),
    X t ω

private noncomputable def smallAndRemVar {Ω : Type*}
    (X : ℤ → Ω → ℝ) (m N : ℕ) (ω : Ω) : ℝ :=
  (Real.sqrt N)⁻¹ * ((∑ j ∈ Finset.range (N / (blockLen N + m)), smallBlockSum X m N j ω) +
    remBlockSum X m N ω)

private lemma variance_smallBlockSum_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ} {m : ℕ}
    (hX : IsWeaklyStationary X μ) (hm : IsMDependentProcess X μ m)
    (N : ℕ) (hbm : m < blockLen N) :
    Var[fun ω ↦ ∑ j ∈ Finset.range (N / (blockLen N + m)), smallBlockSum X m N j ω; μ] ≤
      ((2 * m + 1 : ℕ) : ℝ) * (((N / (blockLen N + m) : ℕ) : ℝ) * (m : ℝ)) *
        autocovariance X μ 0 := by
  have hmem := hX.memLp
  have hL_mem : ∀ j, MemLp (smallBlockSum X m N j) 2 μ := fun j ↦
    memLp_finset_sum_fun _ fun t _ ↦ hmem t
  cases m with
  | zero =>
    have h0 : (fun ω ↦ ∑ j ∈ Finset.range (N / (blockLen N + 0)), smallBlockSum X 0 N j ω) = 0 := by
      ext ω
      simp only [Pi.zero_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      dsimp only [smallBlockSum]
      have hemp : Finset.Icc (1 + (j : ℤ) * ((blockLen N + 0 : ℕ) : ℤ) + (blockLen N : ℤ))
          (1 + (j : ℤ) * ((blockLen N + 0 : ℕ) : ℤ) + (blockLen N : ℤ) + (0 : ℕ) - 1) = ∅ :=
        Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]
    rw [h0]
    simp
  | succ m' =>
    have hL_indep : iIndepFun
        (fun j : Fin (N / (blockLen N + (m' + 1))) ↦ smallBlockSum X (m' + 1) N j.val) μ :=
      hm.indepFun_block_of_gap (k := N / (blockLen N + (m' + 1)))
        (a := fun j ↦ 1 + (j : ℤ) * ((blockLen N + (m' + 1) : ℕ) : ℤ) + (blockLen N : ℤ))
        (b := fun j ↦ 1 + (j : ℤ) * ((blockLen N + (m' + 1) : ℕ) : ℤ) + (blockLen N : ℤ) +
          ((m' + 1 : ℕ) : ℤ) - 1)
        (fun j _ ↦ by omega)
        (fun j _ ↦ by
          push_cast
          have hmul : ((j : ℤ) + 1) * ((blockLen N : ℤ) + ((m' : ℤ) + 1)) =
              (j : ℤ) * ((blockLen N : ℤ) + ((m' : ℤ) + 1)) + (blockLen N : ℤ) + (m' : ℤ) + 1 := by
            ring
          omega)
        (fun j _ ↦ Finset.measurable_fun_sum _ fun t ht ↦
          TauCeti.Probability.measurable_blockSigma_of_mem (Z := X) (Finset.mem_Icc.mp ht))
    have hfun_eq : (fun ω ↦ ∑ j ∈ Finset.range (N / (blockLen N + (m' + 1))),
        smallBlockSum X (m' + 1) N j ω) =
        ∑ j ∈ Finset.range (N / (blockLen N + (m' + 1))), smallBlockSum X (m' + 1) N j := by
      ext ω; simp
    rw [hfun_eq, variance_sum' (fun j _ ↦ hL_mem j)]
    have hdiag : ∀ i ∈ Finset.range (N / (blockLen N + (m' + 1))),
        (∑ j ∈ Finset.range (N / (blockLen N + (m' + 1))),
          cov[smallBlockSum X (m' + 1) N i, smallBlockSum X (m' + 1) N j; μ]) =
          Var[smallBlockSum X (m' + 1) N i; μ] := by
      intro i hi
      rw [Finset.sum_eq_single i]
      · exact covariance_self (hL_mem i).aemeasurable
      · intro j hj hji
        have hind_ij : IndepFun (smallBlockSum X (m' + 1) N i) (smallBlockSum X (m' + 1) N j) μ :=
          hL_indep.indepFun (i := ⟨i, Finset.mem_range.mp hi⟩) (j := ⟨j, Finset.mem_range.mp hj⟩)
            (fun h_eq ↦ hji (congrArg Fin.val h_eq).symm)
        exact hind_ij.covariance_eq_zero (hL_mem i) (hL_mem j)
      · intro hi'; exact absurd hi hi'
    rw [Finset.sum_congr rfl hdiag]
    calc ∑ j ∈ Finset.range (N / (blockLen N + (m' + 1))), Var[smallBlockSum X (m' + 1) N j; μ]
        ≤ ∑ _j ∈ Finset.range (N / (blockLen N + (m' + 1))),
            ((2 * (m' + 1) + 1 : ℕ) : ℝ) * ((m' + 1 : ℕ) : ℝ) * autocovariance X μ 0 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h1 : 1 + (j : ℤ) * ((blockLen N + (m' + 1) : ℕ) : ℤ) + (blockLen N : ℤ) +
              ((m' + 1 : ℕ) : ℤ) - 1 =
              (1 + (j : ℤ) * ((blockLen N + (m' + 1) : ℕ) : ℤ) + (blockLen N : ℤ)) +
                ((m' + 1 : ℕ) : ℤ) - 1 := by omega
          have hL_eq : smallBlockSum X (m' + 1) N j =
              ∑ t ∈ Finset.Icc (1 + (j : ℤ) * ((blockLen N + (m' + 1) : ℕ) : ℤ) + (blockLen N : ℤ))
                ((1 + (j : ℤ) * ((blockLen N + (m' + 1) : ℕ) : ℤ) + (blockLen N : ℤ)) +
                  ((m' + 1 : ℕ) : ℤ) - 1), X t := by
            ext ω; dsimp only [smallBlockSum]; rw [h1, Finset.sum_apply]
          rw [hL_eq]
          exact hX.variance_sum_Icc_le_of_isMDependentProcess hm _ (m' + 1)
      _ = ((2 * (m' + 1) + 1 : ℕ) : ℝ) *
            (((N / (blockLen N + (m' + 1)) : ℕ) : ℝ) * ((m' + 1 : ℕ) : ℝ)) *
            autocovariance X μ 0 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private lemma tendsto_integral_sq_smallAndRemVar {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ} {m : ℕ}
    (hX : IsWeaklyStationary X μ) (hm : IsMDependentProcess X μ m)
    (hmean : ∀ t : ℤ, ∫ ω, X t ω ∂μ = 0) :
    Tendsto (fun N : ℕ ↦ ∫ ω, smallAndRemVar X m N ω ^ 2 ∂μ) atTop (𝓝 0) := by
  have hmem := hX.memLp
  have hint : ∀ t : ℤ, Integrable (X t) μ := fun t ↦ (hmem t).integrable one_le_two
  have hb_pos : ∀ᶠ N in atTop, 1 ≤ blockLen N :=
    tendsto_blockLen_atTop.eventually (eventually_ge_atTop 1)
  have hb_gt_m : ∀ᶠ N in atTop, m < blockLen N :=
    tendsto_blockLen_atTop.eventually (eventually_gt_atTop m)
  have hkm_div_N : Tendsto (fun N : ℕ ↦
      (((N / (blockLen N + m) : ℕ) : ℝ) * (m : ℝ)) / (N : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      ((tendsto_const_div_atTop_nhds_zero_nat (m : ℝ)).comp tendsto_blockLen_atTop)
    filter_upwards [hb_pos] with N hb1
    have hb_pos' : (0 : ℝ) < (blockLen N : ℝ) := Nat.cast_pos.mpr hb1
    have hN_ge : ((blockLen N : ℝ) ^ 4) ≤ (N : ℝ) := by exact_mod_cast blockLen_pow4_le N
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
    have hle : ((N / (blockLen N + m) : ℕ) : ℝ) * (blockLen N : ℝ) ≤ (N : ℝ) := by
      have h1 : (N / (blockLen N + m)) * blockLen N ≤ (N / (blockLen N + m)) * (blockLen N + m) :=
        Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      exact_mod_cast h1.trans (Nat.div_mul_le_self N (blockLen N + m))
    dsimp only [Function.comp_apply]
    rw [div_le_div_iff₀ hN_pos hb_pos']
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hfrac : Tendsto (fun N : ℕ ↦
      (((N / (blockLen N + m) : ℕ) : ℝ) * (m : ℝ) + ((blockLen N + m : ℕ) : ℝ)) / (N : ℝ))
      atTop (𝓝 0) := by
    simpa [add_div] using hkm_div_N.add (tendsto_blockLen_add_div_self m)
  have hbound_lim : Tendsto (fun N : ℕ ↦
      2 * ((2 * m + 1 : ℕ) : ℝ) * autocovariance X μ 0 *
        ((((N / (blockLen N + m) : ℕ) : ℝ) * (m : ℝ) + ((blockLen N + m : ℕ) : ℝ)) / (N : ℝ)))
      atTop (𝓝 0) := by
    simpa using hfrac.const_mul (2 * ((2 * m + 1 : ℕ) : ℝ) * autocovariance X μ 0)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    ?_ hbound_lim
  filter_upwards [hb_gt_m] with N hbm
  have hb_pos' : (0 : ℝ) < (blockLen N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge : ((blockLen N : ℝ) ^ 4) ≤ (N : ℝ) := by exact_mod_cast blockLen_pow4_le N
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hL_sum_mem : MemLp (fun ω ↦ ∑ j ∈ Finset.range (N / (blockLen N + m)),
      smallBlockSum X m N j ω) 2 μ :=
    memLp_finset_sum_fun _ fun j _ ↦ memLp_finset_sum_fun _ fun t _ ↦ hmem t
  have hR_mem : MemLp (remBlockSum X m N) 2 μ := memLp_finset_sum_fun _ fun t _ ↦ hmem t
  have hW_mem : MemLp (smallAndRemVar X m N) 2 μ := (hL_sum_mem.add hR_mem).const_mul _
  have hW_mean : ∫ ω, smallAndRemVar X m N ω ∂μ = 0 := by
    dsimp only [smallAndRemVar]
    rw [integral_const_mul, integral_add (hL_sum_mem.integrable one_le_two)
      (hR_mem.integrable one_le_two),
      integral_finset_sum_eq_zero (f := fun j ω ↦ smallBlockSum X m N j ω) _
        (fun j _ ↦ (memLp_finset_sum_fun _ fun t _ ↦ hmem t).integrable one_le_two)
        (fun j _ ↦ integral_finset_sum_eq_zero _ (fun t _ ↦ hint t) (fun t _ ↦ hmean t))]
    dsimp only [remBlockSum]
    rw [integral_finset_sum_eq_zero _ (fun t _ ↦ hint t) (fun t _ ↦ hmean t), add_zero, mul_zero]
  have hW_var_eq : ∫ ω, smallAndRemVar X m N ω ^ 2 ∂μ =
      (N : ℝ)⁻¹ * Var[(fun ω ↦ ∑ j ∈ Finset.range (N / (blockLen N + m)),
        smallBlockSum X m N j ω) + remBlockSum X m N; μ] := by
    have hv0 : Var[smallAndRemVar X m N; μ] = ∫ ω, smallAndRemVar X m N ω ^ 2 ∂μ := by
      rw [variance_eq_sub hW_mem, hW_mean]; simp
    rw [← hv0]
    change Var[fun ω ↦ (Real.sqrt N)⁻¹ * ((fun ω' ↦ ∑ j ∈ Finset.range (N / (blockLen N + m)),
      smallBlockSum X m N j ω') + remBlockSum X m N) ω; μ] = _
    rw [variance_const_mul, inv_pow, Real.sq_sqrt hN_pos.le]
  have hsum_var_le :
      Var[(fun ω ↦ ∑ j ∈ Finset.range (N / (blockLen N + m)),
        smallBlockSum X m N j ω) + remBlockSum X m N; μ] ≤
      2 * Var[fun ω ↦ ∑ j ∈ Finset.range (N / (blockLen N + m)),
        smallBlockSum X m N j ω; μ] + 2 * Var[remBlockSum X m N; μ] := by
    have h1 := variance_add hL_sum_mem hR_mem
    have h2 := abs_covariance_le_sqrt_variance hL_sum_mem hR_mem
    have h3 : 2 * cov[fun ω ↦ ∑ j ∈ Finset.range (N / (blockLen N + m)),
        smallBlockSum X m N j ω, remBlockSum X m N; μ] ≤
        Var[fun ω ↦ ∑ j ∈ Finset.range (N / (blockLen N + m)),
          smallBlockSum X m N j ω; μ] + Var[remBlockSum X m N; μ] := by
      have h4 := (le_abs_self _).trans h2
      have h5 : 2 * (√Var[fun ω ↦ ∑ j ∈ Finset.range (N / (blockLen N + m)),
          smallBlockSum X m N j ω; μ] * √Var[remBlockSum X m N; μ]) ≤
          (√Var[fun ω ↦ ∑ j ∈ Finset.range (N / (blockLen N + m)),
            smallBlockSum X m N j ω; μ]) ^ 2 + (√Var[remBlockSum X m N; μ]) ^ 2 := by
        nlinarith [sq_nonneg (√Var[fun ω ↦ ∑ j ∈ Finset.range (N / (blockLen N + m)),
          smallBlockSum X m N j ω; μ] - √Var[remBlockSum X m N; μ])]
      rw [Real.sq_sqrt (variance_nonneg _ _), Real.sq_sqrt (variance_nonneg _ _)] at h5
      linarith
    linarith
  have hR_var_le : Var[remBlockSum X m N; μ] ≤
      ((2 * m + 1 : ℕ) : ℝ) * ((blockLen N + m : ℕ) : ℝ) * autocovariance X μ 0 := by
    let r : ℕ := N - (N / (blockLen N + m)) * (blockLen N + m)
    have hr_le : r ≤ blockLen N + m := by
      dsimp only [r]
      have hp_pos : 0 < blockLen N + m := by omega
      have hlt : N < (blockLen N + m) * (N / (blockLen N + m) + 1) :=
        Nat.lt_mul_div_succ N hp_pos
      have hmul : (blockLen N + m) * (N / (blockLen N + m) + 1) =
          (N / (blockLen N + m)) * (blockLen N + m) + (blockLen N + m) := by ring
      omega
    have hR_eq : remBlockSum X m N =
        ∑ t ∈ Finset.Icc (1 + ((N / (blockLen N + m) : ℕ) : ℤ) * ((blockLen N + m : ℕ) : ℤ))
          ((1 + ((N / (blockLen N + m) : ℕ) : ℤ) * ((blockLen N + m : ℕ) : ℤ)) + (r : ℤ) - 1),
          X t := by
      ext ω
      dsimp only [remBlockSum]
      have hle : (N / (blockLen N + m)) * (blockLen N + m) ≤ N :=
        Nat.div_mul_le_self N (blockLen N + m)
      have h1 : (1 + ((N / (blockLen N + m) : ℕ) : ℤ) * ((blockLen N + m : ℕ) : ℤ)) +
          (r : ℤ) - 1 = (N : ℤ) := by
        dsimp only [r]; push_cast [hle]; omega
      rw [h1, Finset.sum_apply]
    rw [hR_eq]
    exact (hX.variance_sum_Icc_le_of_isMDependentProcess hm _ r).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr_le) (Nat.cast_nonneg _))
        (autocovariance_zero_nonneg X μ))
  have hL_var_le := variance_smallBlockSum_le hX hm N hbm
  rw [hW_var_eq]
  have hcomb_le :
      Var[(fun ω ↦ ∑ j ∈ Finset.range (N / (blockLen N + m)),
        smallBlockSum X m N j ω) + remBlockSum X m N; μ] ≤
      2 * ((2 * m + 1 : ℕ) : ℝ) * autocovariance X μ 0 *
        (((N / (blockLen N + m) : ℕ) : ℝ) * (m : ℝ) + ((blockLen N + m : ℕ) : ℝ)) := by
    linarith
  calc (N : ℝ)⁻¹ * Var[(fun ω ↦ ∑ j ∈ Finset.range (N / (blockLen N + m)),
        smallBlockSum X m N j ω) + remBlockSum X m N; μ]
      ≤ (N : ℝ)⁻¹ * (2 * ((2 * m + 1 : ℕ) : ℝ) * autocovariance X μ 0 *
          (((N / (blockLen N + m) : ℕ) : ℝ) * (m : ℝ) + ((blockLen N + m : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hcomb_le (inv_nonneg.mpr hN_pos.le)
    _ = 2 * ((2 * m + 1 : ℕ) : ℝ) * autocovariance X μ 0 *
          ((((N / (blockLen N + m) : ℕ) : ℝ) * (m : ℝ) +
            ((blockLen N + m : ℕ) : ℝ)) / (N : ℝ)) := by ring

/-- **Bounded stationary $m$-dependent central limit theorem**: if $X : \mathbb{Z} \to \Omega \to
\mathbb{R}$ is strictly stationary, $m$-dependent, centered ($\mathbb{E}[X_0] = 0$), and uniformly
bounded ($|X_t(\omega)| \le K$), then $N^{-1/2} \sum_{t=1}^N X_t$ converges in distribution to
$\mathcal{N}(0, v)$ with $v = \sum_{h=-m}^m \gamma_X(h)$. -/
theorem tendstoInDistribution_inv_sqrt_mul_sum_Icc_of_isMDependentProcess_of_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℤ → Ω → ℝ} {m : ℕ} (hstat : IsIntStationaryProcess X μ)
    (hm : IsMDependentProcess X μ m) (hmean : ∫ ω, X 0 ω ∂μ = 0)
    {K : ℝ} (hK : ∀ t : ℤ, ∀ ω : Ω, |X t ω| ≤ K) :
    TendstoInDistribution
      (fun N : ℕ ↦ fun ω ↦ (Real.sqrt N)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), X t ω)
      atTop (id : ℝ → ℝ) (fun _ ↦ μ)
      (gaussianReal (0 : ℝ)
        (Real.toNNReal (∑ h ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), autocovariance X μ h))) := by
  have hmem : ∀ t : ℤ, MemLp (X t) 2 μ := fun t ↦
    MemLp.of_bound (hstat.aemeasurable t).aestronglyMeasurable K (ae_of_all _ (hK t))
  have hX : IsWeaklyStationary X μ := hstat.isWeaklyStationary (hmem 0)
  have hmean_all : ∀ t : ℤ, ∫ ω, X t ω ∂μ = 0 := fun t ↦ (hX.integral_eq t).trans hmean
  set v : ℝ := ∑ h ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), autocovariance X μ h
  have hv : 0 ≤ v := hX.sum_Icc_autocovariance_nonneg_of_isMDependentProcess hm
  let vNN : ℝ≥0 := Real.toNNReal v
  have hvNN : (vNN : ℝ) = v := Real.coe_toNNReal v hv
  have hb_pos : ∀ᶠ N in atTop, 1 ≤ blockLen N :=
    tendsto_blockLen_atTop.eventually (eventually_ge_atTop 1)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hb_pos
  let k' : ℕ → ℕ := fun N ↦ if N0 ≤ N then N / (blockLen N + m) else 0
  let U' : ℕ → ℕ → Ω → ℝ := fun N j ω ↦ if N0 ≤ N then bigBlockVar X m N j ω else 0
  have hU'_mem : ∀ N j, MemLp (U' N j) 2 μ := fun N j ↦ by
    dsimp only [U', bigBlockVar]
    split_ifs
    · exact (memLp_finset_sum_fun _ fun t _ ↦ hmem t).const_mul _
    · exact MemLp.zero
  have hU'_mean : ∀ N, ∀ j < k' N, ∫ ω, U' N j ω ∂μ = 0 := fun N j hj ↦ by
    by_cases hN : N0 ≤ N
    · simp only [U', bigBlockVar, hN, ↓reduceIte]
      rw [integral_const_mul,
        integral_finset_sum_eq_zero _ (fun t _ ↦ (hmem t).integrable one_le_two)
          (fun t _ ↦ hmean_all t), mul_zero]
    · simp only [k', hN, ↓reduceIte, Nat.not_lt_zero] at hj
  have hU'_indep : ∀ N, iIndepFun ((Finset.range (k' N)).restrict (U' N)) μ := fun N ↦ by
    by_cases hN : N0 ≤ N
    · have hk'_eq : k' N = N / (blockLen N + m) := by simp [k', hN]
      have hU'_eq : U' N = bigBlockVar X m N := by
        ext j ω; simp [U', hN]
      rw [hk'_eq, hU'_eq]
      have hind_fin :
          iIndepFun (fun j : Fin (N / (blockLen N + m)) ↦ bigBlockVar X m N j.val) μ :=
        hm.indepFun_block_of_gap (k := N / (blockLen N + m))
          (a := fun j ↦ 1 + (j : ℤ) * ((blockLen N + m : ℕ) : ℤ))
          (b := fun j ↦ 1 + (j : ℤ) * ((blockLen N + m : ℕ) : ℤ) + (blockLen N : ℤ) - 1)
          (fun j _ ↦ by have := hN0 N hN; omega)
          (fun j _ ↦ by
            push_cast
            have hmul : ((j : ℤ) + 1) * ((blockLen N : ℤ) + (m : ℤ)) =
                (j : ℤ) * ((blockLen N : ℤ) + (m : ℤ)) + (blockLen N : ℤ) + (m : ℤ) := by ring
            omega)
          (fun j _ ↦ Measurable.const_mul
            (Finset.measurable_fun_sum _ fun t ht ↦
              TauCeti.Probability.measurable_blockSigma_of_mem (Z := X) (Finset.mem_Icc.mp ht)) _)
      let toFin : ↥(Finset.range (N / (blockLen N + m))) → Fin (N / (blockLen N + m)) :=
        fun x ↦ ⟨x.val, Finset.mem_range.mp x.property⟩
      exact hind_fin.precomp (g := toFin) (fun x y hxy ↦ Subtype.ext (congrArg Fin.val hxy))
    · have hk'_eq : k' N = 0 := by simp [k', hN]
      rw [hk'_eq, Finset.range_zero, iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S _ _
      have hS : S = ∅ := by
        ext x; exact False.elim (Finset.notMem_empty x.val x.property)
      rw [hS]; simp
  have hU'_lind : IsLindebergArray U' k' (fun _ ↦ μ) := by
    rw [isLindebergArray_iff]
    refine ⟨fun N j _ ↦ hU'_mem N j, fun ε hε ↦ ?_⟩
    have hbound_tendsto : Tendsto (fun N : ℕ ↦ ((blockLen N : ℝ) / Real.sqrt N) * K)
        atTop (𝓝 0) := by
      simpa using tendsto_blockLen_div_sqrt.mul_const K
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_order.mp hbound_tendsto).2 ε hε, eventually_ge_atTop N0] with N hNε hN
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hemp : {ω : Ω | ε < |U' N j ω|} = ∅ := by
      ext ω
      have hU'N : U' N j ω = bigBlockVar X m N j ω := by simp only [U', hN, ↓reduceIte]
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hU'N, bigBlockVar]
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      have hsum_le :
          |∑ t ∈ Finset.Icc (1 + (j : ℤ) * ((blockLen N + m : ℕ) : ℤ))
              (1 + (j : ℤ) * ((blockLen N + m : ℕ) : ℤ) + (blockLen N : ℤ) - 1), X t ω| ≤
            (blockLen N : ℝ) * K := by
        calc |∑ t ∈ Finset.Icc (1 + (j : ℤ) * ((blockLen N + m : ℕ) : ℤ))
                (1 + (j : ℤ) * ((blockLen N + m : ℕ) : ℤ) + (blockLen N : ℤ) - 1), X t ω|
            ≤ ∑ _t ∈ Finset.Icc (1 + (j : ℤ) * ((blockLen N + m : ℕ) : ℤ))
                (1 + (j : ℤ) * ((blockLen N + m : ℕ) : ℤ) + (blockLen N : ℤ) - 1), K :=
              (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ hK t ω)
          _ = (blockLen N : ℝ) * K := by
              rw [Finset.sum_const, Int.card_Icc]
              have hcard : (1 + (j : ℤ) * ((blockLen N + m : ℕ) : ℤ) + (blockLen N : ℤ) - 1 + 1 -
                  (1 + (j : ℤ) * ((blockLen N + m : ℕ) : ℤ))).toNat = blockLen N := by omega
              rw [hcard, nsmul_eq_mul]
      calc (Real.sqrt N)⁻¹ *
            |∑ t ∈ Finset.Icc (1 + (j : ℤ) * ((blockLen N + m : ℕ) : ℤ))
              (1 + (j : ℤ) * ((blockLen N + m : ℕ) : ℤ) + (blockLen N : ℤ) - 1), X t ω|
          ≤ (Real.sqrt N)⁻¹ * ((blockLen N : ℝ) * K) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Real.sqrt_nonneg _))
        _ = ((blockLen N : ℝ) / Real.sqrt N) * K := by ring
        _ ≤ ε := hNε.le
    simp [hemp]
  have hU'_var : Tendsto (fun N ↦ ∑ j ∈ Finset.range (k' N), ∫ ω, U' N j ω ^ 2 ∂μ)
      atTop (𝓝 (vNN : ℝ)) := by
    have hrate : Tendsto (fun N : ℕ ↦ ((blockLen N : ℝ))⁻¹ *
        Var[∑ t ∈ Finset.Icc (1 : ℤ) (blockLen N : ℤ), X t; μ]) atTop (𝓝 v) :=
      (hX.tendsto_variance_sum_Icc_div_of_isMDependentProcess hm).comp tendsto_blockLen_atTop
    have hprod := (tendsto_blockCount_mul_blockLen_div_self m).mul hrate
    rw [one_mul, ← hvNN] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop N0] with N hN
    have hb1 : 1 ≤ blockLen N := hN0 N hN
    have hb_pos' : (0 : ℝ) < (blockLen N : ℝ) := Nat.cast_pos.mpr hb1
    have hN_ge : ((blockLen N : ℝ) ^ 4) ≤ (N : ℝ) := by exact_mod_cast blockLen_pow4_le N
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
    have hk'_eq : k' N = N / (blockLen N + m) := by simp only [k', hN, ↓reduceIte]
    have hU'_eq : ∀ j, U' N j = bigBlockVar X m N j := fun j ↦ by
      ext ω; simp only [U', hN, ↓reduceIte]
    rw [hk'_eq]
    simp_rw [hU'_eq]
    have hterm : ∀ j ∈ Finset.range (N / (blockLen N + m)),
        ∫ ω, bigBlockVar X m N j ω ^ 2 ∂μ =
          (N : ℝ)⁻¹ * Var[∑ t ∈ Finset.Icc (1 : ℤ) (blockLen N : ℤ), X t; μ] := by
      intro j hj
      have hm0 : ∫ ω, bigBlockVar X m N j ω ∂μ = 0 := by
        have hlt : j < k' N := by rw [hk'_eq]; exact Finset.mem_range.mp hj
        have hm' := hU'_mean N j hlt
        rwa [hU'_eq] at hm'
      have hv0 : Var[bigBlockVar X m N j; μ] = ∫ ω, bigBlockVar X m N j ω ^ 2 ∂μ := by
        rw [variance_eq_sub (by simpa [hU'_eq] using hU'_mem N j), hm0]; simp
      rw [← hv0]
      unfold bigBlockVar
      rw [variance_const_mul, inv_pow, Real.sq_sqrt hN_pos.le]
      congr 1
      have hsum_fun :
          (fun ω ↦ ∑ t ∈ Finset.Icc (1 + (j : ℤ) * ((blockLen N + m : ℕ) : ℤ))
            (1 + (j : ℤ) * ((blockLen N + m : ℕ) : ℤ) + (blockLen N : ℤ) - 1), X t ω) =
          ∑ t ∈ Finset.Icc (1 + (j : ℤ) * ((blockLen N + m : ℕ) : ℤ))
            (1 + (j : ℤ) * ((blockLen N + m : ℕ) : ℤ) + (blockLen N : ℤ) - 1), X t := by
        ext ω; simp
      rw [hsum_fun, hX.variance_sum_Icc_eq_of_isMDependentProcess hm
        (1 + (j : ℤ) * ((blockLen N + m : ℕ) : ℤ)) (blockLen N)]
      have h1_eq : (blockLen N : ℤ) = (1 : ℤ) + (blockLen N : ℤ) - 1 := by omega
      rw [h1_eq, hX.variance_sum_Icc_eq_of_isMDependentProcess hm 1 (blockLen N)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hb_pos'.ne', hN_pos.ne']
  have hbig_clt : TendstoInDistribution (fun N ω ↦ ∑ j ∈ Finset.range (k' N), U' N j ω)
      atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal (0 : ℝ) vNN) :=
    hU'_lind.tendstoInDistribution_sum hU'_indep hU'_mean hU'_var HasLaw.id
  have hW_mem : ∀ N, MemLp (smallAndRemVar X m N) 2 μ := fun N ↦
    ((memLp_finset_sum_fun _ fun j _ ↦ memLp_finset_sum_fun _ fun t _ ↦ hmem t).add
      (memLp_finset_sum_fun _ fun t _ ↦ hmem t)).const_mul _
  have hW_prob_zero : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N ↦ μ.real {ω | ε ≤ ‖smallAndRemVar X m N ω‖}) atTop (𝓝 0) := by
    intro ε hε
    simp_rw [Real.norm_eq_abs]
    refine squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun N ↦ measureReal_abs_ge_le_inv_sq_mul_integral_sq (hW_mem N) hε) ?_
    simpa using (tendsto_integral_sq_smallAndRemVar hX hm hmean_all).const_mul (ε ^ 2)⁻¹
  have hcomb_clt := hbig_clt.add_of_tendstoInMeasure_zero (fun N ↦ (hW_mem N).aemeasurable)
    hW_prob_zero
  refine TendstoInDistribution.mk
    (fun N ↦ ((memLp_finset_sum_fun _ fun t _ ↦ hmem t).const_mul _).aemeasurable)
    aemeasurable_id ?_
  have hev_eq : (fun N ↦ ⟨μ.map (fun ω ↦ (Real.sqrt N)⁻¹ *
        ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), X t ω), inferInstance⟩ :
        ℕ → ProbabilityMeasure ℝ) =ᶠ[atTop]
      fun N ↦ ⟨μ.map (fun ω ↦ (∑ j ∈ Finset.range (k' N), U' N j ω) + smallAndRemVar X m N ω),
        inferInstance⟩ := by
    filter_upwards [eventually_ge_atTop N0] with N hN
    congr 2
    ext ω
    have hk'_eq : k' N = N / (blockLen N + m) := by simp only [k', hN, ↓reduceIte]
    have hU'_eq : ∀ j, U' N j = bigBlockVar X m N j := fun j ↦ by
      ext ω'; simp only [U', hN, ↓reduceIte]
    simp only [hk'_eq, hU'_eq, bigBlockVar, smallAndRemVar, smallBlockSum, remBlockSum]
    rw [← Finset.mul_sum, ← mul_add]
    congr 1
    exact sum_Icc_partition_blocks (fun t ↦ X t ω) m (blockLen N) (N / (blockLen N + m)) N
      (Nat.div_mul_le_self N (blockLen N + m))
  exact hcomb_clt.tendsto.congr' hev_eq.symm

private noncomputable def symTrunc (K : ℕ) (x : ℝ) : ℝ :=
  if |x| ≤ (K : ℝ) then x else 0

private lemma measurable_symTrunc (K : ℕ) : Measurable (symTrunc K) :=
  Measurable.ite (measurableSet_Iic.preimage continuous_abs.measurable) measurable_id
    measurable_const

private lemma abs_symTrunc_le (K : ℕ) (x : ℝ) : |symTrunc K x| ≤ (K : ℝ) := by
  dsimp only [symTrunc]
  split_ifs with hx
  · exact hx
  · simp

private lemma abs_sub_symTrunc_le (K : ℕ) (x : ℝ) : |x - symTrunc K x| ≤ |x| := by
  dsimp only [symTrunc]
  split_ifs with hx
  · simp
  · simp

private lemma tendsto_sub_symTrunc (x : ℝ) :
    Tendsto (fun K : ℕ ↦ x - symTrunc K x) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨K0, hK0⟩ := exists_nat_ge |x|
  filter_upwards [eventually_ge_atTop K0] with K hK
  have hle : |x| ≤ (K : ℝ) := hK0.trans (Nat.cast_le.mpr hK)
  simp [symTrunc, hle]

private lemma isIntStationaryProcess_postcomp {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {X : ℤ → Ω → α} {μ : Measure Ω}
    (hX : IsIntStationaryProcess X μ) {f : α → β} (hf : Measurable f) :
    IsIntStationaryProcess (fun t ω ↦ f (X t ω)) μ := by
  rw [isIntStationaryProcess_iff]
  refine ⟨fun t ↦ hf.comp_aemeasurable (hX.aemeasurable t), ?_⟩
  let Φ : (ℤ → α) → (ℤ → β) := fun y t ↦ f (y t)
  have hΦ : Measurable Φ := Measurable.of_eval fun t ↦ hf.comp (measurable_pi_apply t)
  have hcomm : Φ ∘ intShift α = intShift β ∘ Φ := by ext y t; rfl
  have hpath : AEMeasurable (fun ω t ↦ X t ω) μ := AEMeasurable.of_eval hX.aemeasurable
  have hcomp : (fun ω t ↦ f (X t ω)) = Φ ∘ (fun ω t ↦ X t ω) := rfl
  have hmap : μ.map (fun ω t ↦ f (X t ω)) = (μ.map (fun ω t ↦ X t ω)).map Φ := by
    rw [hcomp, AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hpath]
  refine ⟨measurable_intShift, ?_⟩
  rw [hmap, Measure.map_map measurable_intShift hΦ, ← hcomm,
    ← Measure.map_map hΦ measurable_intShift, hX.measurePreserving_intShift.map_eq]

private lemma isMDependentProcess_postcomp {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {X : ℤ → Ω → α} {μ : Measure Ω} {m : ℕ}
    (hX : IsMDependentProcess X μ m) {f : α → β} (hf : Measurable f) :
    IsMDependentProcess (fun t ω ↦ f (X t ω)) μ m := by
  rw [isMDependentProcess_iff]
  intro a b c d hab hcd hsep
  have hle (S : Set ℤ) : TauCeti.Probability.blockSigma (fun t ω ↦ f (X t ω)) S ≤
      TauCeti.Probability.blockSigma X S := by
    rw [TauCeti.Probability.blockSigma_le_iff]
    intro t ht
    exact hf.comp (TauCeti.Probability.measurable_blockSigma_of_mem (Z := X) ht)
  exact indep_of_indep_of_le (hX.indep_blockSigma hab hcd hsep) (hle _) (hle _)

/-- **Stationary $m$-dependent central limit theorem** (Brockwell and Davis, *Time Series:
Theory and Methods*, Theorem 6.4.2): if $X : \mathbb{Z} \to \Omega \to \mathbb{R}$ is strictly
stationary, $m$-dependent, centered ($\mathbb{E}[X_0] = 0$), and $X_0 \in L^2(\mu)$ on a
probability space $(\Omega, \mu)$, then as $N \to \infty$,
$$N^{-1/2} \sum_{t=1}^N X_t \xrightarrow{d}
\mathcal{N}\!\left(0, \sum_{h=-m}^m \gamma_X(h)\right).$$ -/
theorem tendstoInDistribution_inv_sqrt_mul_sum_Icc_of_isMDependentProcess
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℤ → Ω → ℝ} {m : ℕ} (hstat : IsIntStationaryProcess X μ)
    (hm : IsMDependentProcess X μ m) (hL2 : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0) :
    TendstoInDistribution
      (fun N : ℕ ↦ fun ω ↦ (Real.sqrt N)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), X t ω)
      atTop (id : ℝ → ℝ) (fun _ ↦ μ)
      (gaussianReal (0 : ℝ)
        (Real.toNNReal (∑ h ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), autocovariance X μ h))) := by
  have hX : IsWeaklyStationary X μ := hstat.isWeaklyStationary hL2
  have hmem : ∀ t : ℤ, MemLp (X t) 2 μ := hX.memLp
  set v : ℝ := ∑ h ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), autocovariance X μ h
  have hv : 0 ≤ v := hX.sum_Icc_autocovariance_nonneg_of_isMDependentProcess hm
  let c : ℕ → ℝ := fun K ↦ ∫ ω, symTrunc K (X 0 ω) ∂μ
  let XK : ℕ → ℤ → Ω → ℝ := fun K t ω ↦ symTrunc K (X t ω) - c K
  let RK : ℕ → ℤ → Ω → ℝ := fun K t ω ↦ X t ω - XK K t ω
  have hXK_stat : ∀ K, IsIntStationaryProcess (XK K) μ := fun K ↦
    isIntStationaryProcess_postcomp hstat ((measurable_symTrunc K).sub measurable_const)
  have hXK_mdep : ∀ K, IsMDependentProcess (XK K) μ m := fun K ↦
    isMDependentProcess_postcomp hm ((measurable_symTrunc K).sub measurable_const)
  have hRK_stat : ∀ K, IsIntStationaryProcess (RK K) μ := fun K ↦
    isIntStationaryProcess_postcomp hstat
      (measurable_id.sub ((measurable_symTrunc K).sub measurable_const))
  have hRK_mdep : ∀ K, IsMDependentProcess (RK K) μ m := fun K ↦
    isMDependentProcess_postcomp hm
      (measurable_id.sub ((measurable_symTrunc K).sub measurable_const))
  have htrunc_mem : ∀ K, MemLp (fun ω ↦ symTrunc K (X 0 ω)) 2 μ := fun K ↦
    MemLp.of_bound ((measurable_symTrunc K).comp_aemeasurable
      (hstat.aemeasurable 0)).aestronglyMeasurable
      (K : ℝ) (ae_of_all _ fun ω ↦ abs_symTrunc_le K (X 0 ω))
  have hXK_bound : ∀ K t ω, |XK K t ω| ≤ 2 * (K : ℝ) := by
    intro K t ω
    have hc_le : |c K| ≤ (K : ℝ) := by
      dsimp only [c]
      calc |∫ ω', symTrunc K (X 0 ω') ∂μ|
          ≤ ∫ ω', |symTrunc K (X 0 ω')| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _ω', (K : ℝ) ∂μ :=
            integral_mono_ae ((htrunc_mem K).norm.integrable one_le_two)
              (integrable_const _) (.of_forall fun ω' ↦ abs_symTrunc_le K (X 0 ω'))
        _ = (K : ℝ) := by simp
    calc |symTrunc K (X t ω) - c K| ≤ |symTrunc K (X t ω)| + |c K| := abs_sub _ _
      _ ≤ (K : ℝ) + (K : ℝ) := add_le_add (abs_symTrunc_le K (X t ω)) hc_le
      _ = 2 * (K : ℝ) := by ring
  have hXK_mem : ∀ K t, MemLp (XK K t) 2 μ := fun K t ↦
    MemLp.of_bound ((hXK_stat K).aemeasurable t).aestronglyMeasurable (2 * (K : ℝ))
      (ae_of_all _ (hXK_bound K t))
  have hXK_weak : ∀ K, IsWeaklyStationary (XK K) μ := fun K ↦
    (hXK_stat K).isWeaklyStationary (hXK_mem K 0)
  have hXK_mean : ∀ K, ∫ ω, XK K 0 ω ∂μ = 0 := fun K ↦ by
    have hsub : ∫ ω, XK K 0 ω ∂μ = (∫ ω, symTrunc K (X 0 ω) ∂μ) - ∫ _ω, c K ∂μ :=
      integral_sub ((htrunc_mem K).integrable one_le_two) (integrable_const _)
    rw [hsub, integral_const, probReal_univ, smul_eq_mul]
    dsimp only [c]; ring
  have hRK_mem : ∀ K t, MemLp (RK K t) 2 μ := fun K t ↦ (hmem t).sub (hXK_mem K t)
  have hRK_weak : ∀ K, IsWeaklyStationary (RK K) μ := fun K ↦
    (hRK_stat K).isWeaklyStationary (hRK_mem K 0)
  have hRK_mean : ∀ K t, ∫ ω, RK K t ω ∂μ = 0 := fun K t ↦ by
    have h1 : ∫ ω, RK K t ω ∂μ = ∫ ω, RK K 0 ω ∂μ := (hRK_weak K).integral_eq t
    rw [h1]
    dsimp only [RK]
    rw [integral_sub (hL2.integrable one_le_two) ((hXK_mem K 0).integrable one_le_two),
      hmean, hXK_mean K, sub_zero]
  have hRK_var_tendsto : Tendsto (fun K : ℕ ↦ autocovariance (RK K) μ 0) atTop (𝓝 0) := by
    have hdom : Tendsto (fun K : ℕ ↦ ∫ ω, (X 0 ω - symTrunc K (X 0 ω)) ^ 2 ∂μ) atTop (𝓝 0) := by
      have hdom' := tendsto_integral_of_dominated_convergence (f := fun _ ↦ (0 : ℝ))
        (fun ω ↦ X 0 ω ^ 2)
        (fun K ↦ ((hL2.sub (htrunc_mem K)).integrable_sq).aestronglyMeasurable)
        hL2.integrable_sq
        (fun K ↦ .of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact sq_le_sq.mpr (by
            change |X 0 ω - symTrunc K (X 0 ω)| ≤ |X 0 ω|
            exact abs_sub_symTrunc_le K (X 0 ω)))
        (.of_forall fun ω ↦ by simpa using (tendsto_sub_symTrunc (X 0 ω)).pow 2)
      simpa using hdom'
    refine squeeze_zero (fun K ↦ autocovariance_zero_nonneg (RK K) μ) (fun K ↦ ?_) hdom
    rw [(hRK_weak K).autocovariance_zero_eq_variance 0, variance_eq_sub (hRK_mem K 0),
      hRK_mean K 0]
    simp only [zero_pow two_ne_zero, sub_zero]
    have hsub_eq : (fun ω ↦ RK K 0 ω ^ 2) =
        fun ω ↦ ((X 0 ω - symTrunc K (X 0 ω)) + c K) ^ 2 := by
      ext ω; dsimp only [RK, XK]; ring
    have h_int_sub : ∫ ω, (X 0 ω - symTrunc K (X 0 ω)) ∂μ = -c K := by
      rw [integral_sub (hL2.integrable one_le_two) ((htrunc_mem K).integrable one_le_two), hmean]
      dsimp only [c]; ring
    have h1 : Integrable (fun ω ↦ (X 0 ω - symTrunc K (X 0 ω)) ^ 2) μ :=
      (hL2.sub (htrunc_mem K)).integrable_sq
    have h2 : Integrable (fun ω ↦ 2 * c K * (X 0 ω - symTrunc K (X 0 ω))) μ :=
      ((hL2.sub (htrunc_mem K)).integrable one_le_two).const_mul _
    have h12 : Integrable (fun ω ↦ (X 0 ω - symTrunc K (X 0 ω)) ^ 2 +
        2 * c K * (X 0 ω - symTrunc K (X 0 ω))) μ := h1.add h2
    have hint_eq : ∫ ω, ((X 0 ω - symTrunc K (X 0 ω)) + c K) ^ 2 ∂μ =
        (∫ ω, (X 0 ω - symTrunc K (X 0 ω)) ^ 2 ∂μ) +
          (∫ ω, 2 * c K * (X 0 ω - symTrunc K (X 0 ω)) ∂μ) + (∫ _ω, c K ^ 2 ∂μ) := by
      rw [← integral_add h1 h2, ← integral_add h12 (integrable_const _)]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      ring
    simp only [Pi.pow_apply]
    rw [hsub_eq, hint_eq, integral_const_mul, h_int_sub, integral_const, probReal_univ,
      smul_eq_mul]
    nlinarith [sq_nonneg (c K)]
  let vK : ℕ → ℝ := fun K ↦ ∑ h ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), autocovariance (XK K) μ h
  have hvK_nonneg : ∀ K, 0 ≤ vK K := fun K ↦
    (hXK_weak K).sum_Icc_autocovariance_nonneg_of_isMDependentProcess (hXK_mdep K)
  have hvK_tendsto : Tendsto vK atTop (𝓝 v) := by
    refine tendsto_finset_sum_real _ _ _ fun h _ ↦ ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let B : ℕ → ℝ := fun K ↦
      √(autocovariance (RK K) μ 0) * √(autocovariance X μ 0) +
        √(2 * autocovariance X μ 0 + 2 * autocovariance (RK K) μ 0) * √(autocovariance (RK K) μ 0)
    have hB : Tendsto B atTop (𝓝 0) := by
      have hsqrtR : Tendsto (fun K ↦ √(autocovariance (RK K) μ 0)) atTop (𝓝 0) := by
        simpa using Filter.Tendsto.sqrt hRK_var_tendsto
      have hfirst : Tendsto (fun K ↦ √(autocovariance (RK K) μ 0) * √(autocovariance X μ 0))
          atTop (𝓝 0) := by
        simpa using hsqrtR.mul_const (√(autocovariance X μ 0))
      have hfac : Tendsto (fun K ↦ √(2 * autocovariance X μ 0 + 2 * autocovariance (RK K) μ 0))
          atTop (𝓝 (√(2 * autocovariance X μ 0))) := by
        refine Filter.Tendsto.sqrt ?_
        simpa using (tendsto_const_nhds (x := 2 * autocovariance X μ 0)).add
          (hRK_var_tendsto.const_mul 2)
      have hsecond : Tendsto (fun K ↦
          √(2 * autocovariance X μ 0 + 2 * autocovariance (RK K) μ 0) *
            √(autocovariance (RK K) μ 0))
          atTop (𝓝 0) := by
        simpa using hfac.mul hsqrtR
      simpa [B] using hfirst.add hsecond
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun K ↦ ?_) hB
    rw [Real.norm_eq_abs, abs_sub_comm]
    have hdiff : autocovariance X μ h - autocovariance (XK K) μ h =
        cov[RK K h, X 0; μ] + cov[XK K h, RK K 0; μ] := by
      have hX_split : X h = XK K h + RK K h := by ext ω; simp [RK]
      have h0_split : X 0 = XK K 0 + RK K 0 := by ext ω; simp [RK]
      rw [autocovariance_apply, autocovariance_apply, hX_split, h0_split,
        covariance_add_left (hXK_mem K h) (hRK_mem K h) ((hXK_mem K 0).add (hRK_mem K 0)),
        covariance_add_right (hXK_mem K h) (hXK_mem K 0) (hRK_mem K 0)]
      ring
    rw [hdiff]
    have hXK_var_le :
        Var[XK K h; μ] ≤ 2 * autocovariance X μ 0 + 2 * autocovariance (RK K) μ 0 := by
      have hsplit : XK K h = X h - RK K h := by ext ω; simp [RK]
      rw [hsplit, variance_sub (hmem h) (hRK_mem K h)]
      have hcs := abs_covariance_le_sqrt_variance (hmem h) (hRK_mem K h)
      have hneg := (neg_le_abs _).trans hcs
      have h1 : 2 * (√Var[X h; μ] * √Var[RK K h; μ]) ≤ Var[X h; μ] + Var[RK K h; μ] := by
        have hsq := sq_nonneg (√Var[X h; μ] - √Var[RK K h; μ])
        rw [sub_sq, Real.sq_sqrt (variance_nonneg _ _), Real.sq_sqrt (variance_nonneg _ _)] at hsq
        linarith
      rw [← hX.autocovariance_zero_eq_variance h, ← (hRK_weak K).autocovariance_zero_eq_variance h]
        at h1 hneg ⊢
      linarith
    calc |cov[RK K h, X 0; μ] + cov[XK K h, RK K 0; μ]|
        ≤ |cov[RK K h, X 0; μ]| + |cov[XK K h, RK K 0; μ]| := abs_add_le _ _
      _ ≤ √Var[RK K h; μ] * √Var[X 0; μ] + √Var[XK K h; μ] * √Var[RK K 0; μ] :=
          add_le_add (abs_covariance_le_sqrt_variance (hRK_mem K h) (hmem 0))
            (abs_covariance_le_sqrt_variance (hXK_mem K h) (hRK_mem K 0))
      _ ≤ B K := by
          dsimp only [B]
          rw [← (hRK_weak K).autocovariance_zero_eq_variance h,
            ← (hRK_weak K).autocovariance_zero_eq_variance 0,
            ← hX.autocovariance_zero_eq_variance 0]
          gcongr
  let SN : ℕ → Ω → ℝ := fun N ω ↦ (Real.sqrt N)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), X t ω
  refine TendstoInDistribution.mk
    (fun N ↦ ((memLp_finset_sum_fun _ fun t _ ↦ hmem t).const_mul _).aemeasurable)
    aemeasurable_id ?_
  have hmap_id :
      (Measure.map (id : ℝ → ℝ) (gaussianReal (0 : ℝ) (Real.toNNReal v))).toProbabilityMeasure =
      (gaussianReal (0 : ℝ) (Real.toNNReal v)).toProbabilityMeasure :=
    Subtype.ext Measure.map_id
  rw [hmap_id]
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun θ ↦ ?_
  rw [Metric.tendsto_nhds]
  intro η hη
  let tailErr : ℕ → ℝ := fun K ↦
    |θ| * √(((2 * m + 1 : ℕ) : ℝ) * autocovariance (RK K) μ 0)
  have htailErr : Tendsto tailErr atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun K ↦ √(((2 * m + 1 : ℕ) : ℝ) * autocovariance (RK K) μ 0))
        atTop (𝓝 0) := by
      simpa using Filter.Tendsto.sqrt (hRK_var_tendsto.const_mul ((2 * m + 1 : ℕ) : ℝ))
    simpa [tailErr] using hsqrt.const_mul |θ|
  have hgauss_cf_lim : charFun (gaussianReal (0 : ℝ) (Real.toNNReal v)) θ =
      Complex.exp (-(v : ℂ) * (θ : ℂ) ^ 2 / 2) := by
    rw [charFun_gaussianReal, Real.coe_toNNReal v hv]; simp [neg_div]
  have hgauss_cf : Tendsto (fun K ↦ charFun (gaussianReal (0 : ℝ) (Real.toNNReal (vK K))) θ) atTop
      (𝓝 (charFun (gaussianReal (0 : ℝ) (Real.toNNReal v)) θ)) := by
    rw [hgauss_cf_lim]
    have hcont : Continuous fun x : ℝ ↦ Complex.exp (-(x : ℂ) * (θ : ℂ) ^ 2 / 2) := by fun_prop
    have hlim := (hcont.tendsto v).comp hvK_tendsto
    refine hlim.congr fun K ↦ ?_
    rw [charFun_gaussianReal, Real.coe_toNNReal _ (hvK_nonneg K)]
    simp [neg_div]
  simp only [Measure.coe_toProbabilityMeasure]
  rw [hgauss_cf_lim] at hgauss_cf ⊢
  obtain ⟨K0, hK0⟩ := eventually_atTop.mp
    (((tendsto_order.mp htailErr).2 (η / 3) (by positivity)).and
      ((Metric.tendsto_nhds.mp hgauss_cf) (η / 3) (by positivity)))
  obtain ⟨hK0_tail, hK0_gauss⟩ := hK0 K0 le_rfl
  have hK0_clt := tendstoInDistribution_inv_sqrt_mul_sum_Icc_of_isMDependentProcess_of_bound
    (hXK_stat K0) (hXK_mdep K0) (hXK_mean K0) (hXK_bound K0)
  have hK0_cf := TendstoInDistribution.tendsto_charFun hK0_clt θ
  rw [HasLaw.id.map_eq, charFun_gaussianReal, Real.coe_toNNReal _ (hvK_nonneg K0)] at hK0_cf
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub] at hK0_cf
  filter_upwards [(Metric.tendsto_nhds.mp hK0_cf) (η / 3) (by positivity)] with N hN_cf
  let SNK : Ω → ℝ := fun ω ↦ (Real.sqrt N)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), XK K0 t ω
  let TNK : Ω → ℝ := fun ω ↦ (Real.sqrt N)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), RK K0 t ω
  have hSN_mem : MemLp (SN N) 2 μ := (memLp_finset_sum_fun _ fun t _ ↦ hmem t).const_mul _
  have hSNK_mem : MemLp SNK 2 μ := (memLp_finset_sum_fun _ fun t _ ↦ hXK_mem K0 t).const_mul _
  have hTNK_mem : MemLp TNK 2 μ := (memLp_finset_sum_fun _ fun t _ ↦ hRK_mem K0 t).const_mul _
  have hdiff_cf : ‖charFun (μ.map (SN N)) θ - charFun (μ.map SNK) θ‖ ≤ tailErr K0 := by
    have hcont1 : Continuous fun x : ℝ ↦ (θ : ℂ) * (x : ℂ) * Complex.I := by fun_prop
    have hcont2 : Continuous fun x : ℝ ↦ (x : ℂ) * (θ : ℂ) * Complex.I := by fun_prop
    have hint1 : Integrable (fun ω ↦ Complex.exp ((θ : ℂ) * (SN N ω : ℂ) * Complex.I)) μ := by
      refine Integrable.of_bound
        ((Complex.continuous_exp.comp hcont1).aemeasurable.comp_aemeasurable
          hSN_mem.aemeasurable).aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
      rw [show (θ : ℂ) * (SN N ω : ℂ) * Complex.I = ((θ * SN N ω : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hint2 : Integrable (fun ω ↦ Complex.exp ((θ : ℂ) * (SNK ω : ℂ) * Complex.I)) μ := by
      refine Integrable.of_bound
        ((Complex.continuous_exp.comp hcont1).aemeasurable.comp_aemeasurable
          hSNK_mem.aemeasurable).aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
      rw [show (θ : ℂ) * (SNK ω : ℂ) * Complex.I = ((θ * SNK ω : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [charFun_apply_real θ, charFun_apply_real θ,
      integral_map hSN_mem.aemeasurable (by fun_prop),
      integral_map hSNK_mem.aemeasurable (by fun_prop),
      ← integral_sub hint1 hint2]
    simp_rw [mul_comm (θ : ℂ)]
    calc ‖∫ ω, (Complex.exp ((SN N ω : ℂ) * (θ : ℂ) * Complex.I) -
            Complex.exp ((SNK ω : ℂ) * (θ : ℂ) * Complex.I)) ∂μ‖
        ≤ ∫ ω, ‖Complex.exp ((SN N ω : ℂ) * (θ : ℂ) * Complex.I) -
            Complex.exp ((SNK ω : ℂ) * (θ : ℂ) * Complex.I)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, |θ| * |TNK ω| ∂μ := by
          have hae1 : AEStronglyMeasurable
              (fun ω ↦ Complex.exp ((SN N ω : ℂ) * (θ : ℂ) * Complex.I) -
                Complex.exp ((SNK ω : ℂ) * (θ : ℂ) * Complex.I)) μ :=
            (((Complex.continuous_exp.comp hcont2).aemeasurable.comp_aemeasurable
              hSN_mem.aemeasurable).sub
              ((Complex.continuous_exp.comp hcont2).aemeasurable.comp_aemeasurable
                hSNK_mem.aemeasurable)).aestronglyMeasurable
          refine integral_mono_ae (Integrable.of_bound hae1.norm 2 (.of_forall fun ω ↦ ?_))
            ((hTNK_mem.integrable one_le_two).norm.const_mul |θ|) (.of_forall fun ω ↦ ?_)
          · rw [Real.norm_eq_abs, abs_norm]
            calc ‖Complex.exp ((SN N ω : ℂ) * (θ : ℂ) * Complex.I) -
                    Complex.exp ((SNK ω : ℂ) * (θ : ℂ) * Complex.I)‖
                ≤ ‖Complex.exp ((SN N ω : ℂ) * (θ : ℂ) * Complex.I)‖ +
                    ‖Complex.exp ((SNK ω : ℂ) * (θ : ℂ) * Complex.I)‖ := norm_sub_le _ _
              _ = 1 + 1 := by
                  rw [show (SN N ω : ℂ) * (θ : ℂ) * Complex.I =
                      ((SN N ω * θ : ℝ) : ℂ) * Complex.I by
                    push_cast; ring, Complex.norm_exp_ofReal_mul_I,
                    show (SNK ω : ℂ) * (θ : ℂ) * Complex.I =
                      ((SNK ω * θ : ℝ) : ℂ) * Complex.I by
                    push_cast; ring, Complex.norm_exp_ofReal_mul_I]
              _ = 2 := by norm_num
          · dsimp only
            have hsplit : SN N ω = SNK ω + TNK ω := by
              dsimp only [SN, SNK, TNK, RK]
              rw [← mul_add, ← Finset.sum_add_distrib]
              congr 1
              refine Finset.sum_congr rfl fun t _ ↦ by ring
            have hexp : Complex.exp ((SN N ω : ℂ) * (θ : ℂ) * Complex.I) -
                Complex.exp ((SNK ω : ℂ) * (θ : ℂ) * Complex.I) =
                Complex.exp (((SNK ω * θ : ℝ) : ℂ) * Complex.I) *
                  (Complex.exp (((TNK ω * θ : ℝ) : ℂ) * Complex.I) - 1) := by
              rw [hsplit]; push_cast; rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; ring
            rw [hexp, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
              mul_comm (↑(TNK ω * θ)) Complex.I]
            exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := TNK ω * θ)).trans_eq
              (by rw [Real.norm_eq_abs, abs_mul, mul_comm])
      _ = |θ| * ∫ ω, |TNK ω| ∂μ := integral_const_mul _ _
      _ ≤ |θ| * √(∫ ω, TNK ω ^ 2 ∂μ) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hnonneg : 0 ≤ ∫ ω, (|TNK ω| - √(∫ ω', TNK ω' ^ 2 ∂μ)) ^ 2 ∂μ :=
            integral_nonneg fun _ ↦ sq_nonneg _
          let s : ℝ := √(∫ ω', TNK ω' ^ 2 ∂μ)
          have hs2 : s ^ 2 = ∫ ω', TNK ω' ^ 2 ∂μ :=
            Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
          have hexp : (fun ω ↦ (|TNK ω| - s) ^ 2) =
              fun ω ↦ (TNK ω ^ 2 - 2 * s * |TNK ω|) + s ^ 2 := by
            ext ω; rw [← sq_abs (TNK ω)]; ring
          have hti1 : Integrable (fun ω ↦ TNK ω ^ 2) μ := hTNK_mem.integrable_sq
          have hti2 : Integrable (fun ω ↦ 2 * s * |TNK ω|) μ :=
            (hTNK_mem.integrable one_le_two).norm.const_mul _
          have hti12 : Integrable (fun ω ↦ TNK ω ^ 2 - 2 * s * |TNK ω|) μ := hti1.sub hti2
          rw [hexp, integral_add hti12 (integrable_const _), integral_sub hti1 hti2,
            integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul, hs2]
            at hnonneg
          rcases eq_or_lt_of_le (Real.sqrt_nonneg (∫ ω', TNK ω' ^ 2 ∂μ)) with hs0 | hs_pos
          · have h0 : ∫ ω', TNK ω' ^ 2 ∂μ = 0 := by
              rw [← hs2]; dsimp only [s]; rw [← hs0]; ring
            have hae : (fun ω ↦ TNK ω ^ 2) =ᵐ[μ] 0 :=
              (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hTNK_mem.integrable_sq).mp h0
            have hae' : (fun ω ↦ |TNK ω|) =ᵐ[μ] 0 :=
              hae.mono fun ω hω ↦ abs_eq_zero.mpr (sq_eq_zero_iff.mp hω)
            rw [integral_congr_ae hae']
            simp only [Pi.zero_apply, integral_zero]
            exact hs0.le
          · change 0 < s at hs_pos
            change ∫ ω, |TNK ω| ∂μ ≤ s
            nlinarith [hs2]
      _ ≤ tailErr K0 := by
          dsimp only [tailErr]
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (abs_nonneg _)
          have hTNK_mean : ∫ ω, TNK ω ∂μ = 0 := by
            dsimp only [TNK]
            rw [integral_const_mul,
              integral_finset_sum_eq_zero _ (fun t _ ↦ (hRK_mem K0 t).integrable one_le_two)
                (fun t _ ↦ hRK_mean K0 t), mul_zero]
          have hv0 : Var[TNK; μ] = ∫ ω, TNK ω ^ 2 ∂μ := by
            rw [variance_eq_sub hTNK_mem, hTNK_mean]; simp
          rw [← hv0]
          cases N with
          | zero =>
            have h0 : TNK = 0 := by ext ω; simp [TNK]
            rw [h0, variance_zero]
            exact mul_nonneg (by positivity) (autocovariance_zero_nonneg (RK K0) μ)
          | succ n =>
            have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
            dsimp only [TNK]
            rw [variance_const_mul, inv_pow, Real.sq_sqrt hn_pos.le]
            have h1 : (1 : ℤ) + ((n + 1 : ℕ) : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) := by omega
            have hvar_le := (hRK_weak K0).variance_sum_Icc_le_of_isMDependentProcess
              (hRK_mdep K0) 1 (n + 1)
            rw [h1] at hvar_le
            have hsum_rk :
                (fun ω ↦ ∑ t ∈ Finset.Icc (1 : ℤ) ((n + 1 : ℕ) : ℤ), (X t ω - XK K0 t ω)) =
                ∑ t ∈ Finset.Icc (1 : ℤ) ((n + 1 : ℕ) : ℤ), RK K0 t := by
              ext ω; simp [RK]
            rw [hsum_rk]
            calc (((n + 1 : ℕ) : ℝ))⁻¹ *
                  Var[∑ t ∈ Finset.Icc (1 : ℤ) ((n + 1 : ℕ) : ℤ), RK K0 t; μ]
                ≤ (((n + 1 : ℕ) : ℝ))⁻¹ *
                    (((2 * m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * autocovariance (RK K0) μ 0) :=
                  mul_le_mul_of_nonneg_left hvar_le (inv_nonneg.mpr hn_pos.le)
              _ = ((2 * m + 1 : ℕ) : ℝ) * autocovariance (RK K0) μ 0 := by
                  field_simp [hn_pos.ne']
  rw [dist_eq_norm]
  calc ‖charFun (μ.map (SN N)) θ - Complex.exp (-(v : ℂ) * (θ : ℂ) ^ 2 / 2)‖
      ≤ ‖charFun (μ.map (SN N)) θ - charFun (μ.map SNK) θ‖ +
          ‖charFun (μ.map SNK) θ - Complex.exp (-(vK K0 : ℂ) * (θ : ℂ) ^ 2 / 2)‖ +
          ‖Complex.exp (-(vK K0 : ℂ) * (θ : ℂ) ^ 2 / 2) -
            Complex.exp (-(v : ℂ) * (θ : ℂ) ^ 2 / 2)‖ := by
        have htri := norm_add_le
          ((charFun (μ.map (SN N)) θ - charFun (μ.map SNK) θ) +
            (charFun (μ.map SNK) θ - Complex.exp (-(vK K0 : ℂ) * (θ : ℂ) ^ 2 / 2)))
          (Complex.exp (-(vK K0 : ℂ) * (θ : ℂ) ^ 2 / 2) -
            Complex.exp (-(v : ℂ) * (θ : ℂ) ^ 2 / 2))
        have htri2 := norm_add_le (charFun (μ.map (SN N)) θ - charFun (μ.map SNK) θ)
          (charFun (μ.map SNK) θ - Complex.exp (-(vK K0 : ℂ) * (θ : ℂ) ^ 2 / 2))
        have heq : (charFun (μ.map (SN N)) θ - charFun (μ.map SNK) θ) +
            (charFun (μ.map SNK) θ - Complex.exp (-(vK K0 : ℂ) * (θ : ℂ) ^ 2 / 2)) +
            (Complex.exp (-(vK K0 : ℂ) * (θ : ℂ) ^ 2 / 2) -
              Complex.exp (-(v : ℂ) * (θ : ℂ) ^ 2 / 2)) =
            charFun (μ.map (SN N)) θ - Complex.exp (-(v : ℂ) * (θ : ℂ) ^ 2 / 2) := by ring
        rw [heq] at htri
        linarith
    _ < η / 3 + η / 3 + η / 3 := by
        have h1 : tailErr K0 < η / 3 := by
          simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ tailErr K0 by
            dsimp only [tailErr]; positivity)] using hK0_tail
        have h2 :
            ‖charFun (μ.map SNK) θ - Complex.exp (-(vK K0 : ℂ) * (θ : ℂ) ^ 2 / 2)‖ < η / 3 := by
          simpa only [dist_eq_norm, SNK, neg_mul, neg_div] using hN_cf
        have h3 : ‖Complex.exp (-(vK K0 : ℂ) * (θ : ℂ) ^ 2 / 2) -
            Complex.exp (-(v : ℂ) * (θ : ℂ) ^ 2 / 2)‖ < η / 3 := by
          simpa only [dist_eq_norm, charFun_gaussianReal, Real.coe_toNNReal _ (hvK_nonneg K0),
            Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, neg_mul, neg_div] using hK0_gauss
        linarith
    _ = η := by ring

end StationaryMDependentCLT

/-! ### 2. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Standardized partial sums of `maOneCoordProcess` on `ℤ → Bool` converge in distribution to
`gaussianReal 0 4`. -/
theorem tendstoInDistribution_inv_sqrt_mul_sum_Icc_maOneCoordProcess :
    TendstoInDistribution
      (fun N : ℕ ↦ fun ω ↦ (Real.sqrt N)⁻¹ *
        ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), maOneCoordProcess t ω)
      atTop (id : ℝ → ℝ) (fun _ ↦ Measure.infinitePi (Function.const ℤ fairCoinMeasure))
      (gaussianReal (0 : ℝ) (4 : ℝ≥0)) := by
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_Icc_of_isMDependentProcess
    isIntStationaryProcess_maOneCoordProcess isMDependentProcess_maOneCoordProcess
    (isWeaklyStationary_maOneCoordProcess.memLp 0) (integral_maOneCoordProcess 0)
  have hv_eq : Real.toNNReal
      (∑ h ∈ Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ),
        autocovariance maOneCoordProcess
          (Measure.infinitePi (Function.const ℤ fairCoinMeasure)) h) =
      (4 : ℝ≥0) := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _
      (isWeaklyStationary_maOneCoordProcess.sum_Icc_autocovariance_nonneg_of_isMDependentProcess
        isMDependentProcess_maOneCoordProcess)]
    have hIcc : Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ) = {-1, 0, 1} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, isWeaklyStationary_maOneCoordProcess.autocovariance_neg 1,
      isWeaklyStationary_maOneCoordProcess.autocovariance_zero_eq_variance 0,
      variance_maOneCoordProcess 0, autocovariance_apply, cov_maOneCoordProcess_one_zero]
    norm_num
  rwa [hv_eq] at hclt

/-- Positive `[Nontrivial]` non-vacuity witness for the stationary $m$-dependent CLT: on
`ℤ → Bool`, `maOneCoordProcess` is strictly stationary and strictly `1`-dependent (not
`0`-dependent) with limiting variance `4 > 0` and Gaussian limit `gaussianReal 0 4`. -/
theorem exists_nontrivial_mDependentCLT_witness :
    Nontrivial (ℤ → Bool) ∧ Nontrivial ℝ ∧
      ∃ (μ : Measure (ℤ → Bool)) (X : ℤ → (ℤ → Bool) → ℝ) (_ : IsProbabilityMeasure μ),
        IsIntStationaryProcess X μ ∧
        IsMDependentProcess X μ 1 ∧
        ¬ IsMDependentProcess X μ 0 ∧
        (∑ h ∈ Finset.Icc (-1 : ℤ) 1, autocovariance X μ h) = 4 ∧
        TendstoInDistribution
          (fun N : ℕ ↦ fun ω ↦ (Real.sqrt N)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), X t ω)
          atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal (0 : ℝ) (4 : ℝ≥0)) := by
  refine ⟨inferInstance, inferInstance,
    Measure.infinitePi (Function.const ℤ fairCoinMeasure), maOneCoordProcess,
    instIsProbabilityMeasureInfinitePiFairCoinMeasure, isIntStationaryProcess_maOneCoordProcess,
    isMDependentProcess_maOneCoordProcess, not_isMDependentProcess_zero_maOneCoordProcess,
    ?_, tendstoInDistribution_inv_sqrt_mul_sum_Icc_maOneCoordProcess⟩
  have hIcc : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, isWeaklyStationary_maOneCoordProcess.autocovariance_neg 1,
    isWeaklyStationary_maOneCoordProcess.autocovariance_zero_eq_variance 0,
    variance_maOneCoordProcess 0, autocovariance_apply, cov_maOneCoordProcess_one_zero]
  norm_num

/-- Sharpness witness on `Bool`: the constant-in-time Rademacher process $Z_t(b) = \pm 1$ under
`fairCoinMeasure` is strictly stationary, centered, and unit-variance, yet fails
`IsMDependentProcess Z fairCoinMeasure m` for every $m \in \mathbb{N}$ and fails to converge in
distribution to `gaussianReal 0 v` for every $v \in \mathbb{R}_{\ge 0}$. -/
theorem exists_nontrivial_isIntStationary_nonGaussian_without_mDependence :
    Nontrivial Bool ∧
      ∃ (Z : ℤ → Bool → ℝ),
        IsIntStationaryProcess Z fairCoinMeasure ∧
        IsWeaklyStationary Z fairCoinMeasure ∧
        (∫ b, Z 0 b ∂fairCoinMeasure = 0) ∧
        (Var[Z 0; fairCoinMeasure] = 1) ∧
        (∀ m : ℕ, ¬ IsMDependentProcess Z fairCoinMeasure m) ∧
        (∀ v : ℝ≥0, ¬ TendstoInDistribution
          (fun N : ℕ ↦ fun b ↦ (Real.sqrt N)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), Z t b)
          atTop (id : ℝ → ℝ) (fun _ ↦ fairCoinMeasure) (gaussianReal (0 : ℝ) v)) := by
  let Z : ℤ → Bool → ℝ := fun _ b ↦ if b then 1 else -1
  have hmeas : ∀ t : ℤ, Measurable (Z t) := fun _ ↦ Measurable.of_discrete
  have hstat : IsIntStationaryProcess Z fairCoinMeasure := by
    rw [isIntStationaryProcess_iff]
    refine ⟨fun t ↦ (hmeas t).aemeasurable, ⟨measurable_intShift, ?_⟩⟩
    have hfix : (intShift ℝ) ∘ (fun b t ↦ Z t b) = fun b t ↦ Z t b := by
      ext b t; simp [Z, intShift_apply]
    rw [Measure.map_map measurable_intShift (Measurable.of_eval hmeas), hfix]
  have hL2 : MemLp (Z 0) 2 fairCoinMeasure :=
    MemLp.of_bound (hmeas 0).aestronglyMeasurable 1
      (ae_of_all _ fun b ↦ by cases b <;> norm_num [Z])
  have hweak : IsWeaklyStationary Z fairCoinMeasure := hstat.isWeaklyStationary hL2
  have hmean : ∫ b, Z 0 b ∂fairCoinMeasure = 0 := by
    rw [integral_fairCoinMeasure]; norm_num [Z]
  have hvar : Var[Z 0; fairCoinMeasure] = 1 := by
    rw [variance_eq_sub hL2, hmean]
    simp only [zero_pow two_ne_zero, sub_zero]
    rw [integral_fairCoinMeasure]
    norm_num [Z]
  have hnot_mdep : ∀ m : ℕ, ¬ IsMDependentProcess Z fairCoinMeasure m := by
    intro m hm
    have hcov := hm.cov_eq_zero_of_lt (hweak.memLp ((m : ℤ) + 1)) (hweak.memLp 0)
      (by rw [sub_zero, abs_of_pos (by omega : (0 : ℤ) < (m : ℤ) + 1)]; omega)
    have hcov1 : cov[Z ((m : ℤ) + 1), Z 0; fairCoinMeasure] = 1 := by
      have heq : Z ((m : ℤ) + 1) = Z 0 := rfl
      rw [heq, covariance_self (hmeas 0).aemeasurable, hvar]
    rw [hcov1] at hcov
    exact one_ne_zero hcov
  refine ⟨inferInstance, Z, hstat, hweak, hmean, hvar, hnot_mdep, fun v hclt ↦ ?_⟩
  have hcf := TendstoInDistribution.tendsto_charFun hclt 1
  rw [HasLaw.id.map_eq, charFun_gaussianReal] at hcf
  simp only [Complex.ofReal_zero, Complex.ofReal_one, one_pow, mul_one, mul_zero] at hcf
  have hint_bool : ∀ g : Bool → ℂ,
      ∫ b, g b ∂fairCoinMeasure = (1 / 2 : ℂ) * g true + (1 / 2 : ℂ) * g false := by
    intro g
    have h1 : ∫ b, g b ∂fairCoinMeasure =
        (∫ b, RCLike.ofReal (g b).re ∂fairCoinMeasure) +
          (∫ b, RCLike.ofReal (g b).im * Complex.I ∂fairCoinMeasure) := by
      have hdecomp : g = fun b ↦ RCLike.ofReal (g b).re + RCLike.ofReal (g b).im * Complex.I := by
        ext b; exact (Complex.re_add_im (g b)).symm
      calc ∫ b, g b ∂fairCoinMeasure
          = ∫ b, (RCLike.ofReal (g b).re +
              RCLike.ofReal (g b).im * Complex.I) ∂fairCoinMeasure := by
            conv_lhs => rw [hdecomp]
        _ = (∫ b, RCLike.ofReal (g b).re ∂fairCoinMeasure) +
              (∫ b, RCLike.ofReal (g b).im * Complex.I ∂fairCoinMeasure) :=
              integral_add Integrable.of_finite (Integrable.of_finite.mul_const _)
    rw [h1, integral_ofReal, integral_mul_const, integral_ofReal,
      integral_fairCoinMeasure, integral_fairCoinMeasure]
    calc (((1 / 2 * (g true).re + 1 / 2 * (g false).re : ℝ) : ℂ) +
          ((1 / 2 * (g true).im + 1 / 2 * (g false).im : ℝ) : ℂ) * Complex.I)
        = (1 / 2 : ℂ) * ((g true).re + (g true).im * Complex.I) +
            (1 / 2 : ℂ) * ((g false).re + (g false).im * Complex.I) := by
          push_cast; ring
      _ = (1 / 2 : ℂ) * g true + (1 / 2 : ℂ) * g false := by
          rw [Complex.re_add_im, Complex.re_add_im]
  have hcf_cos : ∀ N : ℕ, 1 ≤ N →
      charFun (fairCoinMeasure.map
        (fun b ↦ (Real.sqrt N)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), Z t b)) 1 =
      (Real.cos (Real.sqrt N) : ℂ) := by
    intro N hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hsum_eq : (fun b ↦ (Real.sqrt N)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), Z t b) =
        fun b ↦ Real.sqrt N * Z 0 b := by
      ext b
      have hZ_const : ∀ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), Z t b = Z 0 b := fun _ _ ↦ rfl
      rw [Finset.sum_congr rfl hZ_const, Finset.sum_const, Int.card_Icc]
      have hcard : ((N : ℤ) + 1 - 1).toNat = N := by omega
      have hmul_sqrt : (Real.sqrt N)⁻¹ * (N : ℝ) = Real.sqrt N := by
        calc (Real.sqrt N)⁻¹ * (N : ℝ)
            = (Real.sqrt N)⁻¹ * (Real.sqrt N * Real.sqrt N) := by
                rw [Real.mul_self_sqrt hN_pos.le]
          _ = ((Real.sqrt N)⁻¹ * Real.sqrt N) * Real.sqrt N := by ring
          _ = 1 * Real.sqrt N := by rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr hN_pos).ne']
          _ = Real.sqrt N := one_mul _
      rw [hcard, nsmul_eq_mul, ← mul_assoc, hmul_sqrt]
    rw [hsum_eq, charFun_apply_real 1, integral_map (by fun_prop) (by fun_prop), hint_bool]
    simp only [Z, ite_true, mul_one, Complex.ofReal_mul, Complex.ofReal_one]
    norm_num
    rw [show -((Real.sqrt N : ℂ) * Complex.I) = (-(Real.sqrt N : ℂ)) * Complex.I by ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  have hcos_tendsto : Tendsto (fun N : ℕ ↦ Real.cos (Real.sqrt N)) atTop
      (𝓝 (Real.exp (-(v : ℝ) / 2))) := by
    have hre := (Complex.continuous_re.tendsto _).comp hcf
    have hre_lim : (Complex.exp (0 * Complex.I - ((v : ℝ) : ℂ) / 2)).re =
        Real.exp (-(v : ℝ) / 2) := by
      rw [zero_mul, zero_sub, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_neg,
        Complex.exp_ofReal_re, neg_div]
    rw [hre_lim] at hre
    refine hre.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN1
    simp [hcf_cos N hN1, Complex.cos_ofReal_re]
  have hpos_lim : 0 < Real.exp (-(v : ℝ) / 2) := Real.exp_pos _
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_order.mp hcos_tendsto).1 0 hpos_lim)
  let x : ℝ := (2 * (M : ℝ) + 3) * Real.pi
  have hx_ge : 3 * Real.pi ≤ x := by
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith [Nat.cast_nonneg (α := ℝ) M]
  have hx1_nonneg : 0 ≤ x - 1 / 2 := by linarith [Real.two_le_pi]
  let N : ℕ := ⌈(x - 1 / 2) ^ 2⌉₊
  have hN_ge_M : M ≤ N := by
    have hM_le : (M : ℝ) ≤ (x - 1 / 2) ^ 2 := by
      have hpi : 2 ≤ Real.pi := Real.two_le_pi
      nlinarith [Nat.cast_nonneg (α := ℝ) M]
    exact Nat.le_ceil _ |> fun h ↦ by exact_mod_cast hM_le.trans h
  have hN_lo : (x - 1 / 2) ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hN_hi : (N : ℝ) ≤ (x + 1 / 2) ^ 2 := by
    have h1 : (N : ℝ) ≤ (x - 1 / 2) ^ 2 + 1 := (Nat.ceil_lt_add_one (sq_nonneg _)).le
    have hpi : 2 ≤ Real.pi := Real.two_le_pi
    nlinarith
  have hsqrt_lo : x - 1 / 2 ≤ Real.sqrt N := by
    rw [← Real.sqrt_sq hx1_nonneg]
    exact Real.sqrt_le_sqrt hN_lo
  have hsqrt_hi : Real.sqrt N ≤ x + 1 / 2 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ x + 1 / 2)]
    exact Real.sqrt_le_sqrt hN_hi
  have hcos_neg : Real.cos (Real.sqrt N) < 0 := by
    have hper : Real.cos (Real.sqrt N) =
        Real.cos (Real.sqrt N - ((M + 1 : ℕ) : ℝ) * (2 * Real.pi)) := by
      rw [Real.cos_sub_nat_mul_two_pi]
    rw [hper]
    refine Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_
    · dsimp only [x] at hsqrt_lo
      push_cast at hsqrt_lo ⊢
      linarith [Real.two_le_pi]
    · dsimp only [x] at hsqrt_hi
      push_cast at hsqrt_hi ⊢
      linarith [Real.two_le_pi]
  linarith [hM N hN_ge_M]

end Witnesses

end ProbabilityTheory
