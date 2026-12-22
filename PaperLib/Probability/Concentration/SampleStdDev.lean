module

public import PaperLib.Statistics.Sufficiency.CochranSampleMean
public import Mathlib.Probability.Moments.Basic

import PaperLib.Probability.LogSobolev.Entropy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Sample Standard Deviation Upper-Tail, Lower-Tail, and Two-Sided Concentration

This module establishes finite-sample exponential and quantile concentration inequalities for the
Bessel-corrected sample variance `sampleSumSqDev Y / (|ι| - 1)` and sample standard deviation
`√(sampleSumSqDev Y / (|ι| - 1))` of mutually independent identically distributed bounded random
variables, following Maurer and Pontil (2009) and Boucheron, Lugosi, and Massart (in Lean with
standard axioms).

## Main declarations

- `ProbabilityTheory.mgf_sampleSumSqDev_div_sub_variance_le`: right-tail sub-gamma
  moment-generating function bound for `sampleSumSqDev Y / (|ι| - 1) - variance (Y i₀) μ` of
  bounded i.i.d. random variables.
- `ProbabilityTheory.measureReal_sqrt_sampleSumSqDev_div_sub_sqrt_variance_gt_le_exp_two`,
  `ProbabilityTheory.measureReal_sqrt_sampleSumSqDev_div_sub_sqrt_variance_gt_le_exp`,
  `ProbabilityTheory.measureReal_sqrt_sampleSumSqDev_div_gt_sqrt_variance_le`:
  Maurer--Pontil exponential and quantile upper-tail concentration inequalities for the sample
  standard deviation of bounded i.i.d. random variables.
- `ProbabilityTheory.measureReal_sqrt_variance_sub_sqrt_sampleSumSqDev_div_gt_le_exp`,
  `ProbabilityTheory.measureReal_sqrt_sampleSumSqDev_div_add_lt_sqrt_variance_le`:
  Maurer--Pontil exponential and quantile lower-tail concentration inequalities for the sample
  standard deviation via the self-bounding entropy method.
- `ProbabilityTheory.measureReal_abs_sqrt_sampleSumSqDev_div_sub_sqrt_variance_gt_le_exp`,
  `ProbabilityTheory.measureReal_abs_sqrt_sampleSumSqDev_div_sub_sqrt_variance_gt_quantile_le`:
  two-sided exponential and quantile concentration inequalities for the sample standard deviation.
- `ProbabilityTheory.exists_nontrivial_sampleStdDev_twoSided_witness`: `[Nontrivial]`
  Rademacher product witness on `Fin 2 → ℝ`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Clamped sum of squares, leave-one-out identities, and expectation -/

section ClampedAndExpectation

private def unitClamp (y : ℝ) : ℝ := max 0 (min y 1)

private lemma measurable_unitClamp : Measurable unitClamp :=
  measurable_const.max (measurable_id.min measurable_const)

private lemma unitClamp_mem_Icc (y : ℝ) : unitClamp y ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_right y 1)⟩

private lemma unitClamp_eq_of_mem_Icc {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : unitClamp y = y := by
  dsimp only [unitClamp]; rw [min_eq_left hy.2, max_eq_right hy.1]

private noncomputable def clampedSS (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  sampleSumSqDev (fun i ↦ unitClamp (x i))

private lemma clampedSS_props {n : ℕ} (hn : 2 ≤ n) :
    Measurable (clampedSS n) ∧ (∀ x, 0 ≤ clampedSS n x) ∧ (∀ x, clampedSS n x ≤ (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcm : Measurable (fun x : Fin n → ℝ ↦ fun i : Fin n ↦ unitClamp (x i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_unitClamp.comp (measurable_pi_apply i)
  refine ⟨measurable_sampleSumSqDev.comp hcm,
    fun x ↦ sampleSumSqDev_nonneg _, fun x ↦ ?_⟩
  have hmean_mem : sampleMean (fun i ↦ unitClamp (x i)) ∈ Icc (0 : ℝ) 1 := by
    rw [sampleMean_apply, Fintype.card_fin]
    refine ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ (unitClamp_mem_Icc (x i)).1) hn_pos.le,
      (div_le_one hn_pos).mpr ?_⟩
    calc ∑ i : Fin n, unitClamp (x i) ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ (unitClamp_mem_Icc (x i)).2
      _ = (n : ℝ) := by simp
  rw [clampedSS, sampleSumSqDev_apply]
  calc ∑ i : Fin n, (unitClamp (x i) - sampleMean (fun j ↦ unitClamp (x j))) ^ 2
      ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        have habs : |unitClamp (x i) - sampleMean (fun j ↦ unitClamp (x j))| ≤ 1 :=
          abs_le.mpr ⟨by linarith [(unitClamp_mem_Icc (x i)).1, hmean_mem.2],
            by linarith [(unitClamp_mem_Icc (x i)).2, hmean_mem.1]⟩
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) habs
    _ = (n : ℝ) := by simp

private lemma leaveOneOut_ss_identities {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) (k : Fin n) :
    let m_k : ℝ := (∑ j ∈ Finset.univ.erase k, x j) / ((n : ℝ) - 1)
    let W_k : ℝ := ∑ j ∈ Finset.univ.erase k, (x j - m_k) ^ 2
    sampleSumSqDev x - W_k = ((n : ℝ) - 1) / (n : ℝ) * (x k - m_k) ^ 2 ∧
      sampleSumSqDev x - W_k = (n : ℝ) / ((n : ℝ) - 1) * (x k - sampleMean x) ^ 2 := by
  intro m_k W_k
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hcard_erase : ((Finset.univ.erase k).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  set S_k : ℝ := ∑ j ∈ Finset.univ.erase k, x j
  have hS_split : ∑ i : Fin n, x i = x k + S_k :=
    (Finset.add_sum_erase Finset.univ x (Finset.mem_univ k)).symm
  have hm_eq : sampleMean x - m_k = (x k - m_k) / (n : ℝ) := by
    rw [sampleMean_apply, Fintype.card_fin, hS_split]
    dsimp only [m_k]
    field_simp [hn_pos.ne', hn1_pos.ne']; ring
  have hxk_eq : x k - sampleMean x = (((n : ℝ) - 1) / (n : ℝ)) * (x k - m_k) := by
    rw [show x k - sampleMean x = (x k - m_k) - (sampleMean x - m_k) by ring, hm_eq]
    field_simp [hn_pos.ne']
  have hsum_zero : ∑ j ∈ Finset.univ.erase k, (x j - m_k) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_erase]
    dsimp only [m_k]
    rw [mul_div_cancel₀ _ hn1_pos.ne', sub_self]
  have hW_split : sampleSumSqDev x = (x k - sampleMean x) ^ 2 +
      ∑ j ∈ Finset.univ.erase k, (x j - sampleMean x) ^ 2 := by
    rw [sampleSumSqDev_apply]
    exact (Finset.add_sum_erase Finset.univ
      (fun i ↦ (x i - sampleMean x) ^ 2) (Finset.mem_univ k)).symm
  have hshift : ∑ j ∈ Finset.univ.erase k, (x j - sampleMean x) ^ 2 =
      W_k + ((n : ℝ) - 1) * (sampleMean x - m_k) ^ 2 := by
    have hexp : ∀ j : Fin n, (x j - sampleMean x) ^ 2 =
        (x j - m_k) ^ 2 - 2 * (sampleMean x - m_k) * (x j - m_k) +
          (sampleMean x - m_k) ^ 2 := fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_zero,
      mul_zero, sub_zero, Finset.sum_const, nsmul_eq_mul, hcard_erase]
    rfl
  have h1 : sampleSumSqDev x - W_k = ((n : ℝ) - 1) / (n : ℝ) * (x k - m_k) ^ 2 := by
    rw [hW_split, hshift, hxk_eq, hm_eq]; field_simp [hn_pos.ne']; ring
  exact ⟨h1, by rw [h1, hxk_eq]; field_simp [hn_pos.ne', hn1_pos.ne']⟩

private noncomputable def clampedLOOMean (n : ℕ) (k : Fin n) (x : Fin n → ℝ) : ℝ :=
  (∑ j ∈ Finset.univ.erase k, unitClamp (x j)) / ((n : ℝ) - 1)

private noncomputable def clampedLOOSS (n : ℕ) (k : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.erase k, (unitClamp (x j) - clampedLOOMean n k x) ^ 2

private lemma clampedLOO_props {n : ℕ} (hn : 2 ≤ n) :
    let b : ℝ := ((n : ℝ) - 1) / (n : ℝ)
    let Δ : Fin n → (Fin n → ℝ) → ℝ := fun k x ↦ clampedSS n x - clampedLOOSS n k x
    0 < b ∧ b ≤ 1 ∧
    (∀ (k : Fin n) (x : Fin n → ℝ) (y : ℝ),
      clampedLOOSS n k (Function.update x k y) = clampedLOOSS n k x) ∧
    (∀ k x, 0 ≤ Δ k x ∧ Δ k x ≤ b ∧
      Δ k x = (n : ℝ) / ((n : ℝ) - 1) *
        (unitClamp (x k) - sampleMean (fun i ↦ unitClamp (x i))) ^ 2) ∧
    (∀ x, ∑ k : Fin n, Δ k x = (1 / b) * clampedSS n x) ∧
    (∀ k, Measurable (Δ k)) := by
  intro b Δ
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hb_pos : 0 < b := div_pos hn1_pos hn_pos
  have hb_le_one : b ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
  have hW_loo_upd : ∀ (k : Fin n) (x : Fin n → ℝ) (y : ℝ),
      clampedLOOSS n k (Function.update x k y) = clampedLOOSS n k x := fun k x y ↦ by
    have hm : clampedLOOMean n k (Function.update x k y) = clampedLOOMean n k x := by
      dsimp only [clampedLOOMean]; congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    dsimp only [clampedLOOSS]; rw [hm]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hΔ_props : ∀ k x, 0 ≤ Δ k x ∧ Δ k x ≤ b ∧
      Δ k x = (n : ℝ) / ((n : ℝ) - 1) *
        (unitClamp (x k) - sampleMean (fun i ↦ unitClamp (x i))) ^ 2 := fun k x ↦ by
    obtain ⟨h1, h2'⟩ := leaveOneOut_ss_identities hn (fun i ↦ unitClamp (x i)) k
    have hm_mem : clampedLOOMean n k x ∈ Icc (0 : ℝ) 1 := by
      dsimp only [clampedLOOMean]
      refine ⟨div_nonneg (Finset.sum_nonneg fun j _ ↦ (unitClamp_mem_Icc (x j)).1) hn1_pos.le,
        (div_le_one hn1_pos).mpr ?_⟩
      calc ∑ j ∈ Finset.univ.erase k, unitClamp (x j)
          ≤ ∑ _j ∈ Finset.univ.erase k, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ (unitClamp_mem_Icc (x j)).2
        _ = (n : ℝ) - 1 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤
                n), Nat.cast_one]
    have hsq_le : (unitClamp (x k) - clampedLOOMean n k x) ^ 2 ≤ 1 := by
      have habs : |unitClamp (x k) - clampedLOOMean n k x| ≤ 1 := abs_le.mpr
        ⟨by linarith [(unitClamp_mem_Icc (x k)).1, hm_mem.2],
          by linarith [(unitClamp_mem_Icc (x k)).2, hm_mem.1]⟩
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) habs
    refine ⟨?_, ?_, h2'⟩
    · rw [show Δ k x = b * (unitClamp (x k) - clampedLOOMean n k x) ^ 2 from h1]
      exact mul_nonneg hb_pos.le (sq_nonneg _)
    · rw [show Δ k x = b * (unitClamp (x k) - clampedLOOMean n k x) ^ 2 from h1]; nlinarith
  have hsum_Δ : ∀ x, ∑ k : Fin n, Δ k x = (1 / b) * clampedSS n x := fun x ↦ by
    calc ∑ k : Fin n, Δ k x
        = (n : ℝ) / ((n : ℝ) - 1) * clampedSS n x := by
          simp_rw [fun k ↦ (hΔ_props k x).2.2, ← Finset.mul_sum, clampedSS, sampleSumSqDev_apply]
      _ = (1 / b) * clampedSS n x := by dsimp only [b]; field_simp [hn_pos.ne', hn1_pos.ne']
  have hΔ_meas : ∀ k, Measurable (Δ k) := fun k ↦ by
    have hcm : Measurable (fun x : Fin n → ℝ ↦ fun i : Fin n ↦ unitClamp (x i)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_unitClamp.comp (measurable_pi_apply i)
    have hmean : Measurable (sampleMean : (Fin n → ℝ) → ℝ) :=
      (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).div_const _
    rw [show Δ k = fun x ↦ (n : ℝ) / ((n : ℝ) - 1) *
        (unitClamp (x k) - sampleMean (fun i ↦ unitClamp (x i))) ^ 2 from
      funext fun x ↦ (hΔ_props k x).2.2]
    exact measurable_const.mul
      (((measurable_unitClamp.comp (measurable_pi_apply k)).sub (hmean.comp hcm)).pow_const 2)
  exact ⟨hb_pos, hb_le_one, hW_loo_upd, hΔ_props, hsum_Δ, hΔ_meas⟩

private lemma integral_sampleSumSqDev_eq_mul_variance
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ι → Ω → ℝ} (i₀ : ι)
    (h_indep : iIndepFun Y μ) (h_ident : ∀ i, IdentDistrib (Y i) (Y i₀) μ μ)
    (hL2 : MemLp (Y i₀) 2 μ) :
    ∫ ω, sampleSumSqDev (fun i ↦ Y i ω) ∂μ =
      ((Fintype.card ι : ℝ) - 1) * variance (Y i₀) μ := by
  classical
  let _ : Nonempty ι := ⟨i₀⟩
  let n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  set m : ℝ := ∫ ω, Y i₀ ω ∂μ
  have hL2_i : ∀ i, MemLp (Y i) 2 μ := fun i ↦ (h_ident i).symm.memLp_snd hL2
  have hint_i : ∀ i, Integrable (Y i) μ := fun i ↦ (hL2_i i).integrable one_le_two
  have hmean_i : ∀ i, ∫ ω, Y i ω ∂μ = m := fun i ↦ (h_ident i).integral_eq
  have hvar_i : ∀ i, variance (Y i) μ = variance (Y i₀) μ := fun i ↦ (h_ident i).variance_eq
  have hsq_int_i : ∀ i, Integrable (fun ω ↦ (Y i ω - m) ^ 2) μ := fun i ↦
    ((hL2_i i).sub (memLp_const m)).integrable_sq
  have hint_sq_i : ∀ i, ∫ ω, (Y i ω - m) ^ 2 ∂μ = variance (Y i₀) μ := fun i ↦ by
    rw [← hmean_i i, ← variance_eq_integral (hL2_i i).aestronglyMeasurable.aemeasurable, hvar_i i]
  let S : Ω → ℝ := fun ω ↦ ∑ i, Y i ω
  have hS_L2 : MemLp S 2 μ := by
    have hsum : ∀ s : Finset ι, MemLp (fun ω ↦ ∑ i ∈ s, Y i ω) 2 μ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hL2_i a).add ih
    exact hsum Finset.univ
  let M : Ω → ℝ := fun ω ↦ sampleMean (fun i ↦ Y i ω)
  have hM_eq : M = fun ω ↦ n⁻¹ * S ω := funext fun ω ↦ by
    dsimp only [M, S]; rw [sampleMean_apply, div_eq_inv_mul]
  have hM_L2 : MemLp M 2 μ := by
    rw [hM_eq]; exact hS_L2.const_mul n⁻¹
  have hM_mean : ∫ ω, M ω ∂μ = m := by
    rw [hM_eq, integral_const_mul]
    simp_rw [S, integral_finsetSum _ fun i _ ↦ hint_i i, hmean_i]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
    field_simp [hn_pos.ne']
  have hM_sq_int : Integrable (fun ω ↦ (M ω - m) ^ 2) μ :=
    (hM_L2.sub (memLp_const m)).integrable_sq
  have hvar_S : variance S μ = n * variance (Y i₀) μ := by
    rw [show variance S μ = variance (fun ω ↦ ∑ i, Y i ω) μ from rfl,
      variance_fun_sum hL2_i]
    have hrow : ∀ i : ι, ∑ j : ι, cov[Y i, Y j; μ] = variance (Y i₀) μ := fun i ↦ by
      rw [Finset.sum_eq_single i
        (fun j _ hj ↦ (h_indep.indepFun hj.symm).covariance_eq_zero (hL2_i i) (hL2_i j))
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
      rw [covariance_self (hL2_i i).aestronglyMeasurable.aemeasurable, hvar_i i]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rfl
  have hM_sq_val : n * ∫ ω, (M ω - m) ^ 2 ∂μ = variance (Y i₀) μ := by
    rw [← hM_mean, ← variance_eq_integral hM_L2.aestronglyMeasurable.aemeasurable,
      hM_eq, variance_const_mul, hvar_S]
    field_simp [hn_pos.ne']
  have hdecomp : (fun ω ↦ sampleSumSqDev (fun i ↦ Y i ω)) =
      fun ω ↦ (∑ i, (Y i ω - m) ^ 2) - n * (M ω - m) ^ 2 := funext fun ω ↦ by
    have h := sum_sq_sub_const_eq_sampleSumSqDev_add (fun i ↦ Y i ω) m
    dsimp only [M, n]; linarith
  rw [hdecomp, integral_sub (integrable_finsetSum _ fun i _ ↦ hsq_int_i i)
      (hM_sq_int.const_mul n),
    integral_finsetSum _ fun i _ ↦ hsq_int_i i, integral_const_mul, hM_sq_val]
  simp_rw [hint_sq_i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change n * variance (Y i₀) μ - variance (Y i₀) μ = (n - 1) * variance (Y i₀) μ
  ring

private lemma clampedSS_ae_and_integral {n : ℕ} (hn : 2 ≤ n) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : ∀ᵐ y ∂ν, y ∈ Icc (0 : ℝ) 1) :
    let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ ν
    clampedSS n =ᵐ[P] (sampleSumSqDev : (Fin n → ℝ) → ℝ) ∧
      ∫ x, clampedSS n x ∂P = ((n : ℝ) - 1) * variance id ν := by
  intro P
  have hn_pos : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hn_pos⟩
  have hWc_ae : clampedSS n =ᵐ[P] (sampleSumSqDev : (Fin n → ℝ) → ℝ) := by
    have hcoord : ∀ i : Fin n, ∀ᵐ x ∂P, unitClamp (x i) = x i := fun i ↦
      (measurePreserving_eval (fun _ : Fin n ↦ ν) i).quasiMeasurePreserving.ae
        (hν.mono fun _ hy ↦ unitClamp_eq_of_mem_Icc hy)
    filter_upwards [(ae_all_iff (ι := Fin n)).mpr hcoord] with x hx
    change sampleSumSqDev (fun i ↦ unitClamp (x i)) = sampleSumSqDev x
    congr 1; exact funext hx
  refine ⟨hWc_ae, ?_⟩
  rw [integral_congr_ae hWc_ae]
  have hcoord_indep : iIndepFun (fun i (x : Fin n → ℝ) ↦ x i) P :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hcoord_ident : ∀ i : Fin n,
      IdentDistrib (fun x : Fin n → ℝ ↦ x i) (fun x : Fin n → ℝ ↦ x i₀) P P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply i₀).aemeasurable, by
      rw [(measurePreserving_eval (fun _ : Fin n ↦ ν) i).map_eq,
        (measurePreserving_eval (fun _ : Fin n ↦ ν) i₀).map_eq]⟩
  have hL2_id : MemLp (id : ℝ → ℝ) 2 ν :=
    MemLp.of_bound aestronglyMeasurable_id 1 (hν.mono fun y hy ↦ by
      rw [Real.norm_eq_abs, id_eq, abs_le]; exact ⟨by linarith [hy.1], hy.2⟩)
  have hL2_0 : MemLp (fun x : Fin n → ℝ ↦ x i₀) 2 P :=
    hL2_id.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ ν) i₀)
  have hvar_eq : variance (fun x : Fin n → ℝ ↦ x i₀) P = variance id ν :=
    IdentDistrib.variance_eq ⟨(measurable_pi_apply i₀).aemeasurable, aemeasurable_id, by
      rw [Measure.map_id]
      exact (measurePreserving_eval (fun _ : Fin n ↦ ν) i₀).map_eq⟩
  have hint := integral_sampleSumSqDev_eq_mul_variance i₀ hcoord_indep hcoord_ident hL2_0
  simpa [Fintype.card_fin, hvar_eq] using hint

private lemma iid_unitRescale_props {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ι → Ω → ℝ} {a b : ℝ}
    (i₀ : ι) (hab : a < b) (h_indep : iIndepFun Y μ)
    (h_ident : ∀ i, IdentDistrib (Y i) (Y i₀) μ μ)
    (h_mem : ∀ᵐ ω ∂μ, Y i₀ ω ∈ Icc a b) :
    let ν : Measure ℝ := μ.map (fun ω ↦ (Y i₀ ω - a) / (b - a))
    let Φ : Ω → (Fin (Fintype.card ι) → ℝ) :=
      fun ω k ↦ (Y ((Fintype.equivFin ι).symm k) ω - a) / (b - a)
    IsProbabilityMeasure ν ∧ (∀ᵐ y ∂ν, y ∈ Icc (0 : ℝ) 1) ∧ AEMeasurable Φ μ ∧
      μ.map Φ = Measure.pi (fun _ : Fin (Fintype.card ι) ↦ ν) ∧
      variance (Y i₀) μ = (b - a) ^ 2 * variance id ν ∧
      (∀ ω, sampleSumSqDev (fun i ↦ Y i ω) = (b - a) ^ 2 * sampleSumSqDev (Φ ω)) := by
  intro ν Φ
  let φ : ℝ → ℝ := fun y ↦ (y - a) / (b - a)
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hba : 0 < b - a := sub_pos.mpr hab
  have hφ_meas : Measurable φ := (measurable_id.sub measurable_const).div_const (b - a)
  let Z : ι → Ω → ℝ := fun i ω ↦ (Y i ω - a) / (b - a)
  have hY_meas : ∀ i, AEMeasurable (Y i) μ := fun i ↦ (h_ident i).aemeasurable_fst
  have hZ_meas : ∀ i, AEMeasurable (Z i) μ := fun i ↦ hφ_meas.comp_aemeasurable (hY_meas i)
  have hZ_indep : iIndepFun Z μ := h_indep.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)
  have hZ_ident : ∀ i, IdentDistrib (Z i) (Z i₀) μ μ := fun i ↦ (h_ident i).comp hφ_meas
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [show ν = μ.map (Z i₀) from rfl, Measure.map_apply_of_aemeasurable (hZ_meas i₀)
      MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hν_mem : ∀ᵐ y ∂ν, y ∈ Icc (0 : ℝ) 1 := by
    have hpre : ∀ᵐ ω ∂μ, Z i₀ ω ∈ Icc (0 : ℝ) 1 := h_mem.mono fun ω hω ↦
      ⟨div_nonneg (sub_nonneg.mpr hω.1) hba.le, (div_le_one hba).mpr (by linarith [hω.2])⟩
    exact (ae_map_iff (hZ_meas i₀) measurableSet_Icc).mpr hpre
  have hΦ_meas : AEMeasurable Φ μ := aemeasurable_pi_iff.mpr fun k ↦ hZ_meas (e k)
  have hΦ_map : μ.map Φ = Measure.pi (fun _ : Fin (Fintype.card ι) ↦ ν) := by
    have hind_e : iIndepFun (fun k : Fin (Fintype.card ι) ↦ Z (e k)) μ :=
      hZ_indep.precomp e.injective
    have hmap := (iIndepFun_iff_map_fun_eq_pi_map
      (fun k : Fin (Fintype.card ι) ↦ hZ_meas (e k))).mp hind_e
    rw [show Φ = fun ω k ↦ Z (e k) ω from rfl, hmap]
    exact congrArg Measure.pi (funext fun k ↦ (hZ_ident (e k)).map_eq)
  have hvar_Z : variance (Y i₀) μ = (b - a) ^ 2 * variance id ν := by
    have h1 : variance id ν = variance (Z i₀) μ :=
      IdentDistrib.variance_eq ⟨aemeasurable_id, hZ_meas i₀, by simp [ν, Z]⟩
    rw [h1]
    have hZeq : Z i₀ = fun ω ↦ (b - a)⁻¹ * Y i₀ ω + (-(a / (b - a))) :=
      funext fun ω ↦ by dsimp only [Z]; field_simp [hba.ne']; ring
    rw [hZeq, variance_add_const ((hY_meas i₀).aestronglyMeasurable.const_mul _),
      variance_const_mul]
    field_simp [hba.ne']
  have hss_samp : ∀ ω, sampleSumSqDev (fun i ↦ Y i ω) =
      (b - a) ^ 2 * sampleSumSqDev (Φ ω) := fun ω ↦ by
    rw [show sampleSumSqDev (Φ ω) = sampleSumSqDev (fun i ↦ Z i ω) from
      sampleSumSqDev_comp_equiv e (fun i ↦ Z i ω)]
    have hZeq : (fun i ↦ Z i ω) = fun i ↦ (b - a)⁻¹ * (Y i ω + (-a)) :=
      funext fun i ↦ by dsimp only [Z]; field_simp [hba.ne']; ring
    rw [hZeq, sampleSumSqDev_const_mul, sampleSumSqDev_add_const]
    field_simp [hba.ne']
  exact ⟨hν_prob, hν_mem, hΦ_meas, hΦ_map, hvar_Z, hss_samp⟩

private lemma ae_const_of_ae_mem_Icc_self {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ι → Ω → ℝ} {a : ℝ} (i₀ : ι)
    (h_ident : ∀ i, IdentDistrib (Y i) (Y i₀) μ μ)
    (h_mem : ∀ᵐ ω ∂μ, Y i₀ ω ∈ Icc a a) :
    variance (Y i₀) μ = 0 ∧ ∀ᵐ ω ∂μ, ∀ i : ι, Y i ω = a := by
  have hconst₀ : Y i₀ =ᵐ[μ] fun _ ↦ a := h_mem.mono fun ω hω ↦ le_antisymm hω.2 hω.1
  have hvar0 : variance (Y i₀) μ = 0 := by
    rw [variance_congr hconst₀,
      show (fun _ : Ω ↦ a) = (fun _ : Ω ↦ (0 : ℝ) + a) by ext; simp,
      variance_add_const aestronglyMeasurable_const]
    exact variance_zero μ
  have hYi : ∀ i : ι, ∀ᵐ ω ∂μ, Y i ω = a := fun i ↦
    ((h_ident i).symm.ae_mem_snd measurableSet_Icc h_mem).mono
      fun _ hω ↦ le_antisymm hω.2 hω.1
  exact ⟨hvar0, (ae_all_iff (ι := ι)).mpr hYi⟩

end ClampedAndExpectation

/-! ### 2. Shared coordinate-update entropy bound, Herbst ODE, and sub-gamma MGF bound -/

section EntropyAndSubGamma

private lemma exp_neg_add_sub_one_le_sq_div_two {z : ℝ} (hz : 0 ≤ z) :
    Real.exp (-z) + z - 1 ≤ z ^ 2 / 2 := by
  let g : ℝ → ℝ := fun u ↦ u ^ 2 / 2 - (Real.exp (-u) + u - 1)
  have hd : ∀ u : ℝ, HasDerivAt g (u + Real.exp (-u) - 1) u := fun u ↦ by
    have h1d : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) u u := by
      simpa using ((hasDerivAt_id u).pow 2).div_const 2
    have h2d : HasDerivAt (fun x : ℝ ↦ Real.exp (-x) + x - 1) (-Real.exp (-u) + 1) u :=
      ((by simpa using (hasDerivAt_id u).neg.exp :
        HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u).add
        (hasDerivAt_id u)).sub_const 1
    exact (h1d.sub h2d).congr_deriv (by ring)
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ ↦ (hd u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt)
      (fun u _ ↦ by rw [(hd u).deriv]; linarith [Real.add_one_le_exp (-u)])
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hz hz
  have hg0 : g 0 = 0 := by simp [g]
  dsimp only [g] at h0 hg0; linarith

private lemma integrable_exp_mul_and_mul_log {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} {M : ℝ} (c : ℝ)
    (hf_meas : Measurable f) (hf_nn : ∀ ω, 0 ≤ f ω) (hf_le : ∀ ω, f ω ≤ M) :
    let g : Ω → ℝ := fun ω ↦ Real.exp (c * f ω)
    Integrable g μ ∧ Integrable (fun ω ↦ g ω * Real.log (g ω)) μ := by
  intro g
  obtain ⟨ω₀, -⟩ := (ae_of_all μ fun _ ↦ True.intro).exists
  have hM_nn : 0 ≤ M := (hf_nn ω₀).trans (hf_le ω₀)
  have hg_meas : Measurable g := (hf_meas.const_mul c).exp
  have hg_le : ∀ ω, g ω ≤ Real.exp (|c| * M) := fun ω ↦
    Real.exp_le_exp.mpr ((le_abs_self _).trans (by
      rw [abs_mul, abs_of_nonneg (hf_nn ω)]
      exact mul_le_mul_of_nonneg_left (hf_le ω) (abs_nonneg c)))
  refine ⟨Integrable.of_bound hg_meas.aestronglyMeasurable (Real.exp (|c| * M))
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hg_le ω), ?_⟩
  rw [show (fun ω ↦ g ω * Real.log (g ω)) = fun ω ↦ c * (f ω * g ω) from
    funext fun ω ↦ by dsimp only [g]; rw [Real.log_exp]; ring]
  exact (Integrable.of_bound (hf_meas.mul hg_meas).aestronglyMeasurable
    (M * Real.exp (|c| * M)) (ae_of_all _ fun ω ↦ by
      change ‖f ω * g ω‖ ≤ M * Real.exp (|c| * M)
      rw [Real.norm_of_nonneg (mul_nonneg (hf_nn ω) (Real.exp_nonneg _))]
      exact mul_le_mul (hf_le ω) (hg_le ω) (Real.exp_nonneg _) hM_nn)).const_mul c

private lemma integral_entropy_update_exp_le {n : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {Wc W_loo : (Fin n → ℝ) → ℝ} {M b c K : ℝ} (k : Fin n)
    (hWc_meas : Measurable Wc) (hWc_nn : ∀ x, 0 ≤ Wc x) (hWc_le : ∀ x, Wc x ≤ M)
    (hW_loo_upd : ∀ x y, W_loo (Function.update x k y) = W_loo x)
    (hΔ_meas : Measurable (fun x ↦ Wc x - W_loo x))
    (hΔ_nn : ∀ x, 0 ≤ Wc x - W_loo x) (hΔ_le : ∀ x, Wc x - W_loo x ≤ b)
    (hquad : ∀ u, Real.exp (-(c * (Wc u - W_loo u))) + c * (Wc u - W_loo u) - 1 ≤
      K * (Wc u - W_loo u)) :
    let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ ν
    let g : (Fin n → ℝ) → ℝ := fun x ↦ Real.exp (c * Wc x)
    ∫ x, ν.entropy (fun y ↦ g (Function.update x k y)) ∂P ≤
      K * ∫ x, g x * (Wc x - W_loo x) ∂P := by
  intro P g
  obtain ⟨x₀, -⟩ := (ae_of_all P fun _ ↦ True.intro).exists
  have hb_nn : 0 ≤ b := (hΔ_nn x₀).trans (hΔ_le x₀)
  let Δ : (Fin n → ℝ) → ℝ := fun x ↦ Wc x - W_loo x
  have hg_meas : Measurable g := (hWc_meas.const_mul c).exp
  have hg_le : ∀ x, g x ≤ Real.exp (|c| * M) := fun x ↦
    Real.exp_le_exp.mpr ((le_abs_self _).trans (by
      rw [abs_mul, abs_of_nonneg (hWc_nn x)]
      exact mul_le_mul_of_nonneg_left (hWc_le x) (abs_nonneg c)))
  obtain ⟨hg_int, hglog_int⟩ := integrable_exp_mul_and_mul_log P c hWc_meas hWc_nn hWc_le
  have hterm_int : Integrable (fun x ↦ g x * Δ x) P :=
    Integrable.of_bound (hg_meas.mul hΔ_meas).aestronglyMeasurable (Real.exp (|c| * M) * b)
      (ae_of_all _ fun x ↦ by
        change ‖g x * Δ x‖ ≤ Real.exp (|c| * M) * b
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hΔ_nn x))]
        exact mul_le_mul (hg_le x) (hΔ_le x) (hΔ_nn x) (Real.exp_nonneg _))
  have hlhs_int : Integrable (fun x ↦ ν.entropy (fun y ↦ g (Function.update x k y))) P :=
    (TauCeti.integrable_entropyAlong (fun _ : Fin n ↦ ν)
      hg_int.aestronglyMeasurable hglog_int k).congr
      (ae_of_all _ fun x ↦ TauCeti.entropyAlong_def _ _ _ _)
  let H : (Fin n → ℝ) × ℝ → ℝ :=
    fun p ↦ g (Function.update p.1 k p.2) * Δ (Function.update p.1 k p.2)
  have hmp := TauCeti.measurePreserving_update_prod_pi (fun _ : Fin n ↦ ν) k
  have hH_int : Integrable H (P.prod ν) := hmp.integrable_comp_of_integrable hterm_int
  have hpt : ∀ x, ν.entropy (fun y ↦ g (Function.update x k y)) ≤ K * ∫ y, H (x, y) ∂ν :=
    fun x ↦ by
    obtain ⟨hgy_int, hgylog_int⟩ := integrable_exp_mul_and_mul_log ν c
      (f := fun y ↦ Wc (Function.update x k y)) (hWc_meas.comp (measurable_update x))
      (fun y ↦ hWc_nn (Function.update x k y)) (fun y ↦ hWc_le (Function.update x k y))
    have hdef_le := Measure.entropy_le_integral_entropyDefect (μ := ν)
      (g := fun y ↦ g (Function.update x k y))
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hgy_int hgylog_int
      (t := Real.exp (c * W_loo x)) (Real.exp_pos _)
    have hHy_int : Integrable (fun y ↦ H (x, y)) ν :=
      Integrable.of_bound
        ((hg_meas.comp (measurable_update x)).mul
          (hΔ_meas.comp (measurable_update x))).aestronglyMeasurable (Real.exp (|c| * M) * b)
        (ae_of_all _ fun y ↦ by
          change ‖g (Function.update x k y) * Δ (Function.update x k y)‖ ≤
            Real.exp (|c| * M) * b
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hΔ_nn _))]
          exact mul_le_mul (hg_le _) (hΔ_le _) (hΔ_nn _) (Real.exp_nonneg _))
    refine hdef_le.trans ((integral_mono (Measure.integrable_entropyDefect hgy_int hgylog_int _)
      (hHy_int.const_mul _) fun y ↦ ?_).trans_eq (integral_const_mul _ _))
    set u := Function.update x k y
    have hdef_eq : entropyDefect (Real.exp (c * W_loo x)) (g u) =
        g u * (Real.exp (-(c * Δ u)) + c * Δ u - 1) := by
      rw [entropyDefect_apply]
      dsimp only [g, Δ]; rw [Real.log_exp, Real.log_exp, ← hW_loo_upd x y]
      have hexp : Real.exp (c * Wc u) * Real.exp (-(c * (Wc u - W_loo u))) =
          Real.exp (c * W_loo u) := by rw [← Real.exp_add]; congr 1; ring
      linarith
    rw [hdef_eq]
    calc g u * (Real.exp (-(c * Δ u)) + c * Δ u - 1)
        ≤ g u * (K * Δ u) := mul_le_mul_of_nonneg_left (hquad u) (Real.exp_nonneg _)
      _ = K * H (x, y) := by dsimp only [H, u]; ring
  have hrhs_eq : ∫ x, (∫ y, H (x, y) ∂ν) ∂P = ∫ x, g x * Δ x ∂P := by
    rw [← integral_prod _ hH_int]
    have hmap : ∫ x, g x * Δ x ∂((P.prod ν).map (fun p ↦ Function.update p.1 k p.2)) =
        ∫ p, H p ∂(P.prod ν) :=
      integral_map (measurable_update' (a := k)).aemeasurable
        (by rw [hmp.map_eq]; exact hterm_int.aestronglyMeasurable)
    rw [← hmap, hmp.map_eq]
  calc ∫ x, ν.entropy (fun y ↦ g (Function.update x k y)) ∂P
      ≤ ∫ x, K * (∫ y, H (x, y) ∂ν) ∂P :=
        integral_mono hlhs_int (hH_int.integral_prod_left.const_mul _) hpt
    _ = K * ∫ x, g x * Δ x ∂P := by rw [integral_const_mul, hrhs_eq]

private lemma entropy_exp_clampedSS_le {n : ℕ} (hn : 2 ≤ n) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (c K : ℝ)
    (hquad : ∀ (k : Fin n) (u : Fin n → ℝ),
      Real.exp (-(c * (clampedSS n u - clampedLOOSS n k u))) +
        c * (clampedSS n u - clampedLOOSS n k u) - 1 ≤
          K * (clampedSS n u - clampedLOOSS n k u)) :
    let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ ν
    P.entropy (fun x ↦ Real.exp (c * clampedSS n x)) ≤
      (K / (((n : ℝ) - 1) / (n : ℝ))) *
        ∫ x, clampedSS n x * Real.exp (c * clampedSS n x) ∂P := by
  intro P
  let b : ℝ := ((n : ℝ) - 1) / (n : ℝ)
  let Δ : Fin n → (Fin n → ℝ) → ℝ := fun k x ↦ clampedSS n x - clampedLOOSS n k x
  obtain ⟨hWc_meas, hWc_nn, hWc_le⟩ := clampedSS_props hn
  obtain ⟨hb_pos, -, hW_loo_upd, hΔ_props, hsum_Δ, hΔ_meas⟩ := clampedLOO_props hn
  let g : (Fin n → ℝ) → ℝ := fun x ↦ Real.exp (c * clampedSS n x)
  have hg_meas : Measurable g := (hWc_meas.const_mul c).exp
  have hg_le : ∀ x, g x ≤ Real.exp (|c| * (n : ℝ)) := fun x ↦
    Real.exp_le_exp.mpr ((le_abs_self _).trans (by
      rw [abs_mul, abs_of_nonneg (hWc_nn x)]
      exact mul_le_mul_of_nonneg_left (hWc_le x) (abs_nonneg c)))
  obtain ⟨hg_int, hglog_int⟩ := integrable_exp_mul_and_mul_log P c hWc_meas hWc_nn hWc_le
  have hterm_int : ∀ k : Fin n, Integrable (fun x ↦ g x * Δ k x) P := fun k ↦
    Integrable.of_bound (hg_meas.mul (hΔ_meas k)).aestronglyMeasurable
      (Real.exp (|c| * (n : ℝ)) * b) (ae_of_all _ fun x ↦ by
        change ‖g x * Δ k x‖ ≤ Real.exp (|c| * (n : ℝ)) * b
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hΔ_props k x).1)]
        exact mul_le_mul (hg_le x) (hΔ_props k x).2.1 (hΔ_props k x).1 (Real.exp_nonneg _))
  have hsum_int : ∫ x, ∑ k : Fin n, g x * Δ k x ∂P =
      (1 / b) * ∫ x, clampedSS n x * g x ∂P := by
    calc ∫ x, ∑ k : Fin n, g x * Δ k x ∂P
        = ∫ x, (1 / b) * (clampedSS n x * g x) ∂P :=
          integral_congr_ae (ae_of_all _ fun x ↦ by
            dsimp only; rw [← Finset.mul_sum, hsum_Δ]; dsimp only [b]; ring)
      _ = (1 / b) * ∫ x, clampedSS n x * g x ∂P := integral_const_mul _ _
  calc P.entropy g
      ≤ ∑ k : Fin n, ∫ x, ν.entropy (fun y ↦ g (Function.update x k y)) ∂P := by
        simpa only [TauCeti.entropyAlong_def] using
          TauCeti.entropy_pi_le_sum_integral (fun _ : Fin n ↦ ν)
            (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hg_int.aestronglyMeasurable hglog_int
    _ ≤ ∑ k : Fin n, K * ∫ x, g x * Δ k x ∂P :=
        Finset.sum_le_sum fun k _ ↦ integral_entropy_update_exp_le k hWc_meas hWc_nn hWc_le
          (hW_loo_upd k) (hΔ_meas k) (fun x ↦ (hΔ_props k x).1) (fun x ↦ (hΔ_props k x).2.1)
          (hquad k)
    _ = K * ∫ x, ∑ k : Fin n, g x * Δ k x ∂P := by
        rw [← Finset.mul_sum, integral_finsetSum _ fun k _ ↦ hterm_int k]
    _ = (K / b) * ∫ x, clampedSS n x * g x ∂P := by
        rw [hsum_int, ← mul_assoc]; ring

private lemma entropy_exp_pos_clampedSS_le {n : ℕ} (hn : 2 ≤ n) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {s : ℝ} (hs : 0 < s) :
    let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ ν
    P.entropy (fun x ↦ Real.exp (s * clampedSS n x)) ≤
      s ^ 2 * ∫ x, Real.exp (s * clampedSS n x) * ((1 / 2 : ℝ) * clampedSS n x + 0) ∂P := by
  intro P
  let b : ℝ := ((n : ℝ) - 1) / (n : ℝ)
  have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  obtain ⟨-, -, -, hΔ_props, -, -⟩ := clampedLOO_props hn
  have h := entropy_exp_clampedSS_le (ν := ν) hn s (s ^ 2 * b / 2) fun k u ↦ by
    have h1 := exp_neg_add_sub_one_le_sq_div_two (mul_nonneg hs.le (hΔ_props k u).1)
    have hΔ_sq := mul_le_mul_of_nonneg_right (hΔ_props k u).2.1 (hΔ_props k u).1
    exact h1.trans (by nlinarith [sq_nonneg s])
  refine h.trans_eq ?_
  have hrhs : ∫ x, Real.exp (s * clampedSS n x) * ((1 / 2 : ℝ) * clampedSS n x + 0) ∂P =
      (1 / 2 : ℝ) * ∫ x, clampedSS n x * Real.exp (s * clampedSS n x) ∂P := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  rw [hrhs, ← mul_assoc]; congr 1; dsimp only [b]; field_simp [hn1]

private lemma mgf_sub_integral_le_of_entropy_exp_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {M a b t : ℝ} (hZ : Measurable Z) (hM : ∀ ω, |Z ω| ≤ M)
    (ha : 0 < a) (ht0 : 0 ≤ t) (hat : a * t < 1)
    (hent : ∀ lam : ℝ, 0 < lam → lam < 1 / a →
      P.entropy (fun ω ↦ Real.exp (lam * Z ω)) ≤
        lam ^ 2 * ∫ ω, Real.exp (lam * Z ω) * (a * Z ω + b) ∂P) :
    Integrable (fun ω ↦ Real.exp (t * (Z ω - ∫ y, Z y ∂P))) P ∧
      mgf (fun ω ↦ Z ω - ∫ y, Z y ∂P) P t ≤
        Real.exp ((2 * (a * (∫ y, Z y ∂P) + b)) * t ^ 2 / (2 * (1 - a * t))) := by
  obtain ⟨ω₀, -⟩ := (ae_of_all P fun _ ↦ True.intro).exists
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ω₀)
  set μZ : ℝ := ∫ y, Z y ∂P
  have hE_int : ∀ s : ℝ, Integrable (fun ω ↦ Real.exp (s * Z ω)) P := fun s ↦
    integrable_exp_mul_of_mem_Icc (a := -M) (b := M) hZ.aemeasurable
      (ae_of_all _ fun ω ↦ abs_le.mp (hM ω))
  have hexp_shift : ∀ s : ℝ, (fun ω ↦ Real.exp (s * (Z ω - μZ))) =
      fun ω ↦ Real.exp (-(s * μZ)) * Real.exp (s * Z ω) := fun s ↦
    funext fun ω ↦ by rw [← Real.exp_add]; congr 1; ring
  refine ⟨by rw [hexp_shift]; exact (hE_int t).const_mul _, ?_⟩
  rcases ht0.eq_or_lt with rfl | ht_pos
  · simp [mgf]
  have ht_lt : t < 1 / a := (lt_div_iff₀ ha).mpr (by linarith [show a * t < 1 from hat])
  let φ : ℝ → ℝ := fun s ↦ ∫ ω, Real.exp (s * Z ω) ∂P
  let F : ℝ → ℝ := fun s ↦ Real.log (φ s)
  have hφ_pos : ∀ s : ℝ, 0 < φ s := fun s ↦ integral_exp_pos (hE_int s)
  have hF_deriv : ∀ s : ℝ, HasDerivAt F ((∫ ω, Z ω * Real.exp (s * Z ω) ∂P) / φ s) s :=
    fun s ↦ (hasDerivAt_mgf (by simp [integrableExpSet, hE_int])).log (hφ_pos s).ne'
  let g : ℝ → ℝ := fun s ↦ F s / s - a * F s - b * s
  have hg_deriv : ∀ s ∈ Ioo (0 : ℝ) (1 / a),
      HasDerivAt g (((∫ ω, Z ω * Real.exp (s * Z ω) ∂P) / φ s * s - F s * 1) / s ^ 2 -
        a * ((∫ ω, Z ω * Real.exp (s * Z ω) ∂P) / φ s) - b) s := fun s hs ↦
    (((hF_deriv s).div (hasDerivAt_id s) hs.1.ne').sub ((hF_deriv s).const_mul a)).sub
      (by simpa using (hasDerivAt_id s).const_mul b)
  have hg_deriv_nonpos : ∀ s ∈ Ioo (0 : ℝ) (1 / a), deriv g s ≤ 0 := fun s hs ↦ by
    rw [(hg_deriv s hs).deriv]
    have hent_s := hent s hs.1 hs.2
    rw [Measure.entropy_def] at hent_s
    simp_rw [show ∀ ω, Real.exp (s * Z ω) * Real.log (Real.exp (s * Z ω)) =
      s * (Z ω * Real.exp (s * Z ω)) from fun ω ↦ by rw [Real.log_exp]; ring,
      integral_const_mul] at hent_s
    have hZE_int : Integrable (fun ω ↦ Z ω * Real.exp (s * Z ω)) P :=
      Integrable.of_bound (hZ.mul (hZ.const_mul s).exp).aestronglyMeasurable
        (M * Real.exp (|s| * M)) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
          exact mul_le_mul (hM ω) (Real.exp_le_exp.mpr ((le_abs_self _).trans
            (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM ω) (abs_nonneg s))))
            (Real.exp_nonneg _) hM0)
    have hrhs_eq : ∫ ω, Real.exp (s * Z ω) * (a * Z ω + b) ∂P =
        a * (∫ ω, Z ω * Real.exp (s * Z ω) ∂P) + b * φ s := by
      rw [show (fun ω ↦ Real.exp (s * Z ω) * (a * Z ω + b)) =
          fun ω ↦ a * (Z ω * Real.exp (s * Z ω)) + b * Real.exp (s * Z ω) from
        funext fun ω ↦ by ring, integral_add (hZE_int.const_mul a) ((hE_int s).const_mul b),
        integral_const_mul, integral_const_mul]
    rw [hrhs_eq] at hent_s
    set I : ℝ := ∫ ω, Z ω * Real.exp (s * Z ω) ∂P
    rw [show (I / φ s * s - F s * 1) / s ^ 2 - a * (I / φ s) - b =
        (s * I - φ s * F s - s ^ 2 * (a * I + b * φ s)) / (s ^ 2 * φ s) by
      field_simp [hs.1.ne', (hφ_pos s).ne']; ring]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg (sq_nonneg _) (hφ_pos s).le)
  have hg_anti : AntitoneOn g (Ioo 0 (1 / a)) :=
    antitoneOn_of_deriv_nonpos (convex_Ioo 0 (1 / a))
      (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ hg_deriv_nonpos s (interior_subset hs))
  have hF0 : F 0 = 0 := by simp [F, φ]
  have hderiv0 : HasDerivAt F μZ 0 := by simpa [φ, μZ] using hF_deriv 0
  have hdiv_tend : Tendsto (fun s ↦ F s / s) (𝓝[>] 0) (𝓝 μZ) :=
    ((hasDerivAt_iff_tendsto_slope.mp hderiv0).mono_left (nhdsWithin_mono (0 : ℝ)
      fun _ hs ↦ ne_of_gt hs)).congr fun s ↦ by simp [slope_def_field, hF0]
  have hF_tend : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    simpa [hF0] using hderiv0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hg_tend : Tendsto g (𝓝[>] 0) (𝓝 μZ) := by
    have hbs : Tendsto (fun s : ℝ ↦ b * s) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuousAt_id (x := (0 : ℝ))).const_mul b).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rw [show μZ = μZ - 0 - 0 by ring]
    exact (hdiv_tend.sub (by simpa using hF_tend.const_mul a)).sub hbs
  have hgt_le : g t ≤ μZ := ge_of_tendsto hg_tend <|
    eventually_of_mem (Ioo_mem_nhdsGT ht_pos) fun s hs ↦
      hg_anti ⟨hs.1, hs.2.trans ht_lt⟩ ⟨ht_pos, ht_lt⟩ hs.2.le
  have h1at : 0 < 1 - a * t := sub_pos.mpr hat
  have hFt_le : F t - t * μZ ≤ (a * μZ + b) * t ^ 2 / (1 - a * t) := by
    have hmt := mul_le_mul_of_nonneg_left hgt_le ht_pos.le
    rw [show t * g t = (1 - a * t) * F t - b * t ^ 2 by dsimp only [g]; field_simp [ht_pos.ne']]
      at hmt
    exact (le_div_iff₀ h1at).mpr (by nlinarith)
  rw [mgf, hexp_shift, integral_const_mul,
    show Real.exp (-(t * μZ)) * φ t = Real.exp (F t - t * μZ) by
      rw [Real.exp_sub, Real.exp_log (hφ_pos t), Real.exp_neg, div_eq_inv_mul]]
  exact Real.exp_le_exp.mpr (hFt_le.trans_eq (by field_simp [h1at.ne']))

private lemma mgf_clampedSS_sub_integral_le {n : ℕ} (hn : 2 ≤ n) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] {s : ℝ} (hs0 : 0 ≤ s) (hs1 : (1 / 2 : ℝ) * s < 1) :
    let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ ν
    Integrable (fun x ↦ Real.exp (s * (clampedSS n x - ∫ y, clampedSS n y ∂P))) P ∧
      mgf (fun x ↦ clampedSS n x - ∫ y, clampedSS n y ∂P) P s ≤
        Real.exp ((∫ y, clampedSS n y ∂P) * s ^ 2 / (2 * (1 - (1 / 2 : ℝ) * s))) := by
  intro P
  obtain ⟨hWc_meas, hWc_nn, hWc_le⟩ := clampedSS_props hn
  have h := mgf_sub_integral_le_of_entropy_exp_le hWc_meas
    (fun x ↦ by rw [abs_of_nonneg (hWc_nn x)]; exact hWc_le x)
    (a := 1 / 2) (b := 0) (by norm_num) hs0 hs1
    (fun lam hlam _ ↦ entropy_exp_pos_clampedSS_le (ν := ν) hn hlam)
  refine ⟨h.1, h.2.trans_eq ?_⟩
  congr 1; ring

/-- **Sub-gamma MGF bound for the Bessel-corrected sample variance**:
for mutually independent identically distributed random variables `(Y i)_{i ∈ ι}` (`2 ≤ |ι|`)
taking values almost surely in `[a, b]` (`a ≤ b`), and every `t ≥ 0` with
`((b - a) ^ 2 / (2 * (|ι| - 1))) * t < 1`, the centered sample variance
`ω ↦ sampleSumSqDev (fun i ↦ Y i ω) / (|ι| - 1) - variance (Y i₀) μ` has an integrable
exponential tilt and satisfies the right-tail sub-gamma MGF bound with variance factor
`(b - a) ^ 2 * variance (Y i₀) μ / (|ι| - 1)` and scale parameter `(b - a) ^ 2 / (2 * (|ι| - 1))`.
-/
theorem mgf_sampleSumSqDev_div_sub_variance_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ι → Ω → ℝ} {a b t : ℝ} (hcard : 2 ≤ Fintype.card ι) (i₀ : ι) (hab : a ≤ b)
    (ht0 : 0 ≤ t) (ht1 : ((b - a) ^ 2 / (2 * ((Fintype.card ι : ℝ) - 1))) * t < 1)
    (h_indep : iIndepFun Y μ) (h_ident : ∀ i, IdentDistrib (Y i) (Y i₀) μ μ)
    (h_mem : ∀ᵐ ω ∂μ, Y i₀ ω ∈ Icc a b) :
    Integrable (fun ω ↦ Real.exp (t * (sampleSumSqDev (fun i ↦ Y i ω) /
        ((Fintype.card ι : ℝ) - 1) - variance (Y i₀) μ))) μ ∧
      mgf (fun ω ↦ sampleSumSqDev (fun i ↦ Y i ω) /
          ((Fintype.card ι : ℝ) - 1) - variance (Y i₀) μ) μ t ≤
        Real.exp (((b - a) ^ 2 * variance (Y i₀) μ / ((Fintype.card ι : ℝ) - 1)) * t ^ 2 /
          (2 * (1 - ((b - a) ^ 2 / (2 * ((Fintype.card ι : ℝ) - 1))) * t))) := by
  have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hn1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by linarith
  rcases hab.eq_or_lt with rfl | hab_lt
  · obtain ⟨hvar0, hae_all⟩ := ae_const_of_ae_mem_Icc_self i₀ h_ident h_mem
    have hae_one : (fun ω ↦ Real.exp (t * (sampleSumSqDev (fun i ↦ Y i ω) /
        ((Fintype.card ι : ℝ) - 1) - variance (Y i₀) μ))) =ᵐ[μ] fun _ ↦ (1 : ℝ) :=
      hae_all.mono fun ω hω ↦ by
        have hconst : (fun i ↦ Y i ω) = fun _ : ι ↦ a := funext hω
        have hss0 : sampleSumSqDev (fun _ : ι ↦ a) = 0 :=
          (sampleSumSqDev_eq_zero_iff_eq _).mpr fun _ _ ↦ rfl
        dsimp only; rw [hconst, hss0, zero_div, hvar0, sub_self, mul_zero, Real.exp_zero]
    refine ⟨(integrable_const (1 : ℝ)).congr hae_one.symm, ?_⟩
    rw [mgf, integral_congr_ae hae_one, integral_const, probReal_univ, smul_eq_mul, mul_one]
    simp
  · obtain ⟨hν_prob, hν_mem, hΦ_meas, hΦ_map, hvar_Z, hss_samp⟩ :=
      iid_unitRescale_props i₀ hab_lt h_indep h_ident h_mem
    let n : ℕ := Fintype.card ι
    let ν : Measure ℝ := μ.map (fun ω ↦ (Y i₀ ω - a) / (b - a))
    let Φ : Ω → (Fin n → ℝ) := fun ω k ↦ (Y ((Fintype.equivFin ι).symm k) ω - a) / (b - a)
    let P : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ ν)
    obtain ⟨hWc_ae, hEWc⟩ := clampedSS_ae_and_integral (ν := ν) hcard hν_mem
    let α : ℝ := (b - a) ^ 2 / ((n : ℝ) - 1)
    have hα_pos : 0 < α := div_pos (pow_pos (sub_pos.mpr hab_lt) 2) hn1_pos
    let s : ℝ := α * t
    have hs0 : 0 ≤ s := mul_nonneg hα_pos.le ht0
    have hs1 : (1 / 2 : ℝ) * s < 1 := by
      have heq : (1 / 2 : ℝ) * s = ((b - a) ^ 2 / (2 * ((Fintype.card ι : ℝ) - 1))) * t := by
        dsimp only [s, α, n]; field_simp [hn1_pos.ne']
      rw [heq]; exact ht1
    obtain ⟨hWc_int, hWc_mgf⟩ := mgf_clampedSS_sub_integral_le hcard ν hs0 hs1
    let m : ℝ := ((n : ℝ) - 1) * variance id ν
    have hf_ae : (fun x ↦ Real.exp (s * (clampedSS n x - m))) =ᵐ[P]
        fun x ↦ Real.exp (s * (sampleSumSqDev x - m)) :=
      hWc_ae.mono fun x hx ↦ by dsimp only; rw [hx]
    have hW_meas_exp :
        AEStronglyMeasurable (fun x ↦ Real.exp (s * (sampleSumSqDev x - m))) (μ.map Φ) :=
      ((measurable_sampleSumSqDev.sub measurable_const).const_mul s |>.exp).aestronglyMeasurable
    have hW_int_map : Integrable (fun x ↦ Real.exp (s * (sampleSumSqDev x - m))) (μ.map Φ) := by
      rw [hΦ_map]
      change Integrable (fun x ↦ Real.exp (s * (sampleSumSqDev x - m))) P
      refine hWc_int.congr ?_
      filter_upwards [hf_ae] with x hx
      change Real.exp (s * (clampedSS n x - ∫ y, clampedSS n y ∂P)) =
        Real.exp (s * (sampleSumSqDev x - m))
      rw [show (∫ y, clampedSS n y ∂P) = m from hEWc]; exact hx
    have hcomp_int : Integrable (fun ω ↦ Real.exp (s * (sampleSumSqDev (Φ ω) - m))) μ :=
      (integrable_map_measure hW_meas_exp hΦ_meas).mp hW_int_map
    have hfn_eq : ∀ ω, s * (sampleSumSqDev (Φ ω) - m) =
        t * (sampleSumSqDev (fun i ↦ Y i ω) / ((Fintype.card ι : ℝ) - 1) -
          variance (Y i₀) μ) := fun ω ↦ by
      calc s * (sampleSumSqDev (Φ ω) - m)
          = t * (α * (sampleSumSqDev (Φ ω) - m)) := by dsimp only [s]; ring
        _ = t * ((b - a) ^ 2 * sampleSumSqDev (Φ ω) / ((Fintype.card ι : ℝ) - 1) -
              (b - a) ^ 2 * variance id ν) := by
            congr 1; dsimp only [α, m, n]; field_simp [hn1_pos.ne']
        _ = t * (sampleSumSqDev (fun i ↦ Y i ω) / ((Fintype.card ι : ℝ) - 1) -
              variance (Y i₀) μ) := by rw [← hss_samp ω, ← hvar_Z]
    have hint_out : Integrable (fun ω ↦ Real.exp (t * (sampleSumSqDev (fun i ↦ Y i ω) /
        ((Fintype.card ι : ℝ) - 1) - variance (Y i₀) μ))) μ :=
      hcomp_int.congr (ae_of_all _ fun ω ↦ congrArg Real.exp (hfn_eq ω))
    refine ⟨hint_out, ?_⟩
    have hmgf_eq : mgf (fun ω ↦ sampleSumSqDev (fun i ↦ Y i ω) /
          ((Fintype.card ι : ℝ) - 1) - variance (Y i₀) μ) μ t =
        mgf (fun x ↦ clampedSS n x - ∫ y, clampedSS n y ∂P) P s := by
      have hexp_comp : (fun ω ↦ Real.exp (t * (sampleSumSqDev (fun i ↦ Y i ω) /
            ((Fintype.card ι : ℝ) - 1) - variance (Y i₀) μ))) =
          fun ω ↦ (fun x ↦ Real.exp (s * (sampleSumSqDev x - m))) (Φ ω) :=
        funext fun ω ↦ congrArg Real.exp (hfn_eq ω).symm
      rw [mgf, hexp_comp, ← integral_map hΦ_meas hW_meas_exp, hΦ_map]
      change ∫ x, Real.exp (s * (sampleSumSqDev x - m)) ∂P =
        mgf (fun x ↦ clampedSS n x - ∫ y, clampedSS n y ∂P) P s
      rw [← integral_congr_ae hf_ae, mgf, show m = ∫ y, clampedSS n y ∂P from hEWc.symm]
    rw [hmgf_eq]
    refine hWc_mgf.trans_eq ?_
    congr 1
    rw [hEWc, hvar_Z]
    dsimp only [s, α, n]
    field_simp [hn1_pos.ne']
    ring

end EntropyAndSubGamma

/-! ### 3. Bennett-phi self-bounding entropy and upper/lower tail reductions -/

section TailReductions

private noncomputable def bennettPhi_aux (u : ℝ) : ℝ := Real.exp u - u - 1

private lemma bennettPhi_aux_nonneg {u : ℝ} : 0 ≤ bennettPhi_aux u := by
  dsimp only [bennettPhi_aux]; linarith [Real.add_one_le_exp u]

private lemma bennettPhi_aux_mul_le_sq {c v : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hv : 0 ≤ v) :
    bennettPhi_aux (c * v) ≤ c ^ 2 * bennettPhi_aux v := by
  let k : ℝ → ℝ := fun u ↦ c * (Real.exp u - 1) - (Real.exp (c * u) - 1)
  have hk_deriv : ∀ u : ℝ, HasDerivAt k (c * (Real.exp u - Real.exp (c * u))) u := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ c * (Real.exp x - 1)) (c * Real.exp u) u :=
      ((Real.hasDerivAt_exp u).sub_const 1).const_mul c
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (c * x) - 1) (Real.exp (c * u) * c) u := by
      have hc_id : HasDerivAt (fun x : ℝ ↦ c * x) c u := by
        simpa using (hasDerivAt_id u).const_mul c
      exact ((Real.hasDerivAt_exp (c * u)).comp u hc_id).sub_const 1
    exact (h1.sub h2).congr_deriv (by ring)
  have hk_mono : MonotoneOn k (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ ↦ (hk_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hk_deriv u).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        rw [(hk_deriv u).deriv]
        have hu0 : 0 ≤ u := interior_subset hu
        have hcu : c * u ≤ u := by nlinarith
        exact mul_nonneg hc0 (sub_nonneg.mpr (Real.exp_le_exp.mpr hcu)))
  have hk_nn : ∀ u ∈ Ici (0 : ℝ), 0 ≤ k u := fun u hu ↦ by
    have h0 := hk_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu
    have hk0 : k 0 = 0 := by simp [k]
    linarith
  let h : ℝ → ℝ := fun u ↦ c ^ 2 * bennettPhi_aux u - bennettPhi_aux (c * u)
  have hh_deriv : ∀ u : ℝ, HasDerivAt h (c * k u) u := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ c ^ 2 * bennettPhi_aux x)
        (c ^ 2 * (Real.exp u - 1)) u :=
      (((Real.hasDerivAt_exp u).sub (hasDerivAt_id u)).sub_const 1).const_mul (c ^ 2)
    have hc_id : HasDerivAt (fun x : ℝ ↦ c * x) c u := by
      simpa using (hasDerivAt_id u).const_mul c
    have h2 : HasDerivAt (fun x : ℝ ↦ bennettPhi_aux (c * x))
        ((Real.exp (c * u) - 1) * c) u := by
      have hphi := ((Real.hasDerivAt_exp (c * u)).sub (hasDerivAt_id (c * u))).sub_const 1
      exact hphi.comp u hc_id
    exact (h1.sub h2).congr_deriv (by dsimp only [k]; ring)
  have hh_mono : MonotoneOn h (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ ↦ (hh_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hh_deriv u).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        rw [(hh_deriv u).deriv]
        exact mul_nonneg hc0 (hk_nn u (interior_subset hu)))
  have h0 := hh_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hv hv
  have hh0 : h 0 = 0 := by simp [h, bennettPhi_aux]
  dsimp only [h] at h0; linarith

private lemma bennettPhi_aux_mul_div_sq_le {s b : ℝ} (hs : 0 ≤ s) (hb0 : 0 < b) (hb1 : b ≤ 1) :
    bennettPhi_aux (s * b) / b ^ 2 ≤ bennettPhi_aux s := by
  have h := bennettPhi_aux_mul_le_sq hb0.le hb1 hs
  rw [mul_comm b s] at h
  exact (div_le_iff₀ (sq_pos_of_pos hb0)).mpr (by linarith)

private lemma entropy_exp_neg_clampedSS_le {n : ℕ} (hn : 2 ≤ n) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {s : ℝ} (hs : 0 < s) :
    let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ ν
    P.entropy (fun x ↦ Real.exp (-s * clampedSS n x)) ≤
      bennettPhi_aux s * ∫ x, clampedSS n x * Real.exp (-s * clampedSS n x) ∂P := by
  intro P
  let b : ℝ := ((n : ℝ) - 1) / (n : ℝ)
  let Δ : Fin n → (Fin n → ℝ) → ℝ := fun k x ↦ clampedSS n x - clampedLOOSS n k x
  obtain ⟨-, hWc_nn, -⟩ := clampedSS_props hn
  obtain ⟨hb_pos, hb_le_one, -, hΔ_props, -, -⟩ := clampedLOO_props hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  have h := entropy_exp_clampedSS_le (ν := ν) hn (-s) (bennettPhi_aux (s * b) / b) fun k u ↦ by
    have hc0 : 0 ≤ Δ k u / b := div_nonneg (hΔ_props k u).1 hb_pos.le
    have hc1 : Δ k u / b ≤ 1 := (div_le_one hb_pos).mpr (hΔ_props k u).2.1
    have h1 := bennettPhi_aux_mul_le_sq hc0 hc1 (mul_nonneg hs.le hb_pos.le)
    have h2 : (Δ k u / b) ^ 2 * bennettPhi_aux (s * b) ≤
        (Δ k u / b) * bennettPhi_aux (s * b) :=
      mul_le_mul_of_nonneg_right (by nlinarith) bennettPhi_aux_nonneg
    rw [show (Δ k u / b) * (s * b) = s * Δ k u from by dsimp only [b]; field_simp [hn1]] at h1
    have h3 := h1.trans h2
    dsimp only [Δ, bennettPhi_aux] at h3 ⊢
    rw [show -(-s * (clampedSS n u - clampedLOOSS n k u)) =
      s * (clampedSS n u - clampedLOOSS n k u) from by ring]
    linarith [show (clampedSS n u - clampedLOOSS n k u) / b * (Real.exp (s * b) - s * b - 1) =
      ((Real.exp (s * b) - s * b - 1) / b) * (clampedSS n u - clampedLOOSS n k u) from by ring]
  have hphi_bound : bennettPhi_aux (s * b) / b / b ≤ bennettPhi_aux s := by
    rw [div_div, ← sq]; exact bennettPhi_aux_mul_div_sq_le hs.le hb_pos hb_le_one
  have hWE_nn : 0 ≤ ∫ x, clampedSS n x * Real.exp (-s * clampedSS n x) ∂P :=
    integral_nonneg fun x ↦ mul_nonneg (hWc_nn x) (Real.exp_nonneg _)
  exact h.trans (mul_le_mul_of_nonneg_right hphi_bound hWE_nn)

private lemma log_integral_exp_neg_le_of_entropy_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} {M : ℝ}
    (hW_meas : Measurable W) (hW_nn : ∀ ω, 0 ≤ W ω) (hW_le : ∀ ω, W ω ≤ M)
    (hent : ∀ s : ℝ, 0 < s →
      P.entropy (fun ω ↦ Real.exp (-s * W ω)) ≤
        bennettPhi_aux s * ∫ ω, W ω * Real.exp (-s * W ω) ∂P)
    {s : ℝ} (hs : 0 ≤ s) :
    Real.log (∫ ω, Real.exp (-s * W ω) ∂P) ≤ -(1 - Real.exp (-s)) * ∫ ω, W ω ∂P := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp
  have hE_int : ∀ u : ℝ, Integrable (fun ω ↦ Real.exp (u * (-W ω))) P := fun u ↦
    integrable_exp_mul_of_mem_Icc (a := -M) (b := 0) (X := fun ω ↦ -W ω)
      hW_meas.neg.aemeasurable
      (ae_of_all _ fun ω ↦ ⟨by linarith [hW_le ω], by linarith [hW_nn ω]⟩)
  let φ : ℝ → ℝ := fun u ↦ ∫ ω, Real.exp (-u * W ω) ∂P
  let F : ℝ → ℝ := fun u ↦ Real.log (φ u)
  have hφ_eq : ∀ u : ℝ, φ u = mgf (fun ω ↦ -W ω) P u := fun u ↦ by
    dsimp only [φ, mgf]; congr 1; ext ω; congr 1; ring
  have hφ_pos : ∀ u : ℝ, 0 < φ u := fun u ↦ by rw [hφ_eq]; exact mgf_pos (hE_int u)
  have hF_deriv : ∀ u : ℝ,
      HasDerivAt F (-(∫ ω, W ω * Real.exp (-u * W ω) ∂P) / φ u) u := fun u ↦ by
    have hmem : u ∈ interior (integrableExpSet (fun ω ↦ -W ω) P) := by
      have huniv : integrableExpSet (fun ω ↦ -W ω) P = Set.univ := by
        ext t; simp only [integrableExpSet, Set.mem_ofPred_eq, mem_univ, iff_true]; exact hE_int t
      rw [huniv, interior_univ]; trivial
    have hd := (hasDerivAt_mgf hmem).log (by rw [← hφ_eq]; exact (hφ_pos u).ne')
    rw [show (fun t ↦ Real.log (mgf (fun ω ↦ -W ω) P t)) = F from
      funext fun t ↦ by dsimp only [F]; rw [hφ_eq], ← hφ_eq] at hd
    rwa [show ∫ ω, (-W ω) * Real.exp (u * (-W ω)) ∂P =
        -(∫ ω, W ω * Real.exp (-u * W ω) ∂P) by rw [← integral_neg]; congr 1; ext ω; ring_nf]
      at hd
  let h : ℝ → ℝ := fun u ↦ F u / (1 - Real.exp (-u))
  have h1e_pos : ∀ u : ℝ, 0 < u → 0 < 1 - Real.exp (-u) := fun u hu ↦
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))
  have hden_deriv : ∀ u : ℝ, HasDerivAt (fun t ↦ 1 - Real.exp (-t)) (Real.exp (-u)) u :=
    fun u ↦ by simpa only [neg_neg] using (by simpa using (hasDerivAt_id u).neg.exp :
      HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u).const_sub 1
  have hh_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt h
      (((-(∫ ω, W ω * Real.exp (-u * W ω) ∂P) / φ u) * (1 - Real.exp (-u)) -
        F u * Real.exp (-u)) / (1 - Real.exp (-u)) ^ 2) u :=
    fun u hu ↦ (hF_deriv u).div (hden_deriv u) (h1e_pos u hu).ne'
  have hh_deriv_nonpos : ∀ u ∈ Ioi (0 : ℝ), deriv h u ≤ 0 := fun u hu ↦ by
    rw [(hh_deriv u hu).deriv]
    have hent_u := hent u hu
    rw [Measure.entropy_def] at hent_u
    simp_rw [show ∀ ω, Real.exp (-u * W ω) * Real.log (Real.exp (-u * W ω)) =
      (-u) * (W ω * Real.exp (-u * W ω)) from fun ω ↦ by rw [Real.log_exp]; ring,
      integral_const_mul] at hent_u
    set I : ℝ := ∫ ω, W ω * Real.exp (-u * W ω) ∂P
    have hstep : (-I * (Real.exp u - 1)) - φ u * F u ≤ 0 := by
      dsimp only [bennettPhi_aux] at hent_u; linarith
    have hrew : (-(I / φ u) * (1 - Real.exp (-u)) - F u * Real.exp (-u)) /
          (1 - Real.exp (-u)) ^ 2 =
        Real.exp (-u) * (-I * (Real.exp u - 1) - φ u * F u) /
          (φ u * (1 - Real.exp (-u)) ^ 2) := by
      have hexp : Real.exp (-u) * (Real.exp u - 1) = 1 - Real.exp (-u) := by
        rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      have h1 : Real.exp (-u) * (-I * (Real.exp u - 1) - φ u * F u) =
          -I * (1 - Real.exp (-u)) - φ u * F u * Real.exp (-u) := by linear_combination (-I) * hexp
      rw [h1]; field_simp [(hφ_pos u).ne', (h1e_pos u hu).ne']
    rw [neg_div, hrew]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hstep)
      (mul_nonneg (hφ_pos u).le (sq_nonneg _))
  have hh_anti : AntitoneOn h (Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun u hu ↦ (hh_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hh_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ hh_deriv_nonpos u (interior_subset hu))
  have hF0 : F 0 = 0 := by simp [F, φ]
  have hF_div : Tendsto (fun u ↦ F u / u) (𝓝[>] 0) (𝓝 (-(∫ ω, W ω ∂P))) :=
    ((hasDerivAt_iff_tendsto_slope.mp (by simpa [φ] using hF_deriv 0)).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ hu ↦ ne_of_gt hu)).congr
      fun u ↦ by simp [slope_def_field, hF0]
  have hden_div : Tendsto (fun u ↦ (1 - Real.exp (-u)) / u) (𝓝[>] 0) (𝓝 1) :=
    ((hasDerivAt_iff_tendsto_slope.mp (by simpa using hden_deriv 0)).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ hu ↦ ne_of_gt hu)).congr
      fun u ↦ by simp [slope_def_field]
  have hh_tend : Tendsto h (𝓝[>] 0) (𝓝 (-(∫ ω, W ω ∂P))) := by
    have hq := hF_div.div hden_div one_ne_zero
    rw [div_one] at hq
    refine hq.congr' (eventually_of_mem self_mem_nhdsWithin fun u (hu : 0 < u) ↦ ?_)
    change (F u / u) / ((1 - Real.exp (-u)) / u) = F u / (1 - Real.exp (-u))
    field_simp [hu.ne']
  have hhs_le : h s ≤ -(∫ ω, W ω ∂P) := ge_of_tendsto hh_tend <|
    eventually_of_mem (Ioo_mem_nhdsGT hs_pos) fun u hu ↦ hh_anti hu.1 hs_pos hu.2.le
  have hmul := mul_le_mul_of_nonneg_right hhs_le (h1e_pos s hs_pos).le
  dsimp only [h] at hmul; rw [div_mul_cancel₀ _ (h1e_pos s hs_pos).ne'] at hmul; linarith

private lemma tail_sqrt_sub_sqrt_upper {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} {M t : ℝ}
    (hW_meas : Measurable W) (hW_nn : ∀ ω, 0 ≤ W ω) (hW_le : ∀ ω, W ω ≤ M) (ht : 0 ≤ t)
    (hmgf : ∀ s : ℝ, 0 ≤ s → (1 / 2 : ℝ) * s < 1 →
      Integrable (fun ω ↦ Real.exp (s * (W ω - ∫ y, W y ∂P))) P ∧
        mgf (fun ω ↦ W ω - ∫ y, W y ∂P) P s ≤
          Real.exp ((∫ y, W y ∂P) * s ^ 2 / (2 * (1 - (1 / 2 : ℝ) * s)))) :
    P.real {ω | t < √(W ω) - √(∫ y, W y ∂P)} ≤ Real.exp (-2 * t ^ 2) := by
  set m : ℝ := ∫ y, W y ∂P
  have hm_nn : 0 ≤ m := integral_nonneg hW_nn
  rcases hm_nn.eq_or_lt with hm0 | hm_pos
  · have hW_int : Integrable W P := Integrable.of_bound hW_meas.aestronglyMeasurable M
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hW_nn ω)]; exact hW_le ω)
    have hW_ae0 : W =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg hW_nn hW_int).mp hm0.symm
    have hcongr : P.real {ω | t < √(W ω) - √m} = P.real (∅ : Set Ω) := measureReal_congr <|
      hW_ae0.mono fun ω (hω : W ω = 0) ↦ by
        simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        rw [hω, ← hm0, Real.sqrt_zero, sub_self]; exact ht
    rw [hcongr, measureReal_empty]; exact Real.exp_nonneg _
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  set r : ℝ := √m
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hm_pos
  have hrt_pos : 0 < r + t := by linarith
  have hm_eq : m = r ^ 2 := (Real.sq_sqrt hm_pos.le).symm
  have hsub : {ω | t < √(W ω) - r} ⊆ {ω | 2 * t * r + t ^ 2 ≤ W ω - m} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hsq : (r + t) ^ 2 ≤ W ω := by
      rw [← Real.sq_sqrt (hW_nn ω)]; exact pow_le_pow_left₀ hrt_pos.le (by linarith) 2
    nlinarith [hm_eq]
  set s : ℝ := 2 * t / (r + t)
  have hs_nn : 0 ≤ s := div_nonneg (by positivity) hrt_pos.le
  have hcs_lt : (1 / 2 : ℝ) * s < 1 := by
    rw [show (1 / 2 : ℝ) * s = t / (r + t) by dsimp only [s]; field_simp [hrt_pos.ne'],
      div_lt_one hrt_pos]; linarith
  obtain ⟨hs_int, hs_mgf⟩ := hmgf s hs_nn hcs_lt
  set ε : ℝ := 2 * t * r + t ^ 2
  have hchern := (measureReal_mono hsub).trans (measure_ge_le_exp_mul_mgf ε hs_nn hs_int)
  have hbd := hchern.trans (mul_le_mul_of_nonneg_left hs_mgf (Real.exp_nonneg _))
  refine hbd.trans_eq ?_
  rw [← Real.exp_add, show 1 - (1 / 2 : ℝ) * s = r / (r + t) by
    dsimp only [s]; field_simp [hrt_pos.ne']; ring, hm_eq]
  congr 1; dsimp only [s, ε]; field_simp [hrt_pos.ne', hr_pos.ne']; ring

private lemma tail_sqrt_sub_sqrt_of_entropy_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} {M t : ℝ}
    (hW_meas : Measurable W) (hW_nn : ∀ ω, 0 ≤ W ω)
    (hW_le : ∀ ω, W ω ≤ M) (ht : 0 ≤ t)
    (hent : ∀ s : ℝ, 0 < s →
      P.entropy (fun ω ↦ Real.exp (-s * W ω)) ≤
        bennettPhi_aux s * ∫ ω, W ω * Real.exp (-s * W ω) ∂P) :
    P.real {ω | t < √(∫ y, W y ∂P) - √(W ω)} ≤ Real.exp (-t ^ 2 / 2) := by
  set m : ℝ := ∫ y, W y ∂P
  have hm_nn : 0 ≤ m := integral_nonneg hW_nn
  rcases hm_nn.eq_or_lt with hm0 | hm_pos
  · rw [show {ω | t < √m - √(W ω)} = ∅ from Set.eq_empty_of_forall_notMem fun ω ↦ by
      simp only [Set.mem_ofPred_eq, not_lt, ← hm0, Real.sqrt_zero, zero_sub]
      linarith [Real.sqrt_nonneg (W ω)], measureReal_empty]
    exact Real.exp_nonneg _
  by_cases htm : √m < t
  · rw [show {ω | t < √m - √(W ω)} = ∅ from Set.eq_empty_of_forall_notMem fun ω ↦ by
      simp only [Set.mem_ofPred_eq, not_lt]; linarith [Real.sqrt_nonneg (W ω)], measureReal_empty]
    exact Real.exp_nonneg _
  push Not at htm
  have hsub : {ω | t < √m - √(W ω)} ⊆ {ω | t * √m ≤ m - W ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hsq : W ω ≤ (√m - t) ^ 2 := by
      rw [← Real.sq_sqrt (hW_nn ω)]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
    nlinarith [Real.sq_sqrt hm_nn]
  set s : ℝ := t / √m
  have hs : 0 ≤ s := div_nonneg ht (Real.sqrt_nonneg _)
  have hint_exp : Integrable (fun ω ↦ Real.exp (s * (m - W ω))) P :=
    integrable_exp_mul_of_mem_Icc (a := m - M) (b := m)
      (measurable_const.sub hW_meas).aemeasurable
      (ae_of_all _ fun ω ↦ ⟨by linarith [hW_le ω], by linarith [hW_nn ω]⟩)
  have hlog := log_integral_exp_neg_le_of_entropy_le hW_meas hW_nn hW_le hent hs
  have hint_neg : Integrable (fun ω ↦ Real.exp (-s * W ω)) P :=
    integrable_exp_mul_of_mem_Icc (a := 0) (b := M) (t := -s) hW_meas.aemeasurable
      (ae_of_all _ fun ω ↦ ⟨hW_nn ω, hW_le ω⟩)
  have hE_pos : 0 < ∫ ω, Real.exp (-s * W ω) ∂P := integral_exp_pos hint_neg
  have hmgf_le : mgf (fun ω ↦ m - W ω) P s ≤ Real.exp (s ^ 2 * m / 2) := by
    have h1 : ∫ ω, Real.exp (-s * W ω) ∂P ≤ Real.exp (-(1 - Real.exp (-s)) * m) := by
      rw [← Real.exp_log hE_pos]; exact Real.exp_le_exp.mpr hlog
    have hquad := exp_neg_add_sub_one_le_sq_div_two hs
    have heq : mgf (fun ω ↦ m - W ω) P s = Real.exp (s * m) * ∫ ω, Real.exp (-s * W ω) ∂P := by
      rw [mgf, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by
        dsimp only; rw [← Real.exp_add]; congr 1; ring)
    rw [heq]
    have hm1 : Real.exp (s * m) * ∫ ω, Real.exp (-s * W ω) ∂P ≤
        Real.exp ((Real.exp (-s) + s - 1) * m) := by
      calc Real.exp (s * m) * ∫ ω, Real.exp (-s * W ω) ∂P
          ≤ Real.exp (s * m) * Real.exp (-(1 - Real.exp (-s)) * m) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
        _ = Real.exp ((Real.exp (-s) + s - 1) * m) := by rw [← Real.exp_add]; congr 1; ring
    exact hm1.trans (Real.exp_le_exp.mpr (by nlinarith))
  calc P.real {ω | t < √m - √(W ω)}
      ≤ P.real {ω | t * √m ≤ m - W ω} := measureReal_mono hsub
    _ ≤ Real.exp (-s * (t * √m)) * mgf (fun ω ↦ m - W ω) P s :=
        measure_ge_le_exp_mul_mgf (t * √m) hs hint_exp
    _ ≤ Real.exp (-s * (t * √m)) * Real.exp (s ^ 2 * m / 2) :=
        mul_le_mul_of_nonneg_left hmgf_le (Real.exp_nonneg _)
    _ = Real.exp (-t ^ 2 / 2) := by
        rw [← Real.exp_add]; congr 1
        dsimp only [s]; field_simp [(Real.sqrt_pos.mpr hm_pos).ne']; nlinarith [Real.sq_sqrt hm_nn]

private lemma measureReal_sign_sampleStdDev_tail_of_unit
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ι → Ω → ℝ} {a b t σsign c : ℝ} (hcard : 2 ≤ Fintype.card ι) (i₀ : ι) (hab : a < b)
    (ht : 0 ≤ t) (h_indep : iIndepFun Y μ) (h_ident : ∀ i, IdentDistrib (Y i) (Y i₀) μ μ)
    (h_mem : ∀ᵐ ω ∂μ, Y i₀ ω ∈ Icc a b)
    (hunit : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], (∀ᵐ y ∂ν, y ∈ Icc (0 : ℝ) 1) →
      ∀ v : ℝ, 0 ≤ v →
        (Measure.pi fun _ : Fin (Fintype.card ι) ↦ ν).real
          {x | v < σsign * (√(clampedSS (Fintype.card ι) x) -
            √(∫ y, clampedSS (Fintype.card ι) y ∂(Measure.pi fun _ : Fin (Fintype.card ι) ↦ ν)))} ≤
          Real.exp (-c * v ^ 2)) :
    μ.real {ω | t < σsign * (√(sampleSumSqDev (fun i ↦ Y i ω) /
        ((Fintype.card ι : ℝ) - 1)) - √(variance (Y i₀) μ))} ≤
      Real.exp (-c * ((Fintype.card ι : ℝ) - 1) * t ^ 2 / (b - a) ^ 2) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hn1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by linarith
  obtain ⟨hν_prob, hν_mem, hΦ_meas, hΦ_map, hvar_Z, hss_samp⟩ :=
    iid_unitRescale_props i₀ hab h_indep h_ident h_mem
  let n : ℕ := Fintype.card ι
  let ν : Measure ℝ := μ.map (fun ω ↦ (Y i₀ ω - a) / (b - a))
  let Φ : Ω → (Fin n → ℝ) := fun ω k ↦ (Y ((Fintype.equivFin ι).symm k) ω - a) / (b - a)
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ ν
  let S : Set (Fin n → ℝ) :=
    {x | t / (b - a) < σsign * (√(sampleSumSqDev x / ((n : ℝ) - 1)) - √(variance id ν))}
  have hset_eq : {ω | t < σsign * (√(sampleSumSqDev (fun i ↦ Y i ω) / ((n : ℝ) - 1)) -
      √(variance (Y i₀) μ))} = Φ ⁻¹' S := by
    ext ω
    change t < σsign * (√(sampleSumSqDev (fun i ↦ Y i ω) / ((n : ℝ) - 1)) -
        √(variance (Y i₀) μ)) ↔
      t / (b - a) < σsign * (√(sampleSumSqDev (Φ ω) / ((n : ℝ) - 1)) - √(variance id ν))
    have hstd : √(sampleSumSqDev (fun i ↦ Y i ω) / ((n : ℝ) - 1)) =
        (b - a) * √(sampleSumSqDev (Φ ω) / ((n : ℝ) - 1)) := by
      rw [hss_samp ω, mul_div_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hba.le]
    rw [hvar_Z, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hba.le, hstd, ← mul_sub,
      show σsign * ((b - a) * (√(sampleSumSqDev (Φ ω) / ((n : ℝ) - 1)) - √(variance id ν))) =
        (b - a) * (σsign * (√(sampleSumSqDev (Φ ω) / ((n : ℝ) - 1)) -
          √(variance id ν))) by ring,
      div_lt_iff₀' hba]
  have hS_meas : MeasurableSet S :=
    measurableSet_lt measurable_const (measurable_const.mul
      (((measurable_sampleSumSqDev.div_const _).sqrt).sub measurable_const))
  rw [show {ω | t < σsign * (√(sampleSumSqDev (fun i ↦ Y i ω) /
      ((Fintype.card ι : ℝ) - 1)) - √(variance (Y i₀) μ))} = Φ ⁻¹' S from hset_eq,
    measureReal_def, ← Measure.map_apply_of_aemeasurable hΦ_meas hS_meas,
    ← measureReal_def, hΦ_map]
  obtain ⟨hWc_ae, hEWc⟩ := clampedSS_ae_and_integral hcard hν_mem
  have hae_set : P.real S =
      P.real {x | √((n : ℝ) - 1) * (t / (b - a)) <
        σsign * (√(clampedSS n x) - √(∫ y, clampedSS n y ∂P))} := by
    refine measureReal_congr ?_
    filter_upwards [hWc_ae] with x hx
    change clampedSS n x = sampleSumSqDev x at hx
    have hWx : √(clampedSS n x) = √((n : ℝ) - 1) * √(sampleSumSqDev x / ((n : ℝ) - 1)) := by
      rw [hx, Real.sqrt_div (sampleSumSqDev_nonneg x),
        mul_div_cancel₀ _ (Real.sqrt_pos.mpr hn1_pos).ne']
    change (t / (b - a) < σsign * (√(sampleSumSqDev x / ((n : ℝ) - 1)) - √(variance id ν))) ↔
      (√((n : ℝ) - 1) * (t / (b - a)) < σsign * (√(clampedSS n x) - √(∫ y, clampedSS n y ∂P)))
    rw [hEWc, Real.sqrt_mul hn1_pos.le, hWx, ← mul_sub,
      show σsign * (√((n : ℝ) - 1) * (√(sampleSumSqDev x / ((n : ℝ) - 1)) - √(variance id ν))) =
        √((n : ℝ) - 1) *
          (σsign * (√(sampleSumSqDev x / ((n : ℝ) - 1)) - √(variance id ν))) by ring,
      mul_lt_mul_iff_right₀ (Real.sqrt_pos.mpr hn1_pos)]
  change P.real S ≤ _
  rw [hae_set]
  refine (hunit ν hν_mem (√((n : ℝ) - 1) * (t / (b - a)))
    (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg ht hba.le))).trans_eq ?_
  congr 1; rw [mul_pow, Real.sq_sqrt hn1_pos.le]; field_simp [hba.ne']

private lemma measureReal_quantile_of_sign_exp
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ι → Ω → ℝ} {a b δ σsign : ℝ} (hcard : 2 ≤ Fintype.card ι) (i₀ : ι) (hab : a ≤ b)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (h_ident : ∀ i, IdentDistrib (Y i) (Y i₀) μ μ)
    (h_mem : ∀ᵐ ω ∂μ, Y i₀ ω ∈ Icc a b)
    (hexp : a < b → ∀ t : ℝ, 0 ≤ t →
      μ.real {ω | t < σsign * (√(sampleSumSqDev (fun i ↦ Y i ω) /
          ((Fintype.card ι : ℝ) - 1)) - √(variance (Y i₀) μ))} ≤
        Real.exp (-((Fintype.card ι : ℝ) - 1) * t ^ 2 / (2 * (b - a) ^ 2))) :
    μ.real {ω | (b - a) * √(2 * Real.log (1 / δ) / ((Fintype.card ι : ℝ) - 1)) <
        σsign * (√(sampleSumSqDev (fun i ↦ Y i ω) / ((Fintype.card ι : ℝ) - 1)) -
          √(variance (Y i₀) μ))} ≤ δ := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · obtain ⟨hvar0, hae_all⟩ := ae_const_of_ae_mem_Icc_self i₀ h_ident h_mem
    have hcongr : μ.real {ω | (a - a) * √(2 * Real.log (1 / δ) / ((Fintype.card ι : ℝ) - 1)) <
          σsign * (√(sampleSumSqDev (fun i ↦ Y i ω) / ((Fintype.card ι : ℝ) - 1)) -
            √(variance (Y i₀) μ))} = μ.real (∅ : Set Ω) := by
      refine measureReal_congr ?_
      filter_upwards [hae_all] with ω hω
      simp only [mem_empty_iff_false, iff_false]
      have hss0 : sampleSumSqDev (fun i ↦ Y i ω) = 0 := by
        rw [show (fun i ↦ Y i ω) = fun _ : ι ↦ a from funext hω]
        exact (sampleSumSqDev_eq_zero_iff_eq _).mpr fun _ _ ↦ rfl
      rw [hss0, zero_div, hvar0, Real.sqrt_zero, sub_self, sub_self, mul_zero, zero_mul, not_lt]
    rw [hcongr, measureReal_empty]; exact hδ0.le
  have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hn1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by linarith
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  set t : ℝ := (b - a) * √(2 * Real.log (1 / δ) / ((Fintype.card ι : ℝ) - 1))
  have ht : 0 ≤ t := mul_nonneg (sub_nonneg.mpr hab_lt.le) (Real.sqrt_nonneg _)
  refine (hexp hab_lt t ht).trans_eq ?_
  have hba : 0 < b - a := sub_pos.mpr hab_lt
  have hexp_eq : -((Fintype.card ι : ℝ) - 1) * t ^ 2 / (2 * (b - a) ^ 2) =
      -Real.log (1 / δ) := by
    dsimp only [t]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [hn1_pos.ne', hba.ne']
  rw [hexp_eq, Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ0), one_div, inv_inv]

end TailReductions

/-! ### 4. Upper-tail, lower-tail, and two-sided concentration theorems -/

section PublicTheorems

/-- **Sharp exponential upper-tail concentration for sample standard deviation**:
for mutually independent identically distributed random variables `(Y i)_{i ∈ ι}` (`2 ≤ |ι|`)
taking values almost surely in `[a, b]` with `a < b`, and every `t ≥ 0`,
`μ.real {ω | t < √(sampleSumSqDev (fun i ↦ Y i ω) / (|ι| - 1)) - √(variance (Y i₀) μ)} ≤
  exp (-2 * (|ι| - 1) * t ^ 2 / (b - a) ^ 2)`. -/
theorem measureReal_sqrt_sampleSumSqDev_div_sub_sqrt_variance_gt_le_exp_two
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ι → Ω → ℝ} {a b t : ℝ} (hcard : 2 ≤ Fintype.card ι) (i₀ : ι) (hab : a < b)
    (ht : 0 ≤ t) (h_indep : iIndepFun Y μ) (h_ident : ∀ i, IdentDistrib (Y i) (Y i₀) μ μ)
    (h_mem : ∀ᵐ ω ∂μ, Y i₀ ω ∈ Icc a b) :
    μ.real {ω | t < √(sampleSumSqDev (fun i ↦ Y i ω) / ((Fintype.card ι : ℝ) - 1)) -
        √(variance (Y i₀) μ)} ≤
      Real.exp (-2 * ((Fintype.card ι : ℝ) - 1) * t ^ 2 / (b - a) ^ 2) := by
  have hres := measureReal_sign_sampleStdDev_tail_of_unit (σsign := 1) (c := 2)
    hcard i₀ hab ht h_indep h_ident h_mem fun ν _ _ v hv ↦ by
    obtain ⟨hWc_meas, hWc_nn, hWc_le⟩ := clampedSS_props hcard
    simpa only [one_mul] using tail_sqrt_sub_sqrt_upper hWc_meas hWc_nn hWc_le hv
      (fun s hs0 hs1 ↦ mgf_clampedSS_sub_integral_le hcard ν hs0 hs1)
  simpa using hres

/-- **Maurer--Pontil exponential upper-tail concentration for sample standard deviation**:
for mutually independent identically distributed random variables `(Y i)_{i ∈ ι}` (`2 ≤ |ι|`)
taking values almost surely in `[a, b]` with `a < b`, and every `t ≥ 0`,
`μ.real {ω | t < √(sampleSumSqDev (fun i ↦ Y i ω) / (|ι| - 1)) - √(variance (Y i₀) μ)} ≤
  exp (-(|ι| - 1) * t ^ 2 / (2 * (b - a) ^ 2))`. -/
theorem measureReal_sqrt_sampleSumSqDev_div_sub_sqrt_variance_gt_le_exp
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ι → Ω → ℝ} {a b t : ℝ} (hcard : 2 ≤ Fintype.card ι) (i₀ : ι) (hab : a < b)
    (ht : 0 ≤ t) (h_indep : iIndepFun Y μ) (h_ident : ∀ i, IdentDistrib (Y i) (Y i₀) μ μ)
    (h_mem : ∀ᵐ ω ∂μ, Y i₀ ω ∈ Icc a b) :
    μ.real {ω | t < √(sampleSumSqDev (fun i ↦ Y i ω) / ((Fintype.card ι : ℝ) - 1)) -
        √(variance (Y i₀) μ)} ≤
      Real.exp (-((Fintype.card ι : ℝ) - 1) * t ^ 2 / (2 * (b - a) ^ 2)) := by
  have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hn1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by linarith
  have hba : 0 < b - a := sub_pos.mpr hab
  refine (measureReal_sqrt_sampleSumSqDev_div_sub_sqrt_variance_gt_le_exp_two hcard i₀ hab ht
    h_indep h_ident h_mem).trans (Real.exp_le_exp.mpr ?_)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hn1_pos.le (sq_nonneg t), sq_pos_of_pos hba]

/-- **Maurer--Pontil quantile upper-tail concentration for sample standard deviation**:
for mutually independent identically distributed random variables `(Y i)_{i ∈ ι}` (`2 ≤ |ι|`)
taking values almost surely in `[a, b]` (`a ≤ b`), and every confidence parameter `0 < δ ≤ 1`,
`μ.real {ω | √(variance (Y i₀) μ) +
    (b - a) * √(2 * Real.log (1 / δ) / (|ι| - 1)) <
      √(sampleSumSqDev (fun i ↦ Y i ω) / (|ι| - 1))} ≤ δ`. -/
theorem measureReal_sqrt_sampleSumSqDev_div_gt_sqrt_variance_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ι → Ω → ℝ} {a b δ : ℝ}
    (hcard : 2 ≤ Fintype.card ι) (i₀ : ι) (hab : a ≤ b)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (h_indep : iIndepFun Y μ)
    (h_ident : ∀ i, IdentDistrib (Y i) (Y i₀) μ μ)
    (h_mem : ∀ᵐ ω ∂μ, Y i₀ ω ∈ Icc a b) :
    μ.real {ω | √(variance (Y i₀) μ) +
        (b - a) * √(2 * Real.log (1 / δ) / ((Fintype.card ι : ℝ) - 1)) <
          √(sampleSumSqDev (fun i ↦ Y i ω) / ((Fintype.card ι : ℝ) - 1))} ≤ δ := by
  have hq := measureReal_quantile_of_sign_exp (σsign := 1) hcard i₀ hab hδ0 hδ1 h_ident h_mem
    fun hab_lt t ht ↦ by
      simpa using measureReal_sqrt_sampleSumSqDev_div_sub_sqrt_variance_gt_le_exp hcard i₀
        hab_lt ht h_indep h_ident h_mem
  refine hq.trans_eq' (congrArg μ.real ?_)
  ext ω; simp only [Set.mem_ofPred_eq, one_mul]; constructor <;> intro h <;> linarith

/-- **Maurer--Pontil exponential lower-tail concentration for sample standard deviation**:
for mutually independent identically distributed random variables `(Y i)_{i ∈ ι}` (`2 ≤ |ι|`)
taking values almost surely in `[a, b]` with `a < b`, and every `t ≥ 0`,
`μ.real {ω | t < √(variance (Y i₀) μ) - √(sampleSumSqDev (fun i ↦ Y i ω) / (|ι| - 1))} ≤
  exp (-(|ι| - 1) * t ^ 2 / (2 * (b - a) ^ 2))`. -/
theorem measureReal_sqrt_variance_sub_sqrt_sampleSumSqDev_div_gt_le_exp
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ι → Ω → ℝ} {a b t : ℝ} (hcard : 2 ≤ Fintype.card ι) (i₀ : ι) (hab : a < b)
    (ht : 0 ≤ t) (h_indep : iIndepFun Y μ) (h_ident : ∀ i, IdentDistrib (Y i) (Y i₀) μ μ)
    (h_mem : ∀ᵐ ω ∂μ, Y i₀ ω ∈ Icc a b) :
    μ.real {ω | t < √(variance (Y i₀) μ) -
        √(sampleSumSqDev (fun i ↦ Y i ω) / ((Fintype.card ι : ℝ) - 1))} ≤
      Real.exp (-((Fintype.card ι : ℝ) - 1) * t ^ 2 / (2 * (b - a) ^ 2)) := by
  have hres := measureReal_sign_sampleStdDev_tail_of_unit (σsign := -1) (c := 1 / 2)
    hcard i₀ hab ht h_indep h_ident h_mem fun ν _ _ v hv ↦ by
    obtain ⟨hWc_meas, hWc_nn, hWc_le⟩ := clampedSS_props hcard
    have htail := tail_sqrt_sub_sqrt_of_entropy_le hWc_meas hWc_nn hWc_le hv
      (fun _ hs ↦ entropy_exp_neg_clampedSS_le (ν := ν) hcard hs)
    refine le_trans (le_of_eq (congrArg _ ?_)) (htail.trans_eq ?_)
    · ext x; simp only [Set.mem_ofPred_eq, neg_one_mul, neg_sub]
    · congr 1; ring
  refine le_trans (le_of_eq (congrArg μ.real ?_)) (hres.trans_eq ?_)
  · ext ω; simp only [Set.mem_ofPred_eq, neg_one_mul, neg_sub]
  · congr 1; field_simp [(sub_pos.mpr hab).ne']

/-- **Maurer--Pontil quantile lower-tail concentration for sample standard deviation**:
for mutually independent identically distributed random variables `(Y i)_{i ∈ ι}` (`2 ≤ |ι|`)
taking values almost surely in `[a, b]` (`a ≤ b`), and every confidence parameter `0 < δ ≤ 1`,
`μ.real {ω | √(sampleSumSqDev (fun i ↦ Y i ω) / (|ι| - 1)) +
    (b - a) * √(2 * Real.log (1 / δ) / (|ι| - 1)) < √(variance (Y i₀) μ)} ≤ δ`. -/
theorem measureReal_sqrt_sampleSumSqDev_div_add_lt_sqrt_variance_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ι → Ω → ℝ} {a b δ : ℝ}
    (hcard : 2 ≤ Fintype.card ι) (i₀ : ι) (hab : a ≤ b)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (h_indep : iIndepFun Y μ)
    (h_ident : ∀ i, IdentDistrib (Y i) (Y i₀) μ μ)
    (h_mem : ∀ᵐ ω ∂μ, Y i₀ ω ∈ Icc a b) :
    μ.real {ω | √(sampleSumSqDev (fun i ↦ Y i ω) / ((Fintype.card ι : ℝ) - 1)) +
        (b - a) * √(2 * Real.log (1 / δ) / ((Fintype.card ι : ℝ) - 1)) <
          √(variance (Y i₀) μ)} ≤ δ := by
  have hq := measureReal_quantile_of_sign_exp (σsign := -1) hcard i₀ hab hδ0 hδ1 h_ident h_mem
    fun hab_lt t ht ↦ by
      refine le_trans (le_of_eq (congrArg μ.real ?_))
        (measureReal_sqrt_variance_sub_sqrt_sampleSumSqDev_div_gt_le_exp hcard i₀
          hab_lt ht h_indep h_ident h_mem)
      ext ω; simp only [Set.mem_ofPred_eq, neg_one_mul, neg_sub]
  refine hq.trans_eq' (congrArg μ.real ?_)
  ext ω; simp only [Set.mem_ofPred_eq, neg_one_mul, neg_sub]
  constructor <;> intro h <;> linarith

/-- **Maurer--Pontil two-sided exponential concentration for sample standard deviation**:
for mutually independent identically distributed random variables `(Y i)_{i ∈ ι}` (`2 ≤ |ι|`)
taking values almost surely in `[a, b]` with `a < b`, and every `t ≥ 0`,
`μ.real {ω | t < |√(sampleSumSqDev (fun i ↦ Y i ω) / (|ι| - 1)) - √(variance (Y i₀) μ)|} ≤
  2 * exp (-(|ι| - 1) * t ^ 2 / (2 * (b - a) ^ 2))`. -/
theorem measureReal_abs_sqrt_sampleSumSqDev_div_sub_sqrt_variance_gt_le_exp
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ι → Ω → ℝ} {a b t : ℝ} (hcard : 2 ≤ Fintype.card ι) (i₀ : ι) (hab : a < b)
    (ht : 0 ≤ t) (h_indep : iIndepFun Y μ) (h_ident : ∀ i, IdentDistrib (Y i) (Y i₀) μ μ)
    (h_mem : ∀ᵐ ω ∂μ, Y i₀ ω ∈ Icc a b) :
    μ.real {ω | t < |√(sampleSumSqDev (fun i ↦ Y i ω) / ((Fintype.card ι : ℝ) - 1)) -
        √(variance (Y i₀) μ)|} ≤
      2 * Real.exp (-((Fintype.card ι : ℝ) - 1) * t ^ 2 / (2 * (b - a) ^ 2)) := by
  have hup := measureReal_sqrt_sampleSumSqDev_div_sub_sqrt_variance_gt_le_exp hcard i₀ hab ht
    h_indep h_ident h_mem
  have hlo := measureReal_sqrt_variance_sub_sqrt_sampleSumSqDev_div_gt_le_exp hcard i₀ hab ht
    h_indep h_ident h_mem
  have hsub : {ω | t < |√(sampleSumSqDev (fun i ↦ Y i ω) / ((Fintype.card ι : ℝ) - 1)) -
        √(variance (Y i₀) μ)|} ⊆
      {ω | t < √(sampleSumSqDev (fun i ↦ Y i ω) / ((Fintype.card ι : ℝ) - 1)) -
          √(variance (Y i₀) μ)} ∪
        {ω | t < √(variance (Y i₀) μ) -
          √(sampleSumSqDev (fun i ↦ Y i ω) / ((Fintype.card ι : ℝ) - 1))} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, mem_union] at hω ⊢
    rcases lt_abs.mp hω with hpos | hneg
    · exact Or.inl hpos
    · exact Or.inr (by linarith)
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (by linarith)

/-- **Maurer--Pontil two-sided quantile concentration for sample standard deviation**:
for mutually independent identically distributed random variables `(Y i)_{i ∈ ι}` (`2 ≤ |ι|`)
taking values almost surely in `[a, b]` (`a ≤ b`), and every confidence parameter `0 < δ ≤ 1`,
`μ.real {ω | (b - a) * √(2 * Real.log (2 / δ) / (|ι| - 1)) <
    |√(sampleSumSqDev (fun i ↦ Y i ω) / (|ι| - 1)) - √(variance (Y i₀) μ)|} ≤ δ`. -/
theorem measureReal_abs_sqrt_sampleSumSqDev_div_sub_sqrt_variance_gt_quantile_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ι → Ω → ℝ} {a b δ : ℝ}
    (hcard : 2 ≤ Fintype.card ι) (i₀ : ι) (hab : a ≤ b)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (h_indep : iIndepFun Y μ)
    (h_ident : ∀ i, IdentDistrib (Y i) (Y i₀) μ μ)
    (h_mem : ∀ᵐ ω ∂μ, Y i₀ ω ∈ Icc a b) :
    μ.real {ω |
        (b - a) * √(2 * Real.log (2 / δ) / ((Fintype.card ι : ℝ) - 1)) <
          |√(sampleSumSqDev (fun i ↦ Y i ω) / ((Fintype.card ι : ℝ) - 1)) -
            √(variance (Y i₀) μ)|} ≤ δ := by
  have hup := measureReal_sqrt_sampleSumSqDev_div_gt_sqrt_variance_le hcard i₀ hab
    (half_pos hδ0) (by linarith) h_indep h_ident h_mem
  have hlo := measureReal_sqrt_sampleSumSqDev_div_add_lt_sqrt_variance_le hcard i₀ hab
    (half_pos hδ0) (by linarith) h_indep h_ident h_mem
  have hdiv : 1 / (δ / 2) = 2 / δ := by field_simp [hδ0.ne']
  rw [hdiv] at hup hlo
  set q : ℝ := (b - a) * √(2 * Real.log (2 / δ) / ((Fintype.card ι : ℝ) - 1))
  have hsub : {ω | q < |√(sampleSumSqDev (fun i ↦ Y i ω) / ((Fintype.card ι : ℝ) - 1)) -
        √(variance (Y i₀) μ)|} ⊆
      {ω | √(variance (Y i₀) μ) + q <
          √(sampleSumSqDev (fun i ↦ Y i ω) / ((Fintype.card ι : ℝ) - 1))} ∪
        {ω | √(sampleSumSqDev (fun i ↦ Y i ω) / ((Fintype.card ι : ℝ) - 1)) + q <
          √(variance (Y i₀) μ)} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, mem_union] at hω ⊢
    rcases lt_abs.mp hω with hpos | hneg
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (by linarith)

/-- Active `[Nontrivial]` Rademacher product witness on `Fin 2 → ℝ` for the upper-tail and
two-sided sample standard deviation concentration inequalities: under
`Measure.pi (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)`, the coordinate projections
are i.i.d. in `[-1, 1]` with variance `1`, and satisfy both the upper-tail and two-sided quantile
bounds at confidence parameter `δ = 1 / 2 < 1`. -/
theorem exists_nontrivial_sampleStdDev_twoSided_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (Y : Fin 2 → Ω → ℝ),
      iIndepFun Y μ ∧ (∀ i, IdentDistrib (Y i) (Y 0) μ μ) ∧
      (∀ᵐ ω ∂μ, Y 0 ω ∈ Icc (-1 : ℝ) 1) ∧
      variance (Y 0) μ = 1 ∧
      μ.real {ω | √(variance (Y 0) μ) +
          ((1 : ℝ) - (-1)) * √(2 * Real.log (1 / (1 / 2 : ℝ)) /
              ((Fintype.card (Fin 2) : ℝ) - 1)) <
            √(sampleSumSqDev (fun i ↦ Y i ω) / ((Fintype.card (Fin 2) : ℝ) - 1))} ≤
          (1 / 2 : ℝ) ∧
      μ.real {ω |
          ((1 : ℝ) - (-1)) * √(2 * Real.log (2 / (1 / 2 : ℝ)) /
              ((Fintype.card (Fin 2) : ℝ) - 1)) <
            |√(sampleSumSqDev (fun i ↦ Y i ω) / ((Fintype.card (Fin 2) : ℝ) - 1)) -
              √(variance (Y 0) μ)|} ≤ (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) < 1 := by
  let Q := TauCeti.Probability.rademacherMeasure
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ Q
  let Y : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x ↦ x i
  have hind : iIndepFun Y P := iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hident : ∀ i : Fin 2, IdentDistrib (Y i) (Y 0) P P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      rw [(measurePreserving_eval (fun _ : Fin 2 ↦ Q) i).map_eq,
        (measurePreserving_eval (fun _ : Fin 2 ↦ Q) 0).map_eq]⟩
  have hae_Q : ∀ᵐ y ∂Q, y ∈ Icc (-1 : ℝ) 1 := by
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (μ := Q) (ε := id) Measure.map_id] with y hy
    rcases hy with rfl | rfl <;> constructor <;> norm_num
  have hmem : ∀ᵐ x ∂P, Y 0 x ∈ Icc (-1 : ℝ) 1 :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ Q) 0).quasiMeasurePreserving.ae hae_Q
  have hvar0 : variance (Y 0) P = 1 := by
    have hid : IdentDistrib (Y 0) id P Q :=
      ⟨(measurable_pi_apply 0).aemeasurable, aemeasurable_id, by
        rw [Measure.map_id]; exact (measurePreserving_eval (fun _ : Fin 2 ↦ Q) 0).map_eq⟩
    rw [hid.variance_eq, TauCeti.Probability.variance_id_rademacherMeasure]
  have hup := measureReal_sqrt_sampleSumSqDev_div_gt_sqrt_variance_le
    (by simp) 0 (by norm_num : (-1 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hind hident hmem
  have htwo := measureReal_abs_sqrt_sampleSumSqDev_div_sub_sqrt_variance_gt_quantile_le
    (by simp) 0 (by norm_num : (-1 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hind hident hmem
  exact ⟨Fin 2 → ℝ, inferInstance, inferInstance, P, inferInstance, Y,
    hind, hident, hmem, hvar0, hup, htwo, by norm_num⟩

end PublicTheorems

end ProbabilityTheory
