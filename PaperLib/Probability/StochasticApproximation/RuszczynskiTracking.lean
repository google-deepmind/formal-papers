module

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
public import PaperLib.Probability.StochasticApproximation.StepSize

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Ruszczyński's Stochastic Tracking Lemma and Weighted-Average Tracking

This module develops deterministic and stochastic tracking theorems for convex moving-average and
normalized cumulative weighted-average recursions in normed and Hilbert spaces, following
Ruszczyński (1980, *Mathematical Programming* 19, 220–229, Lemma 1):

1. **Normalized weighted-average step sizes and Abel–Dini divergence**
   (`ProbabilityTheory.weightedAvgStepSize`,
   `ProbabilityTheory.not_summable_weightedAvgStepSize`,
   `ProbabilityTheory.isRobbinsMonroStepSize_weightedAvgStepSize`,
   `ProbabilityTheory.weightedAvg_succ_eq`): algebraic reduction of cumulative weighted averages
   `A_n = (∑_{k=0}^n s_k)⁻¹ • ∑_{k=0}^n s_k • G_k` with positive weights `s_n > 0` to convex
   moving-average recursions with step sizes `γ_n = s_n / ∑_{k=0}^n s_k`, together with the
   Abel–Dini non-summability theorem `¬ Summable s → ¬ Summable (weightedAvgStepSize s)`.
2. **Deterministic tracking under convergent targets and slow drift increments**
   (`ProbabilityTheory.tendsto_tracking_of_tendsto`,
   `ProbabilityTheory.tendsto_tracking_of_drift_step`,
   `ProbabilityTheory.tendsto_tracking_of_lipschitz_drift`): pathwise vector-space tracking
   `z_n → ḡ` when `g_n → ḡ`, and `z_n - g_n → 0` (together with `z_{n+1} - g_n → 0`) when
   `γ_n⁻¹ ‖g_{n+1} - g_n‖ → 0` and `∑ γ_n = +∞`.
3. **Hilbert-space martingale-difference noise attenuation**
   (`ProbabilityTheory.ruszczynskiNoise`,
   `ProbabilityTheory.isAlmostSupermartingale_ruszczynskiNoise_norm_sq`,
   `ProbabilityTheory.ae_tendsto_ruszczynski_noise_zero_on_event`,
   `ProbabilityTheory.ae_tendsto_ruszczynski_noise_zero_of_summable_integral`,
   `ProbabilityTheory.ae_tendsto_ruszczynski_noise_zero`): Robbins–Siegmund almost-supermartingale
   structure and almost-everywhere convergence to zero of the pure noise recursion
   `v_0 = 0`, `v_{n+1} = (1 - γ_n) • v_n + γ_n • d_n` in any complete real inner product space.
4. **Ruszczyński's stochastic tracking theorem and convergent-event tracking**
   (`ProbabilityTheory.ae_tendsto_ruszczynski_tracking_zero_of_summable_integral`,
   `ProbabilityTheory.ae_tendsto_ruszczynski_tracking_zero`,
   `ProbabilityTheory.ae_tendsto_ruszczynski_tracking_zero_of_lipschitz`,
   `ProbabilityTheory.ae_tendsto_ruszczynski_on_convergent_event_of_summable_integral`,
   `ProbabilityTheory.ae_tendsto_ruszczynski_on_convergent_event`,
   `ProbabilityTheory.ae_tendsto_weightedAvg_tracking_zero`,
   `ProbabilityTheory.ae_tendsto_weightedAvg_on_convergent_event`): pathwise Kushner–Clark noise
   splitting `Z_n = u_n + v_n` yielding almost-everywhere tracking `Z_n - g_n → 0` and eventwise
   convergence `g_n(ω) → ḡ ⟹ Z_n(ω) → ḡ` under standard Lean axioms.
5. **Non-vacuity and step-summability sharpness witnesses**
   (`ProbabilityTheory.exists_nontrivial_ruszczynski_tracking_bool`,
   `ProbabilityTheory.exists_summable_stepSize_tracking_not_tendsto_zero`).

## Main declarations

* `ProbabilityTheory.weightedAvgStepSize`: normalized weight ratio `s n / stepClock s (n + 1)`.
* `ProbabilityTheory.not_summable_weightedAvgStepSize`: Abel–Dini divergence of normalized weights.
* `ProbabilityTheory.ruszczynskiNoise`: pure martingale-difference moving-average recursion.
* `ProbabilityTheory.tendsto_tracking_of_tendsto`,
  `ProbabilityTheory.tendsto_tracking_of_drift_step`: deterministic vector-space tracking lemmas.
* `ProbabilityTheory.ae_tendsto_ruszczynski_noise_zero`: almost-everywhere decay of moving-average
  martingale noise in complete real inner product spaces.
* `ProbabilityTheory.ae_tendsto_ruszczynski_tracking_zero`: Ruszczyński's stochastic tracking
  theorem in complete real inner product spaces.
* `ProbabilityTheory.ae_tendsto_ruszczynski_on_convergent_event`: eventwise tracking along sample
  paths with convergent drift targets, without step-ratio drift rate conditions.
* `ProbabilityTheory.ae_tendsto_weightedAvg_tracking_zero`,
  `ProbabilityTheory.ae_tendsto_weightedAvg_on_convergent_event`: normalized cumulative
  weighted-average tracking corollaries.

## References

* Zih-Syuan Huang, Ching-pei Lee, *Regularized Adaptive Momentum Dual Averaging with an
  Efficient Inexact Subproblem Solver for Training Structured Neural Network*, arXiv:2403.14398
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### Normalized weighted-average step sizes and Abel–Dini divergence -/

section WeightedAvgStepSize

/-- Normalized step-size ratio `γ_n = s_n / ∑_{k=0}^n s_k = s_n / stepClock s (n + 1)` associated
with a scalar weight sequence `s : ℕ → ℝ`. -/
noncomputable def weightedAvgStepSize (s : ℕ → ℝ) (n : ℕ) : ℝ :=
  s n / stepClock s (n + 1)

/-- Function-level unfolding equation for `ProbabilityTheory.weightedAvgStepSize`. -/
theorem weightedAvgStepSize_def (s : ℕ → ℝ) :
    weightedAvgStepSize s = fun n ↦ s n / stepClock s (n + 1) := by
  rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.weightedAvgStepSize`. -/
@[simp, grind =]
theorem weightedAvgStepSize_apply (s : ℕ → ℝ) (n : ℕ) :
    weightedAvgStepSize s n = s n / stepClock s (n + 1) := by
  rfl

/-- At `n = 0`, any nonzero initial weight `s 0 ≠ 0` yields `weightedAvgStepSize s 0 = 1`. -/
theorem weightedAvgStepSize_zero {s : ℕ → ℝ} (hs0 : s 0 ≠ 0) :
    weightedAvgStepSize s 0 = 1 := by
  rw [weightedAvgStepSize_apply, stepClock_one, div_self hs0]

/-- Nonnegative weights yield nonnegative normalized step-size ratios. -/
theorem weightedAvgStepSize_nonneg {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n) (n : ℕ) :
    0 ≤ weightedAvgStepSize s n :=
  div_nonneg (hs n) (stepClock_nonneg hs (n + 1))

/-- Strictly positive weights yield strictly positive normalized step-size ratios. -/
theorem weightedAvgStepSize_pos {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (n : ℕ) :
    0 < weightedAvgStepSize s n := by
  have hnn : ∀ k, 0 ≤ s k := fun k ↦ (hs k).le
  have hden : 0 < stepClock s (n + 1) := by
    rw [stepClock_succ]
    exact add_pos_of_nonneg_of_pos (stepClock_nonneg hnn n) (hs n)
  exact div_pos (hs n) hden

/-- For any nonnegative weight sequence `s`, `weightedAvgStepSize s n ≤ 1` for all `n : ℕ`. -/
theorem weightedAvgStepSize_le_one {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n) (n : ℕ) :
    weightedAvgStepSize s n ≤ 1 := by
  rw [weightedAvgStepSize_apply]
  by_cases hden : stepClock s (n + 1) = 0
  · rw [hden, div_zero]
    exact zero_le_one
  · have hpos : 0 < stepClock s (n + 1) :=
      lt_of_le_of_ne (stepClock_nonneg hs (n + 1)) (Ne.symm hden)
    rw [div_le_one hpos, stepClock_succ]
    linarith [stepClock_nonneg hs n]

/-- For strictly positive weights `s`, `weightedAvgStepSize s (n + 1) < 1` for all `n : ℕ`. -/
theorem weightedAvgStepSize_lt_one_succ {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (n : ℕ) :
    weightedAvgStepSize s (n + 1) < 1 := by
  have hnn : ∀ k, 0 ≤ s k := fun k ↦ (hs k).le
  have hprev : 0 < stepClock s (n + 1) := by
    rw [stepClock_succ]
    exact add_pos_of_nonneg_of_pos (stepClock_nonneg hnn n) (hs n)
  have hden : 0 < stepClock s (n + 2) := by
    rw [stepClock_succ]
    linarith [hs (n + 1)]
  rw [weightedAvgStepSize_apply, div_lt_one hden, stepClock_succ]
  linarith

/-- **Abel–Dini divergence theorem for normalized weight ratios**: if `s : ℕ → ℝ` is nonnegative
and non-summable, then `weightedAvgStepSize s` (`n ↦ s n / ∑_{k=0}^n s k`) is also non-summable. -/
theorem not_summable_weightedAvgStepSize {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n) (hns : ¬ Summable s) :
    ¬ Summable (weightedAvgStepSize s) := by
  intro hsum
  have hclock_top : Tendsto (stepClock s) atTop atTop :=
    (tendsto_stepClock_atTop_iff_not_summable hs).mpr hns
  have htail : Tendsto (fun N ↦ ∑' j, weightedAvgStepSize s (j + N)) atTop (𝓝 0) :=
    tendsto_sum_nat_add (weightedAvgStepSize s)
  obtain ⟨N, hN⟩ := (htail.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  obtain ⟨M, hMN, hM_gt⟩ :=
    ((eventually_ge_atTop N).and
      (hclock_top.eventually_gt_atTop (max 1 (2 * stepClock s N)))).exists
  have hM_pos : 0 < stepClock s M := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hM_gt.le)
  have hterm_le : ∀ k ∈ Finset.Ico N M, s k / stepClock s M ≤ weightedAvgStepSize s k := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [weightedAvgStepSize_apply]
    by_cases hsk : s k = 0
    · simp [hsk]
    · have hsk_pos : 0 < s k := lt_of_le_of_ne (hs k) (Ne.symm hsk)
      have hk1_pos : 0 < stepClock s (k + 1) := by
        rw [stepClock_succ]
        exact add_pos_of_nonneg_of_pos (stepClock_nonneg hs k) hsk_pos
      exact div_le_div_of_nonneg_left (hs k) hk1_pos (stepClock_mono hs (Nat.succ_le_of_lt hk.2))
  have hsum_le : (stepClock s M - stepClock s N) / stepClock s M ≤ 1 / 2 := by
    calc (stepClock s M - stepClock s N) / stepClock s M
        = (∑ k ∈ Finset.Ico N M, s k) / stepClock s M := by rw [stepClock_sub_of_le hMN]
      _ = ∑ k ∈ Finset.Ico N M, s k / stepClock s M := Finset.sum_div _ _ _
      _ ≤ ∑ k ∈ Finset.Ico N M, weightedAvgStepSize s k := Finset.sum_le_sum hterm_le
      _ ≤ ∑' j, weightedAvgStepSize s (j + N) := by
          rw [Finset.sum_Ico_eq_sum_range]
          simpa only [add_comm N] using
            ((summable_nat_add_iff N).mpr hsum).sum_le_tsum (Finset.range (M - N))
              fun _ _ ↦ weightedAvgStepSize_nonneg hs _
      _ ≤ 1 / 2 := hN.le
  have hlin : stepClock s M - stepClock s N ≤ (1 / 2) * stepClock s M :=
    (div_le_iff₀ hM_pos).mp hsum_le
  have h2 : 2 * stepClock s N < stepClock s M := lt_of_le_of_lt (le_max_right _ _) hM_gt
  linarith

/-- If `s : ℕ → ℝ` is nonnegative and non-summable and `n ↦ (weightedAvgStepSize s n) ^ 2` is
summable, then `weightedAvgStepSize s` is a Robbins–Monro step-size schedule. -/
theorem isRobbinsMonroStepSize_weightedAvgStepSize {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n)
    (hns : ¬ Summable s) (hsq : Summable (fun n ↦ weightedAvgStepSize s n ^ 2)) :
    IsRobbinsMonroStepSize (weightedAvgStepSize s) :=
  isRobbinsMonroStepSize_iff.mpr
    ⟨weightedAvgStepSize_nonneg hs, not_summable_weightedAvgStepSize hs hns, hsq⟩

/-- **Weighted-sum to moving-average recursion identity (padded at `n = 0`)**: if `V 0 = 0` and
`V (n + 1) = V n + s n • G n` with `0 < s n`, then for any initial vector `Z 0` the sequence
satisfying `Z (n + 1) = (stepClock s (n + 1))⁻¹ • V (n + 1)` obeys the convex tracking recursion
`Z (n + 1) = (1 - weightedAvgStepSize s n) • Z n + weightedAvgStepSize s n • G n` for all `n`. -/
theorem weightedAvg_succ_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) {V G Z : ℕ → E}
    (hV0 : V 0 = 0) (hV : ∀ n, V (n + 1) = V n + s n • G n)
    (hZ : ∀ n, Z (n + 1) = (stepClock s (n + 1))⁻¹ • V (n + 1)) (n : ℕ) :
    Z (n + 1) = (1 - weightedAvgStepSize s n) • Z n + weightedAvgStepSize s n • G n := by
  have hnn : ∀ k, 0 ≤ s k := fun k ↦ (hs k).le
  cases n with
  | zero =>
    rw [hZ 0, stepClock_one, hV 0, hV0, weightedAvgStepSize_zero (hs 0).ne', sub_self, zero_smul,
      one_smul, zero_add, zero_add, inv_smul_smul₀ (hs 0).ne']
  | succ k =>
    have hk1_pos : 0 < stepClock s (k + 1) := by
      rw [stepClock_succ]
      exact add_pos_of_nonneg_of_pos (stepClock_nonneg hnn k) (hs k)
    have hsum_ne : stepClock s (k + 1) + s (k + 1) ≠ 0 :=
      (add_pos_of_nonneg_of_pos hk1_pos.le (hs (k + 1))).ne'
    have hcoeff : (1 - weightedAvgStepSize s (k + 1)) * (stepClock s (k + 1))⁻¹ =
        (stepClock s (k + 2))⁻¹ := by
      rw [weightedAvgStepSize_apply, stepClock_succ (a := s) (n := k + 1)]
      field_simp [hk1_pos.ne', hsum_ne]
      ring
    rw [hZ (k + 1), hZ k, smul_smul, hcoeff, hV (k + 1), smul_add, weightedAvgStepSize_apply,
      div_eq_inv_mul, mul_smul]

/-- **Unpadded normalized weighted-average recursion**: setting
`A n = (stepClock s (n + 1))⁻¹ • V (n + 1)` with `V 0 = 0`, `V (n + 1) = V n + s n • G n`, and
`0 < s n`, one has `A 0 = G 0` and
`A (n + 1) = (1 - weightedAvgStepSize s (n + 1)) • A n + weightedAvgStepSize s (n + 1) • G (n + 1)`
for all `n : ℕ`. -/
theorem weightedAvg_unpadded_succ_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) {V G : ℕ → E}
    (hV0 : V 0 = 0) (hV : ∀ n, V (n + 1) = V n + s n • G n) :
    (stepClock s 1)⁻¹ • V 1 = G 0 ∧
      ∀ n, (stepClock s (n + 2))⁻¹ • V (n + 2) =
        (1 - weightedAvgStepSize s (n + 1)) • ((stepClock s (n + 1))⁻¹ • V (n + 1)) +
          weightedAvgStepSize s (n + 1) • G (n + 1) := by
  refine ⟨by rw [stepClock_one, hV 0, hV0, zero_add, inv_smul_smul₀ (hs 0).ne'], fun n ↦ ?_⟩
  let Z : ℕ → E := Nat.rec 0 fun m _ ↦ (stepClock s (m + 1))⁻¹ • V (m + 1)
  exact weightedAvg_succ_eq (Z := Z) hs hV0 hV (fun _ ↦ rfl) (n + 1)

end WeightedAvgStepSize

/-! ### Deterministic vector-space tracking lemmas -/

section DeterministicTracking

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Deterministic Cesàro / convex-averaging tracking lemma**: if `γ : ℕ → ℝ` is nonnegative,
non-summable, and eventually bounded above by `1`, and `z, g : ℕ → E` satisfy
`z (n + 1) = (1 - γ n) • z n + γ n • g n` eventually with `g n → gBar`, then `z n → gBar`. -/
theorem tendsto_tracking_of_tendsto {γ : ℕ → ℝ} {z g : ℕ → E} {gBar : E}
    (hγ_nn : ∀ n, 0 ≤ γ n) (hγ_ns : ¬ Summable γ) (hγ_le : ∀ᶠ n in atTop, γ n ≤ 1)
    (hz : ∀ᶠ n in atTop, z (n + 1) = (1 - γ n) • z n + γ n • g n)
    (hg : Tendsto g atTop (𝓝 gBar)) :
    Tendsto z atTop (𝓝 gBar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hg ⊢
  refine tendsto_zero_of_contraction_perturbation (fun n ↦ norm_nonneg (z n - gBar)) hγ_nn
    (fun _ ↦ le_rfl) hγ_ns hγ_le hg summable_zero ?_
  filter_upwards [hγ_le, hz] with n hle hzn
  have h1 : 0 ≤ 1 - γ n := sub_nonneg.mpr hle
  have hsub : z (n + 1) - gBar = (1 - γ n) • (z n - gBar) + γ n • (g n - gBar) := by
    have hgBar : (1 - γ n) • gBar + γ n • gBar = gBar := by
      rw [← add_smul, sub_add_cancel, one_smul]
    rw [hzn, smul_sub, smul_sub]
    calc (1 - γ n) • z n + γ n • g n - gBar
        = (1 - γ n) • z n + γ n • g n - ((1 - γ n) • gBar + γ n • gBar) := by rw [hgBar]
      _ = (1 - γ n) • z n - (1 - γ n) • gBar + (γ n • g n - γ n • gBar) := by abel
  calc ‖z (n + 1) - gBar‖
      = ‖(1 - γ n) • (z n - gBar) + γ n • (g n - gBar)‖ := by rw [hsub]
    _ ≤ ‖(1 - γ n) • (z n - gBar)‖ + ‖γ n • (g n - gBar)‖ := norm_add_le _ _
    _ = (1 - γ n) * ‖z n - gBar‖ + γ n * ‖g n - gBar‖ + 0 := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg (hγ_nn n), add_zero]

/-- **Deterministic drift-increment tracking lemma**: if `γ : ℕ → ℝ` is nonnegative, non-summable,
and eventually in `(0, 1]`, and `z, g : ℕ → E` satisfy `z (n + 1) = (1 - γ n) • z n + γ n • g n`
eventually with `(γ n)⁻¹ * ‖g (n + 1) - g n‖ → 0`, then both `z n - g n → 0` and
`z (n + 1) - g n → 0` as `n → ∞`. -/
theorem tendsto_tracking_of_drift_step {γ : ℕ → ℝ} {z g : ℕ → E}
    (hγ_nn : ∀ n, 0 ≤ γ n) (hγ_ns : ¬ Summable γ)
    (hγ_pos : ∀ᶠ n in atTop, 0 < γ n) (hγ_le : ∀ᶠ n in atTop, γ n ≤ 1)
    (hz : ∀ᶠ n in atTop, z (n + 1) = (1 - γ n) • z n + γ n • g n)
    (hdrift : Tendsto (fun n ↦ (γ n)⁻¹ * ‖g (n + 1) - g n‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ z n - g n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ z (n + 1) - g n) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n ↦ ‖z n - g n‖) atTop (𝓝 0) := by
    refine tendsto_zero_of_contraction_perturbation (fun n ↦ norm_nonneg (z n - g n)) hγ_nn
      (fun _ ↦ le_rfl) hγ_ns hγ_le hdrift summable_zero ?_
    filter_upwards [hγ_pos, hγ_le, hz] with n hpos hle hzn
    have h1 : 0 ≤ 1 - γ n := sub_nonneg.mpr hle
    have hsub : z (n + 1) - g (n + 1) = (1 - γ n) • (z n - g n) + (g n - g (n + 1)) := by
      have hgn : (1 - γ n) • g n + γ n • g n = g n := by
        rw [← add_smul, sub_add_cancel, one_smul]
      rw [hzn, smul_sub]
      calc (1 - γ n) • z n + γ n • g n - g (n + 1)
          = (1 - γ n) • z n + γ n • g n - ((1 - γ n) • g n + γ n • g n) + (g n - g (n + 1)) := by
            rw [hgn]; abel
        _ = (1 - γ n) • z n - (1 - γ n) • g n + (g n - g (n + 1)) := by abel
    calc ‖z (n + 1) - g (n + 1)‖
        = ‖(1 - γ n) • (z n - g n) + (g n - g (n + 1))‖ := by rw [hsub]
      _ ≤ ‖(1 - γ n) • (z n - g n)‖ + ‖g n - g (n + 1)‖ := norm_add_le _ _
      _ = (1 - γ n) * ‖z n - g n‖ + γ n * ((γ n)⁻¹ * ‖g (n + 1) - g n‖) + 0 := by
          rw [norm_smul, Real.norm_of_nonneg h1, norm_sub_rev (g n) (g (n + 1)),
            ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, add_zero]
  have hsub_zero : Tendsto (fun n ↦ z n - g n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr h0
  refine ⟨hsub_zero, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
  filter_upwards [hγ_le, hz] with n hle hzn
  have h1 : 0 ≤ 1 - γ n := sub_nonneg.mpr hle
  have h1_le : 1 - γ n ≤ 1 := sub_le_self 1 (hγ_nn n)
  have hstep : z (n + 1) - g n = (1 - γ n) • (z n - g n) := by
    have hgn : (1 - γ n) • g n + γ n • g n = g n := by
      rw [← add_smul, sub_add_cancel, one_smul]
    rw [hzn, smul_sub]
    calc (1 - γ n) • z n + γ n • g n - g n
        = (1 - γ n) • z n + γ n • g n - ((1 - γ n) • g n + γ n • g n) := by rw [hgn]
      _ = (1 - γ n) • z n - (1 - γ n) • g n := by abel
  rw [hstep, norm_smul, Real.norm_of_nonneg h1]
  exact mul_le_of_le_one_left (norm_nonneg _) h1_le

/-- **Deterministic Lipschitz-drift tracking corollary**: if the target drift increments satisfy
`‖g (n + 1) - g n‖ ≤ L * ‖X (n + 1) - X n‖` eventually and `(γ n)⁻¹ * ‖X (n + 1) - X n‖ → 0`, then
`z n - g n → 0` and `z (n + 1) - g n → 0`. -/
theorem tendsto_tracking_of_lipschitz_drift {F : Type*} [SeminormedAddCommGroup F]
    {γ : ℕ → ℝ} {z g : ℕ → E} {X : ℕ → F} {L : ℝ}
    (hγ_nn : ∀ n, 0 ≤ γ n) (hγ_ns : ¬ Summable γ)
    (hγ_pos : ∀ᶠ n in atTop, 0 < γ n) (hγ_le : ∀ᶠ n in atTop, γ n ≤ 1)
    (hz : ∀ᶠ n in atTop, z (n + 1) = (1 - γ n) • z n + γ n • g n)
    (hlip : ∀ᶠ n in atTop, ‖g (n + 1) - g n‖ ≤ L * ‖X (n + 1) - X n‖)
    (hstep : Tendsto (fun n ↦ (γ n)⁻¹ * ‖X (n + 1) - X n‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ z n - g n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ z (n + 1) - g n) atTop (𝓝 0) := by
  refine tendsto_tracking_of_drift_step hγ_nn hγ_ns hγ_pos hγ_le hz ?_
  have hupper : Tendsto (fun n ↦ max L 0 * ((γ n)⁻¹ * ‖X (n + 1) - X n‖)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hstep.const_mul (max L 0)
  refine squeeze_zero'
    (Eventually.of_forall fun n ↦ mul_nonneg (inv_nonneg.mpr (hγ_nn n)) (norm_nonneg _)) ?_ hupper
  filter_upwards [hlip] with n hln
  calc (γ n)⁻¹ * ‖g (n + 1) - g n‖
      ≤ (γ n)⁻¹ * (L * ‖X (n + 1) - X n‖) :=
        mul_le_mul_of_nonneg_left hln (inv_nonneg.mpr (hγ_nn n))
    _ ≤ (γ n)⁻¹ * (max L 0 * ‖X (n + 1) - X n‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
          (inv_nonneg.mpr (hγ_nn n))
    _ = max L 0 * ((γ n)⁻¹ * ‖X (n + 1) - X n‖) := by ring

end DeterministicTracking

/-! ### Pure martingale-difference moving-average noise and Robbins–Siegmund attenuation -/

section NoiseRecursion

/-- Pure martingale-difference moving-average recursion `v_0 = 0`,
`v_{n+1}(ω) = (1 - γ_n) • v_n(ω) + γ_n • d_n(ω)`. -/
def ruszczynskiNoise {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (γ : ℕ → ℝ) (d : ℕ → Ω → E) : ℕ → Ω → E
  | 0, _ => 0
  | n + 1, ω => (1 - γ n) • ruszczynskiNoise γ d n ω + γ n • d n ω

/-- Initial condition `ruszczynskiNoise γ d 0 ω = 0`. -/
@[simp, grind =]
theorem ruszczynskiNoise_zero {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (γ : ℕ → ℝ) (d : ℕ → Ω → E) (ω : Ω) :
    ruszczynskiNoise γ d 0 ω = 0 := by
  rfl

/-- One-step recursion formula for `ProbabilityTheory.ruszczynskiNoise`. -/
@[simp, grind =]
theorem ruszczynskiNoise_succ {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (γ : ℕ → ℝ) (d : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    ruszczynskiNoise γ d (n + 1) ω = (1 - γ n) • ruszczynskiNoise γ d n ω + γ n • d n ω := by
  rfl

/-- Zero step-size schedule yields identically zero moving-average noise. -/
@[simp]
theorem ruszczynskiNoise_zero_left {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (d : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    ruszczynskiNoise 0 d n ω = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Zero noise sequence yields identically zero moving-average noise. -/
@[simp]
theorem ruszczynskiNoise_zero_right {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (γ : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    ruszczynskiNoise γ (0 : ℕ → Ω → E) n ω = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [ih]

/-- If `d n` is `ℱ (n + 1)`-strongly measurable for every `n : ℕ`, then `ruszczynskiNoise γ d`
is strongly adapted to `ℱ`. -/
theorem stronglyAdapted_ruszczynskiNoise {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ℱ : Filtration ℕ mΩ}
    (γ : ℕ → ℝ) {d : ℕ → Ω → E}
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n)) :
    StronglyAdapted ℱ (ruszczynskiNoise γ d) := by
  intro n
  induction n with
  | zero =>
    change StronglyMeasurable[ℱ 0] (0 : Ω → E)
    exact stronglyMeasurable_zero
  | succ k ih =>
    have hprev : StronglyMeasurable[ℱ (k + 1)] (ruszczynskiNoise γ d k) :=
      ih.mono (ℱ.mono (Nat.le_succ k))
    change StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ (1 - γ k) • ruszczynskiNoise γ d k ω + γ k • d k ω)
    exact (hprev.const_smul (1 - γ k)).add ((hd k).const_smul (γ k))

/-- If every `d k` lies in `L^p(μ; E)`, then every `ruszczynskiNoise γ d n` lies in `L^p(μ; E)`. -/
theorem memLp_ruszczynskiNoise {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {p : ℝ≥0∞}
    (γ : ℕ → ℝ) {d : ℕ → Ω → E} (hd_Lp : ∀ k, MemLp (d k) p μ) (n : ℕ) :
    MemLp (ruszczynskiNoise γ d n) p μ := by
  induction n with
  | zero =>
    change MemLp (0 : Ω → E) p μ
    exact MemLp.zero
  | succ k ih =>
    change MemLp (fun ω ↦ (1 - γ k) • ruszczynskiNoise γ d k ω + γ k • d k ω) p μ
    exact (ih.const_smul (1 - γ k)).add ((hd_Lp k).const_smul (γ k))

end NoiseRecursion

section NoiseAttenuation

private lemma tendsto_zero_of_tendsto_of_summable_mul {a u : ℕ → ℝ} {v : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hns : ¬ Summable a) (hv0 : 0 ≤ v)
    (hu_lim : Tendsto u atTop (𝓝 v)) (hsum : Summable (fun n ↦ a n * u n)) :
    Tendsto u atTop (𝓝 0) := by
  have hv_eq : v = 0 := by
    by_contra hne
    have hv_pos : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hne)
    have hev : ∀ᶠ n in atTop, v / 2 ≤ u n :=
      (hu_lim.eventually (lt_mem_nhds (half_lt_self hv_pos))).mono fun _ h ↦ h.le
    obtain ⟨N, hN⟩ := hev.exists_forall_of_atTop
    have hshift : Summable (fun k ↦ (v / 2) * a (k + N)) := by
      refine Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (half_pos hv_pos).le (ha (k + N)))
        (fun k ↦ ?_) ((summable_nat_add_iff N).mpr hsum)
      calc (v / 2) * a (k + N)
          = a (k + N) * (v / 2) := mul_comm _ _
        _ ≤ a (k + N) * u (k + N) := mul_le_mul_of_nonneg_left (hN (k + N) (Nat.le_add_left N k))
            (ha (k + N))
    have ha_shift : Summable (fun k ↦ a (k + N)) := by
      simpa only [inv_mul_cancel_left₀ (half_pos hv_pos).ne'] using
        hshift.mul_left (v / 2)⁻¹
    exact hns ((summable_nat_add_iff N).mp ha_shift)
  exact hv_eq ▸ hu_lim

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Conditional expectation identity for the squared norm of `ruszczynskiNoise γ d`:
`μ[‖v_{n+1}‖^2 | ℱ_n] =ᵐ[μ] (1 - γ_n)^2 * ‖v_n‖^2 + γ_n^2 * μ[‖d_n‖^2 | ℱ_n]`. -/
private lemma condExp_ruszczynskiNoise_norm_sq_succ_ae_eq
    {γ : ℕ → ℝ} {d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ)
    (hd_L2 : ∀ n, MemLp (d n) 2 μ) (n : ℕ) :
    μ[fun ω ↦ ‖ruszczynskiNoise γ d (n + 1) ω‖ ^ 2 | ℱ n] =ᵐ[μ]
      fun ω ↦ (1 - γ n) ^ 2 * ‖ruszczynskiNoise γ d n ω‖ ^ 2 +
        γ n ^ 2 * μ[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] ω := by
  have : IsFiniteMeasure (μ.trim (ℱ.le n)) := isFiniteMeasure_trim (ℱ.le n)
  let v := ruszczynskiNoise γ d
  have hv_meas : StronglyMeasurable[ℱ n] (v n) :=
    stronglyAdapted_ruszczynskiNoise γ hd.stronglyMeasurable_succ n
  have hv_L2 : MemLp (v n) 2 μ := memLp_ruszczynskiNoise γ hd_L2 n
  let f₁ : Ω → ℝ := fun ω ↦ (1 - γ n) ^ 2 * ‖v n ω‖ ^ 2
  let f₂ : Ω → ℝ := fun ω ↦ (2 * (1 - γ n) * γ n) * ⟪v n ω, d n ω⟫_ℝ
  let f₃ : Ω → ℝ := fun ω ↦ γ n ^ 2 * ‖d n ω‖ ^ 2
  have hpoint : (fun ω ↦ ‖v (n + 1) ω‖ ^ 2) = fun ω ↦ (f₁ ω + f₂ ω) + f₃ ω := by
    ext ω
    simp only [v, ruszczynskiNoise_succ, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, inner_smul_left, inner_smul_right, conj_trivial, f₁, f₂, f₃]
    ring
  have hf₁_meas : StronglyMeasurable[ℱ n] f₁ :=
    stronglyMeasurable_const.mul (hv_meas.norm.pow 2)
  have hf₁_int : Integrable f₁ μ :=
    (hv_L2.integrable_norm_pow two_ne_zero).const_mul ((1 - γ n) ^ 2)
  have hf₂_int : Integrable f₂ μ :=
    (hd.integrable_inner_left hv_L2 (hd_L2 n)).const_mul (2 * (1 - γ n) * γ n)
  have hf₃_int : Integrable f₃ μ :=
    ((hd_L2 n).integrable_norm_pow two_ne_zero).const_mul (γ n ^ 2)
  have hc_add₁ : μ[fun ω ↦ (f₁ ω + f₂ ω) + f₃ ω | ℱ n] =ᵐ[μ]
      μ[fun ω ↦ f₁ ω + f₂ ω | ℱ n] + μ[f₃ | ℱ n] :=
    condExp_add (hf₁_int.add hf₂_int) hf₃_int (ℱ n)
  have hc_add₂ : μ[fun ω ↦ f₁ ω + f₂ ω | ℱ n] =ᵐ[μ] μ[f₁ | ℱ n] + μ[f₂ | ℱ n] :=
    condExp_add hf₁_int hf₂_int (ℱ n)
  have hc₁ : μ[f₁ | ℱ n] = f₁ :=
    condExp_of_stronglyMeasurable (ℱ.le n) hf₁_meas hf₁_int
  have hc₂ : μ[f₂ | ℱ n] =ᵐ[μ] 0 := by
    have hsmul : μ[f₂ | ℱ n] =ᵐ[μ]
        (2 * (1 - γ n) * γ n) • μ[fun ω ↦ ⟪v n ω, d n ω⟫_ℝ | ℱ n] :=
      condExp_smul (2 * (1 - γ n) * γ n) (fun ω ↦ ⟪v n ω, d n ω⟫_ℝ) (ℱ n)
    filter_upwards [hsmul, hd.condExp_inner_left_ae_eq_zero hv_meas hv_L2 (hd_L2 n)] with ω hs hz
    simp [hs, hz]
  have hc₃ : μ[f₃ | ℱ n] =ᵐ[μ] fun ω ↦ γ n ^ 2 * μ[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] ω :=
    condExp_smul (γ n ^ 2) (fun ω' ↦ ‖d n ω'‖ ^ 2) (ℱ n)
  rw [hpoint]
  filter_upwards [hc_add₁, hc_add₂, hc₂, hc₃] with ω ha₁ ha₂ h₂ h₃
  simp only [Pi.add_apply, Pi.zero_apply] at ha₁ ha₂ h₂ ⊢
  rw [ha₁, ha₂, hc₁, h₂, h₃]
  ring

/-- **Robbins–Siegmund almost-supermartingale structure of `‖ruszczynskiNoise γ d‖^2`**: for any
nonnegative step sequence `γ : ℕ → ℝ` and square-integrable martingale difference `d` on a finite
measure space, `V_n = ‖v_n‖^2` forms an `IsAlmostSupermartingale` quadruple with multiplicative
growth `β_n = γ_n^2`, dissipation `D_n = γ_n ‖v_n‖^2`, and conditional noise
`ξ_n = γ_n^2 μ[‖d_n‖^2 | ℱ_n]`. -/
theorem isAlmostSupermartingale_ruszczynskiNoise_norm_sq
    {γ : ℕ → ℝ} (hγ_nn : ∀ n, 0 ≤ γ n) {d : ℕ → Ω → E}
    (hd : IsMartingaleDifference d ℱ μ) (hd_L2 : ∀ n, MemLp (d n) 2 μ) :
    IsAlmostSupermartingale
      (fun n ω ↦ ‖ruszczynskiNoise γ d n ω‖ ^ 2)
      (fun n _ ↦ γ n ^ 2)
      (fun n ω ↦ γ n * ‖ruszczynskiNoise γ d n ω‖ ^ 2)
      (fun n ω ↦ γ n ^ 2 * μ[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] ω) ℱ μ := by
  have hv_adp := stronglyAdapted_ruszczynskiNoise γ hd.stronglyMeasurable_succ
  have hv_L2 := memLp_ruszczynskiNoise γ hd_L2
  refine isAlmostSupermartingale_iff.mpr
    ⟨fun n ↦ (hv_adp n).norm.pow 2,
     fun _ ↦ stronglyMeasurable_const,
     fun n ↦ stronglyMeasurable_const.mul ((hv_adp n).norm.pow 2),
     fun _ ↦ stronglyMeasurable_const.mul stronglyMeasurable_condExp,
     fun n ↦ (hv_L2 n).integrable_norm_pow two_ne_zero,
     fun _ ↦ ae_of_all _ fun _ ↦ sq_nonneg _,
     fun _ ↦ ae_of_all _ fun _ ↦ sq_nonneg _,
     fun n ↦ ae_of_all _ fun _ ↦ mul_nonneg (hγ_nn n) (sq_nonneg _),
     fun n ↦ ?_,
     fun n ↦ ?_⟩
  · filter_upwards [condExp_nonneg (ae_of_all _ fun ω' ↦ sq_nonneg ‖d n ω'‖)] with ω hω
    exact mul_nonneg (sq_nonneg (γ n)) hω
  · filter_upwards [condExp_ruszczynskiNoise_norm_sq_succ_ae_eq hd hd_L2 n] with ω hω
    rw [hω]
    nlinarith [hγ_nn n, sq_nonneg ‖ruszczynskiNoise γ d n ω‖]

/-- **Eventwise martingale-noise attenuation**: if `γ` is a Robbins–Monro step-size schedule and
`d` is a square-integrable martingale difference on a finite measure space, then for `μ`-almost
every `ω`, summability of `∑_n γ_n^2 μ[‖d_n‖^2 | ℱ_n](ω)` implies `ruszczynskiNoise γ d n ω → 0`. -/
theorem ae_tendsto_ruszczynski_noise_zero_on_event
    {γ : ℕ → ℝ} (hγ : IsRobbinsMonroStepSize γ) {d : ℕ → Ω → E}
    (hd : IsMartingaleDifference d ℱ μ) (hd_L2 : ∀ n, MemLp (d n) 2 μ) :
    ∀ᵐ ω ∂μ, Summable (fun n ↦ γ n ^ 2 * μ[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] ω) →
      Tendsto (fun n ↦ ruszczynskiNoise γ d n ω) atTop (𝓝 0) := by
  have hasm := isAlmostSupermartingale_ruszczynskiNoise_norm_sq hγ.nonneg hd hd_L2
  filter_upwards [hasm.ae_summable_and_exists_tendsto_on_event] with ω hω hξ_sum
  obtain ⟨hD_sum, v, hv0, hv_lim⟩ := hω hγ.summable_sq hξ_sum
  have hsq_zero : Tendsto (fun n ↦ ‖ruszczynskiNoise γ d n ω‖ ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_tendsto_of_summable_mul hγ.nonneg hγ.not_summable hv0 hv_lim hD_sum
  have hnorm_zero : Tendsto (fun n ↦ ‖ruszczynskiNoise γ d n ω‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero

/-- **Martingale-noise attenuation under summable expected squared increments**: if `γ` is a
Robbins–Monro step-size schedule, `d` is a square-integrable martingale difference on a finite
measure space, and `∑_n γ_n^2 ∫ ‖d_n‖^2 ∂μ < ∞`, then `ruszczynskiNoise γ d n ω → 0` for
`μ`-almost every `ω`. -/
theorem ae_tendsto_ruszczynski_noise_zero_of_summable_integral
    {γ : ℕ → ℝ} (hγ : IsRobbinsMonroStepSize γ) {d : ℕ → Ω → E}
    (hd : IsMartingaleDifference d ℱ μ) (hd_L2 : ∀ n, MemLp (d n) 2 μ)
    (hsum : Summable (fun n ↦ γ n ^ 2 * ∫ ω, ‖d n ω‖ ^ 2 ∂μ)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ruszczynskiNoise γ d n ω) atTop (𝓝 0) := by
  let ξ : ℕ → Ω → ℝ := fun n ω ↦ γ n ^ 2 * μ[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] ω
  have hξ_int : ∀ n, Integrable (ξ n) μ := fun n ↦
    integrable_condExp.const_mul (γ n ^ 2)
  have hξ_nn : ∀ n, 0 ≤ᵐ[μ] ξ n := fun n ↦ by
    filter_upwards [condExp_nonneg (ae_of_all _ fun ω' ↦ sq_nonneg ‖d n ω'‖)] with ω hω
    exact mul_nonneg (sq_nonneg (γ n)) hω
  have hξ_sum : Summable (fun n ↦ ∫ ω, ξ n ω ∂μ) := by
    refine hsum.congr fun n ↦ ?_
    have : IsFiniteMeasure (μ.trim (ℱ.le n)) := isFiniteMeasure_trim (ℱ.le n)
    dsimp only [ξ]
    rw [integral_const_mul, integral_condExp (ℱ.le n)]
  filter_upwards [ae_tendsto_ruszczynski_noise_zero_on_event hγ hd hd_L2,
    ae_summable_of_nonneg_of_summable_integral hξ_int hξ_nn hξ_sum] with ω hω hξω
  exact hω hξω

/-- **Martingale-noise attenuation under uniformly bounded second moments**: if `γ` is a
Robbins–Monro step-size schedule and `d` is a square-integrable martingale difference on a finite
measure space with `∃ C, ∀ n, ∫ ‖d_n‖^2 ∂μ ≤ C`, then `ruszczynskiNoise γ d n ω → 0` for
`μ`-almost every `ω`. -/
theorem ae_tendsto_ruszczynski_noise_zero
    {γ : ℕ → ℝ} (hγ : IsRobbinsMonroStepSize γ) {d : ℕ → Ω → E}
    (hd : IsMartingaleDifference d ℱ μ) (hd_L2 : ∀ n, MemLp (d n) 2 μ)
    (hbdd : ∃ C : ℝ, ∀ n, ∫ ω, ‖d n ω‖ ^ 2 ∂μ ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ruszczynskiNoise γ d n ω) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hbdd
  refine ae_tendsto_ruszczynski_noise_zero_of_summable_integral hγ hd hd_L2 ?_
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (sq_nonneg (γ n)) (integral_nonneg fun _ ↦ sq_nonneg _))
    (fun n ↦ mul_le_mul_of_nonneg_left ((hC n).trans (le_max_left C 0)) (sq_nonneg (γ n)))
    (hγ.summable_sq.mul_right (max C 0))

end NoiseAttenuation

/-! ### Ruszczyński's stochastic tracking theorem and convergent-event tracking -/

section StochasticTracking

private lemma noiseless_part_rec {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    {γ : ℕ → ℝ} {Z g d : ℕ → Ω → E} {ω : Ω} {n : ℕ}
    (hZ : Z (n + 1) ω = (1 - γ n) • Z n ω + γ n • (g n ω + d n ω)) :
    Z (n + 1) ω - ruszczynskiNoise γ d (n + 1) ω =
      (1 - γ n) • (Z n ω - ruszczynskiNoise γ d n ω) + γ n • g n ω := by
  rw [hZ, ruszczynskiNoise_succ, smul_add, smul_sub]
  abel

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]

/-- **Ruszczyński's stochastic tracking lemma (summable variance-series form)**: if `γ` is an
eventually positive Robbins–Monro step-size schedule, `d` is a square-integrable martingale
difference with `∑_n γ_n^2 ∫ ‖d_n‖^2 ∂μ < ∞`,
`Z (n + 1) ω = (1 - γ n) • Z n ω + γ n • (g n ω + d n ω)` eventually for `μ`-a.e. `ω`, and
`(γ n)⁻¹ * ‖g (n + 1) ω - g n ω‖ → 0` for `μ`-a.e. `ω`, then both `Z n ω - g n ω → 0` and
`Z (n + 1) ω - g n ω → 0` hold for `μ`-almost every `ω`. -/
theorem ae_tendsto_ruszczynski_tracking_zero_of_summable_integral
    {γ : ℕ → ℝ} (hγ : IsRobbinsMonroStepSize γ) (hγ_pos : ∀ᶠ n in atTop, 0 < γ n)
    {Z g d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ) (hd_L2 : ∀ n, MemLp (d n) 2 μ)
    (hsum : Summable (fun n ↦ γ n ^ 2 * ∫ ω, ‖d n ω‖ ^ 2 ∂μ))
    (hZ : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, Z (n + 1) ω = (1 - γ n) • Z n ω + γ n • (g n ω + d n ω))
    (hdrift : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (γ n)⁻¹ * ‖g (n + 1) ω - g n ω‖) atTop (𝓝 0)) :
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ Z n ω - g n ω) atTop (𝓝 0)) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Z (n + 1) ω - g n ω) atTop (𝓝 0) := by
  have hγ_le : ∀ᶠ n in atTop, γ n ≤ 1 :=
    (hγ.tendsto_zero.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  refine eventually_and.mp ?_
  filter_upwards [ae_tendsto_ruszczynski_noise_zero_of_summable_integral hγ hd hd_L2 hsum,
    hZ, hdrift] with ω hv_zero hZω hdriftω
  let u : ℕ → E := fun n ↦ Z n ω - ruszczynskiNoise γ d n ω
  have hu_rec : ∀ᶠ n in atTop, u (n + 1) = (1 - γ n) • u n + γ n • g n ω :=
    hZω.mono fun n hn ↦ noiseless_part_rec hn
  obtain ⟨hu0, hu1⟩ :=
    tendsto_tracking_of_drift_step hγ.nonneg hγ.not_summable hγ_pos hγ_le hu_rec hdriftω
  have hv_succ : Tendsto (fun n ↦ ruszczynskiNoise γ d (n + 1) ω) atTop (𝓝 0) :=
    hv_zero.comp (tendsto_add_atTop_nat 1)
  refine ⟨?_, ?_⟩
  · have hsum0 : Tendsto (fun n ↦ (u n - g n ω) + ruszczynskiNoise γ d n ω) atTop (𝓝 0) := by
      simpa only [add_zero] using hu0.add hv_zero
    exact hsum0.congr fun n ↦ by dsimp only [u]; abel
  · have hsum1 :
        Tendsto (fun n ↦ (u (n + 1) - g n ω) + ruszczynskiNoise γ d (n + 1) ω) atTop (𝓝 0) := by
      simpa only [add_zero] using hu1.add hv_succ
    exact hsum1.congr fun n ↦ by dsimp only [u]; abel

/-- **Ruszczyński's stochastic tracking lemma (uniformly bounded second moments)**: if `γ` is an
eventually positive Robbins–Monro step-size schedule, `d` is a square-integrable martingale
difference with uniformly bounded second moments `∃ C, ∀ n, ∫ ‖d_n‖^2 ∂μ ≤ C`,
`Z (n + 1) ω = (1 - γ n) • Z n ω + γ n • (g n ω + d n ω)` eventually for `μ`-a.e. `ω`, and
`(γ n)⁻¹ * ‖g (n + 1) ω - g n ω‖ → 0` for `μ`-a.e. `ω`, then `Z n ω - g n ω → 0` and
`Z (n + 1) ω - g n ω → 0` for `μ`-almost every `ω`. -/
theorem ae_tendsto_ruszczynski_tracking_zero
    {γ : ℕ → ℝ} (hγ : IsRobbinsMonroStepSize γ) (hγ_pos : ∀ᶠ n in atTop, 0 < γ n)
    {Z g d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ) (hd_L2 : ∀ n, MemLp (d n) 2 μ)
    (hbdd : ∃ C : ℝ, ∀ n, ∫ ω, ‖d n ω‖ ^ 2 ∂μ ≤ C)
    (hZ : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, Z (n + 1) ω = (1 - γ n) • Z n ω + γ n • (g n ω + d n ω))
    (hdrift : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (γ n)⁻¹ * ‖g (n + 1) ω - g n ω‖) atTop (𝓝 0)) :
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ Z n ω - g n ω) atTop (𝓝 0)) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Z (n + 1) ω - g n ω) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hbdd
  refine ae_tendsto_ruszczynski_tracking_zero_of_summable_integral hγ hγ_pos hd hd_L2 ?_ hZ hdrift
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (sq_nonneg (γ n)) (integral_nonneg fun _ ↦ sq_nonneg _))
    (fun n ↦ mul_le_mul_of_nonneg_left ((hC n).trans (le_max_left C 0)) (sq_nonneg (γ n)))
    (hγ.summable_sq.mul_right (max C 0))

/-- **Lipschitz-drift corollary of Ruszczyński's stochastic tracking lemma**: if the target drift
increments satisfy `‖g (n + 1) ω - g n ω‖ ≤ L * ‖X (n + 1) ω - X n ω‖` eventually for `μ`-a.e. `ω`
and `(γ n)⁻¹ * ‖X (n + 1) ω - X n ω‖ → 0` for `μ`-a.e. `ω`, then `Z n ω - g n ω → 0` and
`Z (n + 1) ω - g n ω → 0` for `μ`-almost every `ω`. -/
theorem ae_tendsto_ruszczynski_tracking_zero_of_lipschitz
    {F : Type*} [SeminormedAddCommGroup F]
    {γ : ℕ → ℝ} (hγ : IsRobbinsMonroStepSize γ) (hγ_pos : ∀ᶠ n in atTop, 0 < γ n)
    {Z g d : ℕ → Ω → E} {X : ℕ → Ω → F} {L : ℝ}
    (hd : IsMartingaleDifference d ℱ μ) (hd_L2 : ∀ n, MemLp (d n) 2 μ)
    (hbdd : ∃ C : ℝ, ∀ n, ∫ ω, ‖d n ω‖ ^ 2 ∂μ ≤ C)
    (hZ : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, Z (n + 1) ω = (1 - γ n) • Z n ω + γ n • (g n ω + d n ω))
    (hlip : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ‖g (n + 1) ω - g n ω‖ ≤ L * ‖X (n + 1) ω - X n ω‖)
    (hstep : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (γ n)⁻¹ * ‖X (n + 1) ω - X n ω‖) atTop (𝓝 0)) :
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ Z n ω - g n ω) atTop (𝓝 0)) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Z (n + 1) ω - g n ω) atTop (𝓝 0) := by
  refine ae_tendsto_ruszczynski_tracking_zero hγ hγ_pos hd hd_L2 hbdd hZ ?_
  filter_upwards [hlip, hstep] with ω hlipω hstepω
  have hupper : Tendsto (fun n ↦ max L 0 * ((γ n)⁻¹ * ‖X (n + 1) ω - X n ω‖)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hstepω.const_mul (max L 0)
  refine squeeze_zero'
    (Eventually.of_forall fun n ↦ mul_nonneg (inv_nonneg.mpr (hγ.nonneg n)) (norm_nonneg _))
    ?_ hupper
  filter_upwards [hlipω] with n hln
  calc (γ n)⁻¹ * ‖g (n + 1) ω - g n ω‖
      ≤ (γ n)⁻¹ * (L * ‖X (n + 1) ω - X n ω‖) :=
        mul_le_mul_of_nonneg_left hln (inv_nonneg.mpr (hγ.nonneg n))
    _ ≤ (γ n)⁻¹ * (max L 0 * ‖X (n + 1) ω - X n ω‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
          (inv_nonneg.mpr (hγ.nonneg n))
    _ = max L 0 * ((γ n)⁻¹ * ‖X (n + 1) ω - X n ω‖) := by ring

/-- **Eventwise stochastic tracking on convergent-drift paths (summable variance-series form)**:
if `γ` is a Robbins–Monro step-size schedule, `d` is a square-integrable martingale difference with
`∑_n γ_n^2 ∫ ‖d_n‖^2 ∂μ < ∞`, and `Z (n + 1) ω = (1 - γ n) • Z n ω + γ n • (g n ω + d n ω)`
eventually for `μ`-a.e. `ω`, then for `μ`-almost every `ω`, whenever `g n ω → gBar`, one also has
`Z n ω → gBar` (without any drift-increment step-ratio assumption). -/
theorem ae_tendsto_ruszczynski_on_convergent_event_of_summable_integral
    {γ : ℕ → ℝ} (hγ : IsRobbinsMonroStepSize γ)
    {Z g d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ) (hd_L2 : ∀ n, MemLp (d n) 2 μ)
    (hsum : Summable (fun n ↦ γ n ^ 2 * ∫ ω, ‖d n ω‖ ^ 2 ∂μ))
    (hZ : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, Z (n + 1) ω = (1 - γ n) • Z n ω + γ n • (g n ω + d n ω)) :
    ∀ᵐ ω ∂μ, ∀ gBar : E, Tendsto (fun n ↦ g n ω) atTop (𝓝 gBar) →
      Tendsto (fun n ↦ Z n ω) atTop (𝓝 gBar) := by
  have hγ_le : ∀ᶠ n in atTop, γ n ≤ 1 :=
    (hγ.tendsto_zero.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  filter_upwards [ae_tendsto_ruszczynski_noise_zero_of_summable_integral hγ hd hd_L2 hsum,
    hZ] with ω hv_zero hZω gBar hg_conv
  let u : ℕ → E := fun n ↦ Z n ω - ruszczynskiNoise γ d n ω
  have hu_rec : ∀ᶠ n in atTop, u (n + 1) = (1 - γ n) • u n + γ n • g n ω :=
    hZω.mono fun n hn ↦ noiseless_part_rec hn
  have hu_conv : Tendsto u atTop (𝓝 gBar) :=
    tendsto_tracking_of_tendsto hγ.nonneg hγ.not_summable hγ_le hu_rec hg_conv
  simpa only [u, sub_add_cancel, add_zero] using hu_conv.add hv_zero

/-- **Eventwise stochastic tracking on convergent-drift paths (uniformly bounded second moments)**:
if `γ` is a Robbins–Monro step-size schedule, `d` is a square-integrable martingale difference with
`∃ C, ∀ n, ∫ ‖d_n‖^2 ∂μ ≤ C`, and `Z (n + 1) ω = (1 - γ n) • Z n ω + γ n • (g n ω + d n ω)`
eventually for `μ`-a.e. `ω`, then for `μ`-almost every `ω`, whenever `g n ω → gBar`, one also has
`Z n ω → gBar`. -/
theorem ae_tendsto_ruszczynski_on_convergent_event
    {γ : ℕ → ℝ} (hγ : IsRobbinsMonroStepSize γ)
    {Z g d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ) (hd_L2 : ∀ n, MemLp (d n) 2 μ)
    (hbdd : ∃ C : ℝ, ∀ n, ∫ ω, ‖d n ω‖ ^ 2 ∂μ ≤ C)
    (hZ : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, Z (n + 1) ω = (1 - γ n) • Z n ω + γ n • (g n ω + d n ω)) :
    ∀ᵐ ω ∂μ, ∀ gBar : E, Tendsto (fun n ↦ g n ω) atTop (𝓝 gBar) →
      Tendsto (fun n ↦ Z n ω) atTop (𝓝 gBar) := by
  obtain ⟨C, hC⟩ := hbdd
  refine ae_tendsto_ruszczynski_on_convergent_event_of_summable_integral hγ hd hd_L2 ?_ hZ
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (sq_nonneg (γ n)) (integral_nonneg fun _ ↦ sq_nonneg _))
    (fun n ↦ mul_le_mul_of_nonneg_left ((hC n).trans (le_max_left C 0)) (sq_nonneg (γ n)))
    (hγ.summable_sq.mul_right (max C 0))

/-! ### Normalized cumulative weighted-average (dual-averaging) tracking corollaries -/

/-- **Stochastic tracking for normalized cumulative weighted averages**: let `s : ℕ → ℝ` satisfy
`0 < s n`, `¬ Summable s`, and `Summable (fun n ↦ weightedAvgStepSize s n ^ 2)`, and let `V`
satisfy `V 0 ω = 0` and `V (n + 1) ω = V n ω + s n • (g n ω + d n ω)` for `μ`-a.e. `ω`, where `d`
is an `L^2`-bounded martingale difference. If
`(weightedAvgStepSize s n)⁻¹ * ‖g (n + 1) ω - g n ω‖ → 0` for `μ`-a.e. `ω`, then the normalized
cumulative average `A_n(ω) = (stepClock s (n + 1))⁻¹ • V (n + 1) ω` satisfies both
`A_n(ω) - g_n(ω) → 0` and `A_n(ω) - g_{n+1}(ω) → 0` for `μ`-almost every `ω`. -/
theorem ae_tendsto_weightedAvg_tracking_zero
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hns : ¬ Summable s)
    (hsq : Summable (fun n ↦ weightedAvgStepSize s n ^ 2))
    {V g d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ) (hd_L2 : ∀ n, MemLp (d n) 2 μ)
    (hbdd : ∃ C : ℝ, ∀ n, ∫ ω, ‖d n ω‖ ^ 2 ∂μ ≤ C)
    (hV0 : ∀ᵐ ω ∂μ, V 0 ω = 0)
    (hV : ∀ᵐ ω ∂μ, ∀ n, V (n + 1) ω = V n ω + s n • (g n ω + d n ω))
    (hdrift : ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ (weightedAvgStepSize s n)⁻¹ * ‖g (n + 1) ω - g n ω‖) atTop (𝓝 0)) :
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ (stepClock s (n + 1))⁻¹ • V (n + 1) ω - g n ω) atTop (𝓝 0)) ∧
      ∀ᵐ ω ∂μ,
        Tendsto (fun n ↦ (stepClock s (n + 1))⁻¹ • V (n + 1) ω - g (n + 1) ω) atTop (𝓝 0) := by
  have hrm : IsRobbinsMonroStepSize (weightedAvgStepSize s) :=
    isRobbinsMonroStepSize_weightedAvgStepSize (fun n ↦ (hs n).le) hns hsq
  let Z : ℕ → Ω → E := Nat.rec 0 fun n _ ω ↦ (stepClock s (n + 1))⁻¹ • V (n + 1) ω
  have hZ_rec : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      Z (n + 1) ω = (1 - weightedAvgStepSize s n) • Z n ω +
        weightedAvgStepSize s n • (g n ω + d n ω) := by
    filter_upwards [hV0, hV] with ω hV0ω hVω
    exact Eventually.of_forall fun n ↦
      weightedAvg_succ_eq (V := fun m ↦ V m ω) (G := fun m ↦ g m ω + d m ω)
        (Z := fun m ↦ Z m ω) hs hV0ω hVω (fun _ ↦ rfl) n
  obtain ⟨hZ0, hZ1⟩ := ae_tendsto_ruszczynski_tracking_zero hrm
    (Eventually.of_forall (weightedAvgStepSize_pos hs)) hd hd_L2 hbdd hZ_rec hdrift
  refine ⟨hZ1, ?_⟩
  filter_upwards [hZ0] with ω hω
  exact hω.comp (tendsto_add_atTop_nat 1)

/-- **Eventwise normalized cumulative weighted-average tracking on convergent-drift paths**: let
`s : ℕ → ℝ` satisfy `0 < s n`, `¬ Summable s`, and `Summable (fun n ↦ weightedAvgStepSize s n ^ 2)`,
and let `V 0 ω = 0` and `V (n + 1) ω = V n ω + s n • (g n ω + d n ω)` for `μ`-a.e. `ω` with an
`L^2`-bounded martingale difference `d`. Then for `μ`-almost every `ω`, whenever `g n ω → gBar`,
one also has `(stepClock s (n + 1))⁻¹ • V (n + 1) ω → gBar`. -/
theorem ae_tendsto_weightedAvg_on_convergent_event
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hns : ¬ Summable s)
    (hsq : Summable (fun n ↦ weightedAvgStepSize s n ^ 2))
    {V g d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ) (hd_L2 : ∀ n, MemLp (d n) 2 μ)
    (hbdd : ∃ C : ℝ, ∀ n, ∫ ω, ‖d n ω‖ ^ 2 ∂μ ≤ C)
    (hV0 : ∀ᵐ ω ∂μ, V 0 ω = 0)
    (hV : ∀ᵐ ω ∂μ, ∀ n, V (n + 1) ω = V n ω + s n • (g n ω + d n ω)) :
    ∀ᵐ ω ∂μ, ∀ gBar : E, Tendsto (fun n ↦ g n ω) atTop (𝓝 gBar) →
      Tendsto (fun n ↦ (stepClock s (n + 1))⁻¹ • V (n + 1) ω) atTop (𝓝 gBar) := by
  have hrm : IsRobbinsMonroStepSize (weightedAvgStepSize s) :=
    isRobbinsMonroStepSize_weightedAvgStepSize (fun n ↦ (hs n).le) hns hsq
  let Z : ℕ → Ω → E := Nat.rec 0 fun n _ ω ↦ (stepClock s (n + 1))⁻¹ • V (n + 1) ω
  have hZ_rec : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      Z (n + 1) ω = (1 - weightedAvgStepSize s n) • Z n ω +
        weightedAvgStepSize s n • (g n ω + d n ω) := by
    filter_upwards [hV0, hV] with ω hV0ω hVω
    exact Eventually.of_forall fun n ↦
      weightedAvg_succ_eq (V := fun m ↦ V m ω) (G := fun m ↦ g m ω + d m ω)
        (Z := fun m ↦ Z m ω) hs hV0ω hVω (fun _ ↦ rfl) n
  filter_upwards [ae_tendsto_ruszczynski_on_convergent_event hrm hd hd_L2 hbdd hZ_rec] with ω hω
    gBar hg_conv
  exact (hω gBar hg_conv).comp (tendsto_add_atTop_nat 1)

end StochasticTracking

/-! ### Non-vacuity and step-summability sharpness witnesses -/

section Witnesses

private noncomputable def ruszFairCoinFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j _ := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' _ _ _ := trivial

private noncomputable def ruszFairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_ruszFairCoinMeasure :
    IsProbabilityMeasure ruszFairCoinMeasure where
  measure_univ := by
    simp only [ruszFairCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma integral_ruszFairCoinMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂ruszFairCoinMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  rw [ruszFairCoinMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv, smul_eq_mul]

private def ruszRademacherDiff : ℕ → Bool → ℝ
  | 0, false => -1
  | 0, true => 1
  | _ + 1, _ => 0

private lemma isMartingaleDifference_ruszRademacherDiff :
    IsMartingaleDifference ruszRademacherDiff ruszFairCoinFiltration ruszFairCoinMeasure := by
  let : IsProbabilityMeasure ruszFairCoinMeasure := isProbabilityMeasure_ruszFairCoinMeasure
  refine isMartingaleDifference_iff.mpr
    ⟨fun _ ↦ (@Measurable.of_discrete Bool ℝ ⊤ _ _ _).stronglyMeasurable,
     fun _ ↦ Integrable.of_finite, fun n ↦ ?_⟩
  cases n with
  | zero =>
    change ruszFairCoinMeasure[ruszRademacherDiff 0 | ⊥] =ᵐ[ruszFairCoinMeasure] 0
    rw [condExp_bot]
    exact ae_of_all _ fun _ ↦ by
      rw [integral_ruszFairCoinMeasure]; simp only [ruszRademacherDiff, Pi.zero_apply]; norm_num
  | succ k =>
    rw [show ruszRademacherDiff (k + 1) = 0 by ext; rfl, condExp_zero]

/-- **Nontrivial joint satisfiability witness on `Bool`**: on the fair-coin probability space over
`Bool`, the harmonic step size `γ_n = (n + 1)⁻¹`, moving target drift `g_n(ω) = 1 - (n + 1)⁻¹`,
and nonzero Rademacher martingale-difference noise `d_0(false) = -1`, `d_0(true) = 1`, `d_{n+1} = 0`
jointly satisfy all hypotheses of `ProbabilityTheory.ae_tendsto_ruszczynski_tracking_zero`, produce
genuinely random iterates `Z 1 true ≠ Z 1 false` with moving target `g 0 ≠ g 1`, and achieve
`Z n ω - g n ω → 0` and `Z n ω → 1` for every `ω : Bool`. -/
theorem exists_nontrivial_ruszczynski_tracking_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (γ : ℕ → ℝ) (Z g d : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      IsRobbinsMonroStepSize γ ∧ (∀ n, 0 < γ n) ∧
      IsMartingaleDifference d ℱ μ ∧ (∀ n, MemLp (d n) 2 μ) ∧
      (∃ C : ℝ, ∀ n, ∫ ω, ‖d n ω‖ ^ 2 ∂μ ≤ C) ∧
      (∀ n ω, Z (n + 1) ω = (1 - γ n) • Z n ω + γ n • (g n ω + d n ω)) ∧
      (∀ ω, Tendsto (fun n ↦ (γ n)⁻¹ * ‖g (n + 1) ω - g n ω‖) atTop (𝓝 0)) ∧
      d 0 true ≠ d 0 false ∧ g 0 true ≠ g 1 true ∧ Z 1 true ≠ Z 1 false ∧
      (∀ ω, Tendsto (fun n ↦ Z n ω - g n ω) atTop (𝓝 0)) ∧
      ∀ ω, Tendsto (fun n ↦ Z n ω) atTop (𝓝 1) := by
  let : IsProbabilityMeasure ruszFairCoinMeasure := isProbabilityMeasure_ruszFairCoinMeasure
  let γ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let g : ℕ → Bool → ℝ := fun n _ ↦ 1 - 1 / ((n : ℝ) + 1)
  let Z : ℕ → Bool → ℝ := Nat.rec 0 fun n zn ω ↦
    (1 - γ n) • zn ω + γ n • (g n ω + ruszRademacherDiff n ω)
  have hγ_rm : IsRobbinsMonroStepSize γ := isRobbinsMonroStepSize_one_div_succ
  have hγ_pos : ∀ n, 0 < γ n := fun n ↦ by dsimp only [γ]; positivity
  have hd_md :
      IsMartingaleDifference ruszRademacherDiff ruszFairCoinFiltration ruszFairCoinMeasure :=
    isMartingaleDifference_ruszRademacherDiff
  have hd_L2 : ∀ n, MemLp (ruszRademacherDiff n) 2 ruszFairCoinMeasure := fun n ↦
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (ae_of_all _ fun b ↦ by cases n <;> cases b <;> norm_num [ruszRademacherDiff])
  have hbdd : ∃ C : ℝ, ∀ n, ∫ ω, ‖ruszRademacherDiff n ω‖ ^ 2 ∂ruszFairCoinMeasure ≤ C := by
    refine ⟨1, fun n ↦ ?_⟩
    rw [integral_ruszFairCoinMeasure]
    cases n <;> norm_num [ruszRademacherDiff]
  have hdrift : ∀ ω : Bool,
      Tendsto (fun n ↦ (γ n)⁻¹ * ‖g (n + 1) ω - g n ω‖) atTop (𝓝 0) := by
    intro ω
    have heq : (fun n : ℕ ↦ (γ n)⁻¹ * ‖g (n + 1) ω - g n ω‖) =
        fun n : ℕ ↦ 1 / ((n : ℝ) + 2) := by
      ext n
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hdiff : g (n + 1) ω - g n ω = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
        dsimp only [g]
        push_cast
        field_simp [hn1.ne', hn2.ne']
        ring
      dsimp only [γ]
      rw [one_div, inv_inv, hdiff, Real.norm_of_nonneg (by positivity)]
      field_simp [hn1.ne', hn2.ne']
    rw [heq]
    have hshift := (tendsto_add_atTop_iff_nat 1).mpr hγ_rm.tendsto_zero
    exact hshift.congr fun n ↦ by dsimp only [γ]; push_cast; ring
  obtain ⟨hae_sub, _⟩ := ae_tendsto_ruszczynski_tracking_zero (Z := Z) hγ_rm
    (Eventually.of_forall hγ_pos) hd_md hd_L2 hbdd
    (ae_of_all _ fun ω ↦ Eventually.of_forall fun _ ↦ rfl) (ae_of_all _ hdrift)
  have h_all_sub : ∀ ω : Bool, Tendsto (fun n ↦ Z n ω - g n ω) atTop (𝓝 0) := by
    intro ω
    rw [eventually_iff, mem_ae_iff] at hae_sub
    by_contra hnot
    have hmem : ω ∈ {b : Bool | ¬ Tendsto (fun n ↦ Z n b - g n b) atTop (𝓝 0)} := hnot
    have hpos_meas : (0 : ℝ≥0∞) < ruszFairCoinMeasure {ω} := by
      cases ω <;> simp [ruszFairCoinMeasure]
    exact (ne_of_gt (lt_of_lt_of_le hpos_meas
      (measure_mono (Set.singleton_subset_iff.mpr hmem)))) hae_sub
  have hg_lim : ∀ ω : Bool, Tendsto (fun n ↦ g n ω) atTop (𝓝 1) := by
    intro ω
    simpa only [sub_zero] using tendsto_const_nhds.sub hγ_rm.tendsto_zero
  refine ⟨ruszFairCoinMeasure, ruszFairCoinFiltration, γ, Z, g, ruszRademacherDiff,
    isProbabilityMeasure_ruszFairCoinMeasure, hγ_rm, hγ_pos, hd_md, hd_L2, hbdd,
    fun _ _ ↦ rfl, hdrift, by norm_num [ruszRademacherDiff], by norm_num [g], ?_, h_all_sub,
    fun ω ↦ ?_⟩
  · norm_num [Z, γ, g, ruszRademacherDiff]
  · simpa only [sub_add_cancel, zero_add] using (h_all_sub ω).add (hg_lim ω)

/-- **Sharpness of non-summability `¬ Summable γ`**: for the summable geometric step-size schedule
`γ_n = (1 / 2)^(n + 2) ∈ (0, 1)` (which satisfies `Summable γ` and `Summable (fun n ↦ γ n ^ 2)`),
the noiseless tracking recursion `z_0 = 0`, `z_{n+1} = (1 - γ_n) z_n + γ_n g_n` against the
constant target `g_n = 1` satisfies `(γ_n)⁻¹ * ‖g_{n+1} - g_n‖ = 0 → 0`, yet `z_n ≤ 1 / 2` for
all `n : ℕ` and `z_n - g_n` fails to converge to `0`. -/
theorem exists_summable_stepSize_tracking_not_tendsto_zero :
    ∃ (γ z g : ℕ → ℝ),
      (∀ n, γ n ∈ Set.Ioo 0 1) ∧
      Summable γ ∧ Summable (fun n ↦ γ n ^ 2) ∧
      z 0 = 0 ∧ (∀ n, z (n + 1) = (1 - γ n) * z n + γ n * g n) ∧
      (∀ n, (γ n)⁻¹ * ‖g (n + 1) - g n‖ = 0) ∧
      (∀ n, z n ≤ 1 / 2) ∧
      ¬ Tendsto (fun n ↦ z n - g n) atTop (𝓝 0) := by
  let γ : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 2)
  let g : ℕ → ℝ := fun _ ↦ 1
  let z : ℕ → ℝ := Nat.rec 0 fun n zn ↦ (1 - γ n) * zn + γ n * g n
  have hγ_ioo : ∀ n, γ n ∈ Set.Ioo 0 1 := by
    intro n
    refine ⟨by positivity, ?_⟩
    calc (1 / 2 : ℝ) ^ (n + 2)
        ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ < 1 := by norm_num
  have hγ_sum : Summable γ :=
    (summable_nat_add_iff 2).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hγ_sq : Summable (fun n ↦ γ n ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hγ_sum
    exact pow_le_of_le_one (hγ_ioo n).1.le (hγ_ioo n).2.le two_ne_zero
  have hz_bound : ∀ n, z n ≤ 1 / 2 - (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    induction n with
    | zero => norm_num [z]
    | succ k ih =>
      have hk_le : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
        simpa only [pow_one] using
          pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
            (by omega : 1 ≤ k + 1)
      have hpos : 0 ≤ 1 - γ k := sub_nonneg.mpr (hγ_ioo k).2.le
      calc z (k + 1)
          = (1 - γ k) * z k + γ k := by simp [z, g]
        _ ≤ (1 - γ k) * (1 / 2 - (1 / 2 : ℝ) ^ (k + 1)) + γ k := by gcongr
        _ ≤ 1 / 2 - (1 / 2 : ℝ) ^ (k + 2) := by
            dsimp only [γ]
            have hp : (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) ^ (k + 1) / 2 := by ring
            rw [hp]
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1)]
  have hz_half : ∀ n, z n ≤ 1 / 2 := fun n ↦
    (hz_bound n).trans (sub_le_self _ (by positivity))
  refine ⟨γ, z, g, hγ_ioo, hγ_sum, hγ_sq, rfl, fun _ ↦ rfl, fun _ ↦ by simp [g], hz_half, ?_⟩
  intro hconv
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hconv (1 / 4) (by norm_num)
  have hNN := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_lt] at hNN
  linarith [hz_half N, hNN.1]

end Witnesses

end ProbabilityTheory
