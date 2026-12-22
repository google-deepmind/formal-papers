/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.OnlineConvex.VirtualQueue
public import PaperLib.Probability.Decision.OnlineRegret.Hedge
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Multi-Expert Dynamic Regret via Virtual Queues

Optimization infrastructure for multi-expert adaptive virtual-queue-based online
convex optimization (VQB-OCO) on real inner product spaces `E`:

1. **Telescoping expert prior and multi-expert step-size schedule**: the normalized prior
   `Optimization.telescopingPriorPMF` on `Fin M` (`ρ₀ i = (M + 1) / ((i + 1) * (i + 2) * M)`),
   logarithmic prior-penalty bound `log (1 / ρ₀ i) ≤ 2 * log (i + 2)`, expert count
   `Optimization.vqbNumExperts κ T`, adaptive step sizes `Optimization.vqbStepAlpha` and
   `Optimization.vqbStepBeta`, and ensemble rate `Optimization.vqbHedgeRate`.
2. **Recursive Hedge equivalence and surrogate regret**: one-step multiplicative equivalence
   `Optimization.hedgeWeight_succ_eq_recursive` for `ProbabilityTheory.hedgeWeight`, and the
   linearized surrogate-regret bound `Optimization.sum_hedgeForecaster_inner_sub_le`.
3. **Power sums and dynamic squared-norm telescoping**: mean-value power-sum bound
   `Optimization.sum_add_one_rpow_neg_le` (`∑_{t < T} (t + 1)^{-c} ≤ T^{1 - c} / (1 - c)`) and
   non-stationary comparator norm-squared telescoping
   `Optimization.sum_add_one_rpow_mul_norm_sq_sub_le`.
4. **Canonical VQB-OCO rollout and adaptive dynamic regret bounds**: `Optimization.VqbOcoState`,
   `Optimization.vqbOcoRollout`, the explicit dynamic regret bound
   `Optimization.vqbOco_dynamicRegret_explicit_le`, and the uniform-constant dynamic regret
   theorem `Optimization.vqbOco_dynamicRegret_le`
   (`O(T ^ c * (1 + P_x) ^ (1 - κ) + T ^ (1 - c) * (1 + P_x) ^ κ)`).
5. **Non-vacuity and sharpness witnesses**: concrete rollout witness on `[-1, 1] ⊆ ℝ` together
   with counterexamples demonstrating failure of `κ = 1 / 2` expert indexing and omission of `+ 2`
   inside the logarithmic prior bound.

## Main declarations

- `Optimization.telescopingPriorWeight`, `Optimization.telescopingPriorPMF`,
  `Optimization.log_inv_toReal_telescopingPriorPMF_le`.
- `Optimization.vqbNumExperts`, `Optimization.vqbStepAlpha`, `Optimization.vqbStepBeta`,
  `Optimization.vqbHedgeRate`, `Optimization.targetExpertIndex_lt_vqbNumExperts`.
- `Optimization.hedgeWeight_succ_eq_recursive`, `Optimization.sum_hedgeForecaster_inner_sub_le`.
- `Optimization.sum_add_one_rpow_neg_le`, `Optimization.sum_add_one_rpow_mul_norm_sq_sub_le`,
  `Optimization.pathLength`, `Optimization.pathLength_le_mul_diam`.
- `Optimization.VqbOcoState`, `Optimization.vqbOcoWeights`, `Optimization.vqbOcoRollout`,
  `Optimization.vqbOco_dynamicRegret_explicit_le`, `Optimization.vqbOco_dynamicRegret_le`,
  `Optimization.vqbOcoRollout_dynamicRegret_explicit_le`,
  `Optimization.vqbOcoRollout_dynamicRegret_le`.
- `Optimization.vqbOco_dynamicRegret_real_witness`,
  `Optimization.exists_targetExpertIndex_ge_vqbNumExperts_of_half`,
  `Optimization.exists_log_inv_prior_gt_two_log_floor`.

## References

* Ning Qi, Kaidi Huang, Zhiyuan Fan, Bolun Xu, *Long-Term Energy Management for Microgrid with
  Hybrid Hydrogen-Battery Energy Storage: A Prediction-Free Coordinated Optimization Framework*,
  arXiv:2407.21698 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Optimization

/-! ### Telescoping expert prior and multi-expert step-size schedule -/

section PriorAndSchedule

/-- Real weight `((M : ℝ) + 1) / (((i : ℝ) + 1) * ((i : ℝ) + 2) * (M : ℝ))` of the telescoping
expert prior. -/
noncomputable def telescopingPriorWeight (M i : ℕ) : ℝ :=
  ((M : ℝ) + 1) / (((i : ℝ) + 1) * ((i : ℝ) + 2) * (M : ℝ))

theorem telescopingPriorWeight_def (M i : ℕ) :
    telescopingPriorWeight M i = ((M : ℝ) + 1) / (((i : ℝ) + 1) * ((i : ℝ) + 2) * (M : ℝ)) :=
  rfl

/-- Strict positivity of `telescopingPriorWeight M i` when `0 < M`. -/
theorem telescopingPriorWeight_pos {M : ℕ} (hM : 0 < M) (i : ℕ) :
    0 < telescopingPriorWeight M i := by
  rw [telescopingPriorWeight_def]
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  positivity

/-- Nonnegativity of `telescopingPriorWeight M i`. -/
theorem telescopingPriorWeight_nonneg (M i : ℕ) : 0 ≤ telescopingPriorWeight M i := by
  rw [telescopingPriorWeight_def]
  positivity

private lemma sum_range_telescoping_diff (M : ℕ) :
    ∑ i ∈ Finset.range M, (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) =
      1 - 1 / ((M : ℝ) + 1) := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The telescoping weights over `Fin M` sum to `1` whenever `0 < M`. -/
theorem sum_telescopingPriorWeight_eq_one {M : ℕ} (hM : 0 < M) :
    ∑ i : Fin M, telescopingPriorWeight M i = 1 := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hsum : ∑ i : Fin M, telescopingPriorWeight M i =
      ∑ i ∈ Finset.range M, (((M : ℝ) + 1) / (M : ℝ)) *
        (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) := by
    rw [Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [telescopingPriorWeight_def]
    have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
    have hi2 : (i : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hMr.ne', hi1, hi2]
    ring
  rw [hsum, ← Finset.mul_sum, sum_range_telescoping_diff]
  have hM1 : (M : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hMr.ne', hM1]
  ring

/-- The `ENNReal.ofReal`-lifted telescoping weights over `Fin M` sum to `1` when `0 < M`. -/
theorem sum_ofReal_telescopingPriorWeight {M : ℕ} (hM : 0 < M) :
    ∑ i : Fin M, ENNReal.ofReal (telescopingPriorWeight M i) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
      (f := fun i : Fin M ↦ telescopingPriorWeight M i)
      fun i _ ↦ telescopingPriorWeight_nonneg M i,
    sum_telescopingPriorWeight_eq_one hM, ENNReal.ofReal_one]

/-- Telescoping probability mass function `ρ₀` on `Fin M` (`0 < M`). -/
noncomputable def telescopingPriorPMF (M : ℕ) (hM : 0 < M) : PMF (Fin M) :=
  PMF.ofFintype (fun i : Fin M ↦ ENNReal.ofReal (telescopingPriorWeight M i))
    (sum_ofReal_telescopingPriorWeight hM)

theorem telescopingPriorPMF_def (M : ℕ) (hM : 0 < M) :
    telescopingPriorPMF M hM =
      PMF.ofFintype (fun i : Fin M ↦ ENNReal.ofReal (telescopingPriorWeight M i))
        (sum_ofReal_telescopingPriorWeight hM) :=
  rfl

/-- Evaluation formula for `Optimization.telescopingPriorPMF`. -/
@[simp, grind =]
theorem telescopingPriorPMF_apply {M : ℕ} (hM : 0 < M) (i : Fin M) :
    telescopingPriorPMF M hM i = ENNReal.ofReal (telescopingPriorWeight M i) := by
  rw [telescopingPriorPMF_def, PMF.ofFintype_apply]

/-- Real-valued probability mass of `Optimization.telescopingPriorPMF`. -/
@[grind =]
theorem toReal_telescopingPriorPMF_apply {M : ℕ} (hM : 0 < M) (i : Fin M) :
    (telescopingPriorPMF M hM i).toReal = telescopingPriorWeight M i := by
  rw [telescopingPriorPMF_apply, ENNReal.toReal_ofReal (telescopingPriorWeight_nonneg M i)]

/-- Strict positivity of every entry of `telescopingPriorPMF`. -/
theorem toReal_telescopingPriorPMF_pos {M : ℕ} (hM : 0 < M) (i : Fin M) :
    0 < (telescopingPriorPMF M hM i).toReal := by
  rw [toReal_telescopingPriorPMF_apply]
  exact telescopingPriorWeight_pos hM i

/-- Logarithmic prior penalty bound:
`Real.log (1 / (telescopingPriorPMF M hM i).toReal) ≤ 2 * Real.log ((i : ℝ) + 2)`. -/
theorem log_inv_toReal_telescopingPriorPMF_le {M : ℕ} (hM : 0 < M) (i : Fin M) :
    Real.log (1 / (telescopingPriorPMF M hM i).toReal) ≤ 2 * Real.log ((i : ℝ) + 2) := by
  rw [toReal_telescopingPriorPMF_apply, telescopingPriorWeight_def]
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hi2 : (0 : ℝ) < (i : ℝ) + 2 := by positivity
  have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hinv : 1 / (((M : ℝ) + 1) / (((i : ℝ) + 1) * ((i : ℝ) + 2) * (M : ℝ))) =
      (((i : ℝ) + 1) * ((i : ℝ) + 2) * (M : ℝ)) / ((M : ℝ) + 1) := by
    field_simp
  have hinv_pos : 0 < (((i : ℝ) + 1) * ((i : ℝ) + 2) * (M : ℝ)) / ((M : ℝ) + 1) := by positivity
  have hle_sq : (((i : ℝ) + 1) * ((i : ℝ) + 2) * (M : ℝ)) / ((M : ℝ) + 1) ≤
      ((i : ℝ) + 2) ^ 2 := by
    rw [div_le_iff₀ hM1]
    have hm : ((M : ℝ)) ≤ (M : ℝ) + 1 := by linarith
    have hi12 : ((i : ℝ) + 1) ≤ (i : ℝ) + 2 := by linarith
    nlinarith [mul_pos hi2 hM1]
  rw [hinv]
  calc
    Real.log ((((i : ℝ) + 1) * ((i : ℝ) + 2) * (M : ℝ)) / ((M : ℝ) + 1))
        ≤ Real.log (((i : ℝ) + 2) ^ 2) := Real.log_le_log hinv_pos hle_sq
    _ = 2 * Real.log ((i : ℝ) + 2) := by rw [Real.log_pow]; norm_num

/-- Multi-expert ensemble size `M = Nat.floor (κ * Real.logb 2 (1 + T)) + 1`. -/
noncomputable def vqbNumExperts (κ : ℝ) (T : ℕ) : ℕ :=
  Nat.floor (κ * Real.logb 2 (1 + (T : ℝ))) + 1

theorem vqbNumExperts_def (κ : ℝ) (T : ℕ) :
    vqbNumExperts κ T = Nat.floor (κ * Real.logb 2 (1 + (T : ℝ))) + 1 :=
  rfl

/-- `vqbNumExperts κ T` is always strictly positive (`≥ 1`). -/
theorem vqbNumExperts_pos (κ : ℝ) (T : ℕ) : 0 < vqbNumExperts κ T :=
  Nat.succ_pos _

/-- `vqbNumExperts κ T` is always at least `1`. -/
theorem vqbNumExperts_ge_one (κ : ℝ) (T : ℕ) : 1 ≤ vqbNumExperts κ T :=
  vqbNumExperts_pos κ T

/-- When `κ = 0`, only a single expert (`M = 1`) is instantiated. -/
@[simp, grind =]
theorem vqbNumExperts_zero_left (T : ℕ) : vqbNumExperts 0 T = 1 := by
  simp [vqbNumExperts_def]

/-- Whenever `0 ≤ κ`, `0 < d`, and `0 ≤ P_x ≤ T * d`, the target expert index
`Nat.floor (κ * Real.logb 2 (1 + P_x / d))` lies strictly below `vqbNumExperts κ T`. -/
theorem targetExpertIndex_lt_vqbNumExperts {κ P_x d : ℝ} {T : ℕ}
    (hκ : 0 ≤ κ) (hd : 0 < d) (hPx0 : 0 ≤ P_x) (hPxT : P_x ≤ (T : ℝ) * d) :
    Nat.floor (κ * Real.logb 2 (1 + P_x / d)) < vqbNumExperts κ T := by
  rw [vqbNumExperts_def, Nat.lt_succ_iff]
  apply Nat.floor_mono
  apply mul_le_mul_of_nonneg_left _ hκ
  have h1 : (0 : ℝ) < 1 + P_x / d := by positivity
  have h2 : 1 + P_x / d ≤ 1 + (T : ℝ) := by
    have hdiv : P_x / d ≤ (T : ℝ) := (div_le_iff₀ hd).mpr hPxT
    linarith
  have hlog : Real.log (1 + P_x / d) ≤ Real.log (1 + (T : ℝ)) := Real.log_le_log h1 h2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  simp only [Real.logb]
  exact div_le_div_of_nonneg_right hlog hlog2.le

/-- Lower bracketing of `(1 + P_x / d) ^ κ`:
`(2 : ℝ) ^ Nat.floor (κ * Real.logb 2 (1 + P_x / d)) ≤ (1 + P_x / d) ^ κ`. -/
theorem two_pow_targetExpertIndex_le {κ P_x d : ℝ}
    (hκ : 0 ≤ κ) (hd : 0 < d) (hPx0 : 0 ≤ P_x) :
    (2 : ℝ) ^ Nat.floor (κ * Real.logb 2 (1 + P_x / d)) ≤ (1 + P_x / d) ^ κ := by
  have hu : 1 ≤ 1 + P_x / d := by
    have : 0 ≤ P_x / d := div_nonneg hPx0 hd.le
    linarith
  have hu_pos : 0 < 1 + P_x / d := by linarith
  have hlog_nn : 0 ≤ Real.logb 2 (1 + P_x / d) :=
    Real.logb_nonneg one_lt_two hu
  have hr_nn : 0 ≤ κ * Real.logb 2 (1 + P_x / d) := mul_nonneg hκ hlog_nn
  have hfloor : (Nat.floor (κ * Real.logb 2 (1 + P_x / d)) : ℝ) ≤
      κ * Real.logb 2 (1 + P_x / d) := Nat.floor_le hr_nn
  calc
    (2 : ℝ) ^ Nat.floor (κ * Real.logb 2 (1 + P_x / d))
        = (2 : ℝ) ^ (Nat.floor (κ * Real.logb 2 (1 + P_x / d)) : ℝ) :=
          (Real.rpow_natCast 2 _).symm
    _ ≤ (2 : ℝ) ^ (κ * Real.logb 2 (1 + P_x / d)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hfloor
    _ = ((2 : ℝ) ^ Real.logb 2 (1 + P_x / d)) ^ κ := by
        rw [mul_comm κ _, Real.rpow_mul zero_le_two]
    _ = (1 + P_x / d) ^ κ := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) hu_pos]

/-- Upper bracketing of `(1 + P_x / d) ^ κ`:
`(1 + P_x / d) ^ κ ≤ (2 : ℝ) ^ (Nat.floor (κ * Real.logb 2 (1 + P_x / d)) + 1)`. -/
theorem rpow_le_two_pow_targetExpertIndex_succ {κ P_x d : ℝ}
    (hd : 0 < d) (hPx0 : 0 ≤ P_x) :
    (1 + P_x / d) ^ κ ≤ (2 : ℝ) ^ (Nat.floor (κ * Real.logb 2 (1 + P_x / d)) + 1) := by
  have hu : 1 ≤ 1 + P_x / d := by
    have : 0 ≤ P_x / d := div_nonneg hPx0 hd.le
    linarith
  have hu_pos : 0 < 1 + P_x / d := by linarith
  have hlt : κ * Real.logb 2 (1 + P_x / d) <
      (Nat.floor (κ * Real.logb 2 (1 + P_x / d)) : ℝ) + 1 := Nat.lt_floor_add_one _
  calc
    (1 + P_x / d) ^ κ
        = ((2 : ℝ) ^ Real.logb 2 (1 + P_x / d)) ^ κ := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) hu_pos]
    _ = (2 : ℝ) ^ (κ * Real.logb 2 (1 + P_x / d)) := by
        rw [mul_comm κ _, Real.rpow_mul zero_le_two]
    _ ≤ (2 : ℝ) ^ ((Nat.floor (κ * Real.logb 2 (1 + P_x / d)) : ℝ) + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hlt.le
    _ = (2 : ℝ) ^ (Nat.floor (κ * Real.logb 2 (1 + P_x / d)) + 1) := by
        rw [← Real.rpow_natCast 2, Nat.cast_add, Nat.cast_one]

/-- Primal step size `α_{i, t} = α₀ * 2 ^ i / (t + 1) ^ c` for expert `i` at round `t`. -/
noncomputable def vqbStepAlpha (α₀ c : ℝ) (i t : ℕ) : ℝ :=
  α₀ * (2 : ℝ) ^ i / ((t : ℝ) + 1) ^ c

theorem vqbStepAlpha_def (α₀ c : ℝ) (i t : ℕ) :
    vqbStepAlpha α₀ c i t = α₀ * (2 : ℝ) ^ i / ((t : ℝ) + 1) ^ c :=
  rfl

/-- Strict positivity of `vqbStepAlpha α₀ c i t` whenever `0 < α₀`. -/
theorem vqbStepAlpha_pos {α₀ : ℝ} (hα₀ : 0 < α₀) (c : ℝ) (i t : ℕ) :
    0 < vqbStepAlpha α₀ c i t := by
  rw [vqbStepAlpha_def]
  have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hrpow : 0 < ((t : ℝ) + 1) ^ c := Real.rpow_pos_of_pos ht1 c
  positivity

/-- Nonnegativity of `vqbStepAlpha α₀ c i t` whenever `0 ≤ α₀`. -/
theorem vqbStepAlpha_nonneg {α₀ : ℝ} (hα₀ : 0 ≤ α₀) (c : ℝ) (i t : ℕ) :
    0 ≤ vqbStepAlpha α₀ c i t := by
  rw [vqbStepAlpha_def]
  positivity

/-- Virtual-queue dual step size `β_{i, t} = β₀ / √(α_{i, t})` for expert `i` at round `t`. -/
noncomputable def vqbStepBeta (α₀ β₀ c : ℝ) (i t : ℕ) : ℝ :=
  β₀ / Real.sqrt (vqbStepAlpha α₀ c i t)

theorem vqbStepBeta_def (α₀ β₀ c : ℝ) (i t : ℕ) :
    vqbStepBeta α₀ β₀ c i t = β₀ / Real.sqrt (vqbStepAlpha α₀ c i t) :=
  rfl

/-- Nonnegativity of `vqbStepBeta α₀ β₀ c i t` whenever `0 ≤ β₀`. -/
theorem vqbStepBeta_nonneg {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (α₀ c : ℝ) (i t : ℕ) :
    0 ≤ vqbStepBeta α₀ β₀ c i t := by
  rw [vqbStepBeta_def]
  exact div_nonneg hβ₀ (Real.sqrt_nonneg _)

/-- Strict positivity of `vqbStepBeta α₀ β₀ c i t` whenever `0 < α₀` and `0 < β₀`. -/
theorem vqbStepBeta_pos {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (c : ℝ) (i t : ℕ) :
    0 < vqbStepBeta α₀ β₀ c i t := by
  rw [vqbStepBeta_def]
  exact div_pos hβ₀ (Real.sqrt_pos.mpr (vqbStepAlpha_pos hα₀ c i t))

/-- Multi-expert Hedge learning rate `γ = γ₀ / T ^ c`. -/
noncomputable def vqbHedgeRate (γ₀ c : ℝ) (T : ℕ) : ℝ :=
  γ₀ / (T : ℝ) ^ c

theorem vqbHedgeRate_def (γ₀ c : ℝ) (T : ℕ) :
    vqbHedgeRate γ₀ c T = γ₀ / (T : ℝ) ^ c :=
  rfl

/-- Strict positivity of `vqbHedgeRate γ₀ c T` when `0 < γ₀` and `1 ≤ T`. -/
theorem vqbHedgeRate_pos {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (c : ℝ) {T : ℕ} (hT : 1 ≤ T) :
    0 < vqbHedgeRate γ₀ c T := by
  rw [vqbHedgeRate_def]
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hrpow : 0 < (T : ℝ) ^ c := Real.rpow_pos_of_pos hTr c
  exact div_pos hγ₀ hrpow

end PriorAndSchedule

/-! ### Recursive Hedge equivalence and surrogate regret bound -/

section HedgeBridge

private lemma hedgePartition_pos' {E : Type*} [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ)
    (η : ℝ) (t : ℕ) :
    0 < ∑ e : E, (π₀ e).toReal * Real.exp (-η * cumExpertLoss ℓ t e) := by
  obtain ⟨e₀, he₀⟩ := π₀.support_nonempty
  exact Finset.sum_pos' (fun e _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
    ⟨e₀, Finset.mem_univ e₀, mul_pos
      (ENNReal.toReal_pos ((PMF.mem_support_iff π₀ e₀).mp he₀) (π₀.apply_ne_top e₀))
      (Real.exp_pos _)⟩

/-- **Exact recursive Hedge weight identity**: `hedgeWeight π₀ ℓ γ (t + 1) i` equals the
normalized single-round exponential reweighting of `hedgeWeight π₀ ℓ γ t`. -/
theorem hedgeWeight_succ_eq_recursive {E : Type*} [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ)
    (γ : ℝ) (t : ℕ) (i : E) :
    hedgeWeight π₀ ℓ γ (t + 1) i =
      (hedgeWeight π₀ ℓ γ t i * Real.exp (-γ * ℓ t i)) /
        ∑ j : E, hedgeWeight π₀ ℓ γ t j * Real.exp (-γ * ℓ t j) := by
  set Z := ∑ e : E, (π₀ e).toReal * Real.exp (-γ * cumExpertLoss ℓ t e)
  have hZ : 0 < Z := hedgePartition_pos' π₀ ℓ γ t
  have hnum : (π₀ i).toReal * Real.exp (-γ * cumExpertLoss ℓ (t + 1) i) / Z =
      hedgeWeight π₀ ℓ γ t i * Real.exp (-γ * ℓ t i) := by
    rw [hedgeWeight_def, cumExpertLoss_succ, mul_add, Real.exp_add]
    ring
  have hden : (∑ j : E, (π₀ j).toReal * Real.exp (-γ * cumExpertLoss ℓ (t + 1) j)) / Z =
      ∑ j : E, hedgeWeight π₀ ℓ γ t j * Real.exp (-γ * ℓ t j) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hedgeWeight_def, cumExpertLoss_succ, mul_add, Real.exp_add]
    ring
  rw [hedgeWeight_def, ← hnum, ← hden, div_div_div_cancel_right₀ hZ.ne']

/-- **Surrogate Hedge regret bound**: when `xAgg t` tracks the `telescopingPriorPMF`-initialized
Hedge convex combination of `xExpert · t ∈ X` under linearized losses
`ℓ t i = ⟪s t, xExpert i t - xAgg t⟫_ℝ` with `‖s t‖ ≤ G` and diameter `≤ d`, every expert
`i₀ : Fin M` satisfies
`∑ t < T, ⟪s t, xAgg t - xExpert i₀ t⟫_ℝ ≤ γ * (G * d) ^ 2 * T / 2 + 2 * log (i₀ + 2) / γ`. -/
theorem sum_hedgeForecaster_inner_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {M T : ℕ} (hM : 0 < M) {X : Set E} (hX_conv : Convex ℝ X)
    {d G γ : ℝ} (hd : 0 ≤ d) (hdiam : ∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ d)
    (hG : 0 ≤ G) (hγ : 0 < γ)
    (xExpert : Fin M → ℕ → E) (xAgg s : ℕ → E)
    (hx_mem : ∀ t < T, ∀ i : Fin M, xExpert i t ∈ X)
    (hs_bound : ∀ t < T, ‖s t‖ ≤ G)
    (hx_agg : ∀ t < T, xAgg t = ∑ i : Fin M,
      (hedgeForecaster (telescopingPriorPMF M hM)
        (fun τ j ↦ ⟪s τ, xExpert j τ - xAgg τ⟫_ℝ) γ t i).toReal • xExpert i t)
    (i₀ : Fin M) :
    ∑ t ∈ Finset.range T, ⟪s t, xAgg t - xExpert i₀ t⟫_ℝ ≤
      γ * (G * d) ^ 2 * (T : ℝ) / 2 + 2 * Real.log ((i₀ : ℝ) + 2) / γ := by
  let π₀ := telescopingPriorPMF M hM
  let ℓ : ℕ → Fin M → ℝ := fun τ j ↦ ⟪s τ, xExpert j τ - xAgg τ⟫_ℝ
  let ρ := hedgeForecaster π₀ ℓ γ
  have hagg_mem : ∀ t < T, xAgg t ∈ X := fun t ht ↦ by
    rw [hx_agg t ht]
    refine hX_conv.sum_mem (fun i _ ↦ ENNReal.toReal_nonneg) ?_ (fun i _ ↦ hx_mem t ht i)
    simp only [toReal_hedgeForecaster_apply, sum_hedgeWeight_eq_one]
  have hℓ_bd : ∀ t < T, ∀ i : Fin M, ℓ t i ∈ Set.Icc (-(G * d)) (G * d) := by
    intro t ht i
    have hcs : |⟪s t, xExpert i t - xAgg t⟫_ℝ| ≤ ‖s t‖ * ‖xExpert i t - xAgg t‖ :=
      abs_real_inner_le_norm _ _
    have hmul : ‖s t‖ * ‖xExpert i t - xAgg t‖ ≤ G * d :=
      mul_le_mul (hs_bound t ht) (hdiam (xExpert i t) (hx_mem t ht i) (xAgg t) (hagg_mem t ht))
        (norm_nonneg _) hG
    exact Set.mem_Icc.mpr (abs_le.mp (hcs.trans hmul))
  have hlearner : cumLearnerLoss ℓ ρ T = 0 := by
    rw [cumLearnerLoss_def]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have htT : t < T := Finset.mem_range.mp ht
    have hsum1 : ∑ i : Fin M, (ρ t i).toReal = 1 := by
      simp only [ρ, toReal_hedgeForecaster_apply, sum_hedgeWeight_eq_one]
    calc
      ∑ i : Fin M, (ρ t i).toReal * ⟪s t, xExpert i t - xAgg t⟫_ℝ
          = ∑ i : Fin M, ⟪s t, (ρ t i).toReal • (xExpert i t - xAgg t)⟫_ℝ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [real_inner_smul_right]
      _ = ⟪s t, ∑ i : Fin M, (ρ t i).toReal • (xExpert i t - xAgg t)⟫_ℝ :=
          (inner_sum _ _ _).symm
      _ = ⟪s t, (∑ i : Fin M, (ρ t i).toReal • xExpert i t) -
            (∑ i : Fin M, (ρ t i).toReal) • xAgg t⟫_ℝ := by
          congr 1
          simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
      _ = ⟪s t, xAgg t - xAgg t⟫_ℝ := by
          rw [← hx_agg t htT, hsum1, one_smul]
      _ = 0 := by simp
  have hhedge := cumLearnerLoss_hedgeForecaster_sub_le π₀ (a := -(G * d)) (b := G * d)
    (by linarith [mul_nonneg hG hd]) hℓ_bd hγ (PMF.pure i₀)
    (fun i _ ↦ toReal_telescopingPriorPMF_pos hM i)
  have hpure : ∑ t ∈ Finset.range T, ∑ i : Fin M, (PMF.pure i₀ i).toReal * ℓ t i =
      cumExpertLoss ℓ T i₀ := by
    rw [← cumLearnerLoss_def, cumLearnerLoss_const_pure]
  have hkl : ∑ e : Fin M, (PMF.pure i₀ e).toReal *
      Real.log ((PMF.pure i₀ e).toReal / (π₀ e).toReal) =
      Real.log (1 / (π₀ i₀).toReal) := by
    classical
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro e _ hne; simp [PMF.pure_apply, hne]
    · intro hm; exact absurd (Finset.mem_univ i₀) hm
  rw [hlearner, hpure, hkl, zero_sub] at hhedge
  have hexp_sum : -cumExpertLoss ℓ T i₀ = ∑ t ∈ Finset.range T, ⟪s t, xAgg t - xExpert i₀ t⟫_ℝ := by
    rw [cumExpertLoss_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [ℓ, ← inner_neg_right, neg_sub]
  have hlog_le : Real.log (1 / (π₀ i₀).toReal) ≤ 2 * Real.log ((i₀ : ℝ) + 2) :=
    log_inv_toReal_telescopingPriorPMF_le hM i₀
  have hinv_le : γ⁻¹ * Real.log (1 / (π₀ i₀).toReal) ≤ 2 * Real.log ((i₀ : ℝ) + 2) / γ := by
    have hmul := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hγ.le)
    exact hmul.trans_eq (by rw [div_eq_mul_inv, mul_comm])
  have hwidth : γ * (T : ℝ) * (G * d - -(G * d)) ^ 2 / 8 = γ * (G * d) ^ 2 * (T : ℝ) / 2 := by
    ring
  linarith [hhedge, hinv_le, hwidth, hexp_sum]

end HedgeBridge

/-! ### Negative power-sum and dynamic squared-norm telescoping bounds -/

section PowerSumAndTelescoping

private lemma exists_mem_Ioo_rpow_one_sub_eq {a c : ℝ} (ha : 0 < a) (hc1 : c < 1) :
    ∃ θ ∈ Set.Ioo a (a + 1),
      θ ^ (-c) = ((a + 1) ^ (1 - c) - a ^ (1 - c)) / (1 - c) := by
  have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr hc1.ne'
  let f : ℝ → ℝ := fun u ↦ u ^ (1 - c) / (1 - c)
  have hd : ∀ u ∈ Set.Icc a (a + 1), HasDerivAt f (u ^ (-c)) u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
    have hpow := (Real.hasDerivAt_rpow_const (p := 1 - c) (Or.inl hu_pos.ne')).div_const (1 - c)
    have hsimp : (1 - c) * u ^ (1 - c - 1) / (1 - c) = u ^ (-c) := by
      have hexp : (1 : ℝ) - c - 1 = -c := by ring
      rw [hexp, mul_div_cancel_left₀ _ h1c]
    rwa [hsimp] at hpow
  have hcont : ContinuousOn f (Set.Icc a (a + 1)) :=
    fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := exists_hasDerivAt_eq_slope f (fun u ↦ u ^ (-c))
    (by linarith : a < a + 1) hcont (fun u hu ↦ hd u ⟨hu.1.le, hu.2.le⟩)
  refine ⟨θ, hθ_mem, ?_⟩
  rw [hθ_eq]
  simp only [f, add_sub_cancel_left, div_one]
  ring

/-- **Negative power-sum bound**: for `c ∈ [0, 1)` and any `T : ℕ`,
`∑ t ∈ range T, (t + 1) ^ (-c) ≤ T ^ (1 - c) / (1 - c)`. -/
theorem sum_add_one_rpow_neg_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (T : ℕ) :
    ∑ t ∈ Finset.range T, ((t : ℝ) + 1) ^ (-c) ≤ (T : ℝ) ^ (1 - c) / (1 - c) := by
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
  have hstep : ∀ t : ℕ, ((t : ℝ) + 1) ^ (-c) ≤
      (((t : ℝ) + 1) ^ (1 - c) - (t : ℝ) ^ (1 - c)) / (1 - c) := by
    intro t
    cases t with
    | zero =>
      simp only [Nat.cast_zero, zero_add, Real.one_rpow, Real.zero_rpow h1c_pos.ne', sub_zero]
      rw [le_div_iff₀ h1c_pos, one_mul]
      linarith
    | succ k =>
      have ha_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      obtain ⟨θ, hθ_mem, hθ_eq⟩ := exists_mem_Ioo_rpow_one_sub_eq ha_pos hc1
      have hcast : ((k + 1 : ℕ) : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) + 1 := rfl
      rw [← hθ_eq]
      have hθ_pos : 0 < θ := ha_pos.trans hθ_mem.1
      have hle := Real.rpow_le_rpow_of_nonpos hθ_pos hθ_mem.2.le (neg_nonpos.mpr hc0)
      simpa [Nat.cast_add, Nat.cast_one] using hle
  have htel : ∑ t ∈ Finset.range T, (((t : ℝ) + 1) ^ (1 - c) - (t : ℝ) ^ (1 - c)) / (1 - c) =
      ((T : ℝ) ^ (1 - c) - (0 : ℝ) ^ (1 - c)) / (1 - c) := by
    rw [← Finset.sum_div]
    congr 1
    have hsum : ∑ t ∈ Finset.range T, (((t + 1 : ℕ) : ℝ) ^ (1 - c) - (t : ℝ) ^ (1 - c)) =
        (T : ℝ) ^ (1 - c) - ((0 : ℕ) : ℝ) ^ (1 - c) :=
      Finset.sum_range_sub (fun t : ℕ ↦ (t : ℝ) ^ (1 - c)) T
    simpa [Nat.cast_add, Nat.cast_one] using hsum
  calc
    ∑ t ∈ Finset.range T, ((t : ℝ) + 1) ^ (-c)
        ≤ ∑ t ∈ Finset.range T, (((t : ℝ) + 1) ^ (1 - c) - (t : ℝ) ^ (1 - c)) / (1 - c) :=
          Finset.sum_le_sum fun t _ ↦ hstep t
    _ = ((T : ℝ) ^ (1 - c) - (0 : ℝ) ^ (1 - c)) / (1 - c) := htel
    _ = (T : ℝ) ^ (1 - c) / (1 - c) := by rw [Real.zero_rpow h1c_pos.ne', sub_zero]

/-- **Dynamic squared-norm telescoping bound (division-free form)**: for `c ∈ [0, 1]`, diameter
bound `d ≥ 0` on `X`, `T ≥ 1`, and sequences `x t, y t ∈ X` (`t ≤ T`),
`∑ t < T, (t + 1)^c * (‖y t - x t‖^2 - ‖y t - x (t + 1)‖^2) ≤`
`2 * d^2 * T^c + 2 * d * T^c * ∑ t < T, ‖y (t + 1) - y t‖`. -/
theorem sum_add_one_rpow_mul_norm_sq_sub_le {E : Type*} [NormedAddCommGroup E] {X : Set E}
    {c d : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hd : 0 ≤ d)
    (hdiam : ∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ d) {T : ℕ} (hT : 1 ≤ T)
    {x y : ℕ → E} (hx : ∀ t ≤ T, x t ∈ X) (hy : ∀ t ≤ T, y t ∈ X) :
    ∑ t ∈ Finset.range T, ((t : ℝ) + 1) ^ c * (‖y t - x t‖ ^ 2 - ‖y t - x (t + 1)‖ ^ 2) ≤
      2 * d ^ 2 * (T : ℝ) ^ c + 2 * d * (T : ℝ) ^ c * ∑ t ∈ Finset.range T, ‖y (t + 1) - y t‖ := by
  have hdecomp : ∀ t : ℕ,
      ((t : ℝ) + 1) ^ c * (‖y t - x t‖ ^ 2 - ‖y t - x (t + 1)‖ ^ 2) =
        (((t : ℝ) + 1) ^ c * ‖y t - x t‖ ^ 2 -
          ((t : ℝ) + 2) ^ c * ‖y (t + 1) - x (t + 1)‖ ^ 2) +
        (((t : ℝ) + 2) ^ c - ((t : ℝ) + 1) ^ c) * ‖y (t + 1) - x (t + 1)‖ ^ 2 +
        ((t : ℝ) + 1) ^ c * (‖y (t + 1) - x (t + 1)‖ ^ 2 - ‖y t - x (t + 1)‖ ^ 2) := by
    intro t; ring
  rw [Finset.sum_congr rfl fun t _ ↦ hdecomp t, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hterm1 : ∑ t ∈ Finset.range T,
      (((t : ℝ) + 1) ^ c * ‖y t - x t‖ ^ 2 - ((t : ℝ) + 2) ^ c * ‖y (t + 1) - x (t + 1)‖ ^ 2) ≤
      d ^ 2 := by
    have htel : ∑ t ∈ Finset.range T,
        (((t : ℝ) + 1) ^ c * ‖y t - x t‖ ^ 2 -
          (((t + 1 : ℕ) : ℝ) + 1) ^ c * ‖y (t + 1) - x (t + 1)‖ ^ 2) =
        (((0 : ℕ) : ℝ) + 1) ^ c * ‖y 0 - x 0‖ ^ 2 -
          ((T : ℝ) + 1) ^ c * ‖y T - x T‖ ^ 2 :=
      Finset.sum_range_sub' (fun t : ℕ ↦ ((t : ℝ) + 1) ^ c * ‖y t - x t‖ ^ 2) T
    have htel' : ∑ t ∈ Finset.range T,
        (((t : ℝ) + 1) ^ c * ‖y t - x t‖ ^ 2 -
          ((t : ℝ) + 2) ^ c * ‖y (t + 1) - x (t + 1)‖ ^ 2) =
        ‖y 0 - x 0‖ ^ 2 - ((T : ℝ) + 1) ^ c * ‖y T - x T‖ ^ 2 := by
      simpa [Nat.cast_zero, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using htel
    rw [htel']
    have h0 : ‖y 0 - x 0‖ ^ 2 ≤ d ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hdiam _ (hy 0 (Nat.zero_le _)) _ (hx 0 (Nat.zero_le _))) 2
    have hTnn : 0 ≤ ((T : ℝ) + 1) ^ c * ‖y T - x T‖ ^ 2 := by positivity
    linarith
  have hterm2 : ∑ t ∈ Finset.range T,
      (((t : ℝ) + 2) ^ c - ((t : ℝ) + 1) ^ c) * ‖y (t + 1) - x (t + 1)‖ ^ 2 ≤
      (((T : ℝ) + 1) ^ c - 1) * d ^ 2 := by
    have hle : ∀ t ∈ Finset.range T,
        (((t : ℝ) + 2) ^ c - ((t : ℝ) + 1) ^ c) * ‖y (t + 1) - x (t + 1)‖ ^ 2 ≤
          (((t : ℝ) + 2) ^ c - ((t : ℝ) + 1) ^ c) * d ^ 2 := by
      intro t ht
      have ht1 : t + 1 ≤ T := Finset.mem_range.mp ht
      have hdiff_nn : 0 ≤ ((t : ℝ) + 2) ^ c - ((t : ℝ) + 1) ^ c := by
        rw [sub_nonneg]
        exact Real.rpow_le_rpow (by positivity) (by linarith) hc0
      have hnorm : ‖y (t + 1) - x (t + 1)‖ ^ 2 ≤ d ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hdiam _ (hy (t + 1) ht1) _ (hx (t + 1) ht1)) 2
      exact mul_le_mul_of_nonneg_left hnorm hdiff_nn
    have htel : ∑ t ∈ Finset.range T, (((t : ℝ) + 2) ^ c - ((t : ℝ) + 1) ^ c) * d ^ 2 =
        (((T : ℝ) + 1) ^ c - 1) * d ^ 2 := by
      rw [← Finset.sum_mul]
      congr 1
      have hsum := Finset.sum_range_sub (fun t : ℕ ↦ ((t : ℝ) + 1) ^ c) T
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hsum
    exact (Finset.sum_le_sum hle).trans_eq htel
  have hT1_le : ((T : ℝ) + 1) ^ c ≤ 2 * (T : ℝ) ^ c := by
    have hTr : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
    have h2c : (2 : ℝ) ^ c ≤ (2 : ℝ) := by
      calc (2 : ℝ) ^ c ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc1
      _ = 2 := Real.rpow_one 2
    calc
      ((T : ℝ) + 1) ^ c ≤ (2 * (T : ℝ)) ^ c :=
        Real.rpow_le_rpow (by positivity) (by linarith) hc0
      _ = (2 : ℝ) ^ c * (T : ℝ) ^ c := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * (T : ℝ) ^ c := mul_le_mul_of_nonneg_right h2c (by positivity)
  have hterm3 : ∑ t ∈ Finset.range T,
      ((t : ℝ) + 1) ^ c * (‖y (t + 1) - x (t + 1)‖ ^ 2 - ‖y t - x (t + 1)‖ ^ 2) ≤
      2 * d * (T : ℝ) ^ c * ∑ t ∈ Finset.range T, ‖y (t + 1) - y t‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have htT : t < T := Finset.mem_range.mp ht
    have ht1 : t + 1 ≤ T := htT
    have htc : ((t : ℝ) + 1) ^ c ≤ (T : ℝ) ^ c :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast ht1) hc0
    have hA : ‖y (t + 1) - x (t + 1)‖ ≤ d := hdiam _ (hy (t + 1) ht1) _ (hx (t + 1) ht1)
    have hB : ‖y t - x (t + 1)‖ ≤ d := hdiam _ (hy t htT.le) _ (hx (t + 1) ht1)
    have htri : ‖y (t + 1) - x (t + 1)‖ - ‖y t - x (t + 1)‖ ≤ ‖y (t + 1) - y t‖ := by
      have h := norm_sub_le (y (t + 1) - y t) (x (t + 1) - y t)
      have hvec : (y (t + 1) - y t) - (x (t + 1) - y t) = y (t + 1) - x (t + 1) := by abel
      rw [hvec, norm_sub_rev (x (t + 1)) (y t)] at h
      linarith
    have hsq_le : ‖y (t + 1) - x (t + 1)‖ ^ 2 - ‖y t - x (t + 1)‖ ^ 2 ≤
        2 * d * ‖y (t + 1) - y t‖ := by
      have hfac : ‖y (t + 1) - x (t + 1)‖ ^ 2 - ‖y t - x (t + 1)‖ ^ 2 =
          (‖y (t + 1) - x (t + 1)‖ + ‖y t - x (t + 1)‖) *
            (‖y (t + 1) - x (t + 1)‖ - ‖y t - x (t + 1)‖) := by ring
      rw [hfac]
      rcases le_total 0 (‖y (t + 1) - x (t + 1)‖ - ‖y t - x (t + 1)‖) with hpos | hneg
      · exact mul_le_mul (by linarith) htri hpos (by positivity)
      · have hmul_np : (‖y (t + 1) - x (t + 1)‖ + ‖y t - x (t + 1)‖) *
            (‖y (t + 1) - x (t + 1)‖ - ‖y t - x (t + 1)‖) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
        exact hmul_np.trans (by positivity)
    calc
      ((t : ℝ) + 1) ^ c * (‖y (t + 1) - x (t + 1)‖ ^ 2 - ‖y t - x (t + 1)‖ ^ 2)
          ≤ ((t : ℝ) + 1) ^ c * (2 * d * ‖y (t + 1) - y t‖) :=
            mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ ≤ (T : ℝ) ^ c * (2 * d * ‖y (t + 1) - y t‖) :=
          mul_le_mul_of_nonneg_right htc (by positivity)
      _ = 2 * d * (T : ℝ) ^ c * ‖y (t + 1) - y t‖ := by ring
  have h12 : d ^ 2 + (((T : ℝ) + 1) ^ c - 1) * d ^ 2 ≤ 2 * d ^ 2 * (T : ℝ) ^ c := by
    have heq : d ^ 2 + (((T : ℝ) + 1) ^ c - 1) * d ^ 2 = ((T : ℝ) + 1) ^ c * d ^ 2 := by ring
    rw [heq]
    exact (mul_le_mul_of_nonneg_right hT1_le (sq_nonneg d)).trans_eq (by ring)
  linarith

/-- Dynamic squared-norm telescoping bound in `1 + P_x / d` form (`0 < d`). -/
theorem sum_add_one_rpow_mul_norm_sq_sub_le_div {E : Type*} [NormedAddCommGroup E] {X : Set E}
    {c d : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hd : 0 < d)
    (hdiam : ∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ d) {T : ℕ} (hT : 1 ≤ T)
    {x y : ℕ → E} (hx : ∀ t ≤ T, x t ∈ X) (hy : ∀ t ≤ T, y t ∈ X) :
    ∑ t ∈ Finset.range T, ((t : ℝ) + 1) ^ c * (‖y t - x t‖ ^ 2 - ‖y t - x (t + 1)‖ ^ 2) ≤
      2 * d ^ 2 * (T : ℝ) ^ c * (1 + (∑ t ∈ Finset.range T, ‖y (t + 1) - y t‖) / d) := by
  have hbase := sum_add_one_rpow_mul_norm_sq_sub_le hc0 hc1 hd.le hdiam hT hx hy
  have hrhs : 2 * d ^ 2 * (T : ℝ) ^ c * (1 + (∑ t ∈ Finset.range T, ‖y (t + 1) - y t‖) / d) =
      2 * d ^ 2 * (T : ℝ) ^ c + 2 * d * (T : ℝ) ^ c * ∑ t ∈ Finset.range T, ‖y (t + 1) - y t‖ := by
    field_simp [hd.ne']
  linarith

/-- Comparator path length `P_x = ∑_{t = 0}^{T - 2} ‖y_{t + 1} - y_t‖` over `T` rounds. -/
noncomputable def pathLength {E : Type*} [NormedAddCommGroup E] (y : ℕ → E) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (T - 1), ‖y (t + 1) - y t‖

theorem pathLength_def {E : Type*} [NormedAddCommGroup E] (y : ℕ → E) (T : ℕ) :
    pathLength y T = ∑ t ∈ Finset.range (T - 1), ‖y (t + 1) - y t‖ :=
  rfl

@[simp, grind =]
theorem pathLength_zero {E : Type*} [NormedAddCommGroup E] (y : ℕ → E) : pathLength y 0 = 0 := by
  simp [pathLength_def]

@[simp, grind =]
theorem pathLength_one {E : Type*} [NormedAddCommGroup E] (y : ℕ → E) : pathLength y 1 = 0 := by
  simp [pathLength_def]

/-- Nonnegativity of comparator path length. -/
theorem pathLength_nonneg {E : Type*} [NormedAddCommGroup E] (y : ℕ → E) (T : ℕ) :
    0 ≤ pathLength y T :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Diameter upper bound `pathLength y T ≤ T * d` for `y 0, ..., y (T - 1) ∈ X`. -/
theorem pathLength_le_mul_diam {E : Type*} [NormedAddCommGroup E] {X : Set E} {d : ℝ}
    (hd : 0 ≤ d) (hdiam : ∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ d)
    {y : ℕ → E} {T : ℕ} (hy : ∀ t < T, y t ∈ X) :
    pathLength y T ≤ (T : ℝ) * d := by
  rw [pathLength_def]
  have hsum : ∑ t ∈ Finset.range (T - 1), ‖y (t + 1) - y t‖ ≤
      ∑ _t ∈ Finset.range (T - 1), d := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht1 : t + 1 < T := by have := Finset.mem_range.mp ht; omega
    exact hdiam _ (hy (t + 1) ht1) _ (hy t (by omega))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hle : ((T - 1 : ℕ) : ℝ) ≤ T := Nat.cast_le.mpr (Nat.sub_le T 1)
  exact hsum.trans (mul_le_mul_of_nonneg_right hle hd)

end PowerSumAndTelescoping

/-! ### Canonical VQB-OCO rollout and adaptive dynamic regret bounds -/

section AdaptiveDynamicRegret

/-- State of the adaptive multi-expert VQB-OCO algorithm (`m` constraints, `M` experts):
parallel expert iterates `expert : Fin M → E`, virtual queues `queue : Fin M → Fin m → ℝ`,
and cumulative linearized Hedge losses `cumLoss : Fin M → ℝ`. -/
@[ext]
structure VqbOcoState (E : Type*) (m M : ℕ) where
  /-- Current expert iterates $x_{i, t}$. -/
  expert : Fin M → E
  /-- Current virtual-queue vectors $Q_{i, t}$. -/
  queue : Fin M → Fin m → ℝ
  /-- Cumulative Hedge losses $\sum_{\tau < t} \ell_\tau(i)$ up to the current round. -/
  cumLoss : Fin M → ℝ

/-- Hedge expert weights induced by `cumLoss` under prior `telescopingPriorPMF M hM` and
learning rate `γ`. -/
noncomputable def vqbOcoWeights (M : ℕ) (hM : 0 < M) (γ : ℝ) (cumLoss : Fin M → ℝ) :
    PMF (Fin M) :=
  hedgeForecaster (telescopingPriorPMF M hM) (fun t i ↦ if t = 0 then cumLoss i else 0) γ 1

theorem vqbOcoWeights_def (M : ℕ) (hM : 0 < M) (γ : ℝ) (cumLoss : Fin M → ℝ) :
    vqbOcoWeights M hM γ cumLoss =
      hedgeForecaster (telescopingPriorPMF M hM) (fun t i ↦ if t = 0 then cumLoss i else 0) γ 1 :=
  rfl

/-- Real-valued entry formula for `vqbOcoWeights`. -/
theorem toReal_vqbOcoWeights_apply (M : ℕ) (hM : 0 < M) (γ : ℝ) (cumLoss : Fin M → ℝ)
    (i : Fin M) :
    (vqbOcoWeights M hM γ cumLoss i).toReal =
      ((telescopingPriorPMF M hM i).toReal * Real.exp (-γ * cumLoss i)) /
        ∑ j : Fin M, (telescopingPriorPMF M hM j).toReal * Real.exp (-γ * cumLoss j) := by
  rw [vqbOcoWeights_def, toReal_hedgeForecaster_apply, hedgeWeight_def]
  simp only [cumExpertLoss_def, Finset.sum_range_one, ↓reduceIte]

/-- Weighted aggregate iterate `x_t = ∑ i, ρ_{i, t} • x_{i, t}` from a `VqbOcoState`. -/
noncomputable def vqbOcoAggregate {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (M : ℕ) (hM : 0 < M) (γ : ℝ) {m : ℕ} (st : VqbOcoState E m M) : E :=
  ∑ i : Fin M, (vqbOcoWeights M hM γ st.cumLoss i).toReal • st.expert i

theorem vqbOcoAggregate_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (M : ℕ) (hM : 0 < M) (γ : ℝ) {m : ℕ} (st : VqbOcoState E m M) :
    vqbOcoAggregate M hM γ st =
      ∑ i : Fin M, (vqbOcoWeights M hM γ st.cumLoss i).toReal • st.expert i :=
  rfl

/-- Canonical one-step VQB-OCO state transition at round `t`: computes the aggregate decision
`xAgg`, observes `subgrad t xAgg` and `g t`, advances virtual queues
`Q + β_{i, t} * max (g t xAgg k) 0`, updates each expert via `vqbStep`, and accumulates linearized
Hedge losses `⟪subgrad t xAgg, expert i - xAgg⟫_ℝ`. -/
noncomputable def vqbOcoNextState {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Set E) {m M : ℕ} (hM : 0 < M) (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ)
    (α₀ β₀ γ c : ℝ) (t : ℕ) (st : VqbOcoState E m M) : VqbOcoState E m M :=
  let xAgg := vqbOcoAggregate M hM γ st
  let s := subgrad t xAgg
  { expert := fun i ↦
      let qNext : Fin m → ℝ := fun k ↦
        st.queue i k + vqbStepBeta α₀ β₀ c i t * max (g t xAgg k) 0
      vqbStep X s (g t) (vqbStepAlpha α₀ c i t) (vqbStepBeta α₀ β₀ c i t) qNext (st.expert i)
    queue := fun i k ↦ st.queue i k + vqbStepBeta α₀ β₀ c i t * max (g t xAgg k) 0
    cumLoss := fun i ↦ st.cumLoss i + ⟪s, st.expert i - xAgg⟫_ℝ }

theorem vqbOcoNextState_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Set E) {m M : ℕ} (hM : 0 < M) (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ)
    (α₀ β₀ γ c : ℝ) (t : ℕ) (st : VqbOcoState E m M) :
    vqbOcoNextState X hM subgrad g α₀ β₀ γ c t st =
      let xAgg := vqbOcoAggregate M hM γ st
      let s := subgrad t xAgg
      { expert := fun i ↦
          let qNext : Fin m → ℝ := fun k ↦
            st.queue i k + vqbStepBeta α₀ β₀ c i t * max (g t xAgg k) 0
          vqbStep X s (g t) (vqbStepAlpha α₀ c i t) (vqbStepBeta α₀ β₀ c i t) qNext (st.expert i)
        queue := fun i k ↦ st.queue i k + vqbStepBeta α₀ β₀ c i t * max (g t xAgg k) 0
        cumLoss := fun i ↦ st.cumLoss i + ⟪s, st.expert i - xAgg⟫_ℝ } :=
  rfl

@[simp, grind =]
theorem vqbOcoNextState_expert {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Set E) {m M : ℕ} (hM : 0 < M) (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ)
    (α₀ β₀ γ c : ℝ) (t : ℕ) (st : VqbOcoState E m M) (i : Fin M) :
    (vqbOcoNextState X hM subgrad g α₀ β₀ γ c t st).expert i =
      let xAgg := vqbOcoAggregate M hM γ st
      let qNext : Fin m → ℝ := fun k ↦
        st.queue i k + vqbStepBeta α₀ β₀ c i t * max (g t xAgg k) 0
      vqbStep X (subgrad t xAgg) (g t) (vqbStepAlpha α₀ c i t)
        (vqbStepBeta α₀ β₀ c i t) qNext (st.expert i) :=
  rfl

@[simp, grind =]
theorem vqbOcoNextState_queue {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Set E) {m M : ℕ} (hM : 0 < M) (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ)
    (α₀ β₀ γ c : ℝ) (t : ℕ) (st : VqbOcoState E m M) (i : Fin M) (k : Fin m) :
    (vqbOcoNextState X hM subgrad g α₀ β₀ γ c t st).queue i k =
      st.queue i k +
        vqbStepBeta α₀ β₀ c i t * max (g t (vqbOcoAggregate M hM γ st) k) 0 :=
  rfl

@[simp, grind =]
theorem vqbOcoNextState_cumLoss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Set E) {m M : ℕ} (hM : 0 < M) (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ)
    (α₀ β₀ γ c : ℝ) (t : ℕ) (st : VqbOcoState E m M) (i : Fin M) :
    (vqbOcoNextState X hM subgrad g α₀ β₀ γ c t st).cumLoss i =
      st.cumLoss i +
        ⟪subgrad t (vqbOcoAggregate M hM γ st),
          st.expert i - vqbOcoAggregate M hM γ st⟫_ℝ :=
  rfl

/-- Canonical VQB-OCO rollout `t ↦ VqbOcoState E m M` starting from `st₀`. -/
noncomputable def vqbOcoRollout {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Set E) {m M : ℕ} (hM : 0 < M) (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ)
    (α₀ β₀ γ c : ℝ) (st₀ : VqbOcoState E m M) : ℕ → VqbOcoState E m M
  | 0 => st₀
  | t + 1 => vqbOcoNextState X hM subgrad g α₀ β₀ γ c t
      (vqbOcoRollout X hM subgrad g α₀ β₀ γ c st₀ t)

@[simp, grind =]
theorem vqbOcoRollout_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Set E) {m M : ℕ} (hM : 0 < M) (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ)
    (α₀ β₀ γ c : ℝ) (st₀ : VqbOcoState E m M) :
    vqbOcoRollout X hM subgrad g α₀ β₀ γ c st₀ 0 = st₀ :=
  rfl

@[simp, grind =]
theorem vqbOcoRollout_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Set E) {m M : ℕ} (hM : 0 < M) (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ)
    (α₀ β₀ γ c : ℝ) (st₀ : VqbOcoState E m M) (t : ℕ) :
    vqbOcoRollout X hM subgrad g α₀ β₀ γ c st₀ (t + 1) =
      vqbOcoNextState X hM subgrad g α₀ β₀ γ c t
        (vqbOcoRollout X hM subgrad g α₀ β₀ γ c st₀ t) :=
  rfl

/-- Nonnegativity invariant of virtual queues along `vqbOcoRollout` when initialized nonnegatively
with `0 ≤ β₀`. -/
theorem vqbOcoRollout_queue_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Set E) {m M : ℕ} (hM : 0 < M) (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ)
    {α₀ β₀ γ c : ℝ} (hβ₀ : 0 ≤ β₀) {st₀ : VqbOcoState E m M}
    (hq₀ : ∀ i k, 0 ≤ st₀.queue i k) (t : ℕ) (i : Fin M) (k : Fin m) :
    0 ≤ (vqbOcoRollout X hM subgrad g α₀ β₀ γ c st₀ t).queue i k := by
  induction t with
  | zero => exact hq₀ i k
  | succ t ih =>
    rw [vqbOcoRollout_succ, vqbOcoNextState_queue]
    exact add_nonneg ih (mul_nonneg (vqbStepBeta_nonneg hβ₀ α₀ c i t) (le_max_right _ _))

/-- Along `vqbOcoRollout` on a nonempty compact domain `X` with constraints `g` continuous on `X`
for `t < T`, every expert iterate up to `T` stays in `X` and minimizes `vqbStepObj` at each round
`t < T`. -/
theorem vqbOcoRollout_expert_mem_and_isMinOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Set E} (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    {m M T : ℕ} (hM : 0 < M) (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ)
    (hg_cont : ∀ t < T, ∀ k, ContinuousOn (fun x ↦ g t x k) X)
    (α₀ β₀ γ c : ℝ) {st₀ : VqbOcoState E m M} (hx₀ : ∀ i, st₀.expert i ∈ X) :
    (∀ t ≤ T, ∀ (i : Fin M), (vqbOcoRollout X hM subgrad g α₀ β₀ γ c st₀ t).expert i ∈ X) ∧
    (∀ t < T, ∀ (i : Fin M),
      IsMinOn
        (vqbStepObj
          (subgrad t (vqbOcoAggregate M hM γ (vqbOcoRollout X hM subgrad g α₀ β₀ γ c st₀ t)))
          (g t) (vqbStepAlpha α₀ c i t) (vqbStepBeta α₀ β₀ c i t)
          ((vqbOcoRollout X hM subgrad g α₀ β₀ γ c st₀ (t + 1)).queue i)
          ((vqbOcoRollout X hM subgrad g α₀ β₀ γ c st₀ t).expert i))
        X ((vqbOcoRollout X hM subgrad g α₀ β₀ γ c st₀ (t + 1)).expert i)) := by
  have hmem : ∀ t ≤ T, ∀ (i : Fin M),
      (vqbOcoRollout X hM subgrad g α₀ β₀ γ c st₀ t).expert i ∈ X := by
    intro t ht
    induction t with
    | zero => exact hx₀
    | succ t _ =>
      intro i
      rw [vqbOcoRollout_succ, vqbOcoNextState_expert]
      exact vqbStep_mem _ _ _ _ _ hX_comp hX_ne (hg_cont t ht)
  refine ⟨hmem, fun t ht i ↦ ?_⟩
  rw [vqbOcoRollout_succ]
  dsimp only [vqbOcoNextState]
  exact isMinOn_vqbStep _ _ _ _ _ hX_comp hX_ne (hg_cont t ht)

/-- Along `vqbOcoRollout`, `st.cumLoss i` equals `cumExpertLoss` of the linearized losses, and
`vqbOcoWeights` equals `hedgeForecaster` on the telescoping prior. -/
theorem vqbOcoRollout_weights_eq_hedgeForecaster {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : Set E) {m M : ℕ} (hM : 0 < M) (subgrad : ℕ → E → E)
    (g : ℕ → E → Fin m → ℝ) (α₀ β₀ γ c : ℝ) (st₀ : VqbOcoState E m M)
    (hcum₀ : st₀.cumLoss = 0) (t : ℕ) :
    let rollout := vqbOcoRollout X hM subgrad g α₀ β₀ γ c st₀
    let xAgg := fun τ ↦ vqbOcoAggregate M hM γ (rollout τ)
    let ℓ : ℕ → Fin M → ℝ := fun τ j ↦ ⟪subgrad τ (xAgg τ), (rollout τ).expert j - xAgg τ⟫_ℝ
    vqbOcoWeights M hM γ (rollout t).cumLoss =
      hedgeForecaster (telescopingPriorPMF M hM) ℓ γ t := by
  let rollout := vqbOcoRollout X hM subgrad g α₀ β₀ γ c st₀
  let xAgg := fun τ ↦ vqbOcoAggregate M hM γ (rollout τ)
  let ℓ : ℕ → Fin M → ℝ := fun τ j ↦ ⟪subgrad τ (xAgg τ), (rollout τ).expert j - xAgg τ⟫_ℝ
  have hcum : ∀ τ i, (vqbOcoRollout X hM subgrad g α₀ β₀ γ c st₀ τ).cumLoss i =
      cumExpertLoss ℓ τ i := by
    intro τ
    induction τ with
    | zero => intro i; simp [hcum₀]
    | succ τ ih =>
      intro i
      rw [cumExpertLoss_succ, ← ih i]
      rfl
  ext i
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    toReal_vqbOcoWeights_apply, toReal_hedgeForecaster_apply, hedgeWeight_def]
  dsimp only [rollout, xAgg, ℓ] at hcum ⊢
  simp_rw [hcum t]

private lemma vqbOco_singleExpert_inner_sum_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Set E} (hX_conv : Convex ℝ X)
    {d G α₀ β₀ c : ℝ} (hd : 0 < d) (hdiam : ∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ d)
    (hα₀ : 0 < α₀) (hβ₀ : 0 ≤ β₀) (hc0 : 0 < c) (hc1 : c < 1)
    {m T M : ℕ} (hT : 1 ≤ T) (g : ℕ → E → Fin m → ℝ)
    (xExpert : Fin M → ℕ → E) (Q : Fin M → ℕ → Fin m → ℝ) (s : ℕ → E)
    (hg_conv : ∀ t < T, ∀ k : Fin m, ConvexOn ℝ X (fun x ↦ g t x k))
    (hx_mem : ∀ t ≤ T, ∀ i, xExpert i t ∈ X)
    (hQ_nonneg : ∀ t < T, ∀ i k, 0 ≤ Q i t k)
    (hs_bound : ∀ t < T, ‖s t‖ ≤ G)
    (hx_step : ∀ t < T, ∀ i : Fin M, IsMinOn
      (vqbStepObj (s t) (g t) (vqbStepAlpha α₀ c i t) (vqbStepBeta α₀ β₀ c i t) (Q i t)
        (xExpert i t))
      X (xExpert i (t + 1)))
    (y : ℕ → E) (hy_mem : ∀ t < T, y t ∈ X) (hy_feas : ∀ t < T, ∀ k : Fin m, g t (y t) k ≤ 0)
    (i₀ : Fin M) :
    ∑ t ∈ Finset.range T, ⟪s t, xExpert i₀ t - y t⟫_ℝ ≤
      G ^ 2 * α₀ * (2 : ℝ) ^ (i₀ : ℕ) / (2 * (1 - c)) * (T : ℝ) ^ (1 - c) +
        2 * d ^ 2 / (α₀ * (2 : ℝ) ^ (i₀ : ℕ)) * (T : ℝ) ^ c * (1 + pathLength y T / d) := by
  let y' : ℕ → E := fun t ↦ if t < T then y t else y (T - 1)
  have hy'_mem : ∀ t ≤ T, y' t ∈ X := fun t _ ↦ by
    dsimp only [y']
    split_ifs with ht
    · exact hy_mem t ht
    · exact hy_mem (T - 1) (by omega)
  have hy'_path : ∑ t ∈ Finset.range T, ‖y' (t + 1) - y' t‖ = pathLength y T := by
    have hlast : T = (T - 1) + 1 := (Nat.sub_add_cancel hT).symm
    conv_lhs => rw [hlast, Finset.sum_range_succ]
    have hzero : ‖y' ((T - 1) + 1) - y' (T - 1)‖ = 0 := by
      have h1 : ¬ ((T - 1) + 1 < T) := by omega
      simp [y', h1]
    rw [hzero, add_zero, pathLength_def]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht1 : t + 1 < T := by have := Finset.mem_range.mp ht; omega
    have ht0 : t < T := by omega
    simp [y', ht1, ht0]
  have hone : ∀ t ∈ Finset.range T,
      ⟪s t, xExpert i₀ t - y t⟫_ℝ ≤
        G ^ 2 * vqbStepAlpha α₀ c i₀ t / 2 +
          (‖y' t - xExpert i₀ t‖ ^ 2 - ‖y' t - xExpert i₀ (t + 1)‖ ^ 2) /
            vqbStepAlpha α₀ c i₀ t := by
    intro t ht
    have htT : t < T := Finset.mem_range.mp ht
    have hαt : 0 < vqbStepAlpha α₀ c i₀ t := vqbStepAlpha_pos hα₀ c i₀ t
    have hβt : 0 ≤ vqbStepBeta α₀ β₀ c i₀ t := vqbStepBeta_nonneg hβ₀ α₀ c i₀ t
    have h1 := vqbStep_one_step_feasible_le hX_conv hαt hβt (hQ_nonneg t htT i₀)
      (hg_conv t htT) (hs_bound t htT) (hx_mem (t + 1) htT i₀) (hy_mem t htT)
      (hy_feas t htT) (hx_step t htT i₀)
    simpa [y', htT] using h1
  have hsum1 := Finset.sum_le_sum hone
  rw [Finset.sum_add_distrib] at hsum1
  have hpow_neg :
      ∑ t ∈ Finset.range T, G ^ 2 * vqbStepAlpha α₀ c i₀ t / 2 ≤
        G ^ 2 * α₀ * (2 : ℝ) ^ (i₀ : ℕ) / (2 * (1 - c)) * (T : ℝ) ^ (1 - c) := by
    have heq : ∑ t ∈ Finset.range T, G ^ 2 * vqbStepAlpha α₀ c i₀ t / 2 =
        (G ^ 2 * α₀ * (2 : ℝ) ^ (i₀ : ℕ) / 2) *
          ∑ t ∈ Finset.range T, ((t : ℝ) + 1) ^ (-c) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [vqbStepAlpha_def, Real.rpow_neg (by positivity)]
      ring
    rw [heq]
    have hneg := sum_add_one_rpow_neg_le hc0.le hc1 T
    have hmul := mul_le_mul_of_nonneg_left hneg (by positivity :
      0 ≤ G ^ 2 * α₀ * (2 : ℝ) ^ (i₀ : ℕ) / 2)
    have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr hc1.ne'
    refine hmul.trans_eq ?_
    field_simp [h1c]
  have hnorm_tel :
      ∑ t ∈ Finset.range T,
          (‖y' t - xExpert i₀ t‖ ^ 2 - ‖y' t - xExpert i₀ (t + 1)‖ ^ 2) /
            vqbStepAlpha α₀ c i₀ t ≤
        2 * d ^ 2 / (α₀ * (2 : ℝ) ^ (i₀ : ℕ)) * (T : ℝ) ^ c * (1 + pathLength y T / d) := by
    have heq :
        ∑ t ∈ Finset.range T,
            (‖y' t - xExpert i₀ t‖ ^ 2 - ‖y' t - xExpert i₀ (t + 1)‖ ^ 2) /
              vqbStepAlpha α₀ c i₀ t =
          (α₀ * (2 : ℝ) ^ (i₀ : ℕ))⁻¹ *
            ∑ t ∈ Finset.range T,
              ((t : ℝ) + 1) ^ c *
                (‖y' t - xExpert i₀ t‖ ^ 2 - ‖y' t - xExpert i₀ (t + 1)‖ ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [vqbStepAlpha_def]
      have ht1 : ((t : ℝ) + 1) ^ c ≠ 0 := (Real.rpow_pos_of_pos (by positivity) c).ne'
      have h2i : (2 : ℝ) ^ (i₀ : ℕ) ≠ 0 := by positivity
      field_simp [hα₀.ne', h2i, ht1]
    rw [heq]
    have htel := sum_add_one_rpow_mul_norm_sq_sub_le_div hc0.le hc1.le hd hdiam hT
      (fun t ht ↦ hx_mem t ht i₀) hy'_mem
    rw [hy'_path] at htel
    have hmul := mul_le_mul_of_nonneg_left htel (by positivity :
      0 ≤ (α₀ * (2 : ℝ) ^ (i₀ : ℕ))⁻¹)
    refine hmul.trans_eq ?_
    field_simp [hα₀.ne']
  linarith

/-- **Explicit adaptive dynamic regret bound for VQB-OCO**: under diameter `d > 0` on convex `X`,
`T ≥ 1`, `α₀, γ₀ > 0`, `β₀, G ≥ 0`, `c ∈ (0, 1)`, `κ ≥ 0`, objectives `f t` admitting subgradients
`s t ∈ hilbertSubdiff (f t) (xAgg t)` with `‖s t‖ ≤ G`, componentwise convex constraints `g t`,
nonnegative queues `Q i t k`, one-step proximal minimization of `xExpert i (t + 1)`, and Hedge
aggregation `xAgg t`, every feasible comparator sequence `y t ∈ X` (`∀ k, g t (y t) k ≤ 0`) with
path length `P_x = pathLength y T` satisfies the explicit dynamic regret bound. -/
theorem vqbOco_dynamicRegret_explicit_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Set E} (hX_conv : Convex ℝ X)
    {d G α₀ β₀ γ₀ c κ : ℝ} (hd : 0 < d) (hdiam : ∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ d)
    (hG : 0 ≤ G) (hα₀ : 0 < α₀) (hβ₀ : 0 ≤ β₀) (hγ₀ : 0 < γ₀)
    (hc0 : 0 < c) (hc1 : c < 1) (hκ0 : 0 ≤ κ)
    {m T : ℕ} (hT : 1 ≤ T)
    (f : ℕ → E → ℝ) (g : ℕ → E → Fin m → ℝ)
    (xExpert : Fin (vqbNumExperts κ T) → ℕ → E)
    (Q : Fin (vqbNumExperts κ T) → ℕ → Fin m → ℝ)
    (xAgg s : ℕ → E)
    (hg_conv : ∀ t < T, ∀ k : Fin m, ConvexOn ℝ X (fun x ↦ g t x k))
    (hx_mem : ∀ t ≤ T, ∀ i, xExpert i t ∈ X)
    (hQ_nonneg : ∀ t < T, ∀ i k, 0 ≤ Q i t k)
    (hs_mem : ∀ t < T, s t ∈ hilbertSubdiff (f t) (xAgg t))
    (hs_bound : ∀ t < T, ‖s t‖ ≤ G)
    (hx_step : ∀ t < T, ∀ i : Fin (vqbNumExperts κ T), IsMinOn
      (vqbStepObj (s t) (g t) (vqbStepAlpha α₀ c i t) (vqbStepBeta α₀ β₀ c i t) (Q i t)
        (xExpert i t))
      X (xExpert i (t + 1)))
    (hx_agg : ∀ t < T, xAgg t = ∑ i : Fin (vqbNumExperts κ T),
      (hedgeForecaster (telescopingPriorPMF (vqbNumExperts κ T) (vqbNumExperts_pos κ T))
        (fun τ j ↦ ⟪s τ, xExpert j τ - xAgg τ⟫_ℝ) (vqbHedgeRate γ₀ c T) t i).toReal •
          xExpert i t)
    (y : ℕ → E) (hy_mem : ∀ t < T, y t ∈ X) (hy_feas : ∀ t < T, ∀ k : Fin m, g t (y t) k ≤ 0) :
    let P_x := pathLength y T
    ∑ t ∈ Finset.range T, (f t (xAgg t) - f t (y t)) ≤
      4 * d ^ 2 / α₀ * (T : ℝ) ^ c * (1 + P_x / d) ^ (1 - κ) +
        G ^ 2 * α₀ / (2 * (1 - c)) * (T : ℝ) ^ (1 - c) * (1 + P_x / d) ^ κ +
        γ₀ * (G * d) ^ 2 / 2 * (T : ℝ) ^ (1 - c) +
        2 / γ₀ * (T : ℝ) ^ c *
          Real.log ((Nat.floor (κ * Real.logb 2 (1 + P_x / d)) : ℝ) + 2) := by
  let M := vqbNumExperts κ T
  have hM : 0 < M := vqbNumExperts_pos κ T
  let P_x := pathLength y T
  have hPx0 : 0 ≤ P_x := pathLength_nonneg y T
  have hPxT : P_x ≤ (T : ℝ) * d := pathLength_le_mul_diam hd.le hdiam hy_mem
  have hi₀_lt : Nat.floor (κ * Real.logb 2 (1 + P_x / d)) < M :=
    targetExpertIndex_lt_vqbNumExperts hκ0 hd hPx0 hPxT
  let i₀ : Fin M := ⟨Nat.floor (κ * Real.logb 2 (1 + P_x / d)), hi₀_lt⟩
  let γ := vqbHedgeRate γ₀ c T
  have hγ : 0 < γ := vqbHedgeRate_pos hγ₀ c hT
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hTc_pos : 0 < (T : ℝ) ^ c := Real.rpow_pos_of_pos hTr c
  have hhedge := sum_hedgeForecaster_inner_sub_le hM hX_conv hd.le hdiam hG hγ xExpert xAgg s
    (fun t ht ↦ hx_mem t ht.le) hs_bound hx_agg i₀
  have hstep_sum := vqbOco_singleExpert_inner_sum_le hX_conv hd hdiam hα₀ hβ₀ hc0 hc1 hT g
    xExpert Q s hg_conv hx_mem hQ_nonneg hs_bound hx_step y hy_mem hy_feas i₀
  have hu_pos : 0 < 1 + P_x / d := by positivity
  have htwo_le : (2 : ℝ) ^ (i₀ : ℕ) ≤ (1 + P_x / d) ^ κ :=
    two_pow_targetExpertIndex_le hκ0 hd hPx0
  have hle_two : (1 + P_x / d) ^ κ ≤ (2 : ℝ) ^ ((i₀ : ℕ) + 1) :=
    rpow_le_two_pow_targetExpertIndex_succ hd hPx0
  have htermA :
      2 * d ^ 2 / (α₀ * (2 : ℝ) ^ (i₀ : ℕ)) * (T : ℝ) ^ c * (1 + P_x / d) ≤
        4 * d ^ 2 / α₀ * (T : ℝ) ^ c * (1 + P_x / d) ^ (1 - κ) := by
    have hpow_split : (1 + P_x / d) ^ (1 - κ) = (1 + P_x / d) * ((1 + P_x / d) ^ κ)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hu_pos, Real.rpow_one, Real.rpow_neg hu_pos.le]
    have hinv_2 : ((2 : ℝ) ^ (i₀ : ℕ))⁻¹ ≤ 2 * ((1 + P_x / d) ^ κ)⁻¹ := by
      have h2i_pos : (0 : ℝ) < (2 : ℝ) ^ (i₀ : ℕ) := by positivity
      have huκ_pos : 0 < (1 + P_x / d) ^ κ := Real.rpow_pos_of_pos hu_pos κ
      rw [pow_succ'] at hle_two
      rw [← mul_le_mul_iff_right₀ h2i_pos, mul_inv_cancel₀ h2i_pos.ne']
      have hdiv : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ (i₀ : ℕ) * ((1 + P_x / d) ^ κ)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div huκ_pos]; exact hle_two
      linarith
    rw [show 2 * d ^ 2 / (α₀ * (2 : ℝ) ^ (i₀ : ℕ)) * (T : ℝ) ^ c * (1 + P_x / d) =
        (2 * d ^ 2 / α₀ * (T : ℝ) ^ c * (1 + P_x / d)) * ((2 : ℝ) ^ (i₀ : ℕ))⁻¹ by ring,
      hpow_split]
    exact (mul_le_mul_of_nonneg_left hinv_2 (by positivity)).trans_eq (by ring)
  have htermB :
      G ^ 2 * α₀ * (2 : ℝ) ^ (i₀ : ℕ) / (2 * (1 - c)) * (T : ℝ) ^ (1 - c) ≤
        G ^ 2 * α₀ / (2 * (1 - c)) * (T : ℝ) ^ (1 - c) * (1 + P_x / d) ^ κ := by
    have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
    have hmul := mul_le_mul_of_nonneg_left htwo_le
      (by positivity : 0 ≤ G ^ 2 * α₀ / (2 * (1 - c)) * (T : ℝ) ^ (1 - c))
    exact (le_of_eq (by ring)).trans (hmul.trans_eq (by ring))
  have htermC :
      γ * (G * d) ^ 2 * (T : ℝ) / 2 = γ₀ * (G * d) ^ 2 / 2 * (T : ℝ) ^ (1 - c) := by
    have hT_pow : (T : ℝ) / (T : ℝ) ^ c = (T : ℝ) ^ (1 - c) := by
      rw [sub_eq_add_neg, Real.rpow_add hTr, Real.rpow_one, Real.rpow_neg hTr.le, div_eq_mul_inv]
    simp only [γ, vqbHedgeRate_def]
    rw [show γ₀ / (T : ℝ) ^ c * (G * d) ^ 2 * (T : ℝ) / 2 =
        γ₀ * (G * d) ^ 2 / 2 * ((T : ℝ) / (T : ℝ) ^ c) by ring, hT_pow]
  have htermD :
      2 * Real.log ((i₀ : ℝ) + 2) / γ =
        2 / γ₀ * (T : ℝ) ^ c *
          Real.log ((Nat.floor (κ * Real.logb 2 (1 + P_x / d)) : ℝ) + 2) := by
    simp only [γ, vqbHedgeRate_def, i₀]; field_simp [hγ₀.ne', hTc_pos.ne']
  have hsubgrad :
      ∑ t ∈ Finset.range T, (f t (xAgg t) - f t (y t)) ≤
        ∑ t ∈ Finset.range T, ⟪s t, xAgg t - xExpert i₀ t⟫_ℝ +
          ∑ t ∈ Finset.range T, ⟪s t, xExpert i₀ t - y t⟫_ℝ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have hsub := mem_hilbertSubdiff_iff.mp (hs_mem t (Finset.mem_range.mp ht)) (y t)
    have hinner : -⟪s t, y t - xAgg t⟫_ℝ = ⟪s t, xAgg t - y t⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    have hsplit : ⟪s t, xAgg t - y t⟫_ℝ =
        ⟪s t, xAgg t - xExpert i₀ t⟫_ℝ + ⟪s t, xExpert i₀ t - y t⟫_ℝ := by
      rw [show xAgg t - y t = (xAgg t - xExpert i₀ t) + (xExpert i₀ t - y t) by abel,
        inner_add_right]
    linarith
  linarith

/-- **Adaptive dynamic regret theorem for VQB-OCO (uniform-constant form)**: for fixed
`(α₀, γ₀, c, κ, G, d)` with `α₀, γ₀, d > 0`, `G ≥ 0`, `c ∈ (0, 1)`, and `κ ∈ [0, c]`, there
exists a constant `C > 0` independent of `T`, `m`, `f`, `g`, `Q`, `y`, and `P_x` such that every
VQB-OCO trajectory satisfies
`∑ t < T, (f t (xAgg t) - f t (y t)) ≤ C * (T^c (1 + P_x)^(1 - κ) + T^(1 - c) (1 + P_x)^κ)`. -/
theorem vqbOco_dynamicRegret_le
    {d G α₀ γ₀ c κ : ℝ} (hd : 0 < d) (hG : 0 ≤ G) (hα₀ : 0 < α₀) (hγ₀ : 0 < γ₀)
    (hc0 : 0 < c) (hc1 : c < 1) (hκ0 : 0 ≤ κ) (hκc : κ ≤ c) :
    ∃ C > 0,
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Set E},
        Convex ℝ X → (∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ d) →
        ∀ {β₀ : ℝ}, 0 ≤ β₀ → ∀ {m T : ℕ}, 1 ≤ T →
        ∀ (f : ℕ → E → ℝ) (g : ℕ → E → Fin m → ℝ)
          (xExpert : Fin (vqbNumExperts κ T) → ℕ → E)
          (Q : Fin (vqbNumExperts κ T) → ℕ → Fin m → ℝ)
          (xAgg s : ℕ → E),
          (∀ t < T, ∀ k : Fin m, ConvexOn ℝ X (fun x ↦ g t x k)) →
          (∀ t ≤ T, ∀ i, xExpert i t ∈ X) →
          (∀ t < T, ∀ i k, 0 ≤ Q i t k) →
          (∀ t < T, s t ∈ hilbertSubdiff (f t) (xAgg t)) →
          (∀ t < T, ‖s t‖ ≤ G) →
          (∀ t < T, ∀ i : Fin (vqbNumExperts κ T), IsMinOn
            (vqbStepObj (s t) (g t) (vqbStepAlpha α₀ c i t) (vqbStepBeta α₀ β₀ c i t) (Q i t)
              (xExpert i t))
            X (xExpert i (t + 1))) →
          (∀ t < T, xAgg t = ∑ i : Fin (vqbNumExperts κ T),
            (hedgeForecaster (telescopingPriorPMF (vqbNumExperts κ T) (vqbNumExperts_pos κ T))
              (fun τ j ↦ ⟪s τ, xExpert j τ - xAgg τ⟫_ℝ) (vqbHedgeRate γ₀ c T) t i).toReal •
                xExpert i t) →
          ∀ (y : ℕ → E), (∀ t < T, y t ∈ X) → (∀ t < T, ∀ k : Fin m, g t (y t) k ≤ 0) →
            ∑ t ∈ Finset.range T, (f t (xAgg t) - f t (y t)) ≤
              C * ((T : ℝ) ^ c * (1 + pathLength y T) ^ (1 - κ) +
                (T : ℝ) ^ (1 - c) * (1 + pathLength y T) ^ κ) := by
  let kScale : ℝ := max 1 d⁻¹
  have hkScale : 1 ≤ kScale := le_max_left 1 d⁻¹
  have h1k_pos : 0 < 1 - κ := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_log : ℝ := (1 - κ)⁻¹ * (2 + (Real.log 2)⁻¹) ^ (1 - κ) * kScale ^ (1 - κ)
  let C₁ : ℝ := 4 * d ^ 2 / α₀ * kScale ^ (1 - κ) + 2 / γ₀ * C_log
  let C₂ : ℝ := G ^ 2 * α₀ / (2 * (1 - c)) * kScale ^ κ + γ₀ * (G * d) ^ 2 / 2
  let C : ℝ := max 1 (max C₁ C₂)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro E _ _ X hX_conv hdiam β₀ hβ₀ m T hT f g xExpert Q xAgg s hg_conv hx_mem hQ_nn hs_mem
    hs_bd hx_step hx_agg y hy_mem hy_feas
  have hexp := vqbOco_dynamicRegret_explicit_le hX_conv hd hdiam hG hα₀ hβ₀ hγ₀ hc0 hc1 hκ0
    hT f g xExpert Q xAgg s hg_conv hx_mem hQ_nn hs_mem hs_bd hx_step hx_agg y hy_mem hy_feas
  dsimp only at hexp
  set P_x := pathLength y T
  have hPx0 : 0 ≤ P_x := pathLength_nonneg y T
  have h1Px_ge : 1 ≤ 1 + P_x := by linarith
  have h1Px_pos : 0 < 1 + P_x := by linarith
  have hu_ge : 1 ≤ 1 + P_x / d := by have : 0 ≤ P_x / d := div_nonneg hPx0 hd.le; linarith
  have hu_pos : 0 < 1 + P_x / d := by linarith
  have hu_le : 1 + P_x / d ≤ kScale * (1 + P_x) := by
    have hdinv : d⁻¹ ≤ kScale := le_max_right 1 d⁻¹
    calc
      1 + P_x / d = 1 + d⁻¹ * P_x := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ kScale * 1 + kScale * P_x :=
        add_le_add (by linarith) (mul_le_mul_of_nonneg_right hdinv hPx0)
      _ = kScale * (1 + P_x) := by ring
  have hu_1k : (1 + P_x / d) ^ (1 - κ) ≤ kScale ^ (1 - κ) * (1 + P_x) ^ (1 - κ) :=
    (Real.rpow_le_rpow hu_pos.le hu_le h1k_pos.le).trans_eq
      (Real.mul_rpow (by positivity) h1Px_pos.le)
  have hu_k : (1 + P_x / d) ^ κ ≤ kScale ^ κ * (1 + P_x) ^ κ :=
    (Real.rpow_le_rpow hu_pos.le hu_le hκ0).trans_eq (Real.mul_rpow (by positivity) h1Px_pos.le)
  let z : ℝ := (Nat.floor (κ * Real.logb 2 (1 + P_x / d)) : ℝ) + 2
  have hz_ge : 2 ≤ z := by
    have : (0 : ℝ) ≤ Nat.floor (κ * Real.logb 2 (1 + P_x / d)) := Nat.cast_nonneg _
    linarith
  have hz_pos : 0 < z := by linarith
  have hlog_z : Real.log z ≤ (1 - κ)⁻¹ * z ^ (1 - κ) := by
    have hrpow : (1 - κ) * Real.log z = Real.log (z ^ (1 - κ)) :=
      (Real.log_rpow hz_pos (1 - κ)).symm
    have hlog1 : Real.log (z ^ (1 - κ)) ≤ z ^ (1 - κ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hz_pos _)
    have hdiv := mul_le_mul_of_nonneg_left (by linarith : (1 - κ) * Real.log z ≤ z ^ (1 - κ))
      (inv_pos.mpr h1k_pos).le
    rwa [← mul_assoc, inv_mul_cancel₀ h1k_pos.ne', one_mul] at hdiv
  have hz_le : z ≤ (2 + (Real.log 2)⁻¹) * (1 + P_x / d) := by
    have hlogb_nn : 0 ≤ Real.logb 2 (1 + P_x / d) := Real.logb_nonneg one_lt_two hu_ge
    have hfl : (Nat.floor (κ * Real.logb 2 (1 + P_x / d)) : ℝ) ≤
        κ * Real.logb 2 (1 + P_x / d) := Nat.floor_le (mul_nonneg hκ0 hlogb_nn)
    have hκ_le1 : κ ≤ 1 := hκc.trans hc1.le
    have hlog_lin : Real.log (1 + P_x / d) ≤ 1 + P_x / d := by
      linarith [Real.log_le_sub_one_of_pos hu_pos]
    have hlogb_le : Real.logb 2 (1 + P_x / d) ≤ (Real.log 2)⁻¹ * (1 + P_x / d) := by
      simp only [Real.logb, div_eq_mul_inv, mul_comm _ (Real.log 2)⁻¹]
      exact mul_le_mul_of_nonneg_left hlog_lin (inv_pos.mpr hlog2_pos).le
    calc
      z ≤ κ * Real.logb 2 (1 + P_x / d) + 2 := by linarith
      _ ≤ 1 * Real.logb 2 (1 + P_x / d) + 2 * (1 + P_x / d) := by nlinarith [hlogb_nn, hu_ge]
      _ ≤ (Real.log 2)⁻¹ * (1 + P_x / d) + 2 * (1 + P_x / d) := by linarith
      _ = (2 + (Real.log 2)⁻¹) * (1 + P_x / d) := by ring
  have hlog_z_bound : Real.log z ≤ C_log * (1 + P_x) ^ (1 - κ) := by
    have hz_rpow : z ^ (1 - κ) ≤ (2 + (Real.log 2)⁻¹) ^ (1 - κ) * (1 + P_x / d) ^ (1 - κ) :=
      (Real.rpow_le_rpow hz_pos.le hz_le h1k_pos.le).trans_eq
        (Real.mul_rpow (by positivity) hu_pos.le)
    calc
      Real.log z ≤ (1 - κ)⁻¹ * z ^ (1 - κ) := hlog_z
      _ ≤ (1 - κ)⁻¹ * ((2 + (Real.log 2)⁻¹) ^ (1 - κ) *
          (kScale ^ (1 - κ) * (1 + P_x) ^ (1 - κ))) :=
        mul_le_mul_of_nonneg_left (hz_rpow.trans (mul_le_mul_of_nonneg_left hu_1k (by positivity)))
          (inv_pos.mpr h1k_pos).le
      _ = C_log * (1 + P_x) ^ (1 - κ) := by simp only [C_log]; ring
  have h1Px_k_ge : 1 ≤ (1 + P_x) ^ κ := Real.one_le_rpow h1Px_ge hκ0
  have hA : 4 * d ^ 2 / α₀ * (T : ℝ) ^ c * (1 + P_x / d) ^ (1 - κ) ≤
      (4 * d ^ 2 / α₀ * kScale ^ (1 - κ)) * (T : ℝ) ^ c * (1 + P_x) ^ (1 - κ) :=
    (mul_le_mul_of_nonneg_left hu_1k (by positivity)).trans_eq (by ring)
  have hB : G ^ 2 * α₀ / (2 * (1 - c)) * (T : ℝ) ^ (1 - c) * (1 + P_x / d) ^ κ ≤
      (G ^ 2 * α₀ / (2 * (1 - c)) * kScale ^ κ) * (T : ℝ) ^ (1 - c) * (1 + P_x) ^ κ :=
    (mul_le_mul_of_nonneg_left hu_k (by positivity)).trans_eq (by ring)
  have hC : γ₀ * (G * d) ^ 2 / 2 * (T : ℝ) ^ (1 - c) ≤
      (γ₀ * (G * d) ^ 2 / 2) * (T : ℝ) ^ (1 - c) * (1 + P_x) ^ κ :=
    (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left h1Px_k_ge (by positivity))
  have hD : 2 / γ₀ * (T : ℝ) ^ c * Real.log z ≤
      (2 / γ₀ * C_log) * (T : ℝ) ^ c * (1 + P_x) ^ (1 - κ) :=
    (mul_le_mul_of_nonneg_left hlog_z_bound (by positivity)).trans_eq (by ring)
  have hC1 : C₁ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC2 : C₂ ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hsum_bd :
      4 * d ^ 2 / α₀ * (T : ℝ) ^ c * (1 + P_x / d) ^ (1 - κ) +
        G ^ 2 * α₀ / (2 * (1 - c)) * (T : ℝ) ^ (1 - c) * (1 + P_x / d) ^ κ +
        γ₀ * (G * d) ^ 2 / 2 * (T : ℝ) ^ (1 - c) + 2 / γ₀ * (T : ℝ) ^ c * Real.log z ≤
      C₁ * ((T : ℝ) ^ c * (1 + P_x) ^ (1 - κ)) + C₂ * ((T : ℝ) ^ (1 - c) * (1 + P_x) ^ κ) := by
    have hr1 : (4 * d ^ 2 / α₀ * kScale ^ (1 - κ)) * (T : ℝ) ^ c * (1 + P_x) ^ (1 - κ) +
        (2 / γ₀ * C_log) * (T : ℝ) ^ c * (1 + P_x) ^ (1 - κ) =
        C₁ * ((T : ℝ) ^ c * (1 + P_x) ^ (1 - κ)) := by simp only [C₁]; ring
    have hr2 : (G ^ 2 * α₀ / (2 * (1 - c)) * kScale ^ κ) * (T : ℝ) ^ (1 - c) * (1 + P_x) ^ κ +
        (γ₀ * (G * d) ^ 2 / 2) * (T : ℝ) ^ (1 - c) * (1 + P_x) ^ κ =
        C₂ * ((T : ℝ) ^ (1 - c) * (1 + P_x) ^ κ) := by simp only [C₂]; ring
    linarith
  have hfinal :
      C₁ * ((T : ℝ) ^ c * (1 + P_x) ^ (1 - κ)) + C₂ * ((T : ℝ) ^ (1 - c) * (1 + P_x) ^ κ) ≤
        C * ((T : ℝ) ^ c * (1 + P_x) ^ (1 - κ) + (T : ℝ) ^ (1 - c) * (1 + P_x) ^ κ) := by
    have h1 := mul_le_mul_of_nonneg_right hC1
      (by positivity : 0 ≤ (T : ℝ) ^ c * (1 + P_x) ^ (1 - κ))
    have h2 := mul_le_mul_of_nonneg_right hC2
      (by positivity : 0 ≤ (T : ℝ) ^ (1 - c) * (1 + P_x) ^ κ)
    linarith
  exact hexp.trans (hsum_bd.trans hfinal)

private lemma vqbOcoRollout_agg_eq_and_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Set E} (hX_conv : Convex ℝ X)
    {m M T : ℕ} (hM : 0 < M) (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ)
    (α₀ β₀ γ c : ℝ) (st₀ : VqbOcoState E m M) (hcum₀ : st₀.cumLoss = 0)
    (hmem : ∀ t ≤ T, ∀ i : Fin M,
      (vqbOcoRollout X hM subgrad g α₀ β₀ γ c st₀ t).expert i ∈ X) :
    let rollout := vqbOcoRollout X hM subgrad g α₀ β₀ γ c st₀
    let xExpert : Fin M → ℕ → E := fun i t ↦ (rollout t).expert i
    let xAgg : ℕ → E := fun t ↦ vqbOcoAggregate M hM γ (rollout t)
    let s : ℕ → E := fun t ↦ subgrad t (xAgg t)
    (∀ t < T, xAgg t = ∑ i : Fin M,
      (hedgeForecaster (telescopingPriorPMF M hM)
        (fun τ j ↦ ⟪s τ, xExpert j τ - xAgg τ⟫_ℝ) γ t i).toReal • xExpert i t) ∧
    (∀ t < T, xAgg t ∈ X) := by
  let rollout := vqbOcoRollout X hM subgrad g α₀ β₀ γ c st₀
  let xExpert : Fin M → ℕ → E := fun i t ↦ (rollout t).expert i
  let xAgg : ℕ → E := fun t ↦ vqbOcoAggregate M hM γ (rollout t)
  let s : ℕ → E := fun t ↦ subgrad t (xAgg t)
  have hagg_eq : ∀ t < T, xAgg t = ∑ i : Fin M,
      (hedgeForecaster (telescopingPriorPMF M hM)
        (fun τ j ↦ ⟪s τ, xExpert j τ - xAgg τ⟫_ℝ) γ t i).toReal • xExpert i t := by
    intro t _
    have hw := vqbOcoRollout_weights_eq_hedgeForecaster X hM subgrad g α₀ β₀ γ c st₀ hcum₀ t
    dsimp only at hw
    change vqbOcoAggregate M hM γ (rollout t) = _
    rw [vqbOcoAggregate_def, hw]
  refine ⟨hagg_eq, fun t ht ↦ ?_⟩
  change xAgg t ∈ X
  rw [hagg_eq t ht]
  refine hX_conv.sum_mem (fun _ _ ↦ ENNReal.toReal_nonneg) ?_ (fun i _ ↦ hmem t ht.le i)
  simp only [toReal_hedgeForecaster_apply, sum_hedgeWeight_eq_one]

/-- Explicit dynamic regret bound specialized to the canonical constructive rollout
`Optimization.vqbOcoRollout` initialized with nonnegative queues `0 ≤ st₀.queue i k` and
`st₀.expert i ∈ X`. -/
theorem vqbOcoRollout_dynamicRegret_explicit_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Set E} (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    (hX_conv : Convex ℝ X) {d G α₀ β₀ γ₀ c κ : ℝ} (hd : 0 < d)
    (hdiam : ∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ d) (hG : 0 ≤ G) (hα₀ : 0 < α₀) (hβ₀ : 0 ≤ β₀)
    (hγ₀ : 0 < γ₀) (hc0 : 0 < c) (hc1 : c < 1) (hκ0 : 0 ≤ κ)
    {m T : ℕ} (hT : 1 ≤ T)
    (f : ℕ → E → ℝ) (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ)
    (hg_conv : ∀ t < T, ∀ k : Fin m, ConvexOn ℝ X (fun x ↦ g t x k))
    (hg_cont : ∀ t < T, ∀ k : Fin m, ContinuousOn (fun x ↦ g t x k) X)
    (hsub_mem : ∀ t < T, ∀ x ∈ X, subgrad t x ∈ hilbertSubdiff (f t) x)
    (hsub_bd : ∀ t < T, ∀ x ∈ X, ‖subgrad t x‖ ≤ G)
    (st₀ : VqbOcoState E m (vqbNumExperts κ T))
    (hx₀ : ∀ i, st₀.expert i ∈ X) (hq₀ : ∀ i k, 0 ≤ st₀.queue i k) (hcum₀ : st₀.cumLoss = 0)
    (y : ℕ → E) (hy_mem : ∀ t < T, y t ∈ X) (hy_feas : ∀ t < T, ∀ k : Fin m, g t (y t) k ≤ 0) :
    let M := vqbNumExperts κ T
    let hM := vqbNumExperts_pos κ T
    let γ := vqbHedgeRate γ₀ c T
    let rollout := vqbOcoRollout X hM subgrad g α₀ β₀ γ c st₀
    let xAgg := fun t ↦ vqbOcoAggregate M hM γ (rollout t)
    let P_x := pathLength y T
    ∑ t ∈ Finset.range T, (f t (xAgg t) - f t (y t)) ≤
      4 * d ^ 2 / α₀ * (T : ℝ) ^ c * (1 + P_x / d) ^ (1 - κ) +
        G ^ 2 * α₀ / (2 * (1 - c)) * (T : ℝ) ^ (1 - c) * (1 + P_x / d) ^ κ +
        γ₀ * (G * d) ^ 2 / 2 * (T : ℝ) ^ (1 - c) +
        2 / γ₀ * (T : ℝ) ^ c *
          Real.log ((Nat.floor (κ * Real.logb 2 (1 + P_x / d)) : ℝ) + 2) := by
  let M := vqbNumExperts κ T
  have hM : 0 < M := vqbNumExperts_pos κ T
  let γ := vqbHedgeRate γ₀ c T
  let rollout := vqbOcoRollout X hM subgrad g α₀ β₀ γ c st₀
  let xAgg : ℕ → E := fun t ↦ vqbOcoAggregate M hM γ (rollout t)
  obtain ⟨hmem, hmin⟩ :=
    vqbOcoRollout_expert_mem_and_isMinOn hX_comp hX_ne hM subgrad g hg_cont α₀ β₀ γ c hx₀
  obtain ⟨hagg_eq, hagg_mem⟩ :=
    vqbOcoRollout_agg_eq_and_mem hX_conv hM subgrad g α₀ β₀ γ c st₀ hcum₀ hmem
  exact vqbOco_dynamicRegret_explicit_le hX_conv hd hdiam hG hα₀ hβ₀ hγ₀ hc0 hc1 hκ0 hT f g
    (fun i t ↦ (rollout t).expert i) (fun i t ↦ (rollout (t + 1)).queue i) xAgg
    (fun t ↦ subgrad t (xAgg t)) hg_conv (fun t ht i ↦ hmem t ht i)
    (fun t _ i k ↦ vqbOcoRollout_queue_nonneg X hM subgrad g hβ₀ hq₀ (t + 1) i k)
    (fun t ht ↦ hsub_mem t ht (xAgg t) (hagg_mem t ht))
    (fun t ht ↦ hsub_bd t ht (xAgg t) (hagg_mem t ht)) hmin hagg_eq y hy_mem hy_feas

/-- Uniform-constant adaptive dynamic regret bound for the canonical rollout
`Optimization.vqbOcoRollout`. -/
theorem vqbOcoRollout_dynamicRegret_le
    {d G α₀ γ₀ c κ : ℝ} (hd : 0 < d) (hG : 0 ≤ G) (hα₀ : 0 < α₀) (hγ₀ : 0 < γ₀)
    (hc0 : 0 < c) (hc1 : c < 1) (hκ0 : 0 ≤ κ) (hκc : κ ≤ c) :
    ∃ C > 0,
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Set E},
        IsCompact X → X.Nonempty → Convex ℝ X → (∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ d) →
        ∀ {β₀ : ℝ}, 0 ≤ β₀ → ∀ {m T : ℕ}, 1 ≤ T →
        ∀ (f : ℕ → E → ℝ) (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ),
          (∀ t < T, ∀ k : Fin m, ConvexOn ℝ X (fun x ↦ g t x k)) →
          (∀ t < T, ∀ k : Fin m, ContinuousOn (fun x ↦ g t x k) X) →
          (∀ t < T, ∀ x ∈ X, subgrad t x ∈ hilbertSubdiff (f t) x) →
          (∀ t < T, ∀ x ∈ X, ‖subgrad t x‖ ≤ G) →
          ∀ (st₀ : VqbOcoState E m (vqbNumExperts κ T)),
            (∀ i, st₀.expert i ∈ X) → (∀ i k, 0 ≤ st₀.queue i k) → st₀.cumLoss = 0 →
            ∀ (y : ℕ → E), (∀ t < T, y t ∈ X) → (∀ t < T, ∀ k : Fin m, g t (y t) k ≤ 0) →
              let M := vqbNumExperts κ T
              let hM := vqbNumExperts_pos κ T
              let γ := vqbHedgeRate γ₀ c T
              let rollout := vqbOcoRollout X hM subgrad g α₀ β₀ γ c st₀
              let xAgg := fun t ↦ vqbOcoAggregate M hM γ (rollout t)
              ∑ t ∈ Finset.range T, (f t (xAgg t) - f t (y t)) ≤
                C * ((T : ℝ) ^ c * (1 + pathLength y T) ^ (1 - κ) +
                  (T : ℝ) ^ (1 - c) * (1 + pathLength y T) ^ κ) := by
  obtain ⟨C, hC_pos, hbound⟩ :=
    vqbOco_dynamicRegret_le (d := d) (G := G) (α₀ := α₀) (γ₀ := γ₀) (c := c) (κ := κ)
      hd hG hα₀ hγ₀ hc0 hc1 hκ0 hκc
  refine ⟨C, hC_pos, ?_⟩
  intro E _ _ X hX_comp hX_ne hX_conv hdiam β₀ hβ₀ m T hT f subgrad g hg_conv hg_cont
    hsub_mem hsub_bd st₀ hx₀ hq₀ hcum₀ y hy_mem hy_feas
  let M := vqbNumExperts κ T
  have hM : 0 < M := vqbNumExperts_pos κ T
  let γ := vqbHedgeRate γ₀ c T
  let rollout := vqbOcoRollout X hM subgrad g α₀ β₀ γ c st₀
  let xAgg : ℕ → E := fun t ↦ vqbOcoAggregate M hM γ (rollout t)
  obtain ⟨hmem, hmin⟩ :=
    vqbOcoRollout_expert_mem_and_isMinOn hX_comp hX_ne hM subgrad g hg_cont α₀ β₀ γ c hx₀
  obtain ⟨hagg_eq, hagg_mem⟩ :=
    vqbOcoRollout_agg_eq_and_mem hX_conv hM subgrad g α₀ β₀ γ c st₀ hcum₀ hmem
  exact hbound hX_conv hdiam hβ₀ hT f g
    (fun i t ↦ (rollout t).expert i) (fun i t ↦ (rollout (t + 1)).queue i) xAgg
    (fun t ↦ subgrad t (xAgg t)) hg_conv (fun t ht i ↦ hmem t ht i)
    (fun t _ i k ↦ vqbOcoRollout_queue_nonneg X hM subgrad g hβ₀ hq₀ (t + 1) i k)
    (fun t ht ↦ hsub_mem t ht (xAgg t) (hagg_mem t ht))
    (fun t ht ↦ hsub_bd t ht (xAgg t) (hagg_mem t ht)) hmin hagg_eq y hy_mem hy_feas

end AdaptiveDynamicRegret

/-! ### Positive and sharpness witnesses -/

section Witnesses

/-- Positive witness on `X = [-1, 1] ⊆ ℝ` (`d = 2`, `T = 2`, `α₀ = β₀ = 1`, `γ₀ = 1 / 2`,
`c = κ = 1 / 2`) verifying that `vqbOcoRollout` satisfies `vqbOcoRollout_dynamicRegret_explicit_le`
with `y t = 0` (`P_x = 0`). -/
theorem vqbOco_dynamicRegret_real_witness :
    let X : Set ℝ := Set.Icc (-1 : ℝ) 1
    let f : ℕ → ℝ → ℝ := fun _ x ↦ x
    let subgrad : ℕ → ℝ → ℝ := fun _ _ ↦ 1
    let g : ℕ → ℝ → Fin 1 → ℝ := fun _ x _ ↦ x
    let M := vqbNumExperts (1 / 2 : ℝ) 2
    let hM := vqbNumExperts_pos (1 / 2 : ℝ) 2
    let γ := vqbHedgeRate (1 / 2 : ℝ) (1 / 2 : ℝ) 2
    let st₀ : VqbOcoState ℝ 1 M := ⟨fun _ ↦ 0, 0, 0⟩
    let rollout := vqbOcoRollout X hM subgrad g 1 1 γ (1 / 2) st₀
    let xAgg := fun t ↦ vqbOcoAggregate M hM γ (rollout t)
    ∑ t ∈ Finset.range 2, (f t (xAgg t) - f t 0) ≤
      4 * (2 : ℝ) ^ 2 / 1 * (2 : ℝ) ^ (1 / 2 : ℝ) * (1 + 0 / 2) ^ (1 - 1 / 2 : ℝ) +
        (1 : ℝ) ^ 2 * 1 / (2 * (1 - 1 / 2 : ℝ)) * (2 : ℝ) ^ (1 - 1 / 2 : ℝ) *
            (1 + 0 / 2) ^ (1 / 2 : ℝ) +
          (1 / 2 : ℝ) * (1 * 2) ^ 2 / 2 * (2 : ℝ) ^ (1 - 1 / 2 : ℝ) +
          2 / (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) *
            Real.log ((Nat.floor ((1 / 2 : ℝ) * Real.logb 2 (1 + 0 / 2)) : ℝ) + 2) := by
  let X : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hdiam : ∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ (2 : ℝ) := by
    intro u hu v hv
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
  have hg_conv : ∀ t < 2, ∀ k : Fin 1, ConvexOn ℝ X (fun x : ℝ ↦ x) := fun _ _ _ ↦
    convexOn_id (convex_Icc (-1) 1)
  have hg_cont : ∀ t < 2, ∀ k : Fin 1, ContinuousOn (fun x : ℝ ↦ x) X := fun _ _ _ ↦
    continuousOn_id
  have hsub_mem : ∀ t < 2, ∀ x ∈ X, (1 : ℝ) ∈ hilbertSubdiff (fun z : ℝ ↦ z) x := by
    intro _ _ x _
    rw [mem_hilbertSubdiff_iff]
    intro y
    simp only [RCLike.inner_apply, conj_trivial, mul_one]
    linarith
  have hsub_bd : ∀ t < 2, ∀ x ∈ X, ‖(1 : ℝ)‖ ≤ (1 : ℝ) := fun _ _ _ _ ↦ by norm_num
  have hres := vqbOcoRollout_dynamicRegret_explicit_le isCompact_Icc ⟨0, by norm_num⟩
    (convex_Icc (-1) 1) (d := 2) (G := 1) (α₀ := 1) (β₀ := 1) (γ₀ := 1 / 2) (c := 1 / 2)
    (κ := 1 / 2) (by norm_num) hdiam (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (T := 2) (by norm_num)
    (fun _ x ↦ x) (fun _ _ ↦ 1) (fun _ x _ ↦ x) hg_conv hg_cont hsub_mem hsub_bd
    ⟨fun _ ↦ 0, 0, 0⟩ (fun _ ↦ ⟨by norm_num, by norm_num⟩) (fun _ _ ↦ le_rfl) rfl
    (fun _ ↦ 0) (fun _ _ ↦ ⟨by norm_num, by norm_num⟩) (fun _ _ _ ↦ le_rfl)
  simpa [pathLength_def] using hres

/-- Sharpness witness: replacing `κ` by `1 / 2` in the target expert index
`Nat.floor ((1 / 2) * Real.logb 2 (1 + P_x / d))` can exceed `vqbNumExperts κ T` when `κ < 1 / 2`
(e.g., `κ = 1 / 4`, `T = 64`, `d = 2`, `P_x = 126`, where `vqbNumExperts (1 / 4) 64 = 2` while
`Nat.floor ((1 / 2) * Real.logb 2 (1 + 126 / 2)) = 3`). -/
theorem exists_targetExpertIndex_ge_vqbNumExperts_of_half :
    let κ : ℝ := 1 / 4
    let T : ℕ := 64
    let d : ℝ := 2
    let P_x : ℝ := 126
    vqbNumExperts κ T = 2 ∧
      vqbNumExperts κ T ≤ Nat.floor ((1 / 2 : ℝ) * Real.logb 2 (1 + P_x / d)) := by
  have hlog64 : Real.logb 2 (64 : ℝ) = 6 := by
    have h64 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
    rw [h64, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  have hlog65_lt : Real.logb 2 (65 : ℝ) < 8 := by
    have h1 : Real.log (65 : ℝ) < Real.log ((2 : ℝ) ^ (8 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    have h2 : Real.log ((2 : ℝ) ^ (8 : ℕ)) = 8 * Real.log 2 := by
      rw [Real.log_pow]; norm_num
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [Real.logb, div_lt_iff₀ hlog2]
    linarith
  have hlog65_gt : 4 ≤ Real.logb 2 (65 : ℝ) := by
    have h1 : Real.log ((2 : ℝ) ^ (4 : ℕ)) ≤ Real.log (65 : ℝ) :=
      Real.log_le_log (by norm_num) (by norm_num)
    have h2 : Real.log ((2 : ℝ) ^ (4 : ℕ)) = 4 * Real.log 2 := by
      rw [Real.log_pow]; norm_num
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [Real.logb, le_div_iff₀ hlog2]
    linarith
  have hlogb_nn : 0 ≤ (1 / 4 : ℝ) * Real.logb 2 (1 + (64 : ℕ)) :=
    mul_nonneg (by norm_num) (Real.logb_nonneg one_lt_two (by norm_num))
  have hfl1 : Nat.floor ((1 / 4 : ℝ) * Real.logb 2 (1 + (64 : ℕ))) = 1 := by
    rw [Nat.floor_eq_iff hlogb_nn]
    norm_num at hlog65_gt hlog65_lt ⊢
    constructor <;> linarith
  have hfl2 : Nat.floor ((1 / 2 : ℝ) * Real.logb 2 (1 + 126 / 2)) = 3 := by
    have heq : (1 : ℝ) + 126 / 2 = 64 := by norm_num
    rw [heq, hlog64]
    norm_num
  dsimp only
  rw [vqbNumExperts_def, hfl1, hfl2]
  norm_num

/-- Sharpness witness: omitting `+ 2` inside `Real.log (Nat.floor (κ * Real.logb 2 (1 + P_x / d)))`
fails even when the floor argument is strictly positive: at `P_x = 14`, `d = 2`, `κ = 1 / 2`, and
`M = 2`, `Nat.floor ((1 / 2) * log₂(1 + 14 / 2)) = 1 > 0` while
`2 * log 1 = 0 < log 4 = log (1 / ρ₁)`. -/
theorem exists_log_inv_prior_gt_two_log_floor :
    let hM : 0 < (2 : ℕ) := by norm_num
    let P_x : ℝ := 14
    let d : ℝ := 2
    let κ : ℝ := 1 / 2
    0 < Nat.floor (κ * Real.logb 2 (1 + P_x / d)) ∧
      2 * Real.log (Nat.floor (κ * Real.logb 2 (1 + P_x / d)) : ℝ) <
        Real.log (1 / (telescopingPriorPMF 2 hM 1).toReal) := by
  dsimp only
  have hlog8 : Real.logb 2 (8 : ℝ) = 3 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  have hfl : Nat.floor ((1 / 2 : ℝ) * Real.logb 2 (1 + 14 / 2)) = 1 := by
    rw [show (1 : ℝ) + 14 / 2 = 8 by norm_num, hlog8, Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hweight : 1 / (telescopingPriorPMF 2 (by norm_num) 1).toReal = 4 := by
    rw [toReal_telescopingPriorPMF_apply, telescopingPriorWeight_def]
    norm_num
  refine ⟨by rw [hfl]; norm_num, ?_⟩
  rw [hfl, Nat.cast_one, Real.log_one, mul_zero, hweight]
  exact Real.log_pos (by norm_num)

end Witnesses

end Optimization
