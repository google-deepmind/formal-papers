/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Topology.Order.Basic

/-!
# Drift-Plus-Penalty Lyapunov Optimization

This module formalizes discrete-time virtual queues, quadratic Lyapunov drift, and the
drift-plus-penalty optimality principle for stochastic network and queueing control.

## Main Definitions

- `ProbabilityTheory.virtualQueueFrom`: Virtual queue process $Q(t)$ initialized at $Q_0$ and
  evolving by $Q(t+1) = (Q(t) + Y(t))^+$.
- `ProbabilityTheory.virtualQueue`: Virtual queue process initialized at $Q(0) = 0$.
- `ProbabilityTheory.lyapunovDrift`: One-step quadratic Lyapunov drift $Q(t+1)^2 - Q(t)^2$.
- `ProbabilityTheory.stochasticVirtualQueue`: Sample-path virtual queue process on a measure space.

## Main Results

- `ProbabilityTheory.sum_le_virtualQueueFrom_sub`: Telescoping bound
  $\sum_{t=0}^{T-1} Y(t) \le Q(T) - Q_0$.
- `ProbabilityTheory.lim_avg_nonpos_of_meanRateStable`: Mean-rate stability $Q(T)/T \to 0$ implies
  that any time-average limit of $Y(t)$ is nonpositive.
- `ProbabilityTheory.lyapunovDrift_virtualQueueFrom_le` and
  `ProbabilityTheory.half_lyapunovDrift_add_penalty_le`: Sample-path quadratic drift-plus-penalty
  upper bounds.
- `ProbabilityTheory.lim_expected_avg_nonpos_of_meanRateStable` and
  `ProbabilityTheory.expected_half_lyapunovDrift_add_penalty_le`: Expectation versions on a measure
  space.
- `ProbabilityTheory.dpp_argmin_pointwise_le` and `ProbabilityTheory.expected_dpp_argmin_le`:
  Pointwise and expected minimization of the drift-plus-penalty upper bound.
- `ProbabilityTheory.exists_meanRateStable_virtualQueue_pos` and
  `ProbabilityTheory.exists_not_meanRateStable_virtualQueue`: Examples of a positive mean-rate
  stable virtual queue and an unstable virtual queue.

## References

* Lorenzo Maggi, Alois Herzog, Azra Zejnilagic, Christophe Grangeat, *Smooth Actual EIRP Control
  for EMF Compliance with Minimum Traffic Guarantees*, arXiv:2404.06624 (2024) (source licensed
  under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open Finset Filter MeasureTheory

/-! ### Deterministic Virtual Queues -/

/-- Virtual queue process initialized at `Q₀ : ℝ` with one-step increments `Y : ℕ → ℝ`, defined
recursively by `Q 0 = Q₀` and `Q (t + 1) = (Q t + Y t)⁺`. -/
def virtualQueueFrom (Q₀ : ℝ) (Y : ℕ → ℝ) : ℕ → ℝ
  | 0 => Q₀
  | t + 1 => (virtualQueueFrom Q₀ Y t + Y t)⁺

/-- Value of `virtualQueueFrom` at time `0`. -/
@[simp]
theorem virtualQueueFrom_zero (Q₀ : ℝ) (Y : ℕ → ℝ) :
    virtualQueueFrom Q₀ Y 0 = Q₀ := by
  unfold virtualQueueFrom
  rfl

/-- One-step recursion for `virtualQueueFrom`. -/
@[simp]
theorem virtualQueueFrom_succ (Q₀ : ℝ) (Y : ℕ → ℝ) (t : ℕ) :
    virtualQueueFrom Q₀ Y (t + 1) = (virtualQueueFrom Q₀ Y t + Y t)⁺ := by
  simp only [virtualQueueFrom]

/-- Nonnegativity of `virtualQueueFrom` at any successor step `t + 1`, regardless of `Q₀`. -/
theorem virtualQueueFrom_succ_nonneg (Q₀ : ℝ) (Y : ℕ → ℝ) (t : ℕ) :
    0 ≤ virtualQueueFrom Q₀ Y (t + 1) := by
  rw [virtualQueueFrom_succ]
  exact posPart_nonneg _

/-- Nonnegativity of `virtualQueueFrom` when the initial backlog `Q₀` is nonnegative. -/
theorem virtualQueueFrom_nonneg {Q₀ : ℝ} (hQ₀ : 0 ≤ Q₀) (Y : ℕ → ℝ) (t : ℕ) :
    0 ≤ virtualQueueFrom Q₀ Y t := by
  cases t with
  | zero =>
    rw [virtualQueueFrom_zero]
    exact hQ₀
  | succ t => exact virtualQueueFrom_succ_nonneg Q₀ Y t

/-- Positivity of `virtualQueueFrom` at step `t + 1` whenever
`virtualQueueFrom Q₀ Y t + Y t > 0`. -/
theorem virtualQueueFrom_pos_succ (Q₀ : ℝ) (Y : ℕ → ℝ) (t : ℕ)
    (h : 0 < virtualQueueFrom Q₀ Y t + Y t) :
    0 < virtualQueueFrom Q₀ Y (t + 1) := by
  rw [virtualQueueFrom_succ]
  exact posPart_pos h

/-- One-step queue evolution upper-bounds the pre-truncation sum:
`Q t + Y t ≤ Q (t + 1)`. -/
theorem virtualQueueFrom_add_le_succ (Q₀ : ℝ) (Y : ℕ → ℝ) (t : ℕ) :
    virtualQueueFrom Q₀ Y t + Y t ≤ virtualQueueFrom Q₀ Y (t + 1) := by
  rw [virtualQueueFrom_succ]
  exact le_posPart _

/-- Telescoping upper bound on cumulative constraint increments in terms of the virtual queue
backlog change `Q T - Q₀`. -/
theorem sum_le_virtualQueueFrom_sub (Q₀ : ℝ) (Y : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, Y t ≤ virtualQueueFrom Q₀ Y T - Q₀ := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ]
    have hstep := virtualQueueFrom_add_le_succ Q₀ Y T
    linarith

/-- Virtual queue process initialized at zero backlog (`Q₀ = 0`). -/
def virtualQueue (Y : ℕ → ℝ) : ℕ → ℝ :=
  virtualQueueFrom 0 Y

/-- Definitional expansion of `virtualQueue` in terms of `virtualQueueFrom 0`. -/
theorem virtualQueue_def (Y : ℕ → ℝ) :
    virtualQueue Y = virtualQueueFrom 0 Y := by
  unfold virtualQueue
  rfl

/-- Value of `virtualQueue` at time `0`. -/
@[simp]
theorem virtualQueue_zero (Y : ℕ → ℝ) :
    virtualQueue Y 0 = 0 := by
  rw [virtualQueue_def, virtualQueueFrom_zero]

/-- One-step recursion for `virtualQueue`. -/
@[simp]
theorem virtualQueue_succ (Y : ℕ → ℝ) (t : ℕ) :
    virtualQueue Y (t + 1) = (virtualQueue Y t + Y t)⁺ := by
  rw [virtualQueue_def, virtualQueueFrom_succ]

/-- Nonnegativity of `virtualQueue` at all times. -/
theorem virtualQueue_nonneg (Y : ℕ → ℝ) (t : ℕ) :
    0 ≤ virtualQueue Y t := by
  rw [virtualQueue_def]
  exact virtualQueueFrom_nonneg le_rfl Y t

/-- One-step queue evolution inequality for `virtualQueue`. -/
theorem virtualQueue_add_le_succ (Y : ℕ → ℝ) (t : ℕ) :
    virtualQueue Y t + Y t ≤ virtualQueue Y (t + 1) := by
  rw [virtualQueue_def]
  exact virtualQueueFrom_add_le_succ 0 Y t

/-- Cumulative sum of increments is bounded above by the zero-initialized virtual queue. -/
theorem sum_le_virtualQueue (Y : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, Y t ≤ virtualQueue Y T := by
  simpa [virtualQueue_def] using sum_le_virtualQueueFrom_sub 0 Y T

/-- Time-average of increments over `T` slots is bounded above by `virtualQueue Y T / T`. -/
theorem avg_le_virtualQueue_div (Y : ℕ → ℝ) (T : ℕ) :
    (∑ t ∈ Finset.range T, Y t) / (T : ℝ) ≤ virtualQueue Y T / (T : ℝ) :=
  div_le_div_of_nonneg_right (sum_le_virtualQueue Y T) (Nat.cast_nonneg T)

/-- If a zero-initialized virtual queue is mean-rate stable (`Q(T) / T → 0`), then any
time-average limit `L` of the constraint process `Y` satisfies `L ≤ 0`. -/
theorem lim_avg_nonpos_of_meanRateStable {Y : ℕ → ℝ} {L : ℝ}
    (hstab : Tendsto (fun T : ℕ ↦ virtualQueue Y T / (T : ℝ)) atTop (nhds 0))
    (hlim : Tendsto (fun T : ℕ ↦ (∑ t ∈ Finset.range T, Y t) / (T : ℝ)) atTop (nhds L)) :
    L ≤ 0 :=
  le_of_tendsto_of_tendsto hlim hstab (Eventually.of_forall (avg_le_virtualQueue_div Y))

/-! ### Quadratic Lyapunov Drift and Drift-Plus-Penalty Bounds -/

/-- One-step unscaled quadratic Lyapunov drift `Q(t + 1)^2 - Q(t)^2`. -/
def lyapunovDrift (Q : ℕ → ℝ) (t : ℕ) : ℝ :=
  (Q (t + 1)) ^ 2 - (Q t) ^ 2

/-- Definitional expansion of `lyapunovDrift`. -/
theorem lyapunovDrift_def (Q : ℕ → ℝ) (t : ℕ) :
    lyapunovDrift Q t = (Q (t + 1)) ^ 2 - (Q t) ^ 2 := by
  unfold lyapunovDrift
  rfl

/-- Telescoping sum of one-step quadratic Lyapunov drifts over `T` slots. -/
theorem sum_lyapunovDrift (Q : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, lyapunovDrift Q t = (Q T) ^ 2 - (Q 0) ^ 2 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih, lyapunovDrift_def]
    ring

private lemma posPart_sq_le (x : ℝ) : (x⁺) ^ 2 ≤ x ^ 2 := by
  rcases le_total 0 x with hx | hx
  · rw [posPart_def, max_eq_left hx]
  · rw [posPart_def, max_eq_right hx, zero_pow two_ne_zero]
    exact sq_nonneg x

/-- Fundamental quadratic drift bound for a virtual queue:
`Q(t + 1)^2 - Q(t)^2 ≤ Y(t)^2 + 2 Q(t) Y(t)`. -/
theorem lyapunovDrift_virtualQueueFrom_le (Q₀ : ℝ) (Y : ℕ → ℝ) (t : ℕ) :
    lyapunovDrift (virtualQueueFrom Q₀ Y) t ≤
      (Y t) ^ 2 + 2 * virtualQueueFrom Q₀ Y t * Y t := by
  rw [lyapunovDrift_def, virtualQueueFrom_succ]
  have hsq : ((virtualQueueFrom Q₀ Y t + Y t)⁺) ^ 2 ≤
      (virtualQueueFrom Q₀ Y t + Y t) ^ 2 :=
    posPart_sq_le _
  linarith [show (virtualQueueFrom Q₀ Y t + Y t) ^ 2 - (virtualQueueFrom Q₀ Y t) ^ 2 =
    (Y t) ^ 2 + 2 * virtualQueueFrom Q₀ Y t * Y t by ring]

/-- Quadratic drift bound for the zero-initialized virtual queue `virtualQueue Y`. -/
theorem lyapunovDrift_virtualQueue_le (Y : ℕ → ℝ) (t : ℕ) :
    lyapunovDrift (virtualQueue Y) t ≤ (Y t) ^ 2 + 2 * virtualQueue Y t * Y t := by
  simpa [virtualQueue_def] using lyapunovDrift_virtualQueueFrom_le 0 Y t

/-- Half-quadratic drift-plus-penalty bound with penalty weight `V : ℝ` and penalty process `P`:
`Δ(t) / 2 + V P(t) ≤ Y(t)^2 / 2 + (Q(t) Y(t) + V P(t))`. -/
theorem half_lyapunovDrift_add_penalty_le (Q₀ : ℝ) (Y P : ℕ → ℝ) (V : ℝ) (t : ℕ) :
    lyapunovDrift (virtualQueueFrom Q₀ Y) t / 2 + V * P t ≤
      (Y t) ^ 2 / 2 + (virtualQueueFrom Q₀ Y t * Y t + V * P t) := by
  have hdrift := lyapunovDrift_virtualQueueFrom_le Q₀ Y t
  linarith

/-! ### Stochastic Expectation Formulations -/

/-- Sample-path virtual queue process on a measure space `Ω`. -/
def stochasticVirtualQueue {Ω : Type*} (Q₀ : Ω → ℝ) (Y : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  virtualQueueFrom (Q₀ ω) (fun s ↦ Y s ω) t

/-- Pointwise evaluation of `stochasticVirtualQueue`. -/
@[simp]
theorem stochasticVirtualQueue_apply {Ω : Type*} (Q₀ : Ω → ℝ) (Y : ℕ → Ω → ℝ)
    (t : ℕ) (ω : Ω) :
    stochasticVirtualQueue Q₀ Y t ω = virtualQueueFrom (Q₀ ω) (fun s ↦ Y s ω) t := by
  unfold stochasticVirtualQueue
  rfl

/-- Nonnegativity of `stochasticVirtualQueue` when `0 ≤ Q₀ ω`. -/
theorem stochasticVirtualQueue_nonneg {Ω : Type*} {Q₀ : Ω → ℝ} (hQ₀ : ∀ ω, 0 ≤ Q₀ ω)
    (Y : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    0 ≤ stochasticVirtualQueue Q₀ Y t ω := by
  rw [stochasticVirtualQueue_apply]
  exact virtualQueueFrom_nonneg (hQ₀ ω) (fun s ↦ Y s ω) t

private lemma integrable_range_sum {Ω : Type*} [MeasureSpace Ω] {Y : ℕ → Ω → ℝ} {T : ℕ}
    (hY : ∀ t ∈ Finset.range T, Integrable (Y t)) :
    Integrable (fun ω ↦ ∑ t ∈ Finset.range T, Y t ω) := by
  induction T with
  | zero => simp
  | succ T ih =>
    simp_rw [Finset.sum_range_succ]
    have hT : ∀ t ∈ Finset.range T, Integrable (Y t) :=
      fun t ht ↦ hY t (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp ht)))
    exact (ih hT).add (hY T (Finset.mem_range.mpr (Nat.lt_succ_self T)))

private lemma integral_range_sum {Ω : Type*} [MeasureSpace Ω] {Y : ℕ → Ω → ℝ} {T : ℕ}
    (hY : ∀ t ∈ Finset.range T, Integrable (Y t)) :
    ∫ ω, (∑ t ∈ Finset.range T, Y t ω) = ∑ t ∈ Finset.range T, ∫ ω, Y t ω := by
  induction T with
  | zero => simp
  | succ T ih =>
    simp_rw [Finset.sum_range_succ]
    have hT : ∀ t ∈ Finset.range T, Integrable (Y t) :=
      fun t ht ↦ hY t (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp ht)))
    rw [integral_add (integrable_range_sum hT)
      (hY T (Finset.mem_range.mpr (Nat.lt_succ_self T))), ih hT]

/-- Expected cumulative constraint sum is bounded above by the expected virtual queue backlog
change `𝔼[Q(T)] - 𝔼[Q(0)]`. -/
theorem expected_sum_le_expected_virtualQueue_sub
    {Ω : Type*} [MeasureSpace Ω] {Q₀ : Ω → ℝ} {Y : ℕ → Ω → ℝ} {T : ℕ}
    (hQ₀ : Integrable Q₀)
    (hY : ∀ t ∈ Finset.range T, Integrable (Y t))
    (hQT : Integrable (stochasticVirtualQueue Q₀ Y T)) :
    ∑ t ∈ Finset.range T, ∫ ω, Y t ω ≤
      (∫ ω, stochasticVirtualQueue Q₀ Y T ω) - ∫ ω, Q₀ ω := by
  rw [← integral_range_sum hY, ← integral_sub hQT hQ₀]
  refine integral_mono (integrable_range_sum hY) (hQT.sub hQ₀) fun ω ↦ ?_
  exact sum_le_virtualQueueFrom_sub (Q₀ ω) (fun s ↦ Y s ω) T

/-- Expected time-average of constraint increments over `T` slots is bounded above by
`𝔼[Q(T)] / T` when `Q(0) = 0`. -/
theorem expected_avg_le_expected_virtualQueue_div
    {Ω : Type*} [MeasureSpace Ω] {Y : ℕ → Ω → ℝ} {T : ℕ}
    (hY : ∀ t ∈ Finset.range T, Integrable (Y t))
    (hQT : Integrable (stochasticVirtualQueue 0 Y T)) :
    (∑ t ∈ Finset.range T, ∫ ω, Y t ω) / (T : ℝ) ≤
      (∫ ω, stochasticVirtualQueue 0 Y T ω) / (T : ℝ) := by
  have hsub := expected_sum_le_expected_virtualQueue_sub (integrable_zero Ω ℝ volume) hY hQT
  simp only [Pi.zero_apply, integral_zero, sub_zero] at hsub
  exact div_le_div_of_nonneg_right hsub (Nat.cast_nonneg T)

/-- If a zero-initialized stochastic virtual queue is mean-rate stable (`𝔼[Q(T)] / T → 0`),
then any limit `L` of the expected time-average constraint process satisfies `L ≤ 0`. -/
theorem lim_expected_avg_nonpos_of_meanRateStable
    {Ω : Type*} [MeasureSpace Ω] {Y : ℕ → Ω → ℝ} {L : ℝ}
    (hY : ∀ t, Integrable (Y t))
    (hQ : ∀ T, Integrable (stochasticVirtualQueue 0 Y T))
    (hstab : Tendsto (fun T : ℕ ↦ (∫ ω, stochasticVirtualQueue 0 Y T ω) / (T : ℝ))
      atTop (nhds 0))
    (hlim : Tendsto (fun T : ℕ ↦ (∑ t ∈ Finset.range T, ∫ ω, Y t ω) / (T : ℝ))
      atTop (nhds L)) :
    L ≤ 0 :=
  le_of_tendsto_of_tendsto hlim hstab
    (Eventually.of_forall fun T ↦ expected_avg_le_expected_virtualQueue_div
      (fun t _ ↦ hY t) (hQ T))

/-- Expected half-quadratic drift-plus-penalty bound on a measure space `Ω`. -/
theorem expected_half_lyapunovDrift_add_penalty_le
    {Ω : Type*} [MeasureSpace Ω] {Q₀ : Ω → ℝ} {Y P : ℕ → Ω → ℝ} {V : ℝ} {t : ℕ}
    (hdrift : Integrable (fun ω ↦ lyapunovDrift (fun s ↦ stochasticVirtualQueue Q₀ Y s ω) t))
    (hP : Integrable (P t))
    (hYsq : Integrable (fun ω ↦ (Y t ω) ^ 2))
    (hrhs : Integrable (fun ω ↦ stochasticVirtualQueue Q₀ Y t ω * Y t ω + V * P t ω)) :
    (∫ ω, lyapunovDrift (fun s ↦ stochasticVirtualQueue Q₀ Y s ω) t) / 2 +
        V * ∫ ω, P t ω ≤
      (∫ ω, (Y t ω) ^ 2) / 2 +
        ∫ ω, (stochasticVirtualQueue Q₀ Y t ω * Y t ω + V * P t ω) := by
  have hlhs_eq :
      (∫ ω, lyapunovDrift (fun s ↦ stochasticVirtualQueue Q₀ Y s ω) t) / 2 +
        V * ∫ ω, P t ω =
      ∫ ω, (lyapunovDrift (fun s ↦ stochasticVirtualQueue Q₀ Y s ω) t / 2 + V * P t ω) := by
    rw [integral_add (hdrift.div_const 2) (hP.const_mul V), integral_div, integral_const_mul]
  have hrhs_eq :
      (∫ ω, (Y t ω) ^ 2) / 2 +
        ∫ ω, (stochasticVirtualQueue Q₀ Y t ω * Y t ω + V * P t ω) =
      ∫ ω, ((Y t ω) ^ 2 / 2 +
        (stochasticVirtualQueue Q₀ Y t ω * Y t ω + V * P t ω)) := by
    rw [integral_add (hYsq.div_const 2) hrhs, integral_div]
  rw [hlhs_eq, hrhs_eq]
  refine integral_mono ((hdrift.div_const 2).add (hP.const_mul V))
    ((hYsq.div_const 2).add hrhs) fun ω ↦ ?_
  exact half_lyapunovDrift_add_penalty_le (Q₀ ω) (fun s ↦ Y s ω) (fun s ↦ P s ω) V t

/-- Pointwise optimality of a state-dependent drift-plus-penalty minimizer `xStar ω ∈ S ω`
against any feasible policy `x ω ∈ S ω`. -/
theorem dpp_argmin_pointwise_le
    {Ω α : Type*} {S : Ω → Set α} {Q : Ω → ℝ} {Y P : α → Ω → ℝ} {V : ℝ}
    {xStar x : Ω → α}
    (hmin : ∀ ω, ∀ a ∈ S ω,
      Q ω * Y (xStar ω) ω + V * P (xStar ω) ω ≤ Q ω * Y a ω + V * P a ω)
    (hx : ∀ ω, x ω ∈ S ω) (ω : Ω) :
    Q ω * Y (xStar ω) ω + V * P (xStar ω) ω ≤ Q ω * Y (x ω) ω + V * P (x ω) ω :=
  hmin ω (x ω) (hx ω)

/-- Expected optimality of a state-dependent drift-plus-penalty minimizer `xStar` against any
integrable feasible policy `x`. -/
theorem expected_dpp_argmin_le
    {Ω α : Type*} [MeasureSpace Ω] {S : Ω → Set α} {Q : Ω → ℝ}
    {Y P : α → Ω → ℝ} {V : ℝ} {xStar x : Ω → α}
    (hmin : ∀ ω, ∀ a ∈ S ω,
      Q ω * Y (xStar ω) ω + V * P (xStar ω) ω ≤ Q ω * Y a ω + V * P a ω)
    (hx : ∀ ω, x ω ∈ S ω)
    (hintStar : Integrable (fun ω ↦ Q ω * Y (xStar ω) ω + V * P (xStar ω) ω))
    (hint : Integrable (fun ω ↦ Q ω * Y (x ω) ω + V * P (x ω) ω)) :
    ∫ ω, (Q ω * Y (xStar ω) ω + V * P (xStar ω) ω) ≤
      ∫ ω, (Q ω * Y (x ω) ω + V * P (x ω) ω) :=
  integral_mono hintStar hint (dpp_argmin_pointwise_le hmin hx)

/-! ### Examples of Stable and Unstable Virtual Queues -/

private def alternatingIncrement (t : ℕ) : ℝ :=
  if t % 2 = 0 then 1 else -1

private lemma virtualQueue_alternating_parity (k : ℕ) :
    virtualQueue alternatingIncrement (2 * k) = 0 ∧
      virtualQueue alternatingIncrement (2 * k + 1) = 1 := by
  induction k with
  | zero =>
    constructor
    · simp
    · simp [alternatingIncrement]
  | succ k ih =>
    have h2 : virtualQueue alternatingIncrement (2 * (k + 1)) = 0 := by
      have hidx : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
      rw [hidx, virtualQueue_succ, ih.2]
      simp [alternatingIncrement]
    have h2p1 : virtualQueue alternatingIncrement (2 * (k + 1) + 1) = 1 := by
      rw [virtualQueue_succ, h2]
      simp [alternatingIncrement]
    exact ⟨h2, h2p1⟩

private lemma virtualQueue_alternating_le_one (T : ℕ) :
    virtualQueue alternatingIncrement T ≤ 1 := by
  rcases Nat.even_or_odd T with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h := (virtualQueue_alternating_parity k).1
    have h2 : k + k = 2 * k := by ring
    rw [h2, h]
    norm_num
  · rw [(virtualQueue_alternating_parity k).2]

/-- There exists a sequence `Y` whose virtual queue takes strictly positive values
(`0 < virtualQueue Y 1`) while remaining mean-rate stable (`virtualQueue Y T / T → 0`). -/
theorem exists_meanRateStable_virtualQueue_pos :
    ∃ Y : ℕ → ℝ, (0 < virtualQueue Y 1) ∧
      Tendsto (fun T : ℕ ↦ virtualQueue Y T / (T : ℝ)) atTop (nhds 0) := by
  refine ⟨alternatingIncrement, ?_, ?_⟩
  · rw [(virtualQueue_alternating_parity 0).2]
    norm_num
  · have hlower : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds 0) := tendsto_const_nhds
    have hupper : Tendsto (fun T : ℕ ↦ (1 : ℝ) / (T : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper ?_ ?_
    · intro T
      exact div_nonneg (virtualQueue_nonneg alternatingIncrement T) (Nat.cast_nonneg T)
    · intro T
      exact div_le_div_of_nonneg_right (virtualQueue_alternating_le_one T) (Nat.cast_nonneg T)

private lemma virtualQueue_const_one (T : ℕ) :
    virtualQueue (fun _ ↦ (1 : ℝ)) T = (T : ℝ) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [virtualQueue_succ, ih, Nat.cast_succ, posPart_def, max_eq_left (by positivity)]

/-- For constant unit arrival `Y _ = 1`, the virtual queue grows linearly
(`virtualQueue Y T = T`) and fails mean-rate stability (`virtualQueue Y T / T → 1`). -/
theorem exists_not_meanRateStable_virtualQueue :
    ∃ Y : ℕ → ℝ, (∀ T : ℕ, virtualQueue Y T = (T : ℝ)) ∧
      Tendsto (fun T : ℕ ↦ virtualQueue Y T / (T : ℝ)) atTop (nhds 1) ∧
      ¬ Tendsto (fun T : ℕ ↦ virtualQueue Y T / (T : ℝ)) atTop (nhds 0) := by
  have hev : ∀ᶠ T : ℕ in atTop, virtualQueue (fun _ ↦ (1 : ℝ)) T / (T : ℝ) = 1 := by
    refine (eventually_gt_atTop 0).mono fun T hT ↦ ?_
    rw [virtualQueue_const_one]
    exact div_self (Nat.cast_ne_zero.mpr hT.ne')
  have h1 : Tendsto (fun T : ℕ ↦ virtualQueue (fun _ ↦ (1 : ℝ)) T / (T : ℝ)) atTop (nhds 1) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  refine ⟨fun _ ↦ 1, virtualQueue_const_one, h1, fun h0 ↦ ?_⟩
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique h0 h1
  norm_num at h01

end ProbabilityTheory

end
