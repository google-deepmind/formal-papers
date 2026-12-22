/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.Optimization.FirstOrder.WeightedQuasiFejer

import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import Mathlib.Analysis.PSeries

/-!
# Safeguarded Anderson Acceleration and Matrix Step Bounds

Residual-safeguarded Anderson Acceleration (AA) iterations for $M$-firmly nonexpansive operators
on real inner product spaces, global convergence via weighted-metric quasi-Fejér monotonicity
(`Optimization.IsMetricQuasiFejerMonotone`), Euclidean matrix AA mixing operators via Tikhonov
regularization and thin QR factorizations, and `[Nontrivial H]` / `Fin 2` positive and sharpness
witnesses.

## Main declarations

- **Safeguarded AA iteration (`Optimization`)**: `Optimization.aaSafeguardStep`,
  `Optimization.aaSafeguardSeq`, `Optimization.aaSafeguardIter`, `Optimization.aaSafeguardCount`,
  `Optimization.aaSafeguardFallbackCount`, `Optimization.aaSafeguardResidual`,
  `Optimization.isSafeguardAA_step`, `Optimization.monotone_aaSafeguardCount`,
  `Optimization.monotone_aaSafeguardFallbackCount`,
  `Optimization.aaSafeguardCount_add_fallbackCount`,
  `Optimization.aaSafeguardIter_eq_proj_of_one_le`, `Optimization.aaSafeguardIter_eq_proj`.
- **General convergence theory (`Optimization`)**:
  `Optimization.tendsto_sub_self_zero_of_isMetricFirmlyNonexpansive`,
  `Optimization.infinite_aaSteps_of_aaSafeguardSeq_of_ne`,
  `Optimization.infinite_aaSteps_of_aaSafeguardSeq`,
  `Optimization.metricNorm_aaSafeguardIter_sub_le`,
  `Optimization.isMetricQuasiFejerMonotone_aaSafeguardIter`,
  `Optimization.summable_fallback_metricNorm_sq_aaSafeguardIter`,
  `Optimization.tendsto_norm_aaSafeguardResidual_zero`,
  `Optimization.exists_mem_fixedPoints_tendsto_aaSafeguardIter`.
- **Euclidean matrix AA operators & spectral norm bounds (`Optimization`)**:
  `Optimization.tikhonovAAOperator`, `Optimization.l2_opNorm_tikhonovAAOperator_le`,
  `Optimization.l2_opNorm_le_sqrt_mul_of_col_norm_le`,
  `Optimization.l2_opNorm_tikhonovAAOperator_le_of_col_norm_le`,
  `Optimization.qrAAOperator`, `Optimization.l2_opNorm_qrAAOperator_le`.
- **Nontrivial positive & sharpness witnesses (`Optimization`)**:
  `Optimization.exists_tendsto_aaSafeguardIter_half_smul_witness`,
  `Optimization.exists_finite_aaSteps_without_proj_of_fixed_init`,
  `Optimization.tikhonovAAOperator_fin_two_witness`,
  `Optimization.exists_tikhonovAAOperator_zero_damping_unbounded_fin_two`,
  `Optimization.exists_tikhonovAAOperator_unfiltered_unbounded_fin_two`.

## References

* Yingxin Zhou, Stefano Cipolla, Phan Tu Vuong, *Anderson Accelerated Primal-Dual Hybrid
  Gradient for solving LP*, arXiv:2508.08062 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Finset MonotoneOperator Set Topology
open scoped InnerProductSpace Matrix

namespace Optimization

/-! ### 1. Safeguarded Anderson Acceleration Iteration -/

section SafeguardIter

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Single step of the residual-safeguarded Anderson Acceleration state machine updating
`(u_k, i_k, j_k)` at step index `k`: baseline step `(T u, i, j)` at `k = 0`, and for `k ≥ 1`,
`(P (u - H_op k (T u - u)), i + 1, j)` when `‖T u - u‖ ≤ D * ‖T u₀ - u₀‖ * (i + 1) ^ (-(1 + ε))`
and fallback `(T u, i, j + 1)` otherwise. -/
noncomputable def aaSafeguardStep (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ)
    (u₀ : H) (k : ℕ) (state : H × ℕ × ℕ) : H × ℕ × ℕ :=
  if k = 0 then (T state.1, state.2.1, state.2.2)
  else
    let g := T state.1 - state.1
    let g₀ := T u₀ - u₀
    if ‖g‖ ≤ D * ‖g₀‖ * ((state.2.1 : ℝ) + 1) ^ (-(1 + ε)) then
      (P (state.1 - H_op k g), state.2.1 + 1, state.2.2)
    else
      (T state.1, state.2.1, state.2.2 + 1)

lemma aaSafeguardStep_def (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ)
    (u₀ : H) (k : ℕ) (state : H × ℕ × ℕ) :
    aaSafeguardStep T P H_op D ε u₀ k state =
      if k = 0 then (T state.1, state.2.1, state.2.2)
      else if ‖T state.1 - state.1‖ ≤
          D * ‖T u₀ - u₀‖ * ((state.2.1 : ℝ) + 1) ^ (-(1 + ε)) then
        (P (state.1 - H_op k (T state.1 - state.1)), state.2.1 + 1, state.2.2)
      else (T state.1, state.2.1, state.2.2 + 1) := rfl

@[simp, grind =]
lemma aaSafeguardStep_zero (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ)
    (u₀ : H) (state : H × ℕ × ℕ) :
    aaSafeguardStep T P H_op D ε u₀ 0 state = (T state.1, state.2.1, state.2.2) := rfl

lemma aaSafeguardStep_succ (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ)
    (u₀ : H) (k : ℕ) (state : H × ℕ × ℕ) :
    aaSafeguardStep T P H_op D ε u₀ (k + 1) state =
      if ‖T state.1 - state.1‖ ≤
          D * ‖T u₀ - u₀‖ * ((state.2.1 : ℝ) + 1) ^ (-(1 + ε)) then
        (P (state.1 - H_op (k + 1) (T state.1 - state.1)), state.2.1 + 1, state.2.2)
      else
        (T state.1, state.2.1, state.2.2 + 1) := by
  rw [aaSafeguardStep_def, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k)]

/-- Full state sequence `(u_k, i_k, j_k)` generated by residual-safeguarded Anderson Acceleration,
initialized at `(u₀, 0, 0)` with baseline step `(u_1, i_1, j_1) = (T u₀, 0, 0)`. -/
noncomputable def aaSafeguardSeq (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ)
    (u₀ : H) : ℕ → H × ℕ × ℕ
  | 0 => (u₀, 0, 0)
  | k + 1 => aaSafeguardStep T P H_op D ε u₀ k (aaSafeguardSeq T P H_op D ε u₀ k)

lemma aaSafeguardSeq_def (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ) (u₀ : H) :
    ∀ k : ℕ, aaSafeguardSeq T P H_op D ε u₀ k =
      match k with
      | 0 => (u₀, 0, 0)
      | m + 1 => aaSafeguardStep T P H_op D ε u₀ m (aaSafeguardSeq T P H_op D ε u₀ m)
  | 0 => rfl
  | _ + 1 => rfl

@[simp, grind =] lemma aaSafeguardSeq_zero (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ)
    (u₀ : H) : aaSafeguardSeq T P H_op D ε u₀ 0 = (u₀, 0, 0) := rfl

@[simp, grind =] lemma aaSafeguardSeq_one (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ)
    (u₀ : H) : aaSafeguardSeq T P H_op D ε u₀ 1 = (T u₀, 0, 0) := rfl

lemma aaSafeguardSeq_succ (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ) (u₀ : H) (k : ℕ) :
    aaSafeguardSeq T P H_op D ε u₀ (k + 1) =
      aaSafeguardStep T P H_op D ε u₀ k (aaSafeguardSeq T P H_op D ε u₀ k) := rfl

/-- Iterate sequence `u_k` of the safeguarded Anderson Acceleration algorithm. -/
noncomputable def aaSafeguardIter (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ)
    (u₀ : H) (k : ℕ) : H :=
  (aaSafeguardSeq T P H_op D ε u₀ k).1

lemma aaSafeguardIter_def (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ) (u₀ : H) (k : ℕ) :
    aaSafeguardIter T P H_op D ε u₀ k = (aaSafeguardSeq T P H_op D ε u₀ k).1 := rfl

@[simp, grind =] lemma aaSafeguardIter_zero (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ)
    (u₀ : H) : aaSafeguardIter T P H_op D ε u₀ 0 = u₀ := rfl

@[simp, grind =] lemma aaSafeguardIter_one (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ)
    (u₀ : H) : aaSafeguardIter T P H_op D ε u₀ 1 = T u₀ := rfl

@[simp, grind =] lemma aaSafeguardIter_succ (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ)
    (u₀ : H) (k : ℕ) :
    aaSafeguardIter T P H_op D ε u₀ (k + 1) =
      (aaSafeguardStep T P H_op D ε u₀ k (aaSafeguardSeq T P H_op D ε u₀ k)).1 := rfl

/-- Accepted Anderson Acceleration step counter `i_k`. -/
noncomputable def aaSafeguardCount (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ)
    (u₀ : H) (k : ℕ) : ℕ :=
  (aaSafeguardSeq T P H_op D ε u₀ k).2.1

lemma aaSafeguardCount_def (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ) (u₀ : H) (k : ℕ) :
    aaSafeguardCount T P H_op D ε u₀ k = (aaSafeguardSeq T P H_op D ε u₀ k).2.1 := rfl

@[simp, grind =] lemma aaSafeguardCount_zero (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ)
    (u₀ : H) : aaSafeguardCount T P H_op D ε u₀ 0 = 0 := rfl

@[simp, grind =] lemma aaSafeguardCount_one (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ)
    (u₀ : H) : aaSafeguardCount T P H_op D ε u₀ 1 = 0 := rfl

@[simp, grind =] lemma aaSafeguardCount_succ (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ)
    (u₀ : H) (k : ℕ) :
    aaSafeguardCount T P H_op D ε u₀ (k + 1) =
      (aaSafeguardStep T P H_op D ε u₀ k (aaSafeguardSeq T P H_op D ε u₀ k)).2.1 := rfl

/-- Fallback fixed-point step counter `j_k`. -/
noncomputable def aaSafeguardFallbackCount (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ)
    (u₀ : H) (k : ℕ) : ℕ :=
  (aaSafeguardSeq T P H_op D ε u₀ k).2.2

lemma aaSafeguardFallbackCount_def (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ) (u₀ : H)
    (k : ℕ) :
    aaSafeguardFallbackCount T P H_op D ε u₀ k = (aaSafeguardSeq T P H_op D ε u₀ k).2.2 := rfl

@[simp, grind =] lemma aaSafeguardFallbackCount_zero (T P : H → H) (H_op : ℕ → H →L[ℝ] H)
    (D ε : ℝ) (u₀ : H) : aaSafeguardFallbackCount T P H_op D ε u₀ 0 = 0 := rfl

@[simp, grind =] lemma aaSafeguardFallbackCount_one (T P : H → H) (H_op : ℕ → H →L[ℝ] H)
    (D ε : ℝ) (u₀ : H) : aaSafeguardFallbackCount T P H_op D ε u₀ 1 = 0 := rfl

@[simp, grind =] lemma aaSafeguardFallbackCount_succ (T P : H → H) (H_op : ℕ → H →L[ℝ] H)
    (D ε : ℝ) (u₀ : H) (k : ℕ) :
    aaSafeguardFallbackCount T P H_op D ε u₀ (k + 1) =
      (aaSafeguardStep T P H_op D ε u₀ k (aaSafeguardSeq T P H_op D ε u₀ k)).2.2 := rfl

/-- Fixed-point residual `g_k = T u_k - u_k` along the safeguarded AA trajectory. -/
noncomputable def aaSafeguardResidual (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ)
    (u₀ : H) (k : ℕ) : H :=
  T (aaSafeguardIter T P H_op D ε u₀ k) - aaSafeguardIter T P H_op D ε u₀ k

lemma aaSafeguardResidual_def (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ) (u₀ : H)
    (k : ℕ) :
    aaSafeguardResidual T P H_op D ε u₀ k =
      T (aaSafeguardIter T P H_op D ε u₀ k) - aaSafeguardIter T P H_op D ε u₀ k := rfl

@[simp, grind =] lemma aaSafeguardResidual_zero (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ)
    (u₀ : H) : aaSafeguardResidual T P H_op D ε u₀ 0 = T u₀ - u₀ := rfl

@[simp, grind =] lemma aaSafeguardResidual_one (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ)
    (u₀ : H) : aaSafeguardResidual T P H_op D ε u₀ 1 = T (T u₀) - T u₀ := rfl

@[simp, grind =] lemma aaSafeguardResidual_succ (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ)
    (u₀ : H) (k : ℕ) :
    aaSafeguardResidual T P H_op D ε u₀ (k + 1) =
      T ((aaSafeguardStep T P H_op D ε u₀ k (aaSafeguardSeq T P H_op D ε u₀ k)).1) -
        (aaSafeguardStep T P H_op D ε u₀ k (aaSafeguardSeq T P H_op D ε u₀ k)).1 := rfl

/-- Explicit branch expansion of `aaSafeguardIter ... (k + 1)` for `1 ≤ k`. -/
lemma aaSafeguardIter_succ_of_one_le (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ)
    (u₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    aaSafeguardIter T P H_op D ε u₀ (k + 1) =
      if ‖T (aaSafeguardIter T P H_op D ε u₀ k) - aaSafeguardIter T P H_op D ε u₀ k‖ ≤
          D * ‖T u₀ - u₀‖ * ((aaSafeguardCount T P H_op D ε u₀ k : ℝ) + 1) ^ (-(1 + ε)) then
        P (aaSafeguardIter T P H_op D ε u₀ k -
          H_op k (T (aaSafeguardIter T P H_op D ε u₀ k) - aaSafeguardIter T P H_op D ε u₀ k))
      else
        T (aaSafeguardIter T P H_op D ε u₀ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [aaSafeguardIter_succ, aaSafeguardStep_succ]
  dsimp only [aaSafeguardIter, aaSafeguardCount]
  split_ifs with h
  · exact (ite_eq_left_iff.mpr fun nh ↦ absurd h nh).symm
  · exact (ite_eq_right_iff.mpr fun yh ↦ absurd yh h).symm

/-- Explicit branch expansion of `aaSafeguardCount ... (k + 1)` for `1 ≤ k`. -/
lemma aaSafeguardCount_succ_of_one_le (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ)
    (u₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    aaSafeguardCount T P H_op D ε u₀ (k + 1) =
      if ‖T (aaSafeguardIter T P H_op D ε u₀ k) - aaSafeguardIter T P H_op D ε u₀ k‖ ≤
          D * ‖T u₀ - u₀‖ * ((aaSafeguardCount T P H_op D ε u₀ k : ℝ) + 1) ^ (-(1 + ε)) then
        aaSafeguardCount T P H_op D ε u₀ k + 1
      else
        aaSafeguardCount T P H_op D ε u₀ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [aaSafeguardCount_succ, aaSafeguardStep_succ]
  dsimp only [aaSafeguardIter, aaSafeguardCount]
  split_ifs with h
  · exact (ite_eq_left_iff.mpr fun nh ↦ absurd h nh).symm
  · exact (ite_eq_right_iff.mpr fun yh ↦ absurd yh h).symm

/-- Explicit branch expansion of `aaSafeguardFallbackCount ... (k + 1)` for `1 ≤ k`. -/
lemma aaSafeguardFallbackCount_succ_of_one_le (T P : H → H) (H_op : ℕ → H →L[ℝ] H)
    (D ε : ℝ) (u₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    aaSafeguardFallbackCount T P H_op D ε u₀ (k + 1) =
      if ‖T (aaSafeguardIter T P H_op D ε u₀ k) - aaSafeguardIter T P H_op D ε u₀ k‖ ≤
          D * ‖T u₀ - u₀‖ * ((aaSafeguardCount T P H_op D ε u₀ k : ℝ) + 1) ^ (-(1 + ε)) then
        aaSafeguardFallbackCount T P H_op D ε u₀ k
      else
        aaSafeguardFallbackCount T P H_op D ε u₀ k + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [aaSafeguardFallbackCount_succ, aaSafeguardStep_succ]
  dsimp only [aaSafeguardIter, aaSafeguardCount, aaSafeguardFallbackCount]
  split_ifs with h
  · exact (ite_eq_left_iff.mpr fun nh ↦ absurd h nh).symm
  · exact (ite_eq_right_iff.mpr fun yh ↦ absurd yh h).symm

/-- Exact characterization of when the AA step counter increments:
`i_{k + 1} = i_k + 1` if and only if `1 ≤ k` and the residual safeguard condition holds at `k`. -/
theorem isSafeguardAA_step (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ) (u₀ : H) (k : ℕ) :
    aaSafeguardCount T P H_op D ε u₀ (k + 1) = aaSafeguardCount T P H_op D ε u₀ k + 1 ↔
      1 ≤ k ∧ ‖T (aaSafeguardIter T P H_op D ε u₀ k) - aaSafeguardIter T P H_op D ε u₀ k‖ ≤
        D * ‖T u₀ - u₀‖ * ((aaSafeguardCount T P H_op D ε u₀ k : ℝ) + 1) ^ (-(1 + ε)) := by
  cases k with
  | zero => simp [aaSafeguardStep_def]
  | succ m =>
    have hk : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    rw [aaSafeguardCount_succ_of_one_le T P H_op D ε u₀ hk]
    split_ifs with h
    · exact iff_of_true rfl ⟨hk, h⟩
    · exact ⟨fun h0 ↦ by omega, fun hbad ↦ absurd hbad.2 h⟩

/-- The accepted Anderson Acceleration step counter `k ↦ i_k` is monotone on `ℕ`. -/
theorem monotone_aaSafeguardCount (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ)
    (u₀ : H) : Monotone (aaSafeguardCount T P H_op D ε u₀) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  cases k with
  | zero => simp [aaSafeguardStep_def]
  | succ m =>
    rw [aaSafeguardCount_succ_of_one_le T P H_op D ε u₀ (by omega : 1 ≤ m + 1)]
    split_ifs <;> omega

/-- The fallback fixed-point step counter `k ↦ j_k` is monotone on `ℕ`. -/
theorem monotone_aaSafeguardFallbackCount (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ)
    (u₀ : H) : Monotone (aaSafeguardFallbackCount T P H_op D ε u₀) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  cases k with
  | zero => simp [aaSafeguardStep_def]
  | succ m =>
    rw [aaSafeguardFallbackCount_succ_of_one_le T P H_op D ε u₀ (by omega : 1 ≤ m + 1)]
    split_ifs <;> omega

/-- Counter conservation law: for all `k ≥ 1`, `i_k + j_k = k - 1`. -/
theorem aaSafeguardCount_add_fallbackCount (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ)
    (u₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    aaSafeguardCount T P H_op D ε u₀ k + aaSafeguardFallbackCount T P H_op D ε u₀ k =
      k - 1 := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [aaSafeguardCount_succ_of_one_le T P H_op D ε u₀ hm,
      aaSafeguardFallbackCount_succ_of_one_le T P H_op D ε u₀ hm]
    split_ifs <;> omega

/-- Strictly increasing AA-counter property across accepted AA steps: if `k₁ < k₂` and `k₁`
triggers an AA step, then `i_{k₁} < i_{k₂}`. -/
theorem aaSafeguardCount_lt_of_isSafeguardAA (T P : H → H) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ)
    (u₀ : H) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁)
    (haa : ‖T (aaSafeguardIter T P H_op D ε u₀ k₁) - aaSafeguardIter T P H_op D ε u₀ k₁‖ ≤
      D * ‖T u₀ - u₀‖ * ((aaSafeguardCount T P H_op D ε u₀ k₁ : ℝ) + 1) ^ (-(1 + ε)))
    (hlt : k₁ < k₂) :
    aaSafeguardCount T P H_op D ε u₀ k₁ < aaSafeguardCount T P H_op D ε u₀ k₂ := by
  have hsucc : aaSafeguardCount T P H_op D ε u₀ (k₁ + 1) =
      aaSafeguardCount T P H_op D ε u₀ k₁ + 1 :=
    (isSafeguardAA_step T P H_op D ε u₀ k₁).mpr ⟨hk₁, haa⟩
  have hle := monotone_aaSafeguardCount T P H_op D ε u₀ hlt
  rw [Nat.succ_eq_add_one] at hle
  omega

/-- Range invariance for `k ≥ 1`: if `P (T v) = T v` and `P (P v) = P v` for all `v`, then
every iterate `u_k` with `k ≥ 1` is fixed by `P`. -/
theorem aaSafeguardIter_eq_proj_of_one_le {T P : H → H} (hPT : ∀ v : H, P (T v) = T v)
    (hPP : ∀ v : H, P (P v) = P v) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ) (u₀ : H)
    {k : ℕ} (hk : 1 ≤ k) :
    P (aaSafeguardIter T P H_op D ε u₀ k) = aaSafeguardIter T P H_op D ε u₀ k := by
  induction k, hk using Nat.le_induction with
  | base => exact hPT u₀
  | succ m hm _ =>
    rw [aaSafeguardIter_succ_of_one_le T P H_op D ε u₀ hm]
    split_ifs
    · exact hPP _
    · exact hPT _

/-- Full range invariance for all `k : ℕ` when additionally `P u₀ = u₀`. -/
theorem aaSafeguardIter_eq_proj {T P : H → H} (hPT : ∀ v : H, P (T v) = T v)
    (hPP : ∀ v : H, P (P v) = P v) (H_op : ℕ → H →L[ℝ] H) (D ε : ℝ) {u₀ : H}
    (hu₀ : P u₀ = u₀) (k : ℕ) :
    P (aaSafeguardIter T P H_op D ε u₀ k) = aaSafeguardIter T P H_op D ε u₀ k := by
  cases k with
  | zero => exact hu₀
  | succ m => exact aaSafeguardIter_eq_proj_of_one_le hPT hPP H_op D ε u₀ (Nat.succ_pos m)

end SafeguardIter

/-! ### 2. General Convergence Theory for Safeguarded Anderson Acceleration -/

section Convergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For an $M$-firmly nonexpansive operator $T$ with nonempty fixed-point set, Picard iteration
`u_{k + 1} = T u_k` has square-summable weighted residuals `‖T u_k - u_k‖_M^2` and residuals
converging in norm to `0` (without requiring completeness of `H`). -/
theorem tendsto_sub_self_zero_of_isMetricFirmlyNonexpansive
    {M : H →L[ℝ] H} {lMin lMax : ℝ} (hM : IsMetricOperator M lMin lMax)
    {T : H → H} (hT : IsMetricFirmlyNonexpansive M T)
    (hFix : (Function.fixedPoints T).Nonempty)
    {u : ℕ → H} (hu : ∀ k : ℕ, u (k + 1) = T (u k)) :
    Summable (fun k : ℕ ↦ metricNorm M (T (u k) - u k) ^ 2) ∧
      Tendsto (fun k : ℕ ↦ ‖T (u k) - u k‖) atTop (𝓝 0) := by
  obtain ⟨z, hz⟩ := hFix
  have hrec : ∀ k : ℕ,
      metricNorm M (u (k + 1) - z) ^ 2 ≤
        metricNorm M (u k - z) ^ 2 - metricNorm M (T (u k) - u k) ^ 2 + 0 := fun k ↦ by
    have hfirm := (isMetricFirmlyNonexpansive_iff_add_sq_le hM).mp hT (u k) z
    rw [Function.mem_fixedPoints_iff.mp hz, sub_self, sub_zero] at hfirm
    nth_rw 1 [← hu k] at hfirm
    rw [show u k - T (u k) = -(T (u k) - u k) by abel, metricNorm_neg] at hfirm
    linarith
  have hq := quasi_fejer_additive (u := fun k ↦ metricNorm M (u k - z) ^ 2)
    (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) (fun _ ↦ le_rfl) hrec summable_zero
  refine ⟨hq.1, ?_⟩
  have hm : Tendsto (fun k : ℕ ↦ metricNorm M (T (u k) - u k)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using
      ((Real.continuous_sqrt.tendsto 0).comp hq.2.1).congr fun k ↦
        Real.sqrt_sq (metricNorm_nonneg M _)
  refine squeeze_zero (g := fun k : ℕ ↦ metricNorm M (T (u k) - u k) / Real.sqrt lMin)
    (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
  · exact (le_div_iff₀' (Real.sqrt_pos.mpr hM.pos_lower)).mpr
      (sqrt_lower_mul_norm_le_metricNorm hM (T (u k) - u k))
  · simpa only [zero_div] using hm.div_const (Real.sqrt lMin)

/-- When `T u₀ - u₀ ≠ 0` and `0 < D`, safeguarded Anderson Acceleration performs infinitely many
AA steps (without needing any assumption on `P`). -/
theorem infinite_aaSteps_of_aaSafeguardSeq_of_ne
    {M : H →L[ℝ] H} {lMin lMax : ℝ} (hM : IsMetricOperator M lMin lMax)
    {T P : H → H} (hT : IsMetricFirmlyNonexpansive M T)
    (hFix : (Function.fixedPoints T).Nonempty)
    (H_op : ℕ → H →L[ℝ] H) {D : ℝ} (hD : 0 < D) (ε : ℝ) {u₀ : H}
    (hg₀ : T u₀ - u₀ ≠ 0) :
    {k : ℕ | 1 ≤ k ∧
      ‖T (aaSafeguardIter T P H_op D ε u₀ k) - aaSafeguardIter T P H_op D ε u₀ k‖ ≤
        D * ‖T u₀ - u₀‖ *
          ((aaSafeguardCount T P H_op D ε u₀ k : ℝ) + 1) ^ (-(1 + ε))}.Infinite := by
  let u := aaSafeguardIter T P H_op D ε u₀
  let i := aaSafeguardCount T P H_op D ε u₀
  let S : Set ℕ := {k : ℕ | 1 ≤ k ∧
    ‖T (u k) - u k‖ ≤ D * ‖T u₀ - u₀‖ * ((i k : ℝ) + 1) ^ (-(1 + ε))}
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨N₀, hN₀⟩ := hfin.bddAbove
  set N : ℕ := N₀ + 1
  have hN_ge : 1 ≤ N := Nat.le_add_left 1 N₀
  have hnotS : ∀ k : ℕ, N ≤ k → k ∉ S := fun k hk hmem ↦ by
    have hle := hN₀ hmem
    omega
  have htail_u : ∀ m : ℕ, u (N + m + 1) = T (u (N + m)) := fun m ↦ by
    have hge : 1 ≤ N + m := le_trans hN_ge (Nat.le_add_right N m)
    have hfail : ¬ ‖T (u (N + m)) - u (N + m)‖ ≤
        D * ‖T u₀ - u₀‖ * ((i (N + m) : ℝ) + 1) ^ (-(1 + ε)) := fun h ↦
      hnotS (N + m) (Nat.le_add_right N m) ⟨hge, h⟩
    change aaSafeguardIter T P H_op D ε u₀ (N + m + 1) = _
    rw [aaSafeguardIter_succ_of_one_le T P H_op D ε u₀ hge,
      ite_eq_right_iff.mpr fun h ↦ absurd h hfail]
  have htail_i : ∀ m : ℕ, i (N + m) = i N := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      have hge : 1 ≤ N + m := le_trans hN_ge (Nat.le_add_right N m)
      have hfail : ¬ ‖T (u (N + m)) - u (N + m)‖ ≤
          D * ‖T u₀ - u₀‖ * ((i (N + m) : ℝ) + 1) ^ (-(1 + ε)) := fun h ↦
        hnotS (N + m) (Nat.le_add_right N m) ⟨hge, h⟩
      change aaSafeguardCount T P H_op D ε u₀ (N + m + 1) = _
      rw [aaSafeguardCount_succ_of_one_le T P H_op D ε u₀ hge,
        ite_eq_right_iff.mpr fun h ↦ absurd h hfail]
      exact ih
  have hlim : Tendsto (fun m : ℕ ↦ ‖T (u (N + m)) - u (N + m)‖) atTop (𝓝 0) :=
    (tendsto_sub_self_zero_of_isMetricFirmlyNonexpansive hM hT hFix
      (u := fun m ↦ u (N + m)) htail_u).2
  set c : ℝ := D * ‖T u₀ - u₀‖ * ((i N : ℝ) + 1) ^ (-(1 + ε))
  have hc : 0 < c :=
    mul_pos (mul_pos hD (norm_pos_iff.mpr hg₀)) (Real.rpow_pos_of_pos (by positivity) _)
  obtain ⟨m, hm⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 c hc)
  have hm_le : ‖T (u (N + m)) - u (N + m)‖ ≤
      D * ‖T u₀ - u₀‖ * ((i (N + m) : ℝ) + 1) ^ (-(1 + ε)) := by
    rw [htail_i m]
    exact (hm m le_rfl).le
  exact hnotS (N + m) (Nat.le_add_right N m) ⟨le_trans hN_ge (Nat.le_add_right N m), hm_le⟩

/-- Under `hM : IsMetricOperator M lMin lMax`, `hT : IsMetricFirmlyNonexpansive M T`, nonempty
fixed-point set, `∀ v, P (T v) = T v`, and `0 < D`, safeguarded Anderson Acceleration executes
infinitely many AA steps (both when `T u₀ - u₀ = 0` and when `T u₀ - u₀ ≠ 0`). -/
theorem infinite_aaSteps_of_aaSafeguardSeq
    {M : H →L[ℝ] H} {lMin lMax : ℝ} (hM : IsMetricOperator M lMin lMax)
    {T P : H → H} (hT : IsMetricFirmlyNonexpansive M T)
    (hFix : (Function.fixedPoints T).Nonempty) (hPT : ∀ v : H, P (T v) = T v)
    (H_op : ℕ → H →L[ℝ] H) {D : ℝ} (hD : 0 < D) (ε : ℝ) (u₀ : H) :
    {k : ℕ | 1 ≤ k ∧
      ‖T (aaSafeguardIter T P H_op D ε u₀ k) - aaSafeguardIter T P H_op D ε u₀ k‖ ≤
        D * ‖T u₀ - u₀‖ *
          ((aaSafeguardCount T P H_op D ε u₀ k : ℝ) + 1) ^ (-(1 + ε))}.Infinite := by
  by_cases hg₀ : T u₀ - u₀ = 0
  · have hu₀_fix : T u₀ = u₀ := sub_eq_zero.mp hg₀
    have hu_const : ∀ k : ℕ, 1 ≤ k → aaSafeguardIter T P H_op D ε u₀ k = u₀ := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact hu₀_fix
      | succ m hm ih =>
        rw [aaSafeguardIter_succ_of_one_le T P H_op D ε u₀ hm, ih]
        have hzero : ‖T u₀ - u₀‖ ≤ D * ‖T u₀ - u₀‖ *
            ((aaSafeguardCount T P H_op D ε u₀ m : ℝ) + 1) ^ (-(1 + ε)) := by
          simp [hu₀_fix]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hzero h, hu₀_fix, sub_self, map_zero, sub_zero,
          ← hu₀_fix, hPT u₀, hu₀_fix]
    refine (Set.Ici_infinite (1 : ℕ)).mono fun k hk ↦ ⟨hk, ?_⟩
    rw [hu_const k hk, hu₀_fix, sub_self, norm_zero, mul_zero, zero_mul]
  · exact infinite_aaSteps_of_aaSafeguardSeq_of_ne hM hT hFix H_op hD ε hg₀

private lemma summable_rpow_neg_one_add {ε : ℝ} (hε : 0 < ε) :
    Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-(1 + ε))) := by
  have hs : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(1 + ε))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hs

private lemma aaSafeguard_step_perturbation_data
    {M : H →L[ℝ] H} {lMin lMax : ℝ} (hM : IsMetricOperator M lMin lMax)
    {T P : H → H} (hT : IsMetricFirmlyNonexpansive M T) (hP : LipschitzWith 1 P)
    (hPT : ∀ v : H, P (T v) = T v) (hPP : ∀ v : H, P (P v) = P v)
    (H_op : ℕ → H →L[ℝ] H) (D : ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hH : ∀ k : ℕ, ‖H_op k‖ ≤ B) (u₀ : H) :
    ∃ δ : ℕ → ℝ, (∀ k : ℕ, 0 ≤ δ k) ∧ Summable δ ∧
      (∀ k : ℕ, ∑ j ∈ Finset.range k, δ j ≤
        B * Real.sqrt lMax * max 0 D * ‖T u₀ - u₀‖ *
          ∑' m : ℕ, ((m : ℝ) + 1) ^ (-(1 + ε))) ∧
      (∀ z ∈ Function.fixedPoints T, ∀ k : ℕ,
        metricNorm M (aaSafeguardIter T P H_op D ε u₀ (k + 1) - z) ≤
          metricNorm M (aaSafeguardIter T P H_op D ε u₀ k - z) + δ k) ∧
      (∀ z ∈ Function.fixedPoints T, ∀ k : ℕ, 1 ≤ k →
        ¬ ‖T (aaSafeguardIter T P H_op D ε u₀ k) - aaSafeguardIter T P H_op D ε u₀ k‖ ≤
            D * ‖T u₀ - u₀‖ * ((aaSafeguardCount T P H_op D ε u₀ k : ℝ) + 1) ^ (-(1 + ε)) →
        metricNorm M (aaSafeguardIter T P H_op D ε u₀ (k + 1) - z) ^ 2 +
            metricNorm M (T (aaSafeguardIter T P H_op D ε u₀ k) -
              aaSafeguardIter T P H_op D ε u₀ k) ^ 2 ≤
          metricNorm M (aaSafeguardIter T P H_op D ε u₀ k - z) ^ 2) := by
  let u := aaSafeguardIter T P H_op D ε u₀
  let i := aaSafeguardCount T P H_op D ε u₀
  let f : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1) ^ (-(1 + ε))
  have hf_nn : ∀ m : ℕ, 0 ≤ f m := fun m ↦ Real.rpow_nonneg (by positivity) _
  have hf_sum : Summable f := summable_rpow_neg_one_add hε
  have hB_nn : 0 ≤ B := (norm_nonneg (H_op 0)).trans (hH 0)
  let C : ℝ := B * Real.sqrt lMax * max 0 D * ‖T u₀ - u₀‖
  have hC_nn : 0 ≤ C :=
    mul_nonneg (mul_nonneg (mul_nonneg hB_nn (Real.sqrt_nonneg lMax)) (le_max_left 0 D))
      (norm_nonneg _)
  let cond : ℕ → Prop := fun k ↦
    1 ≤ k ∧ ‖T (u k) - u k‖ ≤ D * ‖T u₀ - u₀‖ * ((i k : ℝ) + 1) ^ (-(1 + ε))
  let δ : ℕ → ℝ := fun k ↦ if cond k then C * f (i k) else 0
  have hδ_nn : ∀ k : ℕ, 0 ≤ δ k := fun k ↦ by
    dsimp only [δ]; split_ifs
    · exact mul_nonneg hC_nn (hf_nn (i k))
    · exact le_rfl
  have hinj : Set.InjOn i {k : ℕ | cond k} := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact absurd heq (aaSafeguardCount_lt_of_isSafeguardAA T P H_op D ε u₀ hk₁.1 hk₁.2 hlt).ne
    · rfl
    · exact absurd heq.symm
        (aaSafeguardCount_lt_of_isSafeguardAA T P H_op D ε u₀ hk₂.1 hk₂.2 hgt).ne
  have hpartial : ∀ k : ℕ, ∑ j ∈ Finset.range k, δ j ≤ C * ∑' m : ℕ, f m := fun k ↦ by
    have hsum_filter : ∑ j ∈ Finset.range k, δ j =
        ∑ j ∈ (Finset.range k).filter cond, C * f (i j) := by
      dsimp only [δ]; rw [Finset.sum_filter]
    rw [hsum_filter, ← Finset.mul_sum]
    have himg : ∑ j ∈ (Finset.range k).filter cond, f (i j) =
        ∑ m ∈ ((Finset.range k).filter cond).image i, f m := by
      symm
      exact Finset.sum_image fun a ha b hb hab ↦
        hinj (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab
    rw [himg]
    exact mul_le_mul_of_nonneg_left (hf_sum.sum_le_tsum _ fun m _ ↦ hf_nn m) hC_nn
  refine ⟨δ, hδ_nn, summable_of_sum_range_le hδ_nn hpartial, hpartial, fun z hz k ↦ ?_,
    fun z hz k hk hnot ↦ ?_⟩
  · cases k with
    | zero =>
      have hnot0 : ¬ cond 0 := fun h ↦ by omega
      rw [show δ 0 = 0 from ite_eq_right_iff.mpr fun h ↦ absurd h hnot0, add_zero]
      have h1 : u 1 = T (u 0) := rfl
      have hnon := (hT.isMetricNonexpansive hM) (u 0) z
      rw [Function.mem_fixedPoints_iff.mp hz, ← h1] at hnon
      exact hnon
    | succ m =>
      set k := m + 1
      have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le m)
      by_cases hcond : ‖T (u k) - u k‖ ≤ D * ‖T u₀ - u₀‖ * ((i k : ℝ) + 1) ^ (-(1 + ε))
      · have hc : cond k := ⟨hk, hcond⟩
        have hδk : δ k = C * f (i k) := ite_eq_left_iff.mpr fun h ↦ absurd hc h
        have hPu : P (u k) = u k := aaSafeguardIter_eq_proj_of_one_le hPT hPP H_op D ε u₀ hk
        have hstep_u : u (k + 1) = P (u k - H_op k (T (u k) - u k)) := by
          change aaSafeguardIter T P H_op D ε u₀ (k + 1) = _
          rw [aaSafeguardIter_succ_of_one_le T P H_op D ε u₀ hk,
            ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
        have hsplit : u (k + 1) - z =
            (u k - z) + (P (u k - H_op k (T (u k) - u k)) - P (u k)) := by
          rw [hstep_u, hPu]; abel
        have htri : metricNorm M (u (k + 1) - z) ≤
            metricNorm M (u k - z) +
              metricNorm M (P (u k - H_op k (T (u k) - u k)) - P (u k)) :=
          hsplit ▸ metricNorm_add_le hM _ _
        have hlip : ‖P (u k - H_op k (T (u k) - u k)) - P (u k)‖ ≤
            ‖H_op k (T (u k) - u k)‖ := by
          have hd := hP.dist_le_mul (u k - H_op k (T (u k) - u k)) (u k)
          rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
            show u k - H_op k (T (u k) - u k) - u k = -H_op k (T (u k) - u k) by abel,
            norm_neg] at hd
          exact hd
        have hop : ‖H_op k (T (u k) - u k)‖ ≤ B * ‖T (u k) - u k‖ :=
          ((H_op k).le_opNorm (T (u k) - u k)).trans
            (mul_le_mul_of_nonneg_right (hH k) (norm_nonneg _))
        have hD_le : D * ‖T u₀ - u₀‖ * f (i k) ≤ max 0 D * ‖T u₀ - u₀‖ * f (i k) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right 0 D) (norm_nonneg _)) (hf_nn (i k))
        have hres_le : B * ‖T (u k) - u k‖ ≤ B * (max 0 D * ‖T u₀ - u₀‖ * f (i k)) :=
          mul_le_mul_of_nonneg_left (hcond.trans hD_le) hB_nn
        have hmnorm_err :
            metricNorm M (P (u k - H_op k (T (u k) - u k)) - P (u k)) ≤ δ k := by
          rw [hδk]
          calc metricNorm M (P (u k - H_op k (T (u k) - u k)) - P (u k))
              ≤ Real.sqrt lMax * ‖P (u k - H_op k (T (u k) - u k)) - P (u k)‖ :=
                metricNorm_le_sqrt_upper_mul_norm hM _
            _ ≤ Real.sqrt lMax * (B * ‖T (u k) - u k‖) :=
                mul_le_mul_of_nonneg_left (hlip.trans hop) (Real.sqrt_nonneg _)
            _ ≤ Real.sqrt lMax * (B * (max 0 D * ‖T u₀ - u₀‖ * f (i k))) :=
                mul_le_mul_of_nonneg_left hres_le (Real.sqrt_nonneg _)
            _ = C * f (i k) := by dsimp only [C]; ring
        linarith
      · have hnc : ¬ cond k := fun h ↦ hcond h.2
        rw [show δ k = 0 from ite_eq_right_iff.mpr fun h ↦ absurd h hnc, add_zero]
        have hstep_u : u (k + 1) = T (u k) := by
          change aaSafeguardIter T P H_op D ε u₀ (k + 1) = _
          rw [aaSafeguardIter_succ_of_one_le T P H_op D ε u₀ hk,
            ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
        have hnon := (hT.isMetricNonexpansive hM) (u k) z
        rw [Function.mem_fixedPoints_iff.mp hz, ← hstep_u] at hnon
        exact hnon
  · have hstep_u : u (k + 1) = T (u k) := by
      change aaSafeguardIter T P H_op D ε u₀ (k + 1) = _
      rw [aaSafeguardIter_succ_of_one_le T P H_op D ε u₀ hk,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    have hfirm := (isMetricFirmlyNonexpansive_iff_add_sq_le hM).mp hT (u k) z
    rw [Function.mem_fixedPoints_iff.mp hz, sub_self, sub_zero] at hfirm
    nth_rw 1 [← hstep_u] at hfirm
    rw [show u k - T (u k) = -(T (u k) - u k) by abel, metricNorm_neg] at hfirm
    exact hfirm

/-- Uniform weighted anchor-ball bound for safeguarded Anderson Acceleration: for every
`z ∈ Function.fixedPoints T` and every `k : ℕ`,
`‖u_k - z‖_M ≤ ‖u₀ - z‖_M + B * √l_max * D * ‖T u₀ - u₀‖ * ∑' m, (m + 1) ^ (-(1 + ε))`. -/
theorem metricNorm_aaSafeguardIter_sub_le
    {M : H →L[ℝ] H} {lMin lMax : ℝ} (hM : IsMetricOperator M lMin lMax)
    {T P : H → H} (hT : IsMetricFirmlyNonexpansive M T) (hP : LipschitzWith 1 P)
    (hPT : ∀ v : H, P (T v) = T v) (hPP : ∀ v : H, P (P v) = P v)
    (H_op : ℕ → H →L[ℝ] H) {D ε B : ℝ} (hD : 0 ≤ D) (hε : 0 < ε)
    (hH : ∀ k : ℕ, ‖H_op k‖ ≤ B) (u₀ : H) {z : H} (hz : z ∈ Function.fixedPoints T)
    (k : ℕ) :
    metricNorm M (aaSafeguardIter T P H_op D ε u₀ k - z) ≤
      metricNorm M (u₀ - z) +
        B * Real.sqrt lMax * D * ‖T u₀ - u₀‖ * ∑' m : ℕ, ((m : ℝ) + 1) ^ (-(1 + ε)) := by
  obtain ⟨δ, -, -, hpartial, hstep, -⟩ :=
    aaSafeguard_step_perturbation_data hM hT hP hPT hPP H_op D hε hH u₀
  have hsum : ∀ n : ℕ,
      metricNorm M (aaSafeguardIter T P H_op D ε u₀ n - z) ≤
        metricNorm M (u₀ - z) + ∑ j ∈ Finset.range n, δ j := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ]; linarith [hstep z hz n]
  have hbd := hpartial k
  rw [max_eq_right hD] at hbd
  exact (hsum k).trans (add_le_add_right hbd _)

/-- Under `hM`, `hT`, `LipschitzWith 1 P`, `P ∘ T = T`, `P ∘ P = P`, `0 < ε`, and uniform operator
norm bound `‖H_op k‖ ≤ B`, the safeguarded AA sequence `aaSafeguardIter T P H_op D ε u₀` is
$M$-metric quasi-Fejér monotone with respect to `Function.fixedPoints T`. -/
theorem isMetricQuasiFejerMonotone_aaSafeguardIter
    {M : H →L[ℝ] H} {lMin lMax : ℝ} (hM : IsMetricOperator M lMin lMax)
    {T P : H → H} (hT : IsMetricFirmlyNonexpansive M T) (hP : LipschitzWith 1 P)
    (hPT : ∀ v : H, P (T v) = T v) (hPP : ∀ v : H, P (P v) = P v)
    (H_op : ℕ → H →L[ℝ] H) (D : ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hH : ∀ k : ℕ, ‖H_op k‖ ≤ B) (u₀ : H) :
    IsMetricQuasiFejerMonotone M (Function.fixedPoints T)
      (aaSafeguardIter T P H_op D ε u₀) := by
  obtain ⟨δ, hδ_nn, hδ_sum, -, hstep, -⟩ :=
    aaSafeguard_step_perturbation_data hM hT hP hPT hPP H_op D hε hH u₀
  exact IsMetricQuasiFejerMonotone.of_norm_step hδ_nn hδ_sum hstep

/-- Square-summability of the weighted fixed-point residuals along all fallback steps `K_pd` of
the safeguarded Anderson Acceleration sequence. -/
theorem summable_fallback_metricNorm_sq_aaSafeguardIter
    {M : H →L[ℝ] H} {lMin lMax : ℝ} (hM : IsMetricOperator M lMin lMax)
    {T P : H → H} (hT : IsMetricFirmlyNonexpansive M T) (hP : LipschitzWith 1 P)
    (hPT : ∀ v : H, P (T v) = T v) (hPP : ∀ v : H, P (P v) = P v)
    (hFix : (Function.fixedPoints T).Nonempty)
    (H_op : ℕ → H →L[ℝ] H) (D : ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hH : ∀ k : ℕ, ‖H_op k‖ ≤ B) (u₀ : H) :
    Summable (fun k : ℕ ↦
      if 1 ≤ k ∧
          ¬ ‖T (aaSafeguardIter T P H_op D ε u₀ k) -
                aaSafeguardIter T P H_op D ε u₀ k‖ ≤
              D * ‖T u₀ - u₀‖ *
                ((aaSafeguardCount T P H_op D ε u₀ k : ℝ) + 1) ^ (-(1 + ε))
      then
        metricNorm M
          (T (aaSafeguardIter T P H_op D ε u₀ k) -
            aaSafeguardIter T P H_op D ε u₀ k) ^ 2
      else 0) := by
  obtain ⟨z, hz⟩ := hFix
  obtain ⟨δ, hδ_nn, hδ_sum, hpartial, hstep, hpd⟩ :=
    aaSafeguard_step_perturbation_data hM hT hP hPT hPP H_op D hε hH u₀
  let u := aaSafeguardIter T P H_op D ε u₀
  let i := aaSafeguardCount T P H_op D ε u₀
  set R : ℝ := metricNorm M (u₀ - z) +
    B * Real.sqrt lMax * max 0 D * ‖T u₀ - u₀‖ * ∑' m : ℕ, ((m : ℝ) + 1) ^ (-(1 + ε))
  have hR_nn : 0 ≤ R := by
    have := hpartial 0
    simp only [Finset.range_zero, Finset.sum_empty] at this
    linarith [metricNorm_nonneg M (u₀ - z)]
  have hu_le : ∀ k : ℕ, metricNorm M (u k - z) ≤ R := fun k ↦ by
    have hsum : ∀ n : ℕ, metricNorm M (u n - z) ≤
        metricNorm M (u₀ - z) + ∑ j ∈ Finset.range n, δ j := fun n ↦ by
      induction n with
      | zero => simp [u]
      | succ n ih => rw [Finset.sum_range_succ]; linarith [hstep z hz n]
    exact (hsum k).trans (add_le_add_right (hpartial k) _)
  have hδ_sq : Summable (fun k : ℕ ↦ δ k ^ 2) := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((tendsto_order.mp hδ_sum.tendsto_atTop_zero).2 1 zero_lt_one)
    refine (summable_nat_add_iff N).mp <| Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun k ↦ ?_) ((summable_nat_add_iff N).mpr hδ_sum)
    have hle1 : δ (k + N) ≤ 1 := (hN (k + N) (Nat.le_add_left N k)).le
    nlinarith [hδ_nn (k + N)]
  let b : ℕ → ℝ := fun k ↦
    if 1 ≤ k ∧ ¬ ‖T (u k) - u k‖ ≤ D * ‖T u₀ - u₀‖ * ((i k : ℝ) + 1) ^ (-(1 + ε)) then
      metricNorm M (T (u k) - u k) ^ 2
    else 0
  let η : ℕ → ℝ := fun k ↦ 2 * R * δ k + δ k ^ 2
  have hη_nn : ∀ k : ℕ, 0 ≤ η k := fun k ↦
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR_nn) (hδ_nn k)) (sq_nonneg _)
  have hη_sum : Summable η := (hδ_sum.mul_left (2 * R)).add hδ_sq
  have hb_nn : ∀ k : ℕ, 0 ≤ b k := fun k ↦ by dsimp only [b]; split_ifs <;> positivity
  have hrec : ∀ k : ℕ,
      metricNorm M (u (k + 1) - z) ^ 2 ≤ metricNorm M (u k - z) ^ 2 - b k + η k := by
    intro k; dsimp only [b, η]
    split_ifs with hcond
    · have h1 := hpd z hz k hcond.1 hcond.2
      have hηk : 0 ≤ 2 * R * δ k + δ k ^ 2 := hη_nn k
      linarith
    · have h1 := hstep z hz k
      have hsq : metricNorm M (u (k + 1) - z) ^ 2 ≤ (metricNorm M (u k - z) + δ k) ^ 2 :=
        pow_le_pow_left₀ (metricNorm_nonneg M _) h1 2
      have hmul : metricNorm M (u k - z) * δ k ≤ R * δ k :=
        mul_le_mul_of_nonneg_right (hu_le k) (hδ_nn k)
      linarith [show (metricNorm M (u k - z) + δ k) ^ 2 =
        metricNorm M (u k - z) ^ 2 + 2 * (metricNorm M (u k - z) * δ k) + δ k ^ 2 by ring]
  exact (quasi_fejer_additive (u := fun k ↦ metricNorm M (u k - z) ^ 2)
    (fun _ ↦ sq_nonneg _) hb_nn hη_nn hrec hη_sum).1

/-- Asymptotic residual vanishing: along any safeguarded AA trajectory of an $M$-firmly
nonexpansive operator with nonempty fixed-point set, `‖T u_k - u_k‖ → 0`. -/
theorem tendsto_norm_aaSafeguardResidual_zero
    {M : H →L[ℝ] H} {lMin lMax : ℝ} (hM : IsMetricOperator M lMin lMax)
    {T P : H → H} (hT : IsMetricFirmlyNonexpansive M T) (hP : LipschitzWith 1 P)
    (hPT : ∀ v : H, P (T v) = T v) (hPP : ∀ v : H, P (P v) = P v)
    (hFix : (Function.fixedPoints T).Nonempty)
    (H_op : ℕ → H →L[ℝ] H) (D : ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hH : ∀ k : ℕ, ‖H_op k‖ ≤ B) (u₀ : H) :
    Tendsto (fun k : ℕ ↦ ‖T (aaSafeguardIter T P H_op D ε u₀ k) -
      aaSafeguardIter T P H_op D ε u₀ k‖) atTop (𝓝 0) := by
  let u := aaSafeguardIter T P H_op D ε u₀
  let i := aaSafeguardCount T P H_op D ε u₀
  have hb_sum := summable_fallback_metricNorm_sq_aaSafeguardIter hM hT hP hPT hPP hFix H_op D hε
    hH u₀
  have hb_lim := hb_sum.tendsto_atTop_zero
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
    ((tendsto_order.mp hb_lim).2 (lMin * η ^ 2) (mul_pos hM.pos_lower (sq_pos_of_pos hη)))
  let K_aa : Set ℕ := {k : ℕ | 1 ≤ k ∧
    ‖T (u k) - u k‖ ≤ D * ‖T u₀ - u₀‖ * ((i k : ℝ) + 1) ^ (-(1 + ε))}
  have hfb_lt : ∀ k : ℕ, K₁ ≤ k → 1 ≤ k →
      ¬ ‖T (u k) - u k‖ ≤ D * ‖T u₀ - u₀‖ * ((i k : ℝ) + 1) ^ (-(1 + ε)) →
      ‖T (u k) - u k‖ < η := fun k hkK1 hk1 hcond ↦ by
    have hfb := hK₁ k hkK1
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (And.intro hk1 hcond) h, metricNorm_sq hM] at hfb
    have hsq_lt : ‖T (u k) - u k‖ ^ 2 < η ^ 2 := by
      have hlow := hM.lower_le (T (u k) - u k)
      nlinarith [hM.pos_lower]
    have habs := sq_lt_sq.mp hsq_lt
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hη] at habs
  by_cases hinf : K_aa.Infinite
  · have hi_inj : Set.InjOn i K_aa := fun k₁ hk₁ k₂ hk₂ heq ↦ by
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exact absurd heq (aaSafeguardCount_lt_of_isSafeguardAA T P H_op D ε u₀ hk₁.1 hk₁.2 hlt).ne
      · rfl
      · exact absurd heq.symm
          (aaSafeguardCount_lt_of_isSafeguardAA T P H_op D ε u₀ hk₂.1 hk₂.2 hgt).ne
    have hi_atTop : Tendsto i atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M_nat
      have hfin : {k ∈ K_aa | i k < M_nat}.Finite :=
        Set.Finite.of_finite_image
          ((Set.finite_lt_nat M_nat).subset fun _ ⟨_, hk, heq⟩ ↦ heq ▸ hk.2)
          (hi_inj.mono fun _ h ↦ h.1)
      obtain ⟨k₀, hk₀_mem, hk₀_not⟩ := (hinf.sdiff hfin).nonempty
      have hk₀_ge : M_nat ≤ i k₀ := by by_contra hlt; exact hk₀_not ⟨hk₀_mem, not_le.mp hlt⟩
      exact ⟨k₀, fun k hk ↦ hk₀_ge.trans (monotone_aaSafeguardCount T P H_op D ε u₀ hk)⟩
    have hf_lim : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-(1 + ε))) atTop (𝓝 0) :=
      (summable_rpow_neg_one_add hε).tendsto_atTop_zero
    have hthr_lim : Tendsto
        (fun k : ℕ ↦ |D| * ‖T u₀ - u₀‖ * ((i k : ℝ) + 1) ^ (-(1 + ε))) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        (hf_lim.comp hi_atTop).const_mul (|D| * ‖T u₀ - u₀‖)
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp ((tendsto_order.mp hthr_lim).2 η hη)
    refine ⟨max 1 (max K₁ K₂), fun k hk ↦ ?_⟩
    have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
    have hkK1 : K₁ ≤ k := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hk
    have hkK2 : K₂ ≤ k := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    by_cases hcond : ‖T (u k) - u k‖ ≤ D * ‖T u₀ - u₀‖ * ((i k : ℝ) + 1) ^ (-(1 + ε))
    · have hthr_le : D * ‖T u₀ - u₀‖ * ((i k : ℝ) + 1) ^ (-(1 + ε)) ≤
          |D| * ‖T u₀ - u₀‖ * ((i k : ℝ) + 1) ^ (-(1 + ε)) := by
        gcongr; exact le_abs_self D
      exact (hcond.trans hthr_le).trans_lt (hK₂ k hkK2)
    · exact hfb_lt k hkK1 hk1 hcond
  · rw [Set.not_infinite] at hinf
    obtain ⟨N₀, hN₀⟩ := hinf.bddAbove
    refine ⟨max (N₀ + 1) K₁, fun k hk ↦ ?_⟩
    have hk_ge : N₀ + 1 ≤ k := (le_max_left _ _).trans hk
    have hkK1 : K₁ ≤ k := (le_max_right _ _).trans hk
    have hk1 : 1 ≤ k := le_trans (Nat.le_add_left 1 N₀) hk_ge
    have hnot : ¬ ‖T (u k) - u k‖ ≤ D * ‖T u₀ - u₀‖ * ((i k : ℝ) + 1) ^ (-(1 + ε)) := fun h ↦ by
      have hle : k ≤ N₀ := hN₀ ⟨hk1, h⟩
      omega
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact hfb_lt k hkK1 hk1 hnot

/-- Finite-dimensional global convergence of safeguarded Anderson Acceleration: under
`[FiniteDimensional ℝ H]`, `IsMetricOperator M lMin lMax`, `IsMetricFirmlyNonexpansive M T`,
nonempty fixed-point set, `LipschitzWith 1 P`, `P ∘ T = T`, `P ∘ P = P`, `0 < ε`, and uniform
operator bound `‖H_op k‖ ≤ B`, the safeguarded AA iterates converge strongly to a fixed point
`uStar ∈ Function.fixedPoints T`. -/
theorem exists_mem_fixedPoints_tendsto_aaSafeguardIter [FiniteDimensional ℝ H]
    {M : H →L[ℝ] H} {lMin lMax : ℝ} (hM : IsMetricOperator M lMin lMax)
    {T P : H → H} (hT : IsMetricFirmlyNonexpansive M T) (hP : LipschitzWith 1 P)
    (hPT : ∀ v : H, P (T v) = T v) (hPP : ∀ v : H, P (P v) = P v)
    (hFix : (Function.fixedPoints T).Nonempty)
    (H_op : ℕ → H →L[ℝ] H) (D : ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hH : ∀ k : ℕ, ‖H_op k‖ ≤ B) (u₀ : H) :
    ∃ uStar ∈ Function.fixedPoints T,
      Tendsto (aaSafeguardIter T P H_op D ε u₀) atTop (𝓝 uStar) := by
  have hu_qf := isMetricQuasiFejerMonotone_aaSafeguardIter hM hT hP hPT hPP H_op D hε hH u₀
  have hres := tendsto_norm_aaSafeguardResidual_zero hM hT hP hPT hPP hFix H_op D hε hH u₀
  refine hu_qf.exists_mem_and_tendsto_of_forall_cluster hM hFix fun z ⟨φ, hφ, hlim⟩ ↦ ?_
  have hsub_zero : Tendsto (fun k : ℕ ↦ T (aaSafeguardIter T P H_op D ε u₀ (φ k)) -
      aaSafeguardIter T P H_op D ε u₀ (φ k)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (hres.comp hφ.tendsto_atTop)
  have hsub_lim : Tendsto (fun k : ℕ ↦ T (aaSafeguardIter T P H_op D ε u₀ (φ k)) -
      aaSafeguardIter T P H_op D ε u₀ (φ k)) atTop (𝓝 (T z - z)) :=
    (((hT.continuous hM).tendsto z).comp hlim).sub hlim
  exact Function.mem_fixedPoints_iff.mpr
    (sub_eq_zero.mp (tendsto_nhds_unique hsub_lim hsub_zero))

end Convergence

/-! ### 3. Euclidean Matrix Anderson Acceleration Operators -/

section MatrixOperators

/-- Tikhonov-regularized Anderson Acceleration mixing operator
`H_op = (-β) • Dhat + (ΔU + β • (Dhat * ΔG)) * ΔG.tikhonovMatrix η` on `ℝ^N`. -/
noncomputable def tikhonovAAOperator {N m : ℕ} (ΔU ΔG : Matrix (Fin N) (Fin m) ℝ)
    (Dhat : Matrix (Fin N) (Fin N) ℝ) (β η : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (-β) • Dhat + (ΔU + β • (Dhat * ΔG)) * ΔG.tikhonovMatrix η

lemma tikhonovAAOperator_def {N m : ℕ} (ΔU ΔG : Matrix (Fin N) (Fin m) ℝ)
    (Dhat : Matrix (Fin N) (Fin N) ℝ) (β η : ℝ) :
    tikhonovAAOperator ΔU ΔG Dhat β η =
      (-β) • Dhat + (ΔU + β • (Dhat * ΔG)) * ΔG.tikhonovMatrix η := rfl

@[simp, grind =] lemma tikhonovAAOperator_zero_deltaG {N m : ℕ}
    (ΔU : Matrix (Fin N) (Fin m) ℝ) (Dhat : Matrix (Fin N) (Fin N) ℝ) (β η : ℝ) :
    tikhonovAAOperator ΔU 0 Dhat β η = (-β) • Dhat := by simp [tikhonovAAOperator_def]

@[simp, grind =] lemma tikhonovAAOperator_zero_beta {N m : ℕ}
    (ΔU ΔG : Matrix (Fin N) (Fin m) ℝ) (Dhat : Matrix (Fin N) (Fin N) ℝ) (η : ℝ) :
    tikhonovAAOperator ΔU ΔG Dhat 0 η = ΔU * ΔG.tikhonovMatrix η := by simp [tikhonovAAOperator_def]

/-- Spectral operator-norm bound for `Optimization.tikhonovAAOperator` when `0 < η`:
`‖H_op‖ ≤ |β| * ‖Dhat‖ + ‖ΔU + β • (Dhat * ΔG)‖ / (2 * √η)`. -/
theorem l2_opNorm_tikhonovAAOperator_le {N m : ℕ} (ΔU ΔG : Matrix (Fin N) (Fin m) ℝ)
    (Dhat : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) {η : ℝ} (hη : 0 < η) :
    open scoped Matrix.Norms.L2Operator in
    ‖tikhonovAAOperator ΔU ΔG Dhat β η‖ ≤
      |β| * ‖Dhat‖ + ‖ΔU + β • (Dhat * ΔG)‖ / (2 * Real.sqrt η) := by
  open scoped Matrix.Norms.L2Operator in
  rw [tikhonovAAOperator_def]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_neg]
  · calc ‖(ΔU + β • (Dhat * ΔG)) * ΔG.tikhonovMatrix η‖
        ≤ ‖ΔU + β • (Dhat * ΔG)‖ * ‖ΔG.tikhonovMatrix η‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖ΔU + β • (Dhat * ΔG)‖ * (1 / (2 * Real.sqrt η)) :=
          mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_tikhonovMatrix_le ΔG hη) (norm_nonneg _)
      _ = ‖ΔU + β • (Dhat * ΔG)‖ / (2 * Real.sqrt η) := by rw [mul_one_div]

/-- Spectral operator-norm bound via column norms: if every column of `A : Matrix (Fin N) (Fin m) ℝ`
has Euclidean norm at most `r` (`0 ≤ r`), then `‖A‖ ≤ √m * r`. -/
theorem l2_opNorm_le_sqrt_mul_of_col_norm_le {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℝ)
    {r : ℝ} (hr : 0 ≤ r) (hcol : ∀ j : Fin m, ‖WithLp.toLp 2 (A.col j)‖ ≤ r) :
    open scoped Matrix.Norms.L2Operator in
    ‖A‖ ≤ Real.sqrt m * r := by
  open scoped Matrix.Norms.L2Operator in
  have hfrob := (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul A).1
  have hsum : ∑ i : Fin N, ∑ j : Fin m, ‖A i j‖ ^ 2 ≤ (m : ℝ) * r ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ j : Fin m, ∑ i : Fin N, ‖A i j‖ ^ 2
        = ∑ j : Fin m, ‖WithLp.toLp 2 (A.col j)‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [EuclideanSpace.norm_sq_eq]; rfl
      _ ≤ ∑ _j : Fin m, r ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcol j) 2
      _ = (m : ℝ) * r ^ 2 := by simp
  refine hfrob.trans ((Real.sqrt_le_sqrt hsum).trans_eq ?_)
  rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hr]

/-- Column-norm specialization of `l2_opNorm_tikhonovAAOperator_le`: if every column of
`ΔU + β • (Dhat * ΔG)` has Euclidean norm at most `r` (`0 ≤ r`), then
`‖tikhonovAAOperator ΔU ΔG Dhat β η‖ ≤ |β| * ‖Dhat‖ + √m * r / (2 * √η)`. -/
theorem l2_opNorm_tikhonovAAOperator_le_of_col_norm_le {N m : ℕ}
    (ΔU ΔG : Matrix (Fin N) (Fin m) ℝ) (Dhat : Matrix (Fin N) (Fin N) ℝ)
    (β : ℝ) {η r : ℝ} (hη : 0 < η) (hr : 0 ≤ r)
    (hcol : ∀ j : Fin m, ‖WithLp.toLp 2 ((ΔU + β • (Dhat * ΔG)).col j)‖ ≤ r) :
    open scoped Matrix.Norms.L2Operator in
    ‖tikhonovAAOperator ΔU ΔG Dhat β η‖ ≤
      |β| * ‖Dhat‖ + Real.sqrt m * r / (2 * Real.sqrt η) := by
  open scoped Matrix.Norms.L2Operator in
  refine (l2_opNorm_tikhonovAAOperator_le ΔU ΔG Dhat β hη).trans ?_
  gcongr
  exact l2_opNorm_le_sqrt_mul_of_col_norm_le (ΔU + β • (Dhat * ΔG)) hr hcol

/-- Thin-QR Anderson Acceleration mixing operator
`H_op = (-β) • Dhat + (ΔU + β • (Dhat * ΔG)) * R⁻¹ * Qᵀ` on `ℝ^N`. -/
noncomputable def qrAAOperator {N m : ℕ} (ΔU ΔG Q : Matrix (Fin N) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (Dhat : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (-β) • Dhat + (ΔU + β • (Dhat * ΔG)) * R⁻¹ * Qᵀ

lemma qrAAOperator_def {N m : ℕ} (ΔU ΔG Q : Matrix (Fin N) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (Dhat : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) :
    qrAAOperator ΔU ΔG Q R Dhat β = (-β) • Dhat + (ΔU + β • (Dhat * ΔG)) * R⁻¹ * Qᵀ := rfl

@[simp, grind =] lemma qrAAOperator_zero_beta {N m : ℕ} (ΔU ΔG Q : Matrix (Fin N) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (Dhat : Matrix (Fin N) (Fin N) ℝ) :
    qrAAOperator ΔU ΔG Q R Dhat 0 = ΔU * R⁻¹ * Qᵀ := by simp [qrAAOperator_def]

private lemma isUnitaryCols_l2_opNorm_transpose_le_one {N m : ℕ}
    {Q : Matrix (Fin N) (Fin m) ℝ} (hQ : Q.IsUnitaryCols) :
    open scoped Matrix.Norms.L2Operator in
    ‖Qᵀ‖ ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  have h1 : ‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
  have hQ_sq : ‖Q‖ * ‖Q‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self Q, Matrix.isUnitaryCols_iff.mp hQ]
    exact h1
  have hQ_le : ‖Q‖ ≤ 1 := by nlinarith [norm_nonneg Q]
  rwa [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

/-- Spectral operator-norm bound for `Optimization.qrAAOperator` when `Q` has orthonormal columns
(`Q.IsUnitaryCols`):
`‖H_op‖ ≤ |β| * ‖Dhat‖ + ‖ΔU‖ * ‖R⁻¹‖ + |β| * ‖Dhat‖ * ‖ΔG‖ * ‖R⁻¹‖`. -/
theorem l2_opNorm_qrAAOperator_le {N m : ℕ} (ΔU ΔG Q : Matrix (Fin N) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (Dhat : Matrix (Fin N) (Fin N) ℝ) (β : ℝ)
    (hQ : Q.IsUnitaryCols) :
    open scoped Matrix.Norms.L2Operator in
    ‖qrAAOperator ΔU ΔG Q R Dhat β‖ ≤
      |β| * ‖Dhat‖ + ‖ΔU‖ * ‖R⁻¹‖ + |β| * ‖Dhat‖ * ‖ΔG‖ * ‖R⁻¹‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [qrAAOperator_def]
  have hQT : ‖Qᵀ‖ ≤ 1 := isUnitaryCols_l2_opNorm_transpose_le_one hQ
  have hlin : ‖ΔU + β • (Dhat * ΔG)‖ ≤ ‖ΔU‖ + |β| * ‖Dhat‖ * ‖ΔG‖ := by
    calc ‖ΔU + β • (Dhat * ΔG)‖
        ≤ ‖ΔU‖ + ‖β • (Dhat * ΔG)‖ := norm_add_le _ _
      _ = ‖ΔU‖ + |β| * ‖Dhat * ΔG‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖ΔU‖ + |β| * (‖Dhat‖ * ‖ΔG‖) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (abs_nonneg β))
      _ = ‖ΔU‖ + |β| * ‖Dhat‖ * ‖ΔG‖ := by ring
  have hprod : ‖(ΔU + β • (Dhat * ΔG)) * R⁻¹ * Qᵀ‖ ≤
      ‖ΔU‖ * ‖R⁻¹‖ + |β| * ‖Dhat‖ * ‖ΔG‖ * ‖R⁻¹‖ := by
    calc ‖(ΔU + β • (Dhat * ΔG)) * R⁻¹ * Qᵀ‖
        ≤ ‖(ΔU + β • (Dhat * ΔG)) * R⁻¹‖ * ‖Qᵀ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖(ΔU + β • (Dhat * ΔG)) * R⁻¹‖ * 1 := mul_le_mul_of_nonneg_left hQT (norm_nonneg _)
      _ = ‖(ΔU + β • (Dhat * ΔG)) * R⁻¹‖ := mul_one _
      _ ≤ ‖ΔU + β • (Dhat * ΔG)‖ * ‖R⁻¹‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖ΔU‖ + |β| * ‖Dhat‖ * ‖ΔG‖) * ‖R⁻¹‖ :=
          mul_le_mul_of_nonneg_right hlin (norm_nonneg _)
      _ = ‖ΔU‖ * ‖R⁻¹‖ + |β| * ‖Dhat‖ * ‖ΔG‖ * ‖R⁻¹‖ := by ring
  calc ‖(-β) • Dhat + (ΔU + β • (Dhat * ΔG)) * R⁻¹ * Qᵀ‖
      ≤ ‖(-β) • Dhat‖ + ‖(ΔU + β • (Dhat * ΔG)) * R⁻¹ * Qᵀ‖ := norm_add_le _ _
    _ = |β| * ‖Dhat‖ + ‖(ΔU + β • (Dhat * ΔG)) * R⁻¹ * Qᵀ‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg]
    _ ≤ |β| * ‖Dhat‖ + (‖ΔU‖ * ‖R⁻¹‖ + |β| * ‖Dhat‖ * ‖ΔG‖ * ‖R⁻¹‖) := add_le_add le_rfl hprod
    _ = |β| * ‖Dhat‖ + ‖ΔU‖ * ‖R⁻¹‖ + |β| * ‖Dhat‖ * ‖ΔG‖ * ‖R⁻¹‖ := by ring

end MatrixOperators

/-! ### 4. Nontrivial Positive and Sharpness Witnesses -/

section Witnesses

private lemma diagonal_fin_two_one :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma diagonal_fin_two_conjTranspose (a b : ℝ) :
    (Matrix.diagonal ![a, b])ᴴ = Matrix.diagonal ![a, b] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma diagonal_fin_two_add (a b c d : ℝ) :
    Matrix.diagonal ![a, b] + Matrix.diagonal ![c, d] = Matrix.diagonal ![a + c, b + d] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma diagonal_fin_two_smul (r a b : ℝ) :
    r • Matrix.diagonal ![a, b] = Matrix.diagonal ![r * a, r * b] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma diagonal_fin_two_mul (a b c d : ℝ) :
    Matrix.diagonal ![a, b] * Matrix.diagonal ![c, d] = Matrix.diagonal ![a * c, b * d] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma diagonal_fin_two_inv {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Matrix.diagonal ![a, b])⁻¹ = Matrix.diagonal ![a⁻¹, b⁻¹] :=
  Matrix.inv_eq_right_inv <| by
    rw [diagonal_fin_two_mul, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, ← diagonal_fin_two_one]

private lemma l2_opNorm_diagonal_fin_two_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hba : b ≤ a) :
    open scoped Matrix.Norms.L2Operator in
    ‖Matrix.diagonal ![a, b]‖ = a := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg ha).mpr fun i ↦ ?_) ?_
  · fin_cases i
    · simp [Real.norm_eq_abs, abs_of_nonneg ha]
    · simpa [Real.norm_eq_abs, abs_of_nonneg hb] using hba
  · simpa [Real.norm_eq_abs, abs_of_nonneg ha] using norm_le_pi_norm ![a, b] 0

/-- Positive convergence witness on any nontrivial finite-dimensional real inner product space `H`:
for the contraction `T(x) = (1 / 2 : ℝ) • x`, `P = id`, and the nonzero mixing operator
`H_op k = (-1 / 2 : ℝ) • id_H`, safeguarded AA triggers an active AA step at `k = 1` (producing
an iterate strictly distinct from the Picard fallback `T u_1`) and converges to `0 ∈ Fix(T)`. -/
theorem exists_tendsto_aaSafeguardIter_half_smul_witness
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [Nontrivial H] :
    let T : H → H := fun x ↦ (1 / 2 : ℝ) • x
    let H_op : ℕ → H →L[ℝ] H := fun _ ↦ (-1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H
    ∃ (u₀ : H) (uStar : H),
      uStar ∈ Function.fixedPoints T ∧ uStar = 0 ∧
        (∀ k : ℕ, H_op k ≠ 0) ∧
        aaSafeguardCount T id H_op 1 1 u₀ 2 = 1 ∧
        aaSafeguardIter T id H_op 1 1 u₀ 2 ≠ T (aaSafeguardIter T id H_op 1 1 u₀ 1) ∧
        Tendsto (aaSafeguardIter T id H_op 1 1 u₀) atTop (𝓝 uStar) := by
  dsimp only
  let T : H → H := fun x ↦ (1 / 2 : ℝ) • x
  let H_op : ℕ → H →L[ℝ] H := fun _ ↦ (-1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : H)
  have hM : IsMetricOperator (ContinuousLinearMap.id ℝ H) 1 1 := isMetricOperator_id
  have hT : IsMetricFirmlyNonexpansive (ContinuousLinearMap.id ℝ H) T :=
    isMetricFirmlyNonexpansive_half_smul_id hM
  have hFix_eq : Function.fixedPoints T = {0} := by
    ext x
    simp only [T, Function.mem_fixedPoints_iff, mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun h0 ↦ by simp [h0]⟩
    have hsub : (1 / 2 : ℝ) • x = 0 := by
      have h1 : x - (1 / 2 : ℝ) • x = (1 / 2 : ℝ) • x :=
        sub_eq_of_eq_add (by rw [← add_smul]; norm_num)
      rw [← h1, hx, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (by norm_num)
  have hFix : (Function.fixedPoints T).Nonempty := ⟨0, by simp [hFix_eq]⟩
  have hH_ne : ∀ k : ℕ, H_op k ≠ 0 := fun k h0 ↦ by
    have hev : ((-1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H) u₀ = (0 : H) :=
      congrFun (congrArg DFunLike.coe h0) u₀
    change (-1 / 2 : ℝ) • u₀ = 0 at hev
    exact hu₀ ((smul_eq_zero.mp hev).resolve_left (by norm_num))
  have hH_le : ∀ k : ℕ, ‖H_op k‖ ≤ (1 / 2 : ℝ) := fun k ↦ by
    dsimp only [H_op]
    rw [norm_smul, Real.norm_eq_abs, show |-1 / 2| = (1 / 2 : ℝ) by norm_num]
    exact mul_le_of_le_one_right (by norm_num) ContinuousLinearMap.norm_id_le
  obtain ⟨uStar, huStar_mem, huStar_lim⟩ :=
    exists_mem_fixedPoints_tendsto_aaSafeguardIter hM hT LipschitzWith.id (fun _ ↦ rfl)
      (fun _ ↦ rfl) hFix H_op 1 (by norm_num : (0 : ℝ) < 1) hH_le u₀
  have huStar_zero : uStar = 0 := by simpa [hFix_eq] using huStar_mem
  have hg₀_norm : ‖T u₀ - u₀‖ = (1 / 2 : ℝ) * ‖u₀‖ := by
    have hsub : T u₀ - u₀ = (-1 / 2 : ℝ) • u₀ := by
      dsimp only [T]; nth_rw 2 [← one_smul ℝ u₀]; rw [← sub_smul]; norm_num
    rw [hsub, norm_smul, Real.norm_eq_abs]; norm_num
  have hg₁_norm : ‖T (aaSafeguardIter T id H_op 1 1 u₀ 1) -
      aaSafeguardIter T id H_op 1 1 u₀ 1‖ = (1 / 4 : ℝ) * ‖u₀‖ := by
    have hsub : T (T u₀) - T u₀ = (-1 / 4 : ℝ) • u₀ := by
      dsimp only [T]; rw [smul_smul, ← sub_smul]; norm_num
    rw [aaSafeguardIter_one, hsub, norm_smul, Real.norm_eq_abs]; norm_num
  have hcond1 : ‖T (aaSafeguardIter T id H_op 1 1 u₀ 1) -
      aaSafeguardIter T id H_op 1 1 u₀ 1‖ ≤
      1 * ‖T u₀ - u₀‖ * ((aaSafeguardCount T id H_op 1 1 u₀ 1 : ℝ) + 1) ^ (-(1 + (1 : ℝ))) := by
    rw [hg₁_norm, hg₀_norm, aaSafeguardCount_one]; norm_num; linarith [norm_nonneg u₀]
  have hcnt2 : aaSafeguardCount T id H_op 1 1 u₀ 2 = 1 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl,
      aaSafeguardCount_succ_of_one_le T id H_op 1 1 u₀ le_rfl,
      ite_eq_left_iff.mpr fun h ↦ absurd hcond1 h, aaSafeguardCount_one]
  have hu2_ne : aaSafeguardIter T id H_op 1 1 u₀ 2 ≠ T (aaSafeguardIter T id H_op 1 1 u₀ 1) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl,
      aaSafeguardIter_succ_of_one_le T id H_op 1 1 u₀ le_rfl,
      ite_eq_left_iff.mpr fun h ↦ absurd hcond1 h, aaSafeguardIter_one, id_eq]
    intro heq
    have hdiff : T u₀ - H_op 1 (T (T u₀) - T u₀) - T (T u₀) = 0 := sub_eq_zero.mpr heq
    have hcalc : T u₀ - H_op 1 (T (T u₀) - T u₀) - T (T u₀) = (1 / 8 : ℝ) • u₀ := by
      change (1 / 2 : ℝ) • u₀ - (-1 / 2 : ℝ) •
          ((1 / 2 : ℝ) • (1 / 2 : ℝ) • u₀ - (1 / 2 : ℝ) • u₀) -
          (1 / 2 : ℝ) • (1 / 2 : ℝ) • u₀ = (1 / 8 : ℝ) • u₀
      rw [smul_smul, smul_sub, smul_smul, smul_smul, ← sub_smul]
      norm_num
      rw [← sub_smul]
      norm_num
      rw [← sub_smul]
      norm_num
    rw [hcalc, smul_eq_zero] at hdiff
    exact hu₀ (hdiff.resolve_left (by norm_num))
  exact ⟨u₀, uStar, huStar_mem, huStar_zero, hH_ne, hcnt2, hu2_ne, huStar_lim⟩

/-- Sharpness witness for `infinite_aaSteps_of_aaSafeguardSeq`: when `T u₀ - u₀ = 0` and
`P (T u₀) ≠ T u₀`, the set of accepted AA step indices can be finite (`{1}`). -/
theorem exists_finite_aaSteps_without_proj_of_fixed_init :
    let T : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x
    let P : ℝ → ℝ := fun x ↦ x + 1
    let H_op : ℕ → ℝ →L[ℝ] ℝ := fun _ ↦ 0
    (0 : ℝ) ∈ Function.fixedPoints T ∧ T 0 - 0 = 0 ∧ P (T 0) ≠ T 0 ∧
      {k : ℕ | 1 ≤ k ∧
        ‖T (aaSafeguardIter T P H_op 1 1 0 k) - aaSafeguardIter T P H_op 1 1 0 k‖ ≤
          1 * ‖T 0 - 0‖ *
            ((aaSafeguardCount T P H_op 1 1 0 k : ℝ) + 1) ^ (-(1 + (1 : ℝ)))}.Finite := by
  dsimp only
  let T : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x
  let P : ℝ → ℝ := fun x ↦ x + 1
  let H_op : ℕ → ℝ →L[ℝ] ℝ := fun _ ↦ 0
  have hiter_two_le : ∀ k : ℕ, 2 ≤ k →
      aaSafeguardIter T P H_op 1 1 0 k = (1 / 2 : ℝ) ^ (k - 2) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      rw [show (2 : ℕ) = 1 + 1 from rfl,
        aaSafeguardIter_succ_of_one_le T P H_op 1 1 0 le_rfl]
      simp [T, P, H_op]
    | succ m hm ih =>
      have hm1 : 1 ≤ m := le_trans (by omega) hm
      rw [aaSafeguardIter_succ_of_one_le T P H_op 1 1 0 hm1]
      have hres_pos : 0 < ‖T (aaSafeguardIter T P H_op 1 1 0 m) -
          aaSafeguardIter T P H_op 1 1 0 m‖ := by
        rw [ih]; dsimp only [T]
        rw [Real.norm_eq_abs, show (1 / 2 : ℝ) * (1 / 2) ^ (m - 2) - (1 / 2) ^ (m - 2) =
          -((1 / 2 : ℝ) * (1 / 2) ^ (m - 2)) by ring, abs_neg]
        positivity
      have hthr0 : (1 : ℝ) * ‖T 0 - 0‖ *
          ((aaSafeguardCount T P H_op 1 1 0 m : ℝ) + 1) ^ (-(1 + (1 : ℝ))) = 0 := by simp [T]
      have hnot : ¬ ‖T (aaSafeguardIter T P H_op 1 1 0 m) - aaSafeguardIter T P H_op 1 1 0 m‖ ≤
          1 * ‖T 0 - 0‖ * ((aaSafeguardCount T P H_op 1 1 0 m : ℝ) + 1) ^ (-(1 + (1 : ℝ))) := by
        linarith
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ih]
      dsimp only [T]
      rw [show m + 1 - 2 = m - 2 + 1 by omega, pow_succ']
  refine ⟨show (1 / 2 : ℝ) * 0 = 0 by norm_num, by norm_num, by norm_num, ?_⟩
  refine (Set.finite_singleton 1).subset fun k ⟨hk1, hcond⟩ ↦ ?_
  rw [Set.mem_singleton_iff]
  by_contra hne
  have hk2 : 2 ≤ k := by omega
  change ‖T (aaSafeguardIter T P H_op 1 1 0 k) - aaSafeguardIter T P H_op 1 1 0 k‖ ≤
    1 * ‖T 0 - 0‖ * ((aaSafeguardCount T P H_op 1 1 0 k : ℝ) + 1) ^ (-(1 + (1 : ℝ))) at hcond
  rw [hiter_two_le k hk2] at hcond
  have hres_pos : 0 < ‖T ((1 / 2 : ℝ) ^ (k - 2)) - (1 / 2 : ℝ) ^ (k - 2)‖ := by
    dsimp only [T]
    rw [Real.norm_eq_abs, show (1 / 2 : ℝ) * (1 / 2) ^ (k - 2) - (1 / 2) ^ (k - 2) =
      -((1 / 2 : ℝ) * (1 / 2) ^ (k - 2)) by ring, abs_neg]
    positivity
  have hthr0 : (1 : ℝ) * ‖T 0 - 0‖ *
      ((aaSafeguardCount T P H_op 1 1 0 k : ℝ) + 1) ^ (-(1 + (1 : ℝ))) = 0 := by simp [T]
  rw [hthr0] at hcond
  linarith

/-- Positive `Fin 2` witness for `tikhonovAAOperator`: for any `δ ∈ (0, 1]`,
`ΔU = diag(1, 0)`, `ΔG = diag(δ, 1)`, `Dhat = 1`, `β = 1`, `η = 1`, the Tikhonov AA operator is
nonzero and uniformly bounded by `2` in the Euclidean operator norm while satisfying
`l2_opNorm_tikhonovAAOperator_le`. -/
theorem tikhonovAAOperator_fin_two_witness {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) :
    let ΔU : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let ΔG : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![δ, 1]
    let H_op := tikhonovAAOperator ΔU ΔG 1 1 1
    H_op ≠ 0 ∧
      (open scoped Matrix.Norms.L2Operator in
        ‖H_op‖ ≤ |1| * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ +
          ‖ΔU + (1 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) * ΔG)‖ / (2 * Real.sqrt 1)) ∧
      (open scoped Matrix.Norms.L2Operator in ‖H_op‖ ≤ 2) := by
  dsimp only
  open scoped Matrix.Norms.L2Operator in
  let ΔU : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let ΔG : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![δ, 1]
  let H_op := tikhonovAAOperator ΔU ΔG 1 1 1
  have hle_spec := l2_opNorm_tikhonovAAOperator_le ΔU ΔG 1 1 (η := 1) one_pos
  have h1_norm : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 := by
    rw [diagonal_fin_two_one, l2_opNorm_diagonal_fin_two_nonneg zero_le_one zero_le_one le_rfl]
  have hsum_norm : ‖ΔU + (1 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) * ΔG)‖ ≤ 2 := by
    rw [one_smul, Matrix.one_mul, show ΔU + ΔG = Matrix.diagonal ![1 + δ, 1] by
      dsimp only [ΔU, ΔG]; rw [diagonal_fin_two_add, zero_add]]
    rw [l2_opNorm_diagonal_fin_two_nonneg (by linarith) zero_le_one (by linarith)]
    linarith
  have hle2 : ‖H_op‖ ≤ 2 := by
    refine hle_spec.trans ?_
    rw [Real.sqrt_one, mul_one, abs_one, one_mul]
    linarith
  have hH_ne : H_op ≠ 0 := by
    have hgram : ΔGᴴ * ΔG + (1 : ℝ) • 1 = Matrix.diagonal ![δ ^ 2 + 1, 2] := by
      dsimp only [ΔG]
      rw [diagonal_fin_two_conjTranspose, diagonal_fin_two_mul, diagonal_fin_two_one,
        diagonal_fin_two_smul, diagonal_fin_two_add, ← sq]
      norm_num
    have hinv : (ΔGᴴ * ΔG + (1 : ℝ) • 1)⁻¹ = Matrix.diagonal ![(δ ^ 2 + 1)⁻¹, (2 : ℝ)⁻¹] := by
      rw [hgram]
      exact diagonal_fin_two_inv (by positivity) two_ne_zero
    have htikh : ΔG.tikhonovMatrix 1 = Matrix.diagonal ![δ / (δ ^ 2 + 1), (2 : ℝ)⁻¹] := by
      rw [Matrix.tikhonovMatrix_def]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      rw [hinv]
      dsimp only [ΔG]
      rw [diagonal_fin_two_conjTranspose, diagonal_fin_two_mul, div_eq_mul_inv, mul_comm δ,
        mul_one]
    have hH_eq : H_op = Matrix.diagonal ![-1 + (1 + δ) * (δ / (δ ^ 2 + 1)), -1 / 2] := by
      dsimp only [H_op, tikhonovAAOperator, ΔU, ΔG]
      rw [one_smul, Matrix.one_mul, htikh, diagonal_fin_two_one, diagonal_fin_two_smul,
        diagonal_fin_two_add, zero_add, diagonal_fin_two_mul, diagonal_fin_two_add]
      congr 1; ext i; fin_cases i <;> norm_num
    intro h0
    have h11 := congrFun (congrFun hH_eq 1) 1
    rw [h0] at h11
    norm_num at h11
  exact ⟨hH_ne, hle_spec, hle2⟩

/-- Unbounded growth at zero damping `η = 0` (and unfiltered QR) on `Fin 2`: for every target
bound `C : ℝ`, there exist `ΔU ΔG : Matrix (Fin 2) (Fin 2) ℝ` with `‖ΔU‖ = 1`, `‖ΔG‖ = 1`,
`IsUnit ΔG`, and `1.IsUnitaryCols` such that both `‖tikhonovAAOperator ΔU ΔG 1 1 0‖ > C` and
`‖qrAAOperator ΔU ΔG 1 ΔG 1 1‖ > C`. -/
theorem exists_tikhonovAAOperator_zero_damping_unbounded_fin_two (C : ℝ) :
    ∃ (ΔU ΔG : Matrix (Fin 2) (Fin 2) ℝ),
      IsUnit ΔG ∧ (1 : Matrix (Fin 2) (Fin 2) ℝ).IsUnitaryCols ∧
      (open scoped Matrix.Norms.L2Operator in ‖ΔU‖ = 1 ∧ ‖ΔG‖ = 1 ∧
        C < ‖tikhonovAAOperator ΔU ΔG 1 1 0‖ ∧
        C < ‖qrAAOperator ΔU ΔG 1 ΔG 1 1‖) := by
  open scoped Matrix.Norms.L2Operator in
  set M : ℝ := max C 1 + 1
  have hM_gt_one : 1 < M := by have := le_max_right C 1; linarith
  have hM_pos : 0 < M := zero_lt_one.trans hM_gt_one
  set δ : ℝ := M⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr hM_pos
  have hδ_le_one : δ ≤ 1 := inv_le_one_of_one_le₀ hM_gt_one.le
  let ΔU : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let ΔG : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![δ, 1]
  have hunit : IsUnit ΔG := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp [ΔG, Matrix.det_diagonal, Fin.prod_univ_two, hδ_pos.ne']
  have hΔG_inv : ΔG⁻¹ = Matrix.diagonal ![δ⁻¹, 1] := by
    dsimp only [ΔG]
    rw [diagonal_fin_two_inv hδ_pos.ne' one_ne_zero, inv_one]
  have hΔG_tikh0 : ΔG.tikhonovMatrix 0 = Matrix.diagonal ![δ⁻¹, 1] := by
    rw [Matrix.tikhonovMatrix_def]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    dsimp only [ΔG]
    rw [diagonal_fin_two_conjTranspose, zero_smul, add_zero, diagonal_fin_two_mul, mul_one,
      diagonal_fin_two_inv (mul_ne_zero hδ_pos.ne' hδ_pos.ne') one_ne_zero,
      diagonal_fin_two_mul, mul_inv_rev, inv_mul_cancel_right₀ hδ_pos.ne', inv_one, mul_one]
  have hdiag_step : -1 + (1 + δ) * δ⁻¹ = M := by
    rw [show δ = M⁻¹ from rfl, inv_inv]
    field_simp [hM_pos.ne']
    ring
  have htikh_eq : tikhonovAAOperator ΔU ΔG 1 1 0 = Matrix.diagonal ![M, 0] := by
    rw [tikhonovAAOperator_def, hΔG_tikh0]
    dsimp only [ΔU, ΔG]
    rw [one_smul, Matrix.one_mul, diagonal_fin_two_add, zero_add, diagonal_fin_two_mul, mul_one,
      diagonal_fin_two_one, diagonal_fin_two_smul, diagonal_fin_two_add, neg_mul, one_mul,
      hdiag_step, neg_add_cancel]
  have hqr_eq : qrAAOperator ΔU ΔG 1 ΔG 1 1 = Matrix.diagonal ![M, 0] := by
    rw [qrAAOperator_def, Matrix.transpose_one, Matrix.mul_one, hΔG_inv]
    dsimp only [ΔU, ΔG]
    rw [one_smul, Matrix.one_mul, diagonal_fin_two_add, zero_add, diagonal_fin_two_mul, mul_one,
      diagonal_fin_two_one, diagonal_fin_two_smul, diagonal_fin_two_add, neg_mul, one_mul,
      hdiag_step, neg_add_cancel]
  have hnorm_U : ‖ΔU‖ = 1 :=
    l2_opNorm_diagonal_fin_two_nonneg zero_le_one le_rfl zero_le_one
  have hnorm_G : ‖ΔG‖ = 1 := by
    rw [show ΔG = Matrix.diagonal ![δ, 1] from rfl, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      fin_cases i <;> simp [Real.norm_eq_abs, abs_of_pos hδ_pos, hδ_le_one])
      (by simpa using norm_le_pi_norm ![δ, 1] 1)
  have hnorm_diag : ‖Matrix.diagonal ![M, (0 : ℝ)]‖ = M :=
    l2_opNorm_diagonal_fin_two_nonneg hM_pos.le le_rfl hM_pos.le
  have hC_lt_M : C < M := by have := le_max_left C 1; linarith
  refine ⟨ΔU, ΔG, hunit, Matrix.isUnitaryCols_one, hnorm_U, hnorm_G, ?_, ?_⟩
  · rwa [htikh_eq, hnorm_diag]
  · rwa [hqr_eq, hnorm_diag]

/-- Unbounded growth when `ΔU` is large relative to `ΔG` without filtering (even at fixed `η = 1`):
for every bound `C : ℝ`, there exists `ΔU : Matrix (Fin 2) (Fin 2) ℝ` such that
`C < ‖tikhonovAAOperator ΔU 1 1 0 1‖`. -/
theorem exists_tikhonovAAOperator_unfiltered_unbounded_fin_two (C : ℝ) :
    ∃ ΔU : Matrix (Fin 2) (Fin 2) ℝ,
      open scoped Matrix.Norms.L2Operator in
      C < ‖tikhonovAAOperator ΔU 1 1 0 1‖ := by
  open scoped Matrix.Norms.L2Operator in
  set M : ℝ := max C 0 + 1
  have hM_pos : 0 < M := by have := le_max_right C 0; linarith
  let ΔU : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2 * M, 0]
  have htikh1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).tikhonovMatrix 1 =
      Matrix.diagonal ![(2 : ℝ)⁻¹, (2 : ℝ)⁻¹] := by
    rw [Matrix.tikhonovMatrix_def]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.mul_one, one_smul, diagonal_fin_two_one,
      diagonal_fin_two_add, show (1 : ℝ) + 1 = 2 by norm_num,
      diagonal_fin_two_inv two_ne_zero two_ne_zero]
  have hH_eq : tikhonovAAOperator ΔU 1 1 0 1 = Matrix.diagonal ![M, 0] := by
    rw [tikhonovAAOperator_zero_beta, htikh1]
    dsimp only [ΔU]
    rw [diagonal_fin_two_mul, zero_mul, show 2 * M * (2 : ℝ)⁻¹ = M by ring]
  refine ⟨ΔU, ?_⟩
  rw [hH_eq, l2_opNorm_diagonal_fin_two_nonneg hM_pos.le le_rfl hM_pos.le]
  have := le_max_left C 0
  linarith

end Witnesses

end Optimization
