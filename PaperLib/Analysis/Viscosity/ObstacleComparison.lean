/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Viscosity.ObstacleHJB
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Comparison Principles and Uniqueness for Obstacle Hamilton–Jacobi Equations

Variable-doubling comparison principles and uniqueness theorems on `EuclideanSpace ℝ (Fin d)` for
continuous viscosity solutions with at most linear growth of both stationary discounted and
terminal-value evolutionary first-order obstacle Hamilton–Jacobi equations:

1. **Stationary discounted obstacle comparison**:
   `HamiltonJacobi.le_of_isStationaryObstacleHJSolutionOn` and
   `HamiltonJacobi.eq_of_isStationaryObstacleHJSolutionOn` under linear spatial growth in
   momentum (`|H x p - H x q| ≤ (C₁ + L₁ ‖x‖) ‖p - q‖` with `L₁ < lam`).
2. **Evolutionary terminal-value obstacle comparison**:
   `HamiltonJacobi.le_of_isEvolutiveObstacleHJSolutionOn` and
   `HamiltonJacobi.eq_of_isEvolutiveObstacleHJSolutionOn` under linear spatial growth in momentum
   (`|H x p - H x q| ≤ C₁ (1 + ‖x‖) ‖p - q‖`).
3. **Non-vacuity witnesses**: positive and negative witnesses on `EuclideanSpace ℝ (Fin 1)`
   (`HamiltonJacobi.witness_stationaryObstacleHJ_fin1`,
   `HamiltonJacobi.witness_stationaryObstacleHJ_linearGrowth_fin1`,
   `HamiltonJacobi.witness_evolutiveObstacleHJ_fin1`).

## Main declarations

* `HamiltonJacobi.le_of_isStationaryObstacleHJSolutionOn`,
  `HamiltonJacobi.eq_of_isStationaryObstacleHJSolutionOn`.
* `HamiltonJacobi.le_of_isEvolutiveObstacleHJSolutionOn`,
  `HamiltonJacobi.eq_of_isEvolutiveObstacleHJSolutionOn`.
* `HamiltonJacobi.witness_stationaryObstacleHJ_fin1`,
  `HamiltonJacobi.witness_stationaryObstacleHJ_linearGrowth_fin1`,
  `HamiltonJacobi.witness_evolutiveObstacleHJ_fin1`.

## References

* Achraf Bouhmady, Mustapha Serhani, Nadia Raissi, *Dynamic Decision Modeling for Viable Short
  and Long Term Production Policies: An HJB Approach*, arXiv:2509.12205 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient

namespace HamiltonJacobi

section ComparisonHelpers

private lemma hasFDerivAt_one_add_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x : E) :
    HasFDerivAt (fun z : E ↦ (1 : ℝ) + ‖z‖ ^ 2) ((toDual ℝ E) ((2 : ℝ) • x)) x := by
  have hg : HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2) ((toDual ℝ E) ((2 : ℝ) • x)) x := by
    simpa only [sub_zero] using (TauCeti.hasGradientAt_norm_sq_sub (0 : E) x).hasFDerivAt
  exact ((hasFDerivAt_const (1 : ℝ) x).fun_add hg).congr_fderiv (by simp)

private lemma contDiff_one_add_norm_sq_rpow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (q : ℝ) :
    ContDiff ℝ ⊤ (fun x : E ↦ ((1 : ℝ) + ‖x‖ ^ 2) ^ q) :=
  ContDiff.rpow_const_of_ne (contDiff_const.add (contDiff_norm_sq ℝ)) fun _ ↦ by positivity

private lemma gradient_quad_sub_add_rpow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c α ε p : ℝ) (x₀ y₀ : E) :
    gradient (fun x : E ↦ c + (α / 2) * ‖x - y₀‖ ^ 2 + ε * (1 + ‖x‖ ^ 2) ^ (p / 2)) x₀ =
      α • (x₀ - y₀) + (ε * p * (1 + ‖x₀‖ ^ 2) ^ (p / 2 - 1)) • x₀ := by
  have hg1 := (TauCeti.hasGradientAt_norm_sq_sub y₀ x₀).hasFDerivAt
  have hr : HasDerivAt (fun r : ℝ ↦ r ^ (p / 2))
      ((p / 2) * (1 + ‖x₀‖ ^ 2) ^ (p / 2 - 1)) (1 + ‖x₀‖ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl (by positivity : (1 : ℝ) + ‖x₀‖ ^ 2 ≠ 0))
  have hg2 := hr.comp_hasFDerivAt x₀ (hasFDerivAt_one_add_norm_sq x₀)
  change HasFDerivAt (fun z : E ↦ (1 + ‖z‖ ^ 2) ^ (p / 2)) _ x₀ at hg2
  have hf := ((hasFDerivAt_const c x₀).fun_add (hg1.const_mul (α / 2))).fun_add (hg2.const_mul ε)
  rw [hf.hasGradientAt.gradient]
  simp only [map_add, zero_add, map_smul, LinearIsometryEquiv.symm_apply_apply]
  module

private lemma gradient_sub_quad_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c α : ℝ) (x₀ y₀ : E) :
    gradient (fun y : E ↦ c - (α / 2) * ‖x₀ - y‖ ^ 2) y₀ = α • (x₀ - y₀) := by
  have hg1 : HasFDerivAt (fun y : E ↦ ‖x₀ - y‖ ^ 2)
      ((toDual ℝ E) ((2 : ℝ) • (y₀ - x₀))) y₀ := by
    simpa only [norm_sub_rev] using (TauCeti.hasGradientAt_norm_sq_sub x₀ y₀).hasFDerivAt
  have hf := (hasFDerivAt_const c y₀).fun_sub (hg1.const_mul (α / 2))
  rw [hf.hasGradientAt.gradient]
  simp only [map_sub, zero_sub, map_neg, map_smul, LinearIsometryEquiv.symm_apply_apply]
  module

private lemma contDiff_quad_sub_add_rpow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c α ε p : ℝ) (y₀ : E) :
    ContDiff ℝ ⊤ (fun x : E ↦ c + (α / 2) * ‖x - y₀‖ ^ 2 + ε * (1 + ‖x‖ ^ 2) ^ (p / 2)) :=
  (contDiff_const.add
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))).add
    (contDiff_const.mul (contDiff_one_add_norm_sq_rpow (p / 2)))

private lemma contDiff_sub_quad_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c α : ℝ) (x₀ : E) :
    ContDiff ℝ ⊤ (fun y : E ↦ c - (α / 2) * ‖x₀ - y‖ ^ 2) :=
  contDiff_const.sub
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_const.sub contDiff_id)))

private lemma coercive_rpow_neg {M ε p R a nx ny nd : ℝ}
    (hM : 0 ≤ M) (hε : 0 < ε) (hp1 : 1 < p) (hnx : 0 ≤ nx) (hnd : 0 ≤ nd)
    (hy_le : ny ≤ nx + nd) (ha : 1 ≤ a)
    (hR1 : 12 * M + 8 ≤ R / 2)
    (hR2 : (4 * M + M ^ 2 + 4) / ε + 2 ≤ (R / 2) ^ (p - 1))
    (hnot : ¬ (nx ≤ R ∧ ny ≤ R)) :
    M * (2 + nx + ny) - (a / 2) * nd ^ 2 - ε * (1 + nx ^ 2) ^ (p / 2) < 0 := by
  have hquad_d : M * nd - (a / 2) * nd ^ 2 ≤ M ^ 2 / 2 := by
    nlinarith [sq_nonneg (nd - M), sq_nonneg nd]
  by_cases hx_half : R / 2 < nx
  · have hrpow_ge : (4 * M + M ^ 2 + 4) / ε + 2 ≤ nx ^ (p - 1) :=
      hR2.trans (Real.rpow_le_rpow (by linarith) hx_half.le (sub_pos.mpr hp1).le)
    have h1 : 4 * M + M ^ 2 + 4 ≤ ε * nx ^ (p - 1) := by
      have hdiv := (div_le_iff₀ hε).mp (show (4 * M + M ^ 2 + 4) / ε ≤ nx ^ (p - 1) by linarith)
      linarith
    have hmul_p : nx * nx ^ (p - 1) = nx ^ p := by
      have hx_pos : 0 < nx := lt_of_le_of_lt (by linarith) hx_half
      calc nx * nx ^ (p - 1) = nx ^ (1 : ℝ) * nx ^ (p - 1) := by rw [Real.rpow_one]
        _ = nx ^ (1 + (p - 1)) := (Real.rpow_add hx_pos 1 (p - 1)).symm
        _ = nx ^ p := by ring_nf
    have hp_le : nx ^ p ≤ (1 + nx ^ 2) ^ (p / 2) := by
      have hsq : nx ^ p = (nx ^ 2) ^ (p / 2) := by
        rw [← Real.rpow_natCast nx 2, ← Real.rpow_mul hnx, Nat.cast_ofNat,
          mul_div_cancel₀ p two_ne_zero]
      rw [hsq]
      exact Real.rpow_le_rpow (sq_nonneg nx) (by linarith) (by linarith)
    have hnx_gt1 : 1 < nx := by linarith
    have h2 : (4 * M + M ^ 2 + 4) * nx ≤ ε * (1 + nx ^ 2) ^ (p / 2) := by
      calc (4 * M + M ^ 2 + 4) * nx ≤ (ε * nx ^ (p - 1)) * nx := by gcongr
        _ = ε * (nx * nx ^ (p - 1)) := by ring
        _ = ε * nx ^ p := by rw [hmul_p]
        _ ≤ ε * (1 + nx ^ 2) ^ (p / 2) := by gcongr
    have h3 : M * (2 + 2 * nx) + M ^ 2 / 2 < (4 * M + M ^ 2 + 4) * nx := by
      nlinarith
    linarith [mul_le_mul_of_nonneg_left (show 2 + nx + ny ≤ 2 + 2 * nx + nd by linarith) hM]
  · push Not at hx_half
    have hR_pos : 0 < R := by linarith
    have hyR : R < ny := by
      by_contra hy_le_R; push Not at hy_le_R; exact hnot ⟨by linarith, hy_le_R⟩
    have hnd_gt : R / 2 < nd := by linarith
    have hnd_large : 12 * M + 8 < nd := by linarith
    have hlin : M * (2 + nx + ny) ≤ M * (2 + 3 * nd) :=
      mul_le_mul_of_nonneg_left (by linarith) hM
    have hsq : M * (2 + 3 * nd) < (a / 2) * nd ^ 2 := by nlinarith [sq_nonneg nd]
    have heps_nn : 0 ≤ ε * (1 + nx ^ 2) ^ (p / 2) := by positivity
    linarith

private lemma coercive_quad_neg {M ε R a nx ny nd : ℝ}
    (hM : 0 ≤ M) (hε : 0 < ε) (hnx : 0 ≤ nx) (hnd : 0 ≤ nd)
    (hy_le : ny ≤ nx + nd) (ha : 1 ≤ a)
    (hR : max (12 * M + 8) ((4 * M + M ^ 2 + 4) / ε + 2) ≤ R / 2)
    (hnot : ¬ (nx ≤ R ∧ ny ≤ R)) :
    M * (2 + nx + ny) - (a / 2) * nd ^ 2 - ε * (1 + nx ^ 2) < 0 := by
  simpa using coercive_rpow_neg hM hε (by norm_num : (1 : ℝ) < 2) hnx hnd hy_le ha
    (le_trans (le_max_left _ _) hR)
    (by rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]; exact le_trans (le_max_right _ _) hR)
    hnot

private lemma stationary_absorption_bound {lam p C₀ L₁' : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 3 / 2) (hC₀ : 0 ≤ C₀) (hL₁' : 0 ≤ L₁') (hpL : p * L₁' < lam) :
    ∃ A ≥ 0, ∀ {E : Type*} [NormedAddCommGroup E] (x : E),
      (C₀ + L₁' * ‖x‖) * (p * (1 + ‖x‖ ^ 2) ^ (p / 2 - 1) * ‖x‖) ≤
        ((lam + p * L₁') / 2) * (1 + ‖x‖ ^ 2) ^ (p / 2) + A := by
  set δ : ℝ := (lam - p * L₁') / (2 * (p * C₀ + 1))
  have hδ : 0 < δ := div_pos (sub_pos.mpr hpL) (by positivity)
  refine ⟨p * C₀ / δ, by positivity, fun {E} _ x ↦ ?_⟩
  have h1x_pos : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  have h1x_ge1 : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
  have hr_eq : ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ 2 := by linarith
  have hL_term : L₁' * ‖x‖ * (p * (1 + ‖x‖ ^ 2) ^ (p / 2 - 1) * ‖x‖) ≤
      (p * L₁') * (1 + ‖x‖ ^ 2) ^ (p / 2) := by
    have hrpow : (1 + ‖x‖ ^ 2) ^ (p / 2 - 1) * (1 + ‖x‖ ^ 2) = (1 + ‖x‖ ^ 2) ^ (p / 2) := by
      conv_rhs => rw [show p / 2 = (p / 2 - 1) + 1 by ring]
      exact (Real.rpow_add_one h1x_pos.ne' (p / 2 - 1)).symm
    calc L₁' * ‖x‖ * (p * (1 + ‖x‖ ^ 2) ^ (p / 2 - 1) * ‖x‖)
        = (p * L₁') * ((1 + ‖x‖ ^ 2) ^ (p / 2 - 1) * ‖x‖ ^ 2) := by ring
      _ ≤ (p * L₁') * ((1 + ‖x‖ ^ 2) ^ (p / 2 - 1) * (1 + ‖x‖ ^ 2)) := by
          gcongr
      _ = (p * L₁') * (1 + ‖x‖ ^ 2) ^ (p / 2) := by rw [hrpow]
  have hnx_le : ‖x‖ ≤ (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le hr_eq
  have hrpow_half : (1 + ‖x‖ ^ 2) ^ (p / 2 - 1) * (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) =
      (1 + ‖x‖ ^ 2) ^ ((p - 1) / 2) := by
    rw [← Real.rpow_add h1x_pos]; ring_nf
  have hC_step : C₀ * (p * (1 + ‖x‖ ^ 2) ^ (p / 2 - 1) * ‖x‖) ≤
      (p * C₀) * (1 + ‖x‖ ^ 2) ^ ((p - 1) / 2) := by
    calc C₀ * (p * (1 + ‖x‖ ^ 2) ^ (p / 2 - 1) * ‖x‖)
        = (p * C₀) * ((1 + ‖x‖ ^ 2) ^ (p / 2 - 1) * ‖x‖) := by ring
      _ ≤ (p * C₀) * ((1 + ‖x‖ ^ 2) ^ (p / 2 - 1) * (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ)) := by
          gcongr
      _ = (p * C₀) * (1 + ‖x‖ ^ 2) ^ ((p - 1) / 2) := by rw [hrpow_half]
  have hC_term : (p * C₀) * (1 + ‖x‖ ^ 2) ^ ((p - 1) / 2) ≤
      ((lam - p * L₁') / 2) * (1 + ‖x‖ ^ 2) ^ (p / 2) + p * C₀ / δ := by
    by_cases hbig : 1 ≤ δ * (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ)
    · have hmul : (1 + ‖x‖ ^ 2) ^ ((p - 1) / 2) ≤ δ * (1 + ‖x‖ ^ 2) ^ (p / 2) := by
        calc (1 + ‖x‖ ^ 2) ^ ((p - 1) / 2)
            ≤ (δ * (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ)) * (1 + ‖x‖ ^ 2) ^ ((p - 1) / 2) :=
              le_mul_of_one_le_left (by positivity) hbig
          _ = δ * ((1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) * (1 + ‖x‖ ^ 2) ^ ((p - 1) / 2)) := by ring
          _ = δ * (1 + ‖x‖ ^ 2) ^ (p / 2) := by
              rw [← Real.rpow_add h1x_pos]; ring_nf
      have hδ_le : p * C₀ * δ ≤ (lam - p * L₁') / 2 := by
        dsimp only [δ]
        have hpos : 0 < p * C₀ + 1 := by positivity
        calc p * C₀ * ((lam - p * L₁') / (2 * (p * C₀ + 1)))
            ≤ (p * C₀ + 1) * ((lam - p * L₁') / (2 * (p * C₀ + 1))) := by gcongr; linarith
          _ = (lam - p * L₁') / 2 := by field_simp
      have hnn : 0 ≤ p * C₀ / δ := by positivity
      calc (p * C₀) * (1 + ‖x‖ ^ 2) ^ ((p - 1) / 2)
          ≤ (p * C₀) * (δ * (1 + ‖x‖ ^ 2) ^ (p / 2)) := by gcongr
        _ = (p * C₀ * δ) * (1 + ‖x‖ ^ 2) ^ (p / 2) := by ring
        _ ≤ ((lam - p * L₁') / 2) * (1 + ‖x‖ ^ 2) ^ (p / 2) := by gcongr
        _ ≤ ((lam - p * L₁') / 2) * (1 + ‖x‖ ^ 2) ^ (p / 2) + p * C₀ / δ :=
            le_add_of_nonneg_right hnn
    · push Not at hbig
      have hr_le : (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) ≤ 1 / δ := (le_div_iff₀' hδ).mpr hbig.le
      have hexp : (1 + ‖x‖ ^ 2) ^ ((p - 1) / 2) ≤ (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1x_ge1 (by linarith)
      have h1 : (p * C₀) * (1 + ‖x‖ ^ 2) ^ ((p - 1) / 2) ≤ p * C₀ / δ := by
        calc (p * C₀) * (1 + ‖x‖ ^ 2) ^ ((p - 1) / 2)
            ≤ (p * C₀) * (1 / δ) := by gcongr; exact hexp.trans hr_le
          _ = p * C₀ / δ := by ring
      have h2 : 0 ≤ ((lam - p * L₁') / 2) * (1 + ‖x‖ ^ 2) ^ (p / 2) :=
        mul_nonneg (div_nonneg (sub_pos.mpr hpL).le two_pos.le) (by positivity)
      linarith
  have hsplit : (C₀ + L₁' * ‖x‖) * (p * (1 + ‖x‖ ^ 2) ^ (p / 2 - 1) * ‖x‖) =
      C₀ * (p * (1 + ‖x‖ ^ 2) ^ (p / 2 - 1) * ‖x‖) +
        L₁' * ‖x‖ * (p * (1 + ‖x‖ ^ 2) ^ (p / 2 - 1) * ‖x‖) := by ring
  linarith

private lemma tendsto_zero_of_succ_mul_sq_le {f : ℕ → ℝ} {C : ℝ}
    (hf_nonneg : ∀ n, 0 ≤ f n) (hbd : ∀ n : ℕ, ((n : ℝ) + 1) * f n ^ 2 ≤ C) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt ((max C 0 + 1) / δ ^ 2)
  rw [eventually_atTop]
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf_nonneg n)]
  by_contra hge
  push Not at hge
  have hn_ge : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hmul : max C 0 + 1 < ((n : ℝ) + 1) * δ ^ 2 :=
    (div_lt_iff₀ (sq_pos_of_pos hδ)).mp (by linarith)
  have hsq : δ ^ 2 ≤ f n ^ 2 := by nlinarith [hf_nonneg n]
  have hbd_n := hbd n
  have hC_le : C ≤ max C 0 := le_max_left C 0
  nlinarith

private lemma uniformContinuousOn_sub_tendsto {α : Type*} [PseudoMetricSpace α]
    {s : Set α} {f : α → ℝ} (hf : UniformContinuousOn f s)
    {x y : ℕ → α} (hx : ∀ n, x n ∈ s) (hy : ∀ n, y n ∈ s)
    (hdist : Tendsto (fun n ↦ dist (x n) (y n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ f (x n) - f (y n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds] at hdist ⊢
  intro η hη
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hf η hη
  filter_upwards [hdist δ hδ_pos] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hn
  rw [Real.dist_eq, sub_zero, ← Real.dist_eq]
  exact hδ (x n) (hx n) (y n) (hy n) hn

private lemma tendsto_doubling_err (L₀ C : ℝ) {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0))
    (hpen : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * d n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ L₀ * (1 + ((n : ℝ) + 1) * d n + C) * d n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦
      L₀ * d n + L₀ * (((n : ℝ) + 1) * d n ^ 2) + (L₀ * C) * d n) atTop (𝓝 0) := by
    simpa using ((hd.const_mul L₀).add (hpen.const_mul L₀)).add (hd.const_mul (L₀ * C))
  exact h1.congr fun n ↦ by ring

private lemma nonneg_stationary_bounds {E : Type*} [NormedAddCommGroup E]
    {H : E → E → ℝ} {L C₁ L₁ : ℝ}
    (hH_x : ∀ x y p, |H x p - H y p| ≤ L * (1 + ‖p‖) * ‖x - y‖)
    (hH_p : ∀ x p q, |H x p - H x q| ≤ (C₁ + L₁ * ‖x‖) * ‖p - q‖) :
    ∃ L₀ ≥ 0, ∃ C₀ ≥ 0, ∃ L₁' ≥ 0,
      L₁' ≤ max L₁ 0 ∧
      (∀ x y p, |H x p - H y p| ≤ L₀ * (1 + ‖p‖) * ‖x - y‖) ∧
      (∀ x p q, |H x p - H x q| ≤ (C₀ + L₁' * ‖x‖) * ‖p - q‖) :=
  ⟨max L 0, le_max_right _ _, max C₁ 0, le_max_right _ _, max L₁ 0, le_max_right _ _, le_rfl,
    fun x y p ↦ (hH_x x y p).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left L 0) (by positivity)) (norm_nonneg _)),
    fun x p q ↦ (hH_p x p q).trans (mul_le_mul_of_nonneg_right
      (add_le_add (le_max_left C₁ 0) (mul_le_mul_of_nonneg_right (le_max_left L₁ 0)
        (norm_nonneg _))) (norm_nonneg _))⟩

private lemma nonneg_evo_bounds {E : Type*} [NormedAddCommGroup E]
    {H : E → E → ℝ} {L C₁ : ℝ}
    (hH_x : ∀ x y p, |H x p - H y p| ≤ L * (1 + ‖p‖) * ‖x - y‖)
    (hH_p : ∀ x p q, |H x p - H x q| ≤ C₁ * (1 + ‖x‖) * ‖p - q‖) :
    ∃ L₀ ≥ 0, ∃ C₀ ≥ 0,
      (∀ x y p, |H x p - H y p| ≤ L₀ * (1 + ‖p‖) * ‖x - y‖) ∧
      (∀ x p q, |H x p - H x q| ≤ C₀ * (1 + ‖x‖) * ‖p - q‖) :=
  ⟨max L 0, le_max_right _ _, max C₁ 0, le_max_right _ _,
    fun x y p ↦ (hH_x x y p).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left L 0) (by positivity)) (norm_nonneg _)),
    fun x p q ↦ (hH_p x p q).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (by positivity)) (norm_nonneg _))⟩

private lemma exists_coercive_rpow_radius (M₀ ε p r₀ : ℝ) (hM₀ : 0 ≤ M₀) (hε : 0 < ε)
    (hp1 : 1 < p) :
    ∃ R, r₀ ≤ R ∧ 12 * M₀ + 8 ≤ R / 2 ∧
      (4 * M₀ + M₀ ^ 2 + 4) / ε + 2 ≤ (R / 2) ^ (p - 1) ∧ 0 < R := by
  set B₁ : ℝ := 12 * M₀ + 8
  set B₂ : ℝ := (4 * M₀ + M₀ ^ 2 + 4) / ε + 2
  have hB₁_pos : 0 < B₁ := by positivity
  have hB₂_pos : 0 < B₂ := by positivity
  set R_half : ℝ := max B₁ (B₂ ^ (p - 1)⁻¹)
  have hR_half_pos : 0 < R_half := lt_of_lt_of_le hB₁_pos (le_max_left _ _)
  set R : ℝ := max r₀ (2 * R_half)
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hRh_le : R_half ≤ R / 2 := by
    have : 2 * R_half ≤ R := le_max_right _ _
    linarith
  have hpow : B₂ ≤ R_half ^ (p - 1) := by
    have hp_ne : p - 1 ≠ 0 := (sub_pos.mpr hp1).ne'
    have hpow_eq : (B₂ ^ (p - 1)⁻¹) ^ (p - 1) = B₂ := by
      rw [← Real.rpow_mul hB₂_pos.le, inv_mul_cancel₀ hp_ne, Real.rpow_one]
    calc B₂ = (B₂ ^ (p - 1)⁻¹) ^ (p - 1) := hpow_eq.symm
      _ ≤ R_half ^ (p - 1) :=
          Real.rpow_le_rpow (by positivity) (le_max_right _ _) (sub_pos.mpr hp1).le
  exact ⟨R, le_max_left _ _, (le_max_left _ _).trans hRh_le,
    hpow.trans (Real.rpow_le_rpow hR_half_pos.le hRh_le (sub_pos.mpr hp1).le), hR_pos⟩

private lemma exists_coercive_radius (M₀ ε r₀ : ℝ) (hM₀ : 0 ≤ M₀) (hε : 0 < ε) :
    ∃ R, r₀ ≤ R ∧ max (12 * M₀ + 8) ((4 * M₀ + M₀ ^ 2 + 4) / ε + 2) ≤ R / 2 ∧ 0 < R := by
  obtain ⟨R, hr₀, h1, h2, hpos⟩ := exists_coercive_rpow_radius M₀ ε 2 r₀ hM₀ hε (by norm_num)
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at h2
  exact ⟨R, hr₀, max_le h1 h2, hpos⟩

private lemma contDiffAt_evo_test_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c α ε K T μ γ s₀ : ℝ) (y₀ : E) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) (x₀ : E) :
    ContDiffAt ℝ 1 (Function.uncurry fun t x ↦
      c + (α / 2) * ((t - s₀) ^ 2 + ‖x - y₀‖ ^ 2) +
        ε * Real.exp (K * (T - t)) * (1 + ‖x‖ ^ 2) + μ * (T - t) + γ / t) (t₀, x₀) := by
  have h1 : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ c + (α / 2) * ((q.1 - s₀) ^ 2 + ‖q.2 - y₀‖ ^ 2))
      (t₀, x₀) :=
    (contDiff_const.add (contDiff_const.mul
      (((contDiff_fst.sub contDiff_const).pow 2).add
        ((contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const))))).contDiffAt
  have h2 : ContDiffAt ℝ 1
      (fun q : ℝ × E ↦ ε * Real.exp (K * (T - q.1)) * (1 + ‖q.2‖ ^ 2)) (t₀, x₀) :=
    ((contDiff_const.mul
        (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_const.sub contDiff_fst)))).mul
      (contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_snd))).contDiffAt
  have h3 : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ μ * (T - q.1)) (t₀, x₀) :=
    (contDiff_const.mul (contDiff_const.sub contDiff_fst)).contDiffAt
  exact ((h1.add h2).add h3).add (contDiffAt_const.div contDiffAt_fst ht₀)

private lemma deriv_evo_test_sub {E : Type*} [NormedAddCommGroup E]
    (c α ε K T μ γ s₀ : ℝ) (y₀ x₀ : E) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    deriv (fun t ↦ c + (α / 2) * ((t - s₀) ^ 2 + ‖x₀ - y₀‖ ^ 2) +
      ε * Real.exp (K * (T - t)) * (1 + ‖x₀‖ ^ 2) + μ * (T - t) + γ / t) t₀ =
      α * (t₀ - s₀) - K * ε * Real.exp (K * (T - t₀)) * (1 + ‖x₀‖ ^ 2) - μ - γ / t₀ ^ 2 := by
  have hd_pow : HasDerivAt (fun t : ℝ ↦ (t - s₀) ^ 2) ((2 : ℝ) * (t₀ - s₀)) t₀ := by
    simpa using ((hasDerivAt_id' t₀).sub_const s₀).fun_pow 2
  have hd1 := (hasDerivAt_const t₀ c).fun_add ((hd_pow.add_const (‖x₀ - y₀‖ ^ 2)).const_mul (α / 2))
  have hd_exp : HasDerivAt (fun t ↦ Real.exp (K * (T - t)))
      (Real.exp (K * (T - t₀)) * (K * (0 - 1))) t₀ :=
    HasDerivAt.comp (h := fun t : ℝ ↦ K * (T - t)) t₀
      (Real.hasDerivAt_exp (K * (T - t₀)))
      (((hasDerivAt_const t₀ T).fun_sub (hasDerivAt_id' t₀)).const_mul K)
  have hd2 := (hd_exp.const_mul ε).mul_const (1 + ‖x₀‖ ^ 2)
  have hd3 := ((hasDerivAt_const t₀ T).fun_sub (hasDerivAt_id' t₀)).const_mul μ
  have hd4 : HasDerivAt (fun t ↦ γ / t) (γ * (-(t₀ ^ 2)⁻¹)) t₀ := by
    simpa only [div_eq_mul_inv] using (hasDerivAt_inv ht₀).const_mul γ
  have hsum := ((hd1.fun_add hd2).fun_add hd3).fun_add hd4
  rw [hsum.deriv]
  ring

private lemma gradient_evo_test_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c α ε K T μ γ t₀ s₀ : ℝ) (x₀ y₀ : E) :
    gradient (fun x : E ↦ c + (α / 2) * ((t₀ - s₀) ^ 2 + ‖x - y₀‖ ^ 2) +
      ε * Real.exp (K * (T - t₀)) * (1 + ‖x‖ ^ 2) + μ * (T - t₀) + γ / t₀) x₀ =
      α • (x₀ - y₀) + (2 * ε * Real.exp (K * (T - t₀))) • x₀ := by
  have heq : (fun x : E ↦ c + (α / 2) * ((t₀ - s₀) ^ 2 + ‖x - y₀‖ ^ 2) +
      ε * Real.exp (K * (T - t₀)) * (1 + ‖x‖ ^ 2) + μ * (T - t₀) + γ / t₀) =
      fun x : E ↦
        (c + (α / 2) * (t₀ - s₀) ^ 2 + μ * (T - t₀) + γ / t₀) +
          (α / 2) * ‖x - y₀‖ ^ 2 +
          (ε * Real.exp (K * (T - t₀))) * (1 + ‖x‖ ^ 2) ^ ((2 : ℝ) / 2) := by
    ext x
    rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    ring
  rw [heq, gradient_quad_sub_add_rpow]
  rw [show (2 : ℝ) / 2 - 1 = 0 by norm_num, Real.rpow_zero]
  module

private lemma contDiffAt_evo_test_sup {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c α γ t₀ : ℝ) (x₀ : E) {s₀ : ℝ} (hs₀ : s₀ ≠ 0) (y₀ : E) :
    ContDiffAt ℝ 1 (Function.uncurry fun s y ↦
      c - (α / 2) * ((t₀ - s) ^ 2 + ‖x₀ - y‖ ^ 2) - γ / s) (s₀, y₀) :=
  ((contDiff_const.sub (contDiff_const.mul
    (((contDiff_const.sub contDiff_fst).pow 2).add
      ((contDiff_norm_sq ℝ).comp (contDiff_const.sub contDiff_snd))))).contDiffAt).sub
    (contDiffAt_const.div contDiffAt_fst hs₀)

private lemma deriv_evo_test_sup {E : Type*} [NormedAddCommGroup E]
    (c α γ t₀ : ℝ) (x₀ y₀ : E) {s₀ : ℝ} (hs₀ : s₀ ≠ 0) :
    deriv (fun s ↦ c - (α / 2) * ((t₀ - s) ^ 2 + ‖x₀ - y₀‖ ^ 2) - γ / s) s₀ =
      α * (t₀ - s₀) + γ / s₀ ^ 2 := by
  have hd_pow : HasDerivAt (fun s : ℝ ↦ (t₀ - s) ^ 2) ((2 : ℝ) * (t₀ - s₀) * (-1)) s₀ := by
    simpa using ((hasDerivAt_const s₀ t₀).fun_sub (hasDerivAt_id' s₀)).fun_pow 2
  have hd1 := (hasDerivAt_const s₀ c).fun_sub ((hd_pow.add_const (‖x₀ - y₀‖ ^ 2)).const_mul (α / 2))
  have hd2 : HasDerivAt (fun s ↦ γ / s) (γ * (-(s₀ ^ 2)⁻¹)) s₀ := by
    simpa only [div_eq_mul_inv] using (hasDerivAt_inv hs₀).const_mul γ
  have hsub := hd1.fun_sub hd2
  rw [hsub.deriv]
  ring

private lemma gradient_evo_test_sup {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c α γ t₀ s₀ : ℝ) (x₀ y₀ : E) :
    gradient (fun y : E ↦ c - (α / 2) * ((t₀ - s₀) ^ 2 + ‖x₀ - y‖ ^ 2) - γ / s₀) y₀ =
      α • (x₀ - y₀) := by
  have heq : (fun y : E ↦ c - (α / 2) * ((t₀ - s₀) ^ 2 + ‖x₀ - y‖ ^ 2) - γ / s₀) =
      fun y : E ↦ (c - (α / 2) * (t₀ - s₀) ^ 2 - γ / s₀) - (α / 2) * ‖x₀ - y‖ ^ 2 := by
    ext y; ring
  rw [heq, gradient_sub_quad_sub]

end ComparisonHelpers

section StationaryComparison

private lemma stationary_step_contradiction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {lam L₀ C₀ L₁' p A_abs σ ε : ℝ}
    {H : E → E → ℝ} {g u w : E → ℝ} {x₀ y₀ : E} {n : ℕ}
    (hlam : 0 < lam) (hε : 0 < ε) (hσ : 0 < σ)
    (hp1 : 1 < p) (hpL_le : (lam + p * L₁') / 2 ≤ lam)
    (hH_x' : ∀ x y q, |H x q - H y q| ≤ L₀ * (1 + ‖q‖) * ‖x - y‖)
    (hH_p' : ∀ x p₁ p₂, |H x p₁ - H x p₂| ≤ (C₀ + L₁' * ‖x‖) * ‖p₁ - p₂‖)
    (habs : ∀ x : E, (C₀ + L₁' * ‖x‖) * (p * (1 + ‖x‖ ^ 2) ^ (p / 2 - 1) * ‖x‖) ≤
      ((lam + p * L₁') / 2) * (1 + ‖x‖ ^ 2) ^ (p / 2) + A_abs)
    (hε_rem : ε * A_abs ≤ lam * σ / 2)
    (hu_sub : IsStationaryObstacleHJSubsolutionOn lam H g Set.univ u)
    (hw_sup : IsStationaryObstacleHJSupersolutionOn lam H g Set.univ w)
    (hg_lt : g x₀ - g y₀ < σ)
    (herr_lt : L₀ * (1 + ((n : ℝ) + 1) * ‖x₀ - y₀‖) * ‖x₀ - y₀‖ < lam * σ / 2)
    (hΦ_ge : (3 / 2) * σ ≤ u x₀ - w y₀ - ε * (1 + ‖x₀‖ ^ 2) ^ (p / 2))
    (hmax_x : ∀ x, u x - w y₀ - (((n : ℝ) + 1) / 2) * ‖x - y₀‖ ^ 2 -
      ε * (1 + ‖x‖ ^ 2) ^ (p / 2) ≤
      u x₀ - w y₀ - (((n : ℝ) + 1) / 2) * ‖x₀ - y₀‖ ^ 2 - ε * (1 + ‖x₀‖ ^ 2) ^ (p / 2))
    (hmax_y : ∀ y, u x₀ - w y - (((n : ℝ) + 1) / 2) * ‖x₀ - y‖ ^ 2 -
      ε * (1 + ‖x₀‖ ^ 2) ^ (p / 2) ≤
      u x₀ - w y₀ - (((n : ℝ) + 1) / 2) * ‖x₀ - y₀‖ ^ 2 - ε * (1 + ‖x₀‖ ^ 2) ^ (p / 2)) :
    False := by
  let p_n : E := ((n : ℝ) + 1) • (x₀ - y₀) + (ε * p * (1 + ‖x₀‖ ^ 2) ^ (p / 2 - 1)) • x₀
  let q_n : E := ((n : ℝ) + 1) • (x₀ - y₀)
  let φ₁ : E → ℝ := fun x ↦
    u x₀ + (((n : ℝ) + 1) / 2) * (‖x - y₀‖ ^ 2 - ‖x₀ - y₀‖ ^ 2) +
      ε * ((1 + ‖x‖ ^ 2) ^ (p / 2) - (1 + ‖x₀‖ ^ 2) ^ (p / 2))
  let φ₂ : E → ℝ := fun y ↦
    w y₀ - (((n : ℝ) + 1) / 2) * (‖x₀ - y‖ ^ 2 - ‖x₀ - y₀‖ ^ 2)
  have hφ₁_touch : TauCeti.PDE.TouchesFromAboveOn Set.univ u φ₁ x₀ := by
    rw [TauCeti.PDE.touchesFromAboveOn_iff]
    refine ⟨Set.mem_univ _, by simp [φ₁], .of_forall fun x ↦ ?_⟩
    have hle := hmax_x x; dsimp only [φ₁] at hle ⊢; linarith
  have hφ₂_touch : TauCeti.PDE.TouchesFromBelowOn Set.univ w φ₂ y₀ := by
    rw [TauCeti.PDE.touchesFromBelowOn_iff]
    refine ⟨Set.mem_univ _, by simp [φ₂], .of_forall fun y ↦ ?_⟩
    have hle := hmax_y y; dsimp only [φ₂] at hle ⊢; linarith
  have hφ₁_eq : φ₁ = fun x ↦
      (u x₀ - (((n : ℝ) + 1) / 2) * ‖x₀ - y₀‖ ^ 2 - ε * (1 + ‖x₀‖ ^ 2) ^ (p / 2)) +
        (((n : ℝ) + 1) / 2) * ‖x - y₀‖ ^ 2 + ε * (1 + ‖x‖ ^ 2) ^ (p / 2) := by
    ext x; dsimp only [φ₁]; ring
  have hφ₂_eq : φ₂ = fun y ↦
      (w y₀ + (((n : ℝ) + 1) / 2) * ‖x₀ - y₀‖ ^ 2) - (((n : ℝ) + 1) / 2) * ‖x₀ - y‖ ^ 2 := by
    ext y; dsimp only [φ₂]; ring
  have hφ₁_cd : ContDiffAt ℝ 1 φ₁ x₀ := by
    rw [hφ₁_eq]
    exact ((contDiff_quad_sub_add_rpow _ ((n : ℝ) + 1) ε p y₀).contDiffAt).of_le (by simp)
  have hφ₂_cd : ContDiffAt ℝ 1 φ₂ y₀ := by
    rw [hφ₂_eq]
    exact ((contDiff_sub_quad_sub _ ((n : ℝ) + 1) x₀).contDiffAt).of_le (by simp)
  have hgrad₁ : gradient φ₁ x₀ = p_n := by
    rw [hφ₁_eq]; exact gradient_quad_sub_add_rpow _ ((n : ℝ) + 1) ε p x₀ y₀
  have hgrad₂ : gradient φ₂ y₀ = q_n := by
    rw [hφ₂_eq]; exact gradient_sub_quad_sub _ ((n : ℝ) + 1) x₀ y₀
  have hsub_ineq := (isStationaryObstacleHJSubsolutionOn_iff.mp hu_sub) x₀ φ₁ hφ₁_cd hφ₁_touch
  have hsup_ineq := (isStationaryObstacleHJSupersolutionOn_iff.mp hw_sup) y₀ φ₂ hφ₂_cd hφ₂_touch
  rw [hgrad₁] at hsub_ineq; rw [hgrad₂] at hsup_ineq
  have hw_ge_g : g y₀ ≤ w y₀ := by linarith [(le_min_iff.mp hsup_ineq).2]
  have hsup_pde : 0 ≤ lam * w y₀ + H y₀ q_n := (le_min_iff.mp hsup_ineq).1
  rcases min_le_iff.mp hsub_ineq with hpde | hobs
  · have hq_norm : ‖q_n‖ = ((n : ℝ) + 1) * ‖x₀ - y₀‖ := by
      dsimp only [q_n]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hpq_norm : ‖p_n - q_n‖ = ε * p * (1 + ‖x₀‖ ^ 2) ^ (p / 2 - 1) * ‖x₀‖ := by
      have hp_pos' : 0 < p := by linarith
      have hrpow_nn : 0 ≤ ε * p * (1 + ‖x₀‖ ^ 2) ^ (p / 2 - 1) := by positivity
      have : p_n - q_n = (ε * p * (1 + ‖x₀‖ ^ 2) ^ (p / 2 - 1)) • x₀ := by
        dsimp only [p_n, q_n]; abel
      rw [this, norm_smul, Real.norm_of_nonneg hrpow_nn]
    have hH_x_part : H y₀ q_n - H x₀ q_n ≤
        L₀ * (1 + ((n : ℝ) + 1) * ‖x₀ - y₀‖) * ‖x₀ - y₀‖ := by
      have h1 := hH_x' y₀ x₀ q_n
      rw [norm_sub_rev y₀ x₀, hq_norm] at h1
      exact (le_abs_self _).trans h1
    have hH_p_part : H x₀ q_n - H x₀ p_n ≤
        ε * (((lam + p * L₁') / 2) * (1 + ‖x₀‖ ^ 2) ^ (p / 2) + A_abs) := by
      have h2 := hH_p' x₀ q_n p_n
      rw [norm_sub_rev q_n p_n, hpq_norm] at h2
      have h2' : H x₀ q_n - H x₀ p_n ≤
          ε * ((C₀ + L₁' * ‖x₀‖) * (p * (1 + ‖x₀‖ ^ 2) ^ (p / 2 - 1) * ‖x₀‖)) :=
        (le_abs_self _).trans (h2.trans_eq (by ring))
      exact h2'.trans (mul_le_mul_of_nonneg_left (habs x₀) hε.le)
    have hH_diff : H y₀ q_n - H x₀ p_n <
        lam * σ / 2 + ε * (lam * (1 + ‖x₀‖ ^ 2) ^ (p / 2)) + lam * σ / 2 := by
      have htri : H y₀ q_n - H x₀ p_n = (H y₀ q_n - H x₀ q_n) + (H x₀ q_n - H x₀ p_n) := by ring
      have hmono : ε * (((lam + p * L₁') / 2) * (1 + ‖x₀‖ ^ 2) ^ (p / 2)) ≤
          ε * (lam * (1 + ‖x₀‖ ^ 2) ^ (p / 2)) := by
        have hr_nn : 0 ≤ (1 + ‖x₀‖ ^ 2) ^ (p / 2) := by positivity
        gcongr
      have hexpand : ε * (((lam + p * L₁') / 2) * (1 + ‖x₀‖ ^ 2) ^ (p / 2) + A_abs) =
          ε * (((lam + p * L₁') / 2) * (1 + ‖x₀‖ ^ 2) ^ (p / 2)) + ε * A_abs := by ring
      linarith
    have hlam_diff : (3 / 2) * (lam * σ) + ε * (lam * (1 + ‖x₀‖ ^ 2) ^ (p / 2)) ≤
        lam * u x₀ - lam * w y₀ := by
      have hmul := mul_le_mul_of_nonneg_left hΦ_ge hlam.le
      linarith
    have hpde' : lam * u x₀ + H x₀ p_n ≤ 0 := hpde
    have hlam_pde : lam * (u x₀ - w y₀) ≤ H y₀ q_n - H x₀ p_n := by linarith
    have hlamσ : 0 < lam * σ := mul_pos hlam hσ
    linarith [hlamσ]
  · have hu_le_g : u x₀ ≤ g x₀ := by linarith
    have heps_nn : 0 ≤ ε * (1 + ‖x₀‖ ^ 2) ^ (p / 2) := by positivity
    linarith

/-- **Comparison principle for stationary discounted obstacle Hamilton–Jacobi equations**:
on `EuclideanSpace ℝ (Fin d)`, if `lam > 0`, `H` has linear momentum growth
`|H x p - H x q| ≤ (C₁ + L₁ * ‖x‖) * ‖p - q‖` with `L₁ < lam` and linear spatial Lipschitz
growth `|H x p - H y p| ≤ L * (1 + ‖p‖) * ‖x - y‖`, `g, u, w` are continuous with linear growth
on `u, w`, `u` is a viscosity subsolution and `w` is a viscosity supersolution of
$\min(\lambda u + H(x, \nabla u),\, u - g) = 0$ on `Set.univ`, then `u x ≤ w x` everywhere. -/
theorem le_of_isStationaryObstacleHJSolutionOn {d : ℕ} {lam L C₁ L₁ M : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {g u w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hlam : 0 < lam)
    (hH_x : ∀ x y p, |H x p - H y p| ≤ L * (1 + ‖p‖) * ‖x - y‖)
    (hH_p : ∀ x p q, |H x p - H x q| ≤ (C₁ + L₁ * ‖x‖) * ‖p - q‖)
    (hL₁ : L₁ < lam)
    (hg_cont : Continuous g)
    (hu_cont : Continuous u)
    (hw_cont : Continuous w)
    (huw_growth : ∀ x, |u x| + |w x| ≤ M * (1 + ‖x‖))
    (hu_sub : IsStationaryObstacleHJSubsolutionOn lam H g Set.univ u)
    (hw_sup : IsStationaryObstacleHJSupersolutionOn lam H g Set.univ w) :
    ∀ x, u x ≤ w x := by
  let E := EuclideanSpace ℝ (Fin d)
  intro z₀
  by_contra hlt; push Not at hlt
  obtain ⟨σ, hσ, hσ_eq⟩ : ∃ σ > 0, u z₀ - w z₀ = 2 * σ :=
    ⟨(u z₀ - w z₀) / 2, half_pos (sub_pos.mpr hlt), by ring⟩
  obtain ⟨L₀, _, C₀, hC₀, L₁', hL₁'_nn, hL₁'_le, hH_x', hH_p'⟩ :=
    nonneg_stationary_bounds hH_x hH_p
  have hL₁'_lt : L₁' < lam := hL₁'_le.trans_lt (max_lt hL₁ hlam)
  set p : ℝ := 1 + min (1 / 2 : ℝ) ((lam - L₁') / (2 * (L₁' + 1)))
  have hp1 : 1 < p := by
    have hpos : 0 < min (1 / 2 : ℝ) ((lam - L₁') / (2 * (L₁' + 1))) :=
      lt_min (by norm_num) (div_pos (sub_pos.mpr hL₁'_lt) (by positivity))
    linarith
  have hp2 : p ≤ 3 / 2 := by
    have hle : min (1 / 2 : ℝ) ((lam - L₁') / (2 * (L₁' + 1))) ≤ 1 / 2 := min_le_left _ _
    linarith
  have hpL : p * L₁' < lam := by
    have hp_le : p - 1 ≤ (lam - L₁') / (2 * (L₁' + 1)) := by
      dsimp only [p]; linarith [min_le_right (1 / 2 : ℝ) ((lam - L₁') / (2 * (L₁' + 1)))]
    have hmul : (p - 1) * L₁' ≤ ((lam - L₁') / (2 * (L₁' + 1))) * L₁' :=
      mul_le_mul_of_nonneg_right hp_le hL₁'_nn
    have hstep : ((lam - L₁') / (2 * (L₁' + 1))) * L₁' < (lam - L₁') / 2 := by
      have hpos : 0 < L₁' + 1 := by positivity
      have hlam_diff : 0 < lam - L₁' := sub_pos.mpr hL₁'_lt
      have heq : ((lam - L₁') / (2 * (L₁' + 1))) * L₁' =
          ((lam - L₁') / 2) * (L₁' / (L₁' + 1)) := by
        field_simp
      rw [heq]
      calc ((lam - L₁') / 2) * (L₁' / (L₁' + 1))
          < ((lam - L₁') / 2) * 1 := by
            gcongr; rw [div_lt_one hpos]; linarith
        _ = (lam - L₁') / 2 := by ring
    linarith
  have hpL_le : (lam + p * L₁') / 2 ≤ lam := by linarith
  obtain ⟨A_abs, hA_nn, habs⟩ := stationary_absorption_bound hp1 hp2 hC₀ hL₁'_nn hpL
  obtain ⟨M₀, hM₀, huw_growth'⟩ : ∃ M₀ ≥ 0, ∀ x, |u x| + |w x| ≤ M₀ * (1 + ‖x‖) :=
    ⟨max M 0, le_max_right _ _, fun x ↦ (huw_growth x).trans
      (mul_le_mul_of_nonneg_right (le_max_left M 0) (by positivity))⟩
  obtain ⟨ε, hε, hε_z₀, hε_rem⟩ : ∃ ε > 0,
      ε * (1 + ‖z₀‖ ^ 2) ^ (p / 2) ≤ σ / 2 ∧ ε * A_abs ≤ lam * σ / 2 := by
    let D₁ : ℝ := 2 * (1 + ‖z₀‖ ^ 2) ^ (p / 2)
    let D₂ : ℝ := max (A_abs + 1) 1
    have hD₁ : 0 < D₁ := by positivity
    have hD₂ : 0 < D₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨min (σ / D₁) (lam * σ / (2 * D₂)), lt_min (by positivity) (by positivity), ?_, ?_⟩
    · have hle : min (σ / D₁) (lam * σ / (2 * D₂)) ≤ σ / D₁ := min_le_left _ _
      calc min (σ / D₁) (lam * σ / (2 * D₂)) * (1 + ‖z₀‖ ^ 2) ^ (p / 2)
          ≤ (σ / D₁) * (1 + ‖z₀‖ ^ 2) ^ (p / 2) := by gcongr
        _ = σ / 2 := by dsimp only [D₁]; field_simp
    · have hle : min (σ / D₁) (lam * σ / (2 * D₂)) ≤ lam * σ / (2 * D₂) := min_le_right _ _
      have hA_le : A_abs ≤ D₂ := (by linarith : A_abs ≤ A_abs + 1).trans (le_max_left _ _)
      calc min (σ / D₁) (lam * σ / (2 * D₂)) * A_abs
          ≤ (lam * σ / (2 * D₂)) * D₂ := mul_le_mul hle hA_le hA_nn (by positivity)
        _ = lam * σ / 2 := by field_simp
  obtain ⟨R, hR_z₀, hR1, hR2, hR_pos⟩ := exists_coercive_rpow_radius M₀ ε p ‖z₀‖ hM₀ hε hp1
  let Φ : ℕ → E → E → ℝ := fun n x y ↦
    u x - w y - (((n : ℝ) + 1) / 2) * ‖x - y‖ ^ 2 - ε * (1 + ‖x‖ ^ 2) ^ (p / 2)
  have hΦ_cont : ∀ n : ℕ, Continuous (fun q : E × E ↦ Φ n q.1 q.2) := fun n ↦ by
    have hu1 : Continuous (fun q : E × E ↦ u q.1) := hu_cont.comp continuous_fst
    have hw1 : Continuous (fun q : E × E ↦ w q.2) := hw_cont.comp continuous_snd
    have hpen : Continuous (fun q : E × E ↦ (((n : ℝ) + 1) / 2) * ‖q.1 - q.2‖ ^ 2) := by fun_prop
    have hrpow : Continuous (fun q : E × E ↦ ε * (1 + ‖q.1‖ ^ 2) ^ (p / 2)) :=
      continuous_const.mul
        ((contDiff_one_add_norm_sq_rpow (p / 2)).continuous.comp continuous_fst)
    exact ((hu1.sub hw1).sub hpen).sub hrpow
  let K_ball : Set (E × E) := Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) R
  have hK_compact : IsCompact K_ball :=
    (isCompact_closedBall (0 : E) R).prod (isCompact_closedBall (0 : E) R)
  have hz₀_K : (z₀, z₀) ∈ K_ball := by
    simp only [K_ball, Set.mem_prod, Metric.mem_closedBall, dist_zero_right]; exact ⟨hR_z₀, hR_z₀⟩
  have hΦ_z₀ : ∀ n : ℕ, (3 / 2) * σ ≤ Φ n z₀ z₀ := fun n ↦ by
    dsimp only [Φ]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero]
    linarith
  choose ps hps_K hps_max using fun n : ℕ ↦
    hK_compact.exists_isMaxOn ⟨(z₀, z₀), hz₀_K⟩ (hΦ_cont n).continuousOn
  let xs : ℕ → E := fun n ↦ (ps n).1
  let ys : ℕ → E := fun n ↦ (ps n).2
  have hxs_mem : ∀ n : ℕ, xs n ∈ Metric.closedBall (0 : E) R := fun n ↦ (hps_K n).1
  have hys_mem : ∀ n : ℕ, ys n ∈ Metric.closedBall (0 : E) R := fun n ↦ (hps_K n).2
  have hxs_bd : ∀ n : ℕ, ‖xs n‖ ≤ R := fun n ↦ by simpa [dist_zero_right] using hxs_mem n
  have hys_bd : ∀ n : ℕ, ‖ys n‖ ≤ R := fun n ↦ by simpa [dist_zero_right] using hys_mem n
  have hΦ_global : ∀ (n : ℕ) (x y : E), Φ n x y ≤ Φ n (xs n) (ys n) := fun n x y ↦ by
    by_cases hmem : (x, y) ∈ K_ball
    · exact @hps_max n (x, y) hmem
    · have hnot : ¬ (‖x‖ ≤ R ∧ ‖y‖ ≤ R) := fun hxy ↦ hmem
        ⟨by simpa [dist_zero_right] using hxy.1, by simpa [dist_zero_right] using hxy.2⟩
      have hy_le : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
        simpa only [sub_sub_cancel] using norm_sub_le x (x - y)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_pos n
      have h1 : u x - w y ≤ M₀ * (2 + ‖x‖ + ‖y‖) := by
        have hux := huw_growth' x; have hwy := huw_growth' y
        linarith [le_abs_self (u x), neg_le_abs (w y), abs_nonneg (w x), abs_nonneg (u y)]
      have hneg := coercive_rpow_neg hM₀ hε hp1 (norm_nonneg x) (norm_nonneg (x - y))
        hy_le hn1 hR1 hR2 hnot
      have hΦ_neg : Φ n x y < 0 := by dsimp only [Φ]; linarith
      exact hΦ_neg.le.trans (le_trans (by positivity) ((hΦ_z₀ n).trans (@hps_max n (z₀, z₀) hz₀_K)))
  have hpen_bd : ∀ n : ℕ, ((n : ℝ) + 1) * ‖xs n - ys n‖ ^ 2 ≤ 2 * (M₀ * (2 + 2 * R)) :=
    fun n ↦ by
      have hge := (hΦ_z₀ n).trans (hΦ_global n z₀ z₀)
      have hux := huw_growth' (xs n); have hwy := huw_growth' (ys n)
      have hM_mul : M₀ * (2 + ‖xs n‖ + ‖ys n‖) ≤ M₀ * (2 + 2 * R) :=
        mul_le_mul_of_nonneg_left (by linarith [hxs_bd n, hys_bd n]) hM₀
      have heps_nn : 0 ≤ ε * (1 + ‖xs n‖ ^ 2) ^ (p / 2) := by positivity
      dsimp only [Φ] at hge
      linarith [le_abs_self (u (xs n)), neg_le_abs (w (ys n)),
        abs_nonneg (w (xs n)), abs_nonneg (u (ys n))]
  have hdiff_tendsto : Tendsto (fun n : ℕ ↦ ‖xs n - ys n‖) atTop (𝓝 0) :=
    tendsto_zero_of_succ_mul_sq_le (fun _ ↦ norm_nonneg _) hpen_bd
  have hdist_tendsto : Tendsto (fun n : ℕ ↦ dist (xs n) (ys n)) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using hdiff_tendsto
  have hw_diff_tendsto : Tendsto (fun n : ℕ ↦ w (xs n) - w (ys n)) atTop (𝓝 0) :=
    uniformContinuousOn_sub_tendsto
      ((isCompact_closedBall (0 : E) R).uniformContinuousOn_of_continuous hw_cont.continuousOn)
      hxs_mem hys_mem hdist_tendsto
  have hg_diff_tendsto : Tendsto (fun n : ℕ ↦ g (xs n) - g (ys n)) atTop (𝓝 0) :=
    uniformContinuousOn_sub_tendsto
      ((isCompact_closedBall (0 : E) R).uniformContinuousOn_of_continuous hg_cont.continuousOn)
      hxs_mem hys_mem hdist_tendsto
  have hpen_tendsto : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * ‖xs n - ys n‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hw_diff_tendsto.const_mul 2) (fun _ ↦ by positivity) fun n ↦ ?_
    have hcomp := hΦ_global n (xs n) (xs n)
    dsimp only [Φ] at hcomp
    simp only [sub_self, norm_zero, sq, mul_zero, sub_zero] at hcomp
    linarith
  have hverr_tendsto := tendsto_doubling_err L₀ 0 hdiff_tendsto hpen_tendsto
  have hverr_tendsto' : Tendsto (fun n : ℕ ↦ L₀ * (1 + ((n : ℝ) + 1) * ‖xs n - ys n‖) *
      ‖xs n - ys n‖) atTop (𝓝 0) :=
    hverr_tendsto.congr fun n ↦ by simp only [add_zero]
  obtain ⟨n, hg_lt, herr_lt⟩ := ((hg_diff_tendsto.eventually (Iio_mem_nhds hσ)).and
    (hverr_tendsto'.eventually (Iio_mem_nhds (half_pos (mul_pos hlam hσ))))).exists
  have hΦ_ge : (3 / 2) * σ ≤ u (xs n) - w (ys n) - ε * (1 + ‖xs n‖ ^ 2) ^ (p / 2) := by
    have hge := (hΦ_z₀ n).trans (hΦ_global n z₀ z₀); dsimp only [Φ] at hge
    nlinarith [sq_nonneg ‖xs n - ys n‖]
  exact stationary_step_contradiction hlam hε hσ hp1 hpL_le hH_x' hH_p' habs hε_rem
    hu_sub hw_sup hg_lt herr_lt hΦ_ge (fun x ↦ hΦ_global n x (ys n)) (fun y ↦ hΦ_global n (xs n) y)

/-- **Uniqueness for stationary discounted obstacle Hamilton–Jacobi equations** on
`EuclideanSpace ℝ (Fin d)`. -/
theorem eq_of_isStationaryObstacleHJSolutionOn {d : ℕ} {lam L C₁ L₁ M : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {g u w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hlam : 0 < lam)
    (hH_x : ∀ x y p, |H x p - H y p| ≤ L * (1 + ‖p‖) * ‖x - y‖)
    (hH_p : ∀ x p q, |H x p - H x q| ≤ (C₁ + L₁ * ‖x‖) * ‖p - q‖)
    (hL₁ : L₁ < lam)
    (hg_cont : Continuous g)
    (hu_cont : Continuous u)
    (hw_cont : Continuous w)
    (huw_growth : ∀ x, |u x| + |w x| ≤ M * (1 + ‖x‖))
    (hu_sol : IsStationaryObstacleHJSolutionOn lam H g Set.univ u)
    (hw_sol : IsStationaryObstacleHJSolutionOn lam H g Set.univ w) :
    u = w := by
  ext x
  refine le_antisymm
    (le_of_isStationaryObstacleHJSolutionOn hlam hH_x hH_p hL₁ hg_cont hu_cont hw_cont huw_growth
      (isStationaryObstacleHJSolutionOn_iff.mp hu_sol).1
      (isStationaryObstacleHJSolutionOn_iff.mp hw_sol).2 x)
    (le_of_isStationaryObstacleHJSolutionOn hlam hH_x hH_p hL₁ hg_cont hw_cont hu_cont
      (fun y ↦ by rw [add_comm]; exact huw_growth y)
      (isStationaryObstacleHJSolutionOn_iff.mp hw_sol).1
      (isStationaryObstacleHJSolutionOn_iff.mp hu_sol).2 x)

end StationaryComparison

section EvolutiveComparison

private def evoPhi {E : Type*} [NormedAddCommGroup E] (u w : ℝ → E → ℝ)
    (T K ε μ γ : ℝ) (n : ℕ) (t s : ℝ) (x y : E) : ℝ :=
  u t x - w s y - (((n : ℝ) + 1) / 2) * ((t - s) ^ 2 + ‖x - y‖ ^ 2) -
    ε * Real.exp (K * (T - t)) * (1 + ‖x‖ ^ 2) - μ * (T - t) - γ / t - γ / s

private lemma evoPhi_continuousOn {E : Type*} [NormedAddCommGroup E] {u w : ℝ → E → ℝ}
    {T t_min R K ε μ γ : ℝ} (ht_min_pos : 0 < t_min)
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    (hw_cont : ContinuousOn (Function.uncurry w) (Set.Icc 0 T ×ˢ Set.univ)) (n : ℕ) :
    ContinuousOn
      (fun q : (ℝ × ℝ) × (E × E) ↦ evoPhi u w T K ε μ γ n q.1.1 q.1.2 q.2.1 q.2.2)
      ((Set.Icc t_min T ×ˢ Set.Icc t_min T) ×ˢ
        (Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) R)) := by
  let D : Set ((ℝ × ℝ) × (E × E)) :=
    (Set.Icc t_min T ×ˢ Set.Icc t_min T) ×ˢ
      (Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) R)
  have hu_c : ContinuousOn (fun q : (ℝ × ℝ) × (E × E) ↦ u q.1.1 q.2.1) D :=
    hu_cont.comp (continuous_fst.fst.prodMk continuous_snd.fst).continuousOn fun q hq ↦
      ⟨⟨ht_min_pos.le.trans hq.1.1.1, hq.1.1.2⟩, Set.mem_univ _⟩
  have hw_c : ContinuousOn (fun q : (ℝ × ℝ) × (E × E) ↦ w q.1.2 q.2.2) D :=
    hw_cont.comp (continuous_fst.snd.prodMk continuous_snd.snd).continuousOn fun q hq ↦
      ⟨⟨ht_min_pos.le.trans hq.1.2.1, hq.1.2.2⟩, Set.mem_univ _⟩
  have hpen_c : ContinuousOn (fun q : (ℝ × ℝ) × (E × E) ↦
      (((n : ℝ) + 1) / 2) * ((q.1.1 - q.1.2) ^ 2 + ‖q.2.1 - q.2.2‖ ^ 2)) D := by fun_prop
  have hexp_c : ContinuousOn (fun q : (ℝ × ℝ) × (E × E) ↦
      ε * Real.exp (K * (T - q.1.1)) * (1 + ‖q.2.1‖ ^ 2)) D := by fun_prop
  have hμ_c : ContinuousOn (fun q : (ℝ × ℝ) × (E × E) ↦ μ * (T - q.1.1)) D := by fun_prop
  have hγt_c : ContinuousOn (fun q : (ℝ × ℝ) × (E × E) ↦ γ / q.1.1) D :=
    continuousOn_const.div continuous_fst.fst.continuousOn fun q hq ↦
      (lt_of_lt_of_le ht_min_pos hq.1.1.1).ne'
  have hγs_c : ContinuousOn (fun q : (ℝ × ℝ) × (E × E) ↦ γ / q.1.2) D :=
    continuousOn_const.div continuous_fst.snd.continuousOn fun q hq ↦
      (lt_of_lt_of_le ht_min_pos hq.1.2.1).ne'
  exact (((((hu_c.sub hw_c).sub hpen_c).sub hexp_c).sub hμ_c).sub hγt_c).sub hγs_c

private lemma evoPhi_global_le {E : Type*} [NormedAddCommGroup E] {u w : ℝ → E → ℝ}
    {T M₀ K ε μ γ R t_min σ t₁ : ℝ} {z₀ : E} {n : ℕ}
    (hM₀ : 0 ≤ M₀) (hK_pos : 0 < K) (hε : 0 < ε) (hμ : 0 < μ) (hγ : 0 < γ) (hR_pos : 0 < R)
    (hR_half : max (12 * M₀ + 8) ((4 * M₀ + M₀ ^ 2 + 4) / ε + 2) ≤ R / 2)
    (ht_min_γ : t_min ≤ γ / (M₀ * (2 + 2 * R) + 1))
    (huw_growth' : ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x| + |w t x| ≤ M₀ * (1 + ‖x‖))
    (hσ : 0 < σ)
    {qs : (ℝ × ℝ) × (E × E)}
    (hq_init : (3 / 2) * σ ≤ evoPhi u w T K ε μ γ n t₁ t₁ z₀ z₀)
    (hq_max : evoPhi u w T K ε μ γ n t₁ t₁ z₀ z₀ ≤
      evoPhi u w T K ε μ γ n qs.1.1 qs.1.2 qs.2.1 qs.2.2)
    (hqs_D_max : ∀ q ∈ ((Set.Icc t_min T ×ˢ Set.Icc t_min T) ×ˢ
        (Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) R)),
      evoPhi u w T K ε μ γ n q.1.1 q.1.2 q.2.1 q.2.2 ≤
        evoPhi u w T K ε μ γ n qs.1.1 qs.1.2 qs.2.1 qs.2.2)
    {t s : ℝ} (ht : t ∈ Set.Ioc 0 T) (hs : s ∈ Set.Ioc 0 T) (x y : E) :
    evoPhi u w T K ε μ γ n t s x y ≤ evoPhi u w T K ε μ γ n qs.1.1 qs.1.2 qs.2.1 qs.2.2 := by
  by_cases hmem : ((t, s), (x, y)) ∈
      ((Set.Icc t_min T ×ˢ Set.Icc t_min T) ×ˢ
        (Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) R))
  · exact hqs_D_max ((t, s), (x, y)) hmem
  · have h1 : u t x - w s y ≤ M₀ * (2 + ‖x‖ + ‖y‖) := by
      have hut := huw_growth' t ⟨ht.1.le, ht.2⟩ x; have hws := huw_growth' s ⟨hs.1.le, hs.2⟩ y
      linarith [le_abs_self (u t x), neg_le_abs (w s y), abs_nonneg (w t x), abs_nonneg (u s y)]
    have hexp_ge1 : 1 ≤ Real.exp (K * (T - t)) :=
      Real.one_le_exp (mul_nonneg hK_pos.le (sub_nonneg.mpr ht.2))
    have hpen_t : 0 ≤ (((n : ℝ) + 1) / 2) * (t - s) ^ 2 := by positivity
    have hpen_x : 0 ≤ (((n : ℝ) + 1) / 2) * ‖x - y‖ ^ 2 := by positivity
    have hμ_nn : 0 ≤ μ * (T - t) := mul_nonneg hμ.le (sub_nonneg.mpr ht.2)
    have hγt_pos : 0 < γ / t := div_pos hγ ht.1
    have hγs_pos : 0 < γ / s := div_pos hγ hs.1
    have hpen_full : (((n : ℝ) + 1) / 2) * ((t - s) ^ 2 + ‖x - y‖ ^ 2) =
        (((n : ℝ) + 1) / 2) * (t - s) ^ 2 + (((n : ℝ) + 1) / 2) * ‖x - y‖ ^ 2 := by ring
    have hDen_pos : 0 < M₀ * (2 + 2 * R) + 1 := by positivity
    have hΦ_neg : evoPhi u w T K ε μ γ n t s x y < 0 := by
      rw [evoPhi]
      by_cases hxy : ‖x‖ ≤ R ∧ ‖y‖ ≤ R
      · have hB : u t x - w s y ≤ M₀ * (2 + 2 * R) := h1.trans
          (mul_le_mul_of_nonneg_left (by linarith [hxy.1, hxy.2]) hM₀)
        have hts_not : ¬ (t_min ≤ t ∧ t_min ≤ s) := fun hts_ge ↦
          hmem ⟨⟨⟨hts_ge.1, ht.2⟩, ⟨hts_ge.2, hs.2⟩⟩,
            ⟨by simpa [dist_zero_right] using hxy.1, by simpa [dist_zero_right] using hxy.2⟩⟩
        have heps_nn : 0 ≤ ε * Real.exp (K * (T - t)) * (1 + ‖x‖ ^ 2) := by positivity
        rcases not_and_or.mp hts_not with ht_lt | hs_lt
        · have hgt : M₀ * (2 + 2 * R) + 1 ≤ γ / t := by
            have hlt' : t < γ / (M₀ * (2 + 2 * R) + 1) := (lt_of_not_ge ht_lt).trans_le ht_min_γ
            have hmul := (lt_div_iff₀ hDen_pos).mp hlt'
            exact le_of_lt ((lt_div_iff₀ ht.1).mpr (by linarith))
          linarith
        · have hgs : M₀ * (2 + 2 * R) + 1 ≤ γ / s := by
            have hlt' : s < γ / (M₀ * (2 + 2 * R) + 1) := (lt_of_not_ge hs_lt).trans_le ht_min_γ
            have hmul := (lt_div_iff₀ hDen_pos).mp hlt'
            exact le_of_lt ((lt_div_iff₀ hs.1).mpr (by linarith))
          linarith
      · have hy_le : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
          simpa only [sub_sub_cancel] using norm_sub_le x (x - y)
        have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_pos n
        have hcoerc := coercive_quad_neg hM₀ hε (norm_nonneg x) (norm_nonneg (x - y))
          hy_le hn1 hR_half hxy
        have hexp_mono : ε * (1 + ‖x‖ ^ 2) ≤ ε * Real.exp (K * (T - t)) * (1 + ‖x‖ ^ 2) := by
          have h1x : 0 ≤ ε * (1 + ‖x‖ ^ 2) := by positivity
          calc ε * (1 + ‖x‖ ^ 2) = (ε * (1 + ‖x‖ ^ 2)) * 1 := by ring
            _ ≤ (ε * (1 + ‖x‖ ^ 2)) * Real.exp (K * (T - t)) :=
              mul_le_mul_of_nonneg_left hexp_ge1 h1x
            _ = ε * Real.exp (K * (T - t)) * (1 + ‖x‖ ^ 2) := by ring
        linarith
    exact hΦ_neg.le.trans (le_trans (by positivity) (hq_init.trans hq_max))

private lemma evo_eventually_interior_time {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {u w : ℝ → E → ℝ} {T t_min R K ε μ γ σ : ℝ}
    (ht_min_pos : 0 < t_min) (hε : 0 < ε) (hμ : 0 < μ) (hγ : 0 < γ)
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    (hw_cont : ContinuousOn (Function.uncurry w) (Set.Icc 0 T ×ˢ Set.univ))
    (hT_le : ∀ x, u T x ≤ w T x) (qs : ℕ → (ℝ × ℝ) × (E × E))
    (hqs_D : ∀ n, qs n ∈ ((Set.Icc t_min T ×ˢ Set.Icc t_min T) ×ˢ
      (Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) R)))
    (htdiff : Tendsto (fun n : ℕ ↦ |(qs n).1.1 - (qs n).1.2|) atTop (𝓝 0))
    (hxdiff : Tendsto (fun n : ℕ ↦ ‖(qs n).2.1 - (qs n).2.2‖) atTop (𝓝 0))
    (h_lb : ∀ n : ℕ, (3 / 2) * σ ≤
      evoPhi u w T K ε μ γ n (qs n).1.1 (qs n).1.2 (qs n).2.1 (qs n).2.2)
    (hσ : 0 < σ) :
    ∀ᶠ n : ℕ in atTop, (qs n).1.1 ∈ Set.Ioo 0 T ∧ (qs n).1.2 ∈ Set.Ioo 0 T := by
  let D : Set ((ℝ × ℝ) × (E × E)) := (Set.Icc t_min T ×ˢ Set.Icc t_min T) ×ˢ
    (Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) R)
  have hD_compact : IsCompact D := (isCompact_Icc.prod isCompact_Icc).prod
    ((isCompact_closedBall (0 : E) R).prod (isCompact_closedBall (0 : E) R))
  by_contra hnot_ev
  rw [Filter.not_eventually] at hnot_ev
  obtain ⟨φ, hφ_mono, hφ_bad⟩ := Filter.extraction_of_frequently_atTop hnot_ev
  obtain ⟨qstar, hqstar_D, ψ, hψ_mono, hψ_lim⟩ := hD_compact.tendsto_subseq fun k ↦ hqs_D (φ k)
  let idx : ℕ → ℕ := φ ∘ ψ
  have hidx_mono : StrictMono idx := hφ_mono.comp hψ_mono
  have hts_lim : Tendsto (fun k ↦ (qs (idx k)).1.1) atTop (𝓝 qstar.1.1) :=
    (continuous_fst.fst.continuousAt.tendsto).comp hψ_lim
  have hss_lim : Tendsto (fun k ↦ (qs (idx k)).1.2) atTop (𝓝 qstar.1.2) :=
    (continuous_fst.snd.continuousAt.tendsto).comp hψ_lim
  have hxs_lim : Tendsto (fun k ↦ (qs (idx k)).2.1) atTop (𝓝 qstar.2.1) :=
    (continuous_snd.fst.continuousAt.tendsto).comp hψ_lim
  have hys_lim : Tendsto (fun k ↦ (qs (idx k)).2.2) atTop (𝓝 qstar.2.2) :=
    (continuous_snd.snd.continuousAt.tendsto).comp hψ_lim
  have hts_eq_ss : qstar.1.1 = qstar.1.2 := sub_eq_zero.mp <| abs_eq_zero.mp <|
    tendsto_nhds_unique (hts_lim.sub hss_lim).abs (htdiff.comp hidx_mono.tendsto_atTop)
  have hxs_eq_ys : qstar.2.1 = qstar.2.2 := sub_eq_zero.mp <| norm_eq_zero.mp <|
    tendsto_nhds_unique (hxs_lim.sub hys_lim).norm (hxdiff.comp hidx_mono.tendsto_atTop)
  have hqstar_T : qstar.1.1 = T := by
    have hbad_k : ∀ k, (qs (idx k)).1.1 = T ∨ (qs (idx k)).1.2 = T := fun k ↦ by
      have hts_i := (hqs_D (idx k)).1.1; have hss_i := (hqs_D (idx k)).1.2
      by_contra hneither; push Not at hneither
      exact hφ_bad (ψ k) ⟨⟨ht_min_pos.trans_le hts_i.1, lt_of_le_of_ne hts_i.2 hneither.1⟩,
        ⟨ht_min_pos.trans_le hss_i.1, lt_of_le_of_ne hss_i.2 hneither.2⟩⟩
    have hprod_0 : Tendsto (fun k ↦ ((qs (idx k)).1.1 - T) * ((qs (idx k)).1.2 - T))
        atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (.of_forall fun k ↦ by rcases hbad_k k with hk | hk <;> simp [hk])
    have h0 := tendsto_nhds_unique ((hts_lim.sub_const T).mul (hss_lim.sub_const T)) hprod_0
    rw [← hts_eq_ss] at h0; exact sub_eq_zero.mp (mul_self_eq_zero.mp h0)
  have hu_lim : Tendsto (fun k ↦ u (qs (idx k)).1.1 (qs (idx k)).2.1) atTop
      (𝓝 (u qstar.1.1 qstar.2.1)) :=
    (hu_cont (qstar.1.1, qstar.2.1)
      ⟨⟨ht_min_pos.le.trans hqstar_D.1.1.1, hqstar_D.1.1.2⟩, Set.mem_univ _⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hts_lim.prodMk_nhds hxs_lim)
        (.of_forall fun k ↦
          ⟨⟨ht_min_pos.le.trans (hqs_D (idx k)).1.1.1, (hqs_D (idx k)).1.1.2⟩, Set.mem_univ _⟩))
  have hw_lim : Tendsto (fun k ↦ w (qs (idx k)).1.2 (qs (idx k)).2.2) atTop
      (𝓝 (w qstar.1.2 qstar.2.2)) :=
    (hw_cont (qstar.1.2, qstar.2.2)
      ⟨⟨ht_min_pos.le.trans hqstar_D.1.2.1, hqstar_D.1.2.2⟩, Set.mem_univ _⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hss_lim.prodMk_nhds hys_lim)
        (.of_forall fun k ↦
          ⟨⟨ht_min_pos.le.trans (hqs_D (idx k)).1.2.1, (hqs_D (idx k)).1.2.2⟩, Set.mem_univ _⟩))
  have hdiff_lim : Tendsto
      (fun k ↦ u (qs (idx k)).1.1 (qs (idx k)).2.1 - w (qs (idx k)).1.2 (qs (idx k)).2.2)
      atTop (𝓝 (u T qstar.2.1 - w T qstar.2.1)) := by
    simpa only [hqstar_T, ← hts_eq_ss, ← hxs_eq_ys] using hu_lim.sub hw_lim
  have hdiff_ge : ∀ k, (3 / 2) * σ ≤
      u (qs (idx k)).1.1 (qs (idx k)).2.1 - w (qs (idx k)).1.2 (qs (idx k)).2.2 := fun k ↦ by
    have hge := h_lb (idx k); rw [evoPhi] at hge
    have hexp_nn : 0 ≤ ε * Real.exp (K * (T - (qs (idx k)).1.1)) *
        (1 + ‖(qs (idx k)).2.1‖ ^ 2) := by positivity
    have hμ_nn : 0 ≤ μ * (T - (qs (idx k)).1.1) :=
      mul_nonneg hμ.le (sub_nonneg.mpr (hqs_D (idx k)).1.1.2)
    have hγt_nn : 0 ≤ γ / (qs (idx k)).1.1 :=
      div_nonneg hγ.le (ht_min_pos.le.trans (hqs_D (idx k)).1.1.1)
    have hγs_nn : 0 ≤ γ / (qs (idx k)).1.2 :=
      div_nonneg hγ.le (ht_min_pos.le.trans (hqs_D (idx k)).1.2.1)
    have hpen_nn : 0 ≤ (((idx k : ℝ) + 1) / 2) *
        (((qs (idx k)).1.1 - (qs (idx k)).1.2) ^ 2 +
          ‖(qs (idx k)).2.1 - (qs (idx k)).2.2‖ ^ 2) := by positivity
    linarith
  linarith [ge_of_tendsto hdiff_lim (.of_forall hdiff_ge), hT_le qstar.2.1]

private lemma evo_uniformContinuousOn_sub_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T t_min R : ℝ} (ht_min_pos : 0 < t_min)
    {w : ℝ → E → ℝ} (hw_cont : ContinuousOn (Function.uncurry w) (Set.Icc 0 T ×ˢ Set.univ))
    {ts ss : ℕ → ℝ} {xs ys : ℕ → E}
    (hts : ∀ n, ts n ∈ Set.Icc t_min T) (hss : ∀ n, ss n ∈ Set.Icc t_min T)
    (hxs : ∀ n, xs n ∈ Metric.closedBall (0 : E) R) (hys : ∀ n, ys n ∈ Metric.closedBall (0 : E) R)
    (htdiff : Tendsto (fun n : ℕ ↦ |ts n - ss n|) atTop (𝓝 0))
    (hxdiff : Tendsto (fun n : ℕ ↦ ‖xs n - ys n‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ w (ts n) (xs n) - w (ss n) (ys n)) atTop (𝓝 0) := by
  let S : Set (ℝ × E) := Set.Icc t_min T ×ˢ Metric.closedBall (0 : E) R
  have hS_compact : IsCompact S := isCompact_Icc.prod (isCompact_closedBall (0 : E) R)
  have hS_sub : S ⊆ Set.Icc 0 T ×ˢ Set.univ := fun q hq ↦
    ⟨⟨ht_min_pos.le.trans hq.1.1, hq.1.2⟩, Set.mem_univ _⟩
  have hw_uc : UniformContinuousOn (Function.uncurry w) S :=
    hS_compact.uniformContinuousOn_of_continuous (hw_cont.mono hS_sub)
  rw [Metric.tendsto_nhds] at htdiff hxdiff ⊢
  intro η hη
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hw_uc η hη
  filter_upwards [htdiff δ hδ_pos, hxdiff δ hδ_pos] with n htn hxn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at htn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hxn
  have hdist : dist (ts n, xs n) (ss n, ys n) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
    exact max_lt htn hxn
  rw [Real.dist_eq, sub_zero, ← Real.dist_eq]
  exact hδ (ts n, xs n) ⟨hts n, hxs n⟩ (ss n, ys n) ⟨hss n, hys n⟩ hdist

private lemma evo_step_contradiction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {H : E → E → ℝ} {g : E → ℝ} {u w : ℝ → E → ℝ}
    {T L₀ C₀ K ε μ γ σ t₀ s₀ : ℝ} {x₀ y₀ : E} {n : ℕ}
    (_hL₀ : 0 ≤ L₀) (hC₀ : 0 ≤ C₀) (hC₀_K : 3 * C₀ ≤ K) (hε : 0 < ε) (_hμ : 0 < μ)
    (hγ : 0 < γ) (hσ : 0 < σ)
    (hH_x' : ∀ x y p, |H x p - H y p| ≤ L₀ * (1 + ‖p‖) * ‖x - y‖)
    (hH_p' : ∀ x p q, |H x p - H x q| ≤ C₀ * (1 + ‖x‖) * ‖p - q‖)
    (hu_sub : IsEvolutiveObstacleHJSubsolutionOn H g (Set.Ioo 0 T) Set.univ u)
    (hw_sup : IsEvolutiveObstacleHJSupersolutionOn H g (Set.Ioo 0 T) Set.univ w)
    (ht₀ : t₀ ∈ Set.Ioo 0 T) (hs₀ : s₀ ∈ Set.Ioo 0 T)
    (hg_lt : g x₀ - g y₀ < σ)
    (herr_lt : L₀ * (1 + ((n : ℝ) + 1) * ‖x₀ - y₀‖) * ‖x₀ - y₀‖ < μ)
    (h_diff_ge : (3 / 2) * σ ≤ u t₀ x₀ - w s₀ y₀)
    (hmax_t : ∀ t ∈ Set.Ioo 0 T, ∀ x, evoPhi u w T K ε μ γ n t s₀ x y₀ ≤
      evoPhi u w T K ε μ γ n t₀ s₀ x₀ y₀)
    (hmax_s : ∀ s ∈ Set.Ioo 0 T, ∀ y, evoPhi u w T K ε μ γ n t₀ s x₀ y ≤
      evoPhi u w T K ε μ γ n t₀ s₀ x₀ y₀) : False := by
  have ht₀_ne0 : t₀ ≠ 0 := ht₀.1.ne'; have hs₀_ne0 : s₀ ≠ 0 := hs₀.1.ne'
  let p_n : E := ((n : ℝ) + 1) • (x₀ - y₀) + (2 * ε * Real.exp (K * (T - t₀))) • x₀
  let q_n : E := ((n : ℝ) + 1) • (x₀ - y₀)
  let c₁ : ℝ := u t₀ x₀ - (((n : ℝ) + 1) / 2) * ((t₀ - s₀) ^ 2 + ‖x₀ - y₀‖ ^ 2) -
    ε * Real.exp (K * (T - t₀)) * (1 + ‖x₀‖ ^ 2) - μ * (T - t₀) - γ / t₀
  let φ₁ : ℝ → E → ℝ := fun t x ↦
    c₁ + (((n : ℝ) + 1) / 2) * ((t - s₀) ^ 2 + ‖x - y₀‖ ^ 2) +
      ε * Real.exp (K * (T - t)) * (1 + ‖x‖ ^ 2) + μ * (T - t) + γ / t
  let c₂ : ℝ := w s₀ y₀ + (((n : ℝ) + 1) / 2) * ((t₀ - s₀) ^ 2 + ‖x₀ - y₀‖ ^ 2) + γ / s₀
  let φ₂ : ℝ → E → ℝ := fun s y ↦
    c₂ - (((n : ℝ) + 1) / 2) * ((t₀ - s) ^ 2 + ‖x₀ - y‖ ^ 2) - γ / s
  have hφ₁_touch : TauCeti.PDE.TouchesEvoFromAboveOn (Set.Ioo 0 T) Set.univ u φ₁ t₀ x₀ := by
    rw [TauCeti.PDE.touchesEvoFromAboveOn_iff]
    refine ⟨ht₀, Set.mem_univ _, by dsimp only [φ₁, c₁]; ring, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hle := hmax_t q.1 hq.1 q.2; rw [evoPhi, evoPhi] at hle; dsimp only [φ₁, c₁]; linarith
  have hφ₂_touch : TauCeti.PDE.TouchesEvoFromBelowOn (Set.Ioo 0 T) Set.univ w φ₂ s₀ y₀ := by
    rw [TauCeti.PDE.touchesEvoFromBelowOn_iff]
    refine ⟨hs₀, Set.mem_univ _, by dsimp only [φ₂, c₂]; ring, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hle := hmax_s q.1 hq.1 q.2; rw [evoPhi, evoPhi] at hle; dsimp only [φ₂, c₂]; linarith
  have hsub_ineq := (isEvolutiveObstacleHJSubsolutionOn_iff.mp hu_sub) t₀ x₀ φ₁
    (contDiffAt_evo_test_sub c₁ ((n : ℝ) + 1) ε K T μ γ s₀ y₀ ht₀_ne0 x₀) hφ₁_touch
  have hsup_ineq := (isEvolutiveObstacleHJSupersolutionOn_iff.mp hw_sup) s₀ y₀ φ₂
    (contDiffAt_evo_test_sup c₂ ((n : ℝ) + 1) γ t₀ x₀ hs₀_ne0 y₀) hφ₂_touch
  rw [deriv_evo_test_sub c₁ ((n : ℝ) + 1) ε K T μ γ s₀ y₀ x₀ ht₀_ne0,
    gradient_evo_test_sub c₁ ((n : ℝ) + 1) ε K T μ γ t₀ s₀ x₀ y₀] at hsub_ineq
  rw [deriv_evo_test_sup c₂ ((n : ℝ) + 1) γ t₀ x₀ y₀ hs₀_ne0,
    gradient_evo_test_sup c₂ ((n : ℝ) + 1) γ t₀ s₀ x₀ y₀] at hsup_ineq
  have hw_ge_g : g y₀ ≤ w s₀ y₀ := by linarith [(le_min_iff.mp hsup_ineq).2]
  have hsup_pde : 0 ≤ -(((n : ℝ) + 1) * (t₀ - s₀) + γ / s₀ ^ 2) + H y₀ q_n :=
    (le_min_iff.mp hsup_ineq).1
  rcases min_le_iff.mp hsub_ineq with hpde | hobs
  · have hq_norm : ‖q_n‖ = ((n : ℝ) + 1) * ‖x₀ - y₀‖ := by
      dsimp only [q_n]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hpq_norm : ‖p_n - q_n‖ = 2 * ε * Real.exp (K * (T - t₀)) * ‖x₀‖ := by
      have : p_n - q_n = (2 * ε * Real.exp (K * (T - t₀))) • x₀ := by dsimp only [p_n, q_n]; abel
      rw [this, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hH_x_part : H y₀ q_n - H x₀ q_n ≤
        L₀ * (1 + ((n : ℝ) + 1) * ‖x₀ - y₀‖) * ‖x₀ - y₀‖ := by
      have h1 := hH_x' y₀ x₀ q_n
      rw [norm_sub_rev y₀ x₀, hq_norm] at h1
      exact (le_abs_self _).trans h1
    have hH_p_part : H x₀ q_n - H x₀ p_n ≤
        2 * C₀ * (1 + ‖x₀‖) * ε * Real.exp (K * (T - t₀)) * ‖x₀‖ := by
      have h2 := hH_p' x₀ q_n p_n
      rw [norm_sub_rev q_n p_n, hpq_norm] at h2
      exact (le_abs_self _).trans (h2.trans_eq (by ring))
    have hK_absorb : 2 * C₀ * (1 + ‖x₀‖) * ε * Real.exp (K * (T - t₀)) * ‖x₀‖ ≤
        K * ε * Real.exp (K * (T - t₀)) * (1 + ‖x₀‖ ^ 2) := by
      have h1 : 2 * (1 + ‖x₀‖) * ‖x₀‖ ≤ 3 * (1 + ‖x₀‖ ^ 2) := by
        nlinarith [sq_nonneg (‖x₀‖ - 1), sq_nonneg ‖x₀‖]
      have hexp_pos : 0 ≤ ε * Real.exp (K * (T - t₀)) := by positivity
      calc 2 * C₀ * (1 + ‖x₀‖) * ε * Real.exp (K * (T - t₀)) * ‖x₀‖
          = (ε * Real.exp (K * (T - t₀))) * (C₀ * (2 * (1 + ‖x₀‖) * ‖x₀‖)) := by ring
        _ ≤ (ε * Real.exp (K * (T - t₀))) * (C₀ * (3 * (1 + ‖x₀‖ ^ 2))) := by gcongr
        _ = (ε * Real.exp (K * (T - t₀))) * ((3 * C₀) * (1 + ‖x₀‖ ^ 2)) := by ring
        _ ≤ (ε * Real.exp (K * (T - t₀))) * (K * (1 + ‖x₀‖ ^ 2)) := by gcongr
        _ = K * ε * Real.exp (K * (T - t₀)) * (1 + ‖x₀‖ ^ 2) := by ring
    have hH_diff : H y₀ q_n - H x₀ p_n <
        μ + K * ε * Real.exp (K * (T - t₀)) * (1 + ‖x₀‖ ^ 2) := by
      have htri : H y₀ q_n - H x₀ p_n = (H y₀ q_n - H x₀ q_n) + (H x₀ q_n - H x₀ p_n) := by ring
      linarith
    have hγt_sq : 0 ≤ γ / t₀ ^ 2 := by positivity
    have hγs_sq : 0 ≤ γ / s₀ ^ 2 := by positivity
    have hpde' : -(((n : ℝ) + 1) * (t₀ - s₀) -
        K * ε * Real.exp (K * (T - t₀)) * (1 + ‖x₀‖ ^ 2) - μ - γ / t₀ ^ 2) + H x₀ p_n ≤ 0 := by
      simpa only [p_n] using hpde
    have hsum_nonpos :
        (K * ε * Real.exp (K * (T - t₀)) * (1 + ‖x₀‖ ^ 2) + μ + γ / t₀ ^ 2 + γ / s₀ ^ 2) +
          (H x₀ p_n - H y₀ q_n) ≤ 0 := by
      have hadd := add_le_add hpde' (neg_nonpos.mpr hsup_pde); linarith
    have hcontra :
        0 < (K * ε * Real.exp (K * (T - t₀)) * (1 + ‖x₀‖ ^ 2) + μ + γ / t₀ ^ 2 + γ / s₀ ^ 2) +
          (H x₀ p_n - H y₀ q_n) := by linarith
    exact absurd hsum_nonpos (not_le_of_gt hcontra)
  · have hu_le_g : u t₀ x₀ ≤ g x₀ := by linarith
    linarith [h_diff_ge, hg_lt, hw_ge_g, hσ]

/-- **Comparison principle for terminal-value evolutionary obstacle Hamilton–Jacobi equations**:
on `EuclideanSpace ℝ (Fin d)` over `[0, T]` (`0 < T`), if `H` has linear spatial growth in
momentum (`|H x p - H x q| ≤ C₁ * (1 + ‖x‖) * ‖p - q‖`) and linear momentum growth for spatial
increments (`|H x p - H y p| ≤ L * (1 + ‖p‖) * ‖x - y‖`), `g` is continuous, `u, w` are
continuous on `Set.Icc 0 T ×ˢ Set.univ` with linear growth in `x`, `u` is a viscosity subsolution
and `w` is a viscosity supersolution of $\min(-\partial_t u + H(x, \nabla_x u),\, u - g) = 0$ on
`Set.Ioo 0 T ×ˢ Set.univ`, and `u T x ≤ w T x` for all `x`, then `u t x ≤ w t x` for all
`t ∈ Set.Icc 0 T` and `x`. -/
theorem le_of_isEvolutiveObstacleHJSolutionOn {d : ℕ} {T L C₁ M : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {u w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hT : 0 < T)
    (hH_x : ∀ x y p, |H x p - H y p| ≤ L * (1 + ‖p‖) * ‖x - y‖)
    (hH_p : ∀ x p q, |H x p - H x q| ≤ C₁ * (1 + ‖x‖) * ‖p - q‖)
    (hg_cont : Continuous g)
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    (hw_cont : ContinuousOn (Function.uncurry w) (Set.Icc 0 T ×ˢ Set.univ))
    (huw_growth : ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x| + |w t x| ≤ M * (1 + ‖x‖))
    (hu_sub : IsEvolutiveObstacleHJSubsolutionOn H g (Set.Ioo 0 T) Set.univ u)
    (hw_sup : IsEvolutiveObstacleHJSupersolutionOn H g (Set.Ioo 0 T) Set.univ w)
    (hT_le : ∀ x, u T x ≤ w T x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x, u t x ≤ w t x := by
  let E := EuclideanSpace ℝ (Fin d)
  intro t_eval ht_eval z₀
  by_contra hlt; push Not at hlt
  have ht_lt_T : t_eval < T := lt_of_le_of_ne ht_eval.2 fun hEq ↦ by
    rw [hEq] at hlt; exact not_lt_of_ge (hT_le z₀) hlt
  have hdiff_cont_t : ContinuousOn (fun t : ℝ ↦ u t z₀ - w t z₀) (Set.Icc 0 T) := by
    have hline : Continuous (fun t : ℝ ↦ (t, z₀)) := continuous_id.prodMk continuous_const
    have hmaps : MapsTo (fun t : ℝ ↦ (t, z₀)) (Set.Icc 0 T) (Set.Icc 0 T ×ˢ Set.univ) :=
      fun t ht ↦ ⟨ht, Set.mem_univ z₀⟩
    exact (hu_cont.comp hline.continuousOn hmaps).sub (hw_cont.comp hline.continuousOn hmaps)
  obtain ⟨t₁, ht₁_Ioo, ht₁_pos⟩ : ∃ t₁ ∈ Set.Ioo 0 T, 0 < u t₁ z₀ - w t₁ z₀ := by
    by_cases ht_pos : 0 < t_eval
    · exact ⟨t_eval, ⟨ht_pos, ht_lt_T⟩, sub_pos.mpr hlt⟩
    · have ht0 : t_eval = 0 := le_antisymm (not_lt.mp ht_pos) ht_eval.1
      rw [ht0] at hlt
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
        (hdiff_cont_t.continuousWithinAt ⟨le_rfl, hT.le⟩) (u 0 z₀ - w 0 z₀) (sub_pos.mpr hlt)
      let t₁ : ℝ := min (T / 2) (δ / 2)
      have ht₁_0 : 0 < t₁ := lt_min (half_pos hT) (half_pos hδ_pos)
      have ht₁_T : t₁ < T := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hT)
      have hdist_lt : dist t₁ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht₁_0]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
      have hval := hδ ⟨ht₁_0.le, ht₁_T.le⟩ hdist_lt; rw [Real.dist_eq] at hval
      refine ⟨t₁, ⟨ht₁_0, ht₁_T⟩, ?_⟩; linarith [(abs_lt.mp hval).1]
  obtain ⟨σ, hσ, hσ_eq⟩ : ∃ σ > 0, u t₁ z₀ - w t₁ z₀ = 2 * σ :=
    ⟨(u t₁ z₀ - w t₁ z₀) / 2, half_pos ht₁_pos, by ring⟩
  obtain ⟨L₀, hL₀, C₀, hC₀, hH_x', hH_p'⟩ := nonneg_evo_bounds hH_x hH_p
  obtain ⟨M₀, hM₀, huw_growth'⟩ : ∃ M₀ ≥ 0,
      ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x| + |w t x| ≤ M₀ * (1 + ‖x‖) :=
    ⟨max M 0, le_max_right _ _, fun t ht x ↦ (huw_growth t ht x).trans
      (mul_le_mul_of_nonneg_right (le_max_left M 0) (by positivity))⟩
  obtain ⟨K, hK_pos, hC₀_K⟩ : ∃ K > 0, 3 * C₀ ≤ K := ⟨3 * C₀ + 1, by linarith, by linarith⟩
  obtain ⟨μ, hμ, hμ_t₁⟩ : ∃ μ > 0, μ * (T - t₁) ≤ σ / 6 := by
    refine ⟨σ / (6 * T), by positivity, ?_⟩
    calc (σ / (6 * T)) * (T - t₁) ≤ (σ / (6 * T)) * T := by gcongr; linarith [ht₁_Ioo.1]
      _ = σ / 6 := by field_simp
  obtain ⟨γ, hγ, hγ_t₁⟩ : ∃ γ > 0, 2 * γ / t₁ ≤ σ / 6 := by
    have ht₁_0 : 0 < t₁ := ht₁_Ioo.1
    refine ⟨σ * t₁ / 12, by positivity, ?_⟩
    have : 2 * (σ * t₁ / 12) / t₁ = σ / 6 := by field_simp; ring
    linarith
  obtain ⟨ε, hε, hε_t₁⟩ : ∃ ε > 0, ε * Real.exp (K * (T - t₁)) * (1 + ‖z₀‖ ^ 2) ≤ σ / 6 := by
    have hexp_le : Real.exp (K * (T - t₁)) ≤ Real.exp (K * T) :=
      Real.exp_le_exp.mpr (by nlinarith [ht₁_Ioo.1])
    refine ⟨σ / (6 * Real.exp (K * T) * (1 + ‖z₀‖ ^ 2)), by positivity, ?_⟩
    calc (σ / (6 * Real.exp (K * T) * (1 + ‖z₀‖ ^ 2))) *
          Real.exp (K * (T - t₁)) * (1 + ‖z₀‖ ^ 2)
        ≤ (σ / (6 * Real.exp (K * T) * (1 + ‖z₀‖ ^ 2))) *
          Real.exp (K * T) * (1 + ‖z₀‖ ^ 2) := by gcongr
      _ = σ / 6 := by field_simp
  obtain ⟨R, hR_z₀, hR_half, hR_pos⟩ := exists_coercive_radius M₀ ε ‖z₀‖ hM₀ hε
  obtain ⟨t_min, ht_min_pos, ht_min_t₁, ht_min_γ⟩ : ∃ t_min > 0,
      t_min ≤ t₁ / 2 ∧ t_min ≤ γ / (M₀ * (2 + 2 * R) + 1) :=
    ⟨min (t₁ / 2) (γ / (M₀ * (2 + 2 * R) + 1)), lt_min (half_pos ht₁_Ioo.1) (by positivity),
      min_le_left _ _, min_le_right _ _⟩
  let D : Set ((ℝ × ℝ) × (E × E)) :=
    (Set.Icc t_min T ×ˢ Set.Icc t_min T) ×ˢ
      (Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) R)
  have hD_compact : IsCompact D := (isCompact_Icc.prod isCompact_Icc).prod
    ((isCompact_closedBall (0 : E) R).prod (isCompact_closedBall (0 : E) R))
  have hp₁_D : ((t₁, t₁), (z₀, z₀)) ∈ D := by
    simp only [D, Set.mem_prod, Set.mem_Icc, Metric.mem_closedBall, dist_zero_right]
    refine ⟨⟨⟨ht_min_t₁.trans (by linarith [ht₁_Ioo.1]), ht₁_Ioo.2.le⟩,
      ⟨ht_min_t₁.trans (by linarith [ht₁_Ioo.1]), ht₁_Ioo.2.le⟩⟩, hR_z₀, hR_z₀⟩
  have hΦ_init : ∀ n : ℕ, (3 / 2) * σ ≤ evoPhi u w T K ε μ γ n t₁ t₁ z₀ z₀ := fun n ↦ by
    rw [evoPhi]; simp only [sub_self, sq, mul_zero, norm_zero, add_zero, sub_zero]
    linarith [show 2 * γ / t₁ = γ / t₁ + γ / t₁ by ring]
  choose qs hqs_D hqs_max using fun n : ℕ ↦
    hD_compact.exists_isMaxOn ⟨((t₁, t₁), (z₀, z₀)), hp₁_D⟩
      (evoPhi_continuousOn ht_min_pos hu_cont hw_cont n)
  let ts : ℕ → ℝ := fun n ↦ (qs n).1.1
  let ss : ℕ → ℝ := fun n ↦ (qs n).1.2
  let xs : ℕ → E := fun n ↦ (qs n).2.1
  let ys : ℕ → E := fun n ↦ (qs n).2.2
  have hts_mem : ∀ n : ℕ, ts n ∈ Set.Icc t_min T := fun n ↦ (hqs_D n).1.1
  have hss_mem : ∀ n : ℕ, ss n ∈ Set.Icc t_min T := fun n ↦ (hqs_D n).1.2
  have hxs_mem : ∀ n : ℕ, xs n ∈ Metric.closedBall (0 : E) R := fun n ↦ (hqs_D n).2.1
  have hys_mem : ∀ n : ℕ, ys n ∈ Metric.closedBall (0 : E) R := fun n ↦ (hqs_D n).2.2
  have hxs_bd : ∀ n : ℕ, ‖xs n‖ ≤ R := fun n ↦ by simpa [dist_zero_right] using hxs_mem n
  have hys_bd : ∀ n : ℕ, ‖ys n‖ ≤ R := fun n ↦ by simpa [dist_zero_right] using hys_mem n
  have hΦ_global : ∀ (n : ℕ) {t s : ℝ} (ht : t ∈ Set.Ioc 0 T) (hs : s ∈ Set.Ioc 0 T) (x y : E),
      evoPhi u w T K ε μ γ n t s x y ≤ evoPhi u w T K ε μ γ n (ts n) (ss n) (xs n) (ys n) :=
    fun n t s ht hs x y ↦ evoPhi_global_le hM₀ hK_pos hε hμ hγ hR_pos hR_half ht_min_γ
      huw_growth' hσ (hΦ_init n) (@hqs_max n ((t₁, t₁), (z₀, z₀)) hp₁_D)
      (fun q hq ↦ @hqs_max n q hq) ht hs x y
  have hpen_bd : ∀ n : ℕ, ((n : ℝ) + 1) * ((ts n - ss n) ^ 2 + ‖xs n - ys n‖ ^ 2) ≤
      2 * (M₀ * (2 + 2 * R)) := fun n ↦ by
    have hge := (hΦ_init n).trans (hΦ_global n
      ⟨ht₁_Ioo.1, ht₁_Ioo.2.le⟩ ⟨ht₁_Ioo.1, ht₁_Ioo.2.le⟩ z₀ z₀)
    have hut := huw_growth' (ts n) ⟨ht_min_pos.le.trans (hts_mem n).1, (hts_mem n).2⟩ (xs n)
    have hws := huw_growth' (ss n) ⟨ht_min_pos.le.trans (hss_mem n).1, (hss_mem n).2⟩ (ys n)
    have hexp_nn : 0 ≤ ε * Real.exp (K * (T - ts n)) * (1 + ‖xs n‖ ^ 2) := by positivity
    have hμ_nn : 0 ≤ μ * (T - ts n) := mul_nonneg hμ.le (sub_nonneg.mpr (hts_mem n).2)
    have hγt_nn : 0 ≤ γ / ts n := div_nonneg hγ.le (ht_min_pos.le.trans (hts_mem n).1)
    have hγs_nn : 0 ≤ γ / ss n := div_nonneg hγ.le (ht_min_pos.le.trans (hss_mem n).1)
    have hM_mul : M₀ * (2 + ‖xs n‖ + ‖ys n‖) ≤ M₀ * (2 + 2 * R) :=
      mul_le_mul_of_nonneg_left (by linarith [hxs_bd n, hys_bd n]) hM₀
    rw [evoPhi] at hge
    have hhalf : (((n : ℝ) + 1) / 2) * ((ts n - ss n) ^ 2 + ‖xs n - ys n‖ ^ 2) ≤
        M₀ * (2 + 2 * R) := by
      linarith [le_abs_self (u (ts n) (xs n)), neg_le_abs (w (ss n) (ys n)),
        abs_nonneg (w (ts n) (xs n)), abs_nonneg (u (ss n) (ys n))]
    linarith
  have htdiff_tendsto : Tendsto (fun n : ℕ ↦ |ts n - ss n|) atTop (𝓝 0) :=
    tendsto_zero_of_succ_mul_sq_le (fun _ ↦ abs_nonneg _) fun n ↦ by
      have hsq : |ts n - ss n| ^ 2 ≤ (ts n - ss n) ^ 2 + ‖xs n - ys n‖ ^ 2 := by
        rw [sq_abs]; linarith [sq_nonneg ‖xs n - ys n‖]
      exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans (hpen_bd n)
  have hxdiff_tendsto : Tendsto (fun n : ℕ ↦ ‖xs n - ys n‖) atTop (𝓝 0) :=
    tendsto_zero_of_succ_mul_sq_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      have hsq : ‖xs n - ys n‖ ^ 2 ≤ (ts n - ss n) ^ 2 + ‖xs n - ys n‖ ^ 2 := by
        linarith [sq_nonneg (ts n - ss n)]
      exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans (hpen_bd n)
  have h_interior_time : ∀ᶠ n : ℕ in atTop, ts n ∈ Set.Ioo 0 T ∧ ss n ∈ Set.Ioo 0 T :=
    evo_eventually_interior_time ht_min_pos hε hμ hγ hu_cont hw_cont hT_le qs hqs_D
      htdiff_tendsto hxdiff_tendsto
      (fun n ↦ (hΦ_init n).trans (@hqs_max n ((t₁, t₁), (z₀, z₀)) hp₁_D)) hσ
  have hw_diff_tendsto : Tendsto (fun n : ℕ ↦ w (ts n) (xs n) - w (ss n) (ys n)) atTop (𝓝 0) :=
    evo_uniformContinuousOn_sub_tendsto ht_min_pos hw_cont hts_mem hss_mem hxs_mem hys_mem
      htdiff_tendsto hxdiff_tendsto
  have hγ_diff_tendsto : Tendsto (fun n : ℕ ↦ γ / ss n - γ / ts n) atTop (𝓝 0) :=
    uniformContinuousOn_sub_tendsto
      (isCompact_Icc.uniformContinuousOn_of_continuous
        (continuousOn_const.div continuousOn_id fun t ht ↦ (lt_of_lt_of_le ht_min_pos ht.1).ne'))
      hss_mem hts_mem (by simpa only [Real.dist_eq, abs_sub_comm] using htdiff_tendsto)
  have hg_diff_tendsto : Tendsto (fun n : ℕ ↦ g (xs n) - g (ys n)) atTop (𝓝 0) :=
    uniformContinuousOn_sub_tendsto
      ((isCompact_closedBall (0 : E) R).uniformContinuousOn_of_continuous hg_cont.continuousOn)
      hxs_mem hys_mem (by simpa only [dist_eq_norm] using hxdiff_tendsto)
  have hpen_tendsto : Tendsto (fun n : ℕ ↦
      ((n : ℝ) + 1) * ((ts n - ss n) ^ 2 + ‖xs n - ys n‖ ^ 2)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [neg_sub, neg_zero, add_zero, mul_zero] using
        (hw_diff_tendsto.add hγ_diff_tendsto.neg).const_mul 2)
      (fun _ ↦ by positivity) fun n ↦ ?_
    have hcomp := hΦ_global n
      ⟨ht_min_pos.trans_le (hts_mem n).1, (hts_mem n).2⟩
      ⟨ht_min_pos.trans_le (hts_mem n).1, (hts_mem n).2⟩ (xs n) (xs n)
    rw [evoPhi, evoPhi] at hcomp
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, mul_zero, sub_zero] at hcomp
    have hhalf : (((n : ℝ) + 1) / 2) * ((ts n - ss n) ^ 2 + ‖xs n - ys n‖ ^ 2) ≤
        (w (ts n) (xs n) - w (ss n) (ys n)) + (γ / ts n - γ / ss n) := by linarith
    linarith
  have hxpen_tendsto : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * ‖xs n - ys n‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpen_tendsto
      (fun _ ↦ by positivity) fun n ↦ by nlinarith [sq_nonneg (ts n - ss n)]
  have hverr_tendsto := tendsto_doubling_err L₀ 0 hxdiff_tendsto hxpen_tendsto
  have hverr_tendsto' : Tendsto (fun n : ℕ ↦ L₀ * (1 + ((n : ℝ) + 1) * ‖xs n - ys n‖) *
      ‖xs n - ys n‖) atTop (𝓝 0) :=
    hverr_tendsto.congr fun n ↦ by simp only [add_zero]
  obtain ⟨n, htime, hg_lt, herr_lt⟩ := (h_interior_time.and
    ((hg_diff_tendsto.eventually (Iio_mem_nhds hσ)).and
      (hverr_tendsto'.eventually (Iio_mem_nhds hμ)))).exists
  obtain ⟨hts_Ioo, hss_Ioo⟩ := htime
  have hΦ_ge : (3 / 2) * σ ≤ u (ts n) (xs n) - w (ss n) (ys n) := by
    have hge := (hΦ_init n).trans (hΦ_global n
      ⟨ht₁_Ioo.1, ht₁_Ioo.2.le⟩ ⟨ht₁_Ioo.1, ht₁_Ioo.2.le⟩ z₀ z₀)
    rw [evoPhi] at hge
    have hexp_nn : 0 ≤ ε * Real.exp (K * (T - ts n)) * (1 + ‖xs n‖ ^ 2) := by positivity
    have hμ_nn : 0 ≤ μ * (T - ts n) := mul_nonneg hμ.le (sub_nonneg.mpr hts_Ioo.2.le)
    have hγt_nn : 0 ≤ γ / ts n := div_nonneg hγ.le hts_Ioo.1.le
    have hγs_nn : 0 ≤ γ / ss n := div_nonneg hγ.le hss_Ioo.1.le
    have hpen_nn : 0 ≤ (((n : ℝ) + 1) / 2) * ((ts n - ss n) ^ 2 + ‖xs n - ys n‖ ^ 2) := by
      positivity
    linarith
  exact evo_step_contradiction hL₀ hC₀ hC₀_K hε hμ hγ hσ hH_x' hH_p' hu_sub hw_sup hts_Ioo
    hss_Ioo hg_lt herr_lt hΦ_ge
    (fun t ht x ↦ hΦ_global n ⟨ht.1, ht.2.le⟩ ⟨hss_Ioo.1, hss_Ioo.2.le⟩ x (ys n))
    (fun s hs y ↦ hΦ_global n ⟨hts_Ioo.1, hts_Ioo.2.le⟩ ⟨hs.1, hs.2.le⟩ (xs n) y)

/-- **Uniqueness for terminal-value evolutionary obstacle Hamilton–Jacobi equations** on
`EuclideanSpace ℝ (Fin d)` over `[0, T]`. -/
theorem eq_of_isEvolutiveObstacleHJSolutionOn {d : ℕ} {T L C₁ M : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {u w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hT : 0 < T)
    (hH_x : ∀ x y p, |H x p - H y p| ≤ L * (1 + ‖p‖) * ‖x - y‖)
    (hH_p : ∀ x p q, |H x p - H x q| ≤ C₁ * (1 + ‖x‖) * ‖p - q‖)
    (hg_cont : Continuous g)
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    (hw_cont : ContinuousOn (Function.uncurry w) (Set.Icc 0 T ×ˢ Set.univ))
    (huw_growth : ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x| + |w t x| ≤ M * (1 + ‖x‖))
    (hu_sol : IsEvolutiveObstacleHJSolutionOn H g (Set.Ioo 0 T) Set.univ u)
    (hw_sol : IsEvolutiveObstacleHJSolutionOn H g (Set.Ioo 0 T) Set.univ w)
    (hT_eq : ∀ x, u T x = w T x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x, u t x = w t x := fun t ht x ↦
  le_antisymm
    (le_of_isEvolutiveObstacleHJSolutionOn hT hH_x hH_p hg_cont hu_cont hw_cont huw_growth
      (isEvolutiveObstacleHJSolutionOn_iff.mp hu_sol).1
      (isEvolutiveObstacleHJSolutionOn_iff.mp hw_sol).2 (fun y ↦ (hT_eq y).le) t ht x)
    (le_of_isEvolutiveObstacleHJSolutionOn hT hH_x hH_p hg_cont hw_cont hu_cont
      (fun s hs y ↦ by rw [add_comm]; exact huw_growth s hs y)
      (isEvolutiveObstacleHJSolutionOn_iff.mp hw_sol).1
      (isEvolutiveObstacleHJSolutionOn_iff.mp hu_sol).2 (fun y ↦ (hT_eq y).ge) t ht x)

end EvolutiveComparison

section Witnesses

/-- Domain-authentic positive and negative non-vacuity witness for stationary discounted
obstacle Hamilton–Jacobi viscosity solutions on `EuclideanSpace ℝ (Fin 1)`: the constant
function `u ≡ 1` is a viscosity solution of
$\min(u + \frac{1}{2}\|\nabla u\|^2,\, u - 1) = 0$ on `Set.univ`, whereas `v ≡ -1` violates the
obstacle supersolution condition. -/
theorem witness_stationaryObstacleHJ_fin1 :
    IsStationaryObstacleHJSolutionOn 1
      (fun _ (p : EuclideanSpace ℝ (Fin 1)) ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2)
      (fun _ ↦ 1) Set.univ (fun _ ↦ 1) ∧
    ¬ IsStationaryObstacleHJSupersolutionOn 1
      (fun _ (p : EuclideanSpace ℝ (Fin 1)) ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2)
      (fun _ ↦ 1) Set.univ (fun _ ↦ -1) := by
  refine ⟨isStationaryObstacleHJSolutionOn_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [isStationaryObstacleHJSubsolutionOn_iff]
    intro x₀ φ _ _
    simp
  · rw [isStationaryObstacleHJSupersolutionOn_iff]
    intro x₀ φ _ ht
    rw [TauCeti.PDE.touchesFromBelowOn_iff, nhdsWithin_univ] at ht
    have hmax : IsLocalMax φ x₀ := ht.2.2.mono fun y hy ↦ by linarith [ht.2.1]
    have hg0 : gradient φ x₀ = 0 := by simp [gradient, hmax.fderiv_eq_zero]
    simp [hg0]
  · intro hsup
    have ht : TauCeti.PDE.TouchesFromBelowOn (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
        (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (-1 : ℝ)) 0 :=
      TauCeti.PDE.touchesFromBelowOn_iff.mpr ⟨Set.mem_univ 0, rfl, .of_forall fun _ ↦ le_rfl⟩
    have h0 := (isStationaryObstacleHJSupersolutionOn_iff.mp hsup) 0 (fun _ ↦ -1)
      contDiffAt_const ht
    norm_num at h0

/-- Non-vacuity witness for the linear-growth stationary comparison principle
(`le_of_isStationaryObstacleHJSolutionOn`) on `EuclideanSpace ℝ (Fin 1)` with transport
Hamiltonian `H(x, p) = x 0 * p 0` (`C₁ = 0`, `L₁ = 1 < λ = 2`): `u ≡ 0` is a unique continuous
sublinearly growing viscosity solution of $\min(2 u + x u',\, u) = 0$ on `Set.univ`. -/
theorem witness_stationaryObstacleHJ_linearGrowth_fin1 :
    IsStationaryObstacleHJSolutionOn 2
      (fun (x p : EuclideanSpace ℝ (Fin 1)) ↦ x 0 * p 0)
      (fun _ ↦ 0) Set.univ (fun _ ↦ 0) ∧
    ∀ u : EuclideanSpace ℝ (Fin 1) → ℝ, Continuous u →
      (∃ M, ∀ x, |u x| ≤ M * (1 + ‖x‖)) →
      IsStationaryObstacleHJSolutionOn 2
        (fun (x p : EuclideanSpace ℝ (Fin 1)) ↦ x 0 * p 0)
        (fun _ ↦ 0) Set.univ u →
      u = fun _ ↦ 0 := by
  let H : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun x p ↦ x 0 * p 0
  have h0_sol : IsStationaryObstacleHJSolutionOn 2 H (fun _ ↦ 0) Set.univ (fun _ ↦ 0) := by
    rw [isStationaryObstacleHJSolutionOn_iff]
    refine ⟨?_, ?_⟩
    · rw [isStationaryObstacleHJSubsolutionOn_iff]; intro x₀ φ _ _; simp
    · rw [isStationaryObstacleHJSupersolutionOn_iff]
      intro x₀ φ _ ht
      rw [TauCeti.PDE.touchesFromBelowOn_iff, nhdsWithin_univ] at ht
      have hmax : IsLocalMax φ x₀ := ht.2.2.mono fun y hy ↦ by linarith [ht.2.1]
      have hg0 : gradient φ x₀ = 0 := by simp [gradient, hmax.fderiv_eq_zero]
      simp [H, hg0]
  refine ⟨h0_sol, fun u hu_cont ⟨M, hu_bd⟩ hu_sol ↦ ?_⟩
  refine eq_of_isStationaryObstacleHJSolutionOn (L := 1) (C₁ := 0) (L₁ := 1) (M := max M 0)
    (by norm_num) ?_ ?_ (by norm_num) continuous_const hu_cont continuous_const ?_ hu_sol h0_sol
  · intro x y p
    have hxy : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
    have hp : |p 0| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p 0
    calc |H x p - H y p| = |x 0 - y 0| * |p 0| := by
          dsimp [H]; rw [← sub_mul, abs_mul]
      _ ≤ 1 * (1 + ‖p‖) * ‖x - y‖ := by
          rw [one_mul]; calc |x 0 - y 0| * |p 0|
            _ ≤ ‖x - y‖ * ‖p‖ := by gcongr
            _ ≤ ‖x - y‖ * (1 + ‖p‖) := by gcongr; linarith
            _ = (1 + ‖p‖) * ‖x - y‖ := by ring
  · intro x p q
    have hx : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    have hpq : |p 0 - q 0| ≤ ‖p - q‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p - q) 0
    calc |H x p - H x q| = |x 0| * |p 0 - q 0| := by
          dsimp [H]; rw [← mul_sub, abs_mul]
      _ ≤ (0 + 1 * ‖x‖) * ‖p - q‖ := by rw [zero_add, one_mul]; gcongr
  · intro x
    simp only [abs_zero, add_zero]
    exact (hu_bd x).trans (mul_le_mul_of_nonneg_right (le_max_left M 0) (by positivity))

/-- Domain-authentic positive and negative non-vacuity witness for evolutionary obstacle
Hamilton–Jacobi viscosity solutions on `EuclideanSpace ℝ (Fin 1)`: the constant function
`u ≡ 1` is a viscosity solution of
$\min(-\partial_t u + \frac{1}{2}\|\nabla_x u\|^2,\, u - 1) = 0$ on `Set.Ioo 0 1 ×ˢ Set.univ`,
whereas `v ≡ -1` violates the obstacle supersolution condition. -/
theorem witness_evolutiveObstacleHJ_fin1 :
    IsEvolutiveObstacleHJSolutionOn
      (fun _ (p : EuclideanSpace ℝ (Fin 1)) ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2)
      (fun _ ↦ 1) (Set.Ioo 0 1) Set.univ (fun _ _ ↦ 1) ∧
    ¬ IsEvolutiveObstacleHJSupersolutionOn
      (fun _ (p : EuclideanSpace ℝ (Fin 1)) ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2)
      (fun _ ↦ 1) (Set.Ioo 0 1) Set.univ (fun _ _ ↦ -1) := by
  refine ⟨isEvolutiveObstacleHJSolutionOn_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [isEvolutiveObstacleHJSubsolutionOn_iff]
    intro t₀ x₀ φ _ _
    simp
  · rw [isEvolutiveObstacleHJSupersolutionOn_iff]
    intro t₀ x₀ φ _ ht
    rw [TauCeti.PDE.touchesEvoFromBelowOn_iff,
      nhdsWithin_eq_nhds.mpr ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht.1, ht.2.1⟩)] at ht
    have hmax_t : IsLocalMax (fun t ↦ φ t x₀) t₀ := by
      have hslice : ∀ᶠ t in 𝓝 t₀, φ t x₀ ≤ (1 : ℝ) :=
        ((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually ht.2.2.2
      exact hslice.mono fun t ht_le ↦ by linarith [ht.2.2.1]
    have hmax_x : IsLocalMax (fun x ↦ φ t₀ x) x₀ := by
      have hslice : ∀ᶠ x in 𝓝 x₀, φ t₀ x ≤ (1 : ℝ) :=
        ((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually ht.2.2.2
      exact hslice.mono fun x hx_le ↦ by linarith [ht.2.2.1]
    have hd0 : deriv (fun t ↦ φ t x₀) t₀ = 0 := hmax_t.deriv_eq_zero
    have hg0 : gradient (φ t₀) x₀ = 0 := by simp [gradient, hmax_x.fderiv_eq_zero]
    simp [hd0, hg0]
  · intro hsup
    have ht : TauCeti.PDE.TouchesEvoFromBelowOn (Set.Ioo (0 : ℝ) 1)
        (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
        (fun _ _ ↦ (-1 : ℝ)) (fun _ _ ↦ (-1 : ℝ)) (1 / 2) 0 :=
      TauCeti.PDE.touchesEvoFromBelowOn_iff.mpr
        ⟨⟨by norm_num, by norm_num⟩, Set.mem_univ 0, rfl, .of_forall fun _ ↦ le_rfl⟩
    have h0 := (isEvolutiveObstacleHJSupersolutionOn_iff.mp hsup) (1 / 2) 0 (fun _ _ ↦ -1)
      contDiffAt_const ht
    norm_num at h0

end Witnesses

end HamiltonJacobi
