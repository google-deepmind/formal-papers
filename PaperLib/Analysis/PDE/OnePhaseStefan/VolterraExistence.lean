/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.OnePhaseStefan.BarrierEstimates
public import PaperLib.Analysis.PDE.OnePhaseStefan.VolterraContraction

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Uniform Step Continuation and Global Normalized Stefan Existence

Global finite-horizon Volterra existence by uniform step continuation and global classical
existence for the normalized (`α = β = k = 1`, `Tm = 0`) one-phase Stefan problem (under standard
Lean axioms):

1. **Elementary geometric contraction** (`exists_fixed_of_half_contraction`): fixed-point existence
   for `(1 / 2)`-contractive operators preserving past history on `[0, t₀]` and a closed uniform
   ball on `[0, T₁]`.
2. **Uniform horizon continuation and global normalized existence** (`exists_volterraPair_horizon`,
   `exists_isOnePhaseStefanSolution_normalized`): resetting `s ≥ s₀` and `|v| ≤ max G (max B 0)` at
   every step via `BarrierEstimates` advances across `[0, T_max]` in fixed steps `Δ ≤ η_step`,
   and continuation across `T_max = n + 1` yields
   `PDE.IsOnePhaseStefanSolution 1 1 1 0 s₀ u₀ q u s`.

## Main declarations

- `PaperLib.PDE.exists_volterraPair_horizon`,
  `PaperLib.PDE.exists_isOnePhaseStefanSolution_normalized`.

## References

* Shumon Koga, Cenk Demir, Miroslav Krstic, *Event-Triggered Safe Stabilizing Boundary Control
  for the Stefan PDE System with Actuator Dynamics*, arXiv:2210.01454 (2022) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.PDE

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Geometric Contraction, Uniform Step Continuation, and Global Normalized Existence -/

private theorem exists_fixed_of_half_contraction {t₀ T₁ M_ball : ℝ} {v_prev : ℝ → ℝ}
    {ℱ : (ℝ → ℝ) → ℝ → ℝ}
    (ht₀ : 0 ≤ t₀) (hT₁ : t₀ < T₁) (hM_nn : 0 ≤ M_ball)
    (hv_cont : ContinuousOn v_prev (Set.Icc 0 t₀))
    (hv_bdd : ∀ t ∈ Set.Icc 0 t₀, |v_prev t| ≤ M_ball)
    (hself : ∀ w : ℝ → ℝ,
      ContinuousOn w (Set.Icc 0 T₁) →
      (∀ t ∈ Set.Icc 0 t₀, w t = v_prev t) →
      (∀ t ∈ Set.Icc 0 T₁, |w t| ≤ M_ball) →
      ContinuousOn (ℱ w) (Set.Icc 0 T₁) ∧
        (∀ t ∈ Set.Icc 0 t₀, ℱ w t = v_prev t) ∧
        ∀ t ∈ Set.Icc 0 T₁, |ℱ w t| ≤ M_ball)
    (hcontr : ∀ w₁ w₂ : ℝ → ℝ, ∀ D : ℝ, 0 ≤ D →
      ContinuousOn w₁ (Set.Icc 0 T₁) → ContinuousOn w₂ (Set.Icc 0 T₁) →
      (∀ t ∈ Set.Icc 0 t₀, w₁ t = v_prev t) → (∀ t ∈ Set.Icc 0 t₀, w₂ t = v_prev t) →
      (∀ t ∈ Set.Icc 0 T₁, |w₁ t| ≤ M_ball) → (∀ t ∈ Set.Icc 0 T₁, |w₂ t| ≤ M_ball) →
      (∀ t ∈ Set.Icc t₀ T₁, |w₁ t - w₂ t| ≤ D) →
      ∀ t ∈ Set.Icc 0 T₁, |ℱ w₁ t - ℱ w₂ t| ≤ (1 / 2) * D) :
    ∃ w : ℝ → ℝ,
      ContinuousOn w (Set.Icc 0 T₁) ∧
      (∀ t ∈ Set.Icc 0 t₀, w t = v_prev t) ∧
      (∀ t ∈ Set.Icc 0 T₁, |w t| ≤ M_ball) ∧
      ∀ t ∈ Set.Icc 0 T₁, ℱ w t = w t := by
  let w₀ : ℝ → ℝ := fun t ↦ if t ≤ t₀ then v_prev t else v_prev t₀
  have hw₀_cont : ContinuousOn w₀ (Set.Icc 0 T₁) := by
    have hcl : ContinuousOn (fun t : ℝ ↦ min t₀ t) (Set.Icc 0 T₁) :=
      (continuous_const.min continuous_id).continuousOn
    refine (hv_cont.comp hcl fun t ht ↦ ⟨le_min ht₀ ht.1, min_le_left _ _⟩).congr fun t _ ↦ ?_
    dsimp only [w₀, Function.comp_apply]
    split_ifs with hle
    · rw [min_eq_right hle]
    · rw [min_eq_left (not_le.mp hle).le]
  have hw₀_past : ∀ t ∈ Set.Icc 0 t₀, w₀ t = v_prev t := fun t ht ↦ by
    simp only [w₀, ht.2, ↓reduceIte]
  have hw₀_bdd : ∀ t ∈ Set.Icc 0 T₁, |w₀ t| ≤ M_ball := by
    intro t ht
    dsimp only [w₀]
    split_ifs with hle
    · exact hv_bdd t ⟨ht.1, hle⟩
    · exact hv_bdd t₀ ⟨ht₀, le_rfl⟩
  let seq : ℕ → ℝ → ℝ := fun n ↦ Nat.rec w₀ (fun _ u ↦ ℱ u) n
  have hseq_mem : ∀ n : ℕ, ContinuousOn (seq n) (Set.Icc 0 T₁) ∧
      (∀ t ∈ Set.Icc 0 t₀, seq n t = v_prev t) ∧
      ∀ t ∈ Set.Icc 0 T₁, |seq n t| ≤ M_ball := by
    intro n
    induction n with
    | zero => exact ⟨hw₀_cont, hw₀_past, hw₀_bdd⟩
    | succ n ih => exact hself (seq n) ih.1 ih.2.1 ih.2.2
  set D₀ : ℝ := 2 * M_ball
  have _hD₀_nn : 0 ≤ D₀ := by positivity
  have hstep_geom : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T₁,
      |seq (n + 1) t - seq n t| ≤ D₀ * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      intro t ht
      rw [Nat.zero_add, pow_zero, mul_one]
      have h1 := (hseq_mem 1).2.2 t ht
      have h0 := (hseq_mem 0).2.2 t ht
      have htri := abs_sub (seq 1 t) (seq 0 t)
      dsimp only [D₀]
      linarith
    | succ n ih =>
      intro t ht
      have hc := hcontr (seq (n + 1)) (seq n) (D₀ * (1 / 2 : ℝ) ^ n) (by positivity)
        (hseq_mem (n + 1)).1 (hseq_mem n).1 (hseq_mem (n + 1)).2.1 (hseq_mem n).2.1
        (hseq_mem (n + 1)).2.2 (hseq_mem n).2.2
        (fun τ hτ ↦ ih τ ⟨ht₀.trans hτ.1, hτ.2⟩) t ht
      calc
        |seq (n + 2) t - seq (n + 1) t| ≤ (1 / 2) * (D₀ * (1 / 2 : ℝ) ^ n) := hc
        _ = D₀ * (1 / 2 : ℝ) ^ (n + 1) := by
          rw [pow_succ]
          ring
  have htail_geom : ∀ (n k : ℕ) {t : ℝ}, t ∈ Set.Icc 0 T₁ →
      |seq (n + k) t - seq n t| ≤ 2 * D₀ * (1 / 2 : ℝ) ^ n - 2 * D₀ * (1 / 2 : ℝ) ^ (n + k) := by
    intro n k
    induction k with
    | zero =>
      intro t _
      simp
    | succ k ih =>
      intro t ht
      rw [← Nat.add_assoc]
      have htri := abs_sub_le (seq (n + k + 1) t) (seq (n + k) t) (seq n t)
      have h1 := hstep_geom (n + k) t ht
      have h2 := ih ht
      have hpow : 2 * D₀ * (1 / 2 : ℝ) ^ (n + k + 1) = D₀ * (1 / 2 : ℝ) ^ (n + k) := by
        rw [pow_succ]
        ring
      linarith
  have hpow_zero : Tendsto (fun n : ℕ ↦ 2 * D₀ * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * D₀)
  have hpow_anti : ∀ ⦃m n : ℕ⦄, m ≤ n → (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ m := by
    have hadd : ∀ m d : ℕ, (1 / 2 : ℝ) ^ (m + d) ≤ (1 / 2 : ℝ) ^ m := by
      intro m d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Nat.add_succ, pow_succ]
        have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + d) := by positivity
        linarith
    intro m n hmn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact hadd m d
  have hcauchy : ∀ t ∈ Set.Icc 0 T₁, ∃ L : ℝ, Tendsto (fun n ↦ seq n t) atTop (𝓝 L) := by
    intro t ht
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow_zero) ε hε
    refine ⟨N, fun a ha b hb ↦ ?_⟩
    rw [Real.dist_eq]
    have hN_lt : 2 * D₀ * (1 / 2 : ℝ) ^ N < ε := by
      have h := hN N le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    rcases le_total a b with hab | hba
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
      rw [abs_sub_comm]
      have hnn : 0 ≤ 2 * D₀ * (1 / 2 : ℝ) ^ (a + k) := by positivity
      have h1 : |seq (a + k) t - seq a t| ≤ 2 * D₀ * (1 / 2 : ℝ) ^ a :=
        (htail_geom a k ht).trans (by linarith)
      have h2 : 2 * D₀ * (1 / 2 : ℝ) ^ a ≤ 2 * D₀ * (1 / 2 : ℝ) ^ N :=
        mul_le_mul_of_nonneg_left (hpow_anti ha) (by positivity)
      exact (h1.trans h2).trans_lt hN_lt
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hba
      have hnn : 0 ≤ 2 * D₀ * (1 / 2 : ℝ) ^ (b + k) := by positivity
      have h1 : |seq (b + k) t - seq b t| ≤ 2 * D₀ * (1 / 2 : ℝ) ^ b :=
        (htail_geom b k ht).trans (by linarith)
      have h2 : 2 * D₀ * (1 / 2 : ℝ) ^ b ≤ 2 * D₀ * (1 / 2 : ℝ) ^ N :=
        mul_le_mul_of_nonneg_left (hpow_anti hb) (by positivity)
      exact (h1.trans h2).trans_lt hN_lt
  classical
  let w_lim : ℝ → ℝ := fun t ↦
    if ht : t ∈ Set.Icc 0 T₁ then Classical.choose (hcauchy t ht) else 0
  have hw_tendsto : ∀ t ∈ Set.Icc 0 T₁, Tendsto (fun n ↦ seq n t) atTop (𝓝 (w_lim t)) := by
    intro t ht
    simp only [w_lim, ht, ↓reduceDIte]
    exact Classical.choose_spec (hcauchy t ht)
  have hw_err : ∀ (n : ℕ) {t : ℝ}, t ∈ Set.Icc 0 T₁ →
      |w_lim t - seq n t| ≤ 2 * D₀ * (1 / 2 : ℝ) ^ n := by
    intro n t ht
    have htend : Tendsto (fun k ↦ |seq (k + n) t - seq n t|) atTop (𝓝 |w_lim t - seq n t|) :=
      (((hw_tendsto t ht).comp (tendsto_add_atTop_nat n)).sub_const (seq n t)).abs
    refine le_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
    rw [Nat.add_comm k n]
    have hnn : 0 ≤ 2 * D₀ * (1 / 2 : ℝ) ^ (n + k) := by positivity
    exact (htail_geom n k ht).trans (by linarith)
  have hunif : TendstoUniformlyOn seq w_lim atTop (Set.Icc 0 T₁) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow_zero) ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn t ht ↦ ?_⟩
    rw [Real.dist_eq]
    have hN_lt : 2 * D₀ * (1 / 2 : ℝ) ^ n < ε := by
      have h := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact (hw_err n ht).trans_lt hN_lt
  have hw_cont : ContinuousOn w_lim (Set.Icc 0 T₁) :=
    hunif.continuousOn (Eventually.of_forall fun n ↦ (hseq_mem n).1).frequently
  have hw_past : ∀ t ∈ Set.Icc 0 t₀, w_lim t = v_prev t := by
    intro t ht
    have ht_T₁ : t ∈ Set.Icc 0 T₁ := ⟨ht.1, ht.2.trans hT₁.le⟩
    have hconst : Tendsto (fun n ↦ seq n t) atTop (𝓝 (v_prev t)) :=
      tendsto_const_nhds.congr fun n ↦ ((hseq_mem n).2.1 t ht).symm
    exact tendsto_nhds_unique (hw_tendsto t ht_T₁) hconst
  have hw_bdd : ∀ t ∈ Set.Icc 0 T₁, |w_lim t| ≤ M_ball := by
    intro t ht
    exact le_of_tendsto (hw_tendsto t ht).abs (Eventually.of_forall fun n ↦ (hseq_mem n).2.2 t ht)
  refine ⟨w_lim, hw_cont, hw_past, hw_bdd, fun t ht ↦ ?_⟩
  have hℱ_tend : Tendsto (fun n ↦ seq (n + 1) t) atTop (𝓝 (ℱ w_lim t)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow_zero) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have hc := hcontr w_lim (seq n) (2 * D₀ * (1 / 2 : ℝ) ^ n) (by positivity)
      hw_cont (hseq_mem n).1 hw_past (hseq_mem n).2.1 hw_bdd (hseq_mem n).2.2
      (fun τ hτ ↦ hw_err n ⟨ht₀.trans hτ.1, hτ.2⟩) t ht
    have hN_lt : 2 * D₀ * (1 / 2 : ℝ) ^ n < ε := by
      have h := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact (hc.trans (by linarith [show 0 ≤ 2 * D₀ * (1 / 2 : ℝ) ^ n by positivity])).trans_lt hN_lt
  exact tendsto_nhds_unique hℱ_tend ((hw_tendsto t ht).comp (tendsto_add_atTop_nat 1))

/-- **Global finite-horizon Volterra existence**: for every `T_max > 0`, under `0 < s₀`,
`u₀ ∈ C¹([0, s₀])` with `u₀ ≥ 0` and `u₀(s₀) = 0`, and piecewise continuous `0 ≤ q ≤ B` on
`[0, T_max]`, there exists `v` such that `(v, volterraCurve s₀ v)` satisfies
`IsHorizonVolterraPair T_max s₀ u₀ q`. -/
theorem exists_volterraPair_horizon {T_max s₀ B : ℝ} {u₀ q : ℝ → ℝ}
    (hT_max : 0 < T_max) (hs₀ : 0 < s₀) (hu₀ : ContDiffOn ℝ 1 u₀ (Set.Icc 0 s₀))
    (hu₀_nn : ∀ x ∈ Set.Icc 0 s₀, 0 ≤ u₀ x) (hbc : u₀ s₀ = 0)
    (hq : PDE.IsPiecewiseContinuousOnIci q)
    (hq_nn : ∀ t ∈ Set.Icc 0 T_max, 0 ≤ q t) (hq_le : ∀ t ∈ Set.Icc 0 T_max, q t ≤ B) :
    ∃ v : ℝ → ℝ, IsHorizonVolterraPair T_max s₀ u₀ q v (volterraCurve s₀ v) := by
  obtain ⟨y_G, _, hmax_G⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hs₀.le⟩
    (continuous_abs.comp_continuousOn (hu₀.continuousOn_derivWithin (uniqueDiffOn_Icc hs₀) le_rfl))
  obtain ⟨G, hG_def⟩ : ∃ G : ℝ, G = |derivWithin u₀ (Set.Icc 0 s₀) y_G| := ⟨_, rfl⟩
  have hG_nn : 0 ≤ G := hG_def ▸ abs_nonneg _
  have hG : ∀ y ∈ Set.Icc 0 s₀, |derivWithin u₀ (Set.Icc 0 s₀) y| ≤ G :=
    fun y hy ↦ hG_def ▸ isMaxOn_iff.mp hmax_G y hy
  obtain ⟨Mq, hMq_nn, hMq⟩ := hq.exists_abs_le_on_Icc hT_max.le
  obtain ⟨M₁, hM₁_def⟩ : ∃ M₁ : ℝ, M₁ = max G (max B 0) := ⟨_, rfl⟩
  have hM₁_nn : 0 ≤ M₁ := hM₁_def ▸ hG_nn.trans (le_max_left _ _)
  obtain ⟨σ₀, hσ₀_def⟩ : ∃ σ₀ : ℝ, σ₀ = s₀ / 2 := ⟨_, rfl⟩
  have hσ₀ : 0 < σ₀ := hσ₀_def ▸ half_pos hs₀
  obtain ⟨B_sep, hB_pos, hB⟩ := exists_causalHeatKernel_offDiag_bounds hσ₀
  obtain ⟨W₀, hW₀_def⟩ : ∃ W₀ : ℝ, W₀ = 2 * (s₀ + T_max * M₁) + 1 := ⟨_, rfl⟩
  have hW₀_pos : 0 < W₀ := by
    rw [hW₀_def]
    positivity
  obtain ⟨R₀, hR₀_def⟩ : ∃ R₀ : ℝ, R₀ = 4 * G + 4 * T_max * B_sep * W₀ * Mq +
      2 * T_max * B_sep * W₀ * M₁ + (M₁ ^ 2 / Real.sqrt Real.pi) * Real.sqrt T_max +
      M₁ + 1 := ⟨_, rfl⟩
  have hR₀_pos : 0 < R₀ := by
    rw [hR₀_def]
    positivity
  obtain ⟨M_ball, hM_ball_def⟩ : ∃ M_ball : ℝ, M_ball = 2 * R₀ + M₁ + 1 := ⟨_, rfl⟩
  have hM_ball_pos : 0 < M_ball := by
    rw [hM_ball_def]
    positivity
  obtain ⟨W_ball, hW_ball_def⟩ : ∃ W_ball : ℝ, W_ball = 2 * (s₀ + T_max * M_ball) + 1 := ⟨_, rfl⟩
  have hW_ball_pos : 0 < W_ball := by
    rw [hW_ball_def]
    positivity
  obtain ⟨C_lip, hC_lip_def⟩ : ∃ C_lip : ℝ, C_lip = (4 * G + 5 * M_ball) / Real.sqrt Real.pi +
      4 * T_max * (B_sep * (1 + W_ball ^ 2)) * Mq +
      2 * ((T_max + 2) * (B_sep * (1 + W_ball ^ 2)) * M_ball + B_sep * W_ball) + 1 := ⟨_, rfl⟩
  have hC_lip_pos : 0 < C_lip := by
    rw [hC_lip_def]
    positivity
  obtain ⟨η_step, hη_def⟩ : ∃ η_step : ℝ,
      η_step = min 1 (min (σ₀ / (M_ball + 1)) ((1 / (2 * C_lip)) ^ 2)) := ⟨_, rfl⟩
  have hη_pos : 0 < η_step := by
    rw [hη_def]
    exact lt_min one_pos (lt_min (by positivity) (by positivity))
  have hη_le_one : η_step ≤ 1 := hη_def ▸ min_le_left _ _
  have hη_le_sep : η_step ≤ σ₀ / (M_ball + 1) :=
    hη_def ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hη_le_lip : η_step ≤ (1 / (2 * C_lip)) ^ 2 :=
    hη_def ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hstep_ext : ∀ {t₀ t₁ : ℝ}, 0 ≤ t₀ → t₀ < t₁ → t₁ ≤ T_max → t₁ - t₀ ≤ η_step →
      (t₀ = 0 ∨ ∃ v : ℝ → ℝ, IsHorizonVolterraPair t₀ s₀ u₀ q v (volterraCurve s₀ v)) →
      ∃ v₁ : ℝ → ℝ, IsHorizonVolterraPair t₁ s₀ u₀ q v₁ (volterraCurve s₀ v₁) := by
    intro t₀ t₁ ht₀ hlt ht₁_max hδ_η hseed
    have ht₁_pos : 0 < t₁ := ht₀.trans_lt hlt
    have hη_le1 : t₁ - t₀ ≤ 1 := hδ_η.trans hη_le_one
    have hη_sep : (t₁ - t₀) * M_ball ≤ σ₀ := by
      have h1 : t₁ - t₀ ≤ σ₀ / (M_ball + 1) := hδ_η.trans hη_le_sep
      calc
        (t₁ - t₀) * M_ball ≤ (σ₀ / (M_ball + 1)) * (M_ball + 1) :=
          mul_le_mul h1 (by linarith) hM_ball_pos.le (by positivity)
        _ = σ₀ := div_mul_cancel₀ _ (by positivity)
    have hex_prev : ∃ v_prev : ℝ → ℝ,
        ContinuousOn v_prev (Set.Icc 0 t₀) ∧
        v_prev 0 = derivWithin u₀ (Set.Icc 0 s₀) s₀ ∧
        (∀ τ ∈ Set.Icc 0 t₀, |v_prev τ| ≤ M₁) ∧
        (∀ τ ∈ Set.Icc 0 t₀, s₀ ≤ volterraCurve s₀ v_prev τ) ∧
        ∀ τ ∈ Set.Ioc 0 t₀,
          v_prev τ = 2 * stefanLayerTempX t₀ s₀ u₀ q (volterraCurve s₀ v_prev) v_prev
            (volterraCurve s₀ v_prev τ) τ := by
      rcases hseed with rfl | ⟨vp, hvp⟩
      · refine ⟨fun _ ↦ derivWithin u₀ (Set.Icc 0 s₀) s₀, continuousOn_const, rfl,
          fun _ _ ↦ hM₁_def ▸ (hG s₀ ⟨hs₀.le, le_rfl⟩).trans (le_max_left _ _),
          fun τ hτ ↦ ?_, fun τ hτ ↦ (lt_irrefl (0 : ℝ) (hτ.1.trans_le hτ.2)).elim⟩
        have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
        simp [hτ0, volterraCurve_def]
      · have hq_nn0 : ∀ τ ∈ Set.Icc 0 t₀, 0 ≤ q τ :=
          fun τ hτ ↦ hq_nn τ ⟨hτ.1, hτ.2.trans (hlt.le.trans ht₁_max)⟩
        have hq_le0 : ∀ τ ∈ Set.Icc 0 t₀, q τ ≤ B :=
          fun τ hτ ↦ hq_le τ ⟨hτ.1, hτ.2.trans (hlt.le.trans ht₁_max)⟩
        exact ⟨vp, hvp.1, hvp.2.1,
          hM₁_def ▸ abs_v_le_of_volterraPair ht₀ hs₀ hu₀ hu₀_nn hbc hG hq hq_nn0 hq_le0 hvp,
          (stefanLayerTemp_nonneg_and_monotone ht₀ hs₀ hu₀ hu₀_nn hbc hq hq_nn0 hvp).2.2,
          hvp.2.2.2⟩
    obtain ⟨v_prev, hv_cont, hv_0, hv_M₁, hs_prev_lo, hv_volt⟩ := hex_prev
    have hM₁_le_ball : M₁ ≤ M_ball := by linarith [hM_ball_def]
    have hlo_of_ball : ∀ w : ℝ → ℝ, ContinuousOn w (Set.Icc 0 t₁) →
        (∀ τ ∈ Set.Icc 0 t₀, w τ = v_prev τ) →
        (∀ τ ∈ Set.Icc 0 t₁, |w τ| ≤ M_ball) →
        ∀ τ ∈ Set.Icc 0 t₁, σ₀ ≤ volterraCurve s₀ w τ := by
      intro w hw_c hw_p hw_b τ hτ
      have hvc_t₀ : volterraCurve s₀ w t₀ = volterraCurve s₀ v_prev t₀ := by
        rw [volterraCurve_def, volterraCurve_def]
        congr 1
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [Set.uIcc_of_le ht₀] at hr
        exact hw_p r hr
      rcases le_or_gt τ t₀ with hle | hgt
      · have heq : volterraCurve s₀ w τ = volterraCurve s₀ v_prev τ := by
          rw [volterraCurve_def, volterraCurve_def]
          congr 1
          refine intervalIntegral.integral_congr fun r hr ↦ ?_
          rw [Set.uIcc_of_le hτ.1] at hr
          exact hw_p r ⟨hr.1, hr.2.trans hle⟩
        rw [heq]
        linarith [hs_prev_lo τ ⟨hτ.1, hle⟩, hσ₀_def]
      · obtain ⟨_, hlip, _⟩ := volterraCurve_lip_and_bdd (s₀ := s₀) hw_c hw_b
        have hd := hlip τ hτ t₀ ⟨ht₀, hlt.le⟩
        rw [abs_of_pos (sub_pos.mpr hgt), hvc_t₀] at hd
        have hd2 : M_ball * (τ - t₀) ≤ σ₀ := by
          calc
            M_ball * (τ - t₀) = (τ - t₀) * M_ball := mul_comm _ _
            _ ≤ (t₁ - t₀) * M_ball := mul_le_mul_of_nonneg_right (by linarith [hτ.2]) hM_ball_pos.le
            _ ≤ σ₀ := hη_sep
        have hlo0 := hs_prev_lo t₀ ⟨ht₀, le_rfl⟩
        have htri := (neg_le_abs _).trans hd
        linarith [hσ₀_def]
    have h_past_op : ∀ w : ℝ → ℝ, ContinuousOn w (Set.Icc 0 t₁) →
        (∀ τ ∈ Set.Icc 0 t₀, w τ = v_prev τ) →
        (∀ τ ∈ Set.Icc 0 t₁, |w τ| ≤ M_ball) →
        ∀ t ∈ Set.Icc 0 t₀, volterraIntegralOp t₁ s₀ u₀ q w t = v_prev t := by
      intro w hw_c hw_p hw_b t ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp [volterraIntegralOp_def, hv_0]
      · simp only [volterraIntegralOp_def, not_le.mpr ht_pos, ↓reduceIte]
        rw [hv_volt t ⟨ht_pos, ht.2⟩]
        have hs_eq : Set.EqOn (volterraCurve s₀ v_prev) (volterraCurve s₀ w) (Set.Icc 0 t₀) := by
          intro u hu
          rw [volterraCurve_def, volterraCurve_def]
          congr 1
          refine intervalIntegral.integral_congr fun r hr ↦ ?_
          rw [Set.uIcc_of_le hu.1] at hr
          exact (hw_p r ⟨hr.1, hr.2.trans hu.2⟩).symm
        obtain ⟨_, hlip_w, _⟩ := volterraCurve_lip_and_bdd (s₀ := s₀) hw_c hw_b
        have hlip_p : ∀ a ∈ Set.Icc 0 t₀, ∀ b ∈ Set.Icc 0 t₀,
            |volterraCurve s₀ v_prev a - volterraCurve s₀ v_prev b| ≤ M_ball * |a - b| := by
          intro a ha b hb
          rw [hs_eq ha, hs_eq hb]
          exact hlip_w a ⟨ha.1, ha.2.trans hlt.le⟩ b ⟨hb.1, hb.2.trans hlt.le⟩
        rw [hs_eq ht]
        congr 1
        exact (stefanLayerTempX_congr_horizon ht₀ hlt.le hq hlip_p hlip_w hv_cont hw_c
          hs_eq (fun r hr ↦ (hw_p r hr).symm) (volterraCurve s₀ w t) ht).symm
    have hcontr : ∀ w₁ w₂ : ℝ → ℝ, ∀ D : ℝ, 0 ≤ D →
        ContinuousOn w₁ (Set.Icc 0 t₁) → ContinuousOn w₂ (Set.Icc 0 t₁) →
        (∀ t ∈ Set.Icc 0 t₀, w₁ t = v_prev t) → (∀ t ∈ Set.Icc 0 t₀, w₂ t = v_prev t) →
        (∀ t ∈ Set.Icc 0 t₁, |w₁ t| ≤ M_ball) → (∀ t ∈ Set.Icc 0 t₁, |w₂ t| ≤ M_ball) →
        (∀ t ∈ Set.Icc t₀ t₁, |w₁ t - w₂ t| ≤ D) →
        ∀ t ∈ Set.Icc 0 t₁,
          |volterraIntegralOp t₁ s₀ u₀ q w₁ t - volterraIntegralOp t₁ s₀ u₀ q w₂ t| ≤
            (1 / 2) * D := by
      intro w₁ w₂ D hD hw₁_c hw₂_c hw₁_p hw₂_p hw₁_b hw₂_b htail_D t ht
      rcases le_or_gt t t₀ with hle | hgt
      · rw [h_past_op w₁ hw₁_c hw₁_p hw₁_b t ⟨ht.1, hle⟩,
          h_past_op w₂ hw₂_c hw₂_p hw₂_b t ⟨ht.1, hle⟩, sub_self, abs_zero]
        positivity
      · have hMq₁ : ∀ τ ∈ Set.Icc 0 t₁, |q τ| ≤ Mq :=
          fun τ hτ ↦ hMq τ ⟨hτ.1, hτ.2.trans ht₁_max⟩
        have hsub := abs_volterraIntegralOp_sub_le ht₀ hgt ht.2 (by linarith [ht.2]) hs₀ hu₀ hbc hG
          hq hMq₁ hw₁_c hw₂_c hw₁_b hw₂_b hσ₀ hB_pos hB
          (hlo_of_ball w₁ hw₁_c hw₁_p hw₁_b) (hlo_of_ball w₂ hw₂_c hw₂_p hw₂_b)
          (fun τ hτ ↦ (hw₁_p τ hτ).trans (hw₂_p τ hτ).symm) hD
          (fun τ hτ ↦ htail_D τ ⟨hτ.1, hτ.2.trans ht.2⟩)
        have hW_le : 2 * (s₀ + t₁ * M_ball) + 1 ≤ W_ball := by
          have hm : t₁ * M_ball ≤ T_max * M_ball :=
            mul_le_mul_of_nonneg_right ht₁_max hM_ball_pos.le
          linarith [hW_ball_def]
        have hsq_W : (2 * (s₀ + t₁ * M_ball) + 1) ^ 2 ≤ W_ball ^ 2 :=
          pow_le_pow_left₀ (by positivity) hW_le 2
        have hcoeff_le : (4 * G + 5 * M_ball) / Real.sqrt Real.pi +
            4 * t₁ * (B_sep * (1 + (2 * (s₀ + t₁ * M_ball) + 1) ^ 2)) * Mq +
            2 * ((t₁ + 2) * (B_sep * (1 + (2 * (s₀ + t₁ * M_ball) + 1) ^ 2)) * M_ball +
              B_sep * (2 * (s₀ + t₁ * M_ball) + 1)) ≤ C_lip := by
          have hL_le : B_sep * (1 + (2 * (s₀ + t₁ * M_ball) + 1) ^ 2) ≤
              B_sep * (1 + W_ball ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hB_pos.le
          have ht2 : 4 * t₁ * (B_sep * (1 + (2 * (s₀ + t₁ * M_ball) + 1) ^ 2)) * Mq ≤
              4 * T_max * (B_sep * (1 + W_ball ^ 2)) * Mq :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (by linarith) hL_le (by positivity) (by positivity)) hMq_nn
          have ht3 : (t₁ + 2) * (B_sep * (1 + (2 * (s₀ + t₁ * M_ball) + 1) ^ 2)) * M_ball ≤
              (T_max + 2) * (B_sep * (1 + W_ball ^ 2)) * M_ball :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (by linarith) hL_le (by positivity) (by positivity)) hM_ball_pos.le
          have ht4 : B_sep * (2 * (s₀ + t₁ * M_ball) + 1) ≤ B_sep * W_ball :=
            mul_le_mul_of_nonneg_left hW_le hB_pos.le
          linarith [hC_lip_def]
        have hsq_η : C_lip * Real.sqrt (t - t₀) ≤ 1 / 2 := by
          have h1 : t - t₀ ≤ (1 / (2 * C_lip)) ^ 2 := by linarith [ht.2, hη_le_lip]
          have h2 : Real.sqrt (t - t₀) ≤ 1 / (2 * C_lip) :=
            (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
          calc
            C_lip * Real.sqrt (t - t₀) ≤ C_lip * (1 / (2 * C_lip)) :=
              mul_le_mul_of_nonneg_left h2 hC_lip_pos.le
            _ = 1 / 2 := by field_simp [hC_lip_pos.ne']
        exact (hsub.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoeff_le (Real.sqrt_nonneg _)) hD)).trans
          (mul_le_mul_of_nonneg_right hsq_η hD)
    let w₀ : ℝ → ℝ := fun t ↦ if t ≤ t₀ then v_prev t else v_prev t₀
    have hw₀_c : ContinuousOn w₀ (Set.Icc 0 t₁) := by
      have hcl : ContinuousOn (fun t : ℝ ↦ min t₀ t) (Set.Icc 0 t₁) :=
        (continuous_const.min continuous_id).continuousOn
      refine (hv_cont.comp hcl fun t ht ↦ ⟨le_min ht₀ ht.1, min_le_left _ _⟩).congr fun t _ ↦ ?_
      dsimp only [w₀, Function.comp_apply]
      split_ifs with hle
      · rw [min_eq_right hle]
      · rw [min_eq_left (not_le.mp hle).le]
    have hw₀_p : ∀ τ ∈ Set.Icc 0 t₀, w₀ τ = v_prev τ := fun _ hτ ↦ by
      simp only [w₀, hτ.2, ↓reduceIte]
    have hw₀_M₁ : ∀ τ ∈ Set.Icc 0 t₁, |w₀ τ| ≤ M₁ := by
      intro τ hτ
      dsimp only [w₀]
      split_ifs with hle
      · exact hv_M₁ τ ⟨hτ.1, hle⟩
      · exact hv_M₁ t₀ ⟨ht₀, le_rfl⟩
    have hw₀_b : ∀ τ ∈ Set.Icc 0 t₁, |w₀ τ| ≤ M_ball :=
      fun τ hτ ↦ (hw₀_M₁ τ hτ).trans hM₁_le_ball
    have hw₀_op_R₀ : ∀ t ∈ Set.Icc 0 t₁, |volterraIntegralOp t₁ s₀ u₀ q w₀ t| ≤ R₀ := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp only [volterraIntegralOp_def, le_rfl, ↓reduceIte]
        have hGs := hG s₀ ⟨hs₀.le, le_rfl⟩
        have : 0 ≤ 4 * T_max * B_sep * W₀ * Mq := by positivity
        have : 0 ≤ 2 * T_max * B_sep * W₀ * M₁ := by positivity
        have : 0 ≤ (M₁ ^ 2 / Real.sqrt Real.pi) * Real.sqrt T_max := by positivity
        linarith [hR₀_def]
      · simp only [volterraIntegralOp_def, not_le.mpr ht_pos, ↓reduceIte, stefanLayerTempX_def]
        set sw₀ := volterraCurve s₀ w₀
        obtain ⟨_, hsw₀_lip, hsw₀_hi⟩ := volterraCurve_lip_and_bdd (s₀ := s₀) hw₀_c hw₀_M₁
        have hsw₀_lo := hlo_of_ball w₀ hw₀_c hw₀_p hw₀_b
        have hw₀_meas : AEStronglyMeasurable w₀ (volume.restrict (Set.Ioc 0 t₁)) :=
          (hw₀_c.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
        have hq_meas : AEStronglyMeasurable q (volume.restrict (Set.Ioc 0 t₁)) :=
          aestronglyMeasurable_of_isPiecewiseContinuousOnIci hq ht₁_pos.le
        have hMq₁ : ∀ τ ∈ Set.Icc 0 t₁, |q τ| ≤ Mq :=
          fun τ hτ ↦ hMq τ ⟨hτ.1, hτ.2.trans ht₁_max⟩
        have hm_t₁ : t₁ * M₁ ≤ T_max * M₁ := mul_le_mul_of_nonneg_right ht₁_max hM₁_nn
        have hsw₀_W₀ : ∀ τ ∈ Set.Icc 0 t₁, sw₀ τ ∈ Set.Icc σ₀ W₀ := by
          intro τ hτ
          have h1 := (le_abs_self _).trans (hsw₀_hi τ hτ)
          rw [abs_of_pos hs₀, max_eq_left hM₁_nn] at h1
          exact ⟨hsw₀_lo τ hτ, by linarith [hW₀_def]⟩
        have hb1 := abs_two_mul_initPotentialX_le hs₀ hu₀ hbc hG (sw₀ t) ht_pos
        have hb2 : |4 * curvePotentialX t₁ (fun _ ↦ 0) q (sw₀ t) t| ≤
            4 * T_max * B_sep * W₀ * Mq := by
          rw [curvePotentialX_eq_integral_t (L := 0) (fun _ _ _ _ ↦ by simp) hq_meas hMq₁
            (sw₀ t) ht, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), ← Real.norm_eq_abs]
          have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
            (C := B_sep * W₀ * Mq)
            (f := fun τ ↦ causalHeatKernelX (sw₀ t - 0) (t - τ) * q τ) fun τ hτ ↦ by
              rw [Set.uIoc_of_le ht_pos.le] at hτ
              rw [sub_zero, Real.norm_eq_abs, abs_mul]
              have hz := hsw₀_W₀ t ht
              have hz_pos : 0 < sw₀ t := hσ₀.trans_le hz.1
              have hsep : σ₀ ≤ |sw₀ t| := by
                rw [abs_of_pos hz_pos]
                exact hz.1
              have hk := (hB hsep (t - τ)).2.1
              rw [abs_of_pos hz_pos] at hk
              exact mul_le_mul (hk.trans (mul_le_mul_of_nonneg_left hz.2 hB_pos.le))
                (hMq₁ τ ⟨hτ.1.le, hτ.2.trans ht.2⟩) (abs_nonneg _) (by positivity)
          simp only [sub_zero] at hn ⊢
          rw [abs_of_pos ht_pos] at hn
          have ht_le : t ≤ T_max := ht.2.trans ht₁_max
          have hmul : B_sep * W₀ * Mq * t ≤ T_max * B_sep * W₀ * Mq := by
            calc
              B_sep * W₀ * Mq * t ≤ B_sep * W₀ * Mq * T_max :=
                mul_le_mul_of_nonneg_left ht_le (by positivity)
              _ = T_max * B_sep * W₀ * Mq := by ring
          linarith
        have hb3 : |2 * curvePotentialX t₁ sw₀ w₀ (sw₀ t) t| ≤
            (M₁ ^ 2 / Real.sqrt Real.pi) * Real.sqrt T_max := by
          rw [curvePotentialX_eq_integral_t hsw₀_lip hw₀_meas hw₀_M₁ (sw₀ t) ht,
            abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
          have hc := abs_integral_onCurveKernelX_le_sqrt le_rfl ht.1 ht.2 hsw₀_lip hw₀_M₁
          rw [sub_zero, max_eq_left hM₁_nn] at hc
          have hsq : Real.sqrt t ≤ Real.sqrt T_max := Real.sqrt_le_sqrt (ht.2.trans ht₁_max)
          calc
            2 * |∫ τ in (0 : ℝ)..t, causalHeatKernelX (sw₀ t - sw₀ τ) (t - τ) * w₀ τ| ≤
                2 * ((M₁ * M₁ / (2 * Real.sqrt Real.pi)) * Real.sqrt T_max) :=
              mul_le_mul_of_nonneg_left
                (hc.trans (mul_le_mul_of_nonneg_left hsq (by positivity))) zero_le_two
            _ = (M₁ ^ 2 / Real.sqrt Real.pi) * Real.sqrt T_max := by ring
        have hsw₀_nlip : ∀ a ∈ Set.Icc 0 t₁, ∀ b ∈ Set.Icc 0 t₁,
            |-sw₀ a - -sw₀ b| ≤ M₁ * |a - b| := by
          intro a ha b hb
          rw [show -sw₀ a - -sw₀ b = -(sw₀ a - sw₀ b) by ring, abs_neg]
          exact hsw₀_lip a ha b hb
        have hb4 : |2 * curvePotentialX t₁ (fun τ ↦ -sw₀ τ) w₀ (sw₀ t) t| ≤
            2 * T_max * B_sep * W₀ * M₁ := by
          rw [curvePotentialX_eq_integral_t hsw₀_nlip hw₀_meas hw₀_M₁ (sw₀ t) ht,
            abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), ← Real.norm_eq_abs]
          have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
            (C := B_sep * W₀ * M₁)
            (f := fun τ ↦ causalHeatKernelX (sw₀ t - -sw₀ τ) (t - τ) * w₀ τ) fun τ hτ ↦ by
              rw [Set.uIoc_of_le ht_pos.le] at hτ
              have hτ_1 : τ ∈ Set.Icc 0 t₁ := ⟨hτ.1.le, hτ.2.trans ht.2⟩
              rw [sub_neg_eq_add, Real.norm_eq_abs, abs_mul]
              have hzt := (le_abs_self _).trans (hsw₀_hi t ht)
              have hzτ := (le_abs_self _).trans (hsw₀_hi τ hτ_1)
              rw [abs_of_pos hs₀, max_eq_left hM₁_nn] at hzt hzτ
              have hsum_pos : 0 < sw₀ t + sw₀ τ := by
                linarith [hsw₀_lo t ht, hsw₀_lo τ hτ_1, hσ₀]
              have hsep : σ₀ ≤ |sw₀ t + sw₀ τ| := by
                rw [abs_of_pos hsum_pos]
                linarith [hsw₀_lo t ht, hsw₀_lo τ hτ_1, hσ₀]
              have hsum_W₀ : sw₀ t + sw₀ τ ≤ W₀ := by linarith [hW₀_def]
              have hk := (hB hsep (t - τ)).2.1
              rw [abs_of_pos hsum_pos] at hk
              exact mul_le_mul (hk.trans (mul_le_mul_of_nonneg_left hsum_W₀ hB_pos.le))
                (hw₀_M₁ τ hτ_1) (abs_nonneg _) (by positivity)
          rw [sub_zero, abs_of_pos ht_pos] at hn
          have ht_le : t ≤ T_max := ht.2.trans ht₁_max
          have hmul : B_sep * W₀ * M₁ * t ≤ T_max * B_sep * W₀ * M₁ := by
            calc
              B_sep * W₀ * M₁ * t ≤ B_sep * W₀ * M₁ * T_max :=
                mul_le_mul_of_nonneg_left ht_le (by positivity)
              _ = T_max * B_sep * W₀ * M₁ := by ring
          linarith
        have hrew : 2 * (initPotentialX s₀ u₀ (sw₀ t) t +
            2 * curvePotentialX t₁ (fun _ ↦ 0) q (sw₀ t) t +
            curvePotentialX t₁ sw₀ w₀ (sw₀ t) t +
            curvePotentialX t₁ (fun τ ↦ -sw₀ τ) w₀ (sw₀ t) t) =
            (2 * initPotentialX s₀ u₀ (sw₀ t) t) +
              (4 * curvePotentialX t₁ (fun _ ↦ 0) q (sw₀ t) t) +
              (2 * curvePotentialX t₁ sw₀ w₀ (sw₀ t) t) +
              (2 * curvePotentialX t₁ (fun τ ↦ -sw₀ τ) w₀ (sw₀ t) t) := by ring
        rw [hrew]
        have htri1 := abs_add_le
          ((2 * initPotentialX s₀ u₀ (sw₀ t) t) +
            (4 * curvePotentialX t₁ (fun _ ↦ 0) q (sw₀ t) t) +
            (2 * curvePotentialX t₁ sw₀ w₀ (sw₀ t) t))
          (2 * curvePotentialX t₁ (fun τ ↦ -sw₀ τ) w₀ (sw₀ t) t)
        have htri2 := abs_add_le
          ((2 * initPotentialX s₀ u₀ (sw₀ t) t) +
            (4 * curvePotentialX t₁ (fun _ ↦ 0) q (sw₀ t) t))
          (2 * curvePotentialX t₁ sw₀ w₀ (sw₀ t) t)
        have htri3 := abs_add_le (2 * initPotentialX s₀ u₀ (sw₀ t) t)
          (4 * curvePotentialX t₁ (fun _ ↦ 0) q (sw₀ t) t)
        linarith [hR₀_def]
    have hself : ∀ w : ℝ → ℝ,
        ContinuousOn w (Set.Icc 0 t₁) →
        (∀ t ∈ Set.Icc 0 t₀, w t = v_prev t) →
        (∀ t ∈ Set.Icc 0 t₁, |w t| ≤ M_ball) →
        ContinuousOn (volterraIntegralOp t₁ s₀ u₀ q w) (Set.Icc 0 t₁) ∧
          (∀ t ∈ Set.Icc 0 t₀, volterraIntegralOp t₁ s₀ u₀ q w t = v_prev t) ∧
          ∀ t ∈ Set.Icc 0 t₁, |volterraIntegralOp t₁ s₀ u₀ q w t| ≤ M_ball := by
      intro w hw_c hw_p hw_b
      refine ⟨continuousOn_volterraIntegralOp ht₁_pos hs₀ hu₀ hbc hq hw_c
          (fun τ hτ ↦ hσ₀.trans_le (hlo_of_ball w hw_c hw_p hw_b τ hτ)),
        h_past_op w hw_c hw_p hw_b, fun t ht ↦ ?_⟩
      have hc0 := hcontr w w₀ (M_ball + M₁) (by positivity) hw_c hw₀_c hw_p hw₀_p hw_b hw₀_b
        (fun τ hτ ↦ (abs_sub _ _).trans (add_le_add (hw_b τ ⟨ht₀.trans hτ.1, hτ.2⟩)
          (hw₀_M₁ τ ⟨ht₀.trans hτ.1, hτ.2⟩))) t ht
      have hr0 := hw₀_op_R₀ t ht
      have htri := abs_add_le (volterraIntegralOp t₁ s₀ u₀ q w₀ t)
        (volterraIntegralOp t₁ s₀ u₀ q w t - volterraIntegralOp t₁ s₀ u₀ q w₀ t)
      rw [add_sub_cancel] at htri
      linarith [hM_ball_def]
    obtain ⟨v₁, hv₁_c, hv₁_p, hv₁_b, hv₁_fix⟩ := exists_fixed_of_half_contraction ht₀ hlt
      hM_ball_pos.le hv_cont (fun t ht ↦ (hv_M₁ t ht).trans hM₁_le_ball) hself hcontr
    refine ⟨v₁, hv₁_c, ?_,
      fun t ht ↦ ⟨volterraCurve_def s₀ v₁ t, hσ₀.trans_le (hlo_of_ball v₁ hv₁_c hv₁_p hv₁_b t ht)⟩,
      fun t ht ↦ ?_⟩
    · have h0 := hv₁_fix 0 ⟨le_rfl, ht₁_pos.le⟩
      simp only [volterraIntegralOp_def, le_rfl, ↓reduceIte] at h0
      exact h0.symm
    · have ht_eq := hv₁_fix t ⟨ht.1.le, ht.2⟩
      simp only [volterraIntegralOp_def, not_le.mpr ht.1, ↓reduceIte] at ht_eq
      exact ht_eq.symm
  set K : ℕ := Nat.floor (T_max / η_step) + 1
  have hK_pos : 0 < (K : ℝ) := by positivity
  set Δ : ℝ := T_max / (K : ℝ)
  have hΔ_pos : 0 < Δ := div_pos hT_max hK_pos
  have hΔ_le_η : Δ ≤ η_step := by
    have hK_eq : (K : ℝ) = (Nat.floor (T_max / η_step) : ℝ) + 1 := by exact_mod_cast rfl
    dsimp only [Δ]
    rw [div_le_iff₀ hK_pos, hK_eq]
    exact ((div_lt_iff₀ hη_pos).mp (Nat.lt_floor_add_one (T_max / η_step))).le.trans_eq
      (mul_comm _ _)
  have hind : ∀ j : ℕ, j ≤ K → ((j : ℝ) * Δ = 0 ∨
      ∃ v : ℝ → ℝ, IsHorizonVolterraPair ((j : ℝ) * Δ) s₀ u₀ q v (volterraCurve s₀ v)) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact Or.inl (by simp)
    | succ j ih =>
      intro hj
      have hj_le : j ≤ K := Nat.le_of_succ_le hj
      have ht₀_nn : 0 ≤ (j : ℝ) * Δ := by positivity
      have hlt_step : (j : ℝ) * Δ < ((j + 1 : ℕ) : ℝ) * Δ := by
        push_cast
        linarith
      have ht₁_max : ((j + 1 : ℕ) : ℝ) * Δ ≤ T_max := by
        dsimp only [Δ]
        have hj_cast : ((j + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hj
        calc
          ((j + 1 : ℕ) : ℝ) * (T_max / (K : ℝ)) ≤ (K : ℝ) * (T_max / (K : ℝ)) :=
            mul_le_mul_of_nonneg_right hj_cast (div_nonneg hT_max.le hK_pos.le)
          _ = T_max := mul_div_cancel₀ T_max hK_pos.ne'
      have hdiff_Δ : ((j + 1 : ℕ) : ℝ) * Δ - (j : ℝ) * Δ ≤ η_step := by
        push_cast
        linarith
      exact Or.inr (hstep_ext ht₀_nn hlt_step ht₁_max hdiff_Δ (ih hj_le))
  rcases hind K le_rfl with h0_eq | hex
  · exfalso
    have hKΔ : (K : ℝ) * Δ = T_max := mul_div_cancel₀ T_max hK_pos.ne'
    linarith
  · have hKΔ : (K : ℝ) * Δ = T_max := mul_div_cancel₀ T_max hK_pos.ne'
    rwa [hKΔ] at hex

/-- **Global normalized classical existence**: for `0 < s₀`, `u₀ ∈ C¹([0, s₀])` with `u₀ ≥ 0` and
`u₀(s₀) = 0`, and piecewise continuous `q ≥ 0` bounded above on `[0, ∞)`, there exists a global
classical solution `(u, s)` of `PDE.IsOnePhaseStefanSolution 1 1 1 0 s₀ u₀ q u s`. -/
theorem exists_isOnePhaseStefanSolution_normalized {s₀ : ℝ} {u₀ q : ℝ → ℝ}
    (hs₀ : 0 < s₀) (hu₀ : ContDiffOn ℝ 1 u₀ (Set.Icc 0 s₀))
    (hu₀_nn : ∀ x ∈ Set.Icc 0 s₀, 0 ≤ u₀ x) (hbc : u₀ s₀ = 0)
    (hq : PDE.IsPiecewiseContinuousOnIci q)
    (hq_nn : ∀ t ≥ 0, 0 ≤ q t) (hq_bdd : ∃ B : ℝ, ∀ t ≥ 0, q t ≤ B) :
    ∃ (u : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
      PDE.IsOnePhaseStefanSolution 1 1 1 0 s₀ u₀ q u s := by
  obtain ⟨B, hB⟩ := hq_bdd
  have hex_n : ∀ n : ℕ, ∃ v : ℝ → ℝ,
      IsHorizonVolterraPair ((n : ℝ) + 1) s₀ u₀ q v (volterraCurve s₀ v) :=
    fun n ↦ exists_volterraPair_horizon (by positivity) hs₀ hu₀ hu₀_nn hbc hq
      (fun t ht ↦ hq_nn t ht.1) (fun t ht ↦ hB t ht.1)
  choose v_fam hv_fam using hex_n
  refine exists_isOnePhaseStefanSolution_of_volterraFamily hs₀ hu₀ hbc hq hv_fam fun m n hmn ↦ ?_
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have hmn_le : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
  exact volterraPair_unique hm_nn hs₀ hu₀ hbc hq (hv_fam m)
    ((hv_fam n).mono_horizon hm_nn hmn_le hq)

end PaperLib.PDE
