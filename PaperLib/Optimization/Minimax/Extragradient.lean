/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Minimax.SaddleOperator

import Mathlib.Topology.MetricSpace.Sequences

/-!
# Korpelevich's Projected Extragradient Method

Convergence theory ($O(1/T)$ ergodic variational-inequality rates, Fejér monotonicity,
squared-step summability, asymptotic regularity, and finite-dimensional last-iterate convergence)
for Korpelevich's two-projection extragradient (EG) method on monotone Lipschitz variational
inequalities.

## Main declarations

- **Korpelevich's projected extragradient method (`Optimization`)**:
  `extragradientMid`, `extragradientStep`, `extragradientSeq`, `extragradientMidSeq`,
  `inner_extragradientMid_sub_le`, `inner_extragradientMid_sub_le_mid`,
  `inner_extragradientMidSeq_sub_le`, `inner_extragradientMidSeq_sub_le_global`,
  `ergodic_vi_extragradient_le`, `ergodic_vi_extragradient_le_global`,
  `norm_extragradientSeq_succ_sub_mid_sq_le`, `norm_extragradientSeq_antitone`,
  `summable_norm_extragradientSeq_succ_sub_mid_sq`, `summable_norm_extragradientMidSeq_sub_sq`,
  `tendsto_extragradientSeq_succ_sub_mid_zero`, `tendsto_extragradientMidSeq_sub_zero`,
  `tendsto_extragradientSeq_succ_sub_zero`, `exists_tendsto_extragradientSeq`,
  `exists_tendsto_extragradientSeq_global`.

## References

* Yi Huang, Ziyang Meng, Jian Sun, Wei Ren, *A Unified Distributed Method for Constrained
  Networked Optimization via Saddle-Point Dynamics*, arXiv:2307.07318 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Optimization
/-! ### Shared Convergence Helpers -/

section SharedHelpers

private lemma tendsto_zero_of_norm_sq_tendsto_zero {V : Type*} [NormedAddCommGroup V]
    {u : ℕ → V} (hsq : Tendsto (fun k ↦ ‖u k‖ ^ 2) atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε; obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsq (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖u n‖)] at hlt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg (u n))]; nlinarith [norm_nonneg (u n)]

private lemma tendsto_zero_of_summable_norm_sq {V : Type*} [NormedAddCommGroup V]
    {u : ℕ → V} (h : Summable (fun k ↦ ‖u k‖ ^ 2)) : Tendsto u atTop (𝓝 0) :=
  tendsto_zero_of_norm_sq_tendsto_zero h.tendsto_atTop_zero

private lemma vi_inner_nonneg_of_sol {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Set H} {F : H → H} (hmono : GameTheory.IsMonotoneOperatorOn K F)
    {zStar w : H} (hsol : GameTheory.IsVariationalInequalitySol K F zStar) (hw : w ∈ K) :
    0 ≤ ⟪w - zStar, F w⟫_ℝ := by
  have hm := hmono w hw zStar hsol.1; have hs := hsol.2 w hw
  rw [real_inner_comm]; rw [inner_sub_left] at hm; linarith

private lemma summable_of_descent_sq {u b : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hdesc : ∀ k, u (k + 1) + c * b k ≤ u k) (hu_nn : ∀ k, 0 ≤ u k) (hb_nn : ∀ k, 0 ≤ b k) :
    Summable b := by
  have hscaled : Summable (fun k ↦ c * b k) := by
    refine summable_of_sum_range_le (fun k ↦ mul_nonneg hc.le (hb_nn k)) (c := u 0) fun N ↦ ?_
    calc ∑ k ∈ Finset.range N, c * b k ≤ ∑ k ∈ Finset.range N, (u k - u (k + 1)) :=
          Finset.sum_le_sum fun k _ ↦ by linarith [hdesc k]
      _ = u 0 - u N := Finset.sum_range_sub' u N
      _ ≤ u 0 := sub_le_self _ (hu_nn N)
  simpa only [inv_mul_cancel_left₀ hc.ne'] using hscaled.mul_left c⁻¹

private lemma ergodic_telescoping_bound {V : ℕ → ℝ} {g : ℕ → ℝ} {z₀_norm_sq α : ℝ}
    (hVT : ∀ k, 0 ≤ V k) (hV0 : V 0 ≤ (2 * α)⁻¹ * z₀_norm_sq)
    (hstep : ∀ k, g k ≤ V k - V (k + 1)) (T : ℕ) :
    (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, g k ≤ (2 * α * (T : ℝ))⁻¹ * z₀_norm_sq := by
  have hsum : ∑ k ∈ Finset.range T, g k ≤ (2 * α)⁻¹ * z₀_norm_sq :=
    calc ∑ k ∈ Finset.range T, g k ≤ ∑ k ∈ Finset.range T, (V k - V (k + 1)) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
      _ = V 0 - V T := Finset.sum_range_sub' V T
      _ ≤ V 0 := sub_le_self _ (hVT T)
      _ ≤ (2 * α)⁻¹ * z₀_norm_sq := hV0
  calc (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, g k
      ≤ (T : ℝ)⁻¹ * ((2 * α)⁻¹ * z₀_norm_sq) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (2 * α * (T : ℝ))⁻¹ * z₀_norm_sq := by
        rw [← mul_assoc, ← mul_inv, mul_comm (T : ℝ) (2 * α)]

private lemma proj_sub_inner_limit_sol {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Set H} {F : H → H} {zSub zNext err : ℕ → H} {zInf : H} {α : ℝ}
    (hα : 0 < α) (hzInf : zInf ∈ K)
    (hproj : ∀ j y, y ∈ K →
      ⟪(zSub j - zNext j) - err j, y - zNext j⟫_ℝ ≤ α * ⟪F (zSub j), y - zNext j⟫_ℝ)
    (hlim_z : Tendsto zSub atTop (𝓝 zInf))
    (hlim_next : Tendsto zNext atTop (𝓝 zInf))
    (hlim_err : Tendsto err atTop (𝓝 0))
    (hlim_F : Tendsto (fun j ↦ F (zSub j)) atTop (𝓝 (F zInf))) :
    GameTheory.IsVariationalInequalitySol K F zInf := by
  refine ⟨hzInf, fun y hy ↦ ?_⟩
  have hlim_ineq := le_of_tendsto_of_tendsto
    (((hlim_z.sub hlim_next).sub hlim_err).inner (tendsto_const_nhds.sub hlim_next))
    (tendsto_const_nhds.mul (hlim_F.inner (tendsto_const_nhds.sub hlim_next)))
    (Eventually.of_forall fun j ↦ hproj j y hy)
  rw [sub_self, sub_zero, inner_zero_left] at hlim_ineq
  exact (mul_nonneg_iff_of_pos_left hα).mp hlim_ineq

end SharedHelpers

/-! ### Korpelevich's Projected Extragradient (EG) Method -/

section ExtragradientMethod

section ExtragradientDefs
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Predictor midpoint `z_{k+1/2} = P_K(z - α F(z))` in Korpelevich's extragradient method. -/
noncomputable def extragradientMid (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (z : H) : H :=
  GameTheory.hilbertProjection K hne hcomp hconv (z - α • F z)

theorem extragradientMid_def (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) (α : ℝ) :
    extragradientMid K hne hcomp hconv F α =
      fun z ↦ GameTheory.hilbertProjection K hne hcomp hconv (z - α • F z) := rfl

@[simp, grind =] theorem extragradientMid_apply (K : Set H) (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (z : H) :
    extragradientMid K hne hcomp hconv F α z =
      GameTheory.hilbertProjection K hne hcomp hconv (z - α • F z) := rfl

theorem extragradientMid_mem (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (z : H) :
    extragradientMid K hne hcomp hconv F α z ∈ K :=
  GameTheory.hilbertProjection_mem K hne hcomp hconv _

/-- Extragradient update `z_{k+1} = P_K(z - α F(P_K(z - α F(z))))`. -/
noncomputable def extragradientStep (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (z : H) : H :=
  GameTheory.hilbertProjection K hne hcomp hconv
    (z - α • F (extragradientMid K hne hcomp hconv F α z))

theorem extragradientStep_def (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) (α : ℝ) :
    extragradientStep K hne hcomp hconv F α =
      fun z ↦ GameTheory.hilbertProjection K hne hcomp hconv
        (z - α • F (extragradientMid K hne hcomp hconv F α z)) := rfl

@[simp, grind =] theorem extragradientStep_apply (K : Set H) (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (z : H) :
    extragradientStep K hne hcomp hconv F α z =
      GameTheory.hilbertProjection K hne hcomp hconv
        (z - α • F (extragradientMid K hne hcomp hconv F α z)) := rfl

theorem extragradientStep_mem (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (z : H) :
    extragradientStep K hne hcomp hconv F α z ∈ K :=
  GameTheory.hilbertProjection_mem K hne hcomp hconv _

/-- Sequence of iterates generated by Korpelevich's projected extragradient method from `z₀`. -/
noncomputable def extragradientSeq (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (z₀ : H) : ℕ → H
  | 0 => z₀
  | k + 1 => extragradientStep K hne hcomp hconv F α (extragradientSeq K hne hcomp hconv F α z₀ k)

theorem extragradientSeq_def (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (z₀ : H) :
    ∀ k : ℕ, extragradientSeq K hne hcomp hconv F α z₀ k =
      match k with
      | 0 => z₀
      | m + 1 =>
          extragradientStep K hne hcomp hconv F α (extragradientSeq K hne hcomp hconv F α z₀ m)
  | 0 => rfl
  | _ + 1 => rfl

@[simp, grind =] theorem extragradientSeq_zero (K : Set H) (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (z₀ : H) :
    extragradientSeq K hne hcomp hconv F α z₀ 0 = z₀ := rfl

@[simp, grind =] theorem extragradientSeq_succ (K : Set H) (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (z₀ : H) (k : ℕ) :
    extragradientSeq K hne hcomp hconv F α z₀ (k + 1) =
      extragradientStep K hne hcomp hconv F α (extragradientSeq K hne hcomp hconv F α z₀ k) := rfl

theorem extragradientSeq_mem_of_pos (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (z₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    extragradientSeq K hne hcomp hconv F α z₀ k ∈ K := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  exact extragradientStep_mem K hne hcomp hconv F α _

theorem extragradientSeq_mem (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) (α : ℝ) {z₀ : H} (hz₀ : z₀ ∈ K) (k : ℕ) :
    extragradientSeq K hne hcomp hconv F α z₀ k ∈ K := by
  cases k with | zero => exact hz₀ | succ _ => exact extragradientStep_mem K hne hcomp hconv F α _

/-- Sequence of predictor midpoints `z_{k+1/2} = extragradientMid ... (z_k)`. -/
noncomputable def extragradientMidSeq (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (z₀ : H) (k : ℕ) : H :=
  extragradientMid K hne hcomp hconv F α (extragradientSeq K hne hcomp hconv F α z₀ k)

theorem extragradientMidSeq_def (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (z₀ : H) :
    extragradientMidSeq K hne hcomp hconv F α z₀ =
      fun k ↦ extragradientMid K hne hcomp hconv F α
        (extragradientSeq K hne hcomp hconv F α z₀ k) := rfl

@[simp, grind =] theorem extragradientMidSeq_apply (K : Set H) (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (z₀ : H) (k : ℕ) :
    extragradientMidSeq K hne hcomp hconv F α z₀ k =
      extragradientMid K hne hcomp hconv F α (extragradientSeq K hne hcomp hconv F α z₀ k) := rfl

theorem extragradientMidSeq_mem (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (z₀ : H) (k : ℕ) :
    extragradientMidSeq K hne hcomp hconv F α z₀ k ∈ K :=
  extragradientMid_mem K hne hcomp hconv F α _
end ExtragradientDefs

section ExtragradientTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma extragradient_core_step_ineq {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : H → H} {α κ : ℝ} (hα : 0 < α) (zCurr : H)
    (hlip : ‖F zCurr - F (extragradientMid K hne hcomp hconv F α zCurr)‖ ≤
      κ * ‖zCurr - extragradientMid K hne hcomp hconv F α zCurr‖) {z : H} (hz : z ∈ K) :
    2 * α * ⟪extragradientMid K hne hcomp hconv F α zCurr - z,
        F (extragradientMid K hne hcomp hconv F α zCurr)⟫_ℝ ≤
      ‖zCurr - z‖ ^ 2 - ‖extragradientStep K hne hcomp hconv F α zCurr - z‖ ^ 2 -
        ‖extragradientStep K hne hcomp hconv F α zCurr -
          extragradientMid K hne hcomp hconv F α zCurr‖ ^ 2 -
        ‖extragradientMid K hne hcomp hconv F α zCurr - zCurr‖ ^ 2 +
        2 * α * κ * ‖extragradientMid K hne hcomp hconv F α zCurr - zCurr‖ *
          ‖extragradientStep K hne hcomp hconv F α zCurr -
            extragradientMid K hne hcomp hconv F α zCurr‖ := by
  set zMid := extragradientMid K hne hcomp hconv F α zCurr
  set zNext := extragradientStep K hne hcomp hconv F α zCurr
  have hproj_next := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv
    (zCurr - α • F zMid) hz
  change ⟪(zCurr - α • F zMid) - zNext, z - zNext⟫_ℝ ≤ 0 at hproj_next
  have hnext_vi : α * ⟪zNext - z, F zMid⟫_ℝ ≤ ⟪zNext - zCurr, z - zNext⟫_ℝ := by
    rw [show (zCurr - α • F zMid) - zNext = -(zNext - zCurr) - α • F zMid by abel,
      inner_sub_left, inner_neg_left, real_inner_smul_left] at hproj_next
    have hrev : z - zNext = -(zNext - z) := by abel
    have hcomm : ⟪F zMid, zNext - z⟫_ℝ = ⟪zNext - z, F zMid⟫_ℝ := real_inner_comm _ _
    rw [hrev, inner_neg_right, inner_neg_right, hcomm] at hproj_next
    rw [hrev, inner_neg_right]; linarith
  have h3pt := norm_sub_sq_eq_of_prox_perturbation (F := fun _ : H ↦ (0 : H))
    (by simp : zNext = zCurr - (0 : ℝ) • (0 : H) + (zNext - zCurr)) z
  simp only [mul_zero, zero_mul, sub_zero] at h3pt
  have hnext_Fmid : 2 * α * ⟪zNext - z, F zMid⟫_ℝ ≤
      ‖zCurr - z‖ ^ 2 - ‖zNext - z‖ ^ 2 - ‖zNext - zCurr‖ ^ 2 := by
    have hrev : z - zNext = -(zNext - z) := by abel
    rw [hrev, inner_neg_right] at hnext_vi; linarith
  have hproj_mid := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv
    (zCurr - α • F zCurr) (extragradientStep_mem K hne hcomp hconv F α zCurr)
  change ⟪(zCurr - α • F zCurr) - zMid, zNext - zMid⟫_ℝ ≤ 0 at hproj_mid
  have hmid_inner : ⟪zCurr - zMid, zNext - zMid⟫_ℝ ≤ α * ⟪F zCurr, zNext - zMid⟫_ℝ := by
    rw [show (zCurr - α • F zCurr) - zMid = (zCurr - zMid) - α • F zCurr by abel,
      inner_sub_left, real_inner_smul_left] at hproj_mid; linarith
  have hnorm_split : ‖zNext - zCurr‖ ^ 2 =
      ‖zNext - zMid‖ ^ 2 + ‖zMid - zCurr‖ ^ 2 - 2 * ⟪zCurr - zMid, zNext - zMid⟫_ℝ := by
    rw [show zNext - zCurr = (zNext - zMid) - (zCurr - zMid) by abel,
      norm_sub_sq_real, norm_sub_rev zCurr zMid, real_inner_comm]; ring
  have hsplit_F : 2 * α * ⟪zMid - z, F zMid⟫_ℝ =
      2 * α * ⟪zNext - z, F zMid⟫_ℝ - 2 * α * ⟪zNext - zMid, F zMid⟫_ℝ := by
    rw [show zMid - z = (zNext - z) - (zNext - zMid) by abel, inner_sub_left]; ring
  have hcs : ⟪F zCurr - F zMid, zNext - zMid⟫_ℝ ≤ κ * ‖zMid - zCurr‖ * ‖zNext - zMid‖ := by
    calc ⟪F zCurr - F zMid, zNext - zMid⟫_ℝ
        ≤ ‖F zCurr - F zMid‖ * ‖zNext - zMid‖ := real_inner_le_norm _ _
      _ ≤ (κ * ‖zCurr - zMid‖) * ‖zNext - zMid‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
      _ = κ * ‖zMid - zCurr‖ * ‖zNext - zMid‖ := by rw [norm_sub_rev zCurr zMid, mul_assoc]
  have hinner_diff : ⟪F zCurr, zNext - zMid⟫_ℝ - ⟪zNext - zMid, F zMid⟫_ℝ =
      ⟪F zCurr - F zMid, zNext - zMid⟫_ℝ := by
    rw [show ⟪zNext - zMid, F zMid⟫_ℝ = ⟪F zMid, zNext - zMid⟫_ℝ from real_inner_comm _ _,
      inner_sub_left]
  have hmid_bound : 2 * α * ⟪F zCurr, zNext - zMid⟫_ℝ - 2 * α * ⟪zNext - zMid, F zMid⟫_ℝ ≤
      2 * α * κ * ‖zMid - zCurr‖ * ‖zNext - zMid‖ := by
    have hm := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * α)
    rw [← mul_sub, hinner_diff]; linarith
  linarith

/-- One-step variational inequality for Korpelevich's extragradient step (dissipation in
`‖z_{k+1} - z_{k+1/2}‖ ^ 2`). -/
theorem inner_extragradientMid_sub_le {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : H → H} {α κ : ℝ} (hα : 0 < α) (zCurr : H)
    (hlip : ‖F zCurr - F (extragradientMid K hne hcomp hconv F α zCurr)‖ ≤
      κ * ‖zCurr - extragradientMid K hne hcomp hconv F α zCurr‖) {z : H} (hz : z ∈ K) :
    ⟪extragradientMid K hne hcomp hconv F α zCurr - z,
        F (extragradientMid K hne hcomp hconv F α zCurr)⟫_ℝ ≤
      (2 * α)⁻¹ * ‖zCurr - z‖ ^ 2 -
        (2 * α)⁻¹ * ‖extragradientStep K hne hcomp hconv F α zCurr - z‖ ^ 2 -
        ((1 - α ^ 2 * κ ^ 2) / (2 * α)) *
          ‖extragradientStep K hne hcomp hconv F α zCurr -
            extragradientMid K hne hcomp hconv F α zCurr‖ ^ 2 := by
  have hcore := extragradient_core_step_ineq hne hcomp hconv hα zCurr hlip hz
  set d₁ := ‖extragradientMid K hne hcomp hconv F α zCurr - zCurr‖
  set d₂ := ‖extragradientStep K hne hcomp hconv F α zCurr -
      extragradientMid K hne hcomp hconv F α zCurr‖
  have hyoung : 2 * α * κ * d₁ * d₂ ≤ d₁ ^ 2 + α ^ 2 * κ ^ 2 * d₂ ^ 2 := by
    nlinarith [sq_nonneg (d₁ - α * κ * d₂)]
  have h2α : 0 < 2 * α := by positivity
  have h2α_ne : (2 * α) ≠ 0 := h2α.ne'
  refine ((le_div_iff₀' h2α).mpr hcore).trans ((div_le_iff₀ h2α).mpr ?_)
  calc ‖zCurr - z‖ ^ 2 - ‖extragradientStep K hne hcomp hconv F α zCurr - z‖ ^ 2 -
        d₂ ^ 2 - d₁ ^ 2 + 2 * α * κ * d₁ * d₂
      ≤ ‖zCurr - z‖ ^ 2 - ‖extragradientStep K hne hcomp hconv F α zCurr - z‖ ^ 2 -
          (1 - α ^ 2 * κ ^ 2) * d₂ ^ 2 := by linarith
    _ = ((2 * α)⁻¹ * ‖zCurr - z‖ ^ 2 -
          (2 * α)⁻¹ * ‖extragradientStep K hne hcomp hconv F α zCurr - z‖ ^ 2 -
          ((1 - α ^ 2 * κ ^ 2) / (2 * α)) * d₂ ^ 2) * (2 * α) := by field_simp

/-- Symmetric one-step variational inequality for Korpelevich's extragradient step (dissipation in
`‖z_{k+1/2} - z_k‖ ^ 2`). -/
theorem inner_extragradientMid_sub_le_mid {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : H → H} {α κ : ℝ} (hα : 0 < α) (zCurr : H)
    (hlip : ‖F zCurr - F (extragradientMid K hne hcomp hconv F α zCurr)‖ ≤
      κ * ‖zCurr - extragradientMid K hne hcomp hconv F α zCurr‖) {z : H} (hz : z ∈ K) :
    ⟪extragradientMid K hne hcomp hconv F α zCurr - z,
        F (extragradientMid K hne hcomp hconv F α zCurr)⟫_ℝ ≤
      (2 * α)⁻¹ * ‖zCurr - z‖ ^ 2 -
        (2 * α)⁻¹ * ‖extragradientStep K hne hcomp hconv F α zCurr - z‖ ^ 2 -
        ((1 - α ^ 2 * κ ^ 2) / (2 * α)) *
          ‖extragradientMid K hne hcomp hconv F α zCurr - zCurr‖ ^ 2 := by
  have hcore := extragradient_core_step_ineq hne hcomp hconv hα zCurr hlip hz
  set d₁ := ‖extragradientMid K hne hcomp hconv F α zCurr - zCurr‖
  set d₂ := ‖extragradientStep K hne hcomp hconv F α zCurr -
      extragradientMid K hne hcomp hconv F α zCurr‖
  have hyoung : 2 * α * κ * d₁ * d₂ ≤ α ^ 2 * κ ^ 2 * d₁ ^ 2 + d₂ ^ 2 := by
    nlinarith [sq_nonneg (α * κ * d₁ - d₂)]
  have h2α : 0 < 2 * α := by positivity
  have h2α_ne : (2 * α) ≠ 0 := h2α.ne'
  refine ((le_div_iff₀' h2α).mpr hcore).trans ((div_le_iff₀ h2α).mpr ?_)
  calc ‖zCurr - z‖ ^ 2 - ‖extragradientStep K hne hcomp hconv F α zCurr - z‖ ^ 2 -
        d₂ ^ 2 - d₁ ^ 2 + 2 * α * κ * d₁ * d₂
      ≤ ‖zCurr - z‖ ^ 2 - ‖extragradientStep K hne hcomp hconv F α zCurr - z‖ ^ 2 -
          (1 - α ^ 2 * κ ^ 2) * d₁ ^ 2 := by linarith
    _ = ((2 * α)⁻¹ * ‖zCurr - z‖ ^ 2 -
          (2 * α)⁻¹ * ‖extragradientStep K hne hcomp hconv F α zCurr - z‖ ^ 2 -
          ((1 - α ^ 2 * κ ^ 2) / (2 * α)) * d₁ ^ 2) * (2 * α) := by field_simp

/-- Sequence one-step variational inequality for `extragradientSeq` when `z₀ ∈ K`. -/
theorem inner_extragradientMidSeq_sub_le {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : H → H} {α κ : ℝ} (hα : 0 < α)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖F x - F y‖ ≤ κ * ‖x - y‖)
    {z₀ : H} (hz₀ : z₀ ∈ K) {z : H} (hz : z ∈ K) (k : ℕ) :
    ⟪extragradientMidSeq K hne hcomp hconv F α z₀ k - z,
        F (extragradientMidSeq K hne hcomp hconv F α z₀ k)⟫_ℝ ≤
      (2 * α)⁻¹ * ‖extragradientSeq K hne hcomp hconv F α z₀ k - z‖ ^ 2 -
        (2 * α)⁻¹ * ‖extragradientSeq K hne hcomp hconv F α z₀ (k + 1) - z‖ ^ 2 -
        ((1 - α ^ 2 * κ ^ 2) / (2 * α)) *
          ‖extragradientSeq K hne hcomp hconv F α z₀ (k + 1) -
            extragradientMidSeq K hne hcomp hconv F α z₀ k‖ ^ 2 :=
  inner_extragradientMid_sub_le hne hcomp hconv hα _
    (hlip _ (extragradientSeq_mem K hne hcomp hconv F α hz₀ k) _
      (extragradientMidSeq_mem K hne hcomp hconv F α z₀ k)) hz

/-- Global-Lipschitz sequence one-step variational inequality for `extragradientSeq`. -/
theorem inner_extragradientMidSeq_sub_le_global {K : Set H} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {F : H → H} {α κ : ℝ} (hα : 0 < α)
    (hlip : ∀ x y, ‖F x - F y‖ ≤ κ * ‖x - y‖) (z₀ : H) {z : H} (hz : z ∈ K) (k : ℕ) :
    ⟪extragradientMidSeq K hne hcomp hconv F α z₀ k - z,
        F (extragradientMidSeq K hne hcomp hconv F α z₀ k)⟫_ℝ ≤
      (2 * α)⁻¹ * ‖extragradientSeq K hne hcomp hconv F α z₀ k - z‖ ^ 2 -
        (2 * α)⁻¹ * ‖extragradientSeq K hne hcomp hconv F α z₀ (k + 1) - z‖ ^ 2 -
        ((1 - α ^ 2 * κ ^ 2) / (2 * α)) *
          ‖extragradientSeq K hne hcomp hconv F α z₀ (k + 1) -
            extragradientMidSeq K hne hcomp hconv F α z₀ k‖ ^ 2 :=
  inner_extragradientMid_sub_le hne hcomp hconv hα _ (hlip _ _) hz

private lemma ergodic_vi_extragradient_aux {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : H → H} {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ)
    (hstep : α * κ ≤ 1) (z₀ : H)
    (hlip : ∀ k, ‖F (extragradientSeq K hne hcomp hconv F α z₀ k) -
      F (extragradientMidSeq K hne hcomp hconv F α z₀ k)‖ ≤
      κ * ‖extragradientSeq K hne hcomp hconv F α z₀ k -
        extragradientMidSeq K hne hcomp hconv F α z₀ k‖)
    {z : H} (hz : z ∈ K) (T : ℕ) :
    (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T,
        ⟪extragradientMidSeq K hne hcomp hconv F α z₀ k - z,
          F (extragradientMidSeq K hne hcomp hconv F α z₀ k)⟫_ℝ ≤
      (2 * α * (T : ℝ))⁻¹ * ‖z₀ - z‖ ^ 2 := by
  have h1_nn : 0 ≤ 1 - α ^ 2 * κ ^ 2 := by
    have hsq : α ^ 2 * κ ^ 2 ≤ 1 := by
      rw [← mul_pow]; simpa using pow_le_pow_left₀ (mul_nonneg hα.le hκ) hstep 2
    linarith
  have hcoef_nn : 0 ≤ (1 - α ^ 2 * κ ^ 2) / (2 * α) := div_nonneg h1_nn (by positivity)
  refine ergodic_telescoping_bound
    (V := fun k ↦ (2 * α)⁻¹ * ‖extragradientSeq K hne hcomp hconv F α z₀ k - z‖ ^ 2)
    (fun _ ↦ by positivity) (by simp) (fun k ↦ ?_) T
  have h1 := inner_extragradientMid_sub_le hne hcomp hconv hα _ (hlip k) hz
  have hdrop : 0 ≤ ((1 - α ^ 2 * κ ^ 2) / (2 * α)) *
      ‖extragradientSeq K hne hcomp hconv F α z₀ (k + 1) -
        extragradientMidSeq K hne hcomp hconv F α z₀ k‖ ^ 2 := mul_nonneg hcoef_nn (sq_nonneg _)
  change ⟪extragradientMidSeq K hne hcomp hconv F α z₀ k - z,
      F (extragradientMidSeq K hne hcomp hconv F α z₀ k)⟫_ℝ ≤
    (2 * α)⁻¹ * ‖extragradientSeq K hne hcomp hconv F α z₀ k - z‖ ^ 2 -
      (2 * α)⁻¹ * ‖extragradientSeq K hne hcomp hconv F α z₀ (k + 1) - z‖ ^ 2 -
      ((1 - α ^ 2 * κ ^ 2) / (2 * α)) *
        ‖extragradientSeq K hne hcomp hconv F α z₀ (k + 1) -
          extragradientMidSeq K hne hcomp hconv F α z₀ k‖ ^ 2 at h1
  linarith

/-- Ergodic $O(1/T)$ variational-inequality bound for Korpelevich's extragradient method
(`z₀ ∈ K`). -/
theorem ergodic_vi_extragradient_le {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : H → H} {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ)
    (hstep : α * κ ≤ 1) (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖F x - F y‖ ≤ κ * ‖x - y‖)
    {z₀ : H} (hz₀ : z₀ ∈ K) {z : H} (hz : z ∈ K) (T : ℕ) :
    (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T,
        ⟪extragradientMidSeq K hne hcomp hconv F α z₀ k - z,
          F (extragradientMidSeq K hne hcomp hconv F α z₀ k)⟫_ℝ ≤
      (2 * α * (T : ℝ))⁻¹ * ‖z₀ - z‖ ^ 2 :=
  ergodic_vi_extragradient_aux hne hcomp hconv hα hκ hstep z₀
    (fun k ↦ hlip _ (extragradientSeq_mem K hne hcomp hconv F α hz₀ k) _
      (extragradientMidSeq_mem K hne hcomp hconv F α z₀ k)) hz T

/-- Global-Lipschitz ergodic $O(1/T)$ variational-inequality bound for Korpelevich's extragradient
method from arbitrary `z₀ : H`. -/
theorem ergodic_vi_extragradient_le_global {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : H → H} {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ)
    (hstep : α * κ ≤ 1) (hlip : ∀ x y, ‖F x - F y‖ ≤ κ * ‖x - y‖)
    (z₀ : H) {z : H} (hz : z ∈ K) (T : ℕ) :
    (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T,
        ⟪extragradientMidSeq K hne hcomp hconv F α z₀ k - z,
          F (extragradientMidSeq K hne hcomp hconv F α z₀ k)⟫_ℝ ≤
      (2 * α * (T : ℝ))⁻¹ * ‖z₀ - z‖ ^ 2 :=
  ergodic_vi_extragradient_aux hne hcomp hconv hα hκ hstep z₀ (fun _ ↦ hlip _ _) hz T

private lemma extragradient_fejer_dissip_aux {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : H → H} {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ)
    (hstep : α * κ < 1) (hmono : GameTheory.IsMonotoneOperatorOn K F) (z₀ : H)
    (hlip : ∀ k, ‖F (extragradientSeq K hne hcomp hconv F α z₀ k) -
      F (extragradientMidSeq K hne hcomp hconv F α z₀ k)‖ ≤
      κ * ‖extragradientSeq K hne hcomp hconv F α z₀ k -
        extragradientMidSeq K hne hcomp hconv F α z₀ k‖)
    {zStar : H} (hsol : GameTheory.IsVariationalInequalitySol K F zStar) :
    (∀ k, ‖extragradientSeq K hne hcomp hconv F α z₀ (k + 1) - zStar‖ ^ 2 +
      (1 - α ^ 2 * κ ^ 2) * ‖extragradientSeq K hne hcomp hconv F α z₀ (k + 1) -
        extragradientMidSeq K hne hcomp hconv F α z₀ k‖ ^ 2 ≤
      ‖extragradientSeq K hne hcomp hconv F α z₀ k - zStar‖ ^ 2) ∧
    (∀ k, ‖extragradientSeq K hne hcomp hconv F α z₀ (k + 1) - zStar‖ ^ 2 +
      (1 - α ^ 2 * κ ^ 2) * ‖extragradientMidSeq K hne hcomp hconv F α z₀ k -
        extragradientSeq K hne hcomp hconv F α z₀ k‖ ^ 2 ≤
      ‖extragradientSeq K hne hcomp hconv F α z₀ k - zStar‖ ^ 2) ∧
    Antitone (fun k ↦ ‖extragradientSeq K hne hcomp hconv F α z₀ k - zStar‖) ∧
    Summable (fun k ↦ ‖extragradientSeq K hne hcomp hconv F α z₀ (k + 1) -
      extragradientMidSeq K hne hcomp hconv F α z₀ k‖ ^ 2) ∧
    Summable (fun k ↦ ‖extragradientMidSeq K hne hcomp hconv F α z₀ k -
      extragradientSeq K hne hcomp hconv F α z₀ k‖ ^ 2) := by
  have h1_pos : 0 < 1 - α ^ 2 * κ ^ 2 := by
    have hsq : α ^ 2 * κ ^ 2 < 1 := by rw [← mul_pow]; nlinarith [mul_nonneg hα.le hκ]
    linarith
  have h2α : 0 < 2 * α := by positivity
  have h2α_ne : (2 * α) ≠ 0 := h2α.ne'
  have hd₁ : ∀ k, ‖extragradientSeq K hne hcomp hconv F α z₀ (k + 1) - zStar‖ ^ 2 +
      (1 - α ^ 2 * κ ^ 2) * ‖extragradientSeq K hne hcomp hconv F α z₀ (k + 1) -
        extragradientMidSeq K hne hcomp hconv F α z₀ k‖ ^ 2 ≤
      ‖extragradientSeq K hne hcomp hconv F α z₀ k - zStar‖ ^ 2 := fun k ↦ by
    have hnn := vi_inner_nonneg_of_sol hmono hsol
      (extragradientMidSeq_mem K hne hcomp hconv F α z₀ k)
    have hmul := mul_le_mul_of_nonneg_left
      (hnn.trans (inner_extragradientMid_sub_le hne hcomp hconv hα _ (hlip k) hsol.1)) h2α.le
    change 2 * α * 0 ≤ 2 * α *
        ((2 * α)⁻¹ * ‖extragradientSeq K hne hcomp hconv F α z₀ k - zStar‖ ^ 2 -
        (2 * α)⁻¹ * ‖extragradientSeq K hne hcomp hconv F α z₀ (k + 1) - zStar‖ ^ 2 -
        ((1 - α ^ 2 * κ ^ 2) / (2 * α)) *
          ‖extragradientSeq K hne hcomp hconv F α z₀ (k + 1) -
            extragradientMidSeq K hne hcomp hconv F α z₀ k‖ ^ 2) at hmul
    field_simp at hmul; linarith
  have hd₂ : ∀ k, ‖extragradientSeq K hne hcomp hconv F α z₀ (k + 1) - zStar‖ ^ 2 +
      (1 - α ^ 2 * κ ^ 2) * ‖extragradientMidSeq K hne hcomp hconv F α z₀ k -
        extragradientSeq K hne hcomp hconv F α z₀ k‖ ^ 2 ≤
      ‖extragradientSeq K hne hcomp hconv F α z₀ k - zStar‖ ^ 2 := fun k ↦ by
    have hnn := vi_inner_nonneg_of_sol hmono hsol
      (extragradientMidSeq_mem K hne hcomp hconv F α z₀ k)
    have hmul := mul_le_mul_of_nonneg_left
      (hnn.trans (inner_extragradientMid_sub_le_mid hne hcomp hconv hα _ (hlip k) hsol.1)) h2α.le
    change 2 * α * 0 ≤ 2 * α *
        ((2 * α)⁻¹ * ‖extragradientSeq K hne hcomp hconv F α z₀ k - zStar‖ ^ 2 -
        (2 * α)⁻¹ * ‖extragradientSeq K hne hcomp hconv F α z₀ (k + 1) - zStar‖ ^ 2 -
        ((1 - α ^ 2 * κ ^ 2) / (2 * α)) *
          ‖extragradientMidSeq K hne hcomp hconv F α z₀ k -
            extragradientSeq K hne hcomp hconv F α z₀ k‖ ^ 2) at hmul
    field_simp at hmul; linarith
  have hanti : Antitone (fun k ↦ ‖extragradientSeq K hne hcomp hconv F α z₀ k - zStar‖) :=
    antitone_nat_of_succ_le fun k ↦ by
      have hdrop : 0 ≤ (1 - α ^ 2 * κ ^ 2) *
          ‖extragradientSeq K hne hcomp hconv F α z₀ (k + 1) -
            extragradientMidSeq K hne hcomp hconv F α z₀ k‖ ^ 2 :=
        mul_nonneg h1_pos.le (sq_nonneg _)
      have hsq : ‖extragradientSeq K hne hcomp hconv F α z₀ (k + 1) - zStar‖ ^ 2 ≤
          ‖extragradientSeq K hne hcomp hconv F α z₀ k - zStar‖ ^ 2 := by linarith [hd₁ k]
      nlinarith [norm_nonneg (extragradientSeq K hne hcomp hconv F α z₀ (k + 1) - zStar),
        norm_nonneg (extragradientSeq K hne hcomp hconv F α z₀ k - zStar)]
  exact ⟨hd₁, hd₂, hanti,
    summable_of_descent_sq h1_pos
      (u := fun k ↦ ‖extragradientSeq K hne hcomp hconv F α z₀ k - zStar‖ ^ 2) hd₁
      (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _),
    summable_of_descent_sq h1_pos
      (u := fun k ↦ ‖extragradientSeq K hne hcomp hconv F α z₀ k - zStar‖ ^ 2) hd₂
      (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)⟩

/-- One-step Fejér-dissipation bound for `extragradientSeq` toward `zStar ∈ SOL(K, F)`. -/
theorem norm_extragradientSeq_succ_sub_sq_le {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : H → H} {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ)
    (hstep : α * κ < 1) (hmono : GameTheory.IsMonotoneOperatorOn K F)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖F x - F y‖ ≤ κ * ‖x - y‖)
    {z₀ : H} (hz₀ : z₀ ∈ K) {zStar : H} (hsol : GameTheory.IsVariationalInequalitySol K F zStar)
    (k : ℕ) :
    ‖extragradientSeq K hne hcomp hconv F α z₀ (k + 1) - zStar‖ ^ 2 +
      (1 - α ^ 2 * κ ^ 2) * ‖extragradientSeq K hne hcomp hconv F α z₀ (k + 1) -
        extragradientMidSeq K hne hcomp hconv F α z₀ k‖ ^ 2 ≤
      ‖extragradientSeq K hne hcomp hconv F α z₀ k - zStar‖ ^ 2 :=
  (extragradient_fejer_dissip_aux hne hcomp hconv hα hκ hstep hmono z₀
    (fun j ↦ hlip _ (extragradientSeq_mem K hne hcomp hconv F α hz₀ j) _
      (extragradientMidSeq_mem K hne hcomp hconv F α z₀ j)) hsol).1 k

/-- Fejér monotonicity of `extragradientSeq` toward every `zStar ∈ SOL(K, F)`. -/
theorem norm_extragradientSeq_antitone {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : H → H} {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ)
    (hstep : α * κ < 1) (hmono : GameTheory.IsMonotoneOperatorOn K F)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖F x - F y‖ ≤ κ * ‖x - y‖)
    {z₀ : H} (hz₀ : z₀ ∈ K) {zStar : H} (hsol : GameTheory.IsVariationalInequalitySol K F zStar) :
    Antitone (fun k ↦ ‖extragradientSeq K hne hcomp hconv F α z₀ k - zStar‖) :=
  (extragradient_fejer_dissip_aux hne hcomp hconv hα hκ hstep hmono z₀
    (fun j ↦ hlip _ (extragradientSeq_mem K hne hcomp hconv F α hz₀ j) _
      (extragradientMidSeq_mem K hne hcomp hconv F α z₀ j)) hsol).2.2.1

/-- Summability of `‖z_{k+1} - z_{k+1/2}‖ ^ 2` for Korpelevich's extragradient method. -/
theorem summable_norm_extragradientSeq_succ_sub_mid_sq {K : Set H} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {F : H → H} {α κ : ℝ} (hα : 0 < α)
    (hκ : 0 ≤ κ) (hstep : α * κ < 1) (hmono : GameTheory.IsMonotoneOperatorOn K F)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖F x - F y‖ ≤ κ * ‖x - y‖)
    {z₀ : H} (hz₀ : z₀ ∈ K) {zStar : H} (hsol : GameTheory.IsVariationalInequalitySol K F zStar) :
    Summable (fun k ↦ ‖extragradientSeq K hne hcomp hconv F α z₀ (k + 1) -
      extragradientMidSeq K hne hcomp hconv F α z₀ k‖ ^ 2) :=
  (extragradient_fejer_dissip_aux hne hcomp hconv hα hκ hstep hmono z₀
    (fun j ↦ hlip _ (extragradientSeq_mem K hne hcomp hconv F α hz₀ j) _
      (extragradientMidSeq_mem K hne hcomp hconv F α z₀ j)) hsol).2.2.2.1

/-- Summability of `‖z_{k+1/2} - z_k‖ ^ 2` for Korpelevich's extragradient method. -/
theorem summable_norm_extragradientMidSeq_sub_sq {K : Set H} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {F : H → H} {α κ : ℝ} (hα : 0 < α)
    (hκ : 0 ≤ κ) (hstep : α * κ < 1) (hmono : GameTheory.IsMonotoneOperatorOn K F)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖F x - F y‖ ≤ κ * ‖x - y‖)
    {z₀ : H} (hz₀ : z₀ ∈ K) {zStar : H} (hsol : GameTheory.IsVariationalInequalitySol K F zStar) :
    Summable (fun k ↦ ‖extragradientMidSeq K hne hcomp hconv F α z₀ k -
      extragradientSeq K hne hcomp hconv F α z₀ k‖ ^ 2) :=
  (extragradient_fejer_dissip_aux hne hcomp hconv hα hκ hstep hmono z₀
    (fun j ↦ hlip _ (extragradientSeq_mem K hne hcomp hconv F α hz₀ j) _
      (extragradientMidSeq_mem K hne hcomp hconv F α z₀ j)) hsol).2.2.2.2

/-- Asymptotic vanishing `z_{k+1} - z_{k+1/2} → 0` for Korpelevich's extragradient method. -/
theorem tendsto_extragradientSeq_succ_sub_mid_zero {K : Set H} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {F : H → H} {α κ : ℝ} (hα : 0 < α)
    (hκ : 0 ≤ κ) (hstep : α * κ < 1) (hmono : GameTheory.IsMonotoneOperatorOn K F)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖F x - F y‖ ≤ κ * ‖x - y‖)
    {z₀ : H} (hz₀ : z₀ ∈ K) (hex : ∃ zStar, GameTheory.IsVariationalInequalitySol K F zStar) :
    Tendsto (fun k ↦ extragradientSeq K hne hcomp hconv F α z₀ (k + 1) -
      extragradientMidSeq K hne hcomp hconv F α z₀ k) atTop (𝓝 0) :=
  let ⟨_, hsol⟩ := hex
  tendsto_zero_of_summable_norm_sq
    (summable_norm_extragradientSeq_succ_sub_mid_sq hne hcomp hconv hα hκ hstep hmono hlip hz₀ hsol)

/-- Asymptotic vanishing `z_{k+1/2} - z_k → 0` for Korpelevich's extragradient method. -/
theorem tendsto_extragradientMidSeq_sub_zero {K : Set H} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {F : H → H} {α κ : ℝ} (hα : 0 < α)
    (hκ : 0 ≤ κ) (hstep : α * κ < 1) (hmono : GameTheory.IsMonotoneOperatorOn K F)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖F x - F y‖ ≤ κ * ‖x - y‖)
    {z₀ : H} (hz₀ : z₀ ∈ K) (hex : ∃ zStar, GameTheory.IsVariationalInequalitySol K F zStar) :
    Tendsto (fun k ↦ extragradientMidSeq K hne hcomp hconv F α z₀ k -
      extragradientSeq K hne hcomp hconv F α z₀ k) atTop (𝓝 0) :=
  let ⟨_, hsol⟩ := hex
  tendsto_zero_of_summable_norm_sq
    (summable_norm_extragradientMidSeq_sub_sq hne hcomp hconv hα hκ hstep hmono hlip hz₀ hsol)

/-- Asymptotic regularity `z_{k+1} - z_k → 0` for Korpelevich's extragradient method. -/
theorem tendsto_extragradientSeq_succ_sub_zero {K : Set H} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {F : H → H} {α κ : ℝ} (hα : 0 < α)
    (hκ : 0 ≤ κ) (hstep : α * κ < 1) (hmono : GameTheory.IsMonotoneOperatorOn K F)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖F x - F y‖ ≤ κ * ‖x - y‖)
    {z₀ : H} (hz₀ : z₀ ∈ K) (hex : ∃ zStar, GameTheory.IsVariationalInequalitySol K F zStar) :
    Tendsto (fun k ↦ extragradientSeq K hne hcomp hconv F α z₀ (k + 1) -
      extragradientSeq K hne hcomp hconv F α z₀ k) atTop (𝓝 0) := by
  have h1 := tendsto_extragradientSeq_succ_sub_mid_zero hne hcomp hconv hα hκ hstep hmono hlip
    hz₀ hex
  have h2 := tendsto_extragradientMidSeq_sub_zero hne hcomp hconv hα hκ hstep hmono hlip hz₀ hex
  simpa only [add_zero, sub_add_sub_cancel] using h1.add h2

private lemma exists_tendsto_extragradientSeq_aux [FiniteDimensional ℝ H]
    {K : Set H} (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    {F : H → H} {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hstep : α * κ < 1)
    (hmono : GameTheory.IsMonotoneOperatorOn K F) (z₀ : H)
    (hlip : ∀ k, ‖F (extragradientSeq K hne hcl.isComplete hconv F α z₀ k) -
      F (extragradientMidSeq K hne hcl.isComplete hconv F α z₀ k)‖ ≤
      κ * ‖extragradientSeq K hne hcl.isComplete hconv F α z₀ k -
        extragradientMidSeq K hne hcl.isComplete hconv F α z₀ k‖)
    (hF_cont : ContinuousOn F K)
    (hex : ∃ zStar, GameTheory.IsVariationalInequalitySol K F zStar) :
    ∃ zInf, GameTheory.IsVariationalInequalitySol K F zInf ∧
      Tendsto (extragradientSeq K hne hcl.isComplete hconv F α z₀) atTop (𝓝 zInf) ∧
      Tendsto (extragradientMidSeq K hne hcl.isComplete hconv F α z₀) atTop (𝓝 zInf) := by
  obtain ⟨zStar, hsol⟩ := hex
  have haux := extragradient_fejer_dissip_aux hne hcl.isComplete hconv hα hκ hstep hmono z₀
    hlip hsol
  have hdiff_mid := tendsto_zero_of_summable_norm_sq haux.2.2.2.2
  have hseq_bdd : ∀ k, extragradientSeq K hne hcl.isComplete hconv F α z₀ k ∈
      Metric.closedBall zStar ‖z₀ - zStar‖ := fun k ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact haux.2.2.1 (Nat.zero_le k)
  obtain ⟨zInf, -, φ, hφ, hφ_lim⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall hseq_bdd
  have hφ_mem : ∀ᶠ j in atTop, extragradientSeq K hne hcl.isComplete hconv F α z₀ (φ j) ∈ K := by
    filter_upwards [eventually_ge_atTop 1] with j hj
    exact extragradientSeq_mem_of_pos K hne hcl.isComplete hconv F α z₀ (hj.trans (hφ.id_le j))
  have hzInf_mem : zInf ∈ K := hcl.mem_of_tendsto hφ_lim hφ_mem
  have hφ_mid : Tendsto (fun j ↦ extragradientMidSeq K hne hcl.isComplete hconv F α z₀ (φ j))
      atTop (𝓝 zInf) := by
    have hsub : Tendsto (fun j ↦
        (extragradientMidSeq K hne hcl.isComplete hconv F α z₀ (φ j) -
          extragradientSeq K hne hcl.isComplete hconv F α z₀ (φ j)) +
        extragradientSeq K hne hcl.isComplete hconv F α z₀ (φ j)) atTop (𝓝 (0 + zInf)) :=
      (hdiff_mid.comp hφ.tendsto_atTop).add hφ_lim
    simpa only [zero_add, sub_add_cancel] using hsub
  have hF_lim := (hF_cont zInf hzInf_mem).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hφ_lim, hφ_mem⟩)
  have hzInf_sol : GameTheory.IsVariationalInequalitySol K F zInf := by
    refine proj_sub_inner_limit_sol
      (zSub := fun j ↦ extragradientSeq K hne hcl.isComplete hconv F α z₀ (φ j))
      (zNext := fun j ↦ extragradientMidSeq K hne hcl.isComplete hconv F α z₀ (φ j))
      (err := fun _ ↦ (0 : H)) hα hzInf_mem (fun j y hy ↦ ?_)
      hφ_lim hφ_mid tendsto_const_nhds hF_lim
    have hproj := GameTheory.inner_hilbertProjection_le_zero hne hcl.isComplete hconv
      (extragradientSeq K hne hcl.isComplete hconv F α z₀ (φ j) -
        α • F (extragradientSeq K hne hcl.isComplete hconv F α z₀ (φ j))) hy
    change ⟪(extragradientSeq K hne hcl.isComplete hconv F α z₀ (φ j) -
        α • F (extragradientSeq K hne hcl.isComplete hconv F α z₀ (φ j))) -
        extragradientMidSeq K hne hcl.isComplete hconv F α z₀ (φ j),
        y - extragradientMidSeq K hne hcl.isComplete hconv F α z₀ (φ j)⟫_ℝ ≤ 0 at hproj
    rw [show (extragradientSeq K hne hcl.isComplete hconv F α z₀ (φ j) -
        α • F (extragradientSeq K hne hcl.isComplete hconv F α z₀ (φ j))) -
        extragradientMidSeq K hne hcl.isComplete hconv F α z₀ (φ j) =
        ((extragradientSeq K hne hcl.isComplete hconv F α z₀ (φ j) -
          extragradientMidSeq K hne hcl.isComplete hconv F α z₀ (φ j)) - (0 : H)) -
        α • F (extragradientSeq K hne hcl.isComplete hconv F α z₀ (φ j)) by abel,
      inner_sub_left, real_inner_smul_left] at hproj
    linarith
  have haux_inf := extragradient_fejer_dissip_aux hne hcl.isComplete hconv hα hκ hstep hmono z₀
    hlip hzInf_sol
  have hnorm_subseq : Tendsto (fun j ↦
      ‖extragradientSeq K hne hcl.isComplete hconv F α z₀ (φ j) - zInf‖) atTop (𝓝 0) := by
    have hsub : Tendsto (fun j ↦
        ‖extragradientSeq K hne hcl.isComplete hconv F α z₀ (φ j) - zInf‖) atTop
        (𝓝 ‖zInf - zInf‖) := (hφ_lim.sub_const zInf).norm
    simpa only [sub_self, norm_zero] using hsub
  have hci := tendsto_atTop_ciInf haux_inf.2.2.1 ⟨0, by rintro _ ⟨k, rfl⟩; exact norm_nonneg _⟩
  have hL0 := tendsto_nhds_unique (hci.comp hφ.tendsto_atTop) hnorm_subseq
  have hz_tend : Tendsto (extragradientSeq K hne hcl.isComplete hconv F α z₀) atTop (𝓝 zInf) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by rwa [hL0] at hci)
  have hmid_tend :
      Tendsto (extragradientMidSeq K hne hcl.isComplete hconv F α z₀) atTop (𝓝 zInf) := by
    simpa only [zero_add, sub_add_cancel] using hdiff_mid.add hz_tend
  exact ⟨zInf, hzInf_sol, hz_tend, hmid_tend⟩

/-- **Finite-dimensional last-iterate convergence** of Korpelevich's projected extragradient method
(`z₀ ∈ K`). -/
theorem exists_tendsto_extragradientSeq [FiniteDimensional ℝ H]
    {K : Set H} (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    {F : H → H} {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hstep : α * κ < 1)
    (hmono : GameTheory.IsMonotoneOperatorOn K F)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖F x - F y‖ ≤ κ * ‖x - y‖)
    {z₀ : H} (hz₀ : z₀ ∈ K) (hex : ∃ zStar, GameTheory.IsVariationalInequalitySol K F zStar) :
    ∃ zInf, GameTheory.IsVariationalInequalitySol K F zInf ∧
      Tendsto (extragradientSeq K hne hcl.isComplete hconv F α z₀) atTop (𝓝 zInf) ∧
      Tendsto (extragradientMidSeq K hne hcl.isComplete hconv F α z₀) atTop (𝓝 zInf) :=
  exists_tendsto_extragradientSeq_aux hne hcl hconv hα hκ hstep hmono z₀
    (fun j ↦ hlip _ (extragradientSeq_mem K hne hcl.isComplete hconv F α hz₀ j) _
      (extragradientMidSeq_mem K hne hcl.isComplete hconv F α z₀ j))
    (lipschitzOnWith_iff_norm_sub_le.mpr (fun x hx y hy ↦ hlip x hx y hy) :
      LipschitzOnWith ⟨κ, hκ⟩ F K).continuousOn hex

/-- Global-Lipschitz **finite-dimensional last-iterate convergence** of Korpelevich's projected
extragradient method from arbitrary `z₀ : H`. -/
theorem exists_tendsto_extragradientSeq_global [FiniteDimensional ℝ H]
    {K : Set H} (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    {F : H → H} {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hstep : α * κ < 1)
    (hmono : GameTheory.IsMonotoneOperatorOn K F)
    (hlip : ∀ x y, ‖F x - F y‖ ≤ κ * ‖x - y‖)
    (z₀ : H) (hex : ∃ zStar, GameTheory.IsVariationalInequalitySol K F zStar) :
    ∃ zInf, GameTheory.IsVariationalInequalitySol K F zInf ∧
      Tendsto (extragradientSeq K hne hcl.isComplete hconv F α z₀) atTop (𝓝 zInf) ∧
      Tendsto (extragradientMidSeq K hne hcl.isComplete hconv F α z₀) atTop (𝓝 zInf) :=
  exists_tendsto_extragradientSeq_aux hne hcl hconv hα hκ hstep hmono z₀
    (fun _ ↦ hlip _ _)
    (lipschitzWith_iff_norm_sub_le.mpr hlip : LipschitzWith ⟨κ, hκ⟩ F).continuous.continuousOn hex

end ExtragradientTheory

end ExtragradientMethod

end Optimization
