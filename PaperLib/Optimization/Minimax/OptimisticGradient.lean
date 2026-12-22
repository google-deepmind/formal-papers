/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Minimax.Extragradient

import Mathlib.Topology.MetricSpace.Sequences

/-!
# Popov's Projected Optimistic Gradient Method and Planar Rotation Separation

Convergence theory ($O(1/T)$ ergodic variational-inequality rates, coupled Lyapunov monotonicity,
squared-step summability, asymptotic regularity, and finite-dimensional last-iterate convergence)
for Popov's single-projection optimistic gradient (OGDA) method, together with the planar bilinear
rotation witness separating EG and OGDA from projected forward gradient.

## Main declarations

- **Popov's projected optimistic gradient method (`Optimization`)**:
  `optimisticGradStep`, `optimisticGradPairSeq`, `optimisticGradSeq`, `optimisticGradPrev`,
  `optimisticLyapunov`, `le_optimisticLyapunov`, `optimisticLyapunov_nonneg`,
  `inner_optimisticGradSeq_succ_sub_le`, `inner_optimisticGradSeq_succ_sub_le_global`,
  `ergodic_vi_optimisticGrad_le`, `ergodic_vi_optimisticGrad_le_global`,
  `optimisticLyapunov_antitone`, `summable_norm_optimisticGradSeq_succ_sub_sq`,
  `tendsto_optimisticGradSeq_succ_sub_zero`, `exists_tendsto_optimisticGradSeq`,
  `exists_tendsto_optimisticGradSeq_global`.
- **Planar separation witness (`Optimization`)**:
  `forwardGradSeq`, `tendsto_extragradientSeq_planarSkew_zero`,
  `tendsto_optimisticGradSeq_planarSkew_zero`, `norm_forwardGradSeq_planarSkew_eq_one`,
  `not_tendsto_forwardGradSeq_planarSkew_zero`.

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

/-! ### Popov's Projected Optimistic Gradient (OGDA) Method -/

section OptimisticGradMethod

section OptimisticGradDefs
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Single Popov optimistic gradient projection step
`P_K(zCurr - α • F zCurr - α • (F zCurr - F zPrev))`. -/
noncomputable def optimisticGradStep (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (zCurr zPrev : H) : H :=
  GameTheory.hilbertProjection K hne hcomp hconv (zCurr - α • F zCurr - α • (F zCurr - F zPrev))

theorem optimisticGradStep_def (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) (α : ℝ) :
    optimisticGradStep K hne hcomp hconv F α =
      fun zCurr zPrev ↦ GameTheory.hilbertProjection K hne hcomp hconv
        (zCurr - α • F zCurr - α • (F zCurr - F zPrev)) := rfl

@[simp, grind =] theorem optimisticGradStep_apply (K : Set H) (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (zCurr zPrev : H) :
    optimisticGradStep K hne hcomp hconv F α zCurr zPrev =
      GameTheory.hilbertProjection K hne hcomp hconv
        (zCurr - α • F zCurr - α • (F zCurr - F zPrev)) := rfl

theorem optimisticGradStep_mem (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (zCurr zPrev : H) :
    optimisticGradStep K hne hcomp hconv F α zCurr zPrev ∈ K :=
  GameTheory.hilbertProjection_mem K hne hcomp hconv _

/-- Auxiliary pair recurrence tracking `(z_k, z_{k-1})` with initialization `(z₀, z₀)`. -/
noncomputable def optimisticGradPairSeq (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (z₀ : H) : ℕ → H × H
  | 0 => (z₀, z₀)
  | k + 1 =>
      let p := optimisticGradPairSeq K hne hcomp hconv F α z₀ k
      (optimisticGradStep K hne hcomp hconv F α p.1 p.2, p.1)

theorem optimisticGradPairSeq_def (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (z₀ : H) :
    ∀ k : ℕ, optimisticGradPairSeq K hne hcomp hconv F α z₀ k =
      match k with
      | 0 => (z₀, z₀)
      | m + 1 =>
          let p := optimisticGradPairSeq K hne hcomp hconv F α z₀ m
          (optimisticGradStep K hne hcomp hconv F α p.1 p.2, p.1)
  | 0 => rfl
  | _ + 1 => rfl

/-- Popov's projected optimistic gradient sequence `z_k` starting from `z_{-1} = z₀`. -/
noncomputable def optimisticGradSeq (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (z₀ : H) (k : ℕ) : H :=
  (optimisticGradPairSeq K hne hcomp hconv F α z₀ k).1

theorem optimisticGradSeq_def (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (z₀ : H) :
    optimisticGradSeq K hne hcomp hconv F α z₀ =
      fun k ↦ (optimisticGradPairSeq K hne hcomp hconv F α z₀ k).1 := rfl

/-- Delayed iterate `z_{k-1}` (`z_{-1} = z₀`) associated with `Optimization.optimisticGradSeq`. -/
noncomputable def optimisticGradPrev (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (z₀ : H) (k : ℕ) : H :=
  (optimisticGradPairSeq K hne hcomp hconv F α z₀ k).2

theorem optimisticGradPrev_def (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (z₀ : H) :
    optimisticGradPrev K hne hcomp hconv F α z₀ =
      fun k ↦ (optimisticGradPairSeq K hne hcomp hconv F α z₀ k).2 := rfl

@[simp, grind =] theorem optimisticGradSeq_zero (K : Set H) (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (z₀ : H) :
    optimisticGradSeq K hne hcomp hconv F α z₀ 0 = z₀ := rfl

@[simp, grind =] theorem optimisticGradPrev_zero (K : Set H) (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (z₀ : H) :
    optimisticGradPrev K hne hcomp hconv F α z₀ 0 = z₀ := rfl

@[simp, grind =] theorem optimisticGradPrev_succ (K : Set H) (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (z₀ : H) (k : ℕ) :
    optimisticGradPrev K hne hcomp hconv F α z₀ (k + 1) =
      optimisticGradSeq K hne hcomp hconv F α z₀ k := rfl

@[simp, grind =] theorem optimisticGradSeq_succ (K : Set H) (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (z₀ : H) (k : ℕ) :
    optimisticGradSeq K hne hcomp hconv F α z₀ (k + 1) =
      optimisticGradStep K hne hcomp hconv F α
        (optimisticGradSeq K hne hcomp hconv F α z₀ k)
        (optimisticGradPrev K hne hcomp hconv F α z₀ k) := rfl

theorem optimisticGradSeq_one (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (z₀ : H) :
    optimisticGradSeq K hne hcomp hconv F α z₀ 1 =
      optimisticGradStep K hne hcomp hconv F α z₀ z₀ := rfl

theorem optimisticGradSeq_succ_succ (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (z₀ : H) (k : ℕ) :
    optimisticGradSeq K hne hcomp hconv F α z₀ (k + 2) =
      optimisticGradStep K hne hcomp hconv F α
        (optimisticGradSeq K hne hcomp hconv F α z₀ (k + 1))
        (optimisticGradSeq K hne hcomp hconv F α z₀ k) := rfl

theorem optimisticGradSeq_mem_of_pos (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (z₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    optimisticGradSeq K hne hcomp hconv F α z₀ k ∈ K := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  exact optimisticGradStep_mem K hne hcomp hconv F α _ _

theorem optimisticGradSeq_mem (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) (α : ℝ) {z₀ : H} (hz₀ : z₀ ∈ K) (k : ℕ) :
    optimisticGradSeq K hne hcomp hconv F α z₀ k ∈ K := by
  cases k with
  | zero => exact hz₀
  | succ _ => exact optimisticGradStep_mem K hne hcomp hconv F α _ _

theorem optimisticGradPrev_mem (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) (α : ℝ) {z₀ : H} (hz₀ : z₀ ∈ K) (k : ℕ) :
    optimisticGradPrev K hne hcomp hconv F α z₀ k ∈ K := by
  cases k with
  | zero => exact hz₀
  | succ m => exact optimisticGradSeq_mem K hne hcomp hconv F α hz₀ m

/-- Lyapunov energy functional for Popov's projected optimistic gradient method:
`(2 * α)⁻¹ * ‖zCurr - z‖ ^ 2 + (κ / 2) * ‖zCurr - zPrev‖ ^ 2 - ⟪zCurr - z, F zCurr - F zPrev⟫_ℝ`. -/
noncomputable def optimisticLyapunov (F : H → H) (α κ : ℝ) (z zCurr zPrev : H) : ℝ :=
  (2 * α)⁻¹ * ‖zCurr - z‖ ^ 2 + (κ / 2) * ‖zCurr - zPrev‖ ^ 2 - ⟪zCurr - z, F zCurr - F zPrev⟫_ℝ

theorem optimisticLyapunov_def (F : H → H) (α κ : ℝ) (z zCurr zPrev : H) :
    optimisticLyapunov F α κ z zCurr zPrev =
      (2 * α)⁻¹ * ‖zCurr - z‖ ^ 2 + (κ / 2) * ‖zCurr - zPrev‖ ^ 2 -
        ⟪zCurr - z, F zCurr - F zPrev⟫_ℝ := rfl

@[simp, grind =] theorem optimisticLyapunov_zero (F : H → H) (α κ : ℝ) (z z₀ : H) :
    optimisticLyapunov F α κ z z₀ z₀ = (2 * α)⁻¹ * ‖z₀ - z‖ ^ 2 := by
  simp [optimisticLyapunov_def]
end OptimisticGradDefs

section OptimisticGradTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Coercivity lower bound on `Optimization.optimisticLyapunov`. -/
theorem le_optimisticLyapunov {F : H → H} {α κ : ℝ} (hκ : 0 ≤ κ) {z zCurr zPrev : H}
    (hlip : ‖F zCurr - F zPrev‖ ≤ κ * ‖zCurr - zPrev‖) :
    ((2 * α)⁻¹ - κ / 2) * ‖zCurr - z‖ ^ 2 ≤ optimisticLyapunov F α κ z zCurr zPrev := by
  have h1 : ⟪zCurr - z, F zCurr - F zPrev⟫_ℝ ≤ κ * ‖zCurr - z‖ * ‖zCurr - zPrev‖ := by
    calc ⟪zCurr - z, F zCurr - F zPrev⟫_ℝ
        ≤ ‖zCurr - z‖ * ‖F zCurr - F zPrev‖ := real_inner_le_norm _ _
      _ ≤ ‖zCurr - z‖ * (κ * ‖zCurr - zPrev‖) := mul_le_mul_of_nonneg_left hlip (norm_nonneg _)
      _ = κ * ‖zCurr - z‖ * ‖zCurr - zPrev‖ := by ring
  have hcs : ⟪zCurr - z, F zCurr - F zPrev⟫_ℝ ≤
      (κ / 2) * ‖zCurr - z‖ ^ 2 + (κ / 2) * ‖zCurr - zPrev‖ ^ 2 := by
    nlinarith [sq_nonneg (‖zCurr - z‖ - ‖zCurr - zPrev‖)]
  rw [optimisticLyapunov_def]; linarith

/-- Nonnegativity of `Optimization.optimisticLyapunov` when `0 < α`, `0 ≤ κ`, and `α * κ ≤ 1`. -/
theorem optimisticLyapunov_nonneg {F : H → H} {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ)
    (hstep : α * κ ≤ 1) {z zCurr zPrev : H}
    (hlip : ‖F zCurr - F zPrev‖ ≤ κ * ‖zCurr - zPrev‖) :
    0 ≤ optimisticLyapunov F α κ z zCurr zPrev := by
  have hcoef : 0 ≤ (2 * α)⁻¹ - κ / 2 := by
    have hdiv : κ ≤ α⁻¹ := by
      simpa only [one_div] using (le_div_iff₀ hα).mpr (by linarith : κ * α ≤ 1)
    have h2 : κ / 2 ≤ (2 * α)⁻¹ := by
      calc κ / 2 ≤ α⁻¹ / 2 := by linarith
        _ = (2 * α)⁻¹ := by rw [mul_inv]; ring
    linarith
  exact le_trans (mul_nonneg hcoef (sq_nonneg _)) (le_optimisticLyapunov hκ hlip)

private lemma optimisticGrad_core_step_ineq {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : H → H} {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (zCurr zPrev : H)
    (hlip : ‖F zCurr - F zPrev‖ ≤ κ * ‖zCurr - zPrev‖) {z : H} (hz : z ∈ K) :
    ⟪optimisticGradStep K hne hcomp hconv F α zCurr zPrev - z,
        F (optimisticGradStep K hne hcomp hconv F α zCurr zPrev)⟫_ℝ ≤
      optimisticLyapunov F α κ z zCurr zPrev -
        optimisticLyapunov F α κ z (optimisticGradStep K hne hcomp hconv F α zCurr zPrev) zCurr -
        ((2 * α)⁻¹ - κ) * ‖optimisticGradStep K hne hcomp hconv F α zCurr zPrev - zCurr‖ ^ 2 := by
  set zNext := optimisticGradStep K hne hcomp hconv F α zCurr zPrev
  set v := (2 : ℝ) • F zCurr - F zPrev
  have hproj := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv
    (zCurr - α • F zCurr - α • (F zCurr - F zPrev)) hz
  have hv_eq : zCurr - α • F zCurr - α • (F zCurr - F zPrev) = zCurr - α • v := by
    simp only [v, two_smul, smul_sub, smul_add]; abel
  change ⟪(zCurr - α • F zCurr - α • (F zCurr - F zPrev)) - zNext, z - zNext⟫_ℝ ≤ 0 at hproj
  rw [hv_eq] at hproj
  have h3pt := norm_sub_sq_eq_of_prox_perturbation (F := fun _ : H ↦ v)
    (by abel : zNext = zCurr - α • v + (zNext - zCurr + α • v)) z
  have herr_le : ⟪zNext - zCurr + α • v, zNext - z⟫_ℝ ≤ 0 := by
    rw [show zNext - zCurr + α • v = -((zCurr - α • v) - zNext) by abel,
      show zNext - z = -(z - zNext) by abel, inner_neg_left, inner_neg_right, neg_neg]
    exact hproj
  have h2α : 0 < 2 * α := by positivity
  have h2α_ne : (2 * α) ≠ 0 := h2α.ne'
  have hv_bound : ⟪zNext - z, v⟫_ℝ ≤ (2 * α)⁻¹ * ‖zCurr - z‖ ^ 2 -
      (2 * α)⁻¹ * ‖zNext - z‖ ^ 2 - (2 * α)⁻¹ * ‖zNext - zCurr‖ ^ 2 := by
    have h2a_v : 2 * α * ⟪zNext - z, v⟫_ℝ ≤
        ‖zCurr - z‖ ^ 2 - ‖zNext - z‖ ^ 2 - ‖zNext - zCurr‖ ^ 2 := by linarith
    exact ((le_div_iff₀' h2α).mpr h2a_v).trans_eq (by field_simp)
  have hF_split : ⟪zNext - z, F zNext⟫_ℝ =
      ⟪zNext - z, v⟫_ℝ + ⟪zNext - z, F zNext - F zCurr⟫_ℝ -
        ⟪zCurr - z, F zCurr - F zPrev⟫_ℝ - ⟪zNext - zCurr, F zCurr - F zPrev⟫_ℝ := by
    have hF_id : F zNext = v + (F zNext - F zCurr) - (F zCurr - F zPrev) := by
      simp only [v, two_smul]; abel
    have hs : ⟪zNext - z, F zCurr - F zPrev⟫_ℝ =
        ⟪zCurr - z, F zCurr - F zPrev⟫_ℝ + ⟪zNext - zCurr, F zCurr - F zPrev⟫_ℝ := by
      nth_rw 1 [(by abel : zNext - z = (zCurr - z) + (zNext - zCurr))]; rw [inner_add_left]
    nth_rw 1 [hF_id]; rw [inner_sub_right, inner_add_right, hs]; ring
  have hcs : -⟪zNext - zCurr, F zCurr - F zPrev⟫_ℝ ≤ κ * ‖zNext - zCurr‖ * ‖zCurr - zPrev‖ :=
    calc -⟪zNext - zCurr, F zCurr - F zPrev⟫_ℝ
        ≤ |⟪zNext - zCurr, F zCurr - F zPrev⟫_ℝ| := neg_le_abs _
      _ ≤ ‖zNext - zCurr‖ * ‖F zCurr - F zPrev‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖zNext - zCurr‖ * (κ * ‖zCurr - zPrev‖) := mul_le_mul_of_nonneg_left hlip (norm_nonneg _)
      _ = κ * ‖zNext - zCurr‖ * ‖zCurr - zPrev‖ := by ring
  have hyoung : -⟪zNext - zCurr, F zCurr - F zPrev⟫_ℝ ≤
      (κ / 2) * ‖zNext - zCurr‖ ^ 2 + (κ / 2) * ‖zCurr - zPrev‖ ^ 2 := by
    nlinarith [sq_nonneg (‖zNext - zCurr‖ - ‖zCurr - zPrev‖)]
  rw [optimisticLyapunov_def, optimisticLyapunov_def]; linarith

/-- One-step Lyapunov inequality for Popov's optimistic gradient sequence (`z₀ ∈ K`). -/
theorem inner_optimisticGradSeq_succ_sub_le {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : H → H} {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖F x - F y‖ ≤ κ * ‖x - y‖)
    {z₀ : H} (hz₀ : z₀ ∈ K) {z : H} (hz : z ∈ K) (k : ℕ) :
    ⟪optimisticGradSeq K hne hcomp hconv F α z₀ (k + 1) - z,
        F (optimisticGradSeq K hne hcomp hconv F α z₀ (k + 1))⟫_ℝ ≤
      optimisticLyapunov F α κ z (optimisticGradSeq K hne hcomp hconv F α z₀ k)
          (optimisticGradPrev K hne hcomp hconv F α z₀ k) -
        optimisticLyapunov F α κ z (optimisticGradSeq K hne hcomp hconv F α z₀ (k + 1))
          (optimisticGradSeq K hne hcomp hconv F α z₀ k) -
        ((2 * α)⁻¹ - κ) * ‖optimisticGradSeq K hne hcomp hconv F α z₀ (k + 1) -
          optimisticGradSeq K hne hcomp hconv F α z₀ k‖ ^ 2 :=
  optimisticGrad_core_step_ineq hne hcomp hconv hα hκ _ _
    (hlip _ (optimisticGradSeq_mem K hne hcomp hconv F α hz₀ k) _
      (optimisticGradPrev_mem K hne hcomp hconv F α hz₀ k)) hz

/-- Global-Lipschitz one-step Lyapunov inequality for Popov's optimistic gradient sequence. -/
theorem inner_optimisticGradSeq_succ_sub_le_global {K : Set H} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {F : H → H} {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ)
    (hlip : ∀ x y, ‖F x - F y‖ ≤ κ * ‖x - y‖) (z₀ : H) {z : H} (hz : z ∈ K) (k : ℕ) :
    ⟪optimisticGradSeq K hne hcomp hconv F α z₀ (k + 1) - z,
        F (optimisticGradSeq K hne hcomp hconv F α z₀ (k + 1))⟫_ℝ ≤
      optimisticLyapunov F α κ z (optimisticGradSeq K hne hcomp hconv F α z₀ k)
          (optimisticGradPrev K hne hcomp hconv F α z₀ k) -
        optimisticLyapunov F α κ z (optimisticGradSeq K hne hcomp hconv F α z₀ (k + 1))
          (optimisticGradSeq K hne hcomp hconv F α z₀ k) -
        ((2 * α)⁻¹ - κ) * ‖optimisticGradSeq K hne hcomp hconv F α z₀ (k + 1) -
          optimisticGradSeq K hne hcomp hconv F α z₀ k‖ ^ 2 :=
  optimisticGrad_core_step_ineq hne hcomp hconv hα hκ _ _ (hlip _ _) hz

private lemma ergodic_vi_optimisticGrad_aux {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : H → H} {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ)
    (hstep : 2 * α * κ ≤ 1) (z₀ : H)
    (hlip : ∀ k, ‖F (optimisticGradSeq K hne hcomp hconv F α z₀ k) -
        F (optimisticGradPrev K hne hcomp hconv F α z₀ k)‖ ≤
      κ * ‖optimisticGradSeq K hne hcomp hconv F α z₀ k -
        optimisticGradPrev K hne hcomp hconv F α z₀ k‖)
    {z : H} (hz : z ∈ K) (T : ℕ) :
    (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T,
        ⟪optimisticGradSeq K hne hcomp hconv F α z₀ (k + 1) - z,
          F (optimisticGradSeq K hne hcomp hconv F α z₀ (k + 1))⟫_ℝ ≤
      (2 * α * (T : ℝ))⁻¹ * ‖z₀ - z‖ ^ 2 := by
  have h2α : 0 < 2 * α := by positivity
  have hcoef_nn : 0 ≤ (2 * α)⁻¹ - κ := by
    have hdiv : κ ≤ (2 * α)⁻¹ := by
      simpa only [one_div] using (le_div_iff₀ h2α).mpr (by linarith : κ * (2 * α) ≤ 1)
    linarith
  let V : ℕ → ℝ := fun k ↦ optimisticLyapunov F α κ z
    (optimisticGradSeq K hne hcomp hconv F α z₀ k)
    (optimisticGradPrev K hne hcomp hconv F α z₀ k)
  refine ergodic_telescoping_bound (V := V)
    (fun k ↦ optimisticLyapunov_nonneg hα hκ (by nlinarith) (hlip k))
    (by simp [V, optimisticLyapunov_zero]) (fun k ↦ ?_) T
  have h1 := optimisticGrad_core_step_ineq hne hcomp hconv hα hκ
    (optimisticGradSeq K hne hcomp hconv F α z₀ k)
    (optimisticGradPrev K hne hcomp hconv F α z₀ k) (hlip k) hz
  have hdrop : 0 ≤ ((2 * α)⁻¹ - κ) * ‖optimisticGradSeq K hne hcomp hconv F α z₀ (k + 1) -
      optimisticGradSeq K hne hcomp hconv F α z₀ k‖ ^ 2 := mul_nonneg hcoef_nn (sq_nonneg _)
  exact (h1.trans (sub_le_self _ hdrop)).trans_eq rfl

/-- Ergodic $O(1/T)$ variational-inequality bound for Popov's optimistic gradient method
(`z₀ ∈ K`). -/
theorem ergodic_vi_optimisticGrad_le {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : H → H} {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ)
    (hstep : 2 * α * κ ≤ 1) (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖F x - F y‖ ≤ κ * ‖x - y‖)
    {z₀ : H} (hz₀ : z₀ ∈ K) {z : H} (hz : z ∈ K) (T : ℕ) :
    (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T,
        ⟪optimisticGradSeq K hne hcomp hconv F α z₀ (k + 1) - z,
          F (optimisticGradSeq K hne hcomp hconv F α z₀ (k + 1))⟫_ℝ ≤
      (2 * α * (T : ℝ))⁻¹ * ‖z₀ - z‖ ^ 2 :=
  ergodic_vi_optimisticGrad_aux hne hcomp hconv hα hκ hstep z₀
    (fun k ↦ hlip _ (optimisticGradSeq_mem K hne hcomp hconv F α hz₀ k) _
      (optimisticGradPrev_mem K hne hcomp hconv F α hz₀ k)) hz T

/-- Global-Lipschitz ergodic $O(1/T)$ variational-inequality bound for Popov's optimistic gradient
method from arbitrary `z₀ : H`. -/
theorem ergodic_vi_optimisticGrad_le_global {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : H → H} {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ)
    (hstep : 2 * α * κ ≤ 1) (hlip : ∀ x y, ‖F x - F y‖ ≤ κ * ‖x - y‖)
    (z₀ : H) {z : H} (hz : z ∈ K) (T : ℕ) :
    (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T,
        ⟪optimisticGradSeq K hne hcomp hconv F α z₀ (k + 1) - z,
          F (optimisticGradSeq K hne hcomp hconv F α z₀ (k + 1))⟫_ℝ ≤
      (2 * α * (T : ℝ))⁻¹ * ‖z₀ - z‖ ^ 2 :=
  ergodic_vi_optimisticGrad_aux hne hcomp hconv hα hκ hstep z₀ (fun _ ↦ hlip _ _) hz T

private lemma optimisticGrad_dissip_aux {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : H → H} {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ)
    (hstep : 2 * α * κ < 1) (hmono : GameTheory.IsMonotoneOperatorOn K F) (z₀ : H)
    (hlip : ∀ k, ‖F (optimisticGradSeq K hne hcomp hconv F α z₀ k) -
        F (optimisticGradPrev K hne hcomp hconv F α z₀ k)‖ ≤
      κ * ‖optimisticGradSeq K hne hcomp hconv F α z₀ k -
        optimisticGradPrev K hne hcomp hconv F α z₀ k‖)
    {zStar : H} (hsol : GameTheory.IsVariationalInequalitySol K F zStar) :
    let V : ℕ → ℝ := fun k ↦ optimisticLyapunov F α κ zStar
      (optimisticGradSeq K hne hcomp hconv F α z₀ k)
      (optimisticGradPrev K hne hcomp hconv F α z₀ k)
    (∀ k, 0 ≤ V k) ∧ Antitone V ∧
    Summable (fun k ↦ ‖optimisticGradSeq K hne hcomp hconv F α z₀ (k + 1) -
      optimisticGradSeq K hne hcomp hconv F α z₀ k‖ ^ 2) := by
  intro V
  have h2α : 0 < 2 * α := by positivity
  have hcoef_pos : 0 < (2 * α)⁻¹ - κ := by
    have hdiv : κ < (2 * α)⁻¹ := by
      simpa only [one_div] using (lt_div_iff₀ h2α).mpr (by linarith : κ * (2 * α) < 1)
    linarith
  have hV_nn : ∀ k, 0 ≤ V k := fun k ↦ optimisticLyapunov_nonneg hα hκ (by nlinarith) (hlip k)
  have hdesc : ∀ k, V (k + 1) + ((2 * α)⁻¹ - κ) *
      ‖optimisticGradSeq K hne hcomp hconv F α z₀ (k + 1) -
        optimisticGradSeq K hne hcomp hconv F α z₀ k‖ ^ 2 ≤ V k := fun k ↦ by
    have hnn := vi_inner_nonneg_of_sol hmono hsol
      (optimisticGradSeq_mem_of_pos K hne hcomp hconv F α z₀ (Nat.succ_pos k))
    have hcore := optimisticGrad_core_step_ineq hne hcomp hconv hα hκ
      (optimisticGradSeq K hne hcomp hconv F α z₀ k)
      (optimisticGradPrev K hne hcomp hconv F α z₀ k) (hlip k) hsol.1
    change ⟪optimisticGradSeq K hne hcomp hconv F α z₀ (k + 1) - zStar,
        F (optimisticGradSeq K hne hcomp hconv F α z₀ (k + 1))⟫_ℝ ≤
      V k - V (k + 1) - ((2 * α)⁻¹ - κ) *
        ‖optimisticGradSeq K hne hcomp hconv F α z₀ (k + 1) -
          optimisticGradSeq K hne hcomp hconv F α z₀ k‖ ^ 2 at hcore
    linarith
  have hanti : Antitone V := antitone_nat_of_succ_le fun k ↦ by
    have hdrop : 0 ≤ ((2 * α)⁻¹ - κ) * ‖optimisticGradSeq K hne hcomp hconv F α z₀ (k + 1) -
        optimisticGradSeq K hne hcomp hconv F α z₀ k‖ ^ 2 := mul_nonneg hcoef_pos.le (sq_nonneg _)
    linarith [hdesc k]
  exact ⟨hV_nn, hanti, summable_of_descent_sq hcoef_pos hdesc hV_nn (fun _ ↦ sq_nonneg _)⟩

/-- Monotonicity of the Popov Lyapunov energy along `optimisticGradSeq`. -/
theorem optimisticLyapunov_antitone {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : H → H} {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ)
    (hstep : 2 * α * κ < 1) (hmono : GameTheory.IsMonotoneOperatorOn K F)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖F x - F y‖ ≤ κ * ‖x - y‖)
    {z₀ : H} (hz₀ : z₀ ∈ K) {zStar : H} (hsol : GameTheory.IsVariationalInequalitySol K F zStar) :
    Antitone (fun k ↦ optimisticLyapunov F α κ zStar
      (optimisticGradSeq K hne hcomp hconv F α z₀ k)
      (optimisticGradPrev K hne hcomp hconv F α z₀ k)) :=
  (optimisticGrad_dissip_aux hne hcomp hconv hα hκ hstep hmono z₀
    (fun j ↦ hlip _ (optimisticGradSeq_mem K hne hcomp hconv F α hz₀ j) _
      (optimisticGradPrev_mem K hne hcomp hconv F α hz₀ j)) hsol).2.1

/-- Summability of `‖z_{k+1} - z_k‖ ^ 2` for Popov's projected optimistic gradient method. -/
theorem summable_norm_optimisticGradSeq_succ_sub_sq {K : Set H} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {F : H → H} {α κ : ℝ} (hα : 0 < α)
    (hκ : 0 ≤ κ) (hstep : 2 * α * κ < 1) (hmono : GameTheory.IsMonotoneOperatorOn K F)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖F x - F y‖ ≤ κ * ‖x - y‖)
    {z₀ : H} (hz₀ : z₀ ∈ K) {zStar : H} (hsol : GameTheory.IsVariationalInequalitySol K F zStar) :
    Summable (fun k ↦ ‖optimisticGradSeq K hne hcomp hconv F α z₀ (k + 1) -
      optimisticGradSeq K hne hcomp hconv F α z₀ k‖ ^ 2) :=
  (optimisticGrad_dissip_aux hne hcomp hconv hα hκ hstep hmono z₀
    (fun j ↦ hlip _ (optimisticGradSeq_mem K hne hcomp hconv F α hz₀ j) _
      (optimisticGradPrev_mem K hne hcomp hconv F α hz₀ j)) hsol).2.2

/-- Asymptotic regularity `z_{k+1} - z_k → 0` for Popov's projected optimistic gradient method. -/
theorem tendsto_optimisticGradSeq_succ_sub_zero {K : Set H} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {F : H → H} {α κ : ℝ} (hα : 0 < α)
    (hκ : 0 ≤ κ) (hstep : 2 * α * κ < 1) (hmono : GameTheory.IsMonotoneOperatorOn K F)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖F x - F y‖ ≤ κ * ‖x - y‖)
    {z₀ : H} (hz₀ : z₀ ∈ K) (hex : ∃ zStar, GameTheory.IsVariationalInequalitySol K F zStar) :
    Tendsto (fun k ↦ optimisticGradSeq K hne hcomp hconv F α z₀ (k + 1) -
      optimisticGradSeq K hne hcomp hconv F α z₀ k) atTop (𝓝 0) :=
  let ⟨_, hsol⟩ := hex
  tendsto_zero_of_summable_norm_sq
    (summable_norm_optimisticGradSeq_succ_sub_sq hne hcomp hconv hα hκ hstep hmono hlip hz₀ hsol)

private lemma exists_tendsto_optimisticGradSeq_aux [FiniteDimensional ℝ H]
    {K : Set H} (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    {F : H → H} {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hstep : 2 * α * κ < 1)
    (hmono : GameTheory.IsMonotoneOperatorOn K F) (z₀ : H)
    (hlip : ∀ k, ‖F (optimisticGradSeq K hne hcl.isComplete hconv F α z₀ k) -
        F (optimisticGradPrev K hne hcl.isComplete hconv F α z₀ k)‖ ≤
      κ * ‖optimisticGradSeq K hne hcl.isComplete hconv F α z₀ k -
        optimisticGradPrev K hne hcl.isComplete hconv F α z₀ k‖)
    (hF_cont : ContinuousOn F K)
    (hex : ∃ zStar, GameTheory.IsVariationalInequalitySol K F zStar) :
    ∃ zInf, GameTheory.IsVariationalInequalitySol K F zInf ∧
      Tendsto (optimisticGradSeq K hne hcl.isComplete hconv F α z₀) atTop (𝓝 zInf) := by
  set zSeq := optimisticGradSeq K hne hcl.isComplete hconv F α z₀
  set zPrev := optimisticGradPrev K hne hcl.isComplete hconv F α z₀
  obtain ⟨zStar, hsol⟩ := hex
  have haux := optimisticGrad_dissip_aux hne hcl.isComplete hconv hα hκ hstep hmono z₀ hlip hsol
  have hdiff_succ : Tendsto (fun k ↦ zSeq (k + 1) - zSeq k) atTop (𝓝 0) :=
    tendsto_zero_of_summable_norm_sq haux.2.2
  have hdiff_prev : Tendsto (fun k ↦ zSeq k - zPrev k) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hdiff_succ
  have h2α : 0 < 2 * α := by positivity
  have hcoerc_pos : 0 < (2 * α)⁻¹ - κ / 2 := by
    have hdiv : κ < (2 * α)⁻¹ := by
      simpa only [one_div] using (lt_div_iff₀ h2α).mpr (by linarith : κ * (2 * α) < 1)
    linarith
  set R : ℝ := Real.sqrt (((2 * α)⁻¹ * ‖z₀ - zStar‖ ^ 2) / ((2 * α)⁻¹ - κ / 2))
  have hseq_bdd : ∀ k, zSeq k ∈ Metric.closedBall zStar R := fun k ↦ by
    have hVk_le : optimisticLyapunov F α κ zStar (zSeq k) (zPrev k) ≤
        (2 * α)⁻¹ * ‖z₀ - zStar‖ ^ 2 := by
      simpa only [zSeq, zPrev, optimisticGradSeq_zero, optimisticGradPrev_zero,
        optimisticLyapunov_zero] using haux.2.1 (Nat.zero_le k)
    have hcoerc := (le_optimisticLyapunov (α := α) hκ (z := zStar) (hlip k)).trans hVk_le
    have hsq : ‖zSeq k - zStar‖ ^ 2 ≤ R ^ 2 := by
      rw [Real.sq_sqrt (div_nonneg (by positivity) hcoerc_pos.le)]
      exact (le_div_iff₀' hcoerc_pos).mpr hcoerc
    rw [Metric.mem_closedBall, dist_eq_norm]
    nlinarith [norm_nonneg (zSeq k - zStar),
      Real.sqrt_nonneg (((2 * α)⁻¹ * ‖z₀ - zStar‖ ^ 2) / ((2 * α)⁻¹ - κ / 2))]
  obtain ⟨zInf, -, φ, hφ, hφ_lim⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall hseq_bdd
  have hφ_mem : ∀ᶠ j in atTop, zSeq (φ j) ∈ K := by
    filter_upwards [eventually_ge_atTop 1] with j hj
    exact optimisticGradSeq_mem_of_pos K hne hcl.isComplete hconv F α z₀ (hj.trans (hφ.id_le j))
  have hzInf_mem : zInf ∈ K := hcl.mem_of_tendsto hφ_lim hφ_mem
  have hφ_succ : Tendsto (fun j ↦ zSeq (φ j + 1)) atTop (𝓝 zInf) := by
    simpa only [zero_add, sub_add_cancel, Function.comp_apply] using
      (hdiff_succ.comp hφ.tendsto_atTop).add hφ_lim
  have hF_diff_zero : Tendsto (fun k ↦ F (zSeq k) - F (zPrev k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hlip ?_
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_zero_iff_norm_tendsto_zero.mp hdiff_prev)
  have hF_lim := (hF_cont zInf hzInf_mem).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hφ_lim, hφ_mem⟩)
  have hzInf_sol : GameTheory.IsVariationalInequalitySol K F zInf := by
    refine proj_sub_inner_limit_sol
      (zSub := fun j ↦ zSeq (φ j)) (zNext := fun j ↦ zSeq (φ j + 1))
      (err := fun j ↦ α • (F (zSeq (φ j)) - F (zPrev (φ j))))
      hα hzInf_mem (fun j y hy ↦ ?_) hφ_lim hφ_succ
      (by
        have hsm := (tendsto_const_nhds (x := α)).smul (hF_diff_zero.comp hφ.tendsto_atTop)
        simpa only [smul_zero, Function.comp_apply] using hsm) hF_lim
    have hproj := GameTheory.inner_hilbertProjection_le_zero hne hcl.isComplete hconv
      (zSeq (φ j) - α • F (zSeq (φ j)) - α • (F (zSeq (φ j)) - F (zPrev (φ j)))) hy
    change ⟪(zSeq (φ j) - α • F (zSeq (φ j)) - α • (F (zSeq (φ j)) - F (zPrev (φ j)))) -
        zSeq (φ j + 1), y - zSeq (φ j + 1)⟫_ℝ ≤ 0 at hproj
    rw [show (zSeq (φ j) - α • F (zSeq (φ j)) - α • (F (zSeq (φ j)) - F (zPrev (φ j)))) -
        zSeq (φ j + 1) =
        ((zSeq (φ j) - zSeq (φ j + 1)) - α • (F (zSeq (φ j)) - F (zPrev (φ j)))) -
        α • F (zSeq (φ j)) by abel,
      inner_sub_left, real_inner_smul_left] at hproj
    linarith
  have haux_inf := optimisticGrad_dissip_aux hne hcl.isComplete hconv hα hκ hstep hmono z₀
    hlip hzInf_sol
  let Vinf : ℕ → ℝ := fun k ↦ optimisticLyapunov F α κ zInf (zSeq k) (zPrev k)
  have hVL := tendsto_atTop_ciInf haux_inf.2.1 ⟨0, by rintro _ ⟨k, rfl⟩; exact haux_inf.1 k⟩
  have hquad_zero : Tendsto (fun k ↦ (κ / 2) * ‖zSeq k - zPrev k‖ ^ 2) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_pow two_ne_zero] using
      tendsto_const_nhds.mul ((tendsto_zero_iff_norm_tendsto_zero.mp hdiff_prev).pow 2)
  have hcross_zero : Tendsto (fun k ↦
      ⟪zSeq k - zInf, F (zSeq k) - F (zPrev k)⟫_ℝ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ k, ‖zSeq k - zInf‖ ≤ R + ‖zStar - zInf‖ := fun k ↦ by
      have hk := hseq_bdd k; rw [Metric.mem_closedBall, dist_eq_norm] at hk
      exact (norm_sub_le_norm_sub_add_norm_sub _ zStar zInf).trans (by linarith)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hbound k) (norm_nonneg _))) ?_
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_zero_iff_norm_tendsto_zero.mp hF_diff_zero)
  have hdist_sq_lim :
      Tendsto (fun k ↦ (2 * α)⁻¹ * ‖zSeq k - zInf‖ ^ 2) atTop (𝓝 (⨅ k, Vinf k)) := by
    have heq : (fun k ↦ (2 * α)⁻¹ * ‖zSeq k - zInf‖ ^ 2) =
        fun k ↦ Vinf k - (κ / 2) * ‖zSeq k - zPrev k‖ ^ 2 +
          ⟪zSeq k - zInf, F (zSeq k) - F (zPrev k)⟫_ℝ := by
      funext k; dsimp [Vinf]; rw [optimisticLyapunov_def]; ring
    rw [heq]; simpa only [sub_zero, add_zero] using (hVL.sub hquad_zero).add hcross_zero
  have hsubseq_sq : Tendsto (fun j ↦ (2 * α)⁻¹ * ‖zSeq (φ j) - zInf‖ ^ 2) atTop (𝓝 0) := by
    have hsub : Tendsto (fun j ↦ (2 * α)⁻¹ * ‖zSeq (φ j) - zInf‖ ^ 2) atTop
        (𝓝 ((2 * α)⁻¹ * ‖zInf - zInf‖ ^ 2)) :=
      tendsto_const_nhds.mul (((hφ_lim.sub_const zInf).norm).pow 2)
    simpa only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] using hsub
  have hL0 := tendsto_nhds_unique (hdist_sq_lim.comp hφ.tendsto_atTop) hsubseq_sq
  rw [hL0] at hdist_sq_lim
  have hnorm_sq_zero : Tendsto (fun k ↦ ‖zSeq k - zInf‖ ^ 2) atTop (𝓝 0) := by
    simpa only [mul_zero, ← mul_assoc, mul_inv_cancel₀ h2α.ne', one_mul] using
      hdist_sq_lim.const_mul (2 * α)
  exact ⟨zInf, hzInf_sol, tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_zero_of_norm_sq_tendsto_zero hnorm_sq_zero))⟩

/-- **Finite-dimensional last-iterate convergence** of Popov's projected optimistic gradient method
(`z₀ ∈ K`). -/
theorem exists_tendsto_optimisticGradSeq [FiniteDimensional ℝ H]
    {K : Set H} (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    {F : H → H} {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hstep : 2 * α * κ < 1)
    (hmono : GameTheory.IsMonotoneOperatorOn K F)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖F x - F y‖ ≤ κ * ‖x - y‖)
    {z₀ : H} (hz₀ : z₀ ∈ K) (hex : ∃ zStar, GameTheory.IsVariationalInequalitySol K F zStar) :
    ∃ zInf, GameTheory.IsVariationalInequalitySol K F zInf ∧
      Tendsto (optimisticGradSeq K hne hcl.isComplete hconv F α z₀) atTop (𝓝 zInf) :=
  exists_tendsto_optimisticGradSeq_aux hne hcl hconv hα hκ hstep hmono z₀
    (fun j ↦ hlip _ (optimisticGradSeq_mem K hne hcl.isComplete hconv F α hz₀ j) _
      (optimisticGradPrev_mem K hne hcl.isComplete hconv F α hz₀ j))
    (lipschitzOnWith_iff_norm_sub_le.mpr (fun x hx y hy ↦ hlip x hx y hy) :
      LipschitzOnWith ⟨κ, hκ⟩ F K).continuousOn hex

/-- Global-Lipschitz **finite-dimensional last-iterate convergence** of Popov's projected optimistic
gradient method from arbitrary `z₀ : H`. -/
theorem exists_tendsto_optimisticGradSeq_global [FiniteDimensional ℝ H]
    {K : Set H} (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    {F : H → H} {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hstep : 2 * α * κ < 1)
    (hmono : GameTheory.IsMonotoneOperatorOn K F)
    (hlip : ∀ x y, ‖F x - F y‖ ≤ κ * ‖x - y‖)
    (z₀ : H) (hex : ∃ zStar, GameTheory.IsVariationalInequalitySol K F zStar) :
    ∃ zInf, GameTheory.IsVariationalInequalitySol K F zInf ∧
      Tendsto (optimisticGradSeq K hne hcl.isComplete hconv F α z₀) atTop (𝓝 zInf) :=
  exists_tendsto_optimisticGradSeq_aux hne hcl hconv hα hκ hstep hmono z₀
    (fun _ ↦ hlip _ _)
    (lipschitzWith_iff_norm_sub_le.mpr hlip : LipschitzWith ⟨κ, hκ⟩ F).continuous.continuousOn hex

end OptimisticGradTheory

end OptimisticGradMethod

/-! ### Planar Rotation Separation Witness -/

section PlanarWitness

/-- Projected forward gradient iteration `z_{k+1} = P_K(z_k - α F(z_k))` starting from `z₀`. -/
noncomputable def forwardGradSeq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    (F : H → H) (α : ℝ) (z₀ : H) : ℕ → H
  | 0 => z₀
  | k + 1 => GameTheory.hilbertProjection K hne hcomp hconv
      (forwardGradSeq K hne hcomp hconv F α z₀ k -
        α • F (forwardGradSeq K hne hcomp hconv F α z₀ k))

theorem forwardGradSeq_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    (F : H → H) (α : ℝ) (z₀ : H) :
    ∀ k : ℕ, forwardGradSeq K hne hcomp hconv F α z₀ k =
      match k with
      | 0 => z₀
      | m + 1 => GameTheory.hilbertProjection K hne hcomp hconv
          (forwardGradSeq K hne hcomp hconv F α z₀ m -
            α • F (forwardGradSeq K hne hcomp hconv F α z₀ m))
  | 0 => rfl
  | _ + 1 => rfl

@[simp, grind =] theorem forwardGradSeq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (z₀ : H) :
    forwardGradSeq K hne hcomp hconv F α z₀ 0 = z₀ := rfl

@[simp, grind =] theorem forwardGradSeq_succ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : H → H) (α : ℝ) (z₀ : H) (k : ℕ) :
    forwardGradSeq K hne hcomp hconv F α z₀ (k + 1) =
      GameTheory.hilbertProjection K hne hcomp hconv
        (forwardGradSeq K hne hcomp hconv F α z₀ k -
          α • F (forwardGradSeq K hne hcomp hconv F α z₀ k)) := rfl

private lemma hilbertProjection_closedBall_of_one_lt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hne : (Metric.closedBall (0 : H) 1).Nonempty)
    (hcomp : IsComplete (Metric.closedBall (0 : H) 1))
    (hconv : Convex ℝ (Metric.closedBall (0 : H) 1)) {u : H} (hu : 1 < ‖u‖) :
    GameTheory.hilbertProjection (Metric.closedBall 0 1) hne hcomp hconv u = (‖u‖⁻¹) • u := by
  symm; rw [GameTheory.eq_hilbertProjection_iff]
  have hu_pos : 0 < ‖u‖ := zero_lt_one.trans hu
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hu_pos.ne']
  · have hy_norm : ‖y‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
    rw [show u - ‖u‖⁻¹ • u = (1 - ‖u‖⁻¹) • u by rw [sub_smul, one_smul],
      real_inner_smul_left, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hcs : ⟪u, y⟫_ℝ ≤ ‖u‖ := (real_inner_le_norm u y).trans
      ((mul_le_mul_of_nonneg_left hy_norm hu_pos.le).trans_eq (mul_one _))
    have hmul : ‖u‖⁻¹ * ‖u‖ ^ 2 = ‖u‖ := by
      rw [sq, ← mul_assoc, inv_mul_cancel₀ hu_pos.ne', one_mul]
    exact mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hu).le) (by linarith)

/-- On the unit closed ball in `EuclideanSpace ℝ (Fin 2)` with `GameTheory.planarSkew`,
Korpelevich's projected extragradient iteration (`α = 1 / 2`) converges to `0`. -/
theorem tendsto_extragradientSeq_planarSkew_zero :
    let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let hne : B.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    let hcomp : IsComplete B := Metric.isClosed_closedBall.isComplete
    let hconv : Convex ℝ B := convex_closedBall 0 1
    Tendsto
      (extragradientSeq B hne hcomp hconv GameTheory.planarSkew (1 / 2) (EuclideanSpace.single 0 1))
      atTop (𝓝 0) := by
  have hlip : ∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖GameTheory.planarSkew x - GameTheory.planarSkew y‖ ≤ 1 * ‖x - y‖ := fun x y ↦ by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
      GameTheory.lipschitzWith_one_planarSkew.dist_le_mul x y
  obtain ⟨zInf, hsol, hlim, -⟩ := exists_tendsto_extragradientSeq_global
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ Metric.isClosed_closedBall (convex_closedBall 0 1)
    (α := 1 / 2) (κ := 1) (by norm_num) zero_le_one (by norm_num)
    (GameTheory.isMonotoneOperatorOn_planarSkew _) hlip (EuclideanSpace.single 0 1)
    ⟨0, (GameTheory.isVariationalInequalitySol_closedBall_planarSkew_iff 0).mpr rfl⟩
  have hz0 : zInf = 0 :=
    (GameTheory.isVariationalInequalitySol_closedBall_planarSkew_iff zInf).mp hsol
  simpa only [hz0] using hlim

/-- On the unit closed ball in `EuclideanSpace ℝ (Fin 2)` with `GameTheory.planarSkew`, Popov's
projected optimistic gradient iteration (`α = 1 / 4`) converges to `0`. -/
theorem tendsto_optimisticGradSeq_planarSkew_zero :
    let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let hne : B.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    let hcomp : IsComplete B := Metric.isClosed_closedBall.isComplete
    let hconv : Convex ℝ B := convex_closedBall 0 1
    Tendsto (optimisticGradSeq B hne hcomp hconv GameTheory.planarSkew (1 / 4)
      (EuclideanSpace.single 0 1)) atTop (𝓝 0) := by
  have hlip : ∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖GameTheory.planarSkew x - GameTheory.planarSkew y‖ ≤ 1 * ‖x - y‖ := fun x y ↦ by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
      GameTheory.lipschitzWith_one_planarSkew.dist_le_mul x y
  obtain ⟨zInf, hsol, hlim⟩ := exists_tendsto_optimisticGradSeq_global
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ Metric.isClosed_closedBall (convex_closedBall 0 1)
    (α := 1 / 4) (κ := 1) (by norm_num) zero_le_one (by norm_num)
    (GameTheory.isMonotoneOperatorOn_planarSkew _) hlip (EuclideanSpace.single 0 1)
    ⟨0, (GameTheory.isVariationalInequalitySol_closedBall_planarSkew_iff 0).mpr rfl⟩
  have hz0 : zInf = 0 :=
    (GameTheory.isVariationalInequalitySol_closedBall_planarSkew_iff zInf).mp hsol
  simpa only [hz0] using hlim

/-- Projected forward gradient on `Metric.closedBall 0 1` for `GameTheory.planarSkew` from
`EuclideanSpace.single 0 1` satisfies `‖z_k‖ = 1` for all `k : ℕ` and every `0 < α`. -/
theorem norm_forwardGradSeq_planarSkew_eq_one {α : ℝ} (hα : 0 < α) (k : ℕ) :
    ‖forwardGradSeq (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩ Metric.isClosed_closedBall.isComplete
        (convex_closedBall 0 1) GameTheory.planarSkew α (EuclideanSpace.single 0 1) k‖ = 1 := by
  induction k with
  | zero => change ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1; simp
  | succ m hm =>
      set z := forwardGradSeq (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩ Metric.isClosed_closedBall.isComplete
        (convex_closedBall 0 1) GameTheory.planarSkew α (EuclideanSpace.single 0 1) m
      have horth : ⟪z, GameTheory.planarSkew z⟫_ℝ = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Fin.sum_univ_two, GameTheory.planarSkew_apply_zero,
          GameTheory.planarSkew_apply_one]; ring
      have hsq : ‖z - α • GameTheory.planarSkew z‖ ^ 2 = 1 + α ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_right, horth, norm_smul, Real.norm_of_nonneg hα.le,
          GameTheory.norm_planarSkew, hm]; ring
      have hgt : 1 < ‖z - α • GameTheory.planarSkew z‖ := by
        have hpos : 0 < α ^ 2 := sq_pos_of_pos hα
        nlinarith [norm_nonneg (z - α • GameTheory.planarSkew z)]
      change ‖GameTheory.hilbertProjection (Metric.closedBall 0 1)
          ⟨0, Metric.mem_closedBall_self zero_le_one⟩ Metric.isClosed_closedBall.isComplete
          (convex_closedBall 0 1) (z - α • GameTheory.planarSkew z)‖ = 1
      rw [hilbertProjection_closedBall_of_one_lt ⟨0, Metric.mem_closedBall_self zero_le_one⟩
          Metric.isClosed_closedBall.isComplete (convex_closedBall 0 1) hgt,
        norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ (zero_lt_one.trans hgt).ne']

/-- Projected forward gradient on `Metric.closedBall 0 1` for `GameTheory.planarSkew` starting at
`EuclideanSpace.single 0 1` never converges to `0` for any `0 < α`. -/
theorem not_tendsto_forwardGradSeq_planarSkew_zero {α : ℝ} (hα : 0 < α) :
    ¬ Tendsto (forwardGradSeq (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩ Metric.isClosed_closedBall.isComplete
        (convex_closedBall 0 1) GameTheory.planarSkew α (EuclideanSpace.single 0 1))
      atTop (𝓝 0) := by
  intro hlim
  have hnorm : Tendsto (fun k ↦ ‖forwardGradSeq (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩ Metric.isClosed_closedBall.isComplete
      (convex_closedBall 0 1) GameTheory.planarSkew α (EuclideanSpace.single 0 1) k‖)
      atTop (𝓝 0) := by simpa only [norm_zero] using hlim.norm
  have heq : (1 : ℝ) = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun k ↦ (norm_forwardGradSeq_planarSkew_eq_one hα k).symm) hnorm
  norm_num at heq

end PlanarWitness

end Optimization
