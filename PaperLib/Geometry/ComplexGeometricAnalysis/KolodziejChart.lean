/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejSpace

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Topology.MetricSpace.Holder

/-!
# Chart-Level Hölder Patching, Interpolation, and Atlas Helpers

Chart-level analytic bridge for Yau's smooth continuity method on compact complex manifolds:

1. `TauCeti.holderOnWith_closedBall_of_local_delta`: upgrades a local `δ`-ball Hölder estimate on
   `closedBall z₀ R` to a global Hölder estimate on `closedBall z₀ R` with an explicit constant.
2. `TauCeti.exists_norm_fderiv_and_secondFDeriv_le_of_c0_holder`: bounds `‖fderiv ℝ g z‖` and
   `‖fderiv ℝ (fderiv ℝ g) z‖` on `ball z₀ r` in terms of the `C⁰` bound and second-derivative
   Hölder seminorm on `ball z₀ (2 * r)`.
3. `TauCeti.exists_holomorphicAtlas_of_radii`: constructs a finite `HolomorphicAtlas E M` whose
   chart radii are bounded above by a prescribed positive function `rmax : M → ℝ`.
4. `TauCeti.exists_manifoldC2Alpha_norm_le_of_c0_chart_holder`: bounds
   `‖ManifoldC2Alpha.ofSmooth A hα φ‖` linearly by the global `C⁰` bound of `φ` and the chartwise
   second-derivative Hölder seminorm on `A.ball₂ i`.
-/

noncomputable section

open Filter Metric Set
open scoped ContDiff Manifold NNReal Topology TauCeti.ComplexManifold

namespace TauCeti

/-! ### Part 1: Local-to-global Hölder patching on a closed ball -/

private lemma dist_le_sum_range {X : Type*} [PseudoMetricSpace X] (w : ℕ → X) :
    ∀ N : ℕ, dist (w 0) (w N) ≤ ∑ k ∈ Finset.range N, dist (w k) (w (k + 1))
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ]
    exact (dist_triangle (w 0) (w N) (w (N + 1))).trans
      (add_le_add (dist_le_sum_range w N) le_rfl)

public section HolderPatching

/-- Local-to-global Hölder patching on a closed ball: if `g` is `(C, α)`-Hölder on every
`closedBall z δ ∩ closedBall z₀ R` with `z ∈ closedBall z₀ R`, then `g` is
`(C * (2 * R / δ + 1).toNNReal, α)`-Hölder on the full ball `closedBall z₀ R`. -/
theorem holderOnWith_closedBall_of_local_delta
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace F]
    {z₀ : E} {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) {C α : ℝ≥0} {g : E → F}
    (hg : ∀ z ∈ closedBall z₀ R, HolderOnWith C α g (closedBall z δ ∩ closedBall z₀ R)) :
    HolderOnWith (C * (2 * R / δ + 1).toNNReal) α g (closedBall z₀ R) := by
  have hfac_nn : 0 ≤ 2 * R / δ + 1 := by positivity
  have hfac_coe : ((C * (2 * R / δ + 1).toNNReal : ℝ≥0) : ℝ) = (C : ℝ) * (2 * R / δ + 1) := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hfac_nn]
  refine HolderOnWith.of_dist_le fun z₁ hz₁ z₂ hz₂ ↦ ?_
  rw [hfac_coe]
  by_cases hle : dist z₁ z₂ ≤ δ
  · have h1 : z₁ ∈ closedBall z₁ δ ∩ closedBall z₀ R := ⟨mem_closedBall_self hδ.le, hz₁⟩
    have h2 : z₂ ∈ closedBall z₁ δ ∩ closedBall z₀ R :=
      ⟨by simpa [mem_closedBall, dist_comm] using hle, hz₂⟩
    have hstep := (hg z₁ hz₁).dist_le h1 h2
    have hone : (1 : ℝ) ≤ 2 * R / δ + 1 := by
      have : 0 ≤ 2 * R / δ := by positivity
      linarith
    calc dist (g z₁) (g z₂) ≤ (C : ℝ) * dist z₁ z₂ ^ (α : ℝ) := hstep
      _ = (C : ℝ) * 1 * dist z₁ z₂ ^ (α : ℝ) := by ring
      _ ≤ (C : ℝ) * (2 * R / δ + 1) * dist z₁ z₂ ^ (α : ℝ) := by gcongr
  · push Not at hle
    have hdist_pos : 0 < dist z₁ z₂ := hδ.trans hle
    have hdist_le : dist z₁ z₂ ≤ 2 * R := by
      have h1 : dist z₁ z₀ ≤ R := mem_closedBall.mp hz₁
      have h2 : dist z₀ z₂ ≤ R := by rw [dist_comm]; exact mem_closedBall.mp hz₂
      linarith [dist_triangle z₁ z₀ z₂]
    let N : ℕ := ⌈dist z₁ z₂ / δ⌉₊
    have hN_pos : 0 < N := Nat.ceil_pos.mpr (div_pos hdist_pos hδ)
    have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hN_ge : dist z₁ z₂ / δ ≤ (N : ℝ) := Nat.le_ceil _
    have hN_le : (N : ℝ) ≤ 2 * R / δ + 1 := by
      have h1 : (N : ℝ) < dist z₁ z₂ / δ + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : dist z₁ z₂ / δ ≤ 2 * R / δ := div_le_div_of_nonneg_right hdist_le hδ.le
      linarith
    let w : ℕ → E := fun k ↦ z₁ + ((k : ℝ) / (N : ℝ)) • (z₂ - z₁)
    have hw0 : w 0 = z₁ := by simp [w]
    have hwN : w N = z₂ := by simp [w, div_self hN_posR.ne']
    have hw_mem (k : ℕ) (hk : k ≤ N) : w k ∈ closedBall z₀ R := by
      rw [mem_closedBall, dist_eq_norm]
      set t : ℝ := (k : ℝ) / (N : ℝ)
      have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg k) hN_posR.le
      have ht1 : t ≤ 1 := (div_le_one hN_posR).mpr (Nat.cast_le.mpr hk)
      have hsub : w k - z₀ = (1 - t) • (z₁ - z₀) + t • (z₂ - z₀) := by
        dsimp only [w]
        rw [sub_smul, one_smul, smul_sub, smul_sub, smul_sub]
        abel
      have h1 : ‖z₁ - z₀‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hz₁
      have h2 : ‖z₂ - z₀‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hz₂
      calc ‖w k - z₀‖ = ‖(1 - t) • (z₁ - z₀) + t • (z₂ - z₀)‖ := by rw [hsub]
        _ ≤ ‖(1 - t) • (z₁ - z₀)‖ + ‖t • (z₂ - z₀)‖ := norm_add_le _ _
        _ = (1 - t) * ‖z₁ - z₀‖ + t * ‖z₂ - z₀‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
        _ ≤ (1 - t) * R + t * R := by gcongr
        _ = R := by ring
    have hw_step (k : ℕ) : dist (w k) (w (k + 1)) ≤ δ := by
      rw [dist_comm, dist_eq_norm]
      have hdiff : w (k + 1) - w k = ((N : ℝ)⁻¹) • (z₂ - z₁) := by
        dsimp only [w]
        have hcoef : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = (N : ℝ)⁻¹ := by
          push_cast; field_simp [hN_posR.ne']; ring
        rw [add_sub_add_left_eq_sub, ← sub_smul, hcoef]
      rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_posR.le), ← dist_eq_norm,
        dist_comm, inv_mul_eq_div, div_le_iff₀ hN_posR]
      have hmul := (div_le_iff₀ hδ).mp hN_ge
      linarith
    have hseg (k : ℕ) (hk : k ∈ Finset.range N) :
        dist (g (w k)) (g (w (k + 1))) ≤ (C : ℝ) * dist z₁ z₂ ^ (α : ℝ) := by
      have hk_lt : k < N := Finset.mem_range.mp hk
      have hwk : w k ∈ closedBall z₀ R := hw_mem k hk_lt.le
      have hwk1 : w (k + 1) ∈ closedBall z₀ R := hw_mem (k + 1) hk_lt
      have hm1 : w k ∈ closedBall (w k) δ ∩ closedBall z₀ R := ⟨mem_closedBall_self hδ.le, hwk⟩
      have hm2 : w (k + 1) ∈ closedBall (w k) δ ∩ closedBall z₀ R :=
        ⟨by rw [mem_closedBall, dist_comm]; exact hw_step k, hwk1⟩
      have hstep := (hg (w k) hwk).dist_le hm1 hm2
      have hrpow : dist (w k) (w (k + 1)) ^ (α : ℝ) ≤ dist z₁ z₂ ^ (α : ℝ) :=
        Real.rpow_le_rpow dist_nonneg ((hw_step k).trans hle.le) α.coe_nonneg
      exact hstep.trans (mul_le_mul_of_nonneg_left hrpow C.coe_nonneg)
    calc dist (g z₁) (g z₂) = dist (g (w 0)) (g (w N)) := by rw [hw0, hwN]
      _ ≤ ∑ k ∈ Finset.range N, dist (g (w k)) (g (w (k + 1))) :=
          dist_le_sum_range (fun k ↦ g (w k)) N
      _ ≤ ∑ _k ∈ Finset.range N, (C : ℝ) * dist z₁ z₂ ^ (α : ℝ) := Finset.sum_le_sum hseg
      _ = (N : ℝ) * ((C : ℝ) * dist z₁ z₂ ^ (α : ℝ)) := by simp
      _ ≤ (2 * R / δ + 1) * ((C : ℝ) * dist z₁ z₂ ^ (α : ℝ)) := by gcongr
      _ = (C : ℝ) * (2 * R / δ + 1) * dist z₁ z₂ ^ (α : ℝ) := by ring

end HolderPatching

/-! ### Part 2: Interior $C^1$/$C^2$ interpolation from $C^0$ and $[D^2 g]_{C^{0,\alpha}}$ -/

private lemma norm_fderiv_fderiv_sub_le_iteratedFDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : E → ℝ) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y‖ ≤
      ‖iteratedFDeriv ℝ 2 g x - iteratedFDeriv ℝ 2 g y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg u))
    fun v ↦ ?_
  have heq : ((fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y) u) v =
      (iteratedFDeriv ℝ 2 g x - iteratedFDeriv ℝ 2 g y) ![u, v] := by
    simp only [sub_apply, iteratedFDeriv_two_apply]
    rfl
  rw [heq]
  calc ‖(iteratedFDeriv ℝ 2 g x - iteratedFDeriv ℝ 2 g y) ![u, v]‖
      ≤ ‖iteratedFDeriv ℝ 2 g x - iteratedFDeriv ℝ 2 g y‖ * ∏ i : Fin 2, ‖![u, v] i‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ 2 g x - iteratedFDeriv ℝ 2 g y‖ * ‖u‖ * ‖v‖ := by
        rw [Fin.prod_univ_two]; simp [mul_assoc]

private lemma opNorm_le_of_unit_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C) (h : ∀ v : E, ‖v‖ ≤ 1 → |L v| ≤ C) :
    ‖L‖ ≤ C := by
  refine L.opNorm_le_bound hC fun u ↦ ?_
  by_cases hu : u = 0
  · subst hu; simp
  · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let v : E := ‖u‖⁻¹ • u
    have hv : ‖v‖ ≤ 1 := by
      simp [v, norm_smul, inv_mul_cancel₀ hpos.ne']
    have hLu : L u = ‖u‖ * L v := by
      simp [v, map_smul, smul_eq_mul, mul_inv_cancel_left₀ hpos.ne']
    rw [Real.norm_eq_abs, hLu, abs_mul, abs_of_pos hpos, mul_comm]
    exact mul_le_mul_of_nonneg_right (h v hv) hpos.le

public section DerivativeInterpolation

/-- Interior interpolation bound on a ball: the operator norms of the first and second Fréchet
derivatives of `g` on `ball z₀ r` are bounded by `K * (M₀ + H₂)` for a constant `K ≥ 0` depending
only on `r` and `α`, where `M₀` bounds `|g|` and `H₂` bounds the `α`-Hölder seminorm of
`iteratedFDeriv ℝ 2 g` on `ball z₀ (2 * r)`. -/
theorem exists_norm_fderiv_and_secondFDeriv_le_of_c0_holder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (α : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (z₀ : E) (g : E → ℝ) (M₀ H₂ : ℝ),
        0 ≤ M₀ → 0 ≤ H₂ →
        ContDiffOn ℝ 2 g (ball z₀ (2 * r)) →
        (∀ y ∈ ball z₀ (2 * r), |g y| ≤ M₀) →
        HolderOnWith H₂.toNNReal α (iteratedFDeriv ℝ 2 g) (ball z₀ (2 * r)) →
        ∀ z ∈ ball z₀ r,
          ‖fderiv ℝ g z‖ ≤ K * (M₀ + H₂) ∧
          ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ K * (M₀ + H₂) := by
  let K₁ : ℝ := max (36 / r) (288 / r ^ 2)
  let K₂ : ℝ := max ((r / 6) * (r / 2) ^ (α : ℝ)) (2 * (r / 2) ^ (α : ℝ))
  let K : ℝ := K₁ + K₂
  have hK₁_nn : 0 ≤ K₁ := le_trans (by positivity) (le_max_left _ _)
  have hK₂_nn : 0 ≤ K₂ := le_trans (by positivity) (le_max_left _ _)
  refine ⟨K, add_nonneg hK₁_nn hK₂_nn, fun z₀ g M₀ H₂ hM₀ hH₂ hg hM₀_bd hH₂_bd z hz ↦ ?_⟩
  let D : ℝ := 144 * M₀ / r ^ 2 + H₂ * (r / 2) ^ (α : ℝ)
  have hD_nn : 0 ≤ D := by positivity
  -- Directional bounds along `t ↦ g (z + t • v)` for `‖v‖ ≤ 1`.
  have hdir (v : E) (hv : ‖v‖ ≤ 1) :
      |fderiv ℝ g z v| ≤ 36 * M₀ / r + (r / 6) * (r / 2) ^ (α : ℝ) * H₂ ∧
      |fderiv ℝ (fderiv ℝ g) z v v| ≤ D := by
    let γ : ℝ → E := fun t ↦ z + t • v
    let h : ℝ → ℝ := fun t ↦ g (γ t)
    let h' : ℝ → ℝ := fun t ↦ fderiv ℝ g (γ t) v
    let h'' : ℝ → ℝ := fun t ↦ fderiv ℝ (fderiv ℝ g) (γ t) v v
    have hγ_mem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (r / 2)) : γ t ∈ ball z₀ (2 * r) := by
      rw [mem_ball]
      have htz : dist (γ t) z ≤ r / 2 := by
        rw [dist_eq_norm, show γ t - z = t • v by simp [γ], norm_smul, Real.norm_of_nonneg ht.1]
        calc t * ‖v‖ ≤ (r / 2) * 1 := mul_le_mul ht.2 hv (norm_nonneg v) (by positivity)
          _ = r / 2 := mul_one _
      have hz' : dist z z₀ < r := mem_ball.mp hz
      linarith [dist_triangle (γ t) z z₀]
    have hg_at (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (r / 2)) : ContDiffAt ℝ 2 g (γ t) :=
      (hg (γ t) (hγ_mem t ht)).contDiffAt (isOpen_ball.mem_nhds (hγ_mem t ht))
    have hγ_deriv (t : ℝ) : HasDerivAt γ v t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s • v) ((1 : ℝ) • v) t := (hasDerivAt_id t).smul_const v
      simpa [γ, one_smul] using h1.const_add z
    have hh_deriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (r / 2)) : HasDerivAt h (h' t) t := by
      have hd : HasFDerivAt g (fderiv ℝ g (γ t)) (γ t) :=
        ((hg_at t ht).differentiableAt (by norm_num)).hasFDerivAt
      exact hd.comp_hasDerivAt t (hγ_deriv t)
    have hh'_deriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (r / 2)) : HasDerivAt h' (h'' t) t := by
      have hd1 : DifferentiableAt ℝ (fderiv ℝ g) (γ t) :=
        ((hg_at t ht).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hcomp : HasFDerivAt (fun x ↦ fderiv ℝ g x v)
          ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ g) (γ t))) (γ t) :=
        (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (γ t) hd1.hasFDerivAt
      exact hcomp.comp_hasDerivAt t (hγ_deriv t)
    have hh_cont : ContinuousOn h (Icc 0 (r / 2)) :=
      fun t ht ↦ (hh_deriv t ht).continuousAt.continuousWithinAt
    have hh'_cont : ContinuousOn h' (Icc 0 (r / 2)) :=
      fun t ht ↦ (hh'_deriv t ht).continuousAt.continuousWithinAt
    -- First MVT on `[0, r / 6]`.
    obtain ⟨c₁, hc₁, hc₁_eq⟩ := exists_hasDerivAt_eq_slope h h' (show (0 : ℝ) < r / 6 by positivity)
      (hh_cont.mono (Icc_subset_Icc_right (by linarith)))
      (fun t ht ↦ hh_deriv t ⟨ht.1.le, ht.2.le.trans (by linarith)⟩)
    have hc₁_mem : c₁ ∈ Icc (0 : ℝ) (r / 2) := ⟨hc₁.1.le, hc₁.2.le.trans (by linarith)⟩
    have hc₁_bd : |h' c₁| ≤ 12 * M₀ / r := by
      rw [hc₁_eq, sub_zero, abs_div, abs_of_pos (show (0 : ℝ) < r / 6 by positivity)]
      have hb1 : |h (r / 6)| ≤ M₀ := hM₀_bd _ (hγ_mem (r / 6) ⟨by positivity, by linarith⟩)
      have hb0 : |h 0| ≤ M₀ := hM₀_bd _ (hγ_mem 0 ⟨le_rfl, by positivity⟩)
      calc |h (r / 6) - h 0| / (r / 6)
          ≤ (|h (r / 6)| + |h 0|) / (r / 6) :=
            div_le_div_of_nonneg_right (abs_sub _ _) (by positivity)
        _ ≤ (M₀ + M₀) / (r / 6) :=
            div_le_div_of_nonneg_right (add_le_add hb1 hb0) (by positivity)
        _ = 12 * M₀ / r := by field_simp [hr.ne']; ring
    -- Second MVT on `[r / 3, r / 2]`.
    obtain ⟨c₂, hc₂, hc₂_eq⟩ := exists_hasDerivAt_eq_slope h h'
      (show r / 3 < r / 2 by linarith)
      (hh_cont.mono (Icc_subset_Icc_left (by positivity)))
      (fun t ht ↦ hh_deriv t ⟨(show (0 : ℝ) ≤ r / 3 by positivity).trans ht.1.le, ht.2.le⟩)
    have hc₂_mem : c₂ ∈ Icc (0 : ℝ) (r / 2) :=
      ⟨(show (0 : ℝ) ≤ r / 3 by positivity).trans hc₂.1.le, hc₂.2.le⟩
    have hc₂_bd : |h' c₂| ≤ 12 * M₀ / r := by
      have hden : r / 2 - r / 3 = r / 6 := by ring
      rw [hc₂_eq, hden, abs_div, abs_of_pos (show (0 : ℝ) < r / 6 by positivity)]
      have hb1 : |h (r / 2)| ≤ M₀ := hM₀_bd _ (hγ_mem (r / 2) ⟨by positivity, le_rfl⟩)
      have hb2 : |h (r / 3)| ≤ M₀ := hM₀_bd _ (hγ_mem (r / 3) ⟨by positivity, by linarith⟩)
      calc |h (r / 2) - h (r / 3)| / (r / 6)
          ≤ (|h (r / 2)| + |h (r / 3)|) / (r / 6) :=
            div_le_div_of_nonneg_right (abs_sub _ _) (by positivity)
        _ ≤ (M₀ + M₀) / (r / 6) :=
            div_le_div_of_nonneg_right (add_le_add hb1 hb2) (by positivity)
        _ = 12 * M₀ / r := by field_simp [hr.ne']; ring
    -- Third MVT on `[c₁, c₂]` for `h'`.
    have hc₁₂_gap : r / 6 ≤ c₂ - c₁ := by linarith [hc₁.2, hc₂.1]
    have hc₁₂_lt : c₁ < c₂ := by linarith
    obtain ⟨c₃, hc₃, hc₃_eq⟩ := exists_hasDerivAt_eq_slope h' h'' hc₁₂_lt
      (hh'_cont.mono (Icc_subset_Icc hc₁_mem.1 hc₂_mem.2))
      (fun t ht ↦ hh'_deriv t ⟨hc₁_mem.1.trans ht.1.le, ht.2.le.trans hc₂_mem.2⟩)
    have hc₃_mem : c₃ ∈ Icc (0 : ℝ) (r / 2) :=
      ⟨hc₁_mem.1.trans hc₃.1.le, hc₃.2.le.trans hc₂_mem.2⟩
    have hc₃_bd : |h'' c₃| ≤ 144 * M₀ / r ^ 2 := by
      rw [hc₃_eq, abs_div, abs_of_pos (sub_pos.mpr hc₁₂_lt)]
      calc |h' c₂ - h' c₁| / (c₂ - c₁)
          ≤ (|h' c₂| + |h' c₁|) / (c₂ - c₁) :=
            div_le_div_of_nonneg_right (abs_sub _ _) (sub_pos.mpr hc₁₂_lt).le
        _ ≤ (12 * M₀ / r + 12 * M₀ / r) / (r / 6) := by
            have hnum : |h' c₂| + |h' c₁| ≤ 12 * M₀ / r + 12 * M₀ / r :=
              add_le_add hc₂_bd hc₁_bd
            exact (div_le_div_of_nonneg_right hnum (sub_pos.mpr hc₁₂_lt).le).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hc₁₂_gap)
        _ = 144 * M₀ / r ^ 2 := by field_simp [hr.ne']; ring
    -- Uniform bound on `|h'' t|` for `t ∈ [0, r / 2]` via Hölder continuity of `D²g`.
    have hh''_bd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (r / 2)) : |h'' t| ≤ D := by
      have hosc : |h'' t - h'' c₃| ≤ H₂ * (r / 2) ^ (α : ℝ) := by
        have heq : h'' t - h'' c₃ =
            (iteratedFDeriv ℝ 2 g (γ t) - iteratedFDeriv ℝ 2 g (γ c₃)) ![v, v] := by
          simp only [h'', sub_apply, iteratedFDeriv_two_apply]
          rfl
        have hdist_γ : dist (γ t) (γ c₃) ≤ r / 2 := by
          rw [dist_eq_norm, show γ t - γ c₃ = (t - c₃) • v by
            dsimp only [γ]; rw [add_sub_add_left_eq_sub, ← sub_smul], norm_smul, Real.norm_eq_abs]
          have habs : |t - c₃| ≤ r / 2 := abs_le.mpr ⟨by linarith [ht.1, hc₃_mem.2],
            by linarith [ht.2, hc₃_mem.1]⟩
          calc |t - c₃| * ‖v‖ ≤ (r / 2) * 1 := mul_le_mul habs hv (norm_nonneg v) (by positivity)
            _ = r / 2 := mul_one _
        have hhol := hH₂_bd.dist_le (hγ_mem t ht) (hγ_mem c₃ hc₃_mem)
        rw [dist_eq_norm, Real.coe_toNNReal _ hH₂] at hhol
        calc |h'' t - h'' c₃|
            = ‖(iteratedFDeriv ℝ 2 g (γ t) - iteratedFDeriv ℝ 2 g (γ c₃)) ![v, v]‖ := by
              rw [heq, Real.norm_eq_abs]
          _ ≤ ‖iteratedFDeriv ℝ 2 g (γ t) - iteratedFDeriv ℝ 2 g (γ c₃)‖ *
                ∏ i : Fin 2, ‖![v, v] i‖ := ContinuousMultilinearMap.le_opNorm _ _
          _ ≤ ‖iteratedFDeriv ℝ 2 g (γ t) - iteratedFDeriv ℝ 2 g (γ c₃)‖ * 1 := by
              rw [Fin.prod_univ_two]
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              simpa using mul_le_mul hv hv (norm_nonneg v) zero_le_one
          _ = ‖iteratedFDeriv ℝ 2 g (γ t) - iteratedFDeriv ℝ 2 g (γ c₃)‖ := mul_one _
          _ ≤ H₂ * dist (γ t) (γ c₃) ^ (α : ℝ) := hhol
          _ ≤ H₂ * (r / 2) ^ (α : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdist_γ α.coe_nonneg) hH₂
      calc |h'' t| = |(h'' t - h'' c₃) + h'' c₃| := by ring_nf
        _ ≤ |h'' t - h'' c₃| + |h'' c₃| := abs_add_le _ _
        _ ≤ H₂ * (r / 2) ^ (α : ℝ) + 144 * M₀ / r ^ 2 := add_le_add hosc hc₃_bd
        _ = D := by dsimp only [D]; ring
    -- Fourth MVT on `[0, c₁]` for `h'` to bound `|h' 0|`.
    obtain ⟨c₄, hc₄, hc₄_eq⟩ := exists_hasDerivAt_eq_slope h' h'' hc₁.1
      (hh'_cont.mono (Icc_subset_Icc le_rfl hc₁_mem.2))
      (fun t ht ↦ hh'_deriv t ⟨ht.1.le, ht.2.le.trans hc₁_mem.2⟩)
    have hc₄_mem : c₄ ∈ Icc (0 : ℝ) (r / 2) := ⟨hc₄.1.le, hc₄.2.le.trans hc₁_mem.2⟩
    have hdiff0 : |h' 0 - h' c₁| ≤ (r / 6) * D := by
      have heq : h' 0 - h' c₁ = -(c₁ * h'' c₄) := by
        rw [hc₄_eq, sub_zero]; field_simp [hc₁.1.ne']; ring
      rw [heq, abs_neg, abs_mul, abs_of_pos hc₁.1]
      exact mul_le_mul hc₁.2.le (hh''_bd c₄ hc₄_mem) (abs_nonneg _) (by positivity)
    have hh'0 : |h' 0| ≤ 36 * M₀ / r + (r / 6) * (r / 2) ^ (α : ℝ) * H₂ := by
      calc |h' 0| = |(h' 0 - h' c₁) + h' c₁| := by ring_nf
        _ ≤ |h' 0 - h' c₁| + |h' c₁| := abs_add_le _ _
        _ ≤ (r / 6) * D + 12 * M₀ / r := add_le_add hdiff0 hc₁_bd
        _ = 36 * M₀ / r + (r / 6) * (r / 2) ^ (α : ℝ) * H₂ := by
            dsimp only [D]; field_simp [hr.ne']; ring
    have hh''0 : |h'' 0| ≤ D := hh''_bd 0 ⟨le_rfl, by positivity⟩
    simpa [h', h'', γ] using And.intro hh'0 hh''0
  -- Conclude `‖fderiv ℝ g z‖` and `‖fderiv ℝ (fderiv ℝ g) z‖`.
  constructor
  · have h1 : ‖fderiv ℝ g z‖ ≤ 36 * M₀ / r + (r / 6) * (r / 2) ^ (α : ℝ) * H₂ :=
      opNorm_le_of_unit_le (fderiv ℝ g z) (by positivity) fun v hv ↦ (hdir v hv).1
    have hK_a : 36 / r ≤ K := (le_max_left _ _).trans (le_add_of_nonneg_right hK₂_nn)
    have hK_b : (r / 6) * (r / 2) ^ (α : ℝ) ≤ K :=
      (le_max_left _ _).trans (le_add_of_nonneg_left hK₁_nn)
    calc ‖fderiv ℝ g z‖ ≤ (36 / r) * M₀ + ((r / 6) * (r / 2) ^ (α : ℝ)) * H₂ := by
          linarith [show 36 * M₀ / r = (36 / r) * M₀ by ring]
      _ ≤ K * M₀ + K * H₂ := add_le_add (mul_le_mul_of_nonneg_right hK_a hM₀)
          (mul_le_mul_of_nonneg_right hK_b hH₂)
      _ = K * (M₀ + H₂) := by ring
  · -- Symmetry + polarization for `B := fderiv ℝ (fderiv ℝ g) z`.
    let B : E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ g) z
    have hsymm : ∀ u v : E, B u v = B v u :=
      ((hg z (ball_subset_ball (by linarith) hz)).contDiffAt
        (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hz))).isSymmSndFDerivAt (by simp)
    have hdiag (w : E) : |B w w| ≤ D * ‖w‖ ^ 2 := by
      by_cases hw : w = 0
      · subst hw; simp
      · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        let v : E := ‖w‖⁻¹ • w
        have hv : ‖v‖ ≤ 1 := by
          simp [v, norm_smul, inv_mul_cancel₀ hpos.ne']
        have hB : B w w = ‖w‖ ^ 2 * B v v := by
          simp only [v, map_smul, smul_apply, smul_eq_mul]
          field_simp [hpos.ne']
        rw [hB, abs_mul, abs_of_pos (sq_pos_of_pos hpos), mul_comm]
        exact mul_le_mul_of_nonneg_right (hdir v hv).2 (sq_nonneg _)
    have hunit (u v : E) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : |B u v| ≤ 2 * D := by
      have hpol : B (u + v) (u + v) - B (u - v) (u - v) = 4 * B u v := by
        simp only [map_add, map_sub, add_apply, sub_apply, hsymm v u]
        ring
      have huv1 : ‖u + v‖ ≤ 2 := (norm_add_le u v).trans (by linarith)
      have huv2 : ‖u - v‖ ≤ 2 := (norm_sub_le u v).trans (by linarith)
      have h1 : |B (u + v) (u + v)| ≤ 4 * D :=
        (hdiag (u + v)).trans (by nlinarith [pow_le_pow_left₀ (norm_nonneg _) huv1 2])
      have h2 : |B (u - v) (u - v)| ≤ 4 * D :=
        (hdiag (u - v)).trans (by nlinarith [pow_le_pow_left₀ (norm_nonneg _) huv2 2])
      have h4 : 4 * |B u v| ≤ 8 * D := by
        calc 4 * |B u v| = |4 * B u v| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          _ = |B (u + v) (u + v) - B (u - v) (u - v)| := by rw [hpol]
          _ ≤ |B (u + v) (u + v)| + |B (u - v) (u - v)| := abs_sub _ _
          _ ≤ 4 * D + 4 * D := add_le_add h1 h2
          _ = 8 * D := by ring
      linarith
    have hB_norm : ‖B‖ ≤ 2 * D := by
      refine B.opNorm_le_bound (by positivity) fun u ↦ ?_
      by_cases hu : u = 0
      · subst hu; simp
      · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
        let u₀ : E := ‖u‖⁻¹ • u
        have hu₀ : ‖u₀‖ ≤ 1 := by
          simp [u₀, norm_smul, inv_mul_cancel₀ hpos.ne']
        have hBu : ‖B u₀‖ ≤ 2 * D :=
          opNorm_le_of_unit_le (B u₀) (by positivity) fun v hv ↦ hunit u₀ v hu₀ hv
        have heq : B u = ‖u‖ • B u₀ := by
          simp [u₀, map_smul, smul_smul, mul_inv_cancel₀ hpos.ne']
        rw [heq, norm_smul, Real.norm_of_nonneg hpos.le, mul_comm]
        exact mul_le_mul_of_nonneg_right hBu hpos.le
    have hK_a : 288 / r ^ 2 ≤ K := (le_max_right _ _).trans (le_add_of_nonneg_right hK₂_nn)
    have hK_b : 2 * (r / 2) ^ (α : ℝ) ≤ K := (le_max_right _ _).trans (le_add_of_nonneg_left hK₁_nn)
    calc ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ 2 * D := hB_norm
      _ = (288 / r ^ 2) * M₀ + (2 * (r / 2) ^ (α : ℝ)) * H₂ := by dsimp only [D]; ring
      _ ≤ K * M₀ + K * H₂ := add_le_add (mul_le_mul_of_nonneg_right hK_a hM₀)
          (mul_le_mul_of_nonneg_right hK_b hH₂)
      _ = K * (M₀ + H₂) := by ring

end DerivativeInterpolation

/-! ### Part 3: Radius-bounded holomorphic atlases and $C^{2,\alpha}(M)$ norm bridge -/

public section AtlasAndManifoldBridge

/-- Every compact Hausdorff complex manifold admits a finite `HolomorphicAtlas` whose chart radii
are bounded above by a prescribed positive function `rmax : M → ℝ`. -/
theorem exists_holomorphicAtlas_of_radii (E : Type*) {M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [CompactSpace M] [T2Space M]
    (rmax : M → ℝ) (hrmax : ∀ x : M, 0 < rmax x) :
    ∃ A : HolomorphicAtlas E M, ∀ i : Fin A.nCharts, A.r i ≤ rmax (A.center i) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  choose rad hrad_pos hrad_le hrad_sub using fun x : M ↦
    show ∃ r > 0, r ≤ rmax x ∧ closedBall (chartAt E x x) (2 * r) ⊆ (chartAt E x).target from by
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (chartAt E x).open_target (chartAt E x x)
        ((chartAt E x).map_source (mem_chart_source E x))
      refine ⟨min (δ / 4) (rmax x), lt_min (by positivity) (hrmax x), min_le_right _ _,
        (closedBall_subset_ball ?_).trans hsub⟩
      linarith [min_le_left (δ / 4) (rmax x)]
  let U (x : M) : Set M := (chartAt E x).source ∩ chartAt E x ⁻¹' ball (chartAt E x x) (rad x)
  have hU_open (x : M) : IsOpen (U x) :=
    (chartAt E x).continuousOn.isOpen_inter_preimage (chartAt E x).open_source isOpen_ball
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open fun x _ ↦ mem_iUnion.mpr
    ⟨x, mem_chart_source E x, mem_ball_self (hrad_pos x)⟩
  let e := s.equivFin
  let center : Fin s.card → M := fun i ↦ (e.symm i).val
  let V (i : Fin s.card) := U (center i)
  have hV_cover : univ ⊆ ⋃ i, V i := fun x _ ↦ by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact mem_iUnion.mpr ⟨e ⟨y, hy⟩, by simpa [V, center] using hxy⟩
  obtain ⟨f, hf_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ V
    (fun i ↦ hU_open (center i)) hV_cover
  exact ⟨⟨s.card, center, fun i ↦ rad (center i), fun i ↦ hrad_pos (center i),
    fun i ↦ hrad_sub (center i),
    fun x ↦ by obtain ⟨i, hi⟩ := mem_iUnion.mp (hV_cover (mem_univ x)); exact ⟨i, hi⟩,
    fun i ↦ f i, fun i x ↦ f.nonneg i x, fun x ↦ by
      simpa [finsum_eq_sum_of_fintype] using f.sum_eq_one (mem_univ x),
    fun i ↦ hf_sub i⟩, fun i ↦ hrad_le (center i)⟩

/-- Global `ManifoldC2Alpha` norm control from a global `C⁰` bound and chartwise second-derivative
`α`-Hölder seminorm bounds on the double balls `A.ball₂ i`. -/
theorem exists_manifoldC2Alpha_norm_le_of_c0_chart_holder
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (A : HolomorphicAtlas E M) {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (M₀ H₂ : ℝ),
        0 ≤ M₀ → 0 ≤ H₂ →
        (∀ x : M, |φ x| ≤ M₀) →
        (∀ i : Fin A.nCharts,
          HolderOnWith H₂.toNNReal α (iteratedFDeriv ℝ 2 (φ ∘ (A.chart i).symm)) (A.ball₂ i)) →
        ‖ManifoldC2Alpha.ofSmooth A hα φ‖ ≤ C * (M₀ + H₂) := by
  obtain ⟨C_loc, hC_loc, hloc_bd⟩ := ManifoldC2Alpha.norm_le_of_local_bounds A hα
  choose Ki hKi_nn hKi using fun i : Fin A.nCharts ↦
    exists_norm_fderiv_and_secondFDeriv_le_of_c0_holder (E := E) (A.r_pos i) α
  let K : ℝ := ∑ i : Fin A.nCharts, Ki i
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun i _ ↦ hKi_nn i
  refine ⟨C_loc * (2 * K + 1), by positivity, fun φ M₀ H₂ hM₀ hH₂ hM₀_bd hH₂_bd ↦ ?_⟩
  let u : ManifoldC2Alpha A α := ManifoldC2Alpha.ofSmooth A hα φ
  let N₀ : ℝ≥0 := M₀.toNNReal
  let N₁ : ℝ≥0 := (K * (M₀ + H₂)).toNNReal
  let H₂' : ℝ≥0 := H₂.toNNReal
  have hbound : ‖u‖ ≤ C_loc * ((N₀ : ℝ) + N₁ + N₁ + H₂') := by
    refine hloc_bd u N₀ N₁ N₁ H₂' fun i ↦ ?_
    have hu_eq : (u : M → ℝ) ∘ (A.chart i).symm = φ ∘ (A.chart i).symm :=
      funext fun z ↦ ManifoldC2Alpha.ofSmooth_apply A hα φ ((A.chart i).symm z)
    have hcd : ContDiffOn ℝ 2 (φ ∘ (A.chart i).symm) (A.ball₂ i) :=
      ((φ.contMDiff.comp_contMDiffOn ((contMDiffOn_chart_symm (I := 𝓘(ℝ, E))
        (x := A.center i)).mono (A.ball₂_subset_target i))).of_le (by simp)).contDiffOn
    have hKi_le : Ki i ≤ K := Finset.single_le_sum (fun j _ ↦ hKi_nn j) (Finset.mem_univ i)
    have hball_sub : A.ball₁ i ⊆ A.ball₂ i := Metric.ball_subset_ball (by linarith [A.r_pos i])
    refine ⟨fun z hz ↦ ?_, ?_⟩
    · have hder := hKi i (A.chart i (A.center i)) (φ ∘ (A.chart i).symm) M₀ H₂ hM₀ hH₂ hcd
        (fun y _ ↦ hM₀_bd ((A.chart i).symm y)) (hH₂_bd i) z hz
      have hN₁_coe : (N₁ : ℝ) = K * (M₀ + H₂) := Real.coe_toNNReal _ (by positivity)
      refine ⟨?_, ?_, ?_⟩
      · rw [ManifoldC2Alpha.ofSmooth_apply, Real.coe_toNNReal _ hM₀]
        exact hM₀_bd ((A.chart i).symm z)
      · rw [hu_eq, hN₁_coe]
        exact hder.1.trans (mul_le_mul_of_nonneg_right hKi_le (add_nonneg hM₀ hH₂))
      · rw [hu_eq, hN₁_coe]
        exact hder.2.trans (mul_le_mul_of_nonneg_right hKi_le (add_nonneg hM₀ hH₂))
    · rw [hu_eq]
      refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
      have h1 := norm_fderiv_fderiv_sub_le_iteratedFDeriv (φ ∘ (A.chart i).symm) x y
      have h2 := (hH₂_bd i).dist_le (hball_sub hx) (hball_sub hy)
      simpa only [dist_eq_norm] using h1.trans (by simpa only [dist_eq_norm] using h2)
  have hsum : (N₀ : ℝ) + N₁ + N₁ + H₂' = (2 * K + 1) * (M₀ + H₂) := by
    rw [Real.coe_toNNReal _ hM₀, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hH₂]
    ring
  calc ‖u‖ ≤ C_loc * ((N₀ : ℝ) + N₁ + N₁ + H₂') := hbound
    _ = C_loc * (2 * K + 1) * (M₀ + H₂) := by rw [hsum]; ring

end AtlasAndManifoldBridge

end TauCeti
