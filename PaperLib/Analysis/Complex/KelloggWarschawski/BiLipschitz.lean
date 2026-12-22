/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.KelloggWarschawski.DerivBounds

import PaperLib.Analysis.Complex.KelloggWarschawski.Barrier
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Topology.Separation.InvFunOn

/-!
# Chord-Arc Quasiconvexity and Bi-Lipschitz Conformal Equivalence on $C^{1,\alpha}$ Domains

Using the uniform conformal derivative bounds from
`PaperLib.Analysis.Complex.KelloggWarschawski.DerivBounds` and the local $C^{1,\alpha}$ wedge
geometry from `PaperLib.Analysis.Complex.KelloggWarschawski.Barrier`, this module proves:
1. Any $C^{1,\alpha}$ Jordan domain $D$ ($0 < \alpha \le 1$) is quasiconvex with respect to
   piecewise-linear paths lying inside $D$: any two points $w_1, w_2 \in D$ can be joined by a
   polygonal path in $D$ of length at most $K |w_1 - w_2|$.
2. **Global bi-Lipschitz equivalence:** every Carathéodory-extended Riemann map
   $f : \overline{\mathbb{D}} \to \overline{D}$ satisfies
   $c' |z_1 - z_2| \le |f(z_1) - f(z_2)| \le C |z_1 - z_2|$ on `Metric.closedBall 0 1`
   (`Complex.exists_bilipschitz_of_isCkHolderJordanDomain`).

## Main declarations

* `Complex.exists_bilipschitz_of_isCkHolderJordanDomain`: global bi-Lipschitz equivalence on
  `Metric.closedBall 0 1`.
-/

@[expose] public section

open Filter Metric Real Set Topology
open scoped Real

namespace Complex

private lemma infDist_frontier_pos_of_mem_bilip {D : Set ℂ} (hJ : TauCeti.IsJordanDomain D)
    {w : ℂ} (hw : w ∈ D) : 0 < Metric.infDist w (frontier D) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hJ.isOpen w hw
  refine lt_of_lt_of_le hr ((Metric.le_infDist hJ.frontier_nonempty).mpr fun ξ hξ ↦ ?_)
  by_contra hlt; push Not at hlt
  have hmem : ξ ∈ D := hball (mem_ball.mpr (by rwa [dist_comm]))
  exact hξ.2 (by rw [hJ.isOpen.interior_eq]; exact hmem)

private lemma ball_infDist_subset_domain {D : Set ℂ} (hJ : TauCeti.IsJordanDomain D)
    {w : ℂ} (hw : w ∈ D) : ball w (Metric.infDist w (frontier D)) ⊆ D := by
  have hdisj : Disjoint (ball w (Metric.infDist w (frontier D))) (frontier D) :=
    Set.disjoint_left.mpr fun x hx hfr ↦ by
      have h1 := Metric.infDist_le_dist_of_mem (x := w) hfr
      rw [mem_ball, dist_comm] at hx; linarith
  exact (convex_ball w _).isPreconnected.subset_left_of_subset_union
    hJ.isOpen isClosed_closure.isOpen_compl
    (Set.disjoint_left.mpr fun x hx1 hx2 ↦ hx2 (subset_closure hx1))
    (fun x hx ↦ by
      by_cases hcl : x ∈ closure D
      · left
        by_contra hxD
        exact Set.disjoint_left.mp hdisj hx ⟨hcl, fun hi ↦
          hxD (by rwa [hJ.isOpen.interior_eq] at hi)⟩
      · right; exact hcl)
    ⟨w, mem_ball_self (infDist_frontier_pos_of_mem_bilip hJ hw), hw⟩

private lemma segment_subset_domain_of_norm_lt_infDist {D : Set ℂ} (hJ : TauCeti.IsJordanDomain D)
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ D) (h : ‖w₁ - w₂‖ < Metric.infDist w₁ (frontier D)) :
    segment ℝ w₁ w₂ ⊆ D := by
  intro ξ hξ
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hξ
  refine ball_infDist_subset_domain hJ hw₁ ?_
  rw [mem_ball, dist_eq_norm]
  have heq : a • w₁ + b • w₂ - w₁ = b • (w₂ - w₁) := by
    rw [smul_sub, show a = 1 - b by linarith]; simp [sub_smul]; abel
  rw [heq, norm_smul, Real.norm_of_nonneg hb, norm_sub_rev]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans_lt h

private lemma sum_fin_succ_sub {E : Type*} [AddCommGroup E] :
    ∀ (n : ℕ) (F : Fin (n + 1) → E),
      ∑ i : Fin n, (F i.succ - F i.castSucc) = F (Fin.last n) - F 0
  | 0, F => by simp
  | n + 1, F => by
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ i : Fin n, (F i.castSucc.succ - F i.castSucc.castSucc) =
        F (Fin.last n).castSucc - F 0 := by
      have ih := sum_fin_succ_sub n (fun j ↦ F j.castSucc)
      simpa only [Fin.succ_castSucc, Fin.castSucc_zero] using ih
    rw [h1, Fin.succ_last]
    abel

/-- Helper: pushing a point `w ∈ D` along the inward normal at its closest boundary point `w₀` to
height `h` stays inside `D` and has distance at least `(7 / 8) * h` from `frontier D`. -/
private lemma push_inward_normal {α : ℝ} {D : Set ℂ} (hα0 : 0 < α)
    (hJ : TauCeti.IsJordanDomain D) {r₀ A s₁ : ℝ} (hA_pos : 0 < A)
    (hs₁_r0 : 256 * s₁ ≤ r₀)
    (hA_bound : ∀ x : ℝ, |x| ≤ 256 * s₁ → A * |x| ^ (1 + α) ≤ (1 / 128) * |x|)
    (hwedge : ∀ w₀ ∈ frontier D, ∃ u : ℂ, ‖u‖ = 1 ∧
      (∀ w ∈ frontier D, ‖w - w₀‖ < r₀ → |(u * (w - w₀)).im| ≤ A * |(u * (w - w₀)).re| ^ (1 + α)) ∧
      (∀ ζ : ℂ, ‖ζ‖ < r₀ → A * |ζ.re| ^ (1 + α) < ζ.im → w₀ + u⁻¹ * ζ ∈ D) ∧
      (∀ ζ : ℂ, ‖ζ‖ < r₀ → ζ.im < -A * |ζ.re| ^ (1 + α) → w₀ + u⁻¹ * ζ ∉ closure D) ∧
      (∀ w ∈ D, ‖w - w₀‖ < r₀ → -A * |(u * (w - w₀)).re| ^ (1 + α) < (u * (w - w₀)).im))
    {w : ℂ} (hw : w ∈ D) {h : ℝ} (hle : Metric.infDist w (frontier D) ≤ h) (hh_lt : h < 32 * s₁) :
    ∃ w' ∈ D, ∃ w₀ ∈ frontier D, ∃ u : ℂ, ‖u‖ = 1 ∧
      w' = w₀ + u⁻¹ * ((h : ℂ) * Complex.I) ∧
      ‖w - w₀‖ = Metric.infDist w (frontier D) ∧
      segment ℝ w w' ⊆ D ∧ ‖w' - w‖ ≤ h ∧
      (7 / 8 : ℝ) * h ≤ Metric.infDist w' (frontier D) ∧
      (∀ ζ : ℂ, ‖ζ‖ < r₀ → A * |ζ.re| ^ (1 + α) < ζ.im → w₀ + u⁻¹ * ζ ∈ D) ∧
      (∀ ξ ∈ D, ‖ξ - w₀‖ < r₀ → -A * |(u * (ξ - w₀)).re| ^ (1 + α) < (u * (ξ - w₀)).im) := by
  have hfr_ne : (frontier D).Nonempty := hJ.frontier_nonempty
  have hfr_comp : IsCompact (frontier D) := hJ.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure
  obtain ⟨w₀, hw₀_fr, hw₀_min⟩ := hfr_comp.exists_infDist_eq_dist hfr_ne w
  have hw_w₀ : ‖w - w₀‖ = Metric.infDist w (frontier D) := by rw [← dist_eq_norm, hw₀_min]
  have hw_pos : 0 < ‖w - w₀‖ := by rw [hw_w₀]; exact infDist_frontier_pos_of_mem_bilip hJ hw
  have hh_pos : 0 < h := lt_of_lt_of_le hw_pos (by linarith)
  have hw_lt_r0 : ‖w - w₀‖ < r₀ := by linarith
  obtain ⟨u, hu_norm, hbdry_u, hWin_u, _, hDin_u⟩ := hwedge w₀ hw₀_fr
  have hu_ne : u ≠ 0 := norm_pos_iff.mp (by linarith)
  have halign : u * (w - w₀) = ((‖w - w₀‖ : ℝ) : ℂ) * Complex.I :=
    closest_frontier_point_eq_inward_normal hα0 hJ hw hw₀_fr
      (fun ξ hξ ↦ by
        rw [← dist_eq_norm, ← dist_eq_norm, ← hw₀_min]; exact Metric.infDist_le_dist_of_mem hξ)
      hu_norm hw_lt_r0 hA_pos hDin_u
  let w' : ℂ := w₀ + u⁻¹ * ((h : ℂ) * Complex.I)
  have hw_eq : w = w₀ + u⁻¹ * (((‖w - w₀‖ : ℝ) : ℂ) * Complex.I) := by
    rw [← halign, ← mul_assoc, inv_mul_cancel₀ hu_ne, one_mul, add_sub_cancel]
  have hseg : segment ℝ w w' ⊆ D := by
    intro ξ hξ
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hξ
    let y : ℝ := a * ‖w - w₀‖ + b * h
    have hy_pos : 0 < y := by nlinarith
    have hy_lt : y < r₀ := by nlinarith
    have hξ_eq : a • w + b • w' = w₀ + u⁻¹ * ((y : ℂ) * Complex.I) := by
      have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      simp only [Complex.real_smul, w', y]
      conv_lhs => rw [hw_eq]
      push_cast
      calc (a : ℂ) * (w₀ + u⁻¹ * (↑‖w - w₀‖ * Complex.I)) +
            (b : ℂ) * (w₀ + u⁻¹ * (↑h * Complex.I))
          = ((a : ℂ) + (b : ℂ)) * w₀ +
              u⁻¹ * (((a : ℂ) * ↑‖w - w₀‖ + (b : ℂ) * ↑h) * Complex.I) := by ring
        _ = w₀ + u⁻¹ * (((a : ℂ) * ↑‖w - w₀‖ + (b : ℂ) * ↑h) * Complex.I) := by rw [habC, one_mul]
    rw [hξ_eq]
    refine hWin_u ((y : ℂ) * Complex.I) ?_ ?_
    · rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hy_pos.le]
      exact hy_lt
    · simp only [mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
        mul_one, sub_zero, abs_zero, Real.zero_rpow (by linarith : (1 : ℝ) + α ≠ 0), mul_zero,
        mul_im, add_zero]
      exact hy_pos
  have hw'_D : w' ∈ D := hseg (right_mem_segment ℝ w w')
  have hw'_dist : ‖w' - w‖ ≤ h := by
    have heq : w' - w = u⁻¹ * (((h - ‖w - w₀‖ : ℝ) : ℂ) * Complex.I) := by
      dsimp [w']; conv_lhs => rw [hw_eq]
      push_cast; ring
    rw [heq, norm_mul, norm_inv, hu_norm, inv_one, one_mul, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith
  have hw'_inf : (7 / 8 : ℝ) * h ≤ Metric.infDist w' (frontier D) := by
    refine (Metric.le_infDist hfr_ne).mpr fun ξ hξ ↦ ?_
    rw [dist_eq_norm]
    by_cases hfar : 2 * h ≤ ‖ξ - w₀‖
    · have hw'_w₀ : ‖w' - w₀‖ = h := by
        dsimp [w']; rw [add_sub_cancel_left, norm_mul, norm_inv, hu_norm, inv_one, one_mul,
          norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hh_pos.le]
      have htri := norm_add_le (ξ - w') (w' - w₀)
      rw [sub_add_sub_cancel, norm_sub_rev ξ w'] at htri
      linarith
    · push Not at hfar
      have hξ_lt : ‖ξ - w₀‖ < r₀ := by linarith
      let η := u * (ξ - w₀)
      have hη_norm : ‖η‖ < 2 * h := by simpa [η, hu_norm] using hfar
      have hη_re : |η.re| ≤ 256 * s₁ := by linarith [Complex.abs_re_le_norm η]
      have hη_im : |η.im| ≤ (1 / 128) * |η.re| :=
        (hbdry_u ξ hξ hξ_lt).trans (hA_bound η.re hη_re)
      have hη_im_le : η.im ≤ (1 / 8) * h := by
        have := (le_abs_self η.im).trans hη_im
        linarith [Complex.abs_re_le_norm η]
      have huw : u * (w' - ξ) = ((h : ℂ) * Complex.I) - η := by
        dsimp [w', η]
        calc u * (w₀ + u⁻¹ * ((h : ℂ) * Complex.I) - ξ)
            = u * (u⁻¹ * ((h : ℂ) * Complex.I)) - u * (ξ - w₀) := by ring
          _ = (u * u⁻¹) * ((h : ℂ) * Complex.I) - u * (ξ - w₀) := by rw [mul_assoc]
          _ = (h : ℂ) * Complex.I - u * (ξ - w₀) := by rw [mul_inv_cancel₀ hu_ne, one_mul]
      have him : (u * (w' - ξ)).im = h - η.im := by rw [huw]; simp
      have hnorm : ‖w' - ξ‖ = ‖u * (w' - ξ)‖ := by rw [norm_mul, hu_norm, one_mul]
      have hle_im : (u * (w' - ξ)).im ≤ ‖u * (w' - ξ)‖ :=
        (le_abs_self _).trans (Complex.abs_im_le_norm _)
      linarith
  exact ⟨w', hw'_D, w₀, hw₀_fr, u, hu_norm, rfl, hw_w₀, hseg, hw'_dist, hw'_inf, hWin_u, hDin_u⟩

/-- Helper: two nearby boundary points on a `C^{1,α}` Jordan curve have inward normals within
distance `< 1/2`. -/
private lemma normal_diff_lt_half {α : ℝ} {D : Set ℂ} (hα0 : 0 < α)
    {r₀ A s₁ d : ℝ} (hd_pos : 0 < d) (hd_lt : d < s₁) (hs₁_r0 : 256 * s₁ ≤ r₀)
    (hA_bound : ∀ x : ℝ, |x| ≤ 256 * s₁ → A * |x| ^ (1 + α) ≤ (1 / 128) * |x|)
    {w₁₀ w₂₀ u₁ u₂ : ℂ} (hu₁_norm : ‖u₁‖ = 1) (hu₂_norm : ‖u₂‖ = 1)
    (hw10_20 : ‖w₁₀ - w₂₀‖ ≤ 4 * d)
    (hWin₁ : ∀ ζ : ℂ, ‖ζ‖ < r₀ → A * |ζ.re| ^ (1 + α) < ζ.im → w₁₀ + u₁⁻¹ * ζ ∈ D)
    (hDin₂ : ∀ ξ ∈ D, ‖ξ - w₂₀‖ < r₀ → -A * |(u₂ * (ξ - w₂₀)).re| ^ (1 + α) < (u₂ * (ξ - w₂₀)).im) :
    ‖u₁⁻¹ - u₂⁻¹‖ < 1 / 2 := by
  have hu₂_ne : u₂ ≠ 0 := norm_pos_iff.mp (by linarith)
  let L : ℝ := 64 * d
  have hL_pos : 0 < L := by dsimp [L]; positivity
  let z : ℂ := u₂ * u₁⁻¹
  have hz_norm : ‖z‖ = 1 := by simp [z, hu₁_norm, hu₂_norm]
  have hz_sq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply, hz_norm, one_pow] at this
    nlinarith
  have hz_re_le1 : z.re ≤ 1 := by
    have := (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
    rwa [hz_norm] at this
  have htest : ∀ ζ : ℂ, ‖ζ‖ ≤ 2 * L → A * |ζ.re| ^ (1 + α) < ζ.im →
      -(1 / 4 : ℝ) * L < (z * ζ).im := by
    intro ζ hζ_norm hζ_im
    have hζ_r0 : ‖ζ‖ < r₀ := by dsimp [L] at hζ_norm ⊢; linarith
    have hp_D : w₁₀ + u₁⁻¹ * ζ ∈ D := hWin₁ ζ hζ_r0 hζ_im
    have hp_dist : ‖(w₁₀ + u₁⁻¹ * ζ) - w₂₀‖ ≤ 2 * L + 4 * d := by
      have h1 := norm_add_le (w₁₀ - w₂₀) (u₁⁻¹ * ζ)
      rw [show w₁₀ - w₂₀ + u₁⁻¹ * ζ = w₁₀ + u₁⁻¹ * ζ - w₂₀ by ring, norm_mul, norm_inv,
        hu₁_norm, inv_one, one_mul] at h1
      linarith
    have hp_r0 : ‖(w₁₀ + u₁⁻¹ * ζ) - w₂₀‖ < r₀ := by dsimp [L] at hp_dist ⊢; linarith
    have hdin := hDin₂ (w₁₀ + u₁⁻¹ * ζ) hp_D hp_r0
    have hu2_eq : u₂ * ((w₁₀ + u₁⁻¹ * ζ) - w₂₀) = z * ζ + u₂ * (w₁₀ - w₂₀) := by
      dsimp [z]; ring
    set q : ℂ := z * ζ + u₂ * (w₁₀ - w₂₀)
    have hq_norm : ‖q‖ ≤ 2 * L + 4 * d := by
      rw [← hu2_eq, norm_mul, hu₂_norm, one_mul]; exact hp_dist
    have hq_re : |q.re| ≤ 256 * s₁ := by
      have := (Complex.abs_re_le_norm q).trans hq_norm
      dsimp [L] at this; linarith
    have hA_le : A * |q.re| ^ (1 + α) ≤ (1 / 128) * (3 * L) := by
      have h1 := hA_bound q.re hq_re
      have h2 := (Complex.abs_re_le_norm q).trans hq_norm
      have h3 : 2 * L + 4 * d ≤ 3 * L := by dsimp [L]; linarith
      linarith
    have him_shift : (u₂ * (w₁₀ - w₂₀)).im ≤ 4 * d := by
      have h1 := (le_abs_self _).trans (Complex.abs_im_le_norm (u₂ * (w₁₀ - w₂₀)))
      rw [norm_mul, hu₂_norm, one_mul] at h1; linarith
    have hdin_q : -A * |q.re| ^ (1 + α) < (z * ζ).im + (u₂ * (w₁₀ - w₂₀)).im := by
      rw [hu2_eq] at hdin
      simpa [q] using hdin
    have h4d : 4 * d = (1 / 16) * L := by dsimp [L]; ring
    linarith
  have hz_re_ge : -(1 / 4 : ℝ) < z.re := by
    have h := htest ((L : ℂ) * Complex.I)
      (by rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_of_nonneg hL_pos.le]; linarith)
      (by simp only [mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
            Complex.I_im, mul_one, sub_zero, abs_zero,
            Real.zero_rpow (by linarith : (1 : ℝ) + α ≠ 0), mul_zero, mul_im, add_zero]
          exact hL_pos)
    have him : (z * ((L : ℂ) * Complex.I)).im = z.re * L := by simp
    rw [him] at h; nlinarith
  have hA_L : A * |L| ^ (1 + α) < (1 / 16) * L := by
    have h1 := hA_bound L (by rw [abs_of_pos hL_pos]; dsimp [L]; linarith)
    rw [abs_of_pos hL_pos] at h1 ⊢; linarith
  have hz_im_upper : z.im < 5 / 16 := by
    let ζ : ℂ := ((-L : ℝ) : ℂ) + ((L / 16 : ℝ) : ℂ) * Complex.I
    have hζ_norm : ‖ζ‖ ≤ 2 * L := by
      have h1 := norm_add_le ((-L : ℝ) : ℂ) (((L / 16 : ℝ) : ℂ) * Complex.I)
      have h1a : ‖((-L : ℝ) : ℂ)‖ = L := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hL_pos]
      have h1b : ‖((L / 16 : ℝ) : ℂ) * Complex.I‖ = L / 16 := by
        rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_of_nonneg (by positivity)]
      rw [h1a, h1b] at h1; exact h1.trans (by linarith)
    have hζ_im : A * |ζ.re| ^ (1 + α) < ζ.im := by
      have hre : ζ.re = -L := by simp [ζ]
      have him : ζ.im = L / 16 := by simp [ζ]
      rw [hre, abs_neg, him]; linarith
    have h := htest ζ hζ_norm hζ_im
    have him : (z * ζ).im = z.re * (L / 16) - z.im * L := by simp [ζ]; ring
    rw [him] at h; nlinarith
  have hz_im_lower : -(5 / 16 : ℝ) < z.im := by
    let ζ : ℂ := (L : ℂ) + ((L / 16 : ℝ) : ℂ) * Complex.I
    have hζ_norm : ‖ζ‖ ≤ 2 * L := by
      have h1 := norm_add_le (L : ℂ) (((L / 16 : ℝ) : ℂ) * Complex.I)
      have h1a : ‖(L : ℂ)‖ = L := by rw [Complex.norm_real, Real.norm_of_nonneg hL_pos.le]
      have h1b : ‖((L / 16 : ℝ) : ℂ) * Complex.I‖ = L / 16 := by
        rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_of_nonneg (by positivity)]
      rw [h1a, h1b] at h1; exact h1.trans (by linarith)
    have hζ_im : A * |ζ.re| ^ (1 + α) < ζ.im := by
      have hre : ζ.re = L := by simp [ζ]
      have him : ζ.im = L / 16 := by simp [ζ]
      rw [hre, him]; linarith
    have h := htest ζ hζ_norm hζ_im
    have him : (z * ζ).im = z.re * (L / 16) + z.im * L := by simp [ζ]
    rw [him] at h; nlinarith
  have hz_re_gt : (7 / 8 : ℝ) < z.re := by
    have hz_re_sq : (7 / 8 : ℝ) ^ 2 < z.re ^ 2 := by nlinarith
    nlinarith
  have h1 : ‖u₁⁻¹ - u₂⁻¹‖ = ‖z - 1‖ := by
    calc ‖u₁⁻¹ - u₂⁻¹‖ = ‖u₂ * (u₁⁻¹ - u₂⁻¹)‖ := by rw [norm_mul, hu₂_norm, one_mul]
      _ = ‖z - 1‖ := by congr 1; dsimp [z]; rw [mul_sub, mul_inv_cancel₀ hu₂_ne]
  rw [h1]
  have hnsq : ‖z - 1‖ ^ 2 = (z.re - 1) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hlt_sq : ‖z - 1‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith
  nlinarith [norm_nonneg (z - 1)]

/-- Every `C^{1,α}` Jordan domain (`0 < α`) is quasiconvex with respect to polygonal paths inside
`D`: there exists `K > 0` such that any `w₁, w₂ ∈ D` can be joined by a polygonal chain in `D` of
total Euclidean length at most `K * ‖w₁ - w₂‖`. -/
private lemma exists_quasiconvex_path_in_isCkHolderJordanDomain {α : ℝ} {D : Set ℂ}
    (hα0 : 0 < α) (hD : IsCkHolderJordanDomain 1 α D) :
    ∃ K > 0, ∀ w₁ ∈ D, ∀ w₂ ∈ D,
      ∃ (n : ℕ) (pts : Fin (n + 1) → ℂ),
        pts 0 = w₁ ∧ pts (Fin.last n) = w₂ ∧
        (∀ i : Fin n, segment ℝ (pts i.castSucc) (pts i.succ) ⊆ D) ∧
        (∑ i : Fin n, ‖pts i.succ - pts i.castSucc‖) ≤ K * ‖w₁ - w₂‖ := by
  have hJ := hD.isJordanDomain
  obtain ⟨r₀, hr₀_pos, A, hA_pos, hwedge⟩ := exists_local_wedge_of_isCkHolderJordanDomain hα0 hD
  let s₁ : ℝ := min (r₀ / 256) ((1 / (128 * A)) ^ (1 / α) / 256)
  have hs₁_pos : 0 < s₁ :=
    lt_min (by positivity) (div_pos (Real.rpow_pos_of_pos (by positivity) _) (by norm_num))
  have hs₁_r0 : 256 * s₁ ≤ r₀ := by
    linarith [min_le_left (r₀ / 256) ((1 / (128 * A)) ^ (1 / α) / 256)]
  have hA_256s1 : A * (256 * s₁) ^ α ≤ 1 / 128 := by
    have hle : 256 * s₁ ≤ (1 / (128 * A)) ^ (1 / α) := by
      linarith [min_le_right (r₀ / 256) ((1 / (128 * A)) ^ (1 / α) / 256)]
    have h1 : (256 * s₁) ^ α ≤ 1 / (128 * A) := by
      calc (256 * s₁) ^ α ≤ ((1 / (128 * A)) ^ (1 / α)) ^ α :=
            Real.rpow_le_rpow (by positivity) hle hα0.le
        _ = 1 / (128 * A) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one]
    calc A * (256 * s₁) ^ α ≤ A * (1 / (128 * A)) := mul_le_mul_of_nonneg_left h1 hA_pos.le
      _ = 1 / 128 := by field_simp [hA_pos.ne']
  have hA_bound : ∀ x : ℝ, |x| ≤ 256 * s₁ → A * |x| ^ (1 + α) ≤ (1 / 128) * |x| := fun x hx ↦ by
    rw [show (1 : ℝ) + α = α + 1 by ring, Real.rpow_add_one' (abs_nonneg x) (by linarith),
      ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg x)
    calc A * |x| ^ α ≤ A * (256 * s₁) ^ α :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg x) hx hα0.le) hA_pos.le
      _ ≤ 1 / 128 := hA_256s1
  have hlocal : ∀ w₁ ∈ D, ∀ w₂ ∈ D, ‖w₁ - w₂‖ < s₁ →
      ∃ (n : ℕ) (pts : Fin (n + 1) → ℂ),
        pts 0 = w₁ ∧ pts (Fin.last n) = w₂ ∧
        (∀ i : Fin n, segment ℝ (pts i.castSucc) (pts i.succ) ⊆ D) ∧
        (∑ i : Fin n, ‖pts i.succ - pts i.castSucc‖) ≤ 48 * ‖w₁ - w₂‖ := by
    intro w₁ hw₁ w₂ hw₂ hdist
    let d : ℝ := ‖w₁ - w₂‖
    by_cases hfar : d < Metric.infDist w₁ (frontier D)
    · refine ⟨1, ![w₁, w₂], rfl, rfl, fun i ↦ ?_, ?_⟩
      · fin_cases i
        exact segment_subset_domain_of_norm_lt_infDist hJ hw₁ hfar
      · simp only [Fin.sum_univ_one, Fin.succ_zero_eq_one, Fin.castSucc_zero,
          Matrix.cons_val_one, Matrix.cons_val_zero, norm_sub_rev]
        have : 0 ≤ ‖w₁ - w₂‖ := norm_nonneg _
        linarith
    · push Not at hfar
      rcases eq_or_lt_of_le (norm_nonneg (w₁ - w₂)) with hd0 | hd_pos
      · have heq : w₁ = w₂ := sub_eq_zero.mp (norm_eq_zero.mp hd0.symm)
        refine ⟨0, ![w₁], rfl, heq, fun i ↦ Fin.elim0 i, by simp⟩
      · have hinf₂ : Metric.infDist w₂ (frontier D) ≤ 2 * d := by
          have := Metric.infDist_le_infDist_add_dist (x := w₂) (y := w₁) (s := frontier D)
          rw [dist_eq_norm, norm_sub_rev w₂ w₁] at this; linarith
        let h : ℝ := 16 * d
        have hh_lt : h < 32 * s₁ := by dsimp [h, d]; linarith
        obtain ⟨w₁', hw₁'_D, w₁₀, _, u₁, hu₁_norm, hw₁'_eq, hw₁_w₁₀, hseg₁, hw₁'_dist,
          hw₁'_inf, hWin₁, _⟩ := push_inward_normal hα0 hJ hA_pos hs₁_r0 hA_bound hwedge hw₁
            (by dsimp [h, d]; linarith) hh_lt
        obtain ⟨w₂', _, w₂₀, _, u₂, hu₂_norm, hw₂'_eq, hw₂_w₂₀, hseg₂, hw₂'_dist,
          _, _, hDin₂⟩ := push_inward_normal hα0 hJ hA_pos hs₁_r0 hA_bound hwedge hw₂
            (by dsimp [h, d]; linarith) hh_lt
        have hw10_20 : ‖w₁₀ - w₂₀‖ ≤ 4 * d := by
          have h1 : ‖w₁ - w₁₀‖ ≤ d := by linarith
          have h2 : ‖w₂ - w₂₀‖ ≤ 2 * d := by linarith
          have htri := norm_add_le (w₁₀ - w₁) ((w₁ - w₂) + (w₂ - w₂₀))
          have htri2 := norm_add_le (w₁ - w₂) (w₂ - w₂₀)
          rw [show w₁₀ - w₁ + (w₁ - w₂ + (w₂ - w₂₀)) = w₁₀ - w₂₀ by ring,
            norm_sub_rev w₁₀ w₁] at htri
          linarith
        have hu_diff : ‖u₁⁻¹ - u₂⁻¹‖ < 1 / 2 :=
          normal_diff_lt_half hα0 hd_pos hdist hs₁_r0 hA_bound hu₁_norm hu₂_norm hw10_20 hWin₁ hDin₂
        have hw12'_lt : ‖w₁' - w₂'‖ < 12 * d := by
          have heq : w₁' - w₂' = (w₁₀ - w₂₀) + (u₁⁻¹ - u₂⁻¹) * ((h : ℂ) * Complex.I) := by
            rw [hw₁'_eq, hw₂'_eq]; ring
          rw [heq]
          have htri := norm_add_le (w₁₀ - w₂₀) ((u₁⁻¹ - u₂⁻¹) * ((h : ℂ) * Complex.I))
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_of_nonneg (by dsimp [h]; positivity)] at htri
          have : ‖u₁⁻¹ - u₂⁻¹‖ * h < (1 / 2) * h :=
            mul_lt_mul_of_pos_right hu_diff (by dsimp [h]; positivity)
          dsimp [h] at this ⊢; linarith
        have hw12'_dist : ‖w₁' - w₂'‖ < Metric.infDist w₁' (frontier D) := by
          have h2 : 14 * d ≤ Metric.infDist w₁' (frontier D) := by dsimp [h] at hw₁'_inf; linarith
          linarith
        have hseg12 : segment ℝ w₁' w₂' ⊆ D :=
          segment_subset_domain_of_norm_lt_infDist hJ hw₁'_D hw12'_dist
        have hseg2_rev : segment ℝ w₂' w₂ ⊆ D := by rw [segment_symm]; exact hseg₂
        refine ⟨3, ![w₁, w₁', w₂', w₂], rfl, rfl, fun i ↦ ?_, ?_⟩
        · fin_cases i
          · exact hseg₁
          · exact hseg12
          · exact hseg2_rev
        · have hsum : ∑ i : Fin 3, ‖(![w₁, w₁', w₂', w₂] : Fin 4 → ℂ) i.succ -
              (![w₁, w₁', w₂', w₂] : Fin 4 → ℂ) i.castSucc‖ =
              ‖w₁' - w₁‖ + ‖w₂' - w₁'‖ + ‖w₂ - w₂'‖ := by
            simp [Fin.sum_univ_three]
          rw [hsum, norm_sub_rev w₂' w₁', norm_sub_rev w₂ w₂']
          dsimp [h, d] at hw₁'_dist hw₂'_dist hw12'_lt ⊢
          linarith
  have hcl_cov : closure D ⊆ ⋃ w ∈ D, ball w (s₁ / 2) := fun z hz ↦ by
    obtain ⟨w, hwD, hdw⟩ := Metric.mem_closure_iff.mp hz (s₁ / 2) (by positivity)
    exact mem_iUnion₂.mpr ⟨w, hwD, mem_ball.mpr hdw⟩
  obtain ⟨S, hSD, hSfin, hScov⟩ :=
    hJ.isCompact_closure.elim_finite_subcover_image (fun _ _ ↦ isOpen_ball) hcl_cov
  let Sfin : Finset ℂ := hSfin.toFinset
  have hSfin_sub : ∀ x ∈ Sfin, x ∈ D := fun x hx ↦ hSD (hSfin.mem_toFinset.mp hx)
  have hpoly_conn : ∀ x ∈ D, ∀ y ∈ D,
      ∃ (n : ℕ) (pts : Fin (n + 1) → ℂ),
        pts 0 = x ∧ pts (Fin.last n) = y ∧
        (∀ i : Fin n, segment ℝ (pts i.castSucc) (pts i.succ) ⊆ D) := by
    intro x hx
    let U : Set ℂ := {y ∈ D | ∃ (n : ℕ) (pts : Fin (n + 1) → ℂ),
      pts 0 = x ∧ pts (Fin.last n) = y ∧
      (∀ i : Fin n, segment ℝ (pts i.castSucc) (pts i.succ) ⊆ D)}
    have hU_open : IsOpen U := by
      rw [Metric.isOpen_iff]
      intro y hy
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hJ.isOpen y hy.1
      refine ⟨r, hr, fun z hz ↦ ⟨hball hz, ?_⟩⟩
      obtain ⟨n, pts, h0, hlast, hsegs⟩ := hy.2
      let pts' : Fin (n + 2) → ℂ := fun k ↦ if hk : k.val ≤ n then pts ⟨k.val, by omega⟩ else z
      refine ⟨n + 1, pts', ?_, ?_, fun i ↦ ?_⟩
      · simp [pts', h0]
      · simp [pts']
      · by_cases hi : i.val < n
        · have h1 : pts' i.castSucc = pts ⟨i.val, by omega⟩ := by
            dsimp [pts']; exact dite_eq_left (by omega)
          have h2 : pts' i.succ = pts ⟨i.val + 1, by omega⟩ := by
            dsimp [pts']; exact dite_eq_left (by omega)
          rw [h1, h2]
          exact hsegs ⟨i.val, hi⟩
        · have hieq : i.val = n := by omega
          have h1 : pts' i.castSucc = y := by
            dsimp [pts']; rw [ite_eq_left (by omega)]; convert hlast using 2; ext; exact hieq
          have h2 : pts' i.succ = z := by
            dsimp [pts']; exact dite_eq_right (by omega)
          rw [h1, h2]
          exact ((convex_ball y r).segment_subset (mem_ball_self hr) hz).trans hball
    have hUc_open : IsOpen (D \ U) := by
      rw [Metric.isOpen_iff]
      intro y hy
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hJ.isOpen y hy.1
      refine ⟨r, hr, fun z hz ↦ ⟨hball hz, fun hzU ↦ hy.2 ⟨hy.1, ?_⟩⟩⟩
      obtain ⟨n, pts, h0, hlast, hsegs⟩ := hzU.2
      let pts' : Fin (n + 2) → ℂ := fun k ↦ if hk : k.val ≤ n then pts ⟨k.val, by omega⟩ else y
      refine ⟨n + 1, pts', ?_, ?_, fun i ↦ ?_⟩
      · simp [pts', h0]
      · simp [pts']
      · by_cases hi : i.val < n
        · have h1 : pts' i.castSucc = pts ⟨i.val, by omega⟩ := by
            dsimp [pts']; exact dite_eq_left (by omega)
          have h2 : pts' i.succ = pts ⟨i.val + 1, by omega⟩ := by
            dsimp [pts']; exact dite_eq_left (by omega)
          rw [h1, h2]
          exact hsegs ⟨i.val, hi⟩
        · have hieq : i.val = n := by omega
          have h1 : pts' i.castSucc = z := by
            dsimp [pts']; rw [ite_eq_left (by omega)]; convert hlast using 2; ext; exact hieq
          have h2 : pts' i.succ = y := by
            dsimp [pts']; exact dite_eq_right (by omega)
          rw [h1, h2]
          exact ((convex_ball y r).segment_subset hz (mem_ball_self hr)).trans hball
    have hD_sub : D ⊆ U :=
      hJ.isConnected.isPreconnected.subset_left_of_subset_union hU_open hUc_open
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1)
        (fun z hz ↦ by by_cases h : z ∈ U <;> [exact Or.inl h; exact Or.inr ⟨hz, h⟩])
        ⟨x, hx, ⟨hx, 0, ![x], rfl, rfl, fun i ↦ Fin.elim0 i⟩⟩
    exact fun y hy ↦ (hD_sub hy).2
  have hpair_len : ∀ p ∈ Sfin ×ˢ Sfin, ∃ L : ℝ, 0 ≤ L ∧
      ∃ (n : ℕ) (pts : Fin (n + 1) → ℂ),
        pts 0 = p.1 ∧ pts (Fin.last n) = p.2 ∧
        (∀ i : Fin n, segment ℝ (pts i.castSucc) (pts i.succ) ⊆ D) ∧
        (∑ i : Fin n, ‖pts i.succ - pts i.castSucc‖) ≤ L := fun p hp ↦ by
    obtain ⟨n, pts, h0, hlast, hsegs⟩ := hpoly_conn p.1
      (hSfin_sub p.1 (Finset.mem_product.mp hp).1) p.2
      (hSfin_sub p.2 (Finset.mem_product.mp hp).2)
    exact ⟨∑ i : Fin n, ‖pts i.succ - pts i.castSucc‖,
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, n, pts, h0, hlast, hsegs, le_rfl⟩
  choose L_pair hL_nonneg hL_path using hpair_len
  let L_max : ℝ := ∑ p ∈ (Sfin ×ˢ Sfin).attach, L_pair p.val p.property
  let K : ℝ := max 48 ((L_max + 48 * s₁) / s₁)
  have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨K, hK_pos, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  by_cases hclose : ‖w₁ - w₂‖ < s₁
  · obtain ⟨n, pts, h0, hlast, hsegs, hlen⟩ := hlocal w₁ hw₁ w₂ hw₂ hclose
    exact ⟨n, pts, h0, hlast, hsegs,
      hlen.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  · push Not at hclose
    have h1 := hScov (subset_closure hw₁)
    have h2 := hScov (subset_closure hw₂)
    obtain ⟨p₁, hp₁S, hp₁_ball⟩ := mem_iUnion₂.mp h1
    obtain ⟨p₂, hp₂S, hp₂_ball⟩ := mem_iUnion₂.mp h2
    have hp₁_fin : p₁ ∈ Sfin := hSfin.mem_toFinset.mpr hp₁S
    have hp₂_fin : p₂ ∈ Sfin := hSfin.mem_toFinset.mpr hp₂S
    have hw₁_p₁ : ‖w₁ - p₁‖ < s₁ := by
      rw [mem_ball, dist_eq_norm] at hp₁_ball; linarith
    have hp₂_w₂ : ‖p₂ - w₂‖ < s₁ := by
      rw [mem_ball, dist_eq_norm, norm_sub_rev] at hp₂_ball; linarith
    obtain ⟨n₁, pts₁, h10, h1l, hs1, hl1⟩ := hlocal w₁ hw₁ p₁ (hSD hp₁S) hw₁_p₁
    obtain ⟨n₂, pts₂, h20, h2l, hs2, hl2⟩ :=
      hL_path (p₁, p₂) (Finset.mem_product.mpr ⟨hp₁_fin, hp₂_fin⟩)
    dsimp only at h20 h2l
    obtain ⟨n₃, pts₃, h30, h3l, hs3, hl3⟩ := hlocal p₂ (hSD hp₂S) w₂ hw₂ hp₂_w₂
    have hL_le_max : L_pair (p₁, p₂) (Finset.mem_product.mpr ⟨hp₁_fin, hp₂_fin⟩) ≤ L_max :=
      Finset.single_le_sum (f := fun p : {x // x ∈ Sfin ×ˢ Sfin} ↦ L_pair p.val p.property)
        (fun p _ ↦ hL_nonneg p.val p.property)
        (Finset.mem_attach _ ⟨(p₁, p₂), Finset.mem_product.mpr ⟨hp₁_fin, hp₂_fin⟩⟩)
    let N : ℕ := n₁ + n₂ + n₃
    let pts : Fin (N + 1) → ℂ := fun k ↦
      if h1 : k.val ≤ n₁ then pts₁ ⟨k.val, by omega⟩
      else if h2 : k.val ≤ n₁ + n₂ then pts₂ ⟨k.val - n₁, by omega⟩
      else pts₃ ⟨k.val - n₁ - n₂, by omega⟩
    have hpts_0 : pts 0 = w₁ := by dsimp [pts]; simp [h10]
    have hpts_last : pts (Fin.last N) = w₂ := by
      dsimp [pts, N]
      by_cases hn3 : n₃ = 0
      · subst hn3
        have hp₂_eq : p₂ = w₂ := by rw [← h30, ← h3l]; congr 1
        by_cases hn2 : n₂ = 0
        · subst hn2
          have hp₁_eq : p₁ = p₂ := by rw [← h20, ← h2l]; congr 1
          rw [dite_eq_left (by omega)]
          convert h1l.trans (hp₁_eq.trans hp₂_eq) using 2; ext; simp
        · rw [dite_eq_right (by omega), dite_eq_left (by omega)]
          convert h2l.trans hp₂_eq using 2; ext; dsimp; omega
      · rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        convert h3l using 2; ext; dsimp; omega
    have hseg_all : ∀ i : Fin N, segment ℝ (pts i.castSucc) (pts i.succ) ⊆ D := fun i ↦ by
      by_cases hi1 : i.val < n₁
      · have ha : pts i.castSucc = pts₁ ⟨i.val, by omega⟩ := by
          dsimp [pts]; exact dite_eq_left (by omega)
        have hb : pts i.succ = pts₁ ⟨i.val + 1, by omega⟩ := by
          dsimp [pts]; exact dite_eq_left (by omega)
        rw [ha, hb]; exact hs1 ⟨i.val, hi1⟩
      · by_cases hi2 : i.val < n₁ + n₂
        · have ha : pts i.castSucc = pts₂ ⟨i.val - n₁, by omega⟩ := by
            dsimp [pts]
            by_cases heq : i.val = n₁
            · rw [dite_eq_left (by omega)]
              have h1e : pts₁ ⟨i.val, by omega⟩ = p₁ := by convert h1l using 2; ext; exact heq
              have h2e : pts₂ ⟨i.val - n₁, by omega⟩ = p₁ := by
                convert h20 using 2; ext; dsimp; omega
              rw [h1e, h2e]
            · rw [dite_eq_right (by omega), dite_eq_left (by omega)]
          have hb : pts i.succ = pts₂ ⟨i.val - n₁ + 1, by omega⟩ := by
            dsimp [pts]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
            congr 1; ext; dsimp; omega
          rw [ha, hb]; exact hs2 ⟨i.val - n₁, by omega⟩
        · have ha : pts i.castSucc = pts₃ ⟨i.val - n₁ - n₂, by omega⟩ := by
            dsimp [pts]
            by_cases heq1 : i.val = n₁
            · have hn20 : n₂ = 0 := by omega
              rw [dite_eq_left (by omega)]
              have h1e : pts₁ ⟨i.val, by omega⟩ = p₁ := by convert h1l using 2; ext; exact heq1
              have hp12 : p₁ = p₂ := by
                rw [← h20, ← h2l]; congr 1; ext; simp [hn20]
              have h3e : pts₃ ⟨i.val - n₁ - n₂, by omega⟩ = p₂ := by
                convert h30 using 2; ext; dsimp; omega
              rw [h1e, hp12, h3e]
            · by_cases heq2 : i.val = n₁ + n₂
              · rw [dite_eq_right (by omega), dite_eq_left (by omega)]
                have h2e : pts₂ ⟨i.val - n₁, by omega⟩ = p₂ := by
                  convert h2l using 2; ext; dsimp; omega
                have h3e : pts₃ ⟨i.val - n₁ - n₂, by omega⟩ = p₂ := by
                  convert h30 using 2; ext; dsimp; omega
                rw [h2e, h3e]
              · rw [dite_eq_right (by omega), dite_eq_right (by omega)]
          have hb : pts i.succ = pts₃ ⟨i.val - n₁ - n₂ + 1, by omega⟩ := by
            dsimp [pts]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
            congr 1; ext; dsimp; omega
          rw [ha, hb]; exact hs3 ⟨i.val - n₁ - n₂, by omega⟩
    have hlen_all : (∑ i : Fin N, ‖pts i.succ - pts i.castSucc‖) ≤
        (∑ i : Fin n₁, ‖pts₁ i.succ - pts₁ i.castSucc‖) +
        (∑ i : Fin n₂, ‖pts₂ i.succ - pts₂ i.castSucc‖) +
        (∑ i : Fin n₃, ‖pts₃ i.succ - pts₃ i.castSucc‖) := by
      have hsplit : ∀ (a b : ℕ) (g : Fin (a + b) → ℝ),
          ∑ i : Fin (a + b), g i =
            (∑ i : Fin a, g ⟨i.val, by omega⟩) + ∑ j : Fin b, g ⟨a + j.val, by omega⟩ :=
        fun a b g ↦ Fin.sum_univ_add g
      rw [hsplit (n₁ + n₂) n₃, hsplit n₁ n₂]
      gcongr with i _ j _ j _
      · refine le_of_eq ?_
        have ha : pts ⟨i.val, by omega⟩ = pts₁ i.castSucc := by
          dsimp [pts]; exact dite_eq_left (by omega)
        have hb : pts ⟨i.val + 1, by omega⟩ = pts₁ i.succ := by
          dsimp [pts]; exact dite_eq_left (by omega)
        change ‖pts ⟨i.val + 1, _⟩ - pts ⟨i.val, _⟩‖ = _; rw [ha, hb]
      · refine le_of_eq ?_
        have ha : pts ⟨n₁ + j.val, by omega⟩ = pts₂ j.castSucc := by
          dsimp [pts]
          by_cases hj : j.val = 0
          · rw [dite_eq_left (by omega)]
            have h1e : pts₁ ⟨n₁ + j.val, by omega⟩ = p₁ := by convert h1l using 2; ext; dsimp; omega
            have h2e : pts₂ j.castSucc = p₁ := by convert h20 using 2; ext; exact hj
            rw [h1e, h2e]
          · rw [dite_eq_right (by omega), dite_eq_left (by omega)]; congr 1; ext; dsimp; omega
        have hb : pts ⟨n₁ + j.val + 1, by omega⟩ = pts₂ j.succ := by
          dsimp [pts]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
          congr 1; ext; dsimp; omega
        change ‖pts ⟨n₁ + j.val + 1, _⟩ - pts ⟨n₁ + j.val, _⟩‖ = _; rw [ha, hb]
      · refine le_of_eq ?_
        have ha : pts ⟨n₁ + n₂ + j.val, by omega⟩ = pts₃ j.castSucc := by
          dsimp [pts]
          by_cases hj : j.val = 0
          · by_cases hn2 : n₂ = 0
            · rw [dite_eq_left (by omega)]
              have h1e : pts₁ ⟨n₁ + n₂ + j.val, by omega⟩ = p₁ := by
                convert h1l using 2; ext; dsimp; omega
              have hp12 : p₁ = p₂ := by rw [← h20, ← h2l]; congr 1; ext; simp [hn2]
              have h3e : pts₃ j.castSucc = p₂ := by convert h30 using 2; ext; exact hj
              rw [h1e, hp12, h3e]
            · rw [dite_eq_right (by omega), dite_eq_left (by omega)]
              have h2e : pts₂ ⟨n₁ + n₂ + j.val - n₁, by omega⟩ = p₂ := by
                convert h2l using 2; ext; dsimp; omega
              have h3e : pts₃ j.castSucc = p₂ := by convert h30 using 2; ext; exact hj
              rw [h2e, h3e]
          · rw [dite_eq_right (by omega), dite_eq_right (by omega)]; congr 1; ext; dsimp; omega
        have hb : pts ⟨n₁ + n₂ + j.val + 1, by omega⟩ = pts₃ j.succ := by
          dsimp [pts]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
          congr 1; ext; dsimp; omega
        change ‖pts ⟨n₁ + n₂ + j.val + 1, _⟩ - pts ⟨n₁ + n₂ + j.val, _⟩‖ = _; rw [ha, hb]
    refine ⟨N, pts, hpts_0, hpts_last, hseg_all, ?_⟩
    have hK_ge : (L_max + 48 * s₁) / s₁ ≤ K := le_max_right _ _
    have hK_mul : L_max + 48 * s₁ ≤ K * s₁ := (div_le_iff₀ hs₁_pos).mp hK_ge
    have hw₁p₁_half : ‖w₁ - p₁‖ < s₁ / 2 := by
      rw [mem_ball, dist_eq_norm] at hp₁_ball; exact hp₁_ball
    have hp₂w₂_half : ‖p₂ - w₂‖ < s₁ / 2 := by
      rw [mem_ball, dist_eq_norm, norm_sub_rev] at hp₂_ball; exact hp₂_ball
    calc ∑ i : Fin N, ‖pts i.succ - pts i.castSucc‖
        ≤ 48 * ‖w₁ - p₁‖ + L_max + 48 * ‖p₂ - w₂‖ := by linarith
      _ ≤ L_max + 48 * s₁ := by linarith
      _ ≤ K * s₁ := hK_mul
      _ ≤ K * ‖w₁ - w₂‖ := mul_le_mul_of_nonneg_left hclose hK_pos.le

/-- **Global bi-Lipschitz conformal equivalence on `C^{1,α}` Jordan domains.**
If `D ⊆ ℂ` is a `C^{1,α}` Jordan domain (`0 < α ≤ 1`) and `f : closedBall 0 1 → closure D` is a
Carathéodory-extended Riemann map, then `f` is bi-Lipschitz on `Metric.closedBall 0 1`: there exist
constants `0 < c' ≤ C` such that `c' * ‖z₁ - z₂‖ ≤ ‖f z₁ - f z₂‖ ≤ C * ‖z₁ - z₂‖` for all
`z₁, z₂ ∈ closedBall 0 1`. -/
theorem exists_bilipschitz_of_isCkHolderJordanDomain {α : ℝ} {D : Set ℂ} {f : ℂ → ℂ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : IsCkHolderJordanDomain 1 α D)
    (hfc : ContinuousOn f (closedBall (0 : ℂ) 1)) (hfd : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfbij : BijOn f (ball (0 : ℂ) 1) D) (hf_inj : InjOn f (closedBall (0 : ℂ) 1)) :
    ∃ c > 0, ∃ C > 0, ∀ z₁ ∈ closedBall (0 : ℂ) 1, ∀ z₂ ∈ closedBall (0 : ℂ) 1,
      c * ‖z₁ - z₂‖ ≤ ‖f z₁ - f z₂‖ ∧ ‖f z₁ - f z₂‖ ≤ C * ‖z₁ - z₂‖ := by
  have hJ := hD.isJordanDomain
  obtain ⟨c, hc_pos, C, hC_pos, hdbnd⟩ :=
    exists_deriv_bounds_of_isCkHolderJordanDomain hα0 hα1 hD hfc hfd hfbij hf_inj
  obtain ⟨K, hK_pos, hqc⟩ := exists_quasiconvex_path_in_isCkHolderJordanDomain hα0 hD
  have hcl_ball : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have hbij_cl : BijOn f (closedBall (0 : ℂ) 1) (closure D) := by
    have := TauCeti.bijOn_closure_closure_image isBounded_ball (by rwa [hcl_ball])
      (fun _ _ ↦ rfl) (by rwa [hcl_ball])
    rwa [hcl_ball, hfbij.image_eq] at this
  let g : ℂ → ℂ := Function.invFunOn f (closedBall (0 : ℂ) 1)
  have hleft : LeftInvOn g f (closedBall (0 : ℂ) 1) := hf_inj.leftInvOn_invFunOn
  have hright : RightInvOn g f (closure D) := hbij_cl.surjOn.rightInvOn_invFunOn
  have hgbij : BijOn g D (ball (0 : ℂ) 1) :=
    hfbij.symm ⟨hright.mono subset_closure, hleft.mono ball_subset_closedBall⟩
  have hgd : DifferentiableOn ℂ g D := by
    have hinv := DifferentiableOn.invFunOn hfd isOpen_ball hfbij.injOn
    rw [hfbij.image_eq] at hinv
    refine hinv.congr fun w hw ↦ ?_
    obtain ⟨z, hz, rfl⟩ := hfbij.surjOn hw
    rw [hleft (ball_subset_closedBall hz), hfbij.injOn.leftInvOn_invFunOn hz]
  have hg_deriv_le : ∀ w ∈ D, ‖deriv g w‖ ≤ 1 / c := by
    intro w hw
    let z := g w
    have hz : z ∈ ball (0 : ℂ) 1 := hgbij.mapsTo hw
    have hfz : f z = w := hright (subset_closure hw)
    have hfd_at : HasDerivAt f (deriv f z) z :=
      (hfd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hgd_at : HasDerivAt g (deriv g w) (f z) := by
      rw [hfz]; exact (hgd.differentiableAt (hJ.isOpen.mem_nhds hw)).hasDerivAt
    have hcomp : HasDerivAt (g ∘ f) (deriv g w * deriv f z) z := hgd_at.comp z hfd_at
    have hid : (g ∘ f) =ᶠ[nhds z] id := by
      filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
      exact hleft (ball_subset_closedBall hζ)
    have hprod : deriv g w * deriv f z = 1 :=
      (hcomp.congr_of_eventuallyEq hid.symm).unique (hasDerivAt_id z)
    have hnorm : ‖deriv g w‖ * ‖deriv f z‖ = 1 := by rw [← norm_mul, hprod, norm_one]
    rw [le_div_iff₀ hc_pos]
    have := mul_le_mul_of_nonneg_left (hdbnd z hz).1 (norm_nonneg (deriv g w))
    linarith
  have hlip_ball : ∀ z₁ ∈ ball (0 : ℂ) 1, ∀ z₂ ∈ ball (0 : ℂ) 1,
      ‖f z₁ - f z₂‖ ≤ C * ‖z₁ - z₂‖ := fun z₁ hz₁ z₂ hz₂ ↦ by
    have hconv : Convex ℝ (ball (0 : ℂ) 1) := convex_ball 0 1
    have hdiff : DifferentiableOn ℝ f (ball (0 : ℂ) 1) := hfd.restrictScalars ℝ
    have hnb : ∀ z ∈ ball (0 : ℂ) 1, ‖fderivWithin ℝ f (ball (0 : ℂ) 1) z‖ ≤ C := fun z hz ↦ by
      rw [fderivWithin_of_isOpen isOpen_ball hz]
      have hfd_at : HasDerivAt f (deriv f z) z :=
        (hfd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      rw [(hfd_at.hasFDerivAt.restrictScalars ℝ).fderiv]
      have hle : ‖(ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ‖ ≤
          ‖deriv f z‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
          change ‖v * deriv f z‖ ≤ ‖deriv f z‖ * ‖v‖
          rw [norm_mul, mul_comm]
      exact hle.trans (hdbnd z hz).2
    simpa [dist_eq_norm, norm_sub_rev] using hconv.norm_image_sub_le_of_norm_fderivWithin_le
      hdiff hnb hz₂ hz₁
  have hlo_ball : ∀ z₁ ∈ ball (0 : ℂ) 1, ∀ z₂ ∈ ball (0 : ℂ) 1,
      (c / K) * ‖z₁ - z₂‖ ≤ ‖f z₁ - f z₂‖ := fun z₁ hz₁ z₂ hz₂ ↦ by
    obtain ⟨n, pts, h0, hlast, hsegs, hlen⟩ :=
      hqc (f z₁) (hfbij.mapsTo hz₁) (f z₂) (hfbij.mapsTo hz₂)
    have hseg_bound : ∀ i : Fin n, ‖g (pts i.succ) - g (pts i.castSucc)‖ ≤
        (1 / c) * ‖pts i.succ - pts i.castSucc‖ := fun i ↦ by
      let a := pts i.castSucc
      let b := pts i.succ
      let γ : ℝ → ℂ := fun t ↦ a + (t : ℂ) * (b - a)
      have hγ_seg : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ segment ℝ a b := fun t ht ↦
        ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, by
          simp only [γ, Complex.real_smul]; push_cast; ring⟩
      have hγ_d : ∀ t : ℝ, HasDerivAt γ (b - a) t := fun t ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * (b - a)) ((1 : ℂ) * (b - a)) t :=
          (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (b - a)
        simpa [γ] using h1.const_add a
      have hcomp_d : ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivAt (g ∘ γ) (deriv g (γ t) * (b - a)) t := fun t ht ↦ by
        have hgd_at : HasDerivAt g (deriv g (γ t)) (γ t) :=
          (hgd.differentiableAt (hJ.isOpen.mem_nhds (hsegs i (hγ_seg t ht)))).hasDerivAt
        simpa [smul_eq_mul, mul_comm] using hgd_at.scomp t (hγ_d t)
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g ∘ γ)
        (f' := fun t ↦ deriv g (γ t) * (b - a)) (s := Icc (0 : ℝ) 1) (C := (1 / c) * ‖b - a‖)
        (fun t ht ↦ (hcomp_d t ht).hasDerivWithinAt)
        (fun t ht ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hg_deriv_le (γ t) (hsegs i (hγ_seg t ht)))
            (norm_nonneg _))
        (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      have hγ0 : γ 0 = a := by simp [γ]
      have hγ1 : γ 1 = b := by simp [γ]
      simpa [Function.comp_apply, hγ0, hγ1] using hmv
    have htri : ‖z₂ - z₁‖ ≤ ∑ i : Fin n, ‖g (pts i.succ) - g (pts i.castSucc)‖ := by
      have htel : ∑ i : Fin n, (g (pts i.succ) - g (pts i.castSucc)) = z₂ - z₁ := by
        rw [sum_fin_succ_sub n (fun k ↦ g (pts k)), hlast, h0,
          hleft (ball_subset_closedBall hz₂), hleft (ball_subset_closedBall hz₁)]
      rw [← htel]; exact norm_sum_le _ _
    have hsum_le : ∑ i : Fin n, ‖g (pts i.succ) - g (pts i.castSucc)‖ ≤
        (1 / c) * (K * ‖f z₁ - f z₂‖) :=
      calc ∑ i : Fin n, ‖g (pts i.succ) - g (pts i.castSucc)‖
          ≤ ∑ i : Fin n, (1 / c) * ‖pts i.succ - pts i.castSucc‖ :=
            Finset.sum_le_sum fun i _ ↦ hseg_bound i
        _ = (1 / c) * ∑ i : Fin n, ‖pts i.succ - pts i.castSucc‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / c) * (K * ‖f z₁ - f z₂‖) := mul_le_mul_of_nonneg_left hlen (by positivity)
    rw [norm_sub_rev z₂ z₁] at htri
    have hcomb : ‖z₁ - z₂‖ ≤ (K / c) * ‖f z₁ - f z₂‖ := by
      calc ‖z₁ - z₂‖ ≤ (1 / c) * (K * ‖f z₁ - f z₂‖) := htri.trans hsum_le
        _ = (K / c) * ‖f z₁ - f z₂‖ := by ring
    rw [div_mul_eq_mul_div, div_le_iff₀ hK_pos]
    have hmul := mul_le_mul_of_nonneg_left hcomb hc_pos.le
    rw [← mul_assoc, mul_div_cancel₀ _ hc_pos.ne'] at hmul
    linarith
  refine ⟨c / K, div_pos hc_pos hK_pos, C, hC_pos, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr_mem : ∀ n : ℕ, ∀ z ∈ closedBall (0 : ℂ) 1, (r n : ℂ) * z ∈ ball (0 : ℂ) 1 := by
    intro n z hz
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real]
    have hr0 : 0 ≤ r n := by
      dsimp [r]; rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have hr1 : r n < 1 := by dsimp [r]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    rw [Real.norm_of_nonneg hr0]
    exact (mul_le_of_le_one_right hr0 (mem_closedBall_zero_iff.mp hz)).trans_lt hr1
  have hr_tendsto : Tendsto r atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hcomp := h0.comp (tendsto_add_atTop_nat 1)
      refine hcomp.congr fun n ↦ ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
    simpa [r] using tendsto_const_nhds.sub h1
  have hseq_tendsto : ∀ z ∈ closedBall (0 : ℂ) 1,
      Tendsto (fun n ↦ (r n : ℂ) * z) atTop (nhds z) := fun z _ ↦ by
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hr_tendsto).mul
      tendsto_const_nhds
  have hf_tendsto : ∀ z ∈ closedBall (0 : ℂ) 1,
      Tendsto (fun n ↦ f ((r n : ℂ) * z)) atTop (nhds (f z)) := fun z hz ↦
    (hfc z hz).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hseq_tendsto z hz)
      (Filter.Eventually.of_forall fun n ↦ ball_subset_closedBall (hr_mem n z hz)))
  have hLHS : Tendsto (fun n ↦ ‖f ((r n : ℂ) * z₁) - f ((r n : ℂ) * z₂)‖) atTop
      (nhds ‖f z₁ - f z₂‖) := ((hf_tendsto z₁ hz₁).sub (hf_tendsto z₂ hz₂)).norm
  have hRHS_norm : Tendsto (fun n ↦ ‖(r n : ℂ) * z₁ - (r n : ℂ) * z₂‖) atTop
      (nhds ‖z₁ - z₂‖) := ((hseq_tendsto z₁ hz₁).sub (hseq_tendsto z₂ hz₂)).norm
  constructor
  · exact le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hRHS_norm) hLHS
      (Filter.Eventually.of_forall fun n ↦ hlo_ball _ (hr_mem n z₁ hz₁) _ (hr_mem n z₂ hz₂))
  · exact le_of_tendsto_of_tendsto hLHS (tendsto_const_nhds.mul hRHS_norm)
      (Filter.Eventually.of_forall fun n ↦ hlip_ball _ (hr_mem n z₁ hz₁) _ (hr_mem n z₂ hz₂))

end Complex
