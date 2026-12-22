/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.AnnulusDistortion.Essential

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Extremal Inner-Hole Radius, Annulus-Controlled Koebe Distortion, and Diameter Contraction

This module establishes the universal Montel-compactness inner-hole radius bound inside the open
unit disk for conformal annuli of ring modulus at least $m > 0$, defines the canonical extremal
inner-hole radius `Complex.annulusHoleRadius`, and derives annulus-controlled Koebe derivative,
bi-Lipschitz difference-quotient, and quasisymmetry distortion bounds on `TauCeti.filledHull A \ A`,
McMullen's generalized Koebe distortion theorem for nested conformal disks `U, V` separated by a
conformal annulus `V \ closure U`, and Schwarz diameter contraction.

## Main declarations

* `Complex.exists_radius_lt_one_of_ringModulus_ge`, `Complex.annulusHoleRadius`,
  `Complex.annulusHoleRadius_mem_Ioo`, `Complex.annulusHoleRadius_of_nonpos`,
  `Complex.exp_neg_two_pi_mul_le_annulusHoleRadius`,
  `Complex.IsConformalDisk.norm_apply_le_annulusHoleRadius`: universal Montel-compactness hole
  radius bound, extremal inner-hole radius $\rho^*(m) \in (0, 1)$ for $m > 0$, sharp concentric
  lower bound $e^{-2\pi m} \le \rho^*(m)$, and Riemann-map radial contraction.
* `Complex.IsConformalDisk.norm_deriv_bounds_of_ringModulus_ge`,
  `Complex.IsConformalDisk.norm_sub_bounds_of_ringModulus_ge`,
  `Complex.IsConformalDisk.norm_sub_div_bounds_of_ringModulus_ge`,
  `Complex.exists_koebe_distortion_of_ringModulus_ge`: Koebe derivative, bi-Lipschitz
  difference-quotient, and quasisymmetry distortion across `TauCeti.filledHull A \ A`.
* `Complex.filledHull_sdiff_eq_closure_of_conformalDisk`,
  `Complex.closure_subset_filledHull_sdiff_of_nested_conformalDisk`,
  `Complex.subset_filledHull_sdiff_of_nested_conformalDisk`,
  `Complex.norm_deriv_bounds_of_nested_conformalDisk`,
  `Complex.norm_sub_bounds_of_nested_conformalDisk`,
  `Complex.exists_koebe_distortion_of_nested_conformalDisk`: topological enclosure identity
  `TauCeti.filledHull (V \ closure U) \ (V \ closure U) = closure U` and McMullen's generalized
  Koebe distortion on nested conformal disks.
* `Complex.diam_image_le_of_ringModulus_ge`, `Complex.diam_le_of_ringModulus_ge`: Schwarz diameter
  contraction across conformal annuli inside conformal disks.

## References

* Volker Mayer, Mariusz Urbański, *The exact value of Hausdorff dimension of escaping sets of
  class $\mathcal{B}$ meromorphic functions*, arXiv:2103.02254 (2021) (source licensed under CC
  BY 4.0).
-/

public section

open Bornology Filter Metric Set
open scoped Real Topology

namespace Complex

/-! ### 1. Universal Montel Compactness Bound and Extremal Inner-Hole Radius -/

/-- **Universal Montel-Compactness Inner-Hole Radius Bound**: for every `m > 0`, there exists
`r ∈ (0, 1)` such that for every conformal annulus `A ⊆ Metric.ball (0 : ℂ) 1` with
`m ≤ ringModulus A` and `0 ∈ TauCeti.filledHull A \ A`, every `w ∈ TauCeti.filledHull A \ A`
satisfies `‖w‖ ≤ r`. -/
theorem exists_radius_lt_one_of_ringModulus_ge {m : ℝ} (hm : 0 < m) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∀ {A : Set ℂ},
      IsConformalAnnulus A → A ⊆ ball 0 1 → m ≤ ringModulus A →
      (0 : ℂ) ∈ TauCeti.filledHull A \ A → ∀ w ∈ TauCeti.filledHull A \ A, ‖w‖ ≤ r := by
  by_contra! h
  have hr_mem : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    have hd : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact ⟨by linarith [div_lt_self zero_lt_one hd],
      by linarith [div_pos zero_lt_one (zero_lt_one.trans hd)]⟩
  choose An hAn hsubn hmn h0n wn hwn hgtn using fun n : ℕ ↦ h _ (hr_mem n)
  choose r₁ r₂ g hr₁ hr hg using fun n : ℕ ↦ (hAn n).exists_isBiholomorphicOn
  let s₁ := Real.exp (-π * m)
  let s₂ := Real.exp (π * m)
  let Um := openAnnulusAt 0 s₁ s₂
  have hπm : 0 < π * m := mul_pos Real.pi_pos hm
  have hs₁_pos : 0 < s₁ := Real.exp_pos _
  have hs₁_lt : s₁ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1_lt : 1 < s₂ := Real.one_lt_exp_iff.mpr hπm
  have h1_Ioo : (1 : ℝ) ∈ Ioo s₁ s₂ := ⟨hs₁_lt, h1_lt⟩
  let ρ : ℕ → ℝ := fun n ↦ Real.sqrt (r₁ n * r₂ n)
  have hρ_pos : ∀ n, 0 < ρ n := fun n ↦ Real.sqrt_pos.mpr (mul_pos (hr₁ n) ((hr₁ n).trans (hr n)))
  have hρ_sq : ∀ n, ρ n * ρ n = r₁ n * r₂ n := fun n ↦
    Real.mul_self_sqrt (mul_pos (hr₁ n) ((hr₁ n).trans (hr n))).le
  have hρ_Ioo : ∀ n, ρ n ∈ Ioo (r₁ n) (r₂ n) := fun n ↦
    ⟨by nlinarith [hρ_sq n, hr₁ n, hr n, hρ_pos n],
     by nlinarith [hρ_sq n, hr₁ n, hr n, hρ_pos n]⟩
  have hscale_maps : ∀ n, MapsTo (fun z : ℂ ↦ (ρ n : ℂ) * z) Um
      (openAnnulusAt 0 (r₁ n) (r₂ n)) := fun n z hz ↦ by
    have hmod : m ≤ (2 * π)⁻¹ * Real.log (r₂ n / r₁ n) := (hmn n).trans_eq
      (ringModulus_eq_of_isConformalAnnulusWith
        (isConformalAnnulusWith_iff.mpr ⟨hr₁ n, hr n, g n, hg n⟩))
    have hlog : 2 * π * m ≤ Real.log (r₂ n / r₁ n) := by
      have h2π : (0 : ℝ) < 2 * π := by positivity
      exact (le_inv_mul_iff₀ h2π).mp (by simpa [mul_comm] using hmod)
    have hexp_le : Real.exp (2 * π * m) ≤ r₂ n / r₁ n :=
      (Real.exp_le_exp.mpr hlog).trans_eq
        (Real.exp_log (div_pos ((hr₁ n).trans (hr n)) (hr₁ n)))
    have hs₂_sq : s₂ * s₂ = Real.exp (2 * π * m) := by
      dsimp [s₂]; rw [← Real.exp_add]; congr 1; ring
    have hs₁₂ : s₁ * s₂ = 1 := by
      dsimp [s₁, s₂]; rw [← Real.exp_add, show -π * m + π * m = 0 by ring, Real.exp_zero]
    have hlow_sq : r₁ n * r₁ n ≤ (ρ n * s₁) * (ρ n * s₁) := by
      have h1 : (r₁ n * r₁ n) * (s₂ * s₂) ≤ r₁ n * r₂ n := by
        calc (r₁ n * r₁ n) * (s₂ * s₂) = (r₁ n * r₁ n) * Real.exp (2 * π * m) := by rw [hs₂_sq]
          _ ≤ (r₁ n * r₁ n) * (r₂ n / r₁ n) :=
              mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (hr₁ n).le (hr₁ n).le)
          _ = r₁ n * r₂ n := by field_simp [(hr₁ n).ne']
      have h2 : (ρ n * s₁) * (ρ n * s₁) * (s₂ * s₂) = r₁ n * r₂ n := by
        calc (ρ n * s₁) * (ρ n * s₁) * (s₂ * s₂)
            = (ρ n * ρ n) * (s₁ * s₂) * (s₁ * s₂) := by ring
          _ = r₁ n * r₂ n := by rw [hρ_sq n, hs₁₂]; ring
      exact le_of_mul_le_mul_right (h1.trans_eq h2.symm) (mul_pos (hs₁_pos.trans
        (hs₁_lt.trans h1_lt)) (hs₁_pos.trans (hs₁_lt.trans h1_lt)))
    have hupp_sq : (ρ n * s₂) * (ρ n * s₂) ≤ r₂ n * r₂ n := by
      calc (ρ n * s₂) * (ρ n * s₂) = (ρ n * ρ n) * (s₂ * s₂) := by ring
        _ = (r₁ n * r₂ n) * Real.exp (2 * π * m) := by rw [hρ_sq n, hs₂_sq]
        _ ≤ (r₁ n * r₂ n) * (r₂ n / r₁ n) :=
            mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (hr₁ n).le ((hr₁ n).trans (hr n)).le)
        _ = r₂ n * r₂ n := by field_simp [(hr₁ n).ne']
    have hlow : r₁ n ≤ ρ n * s₁ := by nlinarith [hr₁ n, mul_pos (hρ_pos n) hs₁_pos]
    have hupp : ρ n * s₂ ≤ r₂ n := by nlinarith [(hr₁ n).trans (hr n), mul_pos (hρ_pos n) hs₁_pos]
    rw [mem_openAnnulusAt, sub_zero] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hρ_pos n)]
    exact ⟨hlow.trans_lt (mul_lt_mul_of_pos_left hz.1 (hρ_pos n)),
      (mul_lt_mul_of_pos_left hz.2 (hρ_pos n)).trans_le hupp⟩
  let fn : ℕ → ℂ → ℂ := fun n z ↦ g n ((ρ n : ℂ) * z)
  have hfn_diff : ∀ n, DifferentiableOn ℂ (fn n) Um := fun n ↦
    (isBiholomorphicOn_iff.mp (hg n)).1.comp
      (differentiableOn_id.const_mul _) (hscale_maps n)
  have hfn_le : ∀ n, ∀ z ∈ Um, ‖fn n z‖ ≤ 1 := fun n z hz ↦
    (mem_ball_zero_iff.mp ((hsubn n)
      ((isBiholomorphicOn_iff.mp (hg n)).2.1.mapsTo (hscale_maps n hz)))).le
  have hfn_sph : ∀ n, fn n '' sphere (0 : ℂ) 1 = g n '' sphere 0 (ρ n) := fun n ↦ by
    change (g n ∘ fun z : ℂ ↦ (ρ n : ℂ) * z) '' sphere 0 1 = g n '' sphere 0 (ρ n)
    rw [image_comp]; congr 1
    ext w; simp only [mem_image, mem_sphere_zero_iff_norm]
    refine ⟨fun ⟨z, hz, hw⟩ ↦ by
      rw [← hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hρ_pos n), hz, mul_one],
      fun hw ↦ ⟨w / (ρ n : ℂ), ?_, mul_div_cancel₀ w (ofReal_ne_zero.mpr (hρ_pos n).ne')⟩⟩
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hρ_pos n), hw,
      div_self (hρ_pos n).ne']
  have h0_fh : ∀ n, (0 : ℂ) ∈ TauCeti.filledHull (fn n '' sphere 0 1) := fun n ↦ by
    rw [hfn_sph n]
    exact (mem_filledHull_conformalAnnulus_iff_sphere (hr₁ n) (hρ_Ioo n) (hg n) (h0n n).2).mp
      (h0n n).1
  have hw_fh : ∀ n, wn n ∈ TauCeti.filledHull (fn n '' sphere 0 1) := fun n ↦ by
    rw [hfn_sph n]
    exact (mem_filledHull_conformalAnnulus_iff_sphere (hr₁ n) (hρ_Ioo n) (hg n) (hwn n).2).mp
      (hwn n).1
  obtain ⟨φ, flim, hφ_mono, hflim_diff, htend⟩ :=
    TauCeti.montel (isOpen_openAnnulusAt 0 s₁ s₂) hfn_diff
      (TauCeti.isLocallyBoundedOn_of_forall_norm_le hfn_le)
  have hflim_le : ∀ z ∈ Um, ‖flim z‖ ≤ 1 := fun z hz ↦
    le_of_tendsto (htend.tendsto_at hz).norm (Eventually.of_forall fun k ↦ hfn_le (φ k) z hz)
  have hsph_sub : sphere (0 : ℂ) 1 ⊆ Um := sphere_subset_openAnnulusAt h1_Ioo
  have hunif : TendstoUniformlyOn (fun k ↦ fn (φ k)) flim atTop (sphere 0 1) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_sphere 0 1)).mp
      (htend.mono hsph_sub)
  have hsph_ne : (sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  obtain ⟨z₀, hz₀, hz₀_max⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn hsph_ne
    (hflim_diff.continuousOn.mono hsph_sub).norm
  have hz₀_norm : ‖flim z₀‖ = 1 := by
    refine le_antisymm (hflim_le z₀ (hsph_sub hz₀)) ?_
    by_contra hlt; push Not at hlt
    let ε := (1 - ‖flim z₀‖) / 2
    let R := (1 + ‖flim z₀‖) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hR_lt : R < 1 := by dsimp [R]; linarith
    have hev : ∀ᶠ k in atTop, 1 - 1 / ((φ k : ℝ) + 2) ≤ R := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif ε hε] with k hk
      have himg_cb : fn (φ k) '' sphere 0 1 ⊆ closedBall 0 R := by
        rintro _ ⟨z, hz, rfl⟩
        have hdist := hk z hz
        rw [dist_eq_norm, norm_sub_rev] at hdist
        have h1 : ‖fn (φ k) z‖ ≤ ‖flim z‖ + ε := by
          linarith [norm_sub_norm_le (fn (φ k) z) (flim z)]
        have h2 : ‖flim z‖ ≤ ‖flim z₀‖ := isMaxOn_iff.mp hz₀_max z hz
        rw [mem_closedBall_zero_iff]
        dsimp [R, ε] at h1 ⊢; linarith
      have hfh_cb : TauCeti.filledHull (fn (φ k) '' sphere 0 1) ⊆ closedBall 0 R :=
        (TauCeti.filledHull_subset_closedConvexHull (hsph_ne.image _)).trans
          (closedConvexHull_min himg_cb (convex_closedBall 0 R) isClosed_closedBall)
      exact (hgtn (φ k)).le.trans (mem_closedBall_zero_iff.mp (hfh_cb (hw_fh (φ k))))
    have ht1 : Tendsto (fun k : ℕ ↦ 1 - 1 / ((φ k : ℝ) + 2)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add
            (tendsto_const_nhds (x := (2 : ℝ))))
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    exact hR_lt.not_ge (le_of_tendsto ht1 hev)
  have hconst : EqOn flim (Function.const ℂ (flim z₀)) Um :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (isConnected_openAnnulusAt hs₁_pos.le (hs₁_lt.trans h1_lt)).isPreconnected
      (isOpen_openAnnulusAt 0 s₁ s₂) hflim_diff (hsph_sub hz₀)
      (fun z hz ↦ by simp [Function.comp_apply, hz₀_norm, hflim_le z hz])
  obtain ⟨k, hk⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif (1 / 2) (by norm_num)).exists
  have himg_c : fn (φ k) '' sphere 0 1 ⊆ closedBall (flim z₀) (1 / 2) := by
    rintro _ ⟨z, hz, rfl⟩
    have hcz : flim z = flim z₀ := hconst (hsph_sub hz)
    rw [mem_closedBall, dist_comm, ← hcz]
    exact (hk z hz).le
  have hfh_c : TauCeti.filledHull (fn (φ k) '' sphere 0 1) ⊆ closedBall (flim z₀) (1 / 2) :=
    (TauCeti.filledHull_subset_closedConvexHull (hsph_ne.image _)).trans
      (closedConvexHull_min himg_c (convex_closedBall _ _) isClosed_closedBall)
  have h0_cb := mem_closedBall.mp (hfh_c (h0_fh (φ k)))
  rw [dist_zero_left, hz₀_norm] at h0_cb
  norm_num at h0_cb

/-- **Extremal Inner-Hole Radius** $\rho^*(m)$: the supremum of `‖w‖` over all conformal annuli
`A ⊆ Metric.ball (0 : ℂ) 1` with `m ≤ ringModulus A` and `0, w ∈ TauCeti.filledHull A \ A`. -/
noncomputable def annulusHoleRadius (m : ℝ) : ℝ :=
  sSup {t : ℝ | ∃ A : Set ℂ, IsConformalAnnulus A ∧ A ⊆ ball 0 1 ∧ m ≤ ringModulus A ∧
    (0 : ℂ) ∈ TauCeti.filledHull A \ A ∧ ∃ w ∈ TauCeti.filledHull A \ A, t = ‖w‖}

/-- Definitional unfolding of `Complex.annulusHoleRadius`. -/
theorem annulusHoleRadius_def (m : ℝ) :
    annulusHoleRadius m =
      sSup {t : ℝ | ∃ A : Set ℂ, IsConformalAnnulus A ∧ A ⊆ ball 0 1 ∧ m ≤ ringModulus A ∧
        (0 : ℂ) ∈ TauCeti.filledHull A \ A ∧ ∃ w ∈ TauCeti.filledHull A \ A, t = ‖w‖} := by rfl

private lemma bddAbove_annulusHoleSet (m : ℝ) :
    BddAbove {t : ℝ | ∃ A : Set ℂ, IsConformalAnnulus A ∧ A ⊆ ball 0 1 ∧ m ≤ ringModulus A ∧
      (0 : ℂ) ∈ TauCeti.filledHull A \ A ∧ ∃ w ∈ TauCeti.filledHull A \ A, t = ‖w‖} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨A, _, hAB, _, _, w, hw, rfl⟩
  exact (mem_ball_zero_iff.mp (isConformalDisk_unitBall.filledHull_subset_of_subset hAB hw.1)).le

private lemma mem_annulusHoleSet_concentric {m R : ℝ} (hm : 0 < m) (hR : R ∈ Ioo (0 : ℝ) 1) :
    R * Real.exp (-2 * π * m) ∈
      {t : ℝ | ∃ A : Set ℂ, IsConformalAnnulus A ∧ A ⊆ ball 0 1 ∧ m ≤ ringModulus A ∧
        (0 : ℂ) ∈ TauCeti.filledHull A \ A ∧ ∃ w ∈ TauCeti.filledHull A \ A, t = ‖w‖} := by
  let r₁ := R * Real.exp (-2 * π * m)
  have hexp_pos : 0 < Real.exp (-2 * π * m) := Real.exp_pos _
  have hexp_lt : Real.exp (-2 * π * m) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hr₁_pos : 0 < r₁ := mul_pos hR.1 hexp_pos
  have hr₁_lt : r₁ < R := mul_lt_of_lt_one_right hR.1 hexp_lt
  let A := openAnnulusAt (0 : ℂ) r₁ R
  have hmod : ringModulus A = m := by
    rw [ringModulus_openAnnulusAt 0 hr₁_pos hr₁_lt]
    have hdiv : R / r₁ = Real.exp (2 * π * m) := by
      dsimp [r₁]; rw [div_mul_eq_div_div, div_self hR.1.ne', one_div, ← Real.exp_neg]; ring_nf
    rw [hdiv, Real.log_exp]; field_simp [Real.pi_ne_zero]
  let ρ := (r₁ + R) / 2
  have hρ : ρ ∈ Ioo r₁ R := ⟨by dsimp [ρ]; linarith, by dsimp [ρ]; linarith⟩
  have hcb_fh : closedBall (0 : ℂ) r₁ ⊆ TauCeti.filledHull A \ A := fun z hz ↦ by
    have hzn : ‖z‖ ≤ r₁ := mem_closedBall_zero_iff.mp hz
    have hρ_pos : 0 < ρ := hr₁_pos.trans hρ.1
    refine ⟨TauCeti.subset_filledHull_of_frontier_subset isBounded_closedBall
      ((frontier_closedBall (0 : ℂ) hρ_pos.ne').trans_subset (sphere_subset_openAnnulusAt hρ))
      (mem_closedBall_zero_iff.mpr (hzn.trans hρ.1.le)), fun hzA ↦ ?_⟩
    exact ((mem_openAnnulusAt.mp hzA).1).not_ge (by simpa using hzn)
  refine ⟨A, isConformalAnnulus_openAnnulusAt 0 hr₁_pos hr₁_lt,
    fun z hz ↦ mem_ball_zero_iff.mpr ((by simpa using (mem_openAnnulusAt.mp hz).2 : ‖z‖ < R).trans
      hR.2),
    hmod.ge, hcb_fh (mem_closedBall_self hr₁_pos.le), (r₁ : ℂ), hcb_fh ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₁_pos]
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₁_pos]

private lemma nonempty_annulusHoleSet (m : ℝ) :
    {t : ℝ | ∃ A : Set ℂ, IsConformalAnnulus A ∧ A ⊆ ball 0 1 ∧ m ≤ ringModulus A ∧
      (0 : ℂ) ∈ TauCeti.filledHull A \ A ∧ ∃ w ∈ TauCeti.filledHull A \ A, t = ‖w‖}.Nonempty := by
  let m' := max m 1
  have hm' : 0 < m' := zero_lt_one.trans_le (le_max_right m 1)
  obtain ⟨A, hA, hAB, hmA, h0, w, hw, heq⟩ :=
    mem_annulusHoleSet_concentric hm' (R := 1 / 2) ⟨by norm_num, by norm_num⟩
  exact ⟨_, A, hA, hAB, (le_max_left m 1).trans hmA, h0, w, hw, heq⟩

/-- Every point `w` in the inner hole of a conformal annulus `A ⊆ Metric.ball (0 : ℂ) 1` with
`m ≤ ringModulus A` and `0 ∈ TauCeti.filledHull A \ A` satisfies `‖w‖ ≤ annulusHoleRadius m`. -/
theorem norm_le_annulusHoleRadius {A : Set ℂ} {m : ℝ} {w : ℂ}
    (hA : IsConformalAnnulus A) (hAB : A ⊆ ball 0 1) (hmA : m ≤ ringModulus A)
    (h0 : (0 : ℂ) ∈ TauCeti.filledHull A \ A) (hw : w ∈ TauCeti.filledHull A \ A) :
    ‖w‖ ≤ annulusHoleRadius m :=
  le_csSup (bddAbove_annulusHoleSet m) ⟨A, hA, hAB, hmA, h0, w, hw, rfl⟩

/-- `Complex.annulusHoleRadius` is at most `1` for every `m : ℝ`. -/
theorem annulusHoleRadius_le_one (m : ℝ) : annulusHoleRadius m ≤ 1 :=
  csSup_le (nonempty_annulusHoleSet m) fun _ ⟨_, _, hAB, _, _, _, hw, heq⟩ ↦
    heq ▸ (mem_ball_zero_iff.mp (isConformalDisk_unitBall.filledHull_subset_of_subset hAB hw.1)).le

/-- `Complex.annulusHoleRadius` is strictly positive for every `m : ℝ`. -/
theorem annulusHoleRadius_pos (m : ℝ) : 0 < annulusHoleRadius m := by
  let m' := max m 1
  have hm' : 0 < m' := zero_lt_one.trans_le (le_max_right m 1)
  have hmem := mem_annulusHoleSet_concentric hm' (R := 1 / 2) ⟨by norm_num, by norm_num⟩
  rcases hmem with ⟨A, hA, hAB, hmA, h0, w, hw, heq⟩
  have hpos : 0 < (1 / 2 : ℝ) * Real.exp (-2 * π * m') := mul_pos (by norm_num) (Real.exp_pos _)
  exact hpos.trans_le (le_csSup (bddAbove_annulusHoleSet m)
    ⟨A, hA, hAB, (le_max_left m 1).trans hmA, h0, w, hw, heq⟩)

/-- `Complex.annulusHoleRadius` is antitone in the modulus threshold `m`. -/
theorem annulusHoleRadius_antitone : Antitone annulusHoleRadius := fun m₁ m₂ hm ↦
  csSup_le_csSup (bddAbove_annulusHoleSet m₁) (nonempty_annulusHoleSet m₂)
    fun _ ⟨A, hA, hAB, hm₂, h0, w, hw, heq⟩ ↦ ⟨A, hA, hAB, hm.trans hm₂, h0, w, hw, heq⟩

/-- **Sharp Concentric Lower Bound**: for every `m > 0`,
`Real.exp (-2 * Real.pi * m) ≤ annulusHoleRadius m`. -/
theorem exp_neg_two_pi_mul_le_annulusHoleRadius {m : ℝ} (hm : 0 < m) :
    Real.exp (-2 * π * m) ≤ annulusHoleRadius m := by
  have hstep : ∀ k : ℕ,
      (1 - 1 / ((k : ℝ) + 2)) * Real.exp (-2 * π * m) ≤ annulusHoleRadius m := fun k ↦ by
    have hk : 1 - 1 / ((k : ℝ) + 2) ∈ Ioo (0 : ℝ) 1 := by
      have hd : (1 : ℝ) < (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      exact ⟨by linarith [div_lt_self zero_lt_one hd],
        by linarith [div_pos zero_lt_one (zero_lt_one.trans hd)]⟩
    exact le_csSup (bddAbove_annulusHoleSet m) (mem_annulusHoleSet_concentric hm hk)
  have htend : Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) * Real.exp (-2 * π * m))
      atTop (𝓝 (Real.exp (-2 * π * m))) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    simpa using h1.mul_const (Real.exp (-2 * π * m))
  exact le_of_tendsto' htend hstep

/-- For `m ≤ 0`, `annulusHoleRadius m = 1`, witnessing that positivity `0 < m` is essential for
uniform interior contraction `< 1`. -/
theorem annulusHoleRadius_of_nonpos {m : ℝ} (hm : m ≤ 0) : annulusHoleRadius m = 1 := by
  refine le_antisymm (annulusHoleRadius_le_one m) ?_
  have hstep : ∀ k : ℕ, Real.exp (-2 * π * (1 / ((k : ℝ) + 1))) ≤ annulusHoleRadius m := fun k ↦
    (exp_neg_two_pi_mul_le_annulusHoleRadius (by positivity)).trans
      (annulusHoleRadius_antitone (hm.trans (by positivity)))
  have htend : Tendsto (fun k : ℕ ↦ Real.exp (-2 * π * (1 / ((k : ℝ) + 1)))) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have hc : Continuous (fun t : ℝ ↦ Real.exp (-2 * π * t)) := by fun_prop
    have hcomp := (hc.continuousAt (x := 0)).tendsto.comp hdiv
    simp only [mul_zero, Real.exp_zero] at hcomp
    exact hcomp
  exact le_of_tendsto' htend hstep

/-- For every `m > 0`, `annulusHoleRadius m < 1`. -/
theorem annulusHoleRadius_lt_one {m : ℝ} (hm : 0 < m) : annulusHoleRadius m < 1 := by
  obtain ⟨r, hr, hbound⟩ := exists_radius_lt_one_of_ringModulus_ge hm
  exact (csSup_le (nonempty_annulusHoleSet m)
    fun _ ⟨A, hA, hAB, hmA, h0, w, hw, heq⟩ ↦ heq ▸ hbound hA hAB hmA h0 w hw).trans_lt hr.2

/-- For every `m > 0`, `annulusHoleRadius m ∈ Set.Ioo 0 1`. -/
theorem annulusHoleRadius_mem_Ioo {m : ℝ} (hm : 0 < m) : annulusHoleRadius m ∈ Ioo (0 : ℝ) 1 :=
  ⟨annulusHoleRadius_pos m, annulusHoleRadius_lt_one hm⟩

/-- **Riemann-Map Radial Contraction**: if `D` is a conformal disk, `A ⊆ D` is a conformal annulus
with `m ≤ ringModulus A`, and `φ` maps `D` biholomorphically onto `Metric.ball 0 1` sending
`z₁ ∈ TauCeti.filledHull A \ A` to `0`, then `‖φ z₂‖ ≤ annulusHoleRadius m` for every
`z₂ ∈ TauCeti.filledHull A \ A`. -/
theorem IsConformalDisk.norm_apply_le_annulusHoleRadius {D A : Set ℂ} {φ : ℂ → ℂ} {m : ℝ}
    {z₁ z₂ : ℂ} (hD : IsConformalDisk D) (hA : IsConformalAnnulus A) (hAD : A ⊆ D)
    (hmA : m ≤ ringModulus A) (hφ : IsBiholomorphicOn φ D (ball 0 1))
    (hz₁ : z₁ ∈ TauCeti.filledHull A \ A) (hφ0 : φ z₁ = 0)
    (hz₂ : z₂ ∈ TauCeti.filledHull A \ A) :
    ‖φ z₂‖ ≤ annulusHoleRadius m := by
  obtain ⟨hφd, hφbij, -⟩ := isBiholomorphicOn_iff.mp hφ
  have hφA_bih : IsBiholomorphicOn φ A (φ '' A) :=
    (isBiholomorphicOn_iff_of_isOpen hA.isOpen).mpr
      ⟨hφd.mono hAD, (hφbij.injOn.mono hAD).bijOn_image⟩
  have hφA : IsConformalAnnulus (φ '' A) := hφA_bih.isConformalAnnulus_iff.mp hA
  have hφA_sub : φ '' A ⊆ ball 0 1 := (image_mono hAD).trans hφbij.image_eq.subset
  have himg := hD.image_filledHull_sdiff hφ hA hAD
  have h0_mem : (0 : ℂ) ∈ TauCeti.filledHull (φ '' A) \ (φ '' A) :=
    himg ▸ ⟨z₁, hz₁, hφ0⟩
  have hw_mem : φ z₂ ∈ TauCeti.filledHull (φ '' A) \ (φ '' A) :=
    himg ▸ ⟨z₂, hz₂, rfl⟩
  exact norm_le_annulusHoleRadius hφA hφA_sub (hmA.trans_eq hφA_bih.ringModulus_eq) h0_mem hw_mem

/-! ### 2. Annulus-Controlled Koebe Distortion on Inner Hole Continua -/

private lemma isSchlicht_normalize_unitBall {g : ℂ → ℂ}
    (hgd : DifferentiableOn ℂ g (ball 0 1)) (hginj : InjOn g (ball 0 1)) :
    let d := deriv g 0
    d ≠ 0 ∧ IsSchlicht (fun ζ ↦ (g ζ - g 0) / d) ∧
      ∀ ζ ∈ ball (0 : ℂ) 1, deriv (fun w ↦ (g w - g 0) / d) ζ = deriv g ζ / d := by
  intro d
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hd_ne : d ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hgd isOpen_ball hginj h0
  have hder : ∀ ζ ∈ ball (0 : ℂ) 1, deriv (fun w ↦ (g w - g 0) / d) ζ = deriv g ζ / d :=
    fun ζ hζ ↦ (((hgd.differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt.sub_const
      (g 0)).div_const d).deriv
  refine ⟨hd_ne, isSchlicht_iff.mpr ⟨(hgd.sub_const (g 0)).div_const d,
    fun z₁ hz₁ z₂ hz₂ heq ↦ hginj hz₁ hz₂ (sub_left_injective ((div_left_inj₀ hd_ne).mp heq)),
    by simp, (hder 0 h0).trans (div_self hd_ne)⟩, hder⟩

private lemma one_sub_div_one_add_anti {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r < 1) :
    (1 - r) / (1 + r) ≤ (1 - s) / (1 + s) ∧ (1 + s) / (1 - s) ≤ (1 + r) / (1 - r) := by
  refine ⟨(div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith),
    (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith)⟩

private lemma exists_unitBall_inv_of_ringModulus_ge {D A : Set ℂ} {m : ℝ} {z₁ z₂ : ℂ}
    (hD : IsConformalDisk D) (hA : IsConformalAnnulus A) (hAD : A ⊆ D)
    (hmA : m ≤ ringModulus A) (hz₁ : z₁ ∈ TauCeti.filledHull A \ A)
    (hz₂ : z₂ ∈ TauCeti.filledHull A \ A) :
    z₁ ∈ D ∧ z₂ ∈ D ∧ ∃ (ψ : ℂ → ℂ) (w₂ : ℂ),
      DifferentiableOn ℂ ψ (ball 0 1) ∧ BijOn ψ (ball 0 1) D ∧
      ψ 0 = z₁ ∧ w₂ ∈ ball 0 1 ∧ ψ w₂ = z₂ ∧ ‖w₂‖ ≤ annulusHoleRadius m := by
  have hz₁D : z₁ ∈ D := hD.filledHull_subset_of_subset hAD hz₁.1
  have hz₂D : z₂ ∈ D := hD.filledHull_subset_of_subset hAD hz₂.1
  obtain ⟨φ, hφ, hφ0⟩ := hD.exists_isBiholomorphicOn_apply_eq_zero hz₁D
  obtain ⟨_, hφbij, -⟩ := isBiholomorphicOn_iff.mp hφ
  obtain ⟨hψd, hψbij, -⟩ := isBiholomorphicOn_iff.mp hφ.symm
  exact ⟨hz₁D, hz₂D, Function.invFunOn φ D, φ z₂, hψd, hψbij,
    hφ0 ▸ hφbij.injOn.leftInvOn_invFunOn hz₁D, hφbij.mapsTo hz₂D,
    hφbij.injOn.leftInvOn_invFunOn hz₂D,
    hD.norm_apply_le_annulusHoleRadius hA hAD hmA hφ hz₁ hφ0 hz₂⟩

/-- **Annulus-Controlled Koebe Derivative Distortion**: if `D` is a conformal disk, `A ⊆ D` has
`0 < m ≤ ringModulus A`, and `F` is holomorphic and injective on `D`, then for
`r = annulusHoleRadius m` and all `z₁, z₂ ∈ TauCeti.filledHull A \ A`,
`((1 - r) / (1 + r)) ^ 4 * ‖deriv F z₁‖ ≤ ‖deriv F z₂‖ ≤
((1 + r) / (1 - r)) ^ 4 * ‖deriv F z₁‖`. -/
theorem IsConformalDisk.norm_deriv_bounds_of_ringModulus_ge {D A : Set ℂ} {F : ℂ → ℂ} {m : ℝ}
    {z₁ z₂ : ℂ} (hm : 0 < m) (hD : IsConformalDisk D) (hAD : A ⊆ D)
    (hmA : m ≤ ringModulus A) (hF : DifferentiableOn ℂ F D) (hinj : InjOn F D)
    (hz₁ : z₁ ∈ TauCeti.filledHull A \ A) (hz₂ : z₂ ∈ TauCeti.filledHull A \ A) :
    ((1 - annulusHoleRadius m) / (1 + annulusHoleRadius m)) ^ 4 * ‖deriv F z₁‖ ≤
        ‖deriv F z₂‖ ∧
      ‖deriv F z₂‖ ≤
        ((1 + annulusHoleRadius m) / (1 - annulusHoleRadius m)) ^ 4 * ‖deriv F z₁‖ := by
  have hA : IsConformalAnnulus A := isConformalAnnulus_of_ringModulus_pos (hm.trans_le hmA)
  let r := annulusHoleRadius m
  have hr : r ∈ Ioo (0 : ℝ) 1 := annulusHoleRadius_mem_Ioo hm
  obtain ⟨hz₁D, _, ψ, w₂, hψd, hψbij, hψ0, hw₂_ball, hψw₂, hw₂_le⟩ :=
    exists_unitBall_inv_of_ringModulus_ge hD hA hAD hmA hz₁ hz₂
  obtain ⟨hd₁, hS₁, hder₁⟩ := isSchlicht_normalize_unitBall hψd hψbij.injOn
  have hFψ_d : DifferentiableOn ℂ (F ∘ ψ) (ball 0 1) := hF.comp hψd hψbij.mapsTo
  have hFψ_inj : InjOn (F ∘ ψ) (ball 0 1) := hinj.comp hψbij.injOn hψbij.mapsTo
  obtain ⟨_, hS₂, hder₂⟩ := isSchlicht_normalize_unitBall hFψ_d hFψ_inj
  have hdψ_at : ∀ ζ ∈ ball (0 : ℂ) 1, deriv (F ∘ ψ) ζ = deriv F (ψ ζ) * deriv ψ ζ := fun ζ hζ ↦
    ((hF.differentiableAt (hD.isOpen.mem_nhds (hψbij.mapsTo hζ))).hasDerivAt.comp ζ
      (hψd.differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt).deriv
  have hdψ_w₂_ne : deriv ψ w₂ ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hψd isOpen_ball hψbij.injOn hw₂_ball
  have hquot : deriv (fun w ↦ ((F ∘ ψ) w - (F ∘ ψ) 0) / deriv (F ∘ ψ) 0) w₂ /
      deriv (fun w ↦ (ψ w - ψ 0) / deriv ψ 0) w₂ = deriv F z₂ / deriv F z₁ := by
    rw [hder₁ w₂ hw₂_ball, hder₂ w₂ hw₂_ball, hdψ_at 0 (mem_ball_self zero_lt_one),
      hdψ_at w₂ hw₂_ball, hψ0, hψw₂]
    have hdF₁_ne : deriv F z₁ ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hF hD.isOpen hinj hz₁D
    field_simp [hd₁, hdψ_w₂_ne, hdF₁_ne]
  obtain ⟨hb₁_low, hb₁_up⟩ := norm_deriv_bounds_of_isSchlicht hS₁ hw₂_ball
  obtain ⟨hb₂_low, hb₂_up⟩ := norm_deriv_bounds_of_isSchlicht hS₂ hw₂_ball
  set s := ‖w₂‖
  have hs_nn : 0 ≤ s := norm_nonneg w₂
  have hs_lt : s < 1 := mem_ball_zero_iff.mp hw₂_ball
  have hs1_pos : 0 < 1 - s := sub_pos.mpr hs_lt
  have hs2_pos : 0 < 1 + s := by linarith
  have hr1_pos : 0 < 1 - r := sub_pos.mpr hr.2
  have hr2_pos : 0 < 1 + r := by linarith [hr.1]
  have hs1_ne : 1 - s ≠ 0 := hs1_pos.ne'
  have hs2_ne : 1 + s ≠ 0 := hs2_pos.ne'
  have hmono := one_sub_div_one_add_anti hs_nn hw₂_le hr.2
  have hdF₁_pos : 0 < ‖deriv F z₁‖ :=
    norm_pos_iff.mpr (TauCeti.deriv_ne_zero_of_injOn hF hD.isOpen hinj hz₁D)
  have hg₁_pos : 0 < ‖deriv (fun w ↦ (ψ w - ψ 0) / deriv ψ 0) w₂‖ :=
    (div_pos hs1_pos (pow_pos hs2_pos 3)).trans_le hb₁_low
  have hq_norm := congrArg norm hquot
  rw [norm_div, norm_div] at hq_norm
  constructor
  · have hlow_s : ((1 - s) / (1 + s)) ^ 4 ≤ ‖deriv F z₂‖ / ‖deriv F z₁‖ := by
      rw [← hq_norm, le_div_iff₀ hg₁_pos]
      calc ((1 - s) / (1 + s)) ^ 4 * ‖deriv (fun w ↦ (ψ w - ψ 0) / deriv ψ 0) w₂‖
          ≤ ((1 - s) / (1 + s)) ^ 4 * ((1 + s) / (1 - s) ^ 3) :=
            mul_le_mul_of_nonneg_left hb₁_up (pow_nonneg (div_nonneg hs1_pos.le hs2_pos.le) 4)
        _ = (1 - s) / (1 + s) ^ 3 := by field_simp [hs1_ne, hs2_ne]
        _ ≤ _ := hb₂_low
    exact (le_div_iff₀ hdF₁_pos).mp
      ((pow_le_pow_left₀ (div_nonneg hr1_pos.le hr2_pos.le) hmono.1 4).trans hlow_s)
  · have hup_s : ‖deriv F z₂‖ / ‖deriv F z₁‖ ≤ ((1 + s) / (1 - s)) ^ 4 := by
      rw [← hq_norm, div_le_iff₀ hg₁_pos]
      calc ‖deriv (fun w ↦ ((F ∘ ψ) w - (F ∘ ψ) 0) / deriv (F ∘ ψ) 0) w₂‖
          ≤ (1 + s) / (1 - s) ^ 3 := hb₂_up
        _ = ((1 + s) / (1 - s)) ^ 4 * ((1 - s) / (1 + s) ^ 3) := by field_simp [hs1_ne, hs2_ne]
        _ ≤ ((1 + s) / (1 - s)) ^ 4 * ‖deriv (fun w ↦ (ψ w - ψ 0) / deriv ψ 0) w₂‖ :=
            mul_le_mul_of_nonneg_left hb₁_low (pow_nonneg (div_nonneg hs2_pos.le hs1_pos.le) 4)
    exact (div_le_iff₀ hdF₁_pos).mp
      (hup_s.trans (pow_le_pow_left₀ (div_nonneg hs2_pos.le hs1_pos.le) hmono.2 4))

/-- **Annulus-Controlled Koebe Bi-Lipschitz Difference-Quotient Distortion**: under the hypotheses
of `norm_deriv_bounds_of_ringModulus_ge`, with `r = annulusHoleRadius m`,
`((1 - r) / (1 + r)) ^ 2 * ‖deriv F z₁‖ * ‖z₂ - z₁‖ ≤ ‖F z₂ - F z₁‖ ≤
((1 + r) / (1 - r)) ^ 2 * ‖deriv F z₁‖ * ‖z₂ - z₁‖`. -/
theorem IsConformalDisk.norm_sub_bounds_of_ringModulus_ge {D A : Set ℂ} {F : ℂ → ℂ} {m : ℝ}
    {z₁ z₂ : ℂ} (hm : 0 < m) (hD : IsConformalDisk D) (hAD : A ⊆ D)
    (hmA : m ≤ ringModulus A) (hF : DifferentiableOn ℂ F D) (hinj : InjOn F D)
    (hz₁ : z₁ ∈ TauCeti.filledHull A \ A) (hz₂ : z₂ ∈ TauCeti.filledHull A \ A) :
    ((1 - annulusHoleRadius m) / (1 + annulusHoleRadius m)) ^ 2 *
        ‖deriv F z₁‖ * ‖z₂ - z₁‖ ≤ ‖F z₂ - F z₁‖ ∧
      ‖F z₂ - F z₁‖ ≤
        ((1 + annulusHoleRadius m) / (1 - annulusHoleRadius m)) ^ 2 *
          ‖deriv F z₁‖ * ‖z₂ - z₁‖ := by
  rcases eq_or_ne z₂ z₁ with rfl | hne
  · simp
  have hA : IsConformalAnnulus A := isConformalAnnulus_of_ringModulus_pos (hm.trans_le hmA)
  let r := annulusHoleRadius m
  have hr : r ∈ Ioo (0 : ℝ) 1 := annulusHoleRadius_mem_Ioo hm
  obtain ⟨hz₁D, _, ψ, w₂, hψd, hψbij, hψ0, hw₂_ball, hψw₂, hw₂_le⟩ :=
    exists_unitBall_inv_of_ringModulus_ge hD hA hAD hmA hz₁ hz₂
  obtain ⟨hd₁, hS₁, _⟩ := isSchlicht_normalize_unitBall hψd hψbij.injOn
  have hFψ_d : DifferentiableOn ℂ (F ∘ ψ) (ball 0 1) := hF.comp hψd hψbij.mapsTo
  have hFψ_inj : InjOn (F ∘ ψ) (ball 0 1) := hinj.comp hψbij.injOn hψbij.mapsTo
  obtain ⟨_, hS₂, _⟩ := isSchlicht_normalize_unitBall hFψ_d hFψ_inj
  have hdψ_0 : deriv (F ∘ ψ) 0 = deriv F z₁ * deriv ψ 0 :=
    hψ0 ▸ ((hF.differentiableAt (hD.isOpen.mem_nhds (hψbij.mapsTo (mem_ball_self zero_lt_one))))
      |>.hasDerivAt.comp 0
      (hψd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt).deriv
  obtain ⟨hg₁_low, hg₁_up⟩ := norm_bounds_of_isSchlicht hS₁ hw₂_ball
  obtain ⟨hg₂_low, hg₂_up⟩ := norm_bounds_of_isSchlicht hS₂ hw₂_ball
  simp only [hψ0, hψw₂, norm_div] at hg₁_low hg₁_up
  simp only [Function.comp_apply, hψ0, hψw₂, hdψ_0, norm_div, norm_mul] at hg₂_low hg₂_up
  set s := ‖w₂‖
  have hs_nn : 0 ≤ s := norm_nonneg w₂
  have hs_lt : s < 1 := mem_ball_zero_iff.mp hw₂_ball
  have hs1_pos : 0 < 1 - s := sub_pos.mpr hs_lt
  have hs2_pos : 0 < 1 + s := by linarith
  have hr1_pos : 0 < 1 - r := sub_pos.mpr hr.2
  have hr2_pos : 0 < 1 + r := by linarith [hr.1]
  have hs1_ne : 1 - s ≠ 0 := hs1_pos.ne'
  have hs2_ne : 1 + s ≠ 0 := hs2_pos.ne'
  have hd₁_pos : 0 < ‖deriv ψ 0‖ := norm_pos_iff.mpr hd₁
  have hdF₁_pos : 0 < ‖deriv F z₁‖ :=
    norm_pos_iff.mpr (TauCeti.deriv_ne_zero_of_injOn hF hD.isOpen hinj hz₁D)
  have hmono := one_sub_div_one_add_anti hs_nn hw₂_le hr.2
  constructor
  · calc ((1 - r) / (1 + r)) ^ 2 * ‖deriv F z₁‖ * ‖z₂ - z₁‖
        ≤ ((1 - s) / (1 + s)) ^ 2 * ‖deriv F z₁‖ * ‖z₂ - z₁‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (div_nonneg hr1_pos.le hr2_pos.le) hmono.1 2) hdF₁_pos.le)
            (norm_nonneg _)
      _ ≤ ((1 - s) / (1 + s)) ^ 2 * ‖deriv F z₁‖ * ((s / (1 - s) ^ 2) * ‖deriv ψ 0‖) :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hd₁_pos).mp hg₁_up)
            (mul_nonneg (pow_nonneg (div_nonneg hs1_pos.le hs2_pos.le) 2) hdF₁_pos.le)
      _ = (s / (1 + s) ^ 2) * (‖deriv F z₁‖ * ‖deriv ψ 0‖) := by field_simp [hs1_ne, hs2_ne]
      _ ≤ ‖F z₂ - F z₁‖ := (le_div_iff₀ (mul_pos hdF₁_pos hd₁_pos)).mp hg₂_low
  · calc ‖F z₂ - F z₁‖
        ≤ (s / (1 - s) ^ 2) * (‖deriv F z₁‖ * ‖deriv ψ 0‖) :=
          (div_le_iff₀ (mul_pos hdF₁_pos hd₁_pos)).mp hg₂_up
      _ = ((1 + s) / (1 - s)) ^ 2 * ‖deriv F z₁‖ * ((s / (1 + s) ^ 2) * ‖deriv ψ 0‖) := by
          field_simp [hs1_ne, hs2_ne]
      _ ≤ ((1 + s) / (1 - s)) ^ 2 * ‖deriv F z₁‖ * ‖z₂ - z₁‖ :=
          mul_le_mul_of_nonneg_left ((le_div_iff₀ hd₁_pos).mp hg₁_low)
            (mul_nonneg (pow_nonneg (div_nonneg hs2_pos.le hs1_pos.le) 2) hdF₁_pos.le)
      _ ≤ ((1 + r) / (1 - r)) ^ 2 * ‖deriv F z₁‖ * ‖z₂ - z₁‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (div_nonneg hs2_pos.le hs1_pos.le) hmono.2 2) hdF₁_pos.le)
            (norm_nonneg _)

/-- **Annulus-Controlled Quasisymmetry Ratio Distortion**: under the hypotheses of
`norm_deriv_bounds_of_ringModulus_ge`, for `z₁, z₂, z₃ ∈ TauCeti.filledHull A \ A` with `z₃ ≠ z₁`
and `r = annulusHoleRadius m`,
`((1 - r) / (1 + r)) ^ 4 * (‖z₂ - z₁‖ / ‖z₃ - z₁‖) ≤ ‖F z₂ - F z₁‖ / ‖F z₃ - F z₁‖ ≤
((1 + r) / (1 - r)) ^ 4 * (‖z₂ - z₁‖ / ‖z₃ - z₁‖)`. -/
theorem IsConformalDisk.norm_sub_div_bounds_of_ringModulus_ge {D A : Set ℂ} {F : ℂ → ℂ} {m : ℝ}
    {z₁ z₂ z₃ : ℂ} (hm : 0 < m) (hD : IsConformalDisk D) (hAD : A ⊆ D)
    (hmA : m ≤ ringModulus A) (hF : DifferentiableOn ℂ F D) (hinj : InjOn F D)
    (hz₁ : z₁ ∈ TauCeti.filledHull A \ A) (hz₂ : z₂ ∈ TauCeti.filledHull A \ A)
    (hz₃ : z₃ ∈ TauCeti.filledHull A \ A) (hz₃₁ : z₃ ≠ z₁) :
    ((1 - annulusHoleRadius m) / (1 + annulusHoleRadius m)) ^ 4 *
        (‖z₂ - z₁‖ / ‖z₃ - z₁‖) ≤ ‖F z₂ - F z₁‖ / ‖F z₃ - F z₁‖ ∧
      ‖F z₂ - F z₁‖ / ‖F z₃ - F z₁‖ ≤
        ((1 + annulusHoleRadius m) / (1 - annulusHoleRadius m)) ^ 4 *
          (‖z₂ - z₁‖ / ‖z₃ - z₁‖) := by
  let r := annulusHoleRadius m
  have hr : r ∈ Ioo (0 : ℝ) 1 := annulusHoleRadius_mem_Ioo hm
  obtain ⟨h2_low, h2_up⟩ := hD.norm_sub_bounds_of_ringModulus_ge hm hAD hmA hF hinj hz₁ hz₂
  obtain ⟨h3_low, h3_up⟩ := hD.norm_sub_bounds_of_ringModulus_ge hm hAD hmA hF hinj hz₁ hz₃
  have hz₁D : z₁ ∈ D := hD.filledHull_subset_of_subset hAD hz₁.1
  have hz₃D : z₃ ∈ D := hD.filledHull_subset_of_subset hAD hz₃.1
  have hF₃₁ : F z₃ ≠ F z₁ := fun heq ↦ hz₃₁ (hinj hz₃D hz₁D heq)
  have hF3_pos : 0 < ‖F z₃ - F z₁‖ := norm_sub_pos_iff.mpr hF₃₁
  have hz3_ne : ‖z₃ - z₁‖ ≠ 0 := (norm_sub_pos_iff.mpr hz₃₁).ne'
  have hr1_ne : 1 - r ≠ 0 := by linarith [hr.2]
  have hr2_ne : 1 + r ≠ 0 := by linarith [hr.1]
  constructor
  · rw [le_div_iff₀ hF3_pos]
    calc ((1 - r) / (1 + r)) ^ 4 * (‖z₂ - z₁‖ / ‖z₃ - z₁‖) * ‖F z₃ - F z₁‖
        ≤ ((1 - r) / (1 + r)) ^ 4 * (‖z₂ - z₁‖ / ‖z₃ - z₁‖) *
            (((1 + r) / (1 - r)) ^ 2 * ‖deriv F z₁‖ * ‖z₃ - z₁‖) :=
          mul_le_mul_of_nonneg_left h3_up (by positivity)
      _ = ((1 - r) / (1 + r)) ^ 2 * ‖deriv F z₁‖ * ‖z₂ - z₁‖ := by
          field_simp [hr1_ne, hr2_ne, hz3_ne]
      _ ≤ ‖F z₂ - F z₁‖ := h2_low
  · rw [div_le_iff₀ hF3_pos]
    calc ‖F z₂ - F z₁‖
        ≤ ((1 + r) / (1 - r)) ^ 2 * ‖deriv F z₁‖ * ‖z₂ - z₁‖ := h2_up
      _ = ((1 + r) / (1 - r)) ^ 4 * (‖z₂ - z₁‖ / ‖z₃ - z₁‖) *
            (((1 - r) / (1 + r)) ^ 2 * ‖deriv F z₁‖ * ‖z₃ - z₁‖) := by
          field_simp [hr1_ne, hr2_ne, hz3_ne]
      _ ≤ ((1 + r) / (1 - r)) ^ 4 * (‖z₂ - z₁‖ / ‖z₃ - z₁‖) * ‖F z₃ - F z₁‖ :=
          mul_le_mul_of_nonneg_left h3_low (by positivity)

/-- **Uniform Annulus-Controlled Koebe Distortion Package**: for every `m > 0`, there exists
`r ∈ (0, 1)` (witnessed by `annulusHoleRadius m`) such that every injective holomorphic map `F` on a
conformal disk `D` containing a conformal annulus `A ⊆ D` with `m ≤ ringModulus A` satisfies the
Koebe derivative, bi-Lipschitz difference-quotient, and quasisymmetry distortion bounds across
`TauCeti.filledHull A \ A`. -/
theorem exists_koebe_distortion_of_ringModulus_ge {m : ℝ} (hm : 0 < m) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∀ {D A : Set ℂ} {F : ℂ → ℂ},
      IsConformalDisk D → IsConformalAnnulus A → A ⊆ D → m ≤ ringModulus A →
      DifferentiableOn ℂ F D → InjOn F D →
      ∀ ⦃z₁⦄, z₁ ∈ TauCeti.filledHull A \ A →
      ∀ ⦃z₂⦄, z₂ ∈ TauCeti.filledHull A \ A →
        (((1 - r) / (1 + r)) ^ 4 * ‖deriv F z₁‖ ≤ ‖deriv F z₂‖ ∧
          ‖deriv F z₂‖ ≤ ((1 + r) / (1 - r)) ^ 4 * ‖deriv F z₁‖) ∧
        (((1 - r) / (1 + r)) ^ 2 * ‖deriv F z₁‖ * ‖z₂ - z₁‖ ≤ ‖F z₂ - F z₁‖ ∧
          ‖F z₂ - F z₁‖ ≤ ((1 + r) / (1 - r)) ^ 2 * ‖deriv F z₁‖ * ‖z₂ - z₁‖) ∧
        ∀ ⦃z₃⦄, z₃ ∈ TauCeti.filledHull A \ A → z₃ ≠ z₁ →
          ((1 - r) / (1 + r)) ^ 4 * (‖z₂ - z₁‖ / ‖z₃ - z₁‖) ≤
            ‖F z₂ - F z₁‖ / ‖F z₃ - F z₁‖ ∧
          ‖F z₂ - F z₁‖ / ‖F z₃ - F z₁‖ ≤
            ((1 + r) / (1 - r)) ^ 4 * (‖z₂ - z₁‖ / ‖z₃ - z₁‖) :=
  ⟨annulusHoleRadius m, annulusHoleRadius_mem_Ioo hm,
    fun hD _ hAD hmA hF hinj _ hz₁ _ hz₂ ↦
      ⟨hD.norm_deriv_bounds_of_ringModulus_ge hm hAD hmA hF hinj hz₁ hz₂,
       hD.norm_sub_bounds_of_ringModulus_ge hm hAD hmA hF hinj hz₁ hz₂,
       fun _ hz₃ hz₃₁ ↦ hD.norm_sub_div_bounds_of_ringModulus_ge hm hAD hmA hF hinj hz₁ hz₂ hz₃
         hz₃₁⟩⟩

/-! ### 3. Nested Conformal-Disk Enclosure and McMullen's Generalized Koebe Distortion -/

/-- **Nested Conformal-Disk Topological Enclosure Identity**: if `U` and `V` are conformal disks
such that `V \ closure U` is a conformal annulus, then
`TauCeti.filledHull (V \ closure U) \ (V \ closure U) = closure U`, `closure U ⊆ V`, and
`closure U` is compact. -/
theorem filledHull_sdiff_eq_closure_of_conformalDisk {U V : Set ℂ}
    (hU : IsConformalDisk U) (hV : IsConformalDisk V)
    (hA : IsConformalAnnulus (V \ closure U)) :
    TauCeti.filledHull (V \ closure U) \ (V \ closure U) = closure U ∧
      closure U ⊆ V ∧ IsCompact (closure U) := by
  let A := V \ closure U
  obtain ⟨r₁, r₂, g, hr₁, hr, hg⟩ := hA.exists_isBiholomorphicOn
  let ρ := (r₁ + r₂) / 2
  have hρ : ρ ∈ Ioo r₁ r₂ := ⟨by dsimp [ρ]; linarith, by dsimp [ρ]; linarith⟩
  obtain ⟨gd, gbij, -⟩ := isBiholomorphicOn_iff.mp hg
  let J := g '' sphere 0 ρ
  have hJA : J ⊆ A := (image_mono (sphere_subset_openAnnulusAt hρ)).trans gbij.image_eq.subset
  have hJ : TauCeti.IsJordanCurve J :=
    (TauCeti.isJordanCurve_sphere 0 (hr₁.trans hρ.1)).image
      (gd.continuousOn.mono (sphere_subset_openAnnulusAt hρ))
      (gbij.injOn.mono (sphere_subset_openAnnulusAt hρ))
  obtain ⟨u₀, hu₀⟩ := hU.nonempty
  have hclU_Jc : closure U ⊆ Jᶜ := fun z hz hzJ ↦ (hJA hzJ).2 hz
  have hcomp_sub : closure U ⊆ connectedComponentIn Jᶜ u₀ :=
    hU.isConnected.isPreconnected.closure.subset_connectedComponentIn (subset_closure hu₀) hclU_Jc
  have hcl_in : closure U ⊆ TauCeti.filledHull A \ A := by
    rcases hJ.connectedComponentIn_eq_filledHull_sdiff_or_compl (hclU_Jc (subset_closure hu₀))
      with h_in | h_out
    · intro z hz
      exact ⟨TauCeti.filledHull_mono hJA ((hcomp_sub.trans_eq h_in) hz).1, fun hzA ↦ hzA.2 hz⟩
    · exfalso
      obtain ⟨p, hp⟩ := hA.nonempty_filledHull_sdiff
      have hpV : p ∈ V := hV.filledHull_subset_of_subset sdiff_subset hp.1
      have hpJ : p ∈ TauCeti.filledHull J :=
        (mem_filledHull_conformalAnnulus_iff_sphere hr₁ hρ hg hp.2).mp hp.1
      have hp_clU : p ∈ closure U := by by_contra hnot; exact hp.2 ⟨hpV, hnot⟩
      exact (hcomp_sub.trans_eq h_out) hp_clU hpJ
  have h_eq : TauCeti.filledHull A \ A = closure U := by
    refine Subset.antisymm (fun p hp ↦ ?_) hcl_in
    have hpV : p ∈ V := hV.filledHull_subset_of_subset sdiff_subset hp.1
    by_contra hnot; exact hp.2 ⟨hpV, hnot⟩
  exact ⟨h_eq,
    fun z hz ↦ hV.filledHull_subset_of_subset sdiff_subset (hcl_in hz).1,
    h_eq ▸ hA.isCompact_filledHull_sdiff⟩

/-- If `U, V` are conformal disks and `V \ closure U` is a conformal annulus, then
`closure U ⊆ TauCeti.filledHull (V \ closure U) \ (V \ closure U)`. -/
theorem closure_subset_filledHull_sdiff_of_nested_conformalDisk {U V : Set ℂ}
    (hU : IsConformalDisk U) (hV : IsConformalDisk V)
    (hA : IsConformalAnnulus (V \ closure U)) :
    closure U ⊆ TauCeti.filledHull (V \ closure U) \ (V \ closure U) :=
  (filledHull_sdiff_eq_closure_of_conformalDisk hU hV hA).1.symm.subset

/-- If `U, V` are conformal disks and `V \ closure U` is a conformal annulus, then
`U ⊆ TauCeti.filledHull (V \ closure U) \ (V \ closure U)`. -/
theorem subset_filledHull_sdiff_of_nested_conformalDisk {U V : Set ℂ}
    (hU : IsConformalDisk U) (hV : IsConformalDisk V)
    (hA : IsConformalAnnulus (V \ closure U)) :
    U ⊆ TauCeti.filledHull (V \ closure U) \ (V \ closure U) :=
  subset_closure.trans (closure_subset_filledHull_sdiff_of_nested_conformalDisk hU hV hA)

/-- **McMullen's Generalized Koebe Derivative Distortion for Nested Conformal Disks**: if `U, V`
are conformal disks with `0 < m ≤ ringModulus (V \ closure U)` and `F` is holomorphic and injective
on `V`, then for `r = annulusHoleRadius m` and all `z₁, z₂ ∈ closure U`,
`((1 - r) / (1 + r)) ^ 4 * ‖deriv F z₁‖ ≤ ‖deriv F z₂‖ ≤
((1 + r) / (1 - r)) ^ 4 * ‖deriv F z₁‖`. -/
theorem norm_deriv_bounds_of_nested_conformalDisk {U V : Set ℂ} {F : ℂ → ℂ} {m : ℝ} {z₁ z₂ : ℂ}
    (hm : 0 < m) (hU : IsConformalDisk U) (hV : IsConformalDisk V)
    (hmA : m ≤ ringModulus (V \ closure U)) (hF : DifferentiableOn ℂ F V) (hinj : InjOn F V)
    (hz₁ : z₁ ∈ closure U) (hz₂ : z₂ ∈ closure U) :
    ((1 - annulusHoleRadius m) / (1 + annulusHoleRadius m)) ^ 4 * ‖deriv F z₁‖ ≤
        ‖deriv F z₂‖ ∧
      ‖deriv F z₂‖ ≤
        ((1 + annulusHoleRadius m) / (1 - annulusHoleRadius m)) ^ 4 * ‖deriv F z₁‖ := by
  have hsub := closure_subset_filledHull_sdiff_of_nested_conformalDisk hU hV
    (isConformalAnnulus_of_ringModulus_pos (hm.trans_le hmA))
  exact hV.norm_deriv_bounds_of_ringModulus_ge hm sdiff_subset hmA hF hinj (hsub hz₁) (hsub hz₂)

/-- **McMullen's Generalized Koebe Bi-Lipschitz Distortion for Nested Conformal Disks**: under the
hypotheses of `norm_deriv_bounds_of_nested_conformalDisk`, with `r = annulusHoleRadius m`,
`((1 - r) / (1 + r)) ^ 2 * ‖deriv F z₁‖ * ‖z₂ - z₁‖ ≤ ‖F z₂ - F z₁‖ ≤
((1 + r) / (1 - r)) ^ 2 * ‖deriv F z₁‖ * ‖z₂ - z₁‖`. -/
theorem norm_sub_bounds_of_nested_conformalDisk {U V : Set ℂ} {F : ℂ → ℂ} {m : ℝ} {z₁ z₂ : ℂ}
    (hm : 0 < m) (hU : IsConformalDisk U) (hV : IsConformalDisk V)
    (hmA : m ≤ ringModulus (V \ closure U)) (hF : DifferentiableOn ℂ F V) (hinj : InjOn F V)
    (hz₁ : z₁ ∈ closure U) (hz₂ : z₂ ∈ closure U) :
    ((1 - annulusHoleRadius m) / (1 + annulusHoleRadius m)) ^ 2 *
        ‖deriv F z₁‖ * ‖z₂ - z₁‖ ≤ ‖F z₂ - F z₁‖ ∧
      ‖F z₂ - F z₁‖ ≤
        ((1 + annulusHoleRadius m) / (1 - annulusHoleRadius m)) ^ 2 *
          ‖deriv F z₁‖ * ‖z₂ - z₁‖ := by
  have hsub := closure_subset_filledHull_sdiff_of_nested_conformalDisk hU hV
    (isConformalAnnulus_of_ringModulus_pos (hm.trans_le hmA))
  exact hV.norm_sub_bounds_of_ringModulus_ge hm sdiff_subset hmA hF hinj (hsub hz₁) (hsub hz₂)

/-- **McMullen's Uniform Koebe Distortion Theorem on Nested Conformal Disks**: for every `m > 0`,
there exists `K ≥ 1` such that whenever `U, V` are conformal disks with `closure U ⊆ V` and
`m ≤ ringModulus (V \ closure U)` and `F` is holomorphic and injective on `V`, both the derivative
ratio and difference-quotient bounds with constant `K` hold for all `z₁, z₂ ∈ closure U` (and hence
for all `z₁, z₂ ∈ U`). -/
theorem exists_koebe_distortion_of_nested_conformalDisk {m : ℝ} (hm : 0 < m) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {U V : Set ℂ} {F : ℂ → ℂ},
      IsConformalDisk U → IsConformalDisk V → closure U ⊆ V →
      m ≤ ringModulus (V \ closure U) → DifferentiableOn ℂ F V → InjOn F V →
      ∀ ⦃z₁⦄, z₁ ∈ closure U → ∀ ⦃z₂⦄, z₂ ∈ closure U →
        K⁻¹ * ‖deriv F z₁‖ ≤ ‖deriv F z₂‖ ∧ ‖deriv F z₂‖ ≤ K * ‖deriv F z₁‖ ∧
        K⁻¹ * ‖deriv F z₁‖ * ‖z₂ - z₁‖ ≤ ‖F z₂ - F z₁‖ ∧
        ‖F z₂ - F z₁‖ ≤ K * ‖deriv F z₁‖ * ‖z₂ - z₁‖ := by
  let r := annulusHoleRadius m
  have hr : r ∈ Ioo (0 : ℝ) 1 := annulusHoleRadius_mem_Ioo hm
  let q := (1 + r) / (1 - r)
  have hq_gt : 1 < q := (one_lt_div (by linarith [hr.2])).mpr (by linarith [hr.1])
  have hq_inv : q⁻¹ = (1 - r) / (1 + r) := inv_div _ _
  have hq_inv_le : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq_gt.le
  refine ⟨q ^ 4, one_le_pow₀ hq_gt.le, fun hU hV _ hmA hF hinj z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  obtain ⟨hd_low, hd_up⟩ := norm_deriv_bounds_of_nested_conformalDisk hm hU hV hmA hF hinj hz₁ hz₂
  obtain ⟨hs_low, hs_up⟩ := norm_sub_bounds_of_nested_conformalDisk hm hU hV hmA hF hinj hz₁ hz₂
  have hinv4 : (q ^ 4)⁻¹ = ((1 - r) / (1 + r)) ^ 4 := by rw [← inv_pow, hq_inv]
  have hinv4_le_2 : (q ^ 4)⁻¹ ≤ ((1 - r) / (1 + r)) ^ 2 := by
    rw [← inv_pow, ← hq_inv]
    exact pow_le_pow_of_le_one (by positivity) hq_inv_le (by omega)
  have h2_le_4 : q ^ 2 ≤ q ^ 4 := pow_le_pow_right₀ hq_gt.le (by omega)
  refine ⟨hinv4 ▸ hd_low, hd_up, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hinv4_le_2 (norm_nonneg _)) (norm_nonneg _)).trans hs_low
  · exact hs_up.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2_le_4 (norm_nonneg _)) (norm_nonneg _))

/-! ### 4. Schwarz Diameter Contraction Across Conformal Annuli -/

/-- **Schwarz Diameter Contraction**: if `D` is a conformal disk, `A ⊆ D` is a conformal annulus
with `m ≤ ringModulus A`, `E ⊆ TauCeti.filledHull A \ A`, and `F : ℂ → ℂ` is holomorphic on `D`
with bounded image `F '' D`, then
`Metric.diam (F '' E) ≤ annulusHoleRadius m * Metric.diam (F '' D)`.
When `m > 0`, `annulusHoleRadius m ∈ (0, 1)` gives strict interior diameter contraction. -/
theorem diam_image_le_of_ringModulus_ge {D A E : Set ℂ} {F : ℂ → ℂ} {m : ℝ}
    (hD : IsConformalDisk D) (hA : IsConformalAnnulus A) (hAD : A ⊆ D)
    (hmA : m ≤ ringModulus A) (hE : E ⊆ TauCeti.filledHull A \ A)
    (hF : DifferentiableOn ℂ F D) (hbdd : IsBounded (F '' D)) :
    Metric.diam (F '' E) ≤ annulusHoleRadius m * Metric.diam (F '' D) := by
  let r := annulusHoleRadius m
  let L := Metric.diam (F '' D)
  have hr_pos : 0 < r := annulusHoleRadius_pos m
  refine Metric.diam_le_of_forall_dist_le (mul_nonneg hr_pos.le Metric.diam_nonneg) ?_
  rintro _ ⟨z₂, hz₂E, rfl⟩ _ ⟨z₁, hz₁E, rfl⟩
  obtain ⟨hz₁D, _, ψ, w₂, hψd, hψbij, hψ0, hw₂_ball, hψw₂, hw₂_le⟩ :=
    exists_unitBall_inv_of_ringModulus_ge hD hA hAD hmA (hE hz₁E) (hE hz₂E)
  have hmaps : MapsTo (F ∘ ψ) (ball 0 1) (closedBall ((F ∘ ψ) 0) L) := fun ζ hζ ↦ by
    rw [mem_closedBall, Function.comp_apply, Function.comp_apply, hψ0]
    exact Metric.dist_le_diam_of_mem hbdd ⟨ψ ζ, hψbij.mapsTo hζ, rfl⟩ ⟨z₁, hz₁D, rfl⟩
  have hschwarz := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hF.comp hψd hψbij.mapsTo) hmaps
    hw₂_ball
  simp only [Function.comp_apply, hψ0, hψw₂, div_one, dist_zero_right] at hschwarz
  exact (hschwarz.trans (mul_le_mul_of_nonneg_left hw₂_le Metric.diam_nonneg)).trans_eq
    (mul_comm L r)

/-- **Euclidean Diameter Contraction Across Conformal Annuli**: for any bounded conformal disk `D`,
conformal annulus `A ⊆ D` with `m ≤ ringModulus A`, and `E ⊆ TauCeti.filledHull A \ A`,
`Metric.diam E ≤ annulusHoleRadius m * Metric.diam D`. -/
theorem diam_le_of_ringModulus_ge {D A E : Set ℂ} {m : ℝ}
    (hD : IsConformalDisk D) (hA : IsConformalAnnulus A) (hAD : A ⊆ D)
    (hmA : m ≤ ringModulus A) (hE : E ⊆ TauCeti.filledHull A \ A) (hbdd : IsBounded D) :
    Metric.diam E ≤ annulusHoleRadius m * Metric.diam D := by
  simpa using diam_image_le_of_ringModulus_ge hD hA hAD hmA hE differentiableOn_id
    (by simpa using hbdd)

end Complex
