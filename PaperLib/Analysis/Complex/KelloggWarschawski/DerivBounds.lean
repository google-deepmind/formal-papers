/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.KelloggWarschawski.Basic

import PaperLib.Analysis.Complex.KelloggWarschawski.Barrier
import PaperLib.Topology.JordanCurve.Enclosure
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
import TauCeti.Topology.Separation.InvFunOn

/-!
# Warschawski Uniform Conformal Derivative Bounds

Using the local $C^{1,\alpha}$ wedge geometry and harmonic barrier primitives from
`PaperLib.Analysis.Complex.KelloggWarschawski.Barrier`, this module proves:
1. Two-sided linear Green-function comparison $-\log|f^{-1}(w)| \asymp \mathrm{dist}(w, \partial D)$
   along inward boundary normals via the Laplacian comparison principle applied to
   $v_\pm(\zeta) = \mathrm{Im}\,\zeta \mp \sigma\,\mathrm{Re}((-i\zeta)^p)$.
2. **Warschawski's uniform derivative bounds** $0 < c \le |f'(z)| \le C$ throughout
   `Metric.ball 0 1` (`Complex.exists_deriv_bounds_of_isCkHolderJordanDomain`).

## Main declarations

* `Complex.exists_deriv_bounds_of_isCkHolderJordanDomain`: uniform derivative bounds
  $0 < c \le \|f'(z)\| \le C$ on `Metric.ball 0 1`.
-/

@[expose] public section

open Filter InnerProductSpace Laplacian Metric Real Set Topology
open scoped Real

namespace Complex

/-! ### Section 1: Elementary logarithm, frontier-distance, and harmonicity helpers -/

private lemma infDist_compl_eq_infDist_frontier {D : Set ℂ} (hJ : TauCeti.IsJordanDomain D)
    {w : ℂ} (hw : w ∈ D) : Metric.infDist w Dᶜ = Metric.infDist w (frontier D) := by
  have hfr_ne : (frontier D).Nonempty := hJ.isJordanCurve_frontier.nonempty
  have hfr_sub : frontier D ⊆ Dᶜ := fun z hz hzD ↦
    hz.2 (by rw [hJ.isOpen.interior_eq]; exact hzD)
  apply le_antisymm
  · exact Metric.infDist_le_infDist_of_subset hfr_sub hfr_ne
  · refine (Metric.le_infDist (hfr_ne.mono hfr_sub)).mpr fun ξ hξ ↦ ?_
    let s : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | (1 - t) • w + t • ξ ∈ D}
    have h0 : (0 : ℝ) ∈ s := ⟨⟨le_rfl, zero_le_one⟩, by simpa using hw⟩
    have hbdd : BddAbove s := ⟨1, fun t ht ↦ ht.1.2⟩
    let t₀ : ℝ := sSup s
    have ht₀_lo : 0 ≤ t₀ := le_csSup hbdd h0
    have ht₀_hi : t₀ ≤ 1 := csSup_le ⟨0, h0⟩ fun t ht ↦ ht.1.2
    let p : ℂ := (1 - t₀) • w + t₀ • ξ
    have hp_cl : p ∈ closure D := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hlt_wξ : 0 ≤ ‖ξ - w‖ := norm_nonneg _
      let η : ℝ := ε / (‖ξ - w‖ + 1)
      have hη_pos : 0 < η := by positivity
      obtain ⟨t, ht_s, ht_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ (sub_lt_self t₀ hη_pos)
      have ht_le : t ≤ t₀ := le_csSup hbdd ht_s
      refine ⟨(1 - t) • w + t • ξ, ht_s.2, ?_⟩
      have hdiff : p - ((1 - t) • w + t • ξ) = (t₀ - t) • (ξ - w) := by
        simp only [p, Complex.real_smul]; push_cast; ring
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_le)]
      have hsub_lt : t₀ - t < η := by linarith
      calc (t₀ - t) * ‖ξ - w‖ ≤ η * ‖ξ - w‖ :=
            mul_le_mul_of_nonneg_right hsub_lt.le hlt_wξ
        _ < η * (‖ξ - w‖ + 1) := mul_lt_mul_of_pos_left (by linarith) hη_pos
        _ = ε := by dsimp [η]; field_simp [(by positivity : (0 : ℝ) < ‖ξ - w‖ + 1).ne']
    have hp_not_D : p ∉ D := by
      intro hpD
      rcases eq_or_lt_of_le ht₀_hi with ht1 | hlt1
      · simp only [p, ht1, sub_self, zero_smul, one_smul, zero_add] at hpD
        exact hξ hpD
      · have hcont : Continuous (fun t : ℝ ↦ (1 - t) • w + t • ξ) := by fun_prop
        have hopen_pre : IsOpen ((fun t : ℝ ↦ (1 - t) • w + t • ξ) ⁻¹' D) :=
          hJ.isOpen.preimage hcont
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hopen_pre t₀ hpD
        let t₁ : ℝ := min 1 (t₀ + δ / 2)
        have ht₁_gt : t₀ < t₁ := lt_min hlt1 (by linarith)
        have ht₁_mem : t₁ ∈ s := ⟨⟨ht₀_lo.trans ht₁_gt.le, min_le_left _ _⟩,
          hδ (by
            rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
            have : t₁ ≤ t₀ + δ / 2 := min_le_right _ _
            linarith)⟩
        exact not_lt_of_ge (le_csSup hbdd ht₁_mem) ht₁_gt
    have hp_fr : p ∈ frontier D :=
      ⟨hp_cl, fun hp_int ↦ hp_not_D (by rwa [hJ.isOpen.interior_eq] at hp_int)⟩
    have hwp : dist w p ≤ dist w ξ := by
      have hdiff : w - p = t₀ • (w - ξ) := by simp only [p, Complex.real_smul]; push_cast; ring
      rw [dist_eq_norm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg ht₀_lo]
      exact mul_le_of_le_one_left (norm_nonneg _) ht₀_hi
    exact (Metric.infDist_le_dist_of_mem hp_fr).trans hwp

private lemma infDist_frontier_pos_of_mem {D : Set ℂ} (hJ : TauCeti.IsJordanDomain D)
    {w : ℂ} (hw : w ∈ D) : 0 < Metric.infDist w (frontier D) := by
  have hfr_ne : (frontier D).Nonempty := hJ.frontier_nonempty
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ.isOpen w hw
  have hle : ε ≤ Metric.infDist w (frontier D) :=
    (Metric.le_infDist hfr_ne).mpr fun ξ hξ ↦ by
      by_contra hlt; push Not at hlt
      rw [dist_comm] at hlt
      exact hξ.2 (by rw [hJ.isOpen.interior_eq]; exact hball (mem_ball.mpr hlt))
  linarith

private lemma log_norm_comparison {x : ℝ} (hx_pos : 0 < x) (hx_le : x ≤ 1) :
    1 - x ≤ -Real.log x ∧ (1 / 2 ≤ x → -Real.log x ≤ 2 * (1 - x)) := by
  refine ⟨by linarith [Real.log_le_sub_one_of_pos hx_pos], fun hx_half ↦ ?_⟩
  have hinv_pos : 0 < x⁻¹ := inv_pos.mpr hx_pos
  have h1 : Real.log (x⁻¹) ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos hinv_pos
  rw [Real.log_inv] at h1
  have h2 : x⁻¹ - 1 = (1 - x) / x := by field_simp [hx_pos.ne']
  have h3 : (1 - x) / x ≤ 2 * (1 - x) := by
    rw [div_le_iff₀ hx_pos]
    have : 0 ≤ 1 - x := by linarith
    nlinarith
  linarith

private noncomputable def unitMulLIE (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  have hu_ne : u ≠ 0 := norm_pos_iff.mp (by linarith)
  { toFun := fun z ↦ u * z
    invFun := fun z ↦ u⁻¹ * z
    left_inv := fun z ↦ by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hu_ne, one_mul]
    right_inv := fun z ↦ by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul]
    map_add' := fun x y ↦ mul_add u x y
    map_smul' := fun r x ↦ by simp [Complex.real_smul, mul_left_comm]
    norm_map' := fun x ↦ by change ‖u * x‖ = ‖x‖; rw [norm_mul, hu, one_mul] }

private lemma harmonicAt_comp_unit_sub {h : ℂ → ℝ} {u w₀ w : ℂ} (hu : ‖u‖ = 1)
    (hh : HarmonicAt h (u * (w - w₀))) : HarmonicAt (fun ξ : ℂ ↦ h (u * (ξ - w₀))) w := by
  let l := unitMulLIE u hu
  have hl : HarmonicAt (fun ξ : ℂ ↦ h (l ξ)) (w - w₀) :=
    (TauCeti.harmonicAt_comp_linearIsometryEquiv_right_iff l).mpr hh
  have htr : HarmonicAt (fun ξ : ℂ ↦ h (l (ξ + (-w₀)))) w :=
    TauCeti.harmonicAt_comp_add_right_iff.mpr (by simpa [sub_eq_add_neg] using hl)
  exact (harmonicAt_congr_nhds (Filter.Eventually.of_forall fun ξ ↦ by
    simp [l, unitMulLIE, sub_eq_add_neg])).mp htr

private lemma le_of_harmonicOnNhd_le_frontier {K : Set ℂ} (hK : IsCompact K)
    {f g : ℂ → ℝ} (hfc : ContinuousOn f K) (hgc : ContinuousOn g K)
    (hfh : HarmonicOnNhd f (interior K)) (hgh : HarmonicOnNhd g (interior K))
    (hbdry : ∀ x ∈ frontier K, f x ≤ g x) :
    ∀ x ∈ K, f x ≤ g x :=
  TauCeti.le_of_laplacian_le_of_le_frontier hK hfc hgc
    (fun x hx ↦ (hfh x hx).1) (fun x hx ↦ (hgh x hx).1)
    (fun x hx ↦ by
      have h1 : Δ f x = 0 := by simpa using (hfh x hx).2.self_of_nhds
      have h2 : Δ g x = 0 := by simpa using (hgh x hx).2.self_of_nhds
      rw [h1, h2])
    (fun x hx ↦ hbdry x hx)

/-! ### Section 2: Warschawski barrier estimates on local wedges -/

private lemma warschawski_upper_barrier_props {α p a δ σ A r_star : ℝ}
    (hα0 : 0 < α) (hp_pos : 0 < p) (hp1 : 1 < p) (hp_lt : p < 1 + α) (ha_pos : 0 < a)
    (hσ_def : σ = 4 * A / a) (hA_pos : 0 < A) (hδ_pos : 0 < δ)
    (hcos : ∀ z : ℂ, z ≠ 0 → |z.im| ≤ δ * ‖z‖ →
      -Complex.I * z ∈ Complex.slitPlane ∧
      ((-Complex.I * z) ^ (p : ℂ)).re ≤ -(a / 2) * ‖z‖ ^ p)
    (hr_pos : 0 < r_star) (hr_le1 : r_star ≤ 1 / 2)
    (hr_A : A * r_star ^ α ≤ δ / 2)
    (hr_p : σ * r_star ^ (p - 1) ≤ δ / 2) :
    let vPlus : ℂ → ℝ := fun ζ ↦ ζ.im - σ * (((-Complex.I * ζ) ^ (p : ℂ)).re)
    let c_sph : ℝ := min ((δ / 2) * r_star) (A * r_star ^ p)
    0 < c_sph ∧
      (∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ ≤ r_star → -A * |ζ.re| ^ (1 + α) ≤ ζ.im →
        -Complex.I * ζ ∈ Complex.slitPlane ∧
        0 ≤ vPlus ζ ∧ (‖ζ‖ = r_star → c_sph ≤ vPlus ζ)) ∧
      (∀ y : ℝ, 0 < y → vPlus ((y : ℂ) * Complex.I) ≤ y) := by
  intro vPlus c_sph
  have hσ_pos : 0 < σ := by rw [hσ_def]; positivity
  refine ⟨lt_min (by positivity) (by positivity), ⟨?_, ?_⟩⟩
  · intro ζ hζ0 hζ_le him_ge
    have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
    have hζ_le1 : ‖ζ‖ ≤ 1 := hζ_le.trans (hr_le1.trans (by norm_num))
    by_cases hcone : |ζ.im| ≤ δ * ‖ζ‖
    · obtain ⟨hslit, hre_le⟩ := hcos ζ hζ0 hcone
      have hre_ge_im : -A * ‖ζ‖ ^ p ≤ ζ.im := by
        have h1 : |ζ.re| ≤ ‖ζ‖ := Complex.abs_re_le_norm ζ
        have h2 : |ζ.re| ^ (1 + α) ≤ ‖ζ‖ ^ (1 + α) :=
          Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
        have h3 : ‖ζ‖ ^ (1 + α) ≤ ‖ζ‖ ^ p :=
          Real.rpow_le_rpow_of_exponent_ge hζ_pos hζ_le1 hp_lt.le
        nlinarith [him_ge]
      have hvp_ge : A * ‖ζ‖ ^ p ≤ vPlus ζ := by
        have h1 : σ * (a / 2) = 2 * A := by rw [hσ_def]; field_simp [ha_pos.ne']; ring
        have h2 : 2 * A * ‖ζ‖ ^ p ≤ -σ * (((-Complex.I * ζ) ^ (p : ℂ)).re) := by
          have hmul := mul_le_mul_of_nonneg_left hre_le hσ_pos.le
          have hrhs : σ * (-(a / 2) * ‖ζ‖ ^ p) = -(2 * A * ‖ζ‖ ^ p) := by
            calc σ * (-(a / 2) * ‖ζ‖ ^ p) = -(σ * (a / 2)) * ‖ζ‖ ^ p := by ring
              _ = -(2 * A * ‖ζ‖ ^ p) := by rw [h1]; ring
          rw [hrhs] at hmul; linarith
        dsimp [vPlus]; linarith
      exact ⟨hslit, le_trans (by positivity) hvp_ge, fun hnorm_eq ↦ by
        rw [hnorm_eq] at hvp_ge; exact (min_le_right _ _).trans hvp_ge⟩
    · push Not at hcone
      have him_pos : δ * ‖ζ‖ < ζ.im := by
        rcases le_or_gt 0 ζ.im with h0 | hneg
        · rwa [abs_of_nonneg h0] at hcone
        · exfalso
          rw [abs_of_neg hneg] at hcone
          have h1 : |ζ.re| ^ (1 + α) ≤ ‖ζ‖ ^ (1 + α) :=
            Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_re_le_norm ζ) (by linarith)
          have h2 : A * ‖ζ‖ ^ (1 + α) = (A * ‖ζ‖ ^ α) * ‖ζ‖ := by
            rw [Real.rpow_add hζ_pos, Real.rpow_one]; ring
          have h3 : A * ‖ζ‖ ^ α ≤ δ / 2 :=
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hζ_pos.le hζ_le hα0.le) hA_pos.le).trans
              hr_A
          have h4 : -ζ.im ≤ (δ / 2) * ‖ζ‖ := by
            calc -ζ.im ≤ A * |ζ.re| ^ (1 + α) := by linarith
              _ ≤ A * ‖ζ‖ ^ (1 + α) := mul_le_mul_of_nonneg_left h1 hA_pos.le
              _ = (A * ‖ζ‖ ^ α) * ‖ζ‖ := h2
              _ ≤ (δ / 2) * ‖ζ‖ := mul_le_mul_of_nonneg_right h3 hζ_pos.le
          linarith [mul_pos hδ_pos hζ_pos]
      have hslit : -Complex.I * ζ ∈ Complex.slitPlane := by
        left; simp; linarith [mul_pos hδ_pos hζ_pos]
      have habs_cpow : σ * |((-Complex.I * ζ) ^ (p : ℂ)).re| ≤ (δ / 2) * ‖ζ‖ := by
        have h1 := abs_re_cpow_neg_I_mul_le p hp_pos ζ
        have hp_split : ‖ζ‖ ^ p = ‖ζ‖ ^ (p - 1) * ‖ζ‖ := by
          rw [← Real.rpow_add_one hζ_pos.ne']; ring_nf
        have hp_le : σ * ‖ζ‖ ^ (p - 1) ≤ δ / 2 :=
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hζ_pos.le hζ_le (by linarith : 0 ≤ p - 1))
            hσ_pos.le).trans hr_p
        calc σ * |((-Complex.I * ζ) ^ (p : ℂ)).re| ≤ σ * ‖ζ‖ ^ p :=
              mul_le_mul_of_nonneg_left h1 hσ_pos.le
          _ = (σ * ‖ζ‖ ^ (p - 1)) * ‖ζ‖ := by rw [hp_split]; ring
          _ ≤ (δ / 2) * ‖ζ‖ := mul_le_mul_of_nonneg_right hp_le hζ_pos.le
      have hvp_ge : (δ / 2) * ‖ζ‖ ≤ vPlus ζ := by
        have := le_abs_self (((-Complex.I * ζ) ^ (p : ℂ)).re)
        dsimp [vPlus]; nlinarith
      exact ⟨hslit, le_trans (by positivity) hvp_ge, fun hnorm_eq ↦ by
        rw [hnorm_eq] at hvp_ge; exact (min_le_left _ _).trans hvp_ge⟩
  · intro y hy
    have hmul : -Complex.I * ((y : ℂ) * Complex.I) = (y : ℂ) := by
      calc -Complex.I * ((y : ℂ) * Complex.I) = -(Complex.I * Complex.I) * (y : ℂ) := by ring
        _ = (y : ℂ) := by rw [Complex.I_mul_I, neg_neg, one_mul]
    have hcpow : ((y : ℂ) ^ (p : ℂ)).re = y ^ p := by
      rw [← Complex.ofReal_cpow hy.le, Complex.ofReal_re]
    have hpos_pow : 0 ≤ σ * y ^ p := mul_nonneg hσ_pos.le (Real.rpow_nonneg hy.le p)
    dsimp [vPlus]
    rw [hmul, hcpow]
    have him : ((y : ℂ) * Complex.I).im = y := by simp
    linarith

private lemma warschawski_lower_barrier_props {α p a δ σ A r_star : ℝ}
    (hp_pos : 0 < p) (hp1 : 1 < p) (hp_lt : p < 1 + α) (ha_pos : 0 < a)
    (hσ_def : σ = 4 * A / a) (hA_pos : 0 < A) (hδ_pos : 0 < δ)
    (hcos : ∀ z : ℂ, z ≠ 0 → |z.im| ≤ δ * ‖z‖ →
      -Complex.I * z ∈ Complex.slitPlane ∧
      ((-Complex.I * z) ^ (p : ℂ)).re ≤ -(a / 2) * ‖z‖ ^ p)
    (hr_le1 : r_star ≤ 1 / 2)
    (hr_A2 : 2 * A * r_star ^ α ≤ δ / 2)
    (hr_p : σ * r_star ^ (p - 1) ≤ 1 / 2) :
    let vMinus : ℂ → ℝ := fun ζ ↦ ζ.im + σ * (((-Complex.I * ζ) ^ (p : ℂ)).re)
    (∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ ≤ r_star → 2 * A * |ζ.re| ^ (1 + α) ≤ ζ.im →
      -Complex.I * ζ ∈ Complex.slitPlane ∧ vMinus ζ ≤ (3 / 2) * r_star ∧
      (ζ.im = 2 * A * |ζ.re| ^ (1 + α) → vMinus ζ ≤ 0)) ∧
    (∀ y : ℝ, 0 < y → y ≤ vMinus ((y : ℂ) * Complex.I)) := by
  intro vMinus
  have hσ_pos : 0 < σ := by rw [hσ_def]; positivity
  have hα0 : 0 < α := by linarith
  refine ⟨?_, ?_⟩
  · intro ζ hζ0 hζ_le him_ge
    have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
    have hζ_le1 : ‖ζ‖ ≤ 1 := hζ_le.trans (hr_le1.trans (by norm_num))
    have him_nonneg : 0 ≤ ζ.im := le_trans (by positivity) him_ge
    have hslit : -Complex.I * ζ ∈ Complex.slitPlane := by
      rcases eq_or_lt_of_le him_nonneg with him0 | him_pos'
      · have hre_ne : ζ.re ≠ 0 := fun hr0 ↦ hζ0 (Complex.ext hr0 him0.symm)
        right; simp [hre_ne]
      · left; simpa using him_pos'
    have hvm_hi : vMinus ζ ≤ (3 / 2) * r_star := by
      have h1 := abs_re_cpow_neg_I_mul_le p hp_pos ζ
      have hp_split : ‖ζ‖ ^ p = ‖ζ‖ ^ (p - 1) * ‖ζ‖ := by
        rw [← Real.rpow_add_one hζ_pos.ne']; ring_nf
      have hp_le : σ * ‖ζ‖ ^ (p - 1) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hζ_pos.le hζ_le (by linarith : 0 ≤ p - 1)) hσ_pos.le).trans hr_p
      have h2 : σ * (((-Complex.I * ζ) ^ (p : ℂ)).re) ≤ (1 / 2) * ‖ζ‖ := by
        calc σ * (((-Complex.I * ζ) ^ (p : ℂ)).re)
            ≤ σ * |((-Complex.I * ζ) ^ (p : ℂ)).re| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hσ_pos.le
          _ ≤ σ * ‖ζ‖ ^ p := mul_le_mul_of_nonneg_left h1 hσ_pos.le
          _ = (σ * ‖ζ‖ ^ (p - 1)) * ‖ζ‖ := by rw [hp_split]; ring
          _ ≤ (1 / 2) * ‖ζ‖ := mul_le_mul_of_nonneg_right hp_le hζ_pos.le
      have him_le_norm : ζ.im ≤ ‖ζ‖ := (le_abs_self _).trans (Complex.abs_im_le_norm ζ)
      dsimp [vMinus]; linarith
    refine ⟨hslit, hvm_hi, fun him_eq ↦ ?_⟩
    have hcone : |ζ.im| ≤ δ * ‖ζ‖ := by
      rw [abs_of_nonneg him_nonneg, him_eq]
      have h1 : |ζ.re| ^ (1 + α) ≤ ‖ζ‖ ^ (1 + α) :=
        Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_re_le_norm ζ) (by linarith)
      have h2 : 2 * A * ‖ζ‖ ^ (1 + α) = (2 * A * ‖ζ‖ ^ α) * ‖ζ‖ := by
        rw [Real.rpow_add hζ_pos, Real.rpow_one]; ring
      have h3 : 2 * A * ‖ζ‖ ^ α ≤ δ / 2 :=
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hζ_pos.le hζ_le hα0.le)
          (by positivity)).trans hr_A2
      calc 2 * A * |ζ.re| ^ (1 + α) ≤ 2 * A * ‖ζ‖ ^ (1 + α) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 * A * ‖ζ‖ ^ α) * ‖ζ‖ := h2
        _ ≤ (δ / 2) * ‖ζ‖ := mul_le_mul_of_nonneg_right h3 hζ_pos.le
        _ ≤ δ * ‖ζ‖ := mul_le_mul_of_nonneg_right (by linarith) hζ_pos.le
    obtain ⟨_, hre_le⟩ := hcos ζ hζ0 hcone
    have h1 : σ * (a / 2) = 2 * A := by rw [hσ_def]; field_simp [ha_pos.ne']; ring
    have h2 : σ * (((-Complex.I * ζ) ^ (p : ℂ)).re) ≤ -2 * A * ‖ζ‖ ^ p := by
      have hmul := mul_le_mul_of_nonneg_left hre_le hσ_pos.le
      have hrhs : σ * (-(a / 2) * ‖ζ‖ ^ p) = -2 * A * ‖ζ‖ ^ p := by
        calc σ * (-(a / 2) * ‖ζ‖ ^ p) = -(σ * (a / 2)) * ‖ζ‖ ^ p := by ring
          _ = -2 * A * ‖ζ‖ ^ p := by rw [h1]; ring
      rwa [hrhs] at hmul
    have h3 : 2 * A * |ζ.re| ^ (1 + α) ≤ 2 * A * ‖ζ‖ ^ p := by
      have ha1 : |ζ.re| ^ (1 + α) ≤ ‖ζ‖ ^ (1 + α) :=
        Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_re_le_norm ζ) (by linarith)
      have ha2 : ‖ζ‖ ^ (1 + α) ≤ ‖ζ‖ ^ p :=
        Real.rpow_le_rpow_of_exponent_ge hζ_pos hζ_le1 hp_lt.le
      exact mul_le_mul_of_nonneg_left (ha1.trans ha2) (by positivity)
    dsimp [vMinus]; linarith
  · intro y hy
    have hmul : -Complex.I * ((y : ℂ) * Complex.I) = (y : ℂ) := by
      calc -Complex.I * ((y : ℂ) * Complex.I) = -(Complex.I * Complex.I) * (y : ℂ) := by ring
        _ = (y : ℂ) := by rw [Complex.I_mul_I, neg_neg, one_mul]
    have hcpow : ((y : ℂ) ^ (p : ℂ)).re = y ^ p := by
      rw [← Complex.ofReal_cpow hy.le, Complex.ofReal_re]
    have hpos_pow : 0 ≤ σ * y ^ p := mul_nonneg hσ_pos.le (Real.rpow_nonneg hy.le p)
    dsimp [vMinus]
    rw [hmul, hcpow]
    have him : ((y : ℂ) * Complex.I).im = y := by simp
    linarith

private lemma upper_wedge_arc_infDist_lower_bound {α r₀ A r_star : ℝ} {D : Set ℂ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hfr_ne : (frontier D).Nonempty)
    (hA_pos : 0 < A) (hr_pos : 0 < r_star) (hr_lt : r_star < r₀ / 2)
    (hr_A : 2 * A * r_star ^ α ≤ 1 / 2)
    {w₀ u : ℂ} (hu : ‖u‖ = 1)
    (hbdry : ∀ ξ ∈ frontier D, ‖ξ - w₀‖ < r₀ →
      |(u * (ξ - w₀)).im| ≤ A * |(u * (ξ - w₀)).re| ^ (1 + α))
    {ζ : ℂ} (hζ_norm : ‖ζ‖ = r_star) (hζ_im : 2 * A * |ζ.re| ^ (1 + α) ≤ ζ.im) :
    min (r_star / 16) ((A / 2) * (r_star / 2) ^ (1 + α)) ≤
      Metric.infDist (w₀ + u⁻¹ * ζ) (frontier D) := by
  have hu_ne : u ≠ 0 := norm_pos_iff.mp (by linarith)
  refine (Metric.le_infDist hfr_ne).mpr fun ξ hξ ↦ ?_
  by_cases hfar : r_star / 2 ≤ dist (w₀ + u⁻¹ * ζ) ξ
  · exact (min_le_left _ _).trans (by linarith)
  · push Not at hfar
    have hξ_r0 : ‖ξ - w₀‖ < r₀ := by
      have h1 : ‖ξ - (w₀ + u⁻¹ * ζ)‖ < r_star / 2 := by rwa [dist_comm, dist_eq_norm] at hfar
      have h2 : ‖(w₀ + u⁻¹ * ζ) - w₀‖ = r_star := by
        rw [add_sub_cancel_left, norm_mul, norm_inv, hu, inv_one, one_mul, hζ_norm]
      have h3 := norm_add_le (ξ - (w₀ + u⁻¹ * ζ)) ((w₀ + u⁻¹ * ζ) - w₀)
      rw [sub_add_sub_cancel] at h3
      linarith
    set η : ℂ := u * (ξ - w₀)
    have hη_im : |η.im| ≤ A * |η.re| ^ (1 + α) := hbdry ξ hξ hξ_r0
    have hdist_eq : dist (w₀ + u⁻¹ * ζ) ξ = ‖ζ - η‖ := by
      rw [dist_eq_norm]
      have : u * ((w₀ + u⁻¹ * ζ) - ξ) = ζ - η := by
        simp only [η, show (w₀ + u⁻¹ * ζ) - ξ = u⁻¹ * ζ - (ξ - w₀) by ring, mul_sub,
          ← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul]
      rw [← this, norm_mul, hu, one_mul]
    rw [hdist_eq]
    by_cases hre_big : r_star / 2 ≤ |ζ.re|
    · by_cases hclose_re : |ζ.re - η.re| ≤ |ζ.re| / 8
      · have hη_re_le : |η.re| ≤ (9 / 8 : ℝ) * |ζ.re| := by
          have := abs_sub_abs_le_abs_sub η.re ζ.re
          rw [abs_sub_comm] at this; linarith
        have h98_pow : ((9 / 8 : ℝ)) ^ (1 + α) ≤ 3 / 2 := by
          have hle2 : (9 / 8 : ℝ) ^ (1 + α) ≤ (9 / 8 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          have h2eq : (9 / 8 : ℝ) ^ (2 : ℝ) = 81 / 64 := by norm_num
          linarith
        have hη_im_hi : η.im ≤ (3 / 2) * A * |ζ.re| ^ (1 + α) := by
          calc η.im ≤ |η.im| := le_abs_self _
            _ ≤ A * |η.re| ^ (1 + α) := hη_im
            _ ≤ A * (((9 / 8 : ℝ) * |ζ.re|) ^ (1 + α)) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (abs_nonneg _) hη_re_le (by linarith)) hA_pos.le
            _ = A * ((9 / 8 : ℝ) ^ (1 + α) * |ζ.re| ^ (1 + α)) := by
                rw [Real.mul_rpow (by norm_num) (abs_nonneg _)]
            _ ≤ A * ((3 / 2 : ℝ) * |ζ.re| ^ (1 + α)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right h98_pow (Real.rpow_nonneg (abs_nonneg _) _))
                  hA_pos.le
            _ = (3 / 2) * A * |ζ.re| ^ (1 + α) := by ring
        have hgap_im : (A / 2) * (r_star / 2) ^ (1 + α) ≤ ζ.im - η.im := by
          have hr_pow : (r_star / 2) ^ (1 + α) ≤ |ζ.re| ^ (1 + α) :=
            Real.rpow_le_rpow (by positivity) hre_big (by linarith)
          have : (A / 2) * (r_star / 2) ^ (1 + α) ≤ (A / 2) * |ζ.re| ^ (1 + α) :=
            mul_le_mul_of_nonneg_left hr_pow (by positivity)
          linarith
        exact (min_le_right _ _).trans (hgap_im.trans ((le_abs_self _).trans
          (by simpa [sub_im] using Complex.abs_im_le_norm (ζ - η))))
      · push Not at hclose_re
        have hgap_re : r_star / 16 ≤ |ζ.re - η.re| := by linarith
        exact (min_le_left _ _).trans (hgap_re.trans
          (by simpa [sub_re] using Complex.abs_re_le_norm (ζ - η)))
    · push Not at hre_big
      have him_sq : (3 / 4 : ℝ) * r_star ^ 2 ≤ ζ.im ^ 2 := by
        have hsq : ζ.re ^ 2 + ζ.im ^ 2 = r_star ^ 2 := by
          rw [← hζ_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have hre_sq : ζ.re ^ 2 < (r_star / 2) ^ 2 := by
          have := mul_self_lt_mul_self (abs_nonneg ζ.re) hre_big
          simpa [sq, sq_abs] using this
        nlinarith
      have him_ge_half : r_star / 2 ≤ ζ.im := by
        have him_nonneg : 0 ≤ ζ.im := le_trans (by positivity) hζ_im
        nlinarith [sq_nonneg (ζ.im - r_star / 2)]
      have hη_re_lt : |η.re| ≤ r_star := by
        have h1 : |η.re - ζ.re| ≤ ‖ζ - η‖ := by
          rw [abs_sub_comm]; simpa [sub_re] using Complex.abs_re_le_norm (ζ - η)
        have h2 : ‖ζ - η‖ < r_star / 2 := by rwa [← hdist_eq]
        have h3 := abs_sub_abs_le_abs_sub η.re ζ.re
        linarith
      have hη_im_le : η.im ≤ r_star / 4 := by
        have h1 : A * r_star ^ (1 + α) ≤ r_star / 4 := by
          have hp : r_star ^ (1 + α) = r_star ^ α * r_star := by
            rw [Real.rpow_add hr_pos, Real.rpow_one, mul_comm]
          calc A * r_star ^ (1 + α) = (A * r_star ^ α) * r_star := by rw [hp]; ring
            _ ≤ (1 / 4) * r_star := mul_le_mul_of_nonneg_right (by linarith) hr_pos.le
            _ = r_star / 4 := by ring
        calc η.im ≤ |η.im| := le_abs_self _
          _ ≤ A * |η.re| ^ (1 + α) := hη_im
          _ ≤ A * r_star ^ (1 + α) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (abs_nonneg _) hη_re_lt (by linarith)) hA_pos.le
          _ ≤ r_star / 4 := h1
      have hgap : r_star / 16 ≤ ζ.im - η.im := by linarith
      exact (min_le_left _ _).trans (hgap.trans ((le_abs_self _).trans
        (by simpa [sub_im] using Complex.abs_im_le_norm (ζ - η))))

/-! ### Section 3: Warschawski uniform derivative bounds -/

private lemma exists_green_upper_bound_near_boundary {α : ℝ} {D : Set ℂ} {f g : ℂ → ℂ}
    (hα0 : 0 < α) (hD : IsCkHolderJordanDomain 1 α D)
    (hfc : ContinuousOn f (closedBall (0 : ℂ) 1)) (hfd : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfbij : BijOn f (ball (0 : ℂ) 1) D)
    (hgc : ContinuousOn g (closure D)) (hgd : DifferentiableOn ℂ g D)
    (hleft : LeftInvOn g f (closedBall (0 : ℂ) 1)) (hright : RightInvOn g f (closure D)) :
    ∃ r_star > 0, ∃ M_up > 0, ∀ w ∈ D, Metric.infDist w (frontier D) < r_star →
      -Real.log ‖g w‖ ≤ M_up * Metric.infDist w (frontier D) := by
  have hJ := hD.isJordanDomain
  have hfr_ne : (frontier D).Nonempty := hJ.frontier_nonempty
  obtain ⟨r₀, hr₀_pos, A, hA_pos, hwedge⟩ := exists_local_wedge_of_isCkHolderJordanDomain hα0 hD
  let p : ℝ := 1 + min (α / 2) (1 / 4)
  have hp1 : 1 < p := by dsimp [p]; linarith [lt_min (half_pos hα0) (by norm_num : (0 : ℝ) < 1 / 4)]
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hp54 : p ≤ 5 / 4 := by dsimp [p]; linarith [min_le_right (α / 2) (1 / 4)]
  have hp_lt : p < 1 + α := by dsimp [p]; linarith [min_le_left (α / 2) (1 / 4)]
  obtain ⟨ha_pos, δ, hδ_pos, _, hcos⟩ := warschawski_cos_bound hp1 hp54
  let a : ℝ := -Real.cos (p * (Real.pi / 2))
  let σ : ℝ := 4 * A / a
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  let r_star : ℝ := min (min (r₀ / 4) (1 / 2))
    (min ((δ / (2 * A)) ^ (1 / α)) ((δ / (2 * σ)) ^ (1 / (p - 1))))
  have hr_pos : 0 < r_star := lt_min (lt_min (by positivity) (by norm_num))
    (lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _))
  have hr_le_r0 : r_star ≤ r₀ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hr_le1 : r_star ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hr_A : A * r_star ^ α ≤ δ / 2 := by
    have h1 : r_star ^ α ≤ δ / (2 * A) := by
      calc r_star ^ α ≤ ((δ / (2 * A)) ^ (1 / α)) ^ α :=
            Real.rpow_le_rpow hr_pos.le ((min_le_right _ _).trans (min_le_left _ _)) hα0.le
        _ = δ / (2 * A) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one]
    calc A * r_star ^ α ≤ A * (δ / (2 * A)) := mul_le_mul_of_nonneg_left h1 hA_pos.le
      _ = δ / 2 := by field_simp [hA_pos.ne']
  have hr_p : σ * r_star ^ (p - 1) ≤ δ / 2 := by
    have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
    have h1 : r_star ^ (p - 1) ≤ δ / (2 * σ) := by
      calc r_star ^ (p - 1) ≤ ((δ / (2 * σ)) ^ (1 / (p - 1))) ^ (p - 1) :=
            Real.rpow_le_rpow hr_pos.le ((min_le_right _ _).trans (min_le_right _ _)) hp1_pos.le
        _ = δ / (2 * σ) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp1_pos.ne', Real.rpow_one]
    calc σ * r_star ^ (p - 1) ≤ σ * (δ / (2 * σ)) := mul_le_mul_of_nonneg_left h1 hσ_pos.le
      _ = δ / 2 := by field_simp [hσ_pos.ne']
  let vPlus : ℂ → ℝ := fun ζ ↦ ζ.im - σ * (((-Complex.I * ζ) ^ (p : ℂ)).re)
  let w_ctr : ℂ := f 0
  have hw_ctr_D : w_ctr ∈ D := hfbij.mapsTo (mem_ball_self one_pos)
  have hdist_ctr_pos : 0 < Metric.infDist w_ctr (frontier D) :=
    infDist_frontier_pos_of_mem hJ hw_ctr_D
  let d₀ : ℝ := Metric.infDist w_ctr (frontier D) / 2
  have hd₀_pos : 0 < d₀ := half_pos hdist_ctr_pos
  have hK₀_comp : IsCompact (closure D \ ball w_ctr d₀) := hJ.isCompact_closure.diff isOpen_ball
  have hK₀_ne : ∀ w ∈ closure D \ ball w_ctr d₀, g w ≠ 0 := fun w hw hg0 ↦ by
    have hw_eq : w = w_ctr := by
      calc w = f (g w) := (hright hw.1).symm
        _ = f 0 := by rw [hg0]
    exact hw.2 (hw_eq ▸ mem_ball_self hd₀_pos)
  have hlog_bdd : ∃ L : ℝ, 0 < L ∧ ∀ w ∈ closure D \ ball w_ctr d₀, -Real.log ‖g w‖ ≤ L := by
    by_cases hne : (closure D \ ball w_ctr d₀).Nonempty
    · obtain ⟨w₁, hw₁, hmin⟩ := hK₀_comp.exists_isMinOn hne (hgc.norm.mono sdiff_subset)
      have hm_pos : 0 < ‖g w₁‖ := norm_pos_iff.mpr (hK₀_ne w₁ hw₁)
      refine ⟨max (-Real.log ‖g w₁‖) 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun w hw ↦ ?_⟩
      have hle : Real.log ‖g w₁‖ ≤ Real.log ‖g w‖ := Real.log_le_log hm_pos (hmin hw)
      linarith [le_max_left (-Real.log ‖g w₁‖) 1]
    · exact ⟨1, one_pos, fun w hw ↦ absurd ⟨w, hw⟩ hne⟩
  obtain ⟨L, hL_pos, hL⟩ := hlog_bdd
  let r_eff : ℝ := min r_star (d₀ / 2)
  have hr_eff_pos : 0 < r_eff := lt_min hr_pos (half_pos hd₀_pos)
  have hr_eff_le : r_eff ≤ r_star := min_le_left _ _
  have hr_eff_le1 : r_eff ≤ 1 / 2 := hr_eff_le.trans hr_le1
  have hr_eff_A : A * r_eff ^ α ≤ δ / 2 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr_eff_pos.le hr_eff_le hα0.le) hA_pos.le).trans
      hr_A
  have hr_eff_p : σ * r_eff ^ (p - 1) ≤ δ / 2 :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hr_eff_pos.le hr_eff_le (sub_pos.mpr hp1).le) hσ_pos.le).trans hr_p
  obtain ⟨hc_eff_pos, hvPlus_eff_dom, hvPlus_eff_axis⟩ :=
    warschawski_upper_barrier_props hα0 hp_pos hp1 hp_lt ha_pos rfl hA_pos hδ_pos hcos hr_eff_pos
      hr_eff_le1 hr_eff_A hr_eff_p
  let c_eff : ℝ := min ((δ / 2) * r_eff) (A * r_eff ^ p)
  have hc_eff_pos' : 0 < c_eff := hc_eff_pos
  refine ⟨r_eff, hr_eff_pos, L / c_eff, by positivity, fun w hw hdist_lt ↦ ?_⟩
  have hfr_comp : IsCompact (frontier D) :=
    hJ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨w₀, hw₀_fr, hw₀_min⟩ := hfr_comp.exists_infDist_eq_dist hfr_ne w
  have hw₀_dist : ‖w - w₀‖ = Metric.infDist w (frontier D) := by rw [← dist_eq_norm, hw₀_min]
  have hw₀_lt : ‖w - w₀‖ < r_eff := hw₀_dist.symm ▸ hdist_lt
  have hw₀_lt_r0 : ‖w - w₀‖ < r₀ := hw₀_lt.trans_le (hr_eff_le.trans (hr_le_r0.trans (by linarith)))
  obtain ⟨u, hu_norm, hbdry_u, _, _, hDin_u⟩ := hwedge w₀ hw₀_fr
  have hu_ne : u ≠ 0 := norm_pos_iff.mp (by linarith)
  have halign : u * (w - w₀) = ((‖w - w₀‖ : ℝ) : ℂ) * Complex.I :=
    closest_frontier_point_eq_inward_normal hα0 hJ hw hw₀_fr
      (fun ξ hξ ↦ by
        rw [← dist_eq_norm, ← dist_eq_norm, ← hw₀_min]
        exact Metric.infDist_le_dist_of_mem hξ)
      hu_norm hw₀_lt_r0 hA_pos hDin_u
  let K : Set ℂ := closure D ∩ closedBall w₀ r_eff
  have hK_comp : IsCompact K := hJ.isCompact_closure.inter_right isClosed_closedBall
  have hK_avoid_ctr : ∀ ξ ∈ K, ξ ∈ closure D \ ball w_ctr d₀ := fun ξ hξ ↦ by
    refine ⟨hξ.1, fun hb ↦ ?_⟩
    have h1 : 2 * d₀ ≤ dist w_ctr w₀ := by
      have := Metric.infDist_le_dist_of_mem hw₀_fr (x := w_ctr); dsimp [d₀]; linarith
    have h2 : dist w_ctr ξ < d₀ := mem_ball'.mp hb
    have h3 : dist ξ w₀ ≤ r_eff := mem_closedBall.mp hξ.2
    have h4 : r_eff ≤ d₀ / 2 := min_le_right _ _
    linarith [dist_triangle w_ctr ξ w₀]
  have hK_slit : ∀ ξ ∈ K, ξ ≠ w₀ → -Complex.I * (u * (ξ - w₀)) ∈ Complex.slitPlane ∧
      0 ≤ vPlus (u * (ξ - w₀)) ∧ (‖ξ - w₀‖ = r_eff → c_eff ≤ vPlus (u * (ξ - w₀))) := by
    intro ξ hξ hξne
    set ζ : ℂ := u * (ξ - w₀)
    have hζ0 : ζ ≠ 0 := mul_ne_zero hu_ne (sub_ne_zero.mpr hξne)
    have hζ_norm : ‖ζ‖ = ‖ξ - w₀‖ := by simp [ζ, hu_norm]
    have hζ_le : ‖ζ‖ ≤ r_eff := by rw [hζ_norm, ← dist_eq_norm]; exact mem_closedBall.mp hξ.2
    have hξ_lt_r0 : ‖ξ - w₀‖ < r₀ :=
      (by rwa [← hζ_norm] : ‖ξ - w₀‖ ≤ r_eff).trans_lt
        (hr_eff_le.trans_lt (hr_le_r0.trans_lt (by linarith)))
    have him_ge : -A * |ζ.re| ^ (1 + α) ≤ ζ.im := by
      by_cases hξD : ξ ∈ D
      · exact (hDin_u ξ hξD hξ_lt_r0).le
      · have hξfr : ξ ∈ frontier D :=
          ⟨hξ.1, fun hi ↦ hξD (by rwa [hJ.isOpen.interior_eq] at hi)⟩
        have hbd := hbdry_u ξ hξfr hξ_lt_r0
        linarith [neg_le_abs ζ.im]
    obtain ⟨hsl, h0, hsph⟩ := hvPlus_eff_dom ζ hζ0 hζ_le him_ge
    exact ⟨hsl, h0, fun hnorm ↦ hsph (by rw [hζ_norm, hnorm])⟩
  let U : ℂ → ℝ := fun ξ ↦ -Real.log ‖g ξ‖
  let V : ℂ → ℝ := fun ξ ↦ (L / c_eff) * vPlus (u * (ξ - w₀))
  have hU_cont : ContinuousOn U K := by
    refine ContinuousOn.neg ?_
    refine ContinuousOn.log (hgc.norm.mono inter_subset_left) fun ξ hξ ↦ ?_
    exact norm_ne_zero_iff.mpr (hK₀_ne ξ (hK_avoid_ctr ξ hξ))
  have hV_cont : ContinuousOn V K := by
    have hcp : ContinuousOn (fun ξ : ℂ ↦ ((-Complex.I * (u * (ξ - w₀))) ^ (p : ℂ)).re) K :=
      (continuous_re_cpow_neg_I_mul_on_slit_insert_zero hp_pos).comp
        (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn fun ξ hξ ↦ by
          rcases eq_or_ne ξ w₀ with rfl | hne
          · left; simp
          · right; exact (hK_slit ξ hξ hne).1
    have him : ContinuousOn (fun ξ : ℂ ↦ (u * (ξ - w₀)).im) K :=
      (Complex.continuous_im.comp (continuous_const.mul
        (continuous_id.sub continuous_const))).continuousOn
    exact continuousOn_const.mul (him.sub (continuousOn_const.mul hcp))
  have hint_sub : interior K ⊆ D ∩ ball w₀ r_eff := by
    intro ξ hξ
    have h1 : ξ ∈ interior (closure D) := interior_mono inter_subset_left hξ
    have h2 : ξ ∈ interior (closedBall w₀ r_eff) := interior_mono inter_subset_right hξ
    have hD_int : interior (closure D) = D := by
      apply subset_antisymm
      · intro z hz
        have hcl : z ∈ closure D := interior_subset hz
        by_contra hzD
        have hopen : IsOpen (interior (closure D)) := isOpen_interior
        have hcl_out : z ∈ closure (closure D)ᶜ := by
          have hout : (closure D)ᶜ = TauCeti.jordanOutside (frontier D) := by
            rw [TauCeti.jordanOutside_def, ← hJ.isJordanCurve_frontier.closure_jordanInside,
              hJ.jordanInside_frontier]
          rw [hout, hJ.isJordanCurve_frontier.closure_jordanOutside, hJ.jordanInside_frontier]
          exact hzD
        obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.mp hcl_out _ hopen hz
        exact hy2 (interior_subset hy1)
      · exact interior_maximal subset_closure hJ.isOpen
    rw [hD_int] at h1
    have hb_sub : interior (closedBall w₀ r_eff) ⊆ ball w₀ r_eff := by
      intro z hz
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
      rcases eq_or_ne z w₀ with rfl | hne
      · exact mem_ball_self hr_eff_pos
      · have hpos : 0 < ‖z - w₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        let t : ℝ := ε / (2 * ‖z - w₀‖)
        have ht_pos : 0 < t := by positivity
        let z' : ℂ := w₀ + ((1 + t : ℝ) : ℂ) * (z - w₀)
        have hz'_dist : dist z' z < ε := by
          rw [dist_eq_norm, show z' - z = (t : ℂ) * (z - w₀) by dsimp [z']; push_cast; ring,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
          dsimp [t]; field_simp [hpos.ne']; linarith
        have hz'_mem : z' ∈ closedBall w₀ r_eff := interior_subset (hball hz'_dist)
        rw [mem_closedBall, dist_eq_norm, show z' - w₀ = ((1 + t : ℝ) : ℂ) * (z - w₀) by
          simp [z'], norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hz'_mem
        rw [mem_ball, dist_eq_norm]
        nlinarith
    exact ⟨h1, hb_sub h2⟩
  have hU_harm : HarmonicOnNhd U (interior K) := by
    intro ξ hξ
    have hξD : ξ ∈ D := (hint_sub hξ).1
    have hξK : ξ ∈ K := interior_subset hξ
    have hg_ne : g ξ ≠ 0 := hK₀_ne ξ (hK_avoid_ctr ξ hξK)
    have hana : AnalyticAt ℂ g ξ := (hgd.analyticOnNhd hJ.isOpen) ξ hξD
    exact (hana.harmonicAt_log_norm hg_ne).neg
  have hV_harm : HarmonicOnNhd V (interior K) := by
    intro ξ hξ
    have hξD : ξ ∈ D := (hint_sub hξ).1
    have hξK : ξ ∈ K := interior_subset hξ
    have hξne : ξ ≠ w₀ := fun h ↦ hw₀_fr.2 (by rw [hJ.isOpen.interior_eq, ← h]; exact hξD)
    have hsl : -Complex.I * (u * (ξ - w₀)) ∈ Complex.slitPlane := (hK_slit ξ hξK hξne).1
    have hbar : HarmonicAt vPlus (u * (ξ - w₀)) := by
      have := harmonicOnNhd_warschawskiBarrier_slit (-σ) p (u * (ξ - w₀)) hsl
      simpa [vPlus, sub_eq_add_neg, neg_mul] using this
    have hcomp := harmonicAt_comp_unit_sub hu_norm hbar
    have hsmul : HarmonicAt (fun x ↦ (L / c_eff) • vPlus (u * (x - w₀))) ξ := hcomp.const_smul
    simpa [V, smul_eq_mul] using hsmul
  have hbdry_le : ∀ ξ ∈ frontier K, U ξ ≤ V ξ := by
    intro ξ hξ
    have hξK : ξ ∈ K := hK_comp.isClosed.frontier_subset hξ
    have hξ_not_int : ξ ∉ D ∩ ball w₀ r_eff := by
      intro hmem
      have hopen : IsOpen (D ∩ ball w₀ r_eff) := hJ.isOpen.inter isOpen_ball
      have hsub : D ∩ ball w₀ r_eff ⊆ K :=
        Set.inter_subset_inter subset_closure ball_subset_closedBall
      exact hξ.2 (interior_maximal hsub hopen hmem)
    by_cases hξD : ξ ∈ D
    · have hnot_ball : ξ ∉ ball w₀ r_eff := fun hb ↦ hξ_not_int ⟨hξD, hb⟩
      have hdist_eq : ‖ξ - w₀‖ = r_eff := by
        have hle : ‖ξ - w₀‖ ≤ r_eff := by rw [← dist_eq_norm]; exact mem_closedBall.mp hξK.2
        have hge : r_eff ≤ ‖ξ - w₀‖ := by
          rw [← dist_eq_norm]; exact not_lt.mp (by simpa [mem_ball] using hnot_ball)
        exact le_antisymm hle hge
      have hξne : ξ ≠ w₀ := fun h ↦ by rw [h, sub_self, norm_zero] at hdist_eq; linarith
      have hv_ge : c_eff ≤ vPlus (u * (ξ - w₀)) := (hK_slit ξ hξK hξne).2.2 hdist_eq
      have hU_le : U ξ ≤ L := hL ξ (hK_avoid_ctr ξ hξK)
      calc U ξ ≤ L := hU_le
        _ = (L / c_eff) * c_eff := (div_mul_cancel₀ L hc_eff_pos'.ne').symm
        _ ≤ (L / c_eff) * vPlus (u * (ξ - w₀)) := mul_le_mul_of_nonneg_left hv_ge (by positivity)
    · have hξfr : ξ ∈ frontier D :=
        ⟨hξK.1, fun hi ↦ hξD (by rwa [hJ.isOpen.interior_eq] at hi)⟩
      have hgnorm : ‖g ξ‖ = 1 := by
        have hfr_img : f '' sphere (0 : ℂ) 1 = frontier D := by
          have hcl_ball : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
          rw [← frontier_ball (0 : ℂ) one_ne_zero,
            TauCeti.image_frontier_eq_frontier_image isOpen_ball isBounded_ball hfd hfbij.injOn
              (by rwa [hcl_ball]) (fun _ _ ↦ rfl), hfbij.image_eq]
        rw [← hfr_img] at hξfr
        obtain ⟨ζ, hζ_sph, rfl⟩ := hξfr
        rw [hleft (sphere_subset_closedBall hζ_sph)]
        exact mem_sphere_zero_iff_norm.mp hζ_sph
      have hU0 : U ξ = 0 := by simp [U, hgnorm]
      rw [hU0]
      rcases eq_or_ne ξ w₀ with rfl | hξne
      · simp [V, vPlus, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hp_pos.ne')]
      · exact mul_nonneg (by positivity) (hK_slit ξ hξK hξne).2.1
  have hwK : w ∈ K :=
    ⟨subset_closure hw, mem_closedBall.mpr (by rw [dist_eq_norm]; exact hw₀_lt.le)⟩
  have hle_w : U w ≤ V w :=
    le_of_harmonicOnNhd_le_frontier hK_comp hU_cont hV_cont hU_harm hV_harm hbdry_le w hwK
  have hw_pos : 0 < ‖w - w₀‖ := by rw [hw₀_dist]; exact infDist_frontier_pos_of_mem hJ hw
  have hVw_le : V w ≤ (L / c_eff) * ‖w - w₀‖ := by
    dsimp [V]
    rw [halign]
    exact mul_le_mul_of_nonneg_left (hvPlus_eff_axis ‖w - w₀‖ hw_pos) (by positivity)
  rw [← hw₀_dist]
  exact hle_w.trans hVw_le

private lemma exists_green_lower_bound_near_boundary {α : ℝ} {D : Set ℂ} {f g : ℂ → ℂ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : IsCkHolderJordanDomain 1 α D)
    (hfc : ContinuousOn f (closedBall (0 : ℂ) 1))
    (hfbij : BijOn f (ball (0 : ℂ) 1) D) (hf_inj : InjOn f (closedBall (0 : ℂ) 1))
    (hgc : ContinuousOn g (closure D)) (hgd : DifferentiableOn ℂ g D)
    (hgbij : BijOn g D (ball (0 : ℂ) 1))
    (hleft : LeftInvOn g f (closedBall (0 : ℂ) 1)) (hright : RightInvOn g f (closure D)) :
    ∃ r_star > 0, ∃ c_lo > 0, ∀ w ∈ D, Metric.infDist w (frontier D) < r_star →
      c_lo * Metric.infDist w (frontier D) ≤ -Real.log ‖g w‖ := by
  have hJ := hD.isJordanDomain
  have hfr_ne : (frontier D).Nonempty := hJ.frontier_nonempty
  obtain ⟨r₀, hr₀_pos, A, hA_pos, hwedge⟩ := exists_local_wedge_of_isCkHolderJordanDomain hα0 hD
  let p : ℝ := 1 + min (α / 2) (1 / 4)
  have hp1 : 1 < p := by dsimp [p]; linarith [lt_min (half_pos hα0) (by norm_num : (0 : ℝ) < 1 / 4)]
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hp54 : p ≤ 5 / 4 := by dsimp [p]; linarith [min_le_right (α / 2) (1 / 4)]
  have hp_lt : p < 1 + α := by dsimp [p]; linarith [min_le_left (α / 2) (1 / 4)]
  obtain ⟨ha_pos, δ, hδ_pos, _, hcos⟩ := warschawski_cos_bound hp1 hp54
  let a : ℝ := -Real.cos (p * (Real.pi / 2))
  let σ : ℝ := 4 * A / a
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  have hctr_D : f 0 ∈ D := hfbij.mapsTo (mem_ball_self one_pos)
  have hdist_ctr_pos : 0 < Metric.infDist (f 0) (frontier D) :=
    infDist_frontier_pos_of_mem hJ hctr_D
  let r_eff : ℝ := min (min (r₀ / 4) (1 / 2))
    (min (Metric.infDist (f 0) (frontier D) / 4)
      (min ((min (δ / 2) (1 / 2) / (2 * A)) ^ (1 / α)) ((1 / (2 * σ)) ^ (1 / (p - 1)))))
  have hr_pos : 0 < r_eff := lt_min (lt_min (by positivity) (by norm_num))
    (lt_min (by positivity) (lt_min (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_pos_of_pos (by positivity) _)))
  have hr_lt_r0 : r_eff < r₀ / 2 :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hr_le1 : r_eff ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hr_le_ctr : r_eff ≤ Metric.infDist (f 0) (frontier D) / 4 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hr_A_both : 2 * A * r_eff ^ α ≤ min (δ / 2) (1 / 2) := by
    have h1 : r_eff ^ α ≤ min (δ / 2) (1 / 2) / (2 * A) := by
      calc r_eff ^ α ≤ ((min (δ / 2) (1 / 2) / (2 * A)) ^ (1 / α)) ^ α :=
            Real.rpow_le_rpow hr_pos.le
              ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hα0.le
        _ = min (δ / 2) (1 / 2) / (2 * A) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one]
    calc 2 * A * r_eff ^ α ≤ 2 * A * (min (δ / 2) (1 / 2) / (2 * A)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = min (δ / 2) (1 / 2) := by field_simp [(by positivity : (0 : ℝ) < 2 * A).ne']
  have hr_A2 : 2 * A * r_eff ^ α ≤ δ / 2 := hr_A_both.trans (min_le_left _ _)
  have hr_A_half : 2 * A * r_eff ^ α ≤ 1 / 2 := hr_A_both.trans (min_le_right _ _)
  have hr_p : σ * r_eff ^ (p - 1) ≤ 1 / 2 := by
    have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
    have h1 : r_eff ^ (p - 1) ≤ 1 / (2 * σ) := by
      calc r_eff ^ (p - 1) ≤ ((1 / (2 * σ)) ^ (1 / (p - 1))) ^ (p - 1) :=
            Real.rpow_le_rpow hr_pos.le
              ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hp1_pos.le
        _ = 1 / (2 * σ) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp1_pos.ne', Real.rpow_one]
    calc σ * r_eff ^ (p - 1) ≤ σ * (1 / (2 * σ)) := mul_le_mul_of_nonneg_left h1 hσ_pos.le
      _ = 1 / 2 := by field_simp [hσ_pos.ne']
  obtain ⟨hvMinus_dom, hvMinus_axis⟩ :=
    warschawski_lower_barrier_props hp_pos hp1 hp_lt ha_pos rfl hA_pos hδ_pos hcos hr_le1
      hr_A2 hr_p
  let vMinus : ℂ → ℝ := fun ζ ↦ ζ.im + σ * (((-Complex.I * ζ) ^ (p : ℂ)).re)
  let d_arc : ℝ := min (r_eff / 16) ((A / 2) * (r_eff / 2) ^ (1 + α))
  have hd_arc_pos : 0 < d_arc := lt_min (by positivity) (by positivity)
  let K_in : Set ℂ := {w ∈ closure D | d_arc ≤ Metric.infDist w (frontier D)}
  have hK_in_sub_D : K_in ⊆ D := fun w hw ↦ by
    by_contra hwD
    have hfr : w ∈ frontier D := ⟨hw.1, fun hi ↦ hwD (by rwa [hJ.isOpen.interior_eq] at hi)⟩
    have h0 : Metric.infDist w (frontier D) = 0 := Metric.infDist_zero_of_mem hfr
    linarith [hw.2]
  have hK_in_comp : IsCompact K_in :=
    hJ.isCompact_closure.of_isClosed_subset
      (isClosed_closure.inter
        (isClosed_le continuous_const (Metric.continuous_infDist_pt (frontier D))))
      (fun _ h ↦ h.1)
  have hlog_pos_in : ∃ m_arc > 0, ∀ w ∈ K_in, g w ≠ 0 → m_arc ≤ -Real.log ‖g w‖ := by
    by_cases hne : K_in.Nonempty
    · obtain ⟨w₁, hw₁, hmax⟩ := hK_in_comp.exists_isMaxOn hne (hgc.norm.mono (fun _ h ↦ h.1))
      have hw₁_lt : ‖g w₁‖ < 1 := mem_ball_zero_iff.mp (hgbij.mapsTo (hK_in_sub_D hw₁))
      have hm_pos : 0 < -Real.log (max ‖g w₁‖ (1 / 2)) := by
        rw [neg_pos]
        exact Real.log_neg (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
          (max_lt hw₁_lt (by norm_num))
      refine ⟨-Real.log (max ‖g w₁‖ (1 / 2)), hm_pos, fun w hw hg0 ↦ ?_⟩
      have hle : ‖g w‖ ≤ max ‖g w₁‖ (1 / 2) := (hmax hw).trans (le_max_left _ _)
      have := Real.log_le_log (norm_pos_iff.mpr hg0) hle
      linarith
    · exact ⟨1, one_pos, fun w hw _ ↦ absurd ⟨w, hw⟩ hne⟩
  obtain ⟨m_arc, hm_arc_pos, hm_arc⟩ := hlog_pos_in
  let c_lo : ℝ := m_arc / ((3 / 2) * r_eff)
  have hc_lo_pos : 0 < c_lo := by dsimp [c_lo]; positivity
  refine ⟨r_eff, hr_pos, c_lo, hc_lo_pos, fun w hw hdist_lt ↦ ?_⟩
  have hfr_comp : IsCompact (frontier D) :=
    hJ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨w₀, hw₀_fr, hw₀_min⟩ := hfr_comp.exists_infDist_eq_dist hfr_ne w
  have hw₀_dist : ‖w - w₀‖ = Metric.infDist w (frontier D) := by rw [← dist_eq_norm, hw₀_min]
  have hw₀_lt : ‖w - w₀‖ < r_eff := hw₀_dist.symm ▸ hdist_lt
  have hw₀_lt_r0 : ‖w - w₀‖ < r₀ := hw₀_lt.trans (hr_lt_r0.trans (by linarith))
  obtain ⟨u, hu_norm, hbdry_u, hWin_u, _, hDin_u⟩ := hwedge w₀ hw₀_fr
  have hu_ne : u ≠ 0 := norm_pos_iff.mp (by linarith)
  have halign : u * (w - w₀) = ((‖w - w₀‖ : ℝ) : ℂ) * Complex.I :=
    closest_frontier_point_eq_inward_normal hα0 hJ hw hw₀_fr
      (fun ξ hξ ↦ by
        rw [← dist_eq_norm, ← dist_eq_norm, ← hw₀_min]
        exact Metric.infDist_le_dist_of_mem hξ)
      hu_norm hw₀_lt_r0 hA_pos hDin_u
  let φ : ℂ → ℂ := fun ζ ↦ w₀ + u⁻¹ * ζ
  let W : Set ℂ := {ζ : ℂ | ‖ζ‖ ≤ r_eff ∧ 2 * A * |ζ.re| ^ (1 + α) ≤ ζ.im}
  have hW_closed : IsClosed W :=
    (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le (continuous_const.mul ((continuous_abs.comp Complex.continuous_re).rpow_const
        fun _ ↦ Or.inr (by linarith))) Complex.continuous_im)
  have hW_comp : IsCompact W :=
    (isCompact_closedBall (0 : ℂ) r_eff).of_isClosed_subset hW_closed
      (fun _ h ↦ mem_closedBall_zero_iff.mpr h.1)
  have hW_maps : ∀ ζ ∈ W, ζ ≠ 0 → φ ζ ∈ D := fun ζ hζ hζ0 ↦ by
    have hζ_lt_r0 : ‖ζ‖ < r₀ := hζ.1.trans_lt (hr_lt_r0.trans (by linarith))
    have hstrict : A * |ζ.re| ^ (1 + α) < ζ.im := by
      by_cases hre0 : ζ.re = 0
      · have hzpow : |(0 : ℝ)| ^ (1 + α) = 0 := by rw [abs_zero, Real.zero_rpow (by linarith)]
        have hζ2 := hζ.2
        rw [hre0, hzpow, mul_zero] at hζ2 ⊢
        have him_ne : ζ.im ≠ 0 := fun hi0 ↦ hζ0 (Complex.ext hre0 hi0)
        exact lt_of_le_of_ne hζ2 (Ne.symm him_ne)
      · have hrp_pos : 0 < |ζ.re| ^ (1 + α) := Real.rpow_pos_of_pos (abs_pos.mpr hre0) _
        linarith [mul_pos hA_pos hrp_pos, hζ.2]
    exact hWin_u ζ hζ_lt_r0 hstrict
  have hW_cl : ∀ ζ ∈ W, φ ζ ∈ closure D := fun ζ hζ ↦ by
    rcases eq_or_ne ζ 0 with rfl | hζ0
    · simpa [φ] using frontier_subset_closure hw₀_fr
    · exact subset_closure (hW_maps ζ hζ hζ0)
  have hW_ne_ctr : ∀ ζ ∈ W, g (φ ζ) ≠ 0 := fun ζ hζ hg0 ↦ by
    have hφ_eq : φ ζ = f 0 := by
      calc φ ζ = f (g (φ ζ)) := (hright (hW_cl ζ hζ)).symm
        _ = f 0 := by rw [hg0]
    have h1 : Metric.infDist (f 0) (frontier D) ≤ dist (f 0) w₀ :=
      Metric.infDist_le_dist_of_mem hw₀_fr
    have h2 : dist (f 0) w₀ = ‖ζ‖ := by
      rw [← hφ_eq, dist_eq_norm]
      simp [φ, hu_norm]
    linarith [hζ.1, hr_le_ctr, hdist_ctr_pos]
  let U : ℂ → ℝ := fun ζ ↦ c_lo * vMinus ζ
  let V : ℂ → ℝ := fun ζ ↦ -Real.log ‖g (φ ζ)‖
  have hU_cont : ContinuousOn U W := by
    have hcp : ContinuousOn (fun ζ : ℂ ↦ ((-Complex.I * ζ) ^ (p : ℂ)).re) W :=
      (continuous_re_cpow_neg_I_mul_on_slit_insert_zero hp_pos).comp continuousOn_id fun ζ hζ ↦ by
        rcases eq_or_ne ζ 0 with rfl | hζ0
        · left; rfl
        · right; exact (hvMinus_dom ζ hζ0 hζ.1 hζ.2).1
    exact continuousOn_const.mul (Complex.continuous_im.continuousOn.add
      (continuousOn_const.mul hcp))
  have hV_cont : ContinuousOn V W := by
    have hφ_cont : Continuous φ := continuous_const.add (continuous_const.mul continuous_id)
    refine ContinuousOn.neg (ContinuousOn.log ((hgc.comp hφ_cont.continuousOn hW_cl).norm) ?_)
    intro ζ hζ; exact norm_ne_zero_iff.mpr (hW_ne_ctr ζ hζ)
  have hint_W : interior W ⊆ {ζ : ℂ | ‖ζ‖ < r_eff ∧ 2 * A * |ζ.re| ^ (1 + α) < ζ.im} := by
    intro ζ hζ
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior ζ hζ
    have hlt1 : ‖ζ‖ < r_eff := by
      rcases eq_or_ne ζ 0 with rfl | hne
      · simpa using hr_pos
      · have hpos : 0 < ‖ζ‖ := norm_pos_iff.mpr hne
        let t : ℝ := ε / (2 * ‖ζ‖)
        have ht_pos : 0 < t := by positivity
        let ζ' : ℂ := ((1 + t : ℝ) : ℂ) * ζ
        have hdist : dist ζ' ζ < ε := by
          rw [dist_eq_norm, show ζ' - ζ = (t : ℂ) * ζ by dsimp [ζ']; push_cast; ring,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
          dsimp [t]; field_simp [hpos.ne']; linarith
        have hmem := (interior_subset (hball hdist)).1
        have hζ'_norm : ‖ζ'‖ = (1 + t) * ‖ζ‖ := by
          dsimp [ζ']
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        rw [hζ'_norm] at hmem
        nlinarith
    have hlt2 : 2 * A * |ζ.re| ^ (1 + α) < ζ.im := by
      let ζ' : ℂ := ζ - ((ε / 2 : ℝ) : ℂ) * Complex.I
      have hdist : dist ζ' ζ < ε := by
        rw [dist_eq_norm, show ζ' - ζ = -(((ε / 2 : ℝ) : ℂ) * Complex.I) by dsimp [ζ']; ring,
          norm_neg, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_of_nonneg (by positivity)]
        linarith
      have hmem := (interior_subset (hball hdist)).2
      simp only [ζ', sub_re, mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, mul_one, sub_zero, sub_im, mul_im, add_zero] at hmem
      linarith
    exact ⟨hlt1, hlt2⟩
  have hU_harm : HarmonicOnNhd U (interior W) := by
    intro ζ hζ
    have hζW : ζ ∈ W := interior_subset hζ
    have hζ0 : ζ ≠ 0 := by
      have h2 := (hint_W hζ).2
      intro h0; rw [h0, zero_re, zero_im, abs_zero, Real.zero_rpow (by linarith), mul_zero] at h2
      linarith
    have hsl : -Complex.I * ζ ∈ Complex.slitPlane := (hvMinus_dom ζ hζ0 hζW.1 hζW.2).1
    have hbar := harmonicOnNhd_warschawskiBarrier_slit σ p ζ hsl
    have hsmul : HarmonicAt (fun x ↦ c_lo • vMinus x) ζ := hbar.const_smul
    simpa [U, smul_eq_mul] using hsmul
  have hV_harm : HarmonicOnNhd V (interior W) := by
    intro ζ hζ
    have hζW : ζ ∈ W := interior_subset hζ
    have hζ0 : ζ ≠ 0 := by
      have h2 := (hint_W hζ).2
      intro h0; rw [h0, zero_re, zero_im, abs_zero, Real.zero_rpow (by linarith), mul_zero] at h2
      linarith
    have hφD : φ ζ ∈ D := hW_maps ζ hζW hζ0
    have hana_g : AnalyticAt ℂ g (φ ζ) := (hgd.analyticOnNhd hJ.isOpen) (φ ζ) hφD
    have hana_φ : AnalyticAt ℂ φ ζ := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    exact ((hana_g.comp hana_φ).harmonicAt_log_norm (hW_ne_ctr ζ hζW)).neg
  have hbdry_le : ∀ ζ ∈ frontier W, U ζ ≤ V ζ := by
    intro ζ hζ
    have hζW : ζ ∈ W := hW_closed.frontier_subset hζ
    have hV_nonneg : 0 ≤ V ζ := by
      have hle1 : ‖g (φ ζ)‖ ≤ 1 := by
        rcases eq_or_ne ζ 0 with rfl | hζ0
        · have hcl_ball : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
          have hbij_cl : BijOn f (closedBall (0 : ℂ) 1) (closure D) := by
            have := TauCeti.bijOn_closure_closure_image isBounded_ball (by rwa [hcl_ball])
              (fun _ _ ↦ rfl) (by rwa [hcl_ball])
            rwa [hcl_ball, hfbij.image_eq] at this
          obtain ⟨z, hz, hfz⟩ := hbij_cl.surjOn (hW_cl 0 hζW)
          rw [← hfz, hleft hz]
          exact mem_closedBall_zero_iff.mp hz
        · exact (mem_ball_zero_iff.mp (hgbij.mapsTo (hW_maps ζ hζW hζ0))).le
      have hlog : Real.log ‖g (φ ζ)‖ ≤ 0 :=
        Real.log_nonpos (norm_nonneg _) hle1
      dsimp [V]; linarith
    rcases eq_or_ne ζ 0 with rfl | hζ0
    · have hU0 : U 0 = 0 := by
        simp [U, vMinus, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hp_pos.ne')]
      rw [hU0]; exact hV_nonneg
    · have hnot_open : ¬ (‖ζ‖ < r_eff ∧ 2 * A * |ζ.re| ^ (1 + α) < ζ.im) := by
        intro hopen_pt
        let W₀ : Set ℂ := {x : ℂ | ‖x‖ < r_eff ∧ 2 * A * |x.re| ^ (1 + α) < x.im}
        have hW₀_open : IsOpen W₀ :=
          (isOpen_lt continuous_norm continuous_const).inter
            (isOpen_lt (continuous_const.mul ((continuous_abs.comp Complex.continuous_re).rpow_const
              fun _ ↦ Or.inr (by linarith))) Complex.continuous_im)
        have hW₀_sub : W₀ ⊆ W := fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩
        exact hζ.2 (interior_maximal hW₀_sub hW₀_open hopen_pt)
      by_cases hnorm_eq : ‖ζ‖ = r_eff
      · have hd_ge : d_arc ≤ Metric.infDist (φ ζ) (frontier D) :=
          upper_wedge_arc_infDist_lower_bound hα0 hα1 hfr_ne hA_pos hr_pos hr_lt_r0 hr_A_half
            hu_norm hbdry_u hnorm_eq hζW.2
        have hK_mem : φ ζ ∈ K_in := ⟨hW_cl ζ hζW, hd_ge⟩
        have hV_ge : m_arc ≤ V ζ := hm_arc (φ ζ) hK_mem (hW_ne_ctr ζ hζW)
        have hv_le : vMinus ζ ≤ (3 / 2) * r_eff := (hvMinus_dom ζ hζ0 hζW.1 hζW.2).2.1
        calc U ζ = c_lo * vMinus ζ := rfl
          _ ≤ c_lo * ((3 / 2) * r_eff) := mul_le_mul_of_nonneg_left hv_le hc_lo_pos.le
          _ = m_arc := by dsimp [c_lo]; field_simp [(by positivity : (0 : ℝ) < (3 / 2) * r_eff).ne']
          _ ≤ V ζ := hV_ge
      · have hlt_r : ‖ζ‖ < r_eff := lt_of_le_of_ne hζW.1 hnorm_eq
        have him_eq : ζ.im = 2 * A * |ζ.re| ^ (1 + α) := by
          have : ¬ (2 * A * |ζ.re| ^ (1 + α) < ζ.im) := fun h ↦ hnot_open ⟨hlt_r, h⟩
          linarith [hζW.2]
        have hv_le0 : vMinus ζ ≤ 0 := (hvMinus_dom ζ hζ0 hζW.1 hζW.2).2.2 him_eq
        exact (mul_nonpos_of_nonneg_of_nonpos hc_lo_pos.le hv_le0).trans hV_nonneg
  set ζw : ℂ := u * (w - w₀)
  have hζw_W : ζw ∈ W := by
    refine ⟨by simp [ζw, hu_norm, hw₀_lt.le], ?_⟩
    rw [halign]; simp [Real.zero_rpow (by linarith : (1 + α) ≠ 0), norm_nonneg]
  have hle_w : U ζw ≤ V ζw :=
    le_of_harmonicOnNhd_le_frontier hW_comp hU_cont hV_cont hU_harm hV_harm hbdry_le ζw hζw_W
  have hφ_ζw : φ ζw = w := by
    simp only [φ, ζw, ← mul_assoc, inv_mul_cancel₀ hu_ne, one_mul, add_sub_cancel]
  have hw_pos : 0 < ‖w - w₀‖ := by rw [hw₀_dist]; exact infDist_frontier_pos_of_mem hJ hw
  have hUw_ge : c_lo * ‖w - w₀‖ ≤ U ζw := by
    dsimp [U]; rw [show ζw = ((‖w - w₀‖ : ℝ) : ℂ) * Complex.I from halign]
    exact mul_le_mul_of_nonneg_left (hvMinus_axis ‖w - w₀‖ hw_pos) hc_lo_pos.le
  rw [← hw₀_dist]
  calc c_lo * ‖w - w₀‖ ≤ U ζw := hUw_ge
    _ ≤ V ζw := hle_w
    _ = -Real.log ‖g w‖ := by dsimp [V]; rw [hφ_ζw]

/-- **Warschawski's uniform conformal derivative bounds.**
Let `D ⊆ ℂ` be a `C^{1,α}` Jordan domain (`0 < α ≤ 1`), and let `f : ball 0 1 → D` be a Riemann
mapping extended continuously and injectively to `closedBall 0 1` (by Carathéodory's theorem).
Then there exist uniform constants `0 < c ≤ C` such that `c ≤ ‖deriv f z‖ ≤ C` for all
`z ∈ ball 0 1`. -/
theorem exists_deriv_bounds_of_isCkHolderJordanDomain {α : ℝ} {D : Set ℂ} {f : ℂ → ℂ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : IsCkHolderJordanDomain 1 α D)
    (hfc : ContinuousOn f (closedBall (0 : ℂ) 1)) (hfd : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfbij : BijOn f (ball (0 : ℂ) 1) D) (hf_inj : InjOn f (closedBall (0 : ℂ) 1)) :
    ∃ c > 0, ∃ C > 0, ∀ z ∈ ball (0 : ℂ) 1, c ≤ ‖deriv f z‖ ∧ ‖deriv f z‖ ≤ C := by
  have hJ := hD.isJordanDomain
  have hcl_ball : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have hbij_cl : BijOn f (closedBall (0 : ℂ) 1) (closure D) := by
    have := TauCeti.bijOn_closure_closure_image isBounded_ball (by rwa [hcl_ball])
      (fun _ _ ↦ rfl) (by rwa [hcl_ball])
    rwa [hcl_ball, hfbij.image_eq] at this
  let g : ℂ → ℂ := Function.invFunOn f (closedBall (0 : ℂ) 1)
  have hleft : LeftInvOn g f (closedBall (0 : ℂ) 1) := hf_inj.leftInvOn_invFunOn
  have hright : RightInvOn g f (closure D) := hbij_cl.surjOn.rightInvOn_invFunOn
  have hgbij_cl : BijOn g (closure D) (closedBall (0 : ℂ) 1) := hbij_cl.symm ⟨hright, hleft⟩
  have hgbij : BijOn g D (ball (0 : ℂ) 1) :=
    hfbij.symm ⟨hright.mono subset_closure, hleft.mono ball_subset_closedBall⟩
  have hgc : ContinuousOn g (closure D) := by
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
    let fRes : closedBall (0 : ℂ) 1 → closure D := fun z ↦ ⟨f z.val, hbij_cl.mapsTo z.property⟩
    have hfRes_bij : Function.Bijective fRes :=
      ⟨fun x y h ↦ Subtype.ext (hf_inj x.property y.property (congrArg Subtype.val h)),
       fun y ↦ by obtain ⟨x, hx, hfx⟩ :=
           hbij_cl.surjOn y.property; exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩⟩
    let eqv : closedBall (0 : ℂ) 1 ≃ closure D := Equiv.ofBijective fRes hfRes_bij
    let e : closedBall (0 : ℂ) 1 ≃ₜ closure D :=
      Continuous.homeoOfEquivCompactToT2 (f := eqv) (hfc.mapsToRestrict hbij_cl.mapsTo)
    have hge : ∀ y : closure D, g y.val = (e.symm y).val := fun y ↦
      hf_inj (hgbij_cl.mapsTo y.property) (e.symm y).property
        (by
          have he : f (e.symm y).val = y.val := congrArg Subtype.val (e.apply_symm_apply y)
          rw [hright y.property, he])
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtypeVal.comp e.symm.continuous using 1
    ext y; exact hge y
  have hgd : DifferentiableOn ℂ g D := by
    have hinv := DifferentiableOn.invFunOn hfd isOpen_ball hfbij.injOn
    rw [hfbij.image_eq] at hinv
    refine hinv.congr fun w hw ↦ ?_
    obtain ⟨z, hz, rfl⟩ := hfbij.surjOn hw
    rw [hleft (ball_subset_closedBall hz), hfbij.injOn.leftInvOn_invFunOn hz]
  obtain ⟨r₁, hr₁_pos, M_up, hM_up_pos, hgreen_up⟩ :=
    exists_green_upper_bound_near_boundary hα0 hD hfc hfd hfbij hgc hgd hleft hright
  obtain ⟨r₂, hr₂_pos, c_lo, hc_lo_pos, hgreen_lo⟩ :=
    exists_green_lower_bound_near_boundary hα0 hα1 hD hfc hfbij hf_inj hgc hgd hgbij hleft hright
  let r_bnd : ℝ := min r₁ r₂
  have hr_bnd_pos : 0 < r_bnd := lt_min hr₁_pos hr₂_pos
  have hρ_ex : ∃ ρ₀ : ℝ, 1 / 2 ≤ ρ₀ ∧ ρ₀ < 1 ∧
      ∀ z ∈ ball (0 : ℂ) 1, ρ₀ ≤ ‖z‖ → Metric.infDist (f z) (frontier D) < r_bnd := by
    let K_far : Set ℂ := {w ∈ closure D | r_bnd ≤ Metric.infDist w (frontier D)}
    have hK_far_sub_D : K_far ⊆ D := fun w hw ↦ by
      by_contra hwD
      have hfr : w ∈ frontier D := ⟨hw.1, fun hi ↦ hwD (by rwa [hJ.isOpen.interior_eq] at hi)⟩
      linarith [Metric.infDist_zero_of_mem hfr, hw.2]
    have hK_far_comp : IsCompact K_far :=
      hJ.isCompact_closure.of_isClosed_subset
        (isClosed_closure.inter
          (isClosed_le continuous_const (Metric.continuous_infDist_pt (frontier D))))
        (fun _ h ↦ h.1)
    by_cases hne : K_far.Nonempty
    · obtain ⟨w₁, hw₁, hmax⟩ := hK_far_comp.exists_isMaxOn hne (hgc.norm.mono (fun _ h ↦ h.1))
      have hw₁_lt : ‖g w₁‖ < 1 := mem_ball_zero_iff.mp (hgbij.mapsTo (hK_far_sub_D hw₁))
      let ρ₀ : ℝ := max (1 / 2) ((‖g w₁‖ + 1) / 2)
      refine ⟨ρ₀, le_max_left _ _, max_lt (by norm_num) (by linarith), fun z hz hzρ ↦ ?_⟩
      by_contra hge; push Not at hge
      have hmem : f z ∈ K_far := ⟨subset_closure (hfbij.mapsTo hz), hge⟩
      have hle : ‖g (f z)‖ ≤ ‖g w₁‖ := hmax hmem
      rw [hleft (ball_subset_closedBall hz)] at hle
      have : (‖g w₁‖ + 1) / 2 ≤ ‖z‖ := (le_max_right _ _).trans hzρ
      linarith
    · refine ⟨1 / 2, le_rfl, by norm_num, fun z hz _ ↦ ?_⟩
      by_contra hge; push Not at hge
      exact hne ⟨f z, subset_closure (hfbij.mapsTo hz), hge⟩
  obtain ⟨ρ₀, hρ₀_half, hρ₀_lt, hρ₀⟩ := hρ_ex
  have hderiv_cont : ContinuousOn (fun z ↦ ‖deriv f z‖) (closedBall (0 : ℂ) ρ₀) := by
    have hana : AnalyticOnNhd ℂ (deriv f) (ball (0 : ℂ) 1) :=
      (hfd.analyticOnNhd isOpen_ball).deriv_of_isOpen isOpen_ball
    exact hana.continuousOn.norm.mono (closedBall_subset_ball hρ₀_lt)
  have hcb_ne : (closedBall (0 : ℂ) ρ₀).Nonempty := nonempty_closedBall.mpr (by linarith)
  obtain ⟨z_min, hz_min, hmin_d⟩ :=
    (isCompact_closedBall (0 : ℂ) ρ₀).exists_isMinOn hcb_ne hderiv_cont
  obtain ⟨z_max, hz_max, hmax_d⟩ :=
    (isCompact_closedBall (0 : ℂ) ρ₀).exists_isMaxOn hcb_ne hderiv_cont
  have hd_min_pos : 0 < ‖deriv f z_min‖ := norm_pos_iff.mpr
    (TauCeti.deriv_ne_zero_of_injOn hfd isOpen_ball hfbij.injOn
      (closedBall_subset_ball hρ₀_lt hz_min))
  have hd_max_pos : 0 < ‖deriv f z_max‖ := lt_of_lt_of_le hd_min_pos (hmax_d hz_min)
  have hDc_ne : Dᶜ.Nonempty := hJ.frontier_nonempty.mono fun z (hz : z ∈ frontier D) hzD ↦
    hz.2 (by rw [hJ.isOpen.interior_eq]; exact hzD)
  refine ⟨min ‖deriv f z_min‖ (1 / (2 * M_up)), lt_min hd_min_pos (by positivity),
    max ‖deriv f z_max‖ (8 / c_lo), lt_of_lt_of_le hd_max_pos (le_max_left _ _), fun z hz ↦ ?_⟩
  by_cases hzρ : ‖z‖ ≤ ρ₀
  · have hmem : z ∈ closedBall (0 : ℂ) ρ₀ := mem_closedBall_zero_iff.mpr hzρ
    exact ⟨(min_le_left _ _).trans (hmin_d hmem), (hmax_d hmem).trans (le_max_left _ _)⟩
  · push Not at hzρ
    have hz_half : 1 / 2 ≤ ‖z‖ := hρ₀_half.trans hzρ.le
    have hz_pos : 0 < ‖z‖ := by linarith
    have hz_lt1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hfz_D : f z ∈ D := hfbij.mapsTo hz
    have hdist_lt : Metric.infDist (f z) (frontier D) < r_bnd := hρ₀ z hz hzρ.le
    have hg_fz : g (f z) = z := hleft (ball_subset_closedBall hz)
    have hup := hgreen_up (f z) hfz_D (hdist_lt.trans_le (min_le_left _ _))
    have hlo := hgreen_lo (f z) hfz_D (hdist_lt.trans_le (min_le_right _ _))
    rw [hg_fz] at hup hlo
    obtain ⟨hlog_lo, hlog_hi⟩ := log_norm_comparison hz_pos hz_lt1.le
    have hlog_hi' := hlog_hi hz_half
    obtain ⟨hkoebe, hsp⟩ := infDist_compl_bounds_of_biholomorph hJ.isOpen hfd hfbij hDc_ne hz
    rw [infDist_compl_eq_infDist_frontier hJ hfz_D] at hkoebe hsp
    have h1z : 0 < 1 - ‖z‖ := by linarith
    have h1z2_lo : 1 - ‖z‖ ≤ 1 - ‖z‖ ^ 2 := by nlinarith
    have h1z2_hi : 1 - ‖z‖ ^ 2 ≤ 2 * (1 - ‖z‖) := by nlinarith
    constructor
    · have h1 : 1 - ‖z‖ ≤ M_up * (‖deriv f z‖ * (1 - ‖z‖ ^ 2)) :=
        hlog_lo.trans (hup.trans (mul_le_mul_of_nonneg_left hsp hM_up_pos.le))
      have h2 : M_up * (‖deriv f z‖ * (1 - ‖z‖ ^ 2)) ≤ (2 * M_up * ‖deriv f z‖) * (1 - ‖z‖) := by
        have := mul_le_mul_of_nonneg_left h1z2_hi (show 0 ≤ M_up * ‖deriv f z‖ by positivity)
        linarith
      have h3 : 1 ≤ 2 * M_up * ‖deriv f z‖ := by nlinarith
      have h4 : 1 / (2 * M_up) ≤ ‖deriv f z‖ := by
        rw [div_le_iff₀ (by positivity)]; linarith
      exact (min_le_right _ _).trans h4
    · have h1 : c_lo * ((1 / 4 : ℝ) * ‖deriv f z‖ * (1 - ‖z‖ ^ 2)) ≤ 2 * (1 - ‖z‖) :=
        (mul_le_mul_of_nonneg_left hkoebe hc_lo_pos.le).trans (hlo.trans hlog_hi')
      have h2 : c_lo * ((1 / 4 : ℝ) * ‖deriv f z‖ * (1 - ‖z‖)) ≤
          c_lo * ((1 / 4 : ℝ) * ‖deriv f z‖ * (1 - ‖z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1z2_lo (by positivity)) hc_lo_pos.le
      have h3 : c_lo * ‖deriv f z‖ ≤ 8 := by nlinarith
      have h4 : ‖deriv f z‖ ≤ 8 / c_lo := by rw [le_div_iff₀ hc_lo_pos]; linarith
      exact h4.trans (le_max_right _ _)

end Complex
