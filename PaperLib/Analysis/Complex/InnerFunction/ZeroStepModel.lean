/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.InnerFunction.ModelEnvelopes

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic

/-!
# Fundamental Sets in the Zero Hyperbolic-Step (Doubly Parabolic) Regime

Constructs an absorbing fundamental set in `UpperHalfPlane.upperHalfPlaneSet` for every holomorphic
self-map `h`
of `UpperHalfPlane.upperHalfPlaneSet` whose iterates escape to `Bornology.cobounded ℂ` with zero
asymptotic
hyperbolic step (`uhpOrbitInfStep h hmaps = 0`), following Baker–Pommerenke (1979) and Cowen (1981):

1. **Baker–Pommerenke normalization**: `bpNorm h hmaps n w = (h^[n] w - w_n) / (w_{n+1} - w_n)`
forms a locally bounded normal family on `UpperHalfPlane.upperHalfPlaneSet`, proved via uniform
   hyperbolic-ball
   injectivity (`exists_injOn_uhpBall`) and Koebe growth bounds
   (`koebe_bounds_of_injOn_ball_zero_one`).
2. **Additive intertwiner**: any Montel subsequential limit `σ` of `bpNorm` satisfies
`σ (h w) = σ w + 1` on `UpperHalfPlane.upperHalfPlaneSet`, deduced from `M_n⁻¹ (h^[n] w) → I` and
   Schwarz–Pick on
   `Φ_n - id`, and is injective on `uhpBall w_m R` for `m ≥ N(R)` by Hurwitz's theorem.
3. **Koebe covering and gluing**: as `d_m → 0`, Koebe `1/4`-covering on `uhpBall w_m R_0` covers
   arbitrarily large Euclidean balls around `m = σ w_m`, allowing
   `exists_isFundamentalSet_of_chartFamily` over `complexRightEnv M` to produce a fundamental set
   `V ⊆ UpperHalfPlane.upperHalfPlaneSet`.

## Main declarations

* `Complex.exists_isFundamentalSet_uhp_of_infStep_zero`
-/

public section

open Bornology Filter Function Metric Set Topology
open scoped Real UpperHalfPlane
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

namespace Complex

private noncomputable def bpNorm (h : ℂ → ℂ) (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (n : ℕ)
    (w : ℂ) : ℂ :=
  (h^[n] w - (uhpOrbitPt h hmaps n : ℂ)) /
    ((uhpOrbitPt h hmaps (n + 1) : ℂ) - (uhpOrbitPt h hmaps n : ℂ))

private lemma uhpOrbitPt_succ_sub_ne_zero {h : ℂ → ℂ}
    (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (hinf : ∀ w ∈ upperHalfPlaneSet, Tendsto (fun n : ℕ ↦ h^[n] w) atTop (cobounded ℂ)) (n : ℕ) :
    (uhpOrbitPt h hmaps (n + 1) : ℂ) - (uhpOrbitPt h hmaps n : ℂ) ≠ 0 := fun h0 ↦ by
  have hpos := uhpOrbitStep_pos hmaps hinf n
  have heq : uhpOrbitPt h hmaps (n + 1) = uhpOrbitPt h hmaps n :=
    UpperHalfPlane.ext (sub_eq_zero.mp h0)
  rw [uhpOrbitStep_def, heq, dist_self] at hpos
  exact lt_irrefl 0 hpos

private lemma differentiableOn_bpNorm {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
    (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet) (n : ℕ) :
    DifferentiableOn ℂ (bpNorm h hmaps n) upperHalfPlaneSet :=
  ((iterate_differentiableOn_upperHalfPlaneSet hh hmaps n).sub
    (differentiableOn_const _)).div_const _

private lemma bpNorm_I {h : ℂ → ℂ} (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet) (n : ℕ) :
    bpNorm h hmaps n I = 0 := by
  simp [bpNorm, uhpOrbitPt_coe]

private lemma bpNorm_h_I {h : ℂ → ℂ} (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (hinf : ∀ w ∈ upperHalfPlaneSet, Tendsto (fun n : ℕ ↦ h^[n] w) atTop (cobounded ℂ)) (n : ℕ) :
    bpNorm h hmaps n (h I) = 1 := by
  dsimp only [bpNorm]
  rw [← Function.iterate_succ_apply, ← uhpOrbitPt_coe h hmaps (n + 1)]
  exact div_self (uhpOrbitPt_succ_sub_ne_zero hmaps hinf n)

private lemma isLocallyBoundedOn_bpNorm {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
    (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (hinf : ∀ w ∈ upperHalfPlaneSet, Tendsto (fun n : ℕ ↦ h^[n] w) atTop (cobounded ℂ)) :
    TauCeti.IsLocallyBoundedOn (bpNorm h hmaps) upperHalfPlaneSet := by
  rw [TauCeti.isLocallyBoundedOn_def]
  intro K hKsub hKc
  obtain ⟨R₀, hR₀_nn, hK_ball⟩ := exists_uhpClosedBall_I_superset hKc hKsub
  let R : ℝ := max R₀ (uhpOrbitStep h hmaps 0) + 1
  have hR_pos : 0 < R := by
    have : 0 ≤ max R₀ (uhpOrbitStep h hmaps 0) := le_trans hR₀_nn (le_max_left _ _)
    dsimp only [R]; linarith
  have hR₀_lt : R₀ < R := by dsimp only [R]; linarith [le_max_left R₀ (uhpOrbitStep h hmaps 0)]
  obtain ⟨m, hm_inj⟩ := exists_injOn_uhpBall hh hmaps hinf R
  obtain ⟨γ, hγ_diff, hγ_bij, hγ0, hγ_pre⟩ :=
    exists_bijOn_uhpBall_ball_zero_one (uhpOrbitPt h hmaps m) hR_pos
  have hwm1_mem : (uhpOrbitPt h hmaps (m + 1) : ℂ) ∈ uhpBall (uhpOrbitPt h hmaps m) R := by
    refine mem_uhpBall_iff.mpr ⟨(uhpOrbitPt h hmaps (m + 1)).im_pos, ?_⟩
    have hstep : dist (uhpOrbitPt h hmaps (m + 1)) (uhpOrbitPt h hmaps m) ≤
        uhpOrbitStep h hmaps 0 := by
      rw [← uhpOrbitStep_def]
      exact uhpOrbitStep_antitone hh hmaps (Nat.zero_le m)
    exact hstep.trans_lt (by dsimp only [R]; linarith [le_max_right R₀ (uhpOrbitStep h hmaps 0)])
  obtain ⟨z₁, hz₁_ball, hγz₁, _⟩ := hγ_pre _ hwm1_mem
  have hz₁_ne : z₁ ≠ 0 := fun h0 ↦ by
    have heq : (uhpOrbitPt h hmaps (m + 1) : ℂ) = (uhpOrbitPt h hmaps m : ℂ) := by
      rw [← hγz₁, h0, hγ0]
    exact uhpOrbitPt_succ_sub_ne_zero hmaps hinf m (sub_eq_zero.mpr heq)
  let t₀ : ℝ := Real.tanh (R₀ / 2) / Real.tanh (R / 2)
  have htR_pos : 0 < Real.tanh (R / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (half_pos hR_pos)) (Real.cosh_pos _)
  have ht₀_lt : t₀ < 1 := by
    dsimp only [t₀]
    rw [div_lt_one htR_pos]
    refine (Real.artanh_lt_artanh_iff
      ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
      ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).mp ?_
    rw [Real.artanh_tanh, Real.artanh_tanh]
    linarith
  have ht₀_nn : 0 ≤ t₀ := by
    dsimp only [t₀]
    refine div_nonneg ?_ htR_pos.le
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (div_nonneg hR₀_nn zero_le_two)) (Real.cosh_pos _).le
  let C_tail : ℝ := ((1 + ‖z₁‖) ^ 2 / ‖z₁‖) * (t₀ / (1 - t₀) ^ 2)
  have hC_tail_bound : ∀ n ≥ m, ∀ w ∈ K, ‖bpNorm h hmaps n w‖ ≤ C_tail := by
    intro n hn w hw
    let F : ℂ → ℂ := fun u ↦ (h^[n - m] (γ u) - (uhpOrbitPt h hmaps n : ℂ)) /
      ((uhpOrbitPt h hmaps (n + 1) : ℂ) - (uhpOrbitPt h hmaps n : ℂ))
    have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) 1) :=
      (((iterate_differentiableOn_upperHalfPlaneSet hh hmaps (n - m)).comp hγ_diff
        (hγ_bij.mapsTo.mono_right (uhpBall_subset_upperHalfPlaneSet _ _))).sub
        (differentiableOn_const _)).div_const _
    have hF_inj : InjOn F (ball (0 : ℂ) 1) := by
      intro u₁ hu₁ u₂ hu₂ heq
      have hden := uhpOrbitPt_succ_sub_ne_zero hmaps hinf n
      have hsub : h^[n - m] (γ u₁) = h^[n - m] (γ u₂) :=
        sub_left_inj.mp ((div_left_inj₀ hden).mp heq)
      have hγ_eq : γ u₁ = γ u₂ :=
        hm_inj m le_rfl (n - m) (hγ_bij.mapsTo hu₁) (hγ_bij.mapsTo hu₂) hsub
      exact hγ_bij.injOn hu₁ hu₂ hγ_eq
    have hF0 : F 0 = 0 := by
      dsimp only [F]
      rw [hγ0, uhpOrbitPt_coe h hmaps m, ← Function.iterate_add_apply, Nat.sub_add_cancel hn,
        ← uhpOrbitPt_coe h hmaps n, sub_self, zero_div]
    have hFz₁ : F z₁ = 1 := by
      dsimp only [F]
      rw [hγz₁, uhpOrbitPt_coe h hmaps (m + 1), ← Function.iterate_add_apply,
        show n - m + (m + 1) = n + 1 by omega, ← uhpOrbitPt_coe h hmaps (n + 1)]
      exact div_self (uhpOrbitPt_succ_sub_ne_zero hmaps hinf n)
    have hgrowth :=
      (koebe_bounds_of_injOn_ball_zero_one hF_diff hF_inj hF0 hz₁_ball hz₁_ne hFz₁).2.2.1
    obtain ⟨hw_im, hw_d⟩ := mem_uhpClosedBall_iff.mp (hK_ball hw)
    have hhm_mem : h^[m] w ∈ uhpBall (uhpOrbitPt h hmaps m) R := by
      have h0 : w ∈ uhpBall (uhpOrbitPt h hmaps 0) R :=
        mem_uhpBall_iff.mpr ⟨hw_im, by
          have heq0 : uhpOrbitPt h hmaps 0 = UpperHalfPlane.I := UpperHalfPlane.ext (by simp)
          rw [heq0]; exact hw_d.trans_lt hR₀_lt⟩
      simpa using mapsTo_uhpBall_iterate_h hh hmaps 0 m R h0
    obtain ⟨u, hu_ball, hγu, hu_norm⟩ := hγ_pre (h^[m] w) hhm_mem
    have hdist_le : dist (⟨h^[m] w, (mem_uhpBall_iff.mp hhm_mem).1⟩ : ℍ)
        (uhpOrbitPt h hmaps m) ≤ R₀ := by
      have hsp := dist_uhp_map_le (iterate_differentiableOn_upperHalfPlaneSet hh hmaps m)
        (hmaps.iterate m)
        ⟨w, hw_im⟩ UpperHalfPlane.I
      have hm_eq : (⟨h^[m] (UpperHalfPlane.I : ℂ),
          (hmaps.iterate m (by simp [upperHalfPlaneSet]))⟩ : ℍ) = uhpOrbitPt h hmaps m :=
        UpperHalfPlane.ext (by simp)
      rw [hm_eq] at hsp
      exact hsp.trans hw_d
    have hu_le_t₀ : ‖u‖ ≤ t₀ := by
      rw [hu_norm]
      refine div_le_div_of_nonneg_right ?_ htR_pos.le
      rcases eq_or_lt_of_le hdist_le with heq | hlt
      · rw [heq]
      · exact le_of_lt ((Real.artanh_lt_artanh_iff
          ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
          ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).mp
          (by rw [Real.artanh_tanh, Real.artanh_tanh]; linarith))
    have hbp_eq : bpNorm h hmaps n w = F u := by
      dsimp only [bpNorm, F]
      rw [hγu, ← Function.iterate_add_apply, Nat.sub_add_cancel hn]
    rw [hbp_eq]
    have hfu := hgrowth u hu_ball
    have hfrac_le : ‖u‖ / (1 - ‖u‖) ^ 2 ≤ t₀ / (1 - t₀) ^ 2 := by
      have h1 : 0 < 1 - t₀ := sub_pos.mpr ht₀_lt
      have h2 : (1 - t₀) ^ 2 ≤ (1 - ‖u‖) ^ 2 :=
        pow_le_pow_left₀ h1.le (by linarith) 2
      exact div_le_div₀ ht₀_nn hu_le_t₀ (pow_pos h1 2) h2
    exact hfu.trans (mul_le_mul_of_nonneg_left hfrac_le (by positivity))
  have hfin_bd : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ K, ‖bpNorm h hmaps j w‖ ≤ C := fun j ↦ by
    obtain ⟨C, hC⟩ := (hKc.image_of_continuousOn
      ((differentiableOn_bpNorm hh hmaps j).continuousOn.mono hKsub)).isBounded.subset_closedBall
      (0 : ℂ)
    refine ⟨max C 0, le_max_right C 0, fun w hw ↦ ?_⟩
    have hmem := hC (mem_image_of_mem _ hw)
    rw [mem_closedBall_zero_iff] at hmem
    exact hmem.trans (le_max_left C 0)
  choose Cfin hCfin_nn hCfin_le using hfin_bd
  refine ⟨max C_tail 0 + ∑ j ∈ Finset.range m, Cfin j, fun n w hw ↦ ?_⟩
  by_cases hnm : m ≤ n
  · have hsum_nn : 0 ≤ ∑ j ∈ Finset.range m, Cfin j :=
      Finset.sum_nonneg fun j _ ↦ hCfin_nn j
    exact (hC_tail_bound n hnm w hw).trans (by linarith [le_max_left C_tail 0])
  · have hlt : n ∈ Finset.range m := Finset.mem_range.mpr (Nat.lt_of_not_ge hnm)
    have hle_sum : Cfin n ≤ ∑ j ∈ Finset.range m, Cfin j :=
      Finset.single_le_sum (fun j _ ↦ hCfin_nn j) hlt
    exact (hCfin_le n w hw).trans (by linarith [le_max_right C_tail 0])

private lemma eq_const_of_im_nonneg_of_im_zero {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet)
    (hnn : ∀ w ∈ upperHalfPlaneSet, 0 ≤ (g w).im) {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) (h0 :
      (g z₀).im = 0) :
    ∀ w ∈ upperHalfPlaneSet, g w = g z₀ := by
  let E : ℂ → ℂ := fun w ↦ Complex.exp (I * g w)
  have hE_diff : DifferentiableOn ℂ E upperHalfPlaneSet := (hg.const_mul I).cexp
  have hEz₀ : ‖E z₀‖ = 1 := by
    rw [show E z₀ = Complex.exp (I * g z₀) from rfl, Complex.norm_exp]
    have hre : (I * g z₀).re = -(g z₀).im := by simp [Complex.mul_re]
    rw [hre, h0, neg_zero, Real.exp_zero]
  have hE_max : IsMaxOn (norm ∘ E) upperHalfPlaneSet z₀ := fun w hw ↦ by
    change ‖E w‖ ≤ ‖E z₀‖
    rw [hEz₀, show E w = Complex.exp (I * g w) from rfl, Complex.norm_exp]
    have hre : (I * g w).re = -(g w).im := by simp [Complex.mul_re]
    rw [hre]
    exact Real.exp_le_one_iff.mpr (by linarith [hnn w hw])
  have hE_const : EqOn E (Function.const ℂ (E z₀)) upperHalfPlaneSet :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_halfSpace_im_gt 0).isPreconnected isOpen_upperHalfPlaneSet
      hE_diff hz₀ hE_max
  have hd_zero : ∀ w ∈ upperHalfPlaneSet, deriv g w = 0 := fun w hw ↦ by
    have hdE1 : HasDerivAt E (E w * (I * deriv g w)) w :=
      (((hg.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hw)).hasDerivAt).const_mul I).cexp
    have hdE2 : HasDerivAt E 0 w :=
      (hasDerivAt_const w (E z₀)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hw) hE_const)
    have hmul0 := hdE1.unique hdE2
    rw [mul_eq_zero, or_iff_right (Complex.exp_ne_zero _), mul_eq_zero,
      or_iff_right Complex.I_ne_zero] at hmul0
    exact hmul0
  exact fun w hw ↦ isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected
    hg hd_zero hw hz₀

private lemma norm_sub_one_div_le_of_im_nonneg {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet)
    (hnn : ∀ w ∈ upperHalfPlaneSet, 0 ≤ (g w).im) (hgI : g I ≠ 0) (ζ : ℍ) :
    ‖g ζ / g I - 1‖ ≤ Real.exp (dist ζ UpperHalfPlane.I) - 1 := by
  rcases eq_or_lt_of_le (hnn I (by simp)) with him0 | him_pos
  · have hconst := eq_const_of_im_nonneg_of_im_zero hg hnn (by simp) him0.symm ζ
      (ζ.im_pos)
    rw [hconst, div_self hgI, sub_self, norm_zero]
    linarith [Real.one_le_exp (dist_nonneg (x := ζ) (y := UpperHalfPlane.I))]
  · have hmaps : MapsTo g upperHalfPlaneSet upperHalfPlaneSet :=
      mapsTo_upperHalfPlaneSet_of_im_nonneg_of_exists_im_pos hg hnn (by simp) him_pos
    have hsp := dist_uhp_map_le hg hmaps ζ UpperHalfPlane.I
    let u : ℍ := ⟨g ζ, (hmaps (ζ.im_pos))⟩
    let v : ℍ := ⟨g I, him_pos⟩
    have hcoe : dist (u : ℂ) (v : ℂ) ≤ v.im * (Real.exp (dist u v) - 1) :=
      UpperHalfPlane.dist_coe_le u v
    have hdist_le : dist u v ≤ dist ζ UpperHalfPlane.I := hsp
    have hexp_le : Real.exp (dist u v) - 1 ≤ Real.exp (dist ζ UpperHalfPlane.I) - 1 :=
      sub_le_sub_right (Real.exp_le_exp.mpr hdist_le) 1
    have him_le : v.im ≤ ‖g I‖ := by
      have habs := Complex.abs_im_le_norm (g I)
      rwa [abs_of_pos him_pos] at habs
    have hnum : ‖g ζ - g I‖ ≤ ‖g I‖ * (Real.exp (dist ζ UpperHalfPlane.I) - 1) := by
      have h1 : ‖g ζ - g I‖ ≤ v.im * (Real.exp (dist u v) - 1) := by
        simpa [u, v, Complex.dist_eq] using hcoe
      have h2 : v.im * (Real.exp (dist u v) - 1) ≤
          ‖g I‖ * (Real.exp (dist ζ UpperHalfPlane.I) - 1) :=
        mul_le_mul him_le hexp_le
          (by linarith [Real.one_le_exp (dist_nonneg (x := u) (y := v))]) (norm_nonneg _)
      exact h1.trans h2
    rw [show g ζ / g I - 1 = (g ζ - g I) / g I by field_simp [hgI], norm_div,
      div_le_iff₀ (norm_pos_iff.mpr hgI)]
    linarith

private lemma zeroStep_uhpRescaled_I_tendsto {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
    (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet) (hc0 : uhpOrbitInfStep h hmaps = 0)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) :
    Tendsto (fun k ↦ uhpRescaled h hmaps (φ k) I) atTop (𝓝 I) := by
  have hc_lim : Tendsto (fun k ↦ uhpOrbitStep h hmaps (φ k)) atTop (𝓝 0) :=
    hc0 ▸ (tendsto_uhpOrbitStep hh hmaps).comp hφ_mono.tendsto_atTop
  have hcoe_le : ∀ k : ℕ, dist (uhpRescaled h hmaps (φ k) I) I ≤
      Real.exp (uhpOrbitStep h hmaps (φ k)) - 1 := fun k ↦ by
    let ΦIH : ℍ := ⟨uhpRescaled h hmaps (φ k) I,
      (mapsTo_uhpRescaled hmaps (φ k) (by simp [upperHalfPlaneSet]))⟩
    have hd : dist ΦIH UpperHalfPlane.I = uhpOrbitStep h hmaps (φ k) := by
      have hΦI_eq : uhpRescaled h hmaps (φ k) I =
          uhpOrbitAffineInv h hmaps (φ k) (uhpOrbitPt h hmaps (φ k + 1)) := by
        rw [uhpRescaled_def, uhpOrbitAffine_apply_I, uhpOrbitPt_coe, uhpOrbitPt_coe,
          Function.iterate_succ_apply']
      have hI_eq : (UpperHalfPlane.I : ℂ) =
          uhpOrbitAffineInv h hmaps (φ k) (uhpOrbitPt h hmaps (φ k)) := by
        rw [← uhpOrbitAffine_apply_I hmaps (φ k), uhpOrbitAffineInv_uhpOrbitAffine]; rfl
      have h1 : ΦIH = ⟨uhpOrbitAffineInv h hmaps (φ k) (uhpOrbitPt h hmaps (φ k + 1)),
          (mapsTo_uhpOrbitAffineInv hmaps (φ k)
            ((uhpOrbitPt h hmaps (φ k + 1)).im_pos))⟩ :=
        UpperHalfPlane.ext hΦI_eq
      have h2 : (UpperHalfPlane.I : ℍ) =
          ⟨uhpOrbitAffineInv h hmaps (φ k) (uhpOrbitPt h hmaps (φ k)),
            (mapsTo_uhpOrbitAffineInv hmaps (φ k)
              ((uhpOrbitPt h hmaps (φ k)).im_pos))⟩ :=
        UpperHalfPlane.ext hI_eq
      rw [h1, h2, dist_uhpOrbitAffineInv, uhpOrbitStep_def]
    simpa [ΦIH, UpperHalfPlane.coe_I, Complex.I_im, one_mul, hd] using
      UpperHalfPlane.dist_coe_le ΦIH UpperHalfPlane.I
  have hzero : Tendsto (fun k ↦ Real.exp (uhpOrbitStep h hmaps (φ k)) - 1) atTop (𝓝 0) := by
    simpa using (Real.continuous_exp.tendsto 0).comp hc_lim |>.sub_const 1
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) hcoe_le hzero)

private lemma exists_zeroStep_intertwiner {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
    (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (hinf : ∀ w ∈ upperHalfPlaneSet, Tendsto (fun n : ℕ ↦ h^[n] w) atTop (cobounded ℂ))
    (hc0 : uhpOrbitInfStep h hmaps = 0) :
    ∃ σ : ℂ → ℂ, DifferentiableOn ℂ σ upperHalfPlaneSet ∧ σ I = 0 ∧
      (∀ w ∈ upperHalfPlaneSet, σ (h w) = σ w + 1) ∧
      (∀ R : ℝ, 0 < R → ∃ N : ℕ, ∀ m ≥ N, InjOn σ (uhpBall (uhpOrbitPt h hmaps m) R)) := by
  obtain ⟨φ, σ, hφ_mono, hσ_diff, hconv⟩ := TauCeti.montel isOpen_upperHalfPlaneSet
    (differentiableOn_bpNorm hh hmaps) (isLocallyBoundedOn_bpNorm hh hmaps hinf)
  have hσI : σ I = 0 := tendsto_nhds_unique (hconv.tendsto_at (by simp [upperHalfPlaneSet]))
    (tendsto_const_nhds.congr fun k ↦ (bpNorm_I hmaps (φ k)).symm)
  have hσhI : σ (h I) = 1 := tendsto_nhds_unique (hconv.tendsto_at (hmaps (by simp)))
    (tendsto_const_nhds.congr fun k ↦ (bpNorm_h_I hmaps hinf (φ k)).symm)
  have hsemi : ∀ w ∈ upperHalfPlaneSet, σ (h w) = σ w + 1 := by
    intro w hw
    have hΦI_tend : Tendsto (fun k ↦ uhpRescaled h hmaps (φ k) I) atTop (𝓝 I) :=
      zeroStep_uhpRescaled_I_tendsto hh hmaps hc0 hφ_mono
    let fH : ℕ → ℍ := fun k ↦
      ⟨uhpOrbitAffineInv h hmaps (φ k) (h^[φ k] w),
        (mapsTo_uhpOrbitAffineInv hmaps (φ k) (hmaps.iterate (φ k) hw))⟩
    have hΦI_sub : ∀ k : ℕ, uhpRescaled h hmaps (φ k) I - I =
        ((uhpOrbitPt h hmaps (φ k + 1) : ℂ) - (uhpOrbitPt h hmaps (φ k) : ℂ)) /
          ((uhpOrbitPt h hmaps (φ k)).im : ℂ) := fun k ↦ by
      have hI_eq : I = uhpOrbitAffineInv h hmaps (φ k) (uhpOrbitPt h hmaps (φ k)) := by
        rw [← uhpOrbitAffine_apply_I hmaps (φ k), uhpOrbitAffineInv_uhpOrbitAffine]
      rw [uhpRescaled_def, uhpOrbitAffine_apply_I, hI_eq, uhpOrbitAffineInv_def,
        uhpOrbitAffineInv_def, uhpOrbitPt_coe, uhpOrbitPt_coe, Function.iterate_succ_apply']
      ring
    have hf_sub : ∀ k : ℕ, (fH k : ℂ) - I =
        (uhpRescaled h hmaps (φ k) I - I) * bpNorm h hmaps (φ k) w := fun k ↦ by
      have hy_ne : ((uhpOrbitPt h hmaps (φ k)).im : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (uhpOrbitPt h hmaps (φ k)).im_pos.ne'
      have hden := uhpOrbitPt_succ_sub_ne_zero hmaps hinf (φ k)
      have hI_eq : I = uhpOrbitAffineInv h hmaps (φ k) (uhpOrbitPt h hmaps (φ k)) := by
        rw [← uhpOrbitAffine_apply_I hmaps (φ k), uhpOrbitAffineInv_uhpOrbitAffine]
      have hf_eq : (fH k : ℂ) - I =
          (h^[φ k] w - (uhpOrbitPt h hmaps (φ k) : ℂ)) / ((uhpOrbitPt h hmaps (φ k)).im : ℂ) := by
        change uhpOrbitAffineInv h hmaps (φ k) (h^[φ k] w) - I = _
        rw [hI_eq, uhpOrbitAffineInv_def, uhpOrbitAffineInv_def]
        ring
      rw [hf_eq, hΦI_sub k]
      dsimp only [bpNorm]
      field_simp [hy_ne, hden]
    have hf_tend_C : Tendsto (fun k ↦ (fH k : ℂ)) atTop (𝓝 I) := by
      have hmul : Tendsto (fun k ↦ (uhpRescaled h hmaps (φ k) I - I) * bpNorm h hmaps (φ k) w)
          atTop (𝓝 ((I - I) * σ w)) :=
        (hΦI_tend.sub tendsto_const_nhds).mul (hconv.tendsto_at hw)
      simp only [sub_self, zero_mul] at hmul
      have hadd := hmul.add (tendsto_const_nhds (x := I))
      simpa using hadd.congr fun k ↦ by rw [← hf_sub k, sub_add_cancel]
    have hf_tend : Tendsto fH atTop (𝓝 UpperHalfPlane.I) :=
      UpperHalfPlane.isEmbedding_coe.tendsto_nhds_iff.mpr hf_tend_C
    have hdist_zero : Tendsto (fun k ↦ dist (fH k) UpperHalfPlane.I) atTop (𝓝 0) := by
      simpa [dist_self] using hf_tend.dist (tendsto_const_nhds (x := UpperHalfPlane.I))
    have hdiff_eq : ∀ k : ℕ, bpNorm h hmaps (φ k) (h w) - bpNorm h hmaps (φ k) w =
        (uhpRescaled h hmaps (φ k) (fH k) - (fH k : ℂ)) /
          (uhpRescaled h hmaps (φ k) I - I) := fun k ↦ by
      have hy_ne : ((uhpOrbitPt h hmaps (φ k)).im : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (uhpOrbitPt h hmaps (φ k)).im_pos.ne'
      have hden := uhpOrbitPt_succ_sub_ne_zero hmaps hinf (φ k)
      have hnum : uhpRescaled h hmaps (φ k) (fH k) - (fH k : ℂ) =
          (h^[φ k] (h w) - h^[φ k] w) / ((uhpOrbitPt h hmaps (φ k)).im : ℂ) := by
        change uhpRescaled h hmaps (φ k) (uhpOrbitAffineInv h hmaps (φ k) (h^[φ k] w)) -
          uhpOrbitAffineInv h hmaps (φ k) (h^[φ k] w) = _
        rw [uhpRescaled_def, uhpOrbitAffine_uhpOrbitAffineInv, ← Function.iterate_succ_apply' h,
          Function.iterate_succ_apply, uhpOrbitAffineInv_def, uhpOrbitAffineInv_def]
        ring
      rw [hnum, hΦI_sub k]
      dsimp only [bpNorm]
      field_simp [hy_ne, hden]
      ring
    have hdiff_tend1 :
        Tendsto (fun k ↦ bpNorm h hmaps (φ k) (h w) - bpNorm h hmaps (φ k) w) atTop (𝓝 1) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (g := fun k ↦ Real.exp (dist (fH k) UpperHalfPlane.I) - 1)
          (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_)
      · rw [hdiff_eq k]
        let gk : ℂ → ℂ := fun ζ ↦ uhpRescaled h hmaps (φ k) ζ - ζ
        have hgk_diff : DifferentiableOn ℂ gk upperHalfPlaneSet :=
          (differentiableOn_uhpRescaled hh hmaps (φ k)).sub differentiableOn_id
        have hgk_nn : ∀ ζ ∈ upperHalfPlaneSet, 0 ≤ (gk ζ).im := fun ζ hζ ↦ by
          have := im_le_uhpRescaled_im hh hmaps hinf (φ k) hζ
          dsimp only [gk]; simp only [Complex.sub_im]; linarith
        have hgk_I_ne : gk I ≠ 0 := fun h0 ↦ by
          have h1 : uhpRescaled h hmaps (φ k) I = I := sub_eq_zero.mp h0
          rw [uhpRescaled_def, uhpOrbitAffine_apply_I] at h1
          have h2 := congrArg (uhpOrbitAffine h hmaps (φ k)) h1
          rw [uhpOrbitAffine_uhpOrbitAffineInv, uhpOrbitAffine_apply_I] at h2
          have h3 : (uhpOrbitPt h hmaps (φ k + 1) : ℂ) = (uhpOrbitPt h hmaps (φ k) : ℂ) := by
            rw [uhpOrbitPt_coe, uhpOrbitPt_coe, Function.iterate_succ_apply', ← uhpOrbitPt_coe]
            exact h2
          exact uhpOrbitPt_succ_sub_ne_zero hmaps hinf (φ k) (sub_eq_zero.mpr h3)
        exact norm_sub_one_div_le_of_im_nonneg hgk_diff hgk_nn hgk_I_ne (fH k)
      · simpa using (Real.continuous_exp.tendsto 0).comp hdist_zero |>.sub_const 1
    have hdiff_tend2 : Tendsto (fun k ↦ bpNorm h hmaps (φ k) (h w) - bpNorm h hmaps (φ k) w)
        atTop (𝓝 (σ (h w) - σ w)) :=
      (hconv.tendsto_at (hmaps hw)).sub (hconv.tendsto_at hw)
    have hsub1 : σ (h w) - σ w = 1 := tendsto_nhds_unique hdiff_tend2 hdiff_tend1
    linear_combination hsub1
  have hinj : ∀ R : ℝ, 0 < R → ∃ N : ℕ, ∀ m ≥ N, InjOn σ (uhpBall (uhpOrbitPt h hmaps m) R) := by
    intro R hR
    obtain ⟨N, hN⟩ := exists_injOn_uhpBall hh hmaps hinf R
    refine ⟨N, fun m hm ↦ ?_⟩
    have hsub := uhpBall_subset_upperHalfPlaneSet (uhpOrbitPt h hmaps m) R
    have hhurw := TauCeti.hurwitz_injOn (isOpen_uhpBall _ _)
      (isConnected_uhpBall _ hR).isPreconnected
      (Eventually.of_forall fun k ↦ (differentiableOn_bpNorm hh hmaps (φ k)).mono hsub)
      (hconv.mono hsub)
      (Frequently.of_forall fun k z₁ hz₁ z₂ hz₂ heq ↦ by
        have hden := uhpOrbitPt_succ_sub_ne_zero hmaps hinf (φ k)
        exact hN m hm (φ k) hz₁ hz₂ (sub_left_inj.mp ((div_left_inj₀ hden).mp heq)))
    rcases hhurw with hinj_m | ⟨v, hv⟩
    · exact hinj_m
    · exfalso
      have hwm_mem : (uhpOrbitPt h hmaps m : ℂ) ∈ uhpBall (uhpOrbitPt h hmaps m) R :=
        mem_uhpBall_iff.mpr ⟨(uhpOrbitPt h hmaps m).im_pos, by
          have hself : (⟨(uhpOrbitPt h hmaps m : ℂ), (uhpOrbitPt h hmaps m).im_pos⟩ : ℍ) =
              uhpOrbitPt h hmaps m := UpperHalfPlane.ext rfl
          rw [hself, dist_self]; exact hR⟩
      have heq_all : EqOn σ (fun _ ↦ v) upperHalfPlaneSet :=
        (hσ_diff.analyticOnNhd isOpen_upperHalfPlaneSet).eqOn_of_preconnected_of_eventuallyEq
          analyticOnNhd_const (convex_halfSpace_im_gt 0).isPreconnected (hsub hwm_mem)
          (Filter.eventually_of_mem ((isOpen_uhpBall _ _).mem_nhds hwm_mem) hv)
      have h0 := heq_all (by simp [upperHalfPlaneSet] : I ∈ upperHalfPlaneSet)
      have h1 := heq_all (hmaps (by simp [upperHalfPlaneSet] : I ∈ upperHalfPlaneSet))
      rw [hσI] at h0; rw [hσhI] at h1
      exact zero_ne_one (h0.trans h1.symm)
  exact ⟨σ, hσ_diff, hσI, hsemi, hinj⟩

private lemma zeroStep_sigma_orbit {h σ : ℂ → ℂ}
    (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (hσI : σ I = 0) (hsemi : ∀ w ∈ upperHalfPlaneSet, σ (h w) = σ w + 1) :
    ∀ n : ℕ, σ (uhpOrbitPt h hmaps n : ℂ) = (n : ℂ)
  | 0 => by rw [uhpOrbitPt_coe]; simpa using hσI
  | n + 1 => by
      rw [uhpOrbitPt_coe, Function.iterate_succ_apply', hsemi _ (hmaps.iterate n (by
        simp [upperHalfPlaneSet])),
        ← uhpOrbitPt_coe h hmaps n, zeroStep_sigma_orbit hmaps hσI hsemi n]
      push_cast; ring

private lemma zeroStep_sigma_iterate {h σ : ℂ → ℂ}
    (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (hsemi : ∀ w ∈ upperHalfPlaneSet, σ (h w) = σ w + 1) :
    ∀ (n : ℕ) {w : ℂ}, w ∈ upperHalfPlaneSet → σ (h^[n] w) = σ w + (n : ℂ)
  | 0, _, _ => by simp
  | n + 1, w, hw => by
      rw [Function.iterate_succ_apply', hsemi _ (hmaps.iterate n hw),
        zeroStep_sigma_iterate hmaps hsemi n hw]
      push_cast; ring

private lemma zeroStep_koebe_covering {h σ : ℂ → ℂ} (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
    (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (hinf : ∀ w ∈ upperHalfPlaneSet, Tendsto (fun n : ℕ ↦ h^[n] w) atTop (cobounded ℂ))
    (hc0 : uhpOrbitInfStep h hmaps = 0) (hσ_diff : DifferentiableOn ℂ σ upperHalfPlaneSet)
    (hσI : σ I = 0) (hsemi : ∀ w ∈ upperHalfPlaneSet, σ (h w) = σ w + 1)
    {R0 : ℝ} (hR0_gt : uhpOrbitStep h hmaps 0 < R0) {N0 : ℕ}
    (hN0 : ∀ m ≥ N0, InjOn σ (uhpBall (uhpOrbitPt h hmaps m) R0)) :
    ∀ r : ℝ, ∃ M : ℕ, ∀ m ≥ M,
      ball (m : ℂ) r ⊆ σ '' uhpBall (uhpOrbitPt h hmaps m) R0 := by
  intro r
  have hR0_pos : 0 < R0 := lt_of_le_of_lt (uhpOrbitStep_def h hmaps 0 ▸ dist_nonneg) hR0_gt
  have htR0_pos : 0 < Real.tanh (R0 / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (half_pos hR0_pos)) (Real.cosh_pos _)
  have ht_zero : Tendsto
      (fun m : ℕ ↦ Real.tanh (uhpOrbitStep h hmaps m / 2) / Real.tanh (R0 / 2))
      atTop (𝓝 0) := by
    have hstep : Tendsto (fun m : ℕ ↦ uhpOrbitStep h hmaps m / 2) atTop (𝓝 0) := by
      simpa [hc0] using (tendsto_uhpOrbitStep hh hmaps).div_const 2
    have htanh : Tendsto (fun m : ℕ ↦ Real.tanh (uhpOrbitStep h hmaps m / 2)) atTop (𝓝 0) := by
      have hcont : Continuous Real.tanh := by
        have : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
        rw [this]
        exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'
      simpa [Function.comp_def, Real.tanh_zero] using (hcont.tendsto 0).comp hstep
    simpa using htanh.div_const (Real.tanh (R0 / 2))
  have hrad_top : Tendsto (fun m : ℕ ↦
      (1 / 4 : ℝ) * ((1 - Real.tanh (uhpOrbitStep h hmaps m / 2) / Real.tanh (R0 / 2)) ^ 2 /
        (Real.tanh (uhpOrbitStep h hmaps m / 2) / Real.tanh (R0 / 2)))) atTop atTop := by
    have hpos : ∀ m : ℕ, 0 < Real.tanh (uhpOrbitStep h hmaps m / 2) / Real.tanh (R0 / 2) :=
      fun m ↦ by
        refine div_pos ?_ htR0_pos
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_pos (Real.sinh_pos_iff.mpr (half_pos (uhpOrbitStep_pos hmaps hinf m)))
          (Real.cosh_pos _)
    have hnhds : Tendsto
        (fun m : ℕ ↦ Real.tanh (uhpOrbitStep h hmaps m / 2) / Real.tanh (R0 / 2))
        atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht_zero, Eventually.of_forall hpos⟩
    have hinv : Tendsto (fun m : ℕ ↦
        (Real.tanh (uhpOrbitStep h hmaps m / 2) / Real.tanh (R0 / 2))⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp hnhds
    have hnum : Tendsto (fun m : ℕ ↦
        (1 - Real.tanh (uhpOrbitStep h hmaps m / 2) / Real.tanh (R0 / 2)) ^ 2) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht_zero).pow 2
    have hprod := Filter.Tendsto.pos_mul_atTop zero_lt_one hnum hinv
    have hprod4 := Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4) hprod
    exact hprod4.congr fun m ↦ by ring
  obtain ⟨M1, hM1⟩ := eventually_atTop.mp (tendsto_atTop.mp hrad_top r)
  refine ⟨max N0 M1, fun m hm ↦ ?_⟩
  obtain ⟨γ, hγ_diff, hγ_bij, hγ0, hγ_pre⟩ :=
    exists_bijOn_uhpBall_ball_zero_one (uhpOrbitPt h hmaps m) hR0_pos
  have hwm1_mem : (uhpOrbitPt h hmaps (m + 1) : ℂ) ∈ uhpBall (uhpOrbitPt h hmaps m) R0 := by
    refine mem_uhpBall_iff.mpr ⟨(uhpOrbitPt h hmaps (m + 1)).im_pos, ?_⟩
    rw [← uhpOrbitStep_def]
    exact (uhpOrbitStep_antitone hh hmaps (Nat.zero_le m)).trans_lt hR0_gt
  obtain ⟨z₁, hz₁_ball, hγz₁, hz₁_norm⟩ := hγ_pre _ hwm1_mem
  have hz₁_ne : z₁ ≠ 0 := fun h0 ↦ by
    have heq : (uhpOrbitPt h hmaps (m + 1) : ℂ) = (uhpOrbitPt h hmaps m : ℂ) := by
      rw [← hγz₁, h0, hγ0]
    exact uhpOrbitPt_succ_sub_ne_zero hmaps hinf m (sub_eq_zero.mpr heq)
  let F : ℂ → ℂ := fun u ↦ σ (γ u) - (m : ℂ)
  have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) 1) :=
    (hσ_diff.comp hγ_diff (hγ_bij.mapsTo.mono_right (uhpBall_subset_upperHalfPlaneSet _ _))).sub
      (differentiableOn_const _)
  have hF_inj : InjOn F (ball (0 : ℂ) 1) := fun u₁ hu₁ u₂ hu₂ heq ↦
    hγ_bij.injOn hu₁ hu₂ (hN0 m (le_trans (le_max_left _ _) hm)
      (hγ_bij.mapsTo hu₁) (hγ_bij.mapsTo hu₂) (sub_left_inj.mp heq))
  have hF0 : F 0 = 0 := by
    dsimp only [F]; rw [hγ0, zeroStep_sigma_orbit hmaps hσI hsemi m, sub_self]
  have hFz₁ : F z₁ = 1 := by
    dsimp only [F]; rw [hγz₁, zeroStep_sigma_orbit hmaps hσI hsemi (m + 1)]; push_cast; ring
  have hkoebe :=
    (koebe_bounds_of_injOn_ball_zero_one hF_diff hF_inj hF0 hz₁_ball hz₁_ne hFz₁).2.2.2
  intro ζ hζ
  have hζ_shift : ζ - (m : ℂ) ∈ ball (0 : ℂ) ((1 / 4 : ℝ) * ((1 - ‖z₁‖) ^ 2 / ‖z₁‖)) := by
    rw [mem_ball_zero_iff]
    rw [mem_ball, Complex.dist_eq] at hζ
    have hge := hM1 m (le_trans (le_max_right _ _) hm)
    have hnorm_eq : ‖z₁‖ = Real.tanh (uhpOrbitStep h hmaps m / 2) / Real.tanh (R0 / 2) := by
      have heq_m1 : (⟨(uhpOrbitPt h hmaps (m + 1) : ℂ), (mem_uhpBall_iff.mp hwm1_mem).1⟩ : ℍ) =
          uhpOrbitPt h hmaps (m + 1) := UpperHalfPlane.ext rfl
      rw [uhpOrbitStep_def, ← heq_m1]
      exact hz₁_norm
    rw [hnorm_eq]
    exact hζ.trans_le hge
  obtain ⟨u, hu_ball, hFu⟩ := hkoebe hζ_shift
  exact ⟨γ u, hγ_bij.mapsTo hu_ball, by dsimp only [F] at hFu; linear_combination hFu⟩

private lemma zeroStep_chart_compat {h σ : ℂ → ℂ} (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
    (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet) {R0 : ℝ} {N_big : ℕ → ℕ}
    (hN_inj : ∀ k m, N_big k ≤ m →
      InjOn σ (uhpBall (uhpOrbitPt h hmaps m)
        (R0 + (k : ℝ) + 2 * ((k : ℝ) + 1) * uhpOrbitStep h hmaps 0 + 1)))
    {m₁ k₁ m₂ k₂ : ℕ} (hm₁ : N_big k₁ ≤ m₁) (hm₂ : N_big k₂ ≤ m₂) {u₁ u₂ : ℂ}
    (hu₁ : u₁ ∈ uhpBall (uhpOrbitPt h hmaps m₁) (R0 + (k₁ : ℝ)))
    (hu₂ : u₂ ∈ uhpBall (uhpOrbitPt h hmaps m₂) (R0 + (k₂ : ℝ)))
    (hσu₁ : σ u₁ ∈ ball (m₁ : ℂ) ((k₁ : ℝ) + 1))
    (hσu₂ : σ u₂ ∈ ball (m₂ : ℂ) ((k₂ : ℝ) + 1)) (heq : σ u₁ = σ u₂) : u₁ = u₂ := by
  have hd0_nn : 0 ≤ uhpOrbitStep h hmaps 0 := by
    rw [uhpOrbitStep_def]; exact dist_nonneg
  have hcompat_le : ∀ {a₁ b₁ a₂ b₂ : ℕ} {x₁ x₂ : ℂ}, N_big b₂ ≤ a₂ → b₁ ≤ b₂ →
      x₁ ∈ uhpBall (uhpOrbitPt h hmaps a₁) (R0 + (b₁ : ℝ)) →
      x₂ ∈ uhpBall (uhpOrbitPt h hmaps a₂) (R0 + (b₂ : ℝ)) →
      σ x₁ ∈ ball (a₁ : ℂ) ((b₁ : ℝ) + 1) → σ x₂ ∈ ball (a₂ : ℂ) ((b₂ : ℝ) + 1) →
      σ x₁ = σ x₂ → x₁ = x₂ := by
    intro a₁ b₁ a₂ b₂ x₁ x₂ ha₂ hb hx₁ hx₂ hBx₁ hBx₂ hσeq
    have hdist_m : |(a₁ : ℝ) - (a₂ : ℝ)| ≤ 2 * ((b₂ : ℝ) + 1) := by
      have htri := dist_triangle (a₁ : ℂ) (σ x₁) (a₂ : ℂ)
      have h1 : dist (a₁ : ℂ) (σ x₁) < (b₁ : ℝ) + 1 := by rwa [dist_comm]
      have h2 : dist (σ x₁) (a₂ : ℂ) < (b₂ : ℝ) + 1 := by rw [hσeq]; exact hBx₂
      have hcast : dist (a₁ : ℂ) (a₂ : ℂ) = |(a₁ : ℝ) - (a₂ : ℝ)| := by
        rw [Complex.dist_eq, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hbR : (b₁ : ℝ) ≤ (b₂ : ℝ) := Nat.cast_le.mpr hb
      linarith
    have hx₁_big : x₁ ∈ uhpBall (uhpOrbitPt h hmaps a₂)
        (R0 + (b₂ : ℝ) + 2 * ((b₂ : ℝ) + 1) * uhpOrbitStep h hmaps 0 + 1) :=
      mem_uhpBall_orbitPt_of_index_diff_le hh hmaps hx₁ hdist_m (by
        have hbR : (b₁ : ℝ) ≤ (b₂ : ℝ) := Nat.cast_le.mpr hb
        linarith)
    have hx₂_big : x₂ ∈ uhpBall (uhpOrbitPt h hmaps a₂)
        (R0 + (b₂ : ℝ) + 2 * ((b₂ : ℝ) + 1) * uhpOrbitStep h hmaps 0 + 1) := by
      obtain ⟨him, hd⟩ := mem_uhpBall_iff.mp hx₂
      exact mem_uhpBall_iff.mpr ⟨him, hd.trans_le (by nlinarith)⟩
    exact hN_inj b₂ a₂ ha₂ hx₁_big hx₂_big hσeq
  rcases le_total k₁ k₂ with hle | hle
  · exact hcompat_le hm₂ hle hu₁ hu₂ hσu₁ hσu₂ heq
  · exact (hcompat_le hm₁ hle hu₂ hu₁ hσu₂ hσu₁ heq.symm).symm

private lemma zeroStep_chart_cover {N_big : ℕ → ℕ} {a : ℕ → ℝ} {M : ℝ → ℝ}
    (ha_ge : ∀ k : ℕ, ((N_big (k + 2) + 1 : ℕ) : ℝ) ≤ a k)
    (hM_eq : ∀ k : ℕ, M (k : ℝ) = a k) (hM_mono : Monotone M)
    {ζ : ℂ} (hζ : ζ ∈ complexRightEnv M) :
    ∃ m k : ℕ, N_big k ≤ m ∧ ζ ∈ ball (m : ℂ) ((k : ℝ) + 1) := by
  rw [mem_complexRightEnv_iff] at hζ
  let k₀ : ℕ := Nat.floor |ζ.im|
  have hk₀_le : (k₀ : ℝ) ≤ |ζ.im| := Nat.floor_le (abs_nonneg _)
  have hk₀_lt : |ζ.im| < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hM_ge : ((N_big (k₀ + 2) + 1 : ℕ) : ℝ) ≤ ζ.re :=
    (ha_ge k₀).trans ((hM_eq k₀) ▸ (hM_mono hk₀_le).trans hζ.le)
  let m : ℕ := Nat.floor ζ.re
  have hm_ge : N_big (k₀ + 2) ≤ m := by
    have hle_m : N_big (k₀ + 2) + 1 ≤ m := Nat.le_floor hM_ge
    omega
  have hm_le_re : (m : ℝ) ≤ ζ.re :=
    Nat.floor_le (le_trans (by positivity) hM_ge)
  have hre_lt : ζ.re < (m : ℝ) + 1 := Nat.lt_floor_add_one ζ.re
  refine ⟨m, k₀ + 2, hm_ge, ?_⟩
  simp only [mem_ball, Complex.dist_eq]
  have hnorm_le : ‖ζ - (m : ℂ)‖ ≤ |(ζ - (m : ℂ)).re| + |(ζ - (m : ℂ)).im| :=
    Complex.norm_le_abs_re_add_abs_im _
  have hre_abs : |(ζ - (m : ℂ)).re| < 1 := by
    simp only [Complex.sub_re, Complex.natCast_re]
    rw [abs_of_nonneg (by linarith)]
    linarith
  have him_abs : |(ζ - (m : ℂ)).im| < (k₀ : ℝ) + 1 := by
    simpa [Complex.sub_im, Complex.natCast_im] using hk₀_lt
  push_cast
  linarith

private lemma zeroStep_chart_absorb {h σ : ℂ → ℂ} (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
    (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
      (hσ_diff : DifferentiableOn ℂ σ upperHalfPlaneSet)
    (hsemi : ∀ w ∈ upperHalfPlaneSet, σ (h w) = σ w + 1)
    {R0 : ℝ} (hR0_pos : 0 < R0) {M : ℝ → ℝ} (hM_mono : Monotone M)
    (N_big : ℕ → ℕ) {K : Set ℂ} (hKc : IsCompact K) (hKsub : K ⊆ upperHalfPlaneSet) :
    ∃ n k : ℕ, N_big k ≤ n ∧
      MapsTo (σ ∘ h^[n]) K (complexRightEnv M ∩ ball (n : ℂ) ((k : ℝ) + 1)) ∧
      MapsTo (h^[n]) K (uhpBall (uhpOrbitPt h hmaps n) (R0 + (k : ℝ))) := by
  obtain ⟨R_K, -, hK_ball⟩ := exists_uhpClosedBall_I_superset hKc hKsub
  obtain ⟨B_K_raw, hBK_raw⟩ := (hKc.image_of_continuousOn
    (hσ_diff.continuousOn.mono hKsub)).isBounded.subset_closedBall (0 : ℂ)
  let B_K : ℝ := max B_K_raw 0
  have hBK_le : ∀ w ∈ K, ‖σ w‖ ≤ B_K := fun w hw ↦
    (mem_closedBall_zero_iff.mp (hBK_raw (mem_image_of_mem σ hw))).trans (le_max_left _ _)
  let k : ℕ := max (Nat.ceil R_K) (Nat.ceil B_K)
  have hRK_le_k : R_K ≤ (k : ℝ) := (Nat.le_ceil R_K).trans (by exact_mod_cast le_max_left _ _)
  have hBK_le_k : B_K ≤ (k : ℝ) := (Nat.le_ceil B_K).trans (by exact_mod_cast le_max_right _ _)
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (M B_K + B_K)
  let n : ℕ := max (N_big k) n₀
  refine ⟨n, k, le_max_left _ _, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · have hσn : σ (h^[n] w) = σ w + (n : ℂ) :=
      zeroStep_sigma_iterate hmaps hsemi n (hKsub hw)
    refine ⟨?_, ?_⟩
    · rw [mem_complexRightEnv_iff, Function.comp_apply, hσn]
      have him_le : |(σ w + (n : ℂ)).im| ≤ B_K := by
        simpa using (Complex.abs_im_le_norm (σ w)).trans (hBK_le w hw)
      have hre_ge : -B_K ≤ (σ w).re := by
        have := (Complex.abs_re_le_norm (σ w)).trans (hBK_le w hw)
        linarith [(abs_le.mp this).1]
      have hn_gt : M B_K + B_K < (n : ℝ) :=
        hn₀.trans_le (by exact_mod_cast le_max_right (N_big k) n₀)
      have hM_le : M |(σ w + (n : ℂ)).im| ≤ M B_K := hM_mono him_le
      simp only [Complex.add_re, Complex.natCast_re]
      linarith
    · simp only [Function.comp_apply, mem_ball, Complex.dist_eq, hσn, add_sub_cancel_right]
      exact (hBK_le w hw).trans_lt (by linarith)
  · obtain ⟨hw_im, hw_d⟩ := mem_uhpClosedBall_iff.mp (hK_ball hw)
    have h0 : w ∈ uhpBall (uhpOrbitPt h hmaps 0) (R0 + (k : ℝ)) :=
      mem_uhpBall_iff.mpr ⟨hw_im, by rw [uhpOrbitPt_zero]; linarith⟩
    simpa using mapsTo_uhpBall_iterate_h hh hmaps 0 n (R0 + (k : ℝ)) h0

/-- **Zero hyperbolic-step fundamental set**: every holomorphic self-map `h` of
`UpperHalfPlane.upperHalfPlaneSet` whose
iterates escape to `cobounded ℂ` with `uhpOrbitInfStep h hmaps = 0` admits a fundamental set in
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem exists_isFundamentalSet_uhp_of_infStep_zero {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
      (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (hinf : ∀ w ∈ upperHalfPlaneSet, Tendsto (fun n : ℕ ↦ h^[n] w) atTop (cobounded ℂ))
    (hc0 : uhpOrbitInfStep h hmaps = 0) :
    ∃ V : Set ℂ, IsFundamentalSet h upperHalfPlaneSet V := by
  obtain ⟨σ, hσ_diff, hσI, hsemi, hσ_inj_all⟩ := exists_zeroStep_intertwiner hh hmaps hinf hc0
  let d0 : ℝ := uhpOrbitStep h hmaps 0
  have hd0_nn : 0 ≤ d0 := by dsimp only [d0]; rw [uhpOrbitStep_def]; exact dist_nonneg
  let R0 : ℝ := d0 + 1
  have hR0_pos : 0 < R0 := by dsimp only [R0]; linarith
  obtain ⟨N0, hN0⟩ := hσ_inj_all R0 hR0_pos
  have hcov_ball := zeroStep_koebe_covering hh hmaps hinf hc0 hσ_diff hσI hsemi
    (by dsimp only [R0, d0]; linarith) hN0
  let Rbig : ℕ → ℝ := fun k ↦ R0 + (k : ℝ) + 2 * ((k : ℝ) + 1) * d0 + 1
  have hRbig_pos : ∀ k : ℕ, 0 < Rbig k := fun k ↦ by dsimp only [Rbig]; positivity
  choose N_inj hN_inj using fun k : ℕ ↦ hσ_inj_all (Rbig k) (hRbig_pos k)
  choose N_cov hN_cov using fun k : ℕ ↦ hcov_ball ((k : ℝ) + 1)
  let N_big : ℕ → ℕ := fun k ↦ max (N_inj k) (N_cov k)
  let raw : ℕ → ℕ := fun k ↦ N_big (k + 2) + 1
  let aNat : ℕ → ℕ := Nat.rec (motive := fun _ ↦ ℕ) (raw 0) (fun k prev ↦ max prev (raw (k + 1)))
  have haNat_mono : Monotone aNat := monotone_nat_of_le_succ fun k ↦ le_max_left _ _
  have haNat_ge : ∀ k : ℕ, raw k ≤ aNat k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  let a : ℕ → ℝ := fun k ↦ Nat.cast (aNat k)
  let M : ℝ → ℝ := pwlEnv a
  have hM_cont : Continuous M := continuous_pwlEnv a
  have hM_mono : Monotone M := monotone_pwlEnv fun _ _ hle ↦ Nat.cast_le.mpr (haNat_mono hle)
  let B : ℕ → ℕ → Set ℂ := fun m k ↦ ball (m : ℂ) ((k : ℝ) + 1)
  let U : ℕ → ℕ → Set ℂ := fun m k ↦ uhpBall (uhpOrbitPt h hmaps m) (R0 + (k : ℝ))
  refine exists_isFundamentalSet_of_chartFamily (h := h) (σ := σ) (T := (· + (1 : ℂ)))
    (W := complexRightEnv M) hσ_diff hsemi
    (isOpen_complexRightEnv hM_cont) (isConnected_complexRightEnv hM_cont)
    (isSimplyConnected_complexRightEnv hM_cont)
    (fun ζ hζ ↦ by
      rw [mem_complexRightEnv_iff] at hζ ⊢
      simpa using (hζ.trans (by linarith : ζ.re < ζ.re + 1)))
    (fun _ _ _ _ heq ↦ add_right_cancel heq)
    B U N_big (fun _ _ ↦ isOpen_ball) (fun _ _ ↦ isOpen_uhpBall _ _)
    (fun _ _ ↦ uhpBall_subset_upperHalfPlaneSet _ _)
    (fun m k ↦ mapsTo_uhpBall_h hh hmaps m (R0 + (k : ℝ)))
    (fun m k ζ hζ ↦ by
      simp only [B, mem_ball, Complex.dist_eq] at hζ ⊢
      simpa [show ζ + 1 - ((m + 1 : ℕ) : ℂ) = ζ - (m : ℂ) by push_cast; ring] using hζ)
    (fun m k hm ↦ (hN_inj k m (le_trans (le_max_left _ _) hm)).mono fun z hz ↦ by
      obtain ⟨hz_im, hz_d⟩ := mem_uhpBall_iff.mp hz
      have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      exact mem_uhpBall_iff.mpr ⟨hz_im, hz_d.trans_le (by dsimp only [Rbig]; nlinarith)⟩)
    (fun m k hm ↦ (hN_cov k m (le_trans (le_max_right _ _) hm)).trans
      (Set.image_mono fun z hz ↦ by
        obtain ⟨hz_im, hz_d⟩ := mem_uhpBall_iff.mp hz
        exact mem_uhpBall_iff.mpr
          ⟨hz_im, hz_d.trans_le (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩))
    (fun _ _ _ _ hm₁ hm₂ _ hu₁ _ hu₂ hσu₁ hσu₂ heq ↦ zeroStep_chart_compat hh hmaps
      (fun k m hm ↦ hN_inj k m (le_trans (le_max_left _ _) hm)) hm₁ hm₂ hu₁ hu₂ hσu₁ hσu₂ heq)
    (fun _ hζ ↦ zeroStep_chart_cover
      (fun k ↦ Nat.cast_le.mpr (haNat_ge k)) (fun k ↦ pwlEnv_natCast a k) hM_mono hζ)
    (fun _ hKc hKsub ↦ zeroStep_chart_absorb hh hmaps hσ_diff hsemi hR0_pos hM_mono N_big hKc hKsub)

end Complex
