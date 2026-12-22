/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.InnerFunction.ModelEnvelopes

import PaperLib.Analysis.Complex.Fuchsian.FunnelAnnulus
import PaperLib.Analysis.CoronaCauchyBeltrami.TransitiveAut
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Manifold.Diffeomorph
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Rigidity
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Fundamental Sets in the Positive Hyperbolic-Step Regime

Constructs an absorbing fundamental set in `UpperHalfPlane.upperHalfPlaneSet` for every holomorphic
self-map `h`
of `UpperHalfPlane.upperHalfPlaneSet` whose iterates escape to `Bornology.cobounded ℂ` with strictly
positive
asymptotic hyperbolic step (`0 < uhpOrbitInfStep h hmaps`), following Pommerenke (1979) and
Cowen (1981):

1. **Affine classification of height-increasing automorphisms**: any biholomorphic automorphism
`Φ` of `UpperHalfPlane.upperHalfPlaneSet` with `w.im ≤ (Φ w).im` is real-affine `Φ w = β * w + α`
   with `1 ≤ β`, `α ∈ ℝ`.
2. **Pommerenke intertwiner and uniform hyperbolic-ball covering**: extracting a joint Montel
   subsequential limit `(Φ_lim, f)` of `(uhpRescaled, M_n⁻¹ ∘ h^[n])` yields a holomorphic
`f : UpperHalfPlane.upperHalfPlaneSet → UpperHalfPlane.upperHalfPlaneSet` satisfying `f (h w) =
   Φ_lim (f w)`, injective on `uhpBall w_m R` for
   `m ≥ N(R)`, and covering `uhpClosedBall (Φ_lim^[m] I) R ⊆ f '' uhpBall w_m (R + 1)` via
   Schwarz–Pick rigidity and Rouché covering (`subset_image_of_tendstoLocallyUniformlyOn_id`).
3. **Gluing over hyperbolic polar sectors (`1 < β`) and parabolic right graphs (`β = 1`)**:
   applying `exists_isFundamentalSet_of_chartFamily` over `uhpPolarSector M` or `uhpRightGraph s M`
   produces a fundamental set `V ⊆ UpperHalfPlane.upperHalfPlaneSet`.

## Main declarations

* `Complex.exists_isFundamentalSet_uhp_of_infStep_pos`
-/

public section

open Bornology Filter Function Metric Set Topology
open scoped ContDiff Manifold MatrixGroups Real UpperHalfPlane
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

namespace Complex

private lemma isLocallyBoundedOn_uhp_fix_I {F : ℕ → ℂ → ℂ}
    (hF_diff : ∀ n, DifferentiableOn ℂ (F n) upperHalfPlaneSet)
    (hF_maps : ∀ n, MapsTo (F n) upperHalfPlaneSet upperHalfPlaneSet)
    (hF_I : ∀ n, F n I = I) : TauCeti.IsLocallyBoundedOn F upperHalfPlaneSet := by
  rw [TauCeti.isLocallyBoundedOn_def]
  intro K hKsub hKc
  obtain ⟨R₀, _, hK_ball⟩ := exists_uhpClosedBall_I_superset hKc hKsub
  let C : ℝ := ‖(UpperHalfPlane.I.center R₀ : ℂ)‖ + UpperHalfPlane.I.im * Real.sinh R₀
  refine ⟨C, fun n z hz ↦ ?_⟩
  obtain ⟨hz_im, hz_d⟩ := mem_uhpClosedBall_iff.mp (hK_ball hz)
  let FzH : ℍ := ⟨F n z, (hF_maps n (hKsub hz))⟩
  have hsp : dist FzH UpperHalfPlane.I ≤ R₀ := by
    have h1 := dist_uhp_map_le (hF_diff n) (hF_maps n) ⟨z, hz_im⟩ UpperHalfPlane.I
    have hFI : (⟨F n (UpperHalfPlane.I : ℂ),
        (hF_maps n (by simp [upperHalfPlaneSet]))⟩ : ℍ) = UpperHalfPlane.I :=
      UpperHalfPlane.ext (by simpa [UpperHalfPlane.coe_I] using hF_I n)
    rw [hFI] at h1
    exact h1.trans hz_d
  have hcoe_mem : F n z ∈
      closedBall (UpperHalfPlane.I.center R₀ : ℂ) (UpperHalfPlane.I.im * Real.sinh R₀) := by
    have hm : (F n z : ℂ) ∈ ((↑) : ℍ → ℂ) '' closedBall (UpperHalfPlane.I : ℍ) R₀ :=
      ⟨FzH, hsp, rfl⟩
    rwa [UpperHalfPlane.image_coe_closedBall] at hm
  have htri := dist_triangle (F n z) (UpperHalfPlane.I.center R₀ : ℂ) 0
  simp only [Complex.dist_eq, sub_zero] at htri
  rw [mem_closedBall, Complex.dist_eq] at hcoe_mem
  linarith

private lemma uhp_biholomorph_affine_of_im_le {Φ : ℂ → ℂ}
    (hΦ_diff : DifferentiableOn ℂ Φ upperHalfPlaneSet)
      (hΦ_bij : BijOn Φ upperHalfPlaneSet upperHalfPlaneSet)
    (hΦ_im : ∀ w ∈ upperHalfPlaneSet, w.im ≤ (Φ w).im) :
    ∃ β α : ℝ, 1 ≤ β ∧ ∀ w ∈ upperHalfPlaneSet, Φ w = (β : ℂ) * w + (α : ℂ) := by
  classical
  let Φinv : ℂ → ℂ := Function.invFunOn Φ upperHalfPlaneSet
  have hΦinv_diff : DifferentiableOn ℂ Φinv upperHalfPlaneSet := by
    have h1 := DifferentiableOn.invFunOn hΦ_diff isOpen_upperHalfPlaneSet hΦ_bij.injOn
    rwa [hΦ_bij.image_eq] at h1
  have hΦinv_maps : MapsTo Φinv upperHalfPlaneSet upperHalfPlaneSet := fun w hw ↦
    Function.invFunOn_mem (hΦ_bij.surjOn hw)
  have hT_to : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun z : ℍ ↦
      (⟨Φ z, (hΦ_bij.mapsTo (z.im_pos))⟩ : ℍ)) :=
    ContMDiff.of_comp_isOpenEmbedding UpperHalfPlane.isOpenEmbedding_coe fun z ↦
      ((hΦ_diff.analyticOnNhd isOpen_upperHalfPlaneSet _ (z.im_pos)).contDiffAt.contMDiffAt
        |>.comp z (UpperHalfPlane.contMDiff_coe z))
  have hT_inv : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun z : ℍ ↦
      (⟨Φinv z, (hΦinv_maps (z.im_pos))⟩ : ℍ)) :=
    ContMDiff.of_comp_isOpenEmbedding UpperHalfPlane.isOpenEmbedding_coe fun z ↦
      ((hΦinv_diff.analyticOnNhd isOpen_upperHalfPlaneSet _
        (z.im_pos)).contDiffAt.contMDiffAt
        |>.comp z (UpperHalfPlane.contMDiff_coe z))
  let T_H : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ :=
    { toEquiv :=
        { toFun := fun z ↦ ⟨Φ z, (hΦ_bij.mapsTo (z.im_pos))⟩
          invFun := fun z ↦ ⟨Φinv z, (hΦinv_maps (z.im_pos))⟩
          left_inv := fun z ↦ UpperHalfPlane.ext (hΦ_bij.injOn.leftInvOn_invFunOn
            (z.im_pos))
          right_inv := fun z ↦ UpperHalfPlane.ext (Function.invFunOn_eq
            (hΦ_bij.surjOn (z.im_pos))) }
      contMDiff_toFun := hT_to
      contMDiff_invFun := hT_inv }
  obtain ⟨γ, hγ, _⟩ := exists_psl2R_smul_eq_of_biholomorph_upperHalfPlane T_H
  obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective γ
  have hM_eq : ∀ z : ℍ, Φ z = ((M • z : ℍ) : ℂ) := fun z ↦ by
    have h1 := congrArg UpperHalfPlane.coe (hγ z)
    change Φ z = (((QuotientGroup.mk M : PSL(2, ℝ)) • z : ℍ) : ℂ) at h1
    simpa [UpperHalfPlane.pslMk_smul] using h1
  set a := M 0 0; set b := M 0 1; set c := M 1 0; set d := M 1 1
  have hdet : a * d - b * c = 1 := by have h := M.prop; rw [Matrix.det_fin_two] at h; exact h
  have hden_le : ∀ z : ℍ, Complex.normSq ((c : ℂ) * (z : ℂ) + (d : ℂ)) ≤ 1 := fun z ↦ by
    have him_le : z.im ≤ (M • z).im := by
      have h1 := hΦ_im z (z.im_pos)
      rwa [hM_eq z] at h1
    have him_eq : (M • z).im = z.im / Complex.normSq ((c : ℂ) * (z : ℂ) + (d : ℂ)) := by
      simpa [UpperHalfPlane.denom, c, d] using
        UpperHalfPlane.im_smul_eq_div_normSq (g := M) (z := z)
    have hns_pos : 0 < Complex.normSq ((c : ℂ) * (z : ℂ) + (d : ℂ)) :=
      Complex.normSq_pos.mpr (by
        simpa [UpperHalfPlane.denom, c, d] using
          UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.toGL M) z)
    rw [him_eq, le_div_iff₀ hns_pos] at him_le
    nlinarith [z.im_pos]
  have hc0 : c = 0 := by
    by_contra hne
    let t : ℝ := 2 / |c|
    have ht_pos : 0 < t := div_pos two_pos (abs_pos.mpr hne)
    let z : ℍ := ⟨(t : ℂ) * I, by simpa using ht_pos⟩
    have hns := hden_le z
    have hcalc : Complex.normSq ((c : ℂ) * (z : ℂ) + (d : ℂ)) = d ^ 2 + (c * t) ^ 2 := by
      simp only [z, Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, mul_zero,
        zero_mul, sub_zero, add_zero, mul_one, zero_add]
      ring
    have hct : (c * t) ^ 2 = 4 := by
      dsimp only [t]
      rw [mul_div_assoc', div_pow, sq_abs]
      have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hne
      field_simp [hc2]; ring
    rw [hcalc, hct] at hns
    nlinarith [sq_nonneg d]
  have hd_sq_le : d ^ 2 ≤ 1 := by
    have hns := hden_le UpperHalfPlane.I
    have hcalc : Complex.normSq ((c : ℂ) * (UpperHalfPlane.I : ℂ) + (d : ℂ)) = d ^ 2 := by
      simp [hc0, Complex.normSq_apply, sq]
    rwa [hcalc] at hns
  have had : a * d = 1 := by rw [hc0, mul_zero, sub_zero] at hdet; exact hdet
  have hd0 : d ≠ 0 := right_ne_zero_of_mul_eq_one had
  have hβ_ge : 1 ≤ a / d := by
    have heq : a / d = 1 / d ^ 2 := by
      have ha_eq : a = d⁻¹ := eq_inv_of_mul_eq_one_left had
      rw [ha_eq]; field_simp [hd0]
    rw [heq, one_le_div (sq_pos_of_ne_zero hd0)]
    exact hd_sq_le
  refine ⟨a / d, b / d, hβ_ge, fun w hw ↦ ?_⟩
  let z : ℍ := ⟨w, hw⟩
  have h1 := hM_eq z
  rw [UpperHalfPlane.coe_specialLinearGroup_apply] at h1
  change Φ w = ((a : ℂ) * w + (b : ℂ)) / ((c : ℂ) * w + (d : ℂ)) at h1
  rw [h1, hc0]
  have hdc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd0
  push_cast
  field_simp [hdc]
  ring

private noncomputable def pomMap (h : ℂ → ℂ) (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (n : ℕ)
    (w : ℂ) : ℂ :=
  uhpOrbitAffineInv h hmaps n (h^[n] w)

private lemma differentiableOn_pomMap {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
    (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet) (n : ℕ) :
    DifferentiableOn ℂ (pomMap h hmaps n) upperHalfPlaneSet := by
  have hd : Differentiable ℂ (uhpOrbitAffineInv h hmaps n) := by
    have heq : uhpOrbitAffineInv h hmaps n = fun w ↦
        (w - ((uhpOrbitPt h hmaps n).re : ℂ)) / ((uhpOrbitPt h hmaps n).im : ℂ) :=
      funext (uhpOrbitAffineInv_def h hmaps n)
    rw [heq]
    exact (differentiable_id.sub (differentiable_const _)).div_const _
  exact hd.comp_differentiableOn (iterate_differentiableOn_upperHalfPlaneSet hh hmaps n)

private lemma mapsTo_pomMap {h : ℂ → ℂ} (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (n : ℕ) :
    MapsTo (pomMap h hmaps n) upperHalfPlaneSet upperHalfPlaneSet := fun _ hw ↦
  mapsTo_uhpOrbitAffineInv hmaps n (hmaps.iterate n hw)

private lemma pomMap_I {h : ℂ → ℂ} (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet) (n : ℕ) :
    pomMap h hmaps n I = I := by
  dsimp only [pomMap]
  rw [← uhpOrbitPt_coe h hmaps n, ← uhpOrbitAffine_apply_I hmaps n,
    uhpOrbitAffineInv_uhpOrbitAffine]

private lemma pomMap_apply_h {h : ℂ → ℂ} (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (n : ℕ) (w : ℂ) :
    pomMap h hmaps n (h w) = uhpRescaled h hmaps n (pomMap h hmaps n w) := by
  dsimp only [pomMap]
  rw [uhpRescaled_def, uhpOrbitAffine_uhpOrbitAffineInv, ← Function.iterate_succ_apply' h,
    Function.iterate_succ_apply]

private lemma bijOn_uhp_of_fix_I_dist_eq {G : ℂ → ℂ}
    (hG_diff : DifferentiableOn ℂ G upperHalfPlaneSet)
      (hG_maps : MapsTo G upperHalfPlaneSet upperHalfPlaneSet)
    (hGI : G I = I) {z₁ z₂ : ℍ} {c : ℝ} (hc_pos : 0 < c)
    (hz₁_dist : dist z₁ UpperHalfPlane.I = c) (hz₂_dist : dist z₂ UpperHalfPlane.I = c)
    (hGz₁ : G z₁ = (z₂ : ℂ)) : BijOn G upperHalfPlaneSet upperHalfPlaneSet := by
  let cMap : ℂ → ℂ := fun w ↦ (w - I) / (w + I)
  let cinv : ℂ → ℂ := fun z ↦ I * (1 + z) / (1 - z)
  let F : ℂ → ℂ := cMap ∘ G ∘ cinv
  have hc_maps : MapsTo cMap upperHalfPlaneSet (ball 0 1) := fun _ hw ↦
    TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo (hw)
  have hcinv_maps : MapsTo cinv (ball 0 1) upperHalfPlaneSet := fun _ hz ↦
    (TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hz)
  have hc_diff : DifferentiableOn ℂ cMap upperHalfPlaneSet :=
    TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.mono
      fun w (hw : w ∈ upperHalfPlaneSet) ↦ le_of_lt (show 0 < w.im from hw)
  have hF_diff : DifferentiableOn ℂ F (ball 0 1) :=
    hc_diff.comp (hG_diff.comp (fun z hz ↦ (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub
      fun h0 ↦ by simp [h0] at hz).differentiableAt.differentiableWithinAt) hcinv_maps)
      (hG_maps.comp hcinv_maps)
  have hF_maps : MapsTo F (ball 0 1) (ball 0 1) := hc_maps.comp (hG_maps.comp hcinv_maps)
  have hcinv_c : ∀ w ∈ upperHalfPlaneSet, cinv (cMap w) = w := fun w hw ↦
    TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
      (TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hw))
  let u₁ : ℂ := cMap z₁
  have hu₁_ball : u₁ ∈ ball (0 : ℂ) 1 := hc_maps (z₁.im_pos)
  have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ by
    have hz₁_eq : z₁ = UpperHalfPlane.I := UpperHalfPlane.ext <| by
      rw [← hcinv_c z₁ (z₁.im_pos)]
      simpa [u₁, cinv] using congrArg cinv h0
    rw [hz₁_eq, dist_self] at hz₁_dist
    linarith
  have hF0 : F 0 = 0 := by
    dsimp only [F, Function.comp_apply]
    have hc0 : cinv 0 = I := by simp [cinv]
    rw [hc0, hGI]; simp [cMap]
  have hFu₁ : F u₁ = cMap z₂ := by
    dsimp only [F, Function.comp_apply, u₁]
    rw [hcinv_c z₁ (z₁.im_pos), hGz₁]
  have hhd : TauCeti.hyperbolicDist (F u₁) (F 0) = TauCeti.hyperbolicDist u₁ 0 := by
    have hd1 := Fuchsian.dist_upperHalfPlane_eq_two_mul_hyperbolicDist_cayley z₂ UpperHalfPlane.I
    have hd2 := Fuchsian.dist_upperHalfPlane_eq_two_mul_hyperbolicDist_cayley z₁ UpperHalfPlane.I
    have hcI : cMap (UpperHalfPlane.I : ℂ) = 0 := by simp [cMap]
    rw [hz₂_dist] at hd1; rw [hz₁_dist] at hd2
    change c = 2 * TauCeti.hyperbolicDist (cMap z₂) (cMap (UpperHalfPlane.I : ℂ)) at hd1
    change c = 2 * TauCeti.hyperbolicDist u₁ (cMap (UpperHalfPlane.I : ℂ)) at hd2
    rw [hcI] at hd1 hd2
    rw [hFu₁, hF0]
    linarith
  have hp_eq : TauCeti.pseudoHyperbolicExpr (F u₁) (F 0) = TauCeti.pseudoHyperbolicExpr u₁ 0 :=
    (TauCeti.pseudoHyperbolicExpr_eq_iff_hyperbolicDist_eq (hF_maps hu₁_ball)
      (hF_maps (mem_ball_self one_pos)) hu₁_ball (mem_ball_self one_pos)).mpr hhd
  have hF_bij := TauCeti.bijOn_ball_of_pseudoHyperbolicExpr_map_eq hF_diff hF_maps hu₁_ball
    (mem_ball_self one_pos) hu₁_ne hp_eq
  have hbij_cinv : BijOn cinv (ball 0 1) upperHalfPlaneSet :=
    TauCeti.bijOn_I_mul_one_add_div_one_sub_ball
  have hbij_c : BijOn cMap upperHalfPlaneSet (ball 0 1) :=
    TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet
  exact ((hbij_cinv.comp hF_bij).comp hbij_c).congr fun w hw ↦ by
    simp [F, hcinv_c w hw, hcinv_c (G w) (hG_maps hw)]

private lemma tendstoLocallyUniformlyOn_comp_inv_id {G : ℕ → ℂ → ℂ} {G_lim G_inv : ℂ → ℂ}
    (hG_conv : TendstoLocallyUniformlyOn G G_lim atTop upperHalfPlaneSet)
    (hG_lim_diff : DifferentiableOn ℂ G_lim upperHalfPlaneSet)
    (hG_lim_maps : MapsTo G_lim upperHalfPlaneSet upperHalfPlaneSet)
    (hG_inv_diff : DifferentiableOn ℂ G_inv upperHalfPlaneSet)
    (hG_inv_left : ∀ w ∈ upperHalfPlaneSet, G_inv (G_lim w) = w) :
    TendstoLocallyUniformlyOn (fun k ↦ G_inv ∘ G k) id atTop upperHalfPlaneSet := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_upperHalfPlaneSet]
  intro K hKsub hKc
  let L : Set ℂ := G_lim '' K
  have hLc : IsCompact L := hKc.image_of_continuousOn (hG_lim_diff.continuousOn.mono hKsub)
  have hLsub : L ⊆ upperHalfPlaneSet := (Set.image_mono hKsub).trans hG_lim_maps.image_subset
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hLc.exists_cthickening_subset_open isOpen_upperHalfPlaneSet hLsub
  let K' : Set ℂ := Metric.cthickening δ L
  have hK'c : IsCompact K' := hLc.cthickening
  have huc : UniformContinuousOn G_inv K' :=
    hK'c.uniformContinuousOn_of_continuous (hG_inv_diff.continuousOn.mono hδ_sub)
  have hunif : TendstoUniformlyOn G G_lim atTop K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hKc).mp (hG_conv.mono hKsub)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  let r : ℝ := min δ η
  have hr_pos : 0 < r := lt_min hδ_pos hη_pos
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif r hr_pos] with k hk z hz
  have hGz_mem : G_lim z ∈ K' :=
    Metric.self_subset_cthickening (E := L) (mem_image_of_mem G_lim hz)
  have hGkz_mem : G k z ∈ K' := by
    have hd : dist (G k z) (G_lim z) ≤ δ := by
      rw [dist_comm]; exact (hk z hz).le.trans (min_le_left δ η)
    exact Metric.closedBall_subset_cthickening (mem_image_of_mem G_lim hz) δ hd
  have hd_η : dist (G_lim z) (G k z) < η := (hk z hz).trans_le (min_le_right δ η)
  have hres := hη (G_lim z) hGz_mem (G k z) hGkz_mem hd_η
  simpa [Function.comp_apply, hG_inv_left z (hKsub hz)] using hres

private def posAff (β α : ℝ) (w : ℂ) : ℂ := (β : ℂ) * w + (α : ℂ)

private noncomputable def posAffInv (β α : ℝ) (w : ℂ) : ℂ := (w - (α : ℂ)) / (β : ℂ)

private lemma posAff_mapsTo {β : ℝ} (α : ℝ) (hβ : 0 < β) :
    MapsTo (posAff β α) upperHalfPlaneSet upperHalfPlaneSet := fun w hw ↦ by
  simp only [posAff, upperHalfPlaneSet, Set.mem_ofPred_eq, Complex.add_im, Complex.im_ofReal_mul,
    Complex.ofReal_im,
    add_zero]
  exact mul_pos hβ (hw)

private lemma posAffInv_mapsTo {β : ℝ} (α : ℝ) (hβ : 0 < β) :
    MapsTo (posAffInv β α) upperHalfPlaneSet upperHalfPlaneSet := fun w hw ↦ by
  simp only [posAffInv, upperHalfPlaneSet, Set.mem_ofPred_eq, Complex.div_ofReal_im, Complex.sub_im,
    Complex.ofReal_im,
    sub_zero]
  exact div_pos (hw) hβ

private lemma posAffInv_posAff_iter {β : ℝ} (α : ℝ) (hβ : 0 < β) :
    ∀ (m : ℕ) (w : ℂ), (posAffInv β α)^[m] ((posAff β α)^[m] w) = w
  | 0, _ => rfl
  | m + 1, w => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
        posAffInv_posAff_iter α hβ m (posAff β α w)]
      dsimp only [posAff, posAffInv]
      rw [add_sub_cancel_right, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hβ.ne')]

private lemma posAff_posAffInv_iter {β : ℝ} (α : ℝ) (hβ : 0 < β) :
    ∀ (m : ℕ) (w : ℂ), (posAff β α)^[m] ((posAffInv β α)^[m] w) = w
  | 0, _ => rfl
  | m + 1, w => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
        posAff_posAffInv_iter α hβ m (posAffInv β α w)]
      dsimp only [posAff, posAffInv]
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hβ.ne'), sub_add_cancel]

private lemma differentiable_posAffInv_iter (β α : ℝ) :
    ∀ m : ℕ, Differentiable ℂ ((posAffInv β α)^[m])
  | 0 => differentiable_id
  | m + 1 => by
      rw [Function.iterate_succ']
      exact ((differentiable_id.sub (differentiable_const _)).div_const _).comp
        (differentiable_posAffInv_iter β α m)

private lemma dist_posAff_iter {β : ℝ} (α : ℝ) (hβ : 0 < β) :
    ∀ (m : ℕ) (u v : ℍ),
      dist (⟨(posAff β α)^[m] u, ((posAff_mapsTo α hβ).iterate m (u.im_pos))⟩ : ℍ)
        ⟨(posAff β α)^[m] v, ((posAff_mapsTo α hβ).iterate m (v.im_pos))⟩ = dist u v
  | 0, _, _ => rfl
  | m + 1, u, v => by
      have hu : 0 < ((β : ℂ) * ((posAff β α)^[m] u) + (α : ℂ)).im := by
        simpa [Complex.im_ofReal_mul] using mul_pos hβ
          (((posAff_mapsTo α hβ).iterate m (u.im_pos)))
      have hv : 0 < ((β : ℂ) * ((posAff β α)^[m] v) + (α : ℂ)).im := by
        simpa [Complex.im_ofReal_mul] using mul_pos hβ
          (((posAff_mapsTo α hβ).iterate m (v.im_pos)))
      have h1 : (⟨(posAff β α)^[m + 1] u, ((posAff_mapsTo α hβ).iterate (m + 1)
        (u.im_pos))⟩ : ℍ) =
          ⟨(β : ℂ) * ((posAff β α)^[m] u) + (α : ℂ), hu⟩ :=
        UpperHalfPlane.ext (Function.iterate_succ_apply' (posAff β α) m u)
      have h2 : (⟨(posAff β α)^[m + 1] v, ((posAff_mapsTo α hβ).iterate (m + 1)
        (v.im_pos))⟩ : ℍ) =
          ⟨(β : ℂ) * ((posAff β α)^[m] v) + (α : ℂ), hv⟩ :=
        UpperHalfPlane.ext (Function.iterate_succ_apply' (posAff β α) m v)
      rw [h1, h2]
      exact (dist_uhp_mul_add α hβ
        ⟨(posAff β α)^[m] u, ((posAff_mapsTo α hβ).iterate m (u.im_pos))⟩
        ⟨(posAff β α)^[m] v, ((posAff_mapsTo α hβ).iterate m (v.im_pos))⟩ hu hv).trans
        (dist_posAff_iter α hβ m u v)

private lemma posStep_orbit_eq_iter {h f : ℂ → ℂ}
    (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet) {β α : ℝ}
    (hfI : f I = I) (hf_semi : ∀ w ∈ upperHalfPlaneSet, f (h w) = (β : ℂ) * f w + (α : ℂ)) :
    ∀ m : ℕ, f (uhpOrbitPt h hmaps m) = (posAff β α)^[m] I
  | 0 => by rw [uhpOrbitPt_coe]; simpa using hfI
  | m + 1 => by
      rw [uhpOrbitPt_coe, Function.iterate_succ_apply', hf_semi _ (hmaps.iterate m (by
        simp [upperHalfPlaneSet])),
        ← uhpOrbitPt_coe h hmaps m, posStep_orbit_eq_iter hmaps hfI hf_semi m]
      exact (Function.iterate_succ_apply' (posAff β α) m I).symm

private lemma exists_posStep_intertwiner {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
      (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (hinf : ∀ w ∈ upperHalfPlaneSet, Tendsto (fun n : ℕ ↦ h^[n] w) atTop (cobounded ℂ))
    (hc_pos : 0 < uhpOrbitInfStep h hmaps) :
    ∃ (f : ℂ → ℂ) (β α : ℝ), 1 ≤ β ∧ (β = 1 → α ≠ 0) ∧
      DifferentiableOn ℂ f upperHalfPlaneSet ∧ MapsTo f upperHalfPlaneSet upperHalfPlaneSet ∧ f I =
        I ∧
      (∀ w ∈ upperHalfPlaneSet, f (h w) = (β : ℂ) * f w + (α : ℂ)) ∧
      (∃ hβI : 0 < (posAff β α I).im,
        dist (⟨posAff β α I, hβI⟩ : ℍ) UpperHalfPlane.I = uhpOrbitInfStep h hmaps) ∧
      (∀ R : ℝ, 0 < R → ∃ N : ℕ, ∀ m ≥ N, InjOn f (uhpBall (uhpOrbitPt h hmaps m) R)) := by
  obtain ⟨φ₁, Φ_lim, hφ₁_mono, -, hΦ_conv₁⟩ := TauCeti.montel isOpen_upperHalfPlaneSet
    (differentiableOn_uhpRescaled hh hmaps) (isLocallyBoundedOn_uhpRescaled hh hmaps)
  have hlb_pom : TauCeti.IsLocallyBoundedOn (pomMap h hmaps) upperHalfPlaneSet :=
    isLocallyBoundedOn_uhp_fix_I (differentiableOn_pomMap hh hmaps) (mapsTo_pomMap hmaps)
      (pomMap_I hmaps)
  obtain ⟨φ₂, f, hφ₂_mono, hf_diff, hf_conv⟩ := TauCeti.montel isOpen_upperHalfPlaneSet
    (fun k ↦ differentiableOn_pomMap hh hmaps (φ₁ k)) (hlb_pom.comp φ₁)
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  have hΦ_conv : TendstoLocallyUniformlyOn (fun k ↦ uhpRescaled h hmaps
    (φ k)) Φ_lim atTop upperHalfPlaneSet :=
    fun u hu x hx ↦ let ⟨t, ht, hev⟩ := hΦ_conv₁ u hu x hx
      ⟨t, ht, hφ₂_mono.tendsto_atTop.eventually hev⟩
  obtain ⟨hΦ_diff, hΦ_bij, hΦ_nofix, hΦ_im, hΦI_im, hΦI_dist⟩ :=
    uhpRescaled_subseq_limit_of_infStep_pos hh hmaps hinf hc_pos hφ_mono hΦ_conv
  obtain ⟨β, α, hβ_ge, hΦ_aff⟩ := uhp_biholomorph_affine_of_im_le hΦ_diff hΦ_bij hΦ_im
  have hα_ne : β = 1 → α ≠ 0 := fun hβ1 hα0 ↦
    hΦ_nofix I (by simp) (by rw [hΦ_aff I (by simp), hβ1, hα0]; simp)
  have hfI : f I = I := tendsto_nhds_unique (hf_conv.tendsto_at (by simp))
    (tendsto_const_nhds.congr fun k ↦ (pomMap_I hmaps (φ k)).symm)
  have hf_im_nn : ∀ w ∈ upperHalfPlaneSet, 0 ≤ (f w).im := fun w hw ↦
    ge_of_tendsto ((Complex.continuous_im.tendsto (f w)).comp (hf_conv.tendsto_at hw))
      (Eventually.of_forall fun k ↦ ((mapsTo_pomMap hmaps (φ k) hw)).le)
  have hf_maps : MapsTo f upperHalfPlaneSet upperHalfPlaneSet :=
    mapsTo_upperHalfPlaneSet_of_im_nonneg_of_exists_im_pos hf_diff hf_im_nn (z₀ := I) (by
      simp [upperHalfPlaneSet])
      (by simp [hfI])
  have hf_semi : ∀ w ∈ upperHalfPlaneSet, f (h w) = (β : ℂ) * f w + (α : ℂ) := fun w hw ↦ by
    have h1 : Tendsto (fun k ↦ pomMap h hmaps (φ k) (h w)) atTop (𝓝 (f (h w))) :=
      hf_conv.tendsto_at (hmaps hw)
    have h2 : Tendsto (fun k ↦ uhpRescaled h hmaps (φ k) (pomMap h hmaps (φ k) w))
        atTop (𝓝 (Φ_lim (f w))) :=
      tendsto_comp_of_tendstoLocallyUniformlyOn isOpen_upperHalfPlaneSet
        (fun k ↦ differentiableOn_uhpRescaled hh hmaps (φ k)) hΦ_conv strictMono_id
        (hf_maps hw) (hf_conv.tendsto_at hw)
    have h1' : Tendsto (fun k ↦ pomMap h hmaps (φ k) (h w)) atTop (𝓝 (Φ_lim (f w))) :=
      h2.congr fun k ↦ (pomMap_apply_h hmaps (φ k) w).symm
    exact (tendsto_nhds_unique h1 h1').trans (hΦ_aff (f w) (hf_maps hw))
  have hβI : 0 < (posAff β α I).im := by
    simpa [posAff, hΦ_aff I (by simp)] using hΦI_im
  have hβI_dist : dist (⟨posAff β α I, hβI⟩ : ℍ) UpperHalfPlane.I = uhpOrbitInfStep h hmaps := by
    have heq : (⟨posAff β α I, hβI⟩ : ℍ) = ⟨Φ_lim I, hΦI_im⟩ :=
      UpperHalfPlane.ext (hΦ_aff I (by simp)).symm
    rwa [heq]
  have hf_inj : ∀ R : ℝ, 0 < R → ∃ N : ℕ, ∀ m ≥ N, InjOn f (uhpBall (uhpOrbitPt h hmaps m) R) := by
    intro R hR
    obtain ⟨N, hN⟩ := exists_injOn_uhpBall hh hmaps hinf R
    refine ⟨N, fun m hm ↦ ?_⟩
    have hsub := uhpBall_subset_upperHalfPlaneSet (uhpOrbitPt h hmaps m) R
    have hhurw := TauCeti.hurwitz_injOn (isOpen_uhpBall _ _)
      (isConnected_uhpBall _ hR).isPreconnected
      (Eventually.of_forall fun k ↦ (differentiableOn_pomMap hh hmaps (φ k)).mono hsub)
      (hf_conv.mono hsub)
      (Frequently.of_forall fun k z₁ hz₁ z₂ hz₂ heq ↦ by
        have h1 : h^[φ k] z₁ = h^[φ k] z₂ := by
          have := congrArg (uhpOrbitAffine h hmaps (φ k)) heq
          simpa [pomMap, uhpOrbitAffine_uhpOrbitAffineInv] using this
        exact hN m hm (φ k) hz₁ hz₂ h1)
    rcases hhurw with hinj_m | ⟨v, hv⟩
    · exact hinj_m
    · exfalso
      have hwm_mem : (uhpOrbitPt h hmaps m : ℂ) ∈ uhpBall (uhpOrbitPt h hmaps m) R :=
        mem_uhpBall_iff.mpr ⟨(uhpOrbitPt h hmaps m).im_pos, by
          have hself : (⟨(uhpOrbitPt h hmaps m : ℂ), (uhpOrbitPt h hmaps m).im_pos⟩ : ℍ) =
              uhpOrbitPt h hmaps m := UpperHalfPlane.ext rfl
          rw [hself, dist_self]; exact hR⟩
      have heq_all : EqOn f (fun _ ↦ v) upperHalfPlaneSet :=
        (hf_diff.analyticOnNhd isOpen_upperHalfPlaneSet).eqOn_of_preconnected_of_eventuallyEq
          analyticOnNhd_const (convex_halfSpace_im_gt 0).isPreconnected (hsub hwm_mem)
          (Filter.eventually_of_mem ((isOpen_uhpBall _ _).mem_nhds hwm_mem) hv)
      have h0 := heq_all (by simp [upperHalfPlaneSet] : I ∈ upperHalfPlaneSet)
      have h1 := heq_all (hmaps (by simp [upperHalfPlaneSet] : I ∈ upperHalfPlaneSet))
      have hf_hI : f (h I) = Φ_lim I := by
        rw [hf_semi I (by simp), hfI, hΦ_aff I (by simp)]
      rw [hfI] at h0; rw [hf_hI] at h1
      exact hΦ_nofix I (by simp) (h1.trans h0.symm)
  exact ⟨f, β, α, hβ_ge, hα_ne, hf_diff, hf_maps, hfI, hf_semi, ⟨hβI, hβI_dist⟩, hf_inj⟩

private lemma posStep_rescaled_ball_covering {h f : ℂ → ℂ} {β α : ℝ}
    (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
      (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (hinf : ∀ w ∈ upperHalfPlaneSet, Tendsto (fun n : ℕ ↦ h^[n] w) atTop (cobounded ℂ))
    (hc_pos : 0 < uhpOrbitInfStep h hmaps) (hβ_pos : 0 < β)
    (hf_diff : DifferentiableOn ℂ f upperHalfPlaneSet)
      (hf_maps : MapsTo f upperHalfPlaneSet upperHalfPlaneSet)
    (hfI : f I = I) (hf_semi : ∀ w ∈ upperHalfPlaneSet, f (h w) = (β : ℂ) * f w + (α : ℂ))
    (hβI : 0 < (posAff β α I).im)
    (hβI_dist : dist (⟨posAff β α I, hβI⟩ : ℍ) UpperHalfPlane.I = uhpOrbitInfStep h hmaps) :
    ∀ R : ℝ, 0 < R → ∃ N : ℕ, ∀ m ≥ N,
      uhpClosedBall UpperHalfPlane.I R ⊆
        (fun ζ ↦ (posAffInv β α)^[m] (f (uhpOrbitAffine h hmaps m ζ))) ''
          uhpBall UpperHalfPlane.I (R + 1) := by
  let G : ℕ → ℂ → ℂ := fun m ζ ↦ (posAffInv β α)^[m] (f (uhpOrbitAffine h hmaps m ζ))
  have hf_orb := posStep_orbit_eq_iter hmaps hfI hf_semi
  have hG_diff : ∀ m : ℕ, DifferentiableOn ℂ (G m) upperHalfPlaneSet := fun m ↦ by
    have hd_aff : Differentiable ℂ (uhpOrbitAffine h hmaps m) := by
      have heq : uhpOrbitAffine h hmaps m = fun ζ ↦
          ((uhpOrbitPt h hmaps m).re : ℂ) + ((uhpOrbitPt h hmaps m).im : ℂ) * ζ :=
        funext (uhpOrbitAffine_def h hmaps m)
      rw [heq]
      exact (differentiable_const _).add ((differentiable_const _).mul differentiable_id)
    exact (differentiable_posAffInv_iter β α m).comp_differentiableOn
      (hf_diff.comp hd_aff.differentiableOn (mapsTo_uhpOrbitAffine hmaps m))
  have hG_maps : ∀ m : ℕ, MapsTo (G m) upperHalfPlaneSet upperHalfPlaneSet := fun m _ hζ ↦
    (posAffInv_mapsTo α hβ_pos).iterate m (hf_maps (mapsTo_uhpOrbitAffine hmaps m hζ))
  have hG_I : ∀ m : ℕ, G m I = I := fun m ↦ by
    dsimp only [G]
    rw [uhpOrbitAffine_apply_I, hf_orb m, posAffInv_posAff_iter α hβ_pos]
  have hG_ΦI : ∀ m : ℕ, G m (uhpRescaled h hmaps m I) = posAff β α I := fun m ↦ by
    dsimp only [G]
    rw [uhpRescaled_def, uhpOrbitAffine_uhpOrbitAffineInv, uhpOrbitAffine_apply_I,
      hf_semi _ ((uhpOrbitPt h hmaps m).im_pos), hf_orb m]
    change (posAffInv β α)^[m] (posAff β α ((posAff β α)^[m] I)) = posAff β α I
    rw [← Function.iterate_succ_apply' (posAff β α), Function.iterate_succ_apply (posAff β α),
      posAffInv_posAff_iter α hβ_pos]
  have hlb_G : TauCeti.IsLocallyBoundedOn G upperHalfPlaneSet :=
    isLocallyBoundedOn_uhp_fix_I hG_diff hG_maps hG_I
  intro R hR
  by_contra hnot
  push Not at hnot
  have hfreq : ∃ᶠ m in atTop,
      ¬ (uhpClosedBall UpperHalfPlane.I R ⊆ G m '' uhpBall UpperHalfPlane.I (R + 1)) :=
    frequently_atTop.mpr hnot
  obtain ⟨ψ, hψ_mono, hψ_not⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨ρ₁, G_lim, hρ₁_mono, hG_lim_diff, hG_conv₁⟩ := TauCeti.montel isOpen_upperHalfPlaneSet
    (fun k ↦ hG_diff (ψ k)) (hlb_G.comp ψ)
  obtain ⟨ρ₂, Φ_lim', hρ₂_mono, -, hΦ'_conv⟩ := TauCeti.montel isOpen_upperHalfPlaneSet
    (fun k ↦ differentiableOn_uhpRescaled hh hmaps (ψ (ρ₁ k)))
    ((isLocallyBoundedOn_uhpRescaled hh hmaps).comp (fun k ↦ ψ (ρ₁ k)))
  let μ : ℕ → ℕ := fun k ↦ ψ (ρ₁ (ρ₂ k))
  have hμ_mono : StrictMono μ := hψ_mono.comp (hρ₁_mono.comp hρ₂_mono)
  have hG_conv : TendstoLocallyUniformlyOn (fun k ↦ G (μ k)) G_lim atTop upperHalfPlaneSet :=
    fun u hu x hx ↦ let ⟨t, ht, hev⟩ := hG_conv₁ u hu x hx
      ⟨t, ht, hρ₂_mono.tendsto_atTop.eventually hev⟩
  have hG_lim_I : G_lim I = I := tendsto_nhds_unique (hG_conv.tendsto_at (by simp))
    (tendsto_const_nhds.congr fun k ↦ (hG_I (μ k)).symm)
  have hG_lim_nn : ∀ w ∈ upperHalfPlaneSet, 0 ≤ (G_lim w).im := fun w hw ↦
    ge_of_tendsto ((Complex.continuous_im.tendsto (G_lim w)).comp (hG_conv.tendsto_at hw))
      (Eventually.of_forall fun k ↦ ((hG_maps (μ k) hw)).le)
  have hG_lim_maps : MapsTo G_lim upperHalfPlaneSet upperHalfPlaneSet :=
    mapsTo_upperHalfPlaneSet_of_im_nonneg_of_exists_im_pos hG_lim_diff hG_lim_nn (z₀ := I) (by
      simp [upperHalfPlaneSet])
      (by simp [hG_lim_I])
  obtain ⟨-, -, -, -, hΦ'I_im, hΦ'I_dist⟩ :=
    uhpRescaled_subseq_limit_of_infStep_pos hh hmaps hinf hc_pos hμ_mono hΦ'_conv
  have hG_Φ'I : G_lim (Φ_lim' I) = posAff β α I := by
    have ht1 := tendsto_comp_of_tendstoLocallyUniformlyOn isOpen_upperHalfPlaneSet
      (fun k ↦ hG_diff (μ k)) hG_conv strictMono_id
      (hΦ'I_im) (hΦ'_conv.tendsto_at (by simp [upperHalfPlaneSet]))
    have ht2 : Tendsto (fun k ↦ G (μ k) (uhpRescaled h hmaps (μ k) I)) atTop (𝓝 (posAff β α I)) :=
      tendsto_const_nhds.congr fun k ↦ (hG_ΦI (μ k)).symm
    exact tendsto_nhds_unique ht1 ht2
  have hG_lim_bij : BijOn G_lim upperHalfPlaneSet upperHalfPlaneSet :=
    bijOn_uhp_of_fix_I_dist_eq hG_lim_diff hG_lim_maps hG_lim_I hc_pos
      (z₁ := ⟨Φ_lim' I, hΦ'I_im⟩) (z₂ := ⟨posAff β α I, hβI⟩) hΦ'I_dist hβI_dist hG_Φ'I
  classical
  let G_inv : ℂ → ℂ := Function.invFunOn G_lim upperHalfPlaneSet
  have hG_inv_diff : DifferentiableOn ℂ G_inv upperHalfPlaneSet := by
    have h1 := DifferentiableOn.invFunOn hG_lim_diff isOpen_upperHalfPlaneSet hG_lim_bij.injOn
    rwa [hG_lim_bij.image_eq] at h1
  have hG_inv_maps : MapsTo G_inv upperHalfPlaneSet upperHalfPlaneSet := fun w hw ↦
    Function.invFunOn_mem (hG_lim_bij.surjOn hw)
  have hG_inv_left : ∀ w ∈ upperHalfPlaneSet, G_inv (G_lim w) = w := fun w hw ↦
    hG_lim_bij.injOn.leftInvOn_invFunOn hw
  have hG_inv_I : G_inv I = I := by
    have h := hG_inv_left I (by simp)
    rwa [hG_lim_I] at h
  have hH_conv : TendstoLocallyUniformlyOn (fun k ↦ G_inv ∘ G (μ k)) id atTop upperHalfPlaneSet :=
    tendstoLocallyUniformlyOn_comp_inv_id hG_conv hG_lim_diff hG_lim_maps hG_inv_diff hG_inv_left
  have hball_sub : uhpBall UpperHalfPlane.I (R + 1) ⊆ upperHalfPlaneSet :=
    uhpBall_subset_upperHalfPlaneSet _ _
  have hcl_sub : uhpClosedBall UpperHalfPlane.I R ⊆ uhpBall UpperHalfPlane.I (R + 1) :=
    fun _ hz ↦ by
      obtain ⟨hz_im, hz_d⟩ := mem_uhpClosedBall_iff.mp hz
      exact mem_uhpBall_iff.mpr ⟨hz_im, by linarith⟩
  have hev := subset_image_of_tendstoLocallyUniformlyOn_id
    (isOpen_uhpBall UpperHalfPlane.I (R + 1))
    (fun k ↦ (hG_inv_diff.comp (hG_diff (μ k)) (hG_maps (μ k))).mono hball_sub)
    (hH_conv.mono hball_sub) (isCompact_uhpClosedBall UpperHalfPlane.I R) hcl_sub
  obtain ⟨k, hk⟩ := hev.exists
  refine hψ_not (ρ₁ (ρ₂ k)) fun ζ hζ ↦ ?_
  obtain ⟨hζ_im, hζ_d⟩ := mem_uhpClosedBall_iff.mp hζ
  have hGinvζ_mem : G_inv ζ ∈ uhpClosedBall UpperHalfPlane.I R := by
    have hsp := dist_uhp_map_le hG_inv_diff hG_inv_maps ⟨ζ, hζ_im⟩ UpperHalfPlane.I
    have hI_eq : (⟨G_inv (UpperHalfPlane.I : ℂ),
        (hG_inv_maps (by simp [upperHalfPlaneSet]))⟩ : ℍ) = UpperHalfPlane.I :=
      UpperHalfPlane.ext (by simpa [UpperHalfPlane.coe_I] using hG_inv_I)
    rw [hI_eq] at hsp
    exact mem_uhpClosedBall_iff.mpr
      ⟨(hG_inv_maps (hζ_im)), hsp.trans hζ_d⟩
  obtain ⟨u, hu_ball, hu_eq⟩ := hk hGinvζ_mem
  refine ⟨u, hu_ball, ?_⟩
  have hGinv_inj : InjOn G_inv upperHalfPlaneSet := fun w₁ hw₁ w₂ hw₂ heq ↦ by
    have h1 := Function.invFunOn_eq (hG_lim_bij.surjOn hw₁)
    have h2 := Function.invFunOn_eq (hG_lim_bij.surjOn hw₂)
    rw [← h1, ← h2]
    exact congrArg G_lim heq
  exact hGinv_inj (hG_maps (μ k) (hball_sub hu_ball)) (hζ_im) hu_eq

private lemma posStep_orbit_ball_covering {h f : ℂ → ℂ} {β α : ℝ}
    (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet) (hβ_pos : 0 < β)
    (hf_maps : MapsTo f upperHalfPlaneSet upperHalfPlaneSet) (hfI : f I = I)
    (hf_semi : ∀ w ∈ upperHalfPlaneSet, f (h w) = (β : ℂ) * f w + (α : ℂ))
    (hG_cov : ∀ R : ℝ, 0 < R → ∃ N : ℕ, ∀ m ≥ N,
      uhpClosedBall UpperHalfPlane.I R ⊆
        (fun ζ ↦ (posAffInv β α)^[m] (f (uhpOrbitAffine h hmaps m ζ))) ''
          uhpBall UpperHalfPlane.I (R + 1)) :
    ∀ R : ℝ, 0 < R → ∃ N : ℕ, ∀ m ≥ N,
      uhpClosedBall ⟨f (uhpOrbitPt h hmaps m),
        (hf_maps ((uhpOrbitPt h hmaps m).im_pos))⟩ R ⊆
        f '' uhpBall (uhpOrbitPt h hmaps m) (R + 1) := by
  have hf_orb := posStep_orbit_eq_iter hmaps hfI hf_semi
  intro R hR
  obtain ⟨N, hN⟩ := hG_cov R hR
  refine ⟨N, fun m hm ζ hζ ↦ ?_⟩
  obtain ⟨hζ_im, hζ_d⟩ := mem_uhpClosedBall_iff.mp hζ
  have hAinvζ_im : 0 < ((posAffInv β α)^[m] ζ).im :=
    ((posAffInv_mapsTo α hβ_pos).iterate m (hζ_im))
  have hAinvζ_mem : (posAffInv β α)^[m] ζ ∈ uhpClosedBall UpperHalfPlane.I R := by
    refine mem_uhpClosedBall_iff.mpr ⟨hAinvζ_im, ?_⟩
    have hdist := dist_posAff_iter α hβ_pos m ⟨(posAffInv β α)^[m] ζ, hAinvζ_im⟩ UpperHalfPlane.I
    have h1 : (⟨(posAff β α)^[m] ((posAffInv β α)^[m] ζ),
        ((posAff_mapsTo α hβ_pos).iterate m
          (hAinvζ_im))⟩ : ℍ) = ⟨ζ, hζ_im⟩ :=
      UpperHalfPlane.ext (posAff_posAffInv_iter α hβ_pos m ζ)
    have h2 : (⟨(posAff β α)^[m] (UpperHalfPlane.I : ℂ),
        ((posAff_mapsTo α hβ_pos).iterate m
          (UpperHalfPlane.I.im_pos))⟩ : ℍ) =
        ⟨f (uhpOrbitPt h hmaps m),
          (hf_maps ((uhpOrbitPt h hmaps m).im_pos))⟩ :=
      UpperHalfPlane.ext (hf_orb m).symm
    rw [h1, h2] at hdist
    exact hdist.symm.le.trans hζ_d
  obtain ⟨u, hu_ball, hu_eq⟩ := hN m hm hAinvζ_mem
  obtain ⟨hu_im, hu_d⟩ := mem_uhpBall_iff.mp hu_ball
  refine ⟨uhpOrbitAffine h hmaps m u, mem_uhpBall_iff.mpr ⟨(mapsTo_uhpOrbitAffine hmaps m
    (hu_im)), ?_⟩, ?_⟩
  · have hdist := dist_uhpOrbitAffine hmaps m ⟨u, hu_im⟩ UpperHalfPlane.I
    have hI_eq : (⟨uhpOrbitAffine h hmaps m (UpperHalfPlane.I : ℂ),
        (mapsTo_uhpOrbitAffine hmaps m (UpperHalfPlane.I.im_pos))⟩ : ℍ) =
          uhpOrbitPt h hmaps m :=
      UpperHalfPlane.ext (uhpOrbitAffine_apply_I hmaps m)
    rw [hI_eq] at hdist
    exact hdist.le.trans_lt hu_d
  · have h1 := congrArg ((posAff β α)^[m]) hu_eq
    dsimp only at h1
    rw [posAff_posAffInv_iter α hβ_pos m, posAff_posAffInv_iter α hβ_pos m] at h1
    exact h1

private lemma exists_posStep_intertwiner_and_covering {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
      (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (hinf : ∀ w ∈ upperHalfPlaneSet, Tendsto (fun n : ℕ ↦ h^[n] w) atTop (cobounded ℂ))
    (hc_pos : 0 < uhpOrbitInfStep h hmaps) :
    ∃ (f : ℂ → ℂ) (β α : ℝ), 1 ≤ β ∧ (β = 1 → α ≠ 0) ∧
      DifferentiableOn ℂ f upperHalfPlaneSet ∧ ∃ hfm : MapsTo f upperHalfPlaneSet upperHalfPlaneSet,
        f I = I ∧
      (∀ w ∈ upperHalfPlaneSet, f (h w) = (β : ℂ) * f w + (α : ℂ)) ∧
      (∀ R : ℝ, 0 < R → ∃ N : ℕ, ∀ m ≥ N, InjOn f (uhpBall (uhpOrbitPt h hmaps m) R)) ∧
      (∀ R : ℝ, 0 < R → ∃ N : ℕ, ∀ m ≥ N,
        uhpClosedBall ⟨f (uhpOrbitPt h hmaps m),
          (hfm ((uhpOrbitPt h hmaps m).im_pos))⟩ R ⊆
          f '' uhpBall (uhpOrbitPt h hmaps m) (R + 1)) := by
  obtain ⟨f, β, α, hβ_ge, hα_ne, hf_diff, hf_maps, hfI, hf_semi, ⟨hβI, hβI_dist⟩, hf_inj⟩ :=
    exists_posStep_intertwiner hh hmaps hinf hc_pos
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ_ge
  have hG_cov := posStep_rescaled_ball_covering hh hmaps hinf hc_pos hβ_pos hf_diff hf_maps
    hfI hf_semi hβI hβI_dist
  exact ⟨f, β, α, hβ_ge, hα_ne, hf_diff, hf_maps, hfI, hf_semi, hf_inj,
    posStep_orbit_ball_covering hmaps hβ_pos hf_maps hfI hf_semi hG_cov⟩

private lemma arg_mem_Ioo_pi_of_im_pos' {ζ : ℂ} (hζ : 0 < ζ.im) : ζ.arg ∈ Ioo 0 π := by
  refine ⟨?_, Complex.arg_lt_pi_iff.mpr (Or.inr hζ.ne')⟩
  refine (Complex.arg_nonneg_iff.mpr hζ.le).lt_of_ne' fun h0 ↦ ?_
  linarith [(Complex.arg_eq_zero_iff.mp h0).2]

private lemma two_div_pi_mul_min_le_sin {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    2 / π * min θ (π - θ) ≤ Real.sin θ := by
  by_cases hle : θ ≤ π / 2
  · rw [min_eq_left (by linarith)]
    exact Real.mul_le_sin hθ.1.le hle
  · rw [min_eq_right (by linarith)]
    rw [← Real.sin_pi_sub]
    exact Real.mul_le_sin (by linarith [hθ.2]) (by linarith)

private lemma posStep_sigma_iterate_mem_uhpBall {h σ : ℂ → ℂ} {q : ℕ → ℍ}
    (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
      (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (hσ_diff : DifferentiableOn ℂ σ upperHalfPlaneSet)
      (hσ_maps : MapsTo σ upperHalfPlaneSet upperHalfPlaneSet)
    (hσ_orb : ∀ m : ℕ, σ (uhpOrbitPt h hmaps m) = (q m : ℂ))
    {R_K : ℝ} {k n : ℕ} (hRK_le : R_K ≤ (k : ℝ)) {w : ℂ}
    (hwK : w ∈ uhpClosedBall UpperHalfPlane.I R_K) :
    σ (h^[n] w) ∈ uhpBall (q n) ((k : ℝ) + 1) := by
  obtain ⟨hw_im, hw_d⟩ := mem_uhpClosedBall_iff.mp hwK
  have hsp := dist_uhp_map_le
    (hσ_diff.comp (iterate_differentiableOn_upperHalfPlaneSet hh hmaps n) (hmaps.iterate n))
    (hσ_maps.comp (hmaps.iterate n)) ⟨w, hw_im⟩ UpperHalfPlane.I
  dsimp only [Function.comp_apply] at hsp
  have hI_eq : (⟨σ (h^[n] (UpperHalfPlane.I : ℂ)),
      (hσ_maps (hmaps.iterate n (by simp [upperHalfPlaneSet])))⟩ : ℍ) = q n :=
    UpperHalfPlane.ext (by rw [← hσ_orb n, uhpOrbitPt_coe]; rfl)
  rw [hI_eq] at hsp
  exact mem_uhpBall_iff.mpr
    ⟨(hσ_maps (hmaps.iterate n (hw_im))),
      (hsp.trans hw_d).trans_lt (by linarith)⟩

private lemma posStep_iterate_mem_uhpBall {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
      (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    {R_K : ℝ} {k n : ℕ} (hRK_le : R_K ≤ (k : ℝ)) {w : ℂ}
    (hwK : w ∈ uhpClosedBall UpperHalfPlane.I R_K) :
    h^[n] w ∈ uhpBall (uhpOrbitPt h hmaps n) ((k : ℝ) + 2) := by
  obtain ⟨hw_im, hw_d⟩ := mem_uhpClosedBall_iff.mp hwK
  have h0 : w ∈ uhpBall (uhpOrbitPt h hmaps 0) ((k : ℝ) + 2) :=
    mem_uhpBall_iff.mpr ⟨hw_im, by rw [uhpOrbitPt_zero]; linarith⟩
  simpa using mapsTo_uhpBall_iterate_h hh hmaps 0 n ((k : ℝ) + 2) h0

private lemma posStep_hyperbolic_compat {h f : ℂ → ℂ} {β aShift : ℝ} {z₀ : ℍ} {q : ℕ → ℍ}
    (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
      (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet) (hβ : 1 < β)
    (hq_eq : ∀ m : ℕ, (q m : ℂ) = ((β ^ m : ℝ) : ℂ) * (z₀ : ℂ))
    {N_big : ℕ → ℕ}
    (hN_inj : ∀ k m, N_big k ≤ m →
      InjOn f (uhpBall (uhpOrbitPt h hmaps m)
        (((k : ℝ) + 2) + (2 * ((k : ℝ) + 1) / Real.log β) * uhpOrbitStep h hmaps 0 + 1)))
    {m₁ k₁ m₂ k₂ : ℕ} (hm₁ : N_big k₁ ≤ m₁) (hm₂ : N_big k₂ ≤ m₂) {u₁ u₂ : ℂ}
    (hu₁ : u₁ ∈ uhpBall (uhpOrbitPt h hmaps m₁) ((k₁ : ℝ) + 2))
    (hu₂ : u₂ ∈ uhpBall (uhpOrbitPt h hmaps m₂) ((k₂ : ℝ) + 2))
    (hσu₁ : f u₁ + (aShift : ℂ) ∈ uhpBall (q m₁) ((k₁ : ℝ) + 1))
    (hσu₂ : f u₂ + (aShift : ℂ) ∈ uhpBall (q m₂) ((k₂ : ℝ) + 1))
    (heq : f u₁ + (aShift : ℂ) = f u₂ + (aShift : ℂ)) : u₁ = u₂ := by
  have hβ_pos : 0 < β := lt_trans zero_lt_one hβ
  have hlogβ : 0 < Real.log β := Real.log_pos hβ
  have hcompat_le : ∀ {a₁ b₁ a₂ b₂ : ℕ} {x₁ x₂ : ℂ}, N_big b₂ ≤ a₂ → b₁ ≤ b₂ →
      x₁ ∈ uhpBall (uhpOrbitPt h hmaps a₁) ((b₁ : ℝ) + 2) →
      x₂ ∈ uhpBall (uhpOrbitPt h hmaps a₂) ((b₂ : ℝ) + 2) →
      f x₁ + (aShift : ℂ) ∈ uhpBall (q a₁) ((b₁ : ℝ) + 1) →
      f x₂ + (aShift : ℂ) ∈ uhpBall (q a₂) ((b₂ : ℝ) + 1) →
      f x₁ + (aShift : ℂ) = f x₂ + (aShift : ℂ) → x₁ = x₂ := by
    intro a₁ b₁ a₂ b₂ x₁ x₂ ha₂ hb hx₁ hx₂ hBx₁ hBx₂ hσeq
    obtain ⟨hσ1_im, hσ1_d⟩ := mem_uhpBall_iff.mp hBx₁
    obtain ⟨hσ2_im, hσ2_d⟩ := mem_uhpBall_iff.mp hBx₂
    have hq_dist : dist (q a₁) (q a₂) < 2 * ((b₂ : ℝ) + 1) := by
      have htri := dist_triangle (q a₁) ⟨f x₁ + (aShift : ℂ), hσ1_im⟩ (q a₂)
      have h1 : dist (q a₁) ⟨f x₁ + (aShift : ℂ), hσ1_im⟩ < (b₁ : ℝ) + 1 := by rwa [dist_comm]
      have h2 : dist ⟨f x₁ + (aShift : ℂ), hσ1_im⟩ (q a₂) < (b₂ : ℝ) + 1 := by
        have heqH : (⟨f x₁ + (aShift : ℂ), hσ1_im⟩ : ℍ) = ⟨f x₂ + (aShift : ℂ), hσ2_im⟩ :=
          UpperHalfPlane.ext hσeq
        rwa [heqH]
      have hbR : (b₁ : ℝ) ≤ (b₂ : ℝ) := Nat.cast_le.mpr hb
      linarith
    have hlog_dist : |(a₁ : ℝ) - (a₂ : ℝ)| * Real.log β ≤ dist (q a₁) (q a₂) := by
      have hdl := UpperHalfPlane.dist_log_im_le (q a₁) (q a₂)
      have him1 : (q a₁).im = β ^ a₁ * z₀.im := by
        change ((q a₁ : ℂ)).im = _; rw [hq_eq a₁, Complex.im_ofReal_mul]; rfl
      have him2 : (q a₂).im = β ^ a₂ * z₀.im := by
        change ((q a₂ : ℂ)).im = _; rw [hq_eq a₂, Complex.im_ofReal_mul]; rfl
      rw [him1, him2, Real.dist_eq, Real.log_mul (pow_pos hβ_pos _).ne' z₀.im_pos.ne',
        Real.log_mul (pow_pos hβ_pos _).ne' z₀.im_pos.ne', Real.log_pow, Real.log_pow,
        add_sub_add_right_eq_sub, ← sub_mul, abs_mul, abs_of_pos hlogβ] at hdl
      exact hdl
    have hdiff_m : |(a₁ : ℝ) - (a₂ : ℝ)| ≤ 2 * ((b₂ : ℝ) + 1) / Real.log β :=
      (le_div_iff₀ hlogβ).mpr (hlog_dist.trans hq_dist.le)
    have hx₁_big : x₁ ∈ uhpBall (uhpOrbitPt h hmaps a₂)
        (((b₂ : ℝ) + 2) + (2 * ((b₂ : ℝ) + 1) / Real.log β) * uhpOrbitStep h hmaps 0 + 1) :=
      mem_uhpBall_orbitPt_of_index_diff_le hh hmaps hx₁ hdiff_m (by
        have hbR : (b₁ : ℝ) ≤ (b₂ : ℝ) := Nat.cast_le.mpr hb
        linarith)
    have hx₂_big : x₂ ∈ uhpBall (uhpOrbitPt h hmaps a₂)
        (((b₂ : ℝ) + 2) + (2 * ((b₂ : ℝ) + 1) / Real.log β) * uhpOrbitStep h hmaps 0 + 1) := by
      obtain ⟨him, hd⟩ := mem_uhpBall_iff.mp hx₂
      have hnn : 0 ≤ (2 * ((b₂ : ℝ) + 1) / Real.log β) * uhpOrbitStep h hmaps 0 := by
        have hd0 : 0 ≤ uhpOrbitStep h hmaps 0 := uhpOrbitStep_def h hmaps 0 ▸ dist_nonneg
        positivity
      exact mem_uhpBall_iff.mpr ⟨him, by linarith⟩
    exact hN_inj b₂ a₂ ha₂ hx₁_big hx₂_big (add_right_cancel hσeq)
  rcases le_total k₁ k₂ with hle | hle
  · exact hcompat_le hm₂ hle hu₁ hu₂ hσu₁ hσu₂ heq
  · exact (hcompat_le hm₁ hle hu₂ hu₁ hσu₂ hσu₁ heq.symm).symm

private lemma posStep_hyperbolic_sector_cov {β : ℝ} (hβ : 1 < β) {z₀ : ℍ}
    (hz₀_norm_pos : 0 < ‖(z₀ : ℂ)‖) {q : ℕ → ℍ}
    (hq_eq : ∀ m : ℕ, (q m : ℂ) = ((β ^ m : ℝ) : ℂ) * (z₀ : ℂ))
    {N_big : ℕ → ℕ} {raw : ℕ → ℝ} {a : ℕ → ℝ} {M : ℝ → ℝ}
    (hraw_eq : ∀ k₀ : ℕ,
      raw k₀ = β ^ (N_big (Nat.ceil (((β * ‖(z₀ : ℂ)‖ + 1) / √(2 * ‖(z₀ : ℂ)‖) +
        dist UpperHalfPlane.I z₀ + 1) * ((k₀ : ℝ) + 1))) + 1) * ‖(z₀ : ℂ)‖ + 1)
    (ha_ge : ∀ k : ℕ, raw k ≤ a k) (hM_eq : ∀ k : ℕ, M (k : ℝ) = a k) (hM_mono : Monotone M)
    {ζ : ℂ} (hζ : ζ ∈ uhpPolarSector M) :
    ∃ m k : ℕ, N_big k ≤ m ∧ ζ ∈ uhpBall (q m) ((k : ℝ) + 1) := by
  have hβ_pos : 0 < β := lt_trans zero_lt_one hβ
  have hlogβ : 0 < Real.log β := Real.log_pos hβ
  let C₀ : ℝ := (β * ‖(z₀ : ℂ)‖ + 1) / √(2 * ‖(z₀ : ℂ)‖) + dist UpperHalfPlane.I z₀ + 1
  have hC₀_pos : 0 < C₀ := by
    have h1 : 0 ≤ (β * ‖(z₀ : ℂ)‖ + 1) / √(2 * ‖(z₀ : ℂ)‖) := by positivity
    have h2 : 0 ≤ dist UpperHalfPlane.I z₀ := dist_nonneg
    dsimp only [C₀]; linarith
  obtain ⟨hζ_im, hζ_norm⟩ := mem_uhpPolarSector_iff.mp hζ
  have hθ : ζ.arg ∈ Ioo 0 π := arg_mem_Ioo_pi_of_im_pos' hζ_im
  let t : ℝ := π / min ζ.arg (π - ζ.arg)
  have hmin_pos : 0 < min ζ.arg (π - ζ.arg) := lt_min hθ.1 (sub_pos.mpr hθ.2)
  have hmin_le : min ζ.arg (π - ζ.arg) ≤ π / 2 := by
    by_cases hle : ζ.arg ≤ π / 2
    · exact (min_le_left _ _).trans hle
    · exact (min_le_right _ _).trans (by linarith)
  have ht_ge2 : 2 ≤ t := by dsimp only [t]; rw [le_div_iff₀ hmin_pos]; linarith
  let k₀ : ℕ := Nat.floor t
  have hk₀_le : (k₀ : ℝ) ≤ t := Nat.floor_le (by linarith)
  have hk₀_lt : t < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one t
  let k : ℕ := Nat.ceil (C₀ * ((k₀ : ℝ) + 1))
  have hM_ge : β ^ (N_big k + 1) * ‖(z₀ : ℂ)‖ < ‖ζ‖ := by
    have h1 : raw k₀ ≤ a k₀ := ha_ge k₀
    have h2 : a k₀ = M (k₀ : ℝ) := (hM_eq k₀).symm
    have h3 : M (k₀ : ℝ) ≤ M t := hM_mono hk₀_le
    have h4 : raw k₀ < ‖ζ‖ := h1.trans_lt (h2 ▸ h3.trans_lt hζ_norm)
    rw [hraw_eq k₀] at h4
    change β ^ (N_big k + 1) * ‖(z₀ : ℂ)‖ + 1 < ‖ζ‖ at h4
    linarith
  have hnorm_ge_z0 : ‖(z₀ : ℂ)‖ < ‖ζ‖ := by
    have hpow_ge : (1 : ℝ) ≤ β ^ (N_big k + 1) := one_le_pow₀ hβ.le
    nlinarith
  let rlog : ℝ := Real.log (‖ζ‖ / ‖(z₀ : ℂ)‖) / Real.log β
  have hrlog_ge : ((N_big k + 1 : ℕ) : ℝ) < rlog := by
    dsimp only [rlog]
    rw [lt_div_iff₀ hlogβ, ← Real.log_pow, Real.log_lt_log_iff (pow_pos hβ_pos _)
      (div_pos (lt_trans hz₀_norm_pos hnorm_ge_z0) hz₀_norm_pos), lt_div_iff₀ hz₀_norm_pos]
    exact hM_ge
  let m : ℕ := Nat.floor rlog
  have hm_ge : N_big k ≤ m := by
    have hle : N_big k + 1 ≤ m := Nat.le_floor hrlog_ge.le
    omega
  have hm_le : (m : ℝ) ≤ rlog :=
    Nat.floor_le ((by positivity : (0 : ℝ) ≤ ((N_big k + 1 : ℕ) : ℝ)).trans hrlog_ge.le)
  have hm_lt : rlog < (m : ℝ) + 1 := Nat.lt_floor_add_one rlog
  have hβm_le : β ^ m * ‖(z₀ : ℂ)‖ ≤ ‖ζ‖ := by
    rw [← le_div_iff₀ hz₀_norm_pos, ← Real.log_le_log_iff (pow_pos hβ_pos m)
      (div_pos (lt_trans hz₀_norm_pos hnorm_ge_z0) hz₀_norm_pos), Real.log_pow]
    exact (le_div_iff₀ hlogβ).mp hm_le
  have hζ_lt_βm1 : ‖ζ‖ < β ^ (m + 1) * ‖(z₀ : ℂ)‖ := by
    rw [← div_lt_iff₀ hz₀_norm_pos, ← Real.log_lt_log_iff
      (div_pos (lt_trans hz₀_norm_pos hnorm_ge_z0) hz₀_norm_pos) (pow_pos hβ_pos (m + 1)),
      Real.log_pow]
    have hlt := (div_lt_iff₀ hlogβ).mp hm_lt
    push_cast; linarith
  refine ⟨m, k, hm_ge, mem_uhpBall_iff.mpr ⟨hζ_im, ?_⟩⟩
  let u : ℍ := ⟨(((β ^ m : ℝ)⁻¹ : ℝ) : ℂ) * ζ, by
    rw [Complex.im_ofReal_mul]; exact mul_pos (inv_pos.mpr (pow_pos hβ_pos m)) hζ_im⟩
  have hdist_eq : dist (⟨ζ, hζ_im⟩ : ℍ) (q m) = dist u z₀ := by
    have hu1 : 0 < (((β ^ m : ℝ) : ℂ) * (u : ℂ) + ((0 : ℝ) : ℂ)).im := by
      rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
      exact mul_pos (pow_pos hβ_pos m) u.im_pos
    have hv1 : 0 < (((β ^ m : ℝ) : ℂ) * (z₀ : ℂ) + ((0 : ℝ) : ℂ)).im := by
      rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
      exact mul_pos (pow_pos hβ_pos m) z₀.im_pos
    have h1 : (⟨ζ, hζ_im⟩ : ℍ) = ⟨((β ^ m : ℝ) : ℂ) * (u : ℂ) + ((0 : ℝ) : ℂ), hu1⟩ :=
      UpperHalfPlane.ext (by
        change ζ = ((β ^ m : ℝ) : ℂ) * ((((β ^ m : ℝ)⁻¹ : ℝ) : ℂ) * ζ) + ((0 : ℝ) : ℂ)
        rw [Complex.ofReal_zero, add_zero, ← mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (pow_pos hβ_pos m).ne', Complex.ofReal_one, one_mul])
    have h2 : q m = ⟨((β ^ m : ℝ) : ℂ) * (z₀ : ℂ) + ((0 : ℝ) : ℂ), hv1⟩ :=
      UpperHalfPlane.ext (by simp [hq_eq m])
    rw [h1, h2]
    exact dist_uhp_mul_add 0 (pow_pos hβ_pos m) u z₀ hu1 hv1
  have hu_norm_le : ‖(u : ℂ)‖ ≤ β * ‖(z₀ : ℂ)‖ := by
    dsimp only [u]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (pow_pos hβ_pos m).le),
      inv_mul_le_iff₀ (pow_pos hβ_pos m)]
    have hpow : β ^ (m + 1) = β ^ m * β := pow_succ β m
    nlinarith
  have hu_norm_ge : ‖(z₀ : ℂ)‖ ≤ ‖(u : ℂ)‖ := by
    dsimp only [u]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (pow_pos hβ_pos m).le),
      le_inv_mul_iff₀ (pow_pos hβ_pos m)]
    linarith
  have hu_im_ge : 2 * ‖(z₀ : ℂ)‖ / t ≤ u.im := by
    have hζ_im_eq : ζ.im = ‖ζ‖ * Real.sin ζ.arg := by
      rw [Complex.sin_arg, mul_div_cancel₀ _ (lt_trans hz₀_norm_pos hnorm_ge_z0).ne']
    have hu_im_eq : u.im = ‖(u : ℂ)‖ * Real.sin ζ.arg := by
      change ((((β ^ m : ℝ)⁻¹ : ℝ) : ℂ) * ζ).im = _
      rw [Complex.im_ofReal_mul, hζ_im_eq]
      dsimp only [u]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (pow_pos hβ_pos m).le)]
      ring
    have hsin_ge := two_div_pi_mul_min_le_sin hθ
    have h2t : 2 / π * min ζ.arg (π - ζ.arg) = 2 / t := by
      dsimp only [t]; field_simp [Real.pi_pos.ne', hmin_pos.ne']
    rw [h2t] at hsin_ge
    rw [hu_im_eq]
    calc 2 * ‖(z₀ : ℂ)‖ / t = ‖(z₀ : ℂ)‖ * (2 / t) := by ring
      _ ≤ ‖(u : ℂ)‖ * Real.sin ζ.arg :=
        mul_le_mul hu_norm_ge hsin_ge (by positivity) (norm_nonneg _)
  have hduI : dist u UpperHalfPlane.I ≤ ((β * ‖(z₀ : ℂ)‖ + 1) / √(2 * ‖(z₀ : ℂ)‖)) * t := by
    have h1 := UpperHalfPlane.dist_le_dist_coe_div_sqrt u UpperHalfPlane.I
    have hnum : dist (u : ℂ) UpperHalfPlane.I ≤ β * ‖(z₀ : ℂ)‖ + 1 := by
      rw [Complex.dist_eq, UpperHalfPlane.coe_I]
      exact (norm_sub_le (u : ℂ) I).trans (by rw [Complex.norm_I]; linarith)
    have hden_ge : √(2 * ‖(z₀ : ℂ)‖) / t ≤ √(u.im * (UpperHalfPlane.I).im) := by
      have hIim : (UpperHalfPlane.I).im = 1 := by simp
      rw [hIim, mul_one]
      have hsqrt_le : √(2 * ‖(z₀ : ℂ)‖ / t) ≤ √u.im := Real.sqrt_le_sqrt hu_im_ge
      have ht_sq : √t ≤ t := by
        have h1 : 1 ≤ √t := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        nlinarith [Real.sq_sqrt (by linarith : 0 ≤ t)]
      have hdiv_le : √(2 * ‖(z₀ : ℂ)‖) / t ≤ √(2 * ‖(z₀ : ℂ)‖) / √t :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by linarith)) ht_sq
      rw [Real.sqrt_div (by positivity)] at hsqrt_le
      exact hdiv_le.trans hsqrt_le
    have hdiv := div_le_div₀ (by positivity) hnum
      (div_pos (Real.sqrt_pos.mpr (by positivity)) (by linarith)) hden_ge
    have hsimp : (β * ‖(z₀ : ℂ)‖ + 1) / (√(2 * ‖(z₀ : ℂ)‖) / t) =
        ((β * ‖(z₀ : ℂ)‖ + 1) / √(2 * ‖(z₀ : ℂ)‖)) * t := by
      rw [div_div_eq_mul_div, mul_div_right_comm]
    exact h1.trans (hdiv.trans_eq hsimp)
  have htri := dist_triangle u UpperHalfPlane.I z₀
  have hk_ge : C₀ * ((k₀ : ℝ) + 1) ≤ (k : ℝ) := Nat.le_ceil _
  have ht_lt : C₀ * t < C₀ * ((k₀ : ℝ) + 1) := mul_lt_mul_of_pos_left hk₀_lt hC₀_pos
  have hfinal : dist u z₀ < C₀ * t := by
    dsimp only [C₀]
    have hdz_nn : 0 ≤ dist UpperHalfPlane.I z₀ := dist_nonneg
    nlinarith
  rw [hdist_eq]; linarith

private lemma posStep_hyperbolic_absorb {h σ : ℂ → ℂ} {β : ℝ} {q : ℕ → ℍ}
    (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
      (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet) (hβ : 1 < β)
    (hσ_diff : DifferentiableOn ℂ σ upperHalfPlaneSet)
      (hσ_maps : MapsTo σ upperHalfPlaneSet upperHalfPlaneSet)
    (hσ_iter : ∀ (n : ℕ) {w : ℂ}, w ∈ upperHalfPlaneSet → σ (h^[n] w) = ((β ^ n : ℝ) : ℂ) * σ w)
    (hσ_orb : ∀ m : ℕ, σ (uhpOrbitPt h hmaps m) = (q m : ℂ))
    {M : ℝ → ℝ} (hM_cont : Continuous M) (N_big : ℕ → ℕ)
    {K : Set ℂ} (hKc : IsCompact K) (hKsub : K ⊆ upperHalfPlaneSet) :
    ∃ n k : ℕ, N_big k ≤ n ∧
      MapsTo (σ ∘ h^[n]) K (uhpPolarSector M ∩ uhpBall (q n) ((k : ℝ) + 1)) ∧
      MapsTo (h^[n]) K (uhpBall (uhpOrbitPt h hmaps n) ((k : ℝ) + 2)) := by
  have hβ_pos : 0 < β := lt_trans zero_lt_one hβ
  obtain ⟨R_K, -, hK_ball⟩ := exists_uhpClosedBall_I_superset hKc hKsub
  let k : ℕ := Nat.ceil R_K
  have hRK_le_k : R_K ≤ (k : ℝ) := Nat.le_ceil R_K
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨N_big k, k, le_rfl, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
  · let L : Set ℂ := σ '' K
    have hLc : IsCompact L := hKc.image_of_continuousOn (hσ_diff.continuousOn.mono hKsub)
    have hLne : L.Nonempty := hKne.image σ
    have hLsub : L ⊆ upperHalfPlaneSet := (Set.image_mono hKsub).trans hσ_maps.image_subset
    obtain ⟨ζ₀, hζ₀L, hζ₀_min⟩ := hLc.exists_isMinOn hLne continuous_norm.continuousOn
    have hrmin_pos : 0 < ‖ζ₀‖ := norm_pos_iff.mpr fun h0 ↦ by
      have him := (hLsub hζ₀L); simp [h0] at him
    have hM_cont_L : ContinuousOn (fun ζ : ℂ ↦ M (π / min ζ.arg (π - ζ.arg))) L := by
      have harg : ContinuousOn Complex.arg L :=
        Complex.continuousOn_arg.mono fun ζ hζ ↦
          Complex.mem_slitPlane_iff.mpr (Or.inr ((hLsub hζ)).ne')
      have hmin : ContinuousOn (fun ζ : ℂ ↦ min ζ.arg (π - ζ.arg)) L :=
        harg.inf (continuousOn_const.sub harg)
      have hmin_ne : ∀ ζ ∈ L, min ζ.arg (π - ζ.arg) ≠ 0 := fun ζ hζ ↦ by
        have hIoo := arg_mem_Ioo_pi_of_im_pos' ((hLsub hζ))
        exact (lt_min hIoo.1 (sub_pos.mpr hIoo.2)).ne'
      exact hM_cont.comp_continuousOn (continuousOn_const.div hmin hmin_ne)
    obtain ⟨ζ₁, _, hζ₁_max⟩ := hLc.exists_isMaxOn hLne hM_cont_L
    let C_M : ℝ := M (π / min ζ₁.arg (π - ζ₁.arg))
    have hpow_top : Tendsto (fun n : ℕ ↦ β ^ n * ‖ζ₀‖) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hβ).atTop_mul_const hrmin_pos
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (tendsto_atTop.mp hpow_top (C_M + 1))
    let n : ℕ := max (N_big k) n₀
    refine ⟨n, k, le_max_left _ _, fun w hw ↦ ⟨?_, ?_⟩, fun w hw ↦ ?_⟩
    · have hσn : σ (h^[n] w) = ((β ^ n : ℝ) : ℂ) * σ w := hσ_iter n (hKsub hw)
      rw [Function.comp_apply, mem_uhpPolarSector_iff, hσn]
      refine ⟨?_, ?_⟩
      · rw [Complex.im_ofReal_mul]
        exact mul_pos (pow_pos hβ_pos n) ((hσ_maps (hKsub hw)))
      · rw [Complex.arg_ofReal_mul (pow_pos hβ_pos n) (σ w), norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (pow_pos hβ_pos n).le]
        have h1 : M (π / min (σ w).arg (π - (σ w).arg)) ≤ C_M :=
          hζ₁_max (mem_image_of_mem σ hw)
        have h2 : C_M + 1 ≤ β ^ n * ‖ζ₀‖ := hn₀ n (le_max_right _ _)
        have h3 : ‖ζ₀‖ ≤ ‖σ w‖ := hζ₀_min (mem_image_of_mem σ hw)
        have h4 : β ^ n * ‖ζ₀‖ ≤ β ^ n * ‖σ w‖ :=
          mul_le_mul_of_nonneg_left h3 (pow_pos hβ_pos n).le
        linarith
    · exact posStep_sigma_iterate_mem_uhpBall hh hmaps hσ_diff hσ_maps hσ_orb hRK_le_k (hK_ball hw)
    · exact posStep_iterate_mem_uhpBall hh hmaps hRK_le_k (hK_ball hw)

private lemma exists_isFundamentalSet_uhp_hyperbolic {h f : ℂ → ℂ} {β α : ℝ}
    (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
      (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (hβ : 1 < β) (hf_diff : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hf_maps : MapsTo f upperHalfPlaneSet upperHalfPlaneSet) (hfI : f I = I)
    (hf_semi : ∀ w ∈ upperHalfPlaneSet, f (h w) = (β : ℂ) * f w + (α : ℂ))
    (hf_inj : ∀ R : ℝ, 0 < R → ∃ N : ℕ, ∀ m ≥ N, InjOn f (uhpBall (uhpOrbitPt h hmaps m) R))
    (hf_cov : ∀ R : ℝ, 0 < R → ∃ N : ℕ, ∀ m ≥ N,
      uhpClosedBall ⟨f (uhpOrbitPt h hmaps m),
        (hf_maps ((uhpOrbitPt h hmaps m).im_pos))⟩ R ⊆
        f '' uhpBall (uhpOrbitPt h hmaps m) (R + 1)) :
    ∃ V : Set ℂ, IsFundamentalSet h upperHalfPlaneSet V := by
  have hβ_pos : 0 < β := lt_trans zero_lt_one hβ
  let aShift : ℝ := α / (β - 1)
  let σ : ℂ → ℂ := fun w ↦ f w + (aShift : ℂ)
  have hσ_diff : DifferentiableOn ℂ σ upperHalfPlaneSet := hf_diff.add (differentiableOn_const _)
  have hσ_maps : MapsTo σ upperHalfPlaneSet upperHalfPlaneSet := fun w hw ↦ by
    simp only [σ, upperHalfPlaneSet, Set.mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, add_zero]
    exact (hf_maps hw)
  have hσ_semi : ∀ w ∈ upperHalfPlaneSet, σ (h w) = (β : ℂ) * σ w := fun w hw ↦ by
    dsimp only [σ, aShift]
    rw [hf_semi w hw]
    have hne : (β : ℂ) - 1 ≠ 0 := by
      have : β - 1 ≠ 0 := sub_ne_zero.mpr hβ.ne'
      exact_mod_cast this
    push_cast
    field_simp [hne]; ring
  let z₀ : ℍ := ⟨I + (aShift : ℂ), by simp⟩
  have hz₀_norm_pos : 0 < ‖(z₀ : ℂ)‖ := norm_pos_iff.mpr fun h0 ↦ by
    have him := congrArg Complex.im h0; simp [z₀] at him
  have hσ_iter : ∀ (n : ℕ) {w : ℂ}, w ∈ upperHalfPlaneSet → σ (h^[n] w) = ((β ^ n : ℝ) : ℂ) * σ w :=
    fun n ↦ by
    induction n with
    | zero => intro _ _; simp
    | succ n ih =>
      intro w hw
      rw [Function.iterate_succ_apply', hσ_semi _ (hmaps.iterate n hw), ih hw]
      push_cast; rw [pow_succ]; ring
  let q : ℕ → ℍ := fun m ↦
    ⟨((β ^ m : ℝ) : ℂ) * (z₀ : ℂ), by
      rw [Complex.im_ofReal_mul]; exact mul_pos (pow_pos hβ_pos m) z₀.im_pos⟩
  have hσ_orb : ∀ m : ℕ, σ (uhpOrbitPt h hmaps m) = (q m : ℂ) := fun m ↦ by
    rw [uhpOrbitPt_coe, hσ_iter m (by simp)]
    simp [q, σ, z₀, hfI]
  let d0 : ℝ := uhpOrbitStep h hmaps 0
  have hd0_nn : 0 ≤ d0 := by dsimp only [d0]; rw [uhpOrbitStep_def]; exact dist_nonneg
  let Rbig : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2) + (2 * ((k : ℝ) + 1) / Real.log β) * d0 + 1
  have hRbig_pos : ∀ k : ℕ, 0 < Rbig k := fun k ↦ by
    have hlog_pos : 0 ≤ Real.log β := (Real.log_pos hβ).le
    dsimp only [Rbig]; positivity
  choose N_inj hN_inj using fun k : ℕ ↦ hf_inj (Rbig k) (hRbig_pos k)
  choose N_cov hN_cov using fun k : ℕ ↦ hf_cov ((k : ℝ) + 1) (by positivity)
  let N_big : ℕ → ℕ := fun k ↦ max (N_inj k) (N_cov k)
  let C₀ : ℝ := (β * ‖(z₀ : ℂ)‖ + 1) / √(2 * ‖(z₀ : ℂ)‖) + dist UpperHalfPlane.I z₀ + 1
  let raw : ℕ → ℝ := fun k₀ ↦
    β ^ (N_big (Nat.ceil (C₀ * ((k₀ : ℝ) + 1))) + 1) * ‖(z₀ : ℂ)‖ + 1
  have hraw_pos : ∀ k₀ : ℕ, 0 < raw k₀ := fun k₀ ↦ by dsimp only [raw]; positivity
  let a : ℕ → ℝ := Nat.rec (motive := fun _ ↦ ℝ) (raw 0) (fun k prev ↦ max prev (raw (k + 1)))
  have ha_mono : Monotone a := monotone_nat_of_le_succ fun k ↦ le_max_left _ _
  have ha_ge : ∀ k : ℕ, raw k ≤ a k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  let M : ℝ → ℝ := pwlEnv a
  have hM_cont : Continuous M := continuous_pwlEnv a
  have hM_mono : Monotone M := monotone_pwlEnv ha_mono
  have hM_pos : ∀ t : ℝ, 0 < M t := fun t ↦ by
    rcases le_or_gt t 0 with hle | hgt
    · have h0 : M t = a 0 := by
        have hlt : t < ((0 + 1 : ℕ) : ℝ) := by norm_num; linarith
        rw [show M t = pwlEnv a t from rfl, pwlEnv_eq_sum_of_lt a hlt, Finset.sum_range_one]
        have hm : min (1 : ℝ) (t - (0 : ℕ)) ≤ 0 := (min_le_right _ _).trans (by simpa using hle)
        rw [max_eq_left hm, zero_mul, add_zero]
      rw [h0]; exact hraw_pos 0
    · have h0 : M 0 = raw 0 := by simpa [a] using pwlEnv_natCast a 0
      exact (hraw_pos 0).trans_le (h0 ▸ hM_mono hgt.le)
  let B : ℕ → ℕ → Set ℂ := fun m k ↦ uhpBall (q m) ((k : ℝ) + 1)
  let U : ℕ → ℕ → Set ℂ := fun m k ↦ uhpBall (uhpOrbitPt h hmaps m) ((k : ℝ) + 2)
  have hU_sub_big : ∀ m k, U m k ⊆ uhpBall (uhpOrbitPt h hmaps m) (Rbig k) := fun m k z hz ↦ by
    obtain ⟨hz_im, hz_d⟩ := mem_uhpBall_iff.mp hz
    refine mem_uhpBall_iff.mpr ⟨hz_im, hz_d.trans_le ?_⟩
    have hlog_pos : 0 ≤ Real.log β := (Real.log_pos hβ).le
    have hnn : 0 ≤ (2 * ((k : ℝ) + 1) / Real.log β) * d0 := by positivity
    dsimp only [Rbig]; linarith
  refine exists_isFundamentalSet_of_chartFamily (h := h) (σ := σ) (T := fun w ↦ (β : ℂ) * w)
    (W := uhpPolarSector M) hσ_diff hσ_semi
    (isOpen_uhpPolarSector hM_cont) (isConnected_uhpPolarSector hM_cont hM_pos)
    (isSimplyConnected_uhpPolarSector hM_cont hM_pos)
    (fun ζ hζ ↦ by
      obtain ⟨hζ_im, hζ_n⟩ := mem_uhpPolarSector_iff.mp hζ
      refine mem_uhpPolarSector_iff.mpr
        ⟨by rw [Complex.im_ofReal_mul]; exact mul_pos hβ_pos hζ_im, ?_⟩
      rw [Complex.arg_ofReal_mul hβ_pos ζ, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hβ_pos.le]
      have hnorm_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hζ_im
      exact hζ_n.trans (lt_mul_of_one_lt_left hnorm_pos hβ))
    (fun _ _ _ _ heq ↦ mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hβ_pos.ne') heq)
    B U N_big (fun _ _ ↦ isOpen_uhpBall _ _) (fun _ _ ↦ isOpen_uhpBall _ _)
    (fun _ _ ↦ uhpBall_subset_upperHalfPlaneSet _ _)
    (fun m k ↦ mapsTo_uhpBall_h hh hmaps m ((k : ℝ) + 2))
    (fun m k ζ hζ ↦ by
      obtain ⟨hζ_im, hζ_d⟩ := mem_uhpBall_iff.mp hζ
      refine mem_uhpBall_iff.mpr ⟨by rw [Complex.im_ofReal_mul]; exact mul_pos hβ_pos hζ_im, ?_⟩
      have hu1 : 0 < ((β : ℂ) * ((⟨ζ, hζ_im⟩ : ℍ) : ℂ) + ((0 : ℝ) : ℂ)).im := by
        simpa [Complex.im_ofReal_mul] using mul_pos hβ_pos hζ_im
      have hv1 : 0 < ((β : ℂ) * (q m : ℂ) + ((0 : ℝ) : ℂ)).im := by
        simpa [Complex.im_ofReal_mul] using mul_pos hβ_pos (q m).im_pos
      have h1 : (⟨(β : ℂ) * ζ, by rw [Complex.im_ofReal_mul]; exact mul_pos hβ_pos hζ_im⟩ : ℍ) =
          ⟨(β : ℂ) * (⟨ζ, hζ_im⟩ : ℍ) + ((0 : ℝ) : ℂ), hu1⟩ :=
        UpperHalfPlane.ext (by simp)
      have h2 : q (m + 1) = ⟨(β : ℂ) * (q m : ℂ) + ((0 : ℝ) : ℂ), hv1⟩ :=
        UpperHalfPlane.ext (by dsimp only [q]; push_cast; rw [pow_succ]; ring)
      rw [h1, h2, dist_uhp_mul_add 0 hβ_pos ⟨ζ, hζ_im⟩ (q m) hu1 hv1]; exact hζ_d)
    (fun m k hm z₁ hz₁ z₂ hz₂ heq ↦
      (hN_inj k m (le_trans (le_max_left _ _) hm)).mono (hU_sub_big m k) hz₁ hz₂
        (add_right_cancel heq))
    (fun m k hm ζ hζ ↦ by
      obtain ⟨hζ_im, hζ_d⟩ := mem_uhpBall_iff.mp hζ
      have hζ_sub : ζ - (aShift : ℂ) ∈ uhpClosedBall ⟨f (uhpOrbitPt h hmaps m),
          (hf_maps ((uhpOrbitPt h hmaps m).im_pos))⟩
          ((k : ℝ) + 1) := by
        have him' : 0 < (ζ - (aShift : ℂ)).im := by simpa using hζ_im
        refine mem_uhpClosedBall_iff.mpr ⟨him', ?_⟩
        have hfm_im : 0 < (f (uhpOrbitPt h hmaps m)).im :=
          (hf_maps ((uhpOrbitPt h hmaps m).im_pos))
        have hu1 : 0 < (((1 : ℝ) : ℂ) * (ζ - (aShift : ℂ)) + (aShift : ℂ)).im := by
          simpa using him'
        have hv1 : 0 < (((1 : ℝ) : ℂ) * f (uhpOrbitPt h hmaps m) + (aShift : ℂ)).im := by
          simpa using hfm_im
        have hdist := (dist_uhp_mul_add aShift one_pos ⟨ζ - (aShift : ℂ), him'⟩
          ⟨f (uhpOrbitPt h hmaps m), hfm_im⟩ hu1 hv1).symm
        have h1 : (⟨((1 : ℝ) : ℂ) * (ζ - (aShift : ℂ)) + (aShift : ℂ), hu1⟩ : ℍ) =
            ⟨ζ, hζ_im⟩ := UpperHalfPlane.ext (by simp)
        have h2 : (⟨((1 : ℝ) : ℂ) * f (uhpOrbitPt h hmaps m) + (aShift : ℂ), hv1⟩ : ℍ) = q m :=
          UpperHalfPlane.ext (by rw [← hσ_orb m]; dsimp only [σ]; simp)
        rw [h1, h2] at hdist
        exact hdist.le.trans hζ_d.le
      obtain ⟨u, hu, hfu⟩ := hN_cov k m (le_trans (le_max_right _ _) hm) hζ_sub
      refine ⟨u, ?_, by dsimp only [σ]; linear_combination hfu⟩
      simpa [U, add_assoc, (by norm_num : (1 : ℝ) + 1 = 2)] using hu)
    (fun _ _ _ _ hm₁ hm₂ _ hu₁ _ hu₂ hσu₁ hσu₂ heq ↦ posStep_hyperbolic_compat hh hmaps hβ
      (fun m ↦ rfl) (fun k m hm ↦ hN_inj k m (le_trans (le_max_left _ _) hm)) hm₁ hm₂ hu₁ hu₂
      hσu₁ hσu₂ heq)
    (fun _ hζ ↦ posStep_hyperbolic_sector_cov hβ hz₀_norm_pos (fun m ↦ rfl) (fun k₀ ↦ rfl)
      ha_ge (fun k ↦ pwlEnv_natCast a k) hM_mono hζ)
    (fun _ hKc hKsub ↦ posStep_hyperbolic_absorb hh hmaps hβ hσ_diff hσ_maps hσ_iter hσ_orb
      hM_cont N_big hKc hKsub)

private lemma posStep_simplyParabolic_compat {h f : ℂ → ℂ} {α s : ℝ} {z₀ : ℍ} {q : ℕ → ℍ}
    (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
      (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (ha_pos : 0 < |α|⁻¹) (hs_abs : |s| = 1)
    (hq_eq : ∀ m : ℕ, (q m : ℂ) = (z₀ : ℂ) + (((m : ℝ) * s : ℝ) : ℂ))
    (hq_im : ∀ m : ℕ, (q m).im = z₀.im) {N_big : ℕ → ℕ}
    (hN_inj : ∀ k m, N_big k ≤ m →
      InjOn f (uhpBall (uhpOrbitPt h hmaps m)
        (((k : ℝ) + 2) + (z₀.im * Real.exp (2 * ((k : ℝ) + 1))) * uhpOrbitStep h hmaps 0 + 1)))
    {m₁ k₁ m₂ k₂ : ℕ} (hm₁ : N_big k₁ ≤ m₁) (hm₂ : N_big k₂ ≤ m₂) {u₁ u₂ : ℂ}
    (hu₁ : u₁ ∈ uhpBall (uhpOrbitPt h hmaps m₁) ((k₁ : ℝ) + 2))
    (hu₂ : u₂ ∈ uhpBall (uhpOrbitPt h hmaps m₂) ((k₂ : ℝ) + 2))
    (hσu₁ : ((|α|⁻¹ : ℝ) : ℂ) * f u₁ ∈ uhpBall (q m₁) ((k₁ : ℝ) + 1))
    (hσu₂ : ((|α|⁻¹ : ℝ) : ℂ) * f u₂ ∈ uhpBall (q m₂) ((k₂ : ℝ) + 1))
    (heq : ((|α|⁻¹ : ℝ) : ℂ) * f u₁ = ((|α|⁻¹ : ℝ) : ℂ) * f u₂) : u₁ = u₂ := by
  have hcompat_le : ∀ {a₁ b₁ a₂ b₂ : ℕ} {x₁ x₂ : ℂ}, N_big b₂ ≤ a₂ → b₁ ≤ b₂ →
      x₁ ∈ uhpBall (uhpOrbitPt h hmaps a₁) ((b₁ : ℝ) + 2) →
      x₂ ∈ uhpBall (uhpOrbitPt h hmaps a₂) ((b₂ : ℝ) + 2) →
      ((|α|⁻¹ : ℝ) : ℂ) * f x₁ ∈ uhpBall (q a₁) ((b₁ : ℝ) + 1) →
      ((|α|⁻¹ : ℝ) : ℂ) * f x₂ ∈ uhpBall (q a₂) ((b₂ : ℝ) + 1) →
      ((|α|⁻¹ : ℝ) : ℂ) * f x₁ = ((|α|⁻¹ : ℝ) : ℂ) * f x₂ → x₁ = x₂ := by
    intro a₁ b₁ a₂ b₂ x₁ x₂ ha₂ hb hx₁ hx₂ hBx₁ hBx₂ hσeq
    obtain ⟨hσ1_im, hσ1_d⟩ := mem_uhpBall_iff.mp hBx₁
    obtain ⟨hσ2_im, hσ2_d⟩ := mem_uhpBall_iff.mp hBx₂
    have hq_dist : dist (q a₁) (q a₂) < 2 * ((b₂ : ℝ) + 1) := by
      have htri := dist_triangle (q a₁) ⟨((|α|⁻¹ : ℝ) : ℂ) * f x₁, hσ1_im⟩ (q a₂)
      have h1 : dist (q a₁) ⟨((|α|⁻¹ : ℝ) : ℂ) * f x₁, hσ1_im⟩ < (b₁ : ℝ) + 1 := by
        rwa [dist_comm]
      have h2 : dist ⟨((|α|⁻¹ : ℝ) : ℂ) * f x₁, hσ1_im⟩ (q a₂) < (b₂ : ℝ) + 1 := by
        have heqH : (⟨((|α|⁻¹ : ℝ) : ℂ) * f x₁, hσ1_im⟩ : ℍ) =
            ⟨((|α|⁻¹ : ℝ) : ℂ) * f x₂, hσ2_im⟩ :=
          UpperHalfPlane.ext hσeq
        rwa [heqH]
      have hbR : (b₁ : ℝ) ≤ (b₂ : ℝ) := Nat.cast_le.mpr hb
      linarith
    have hdiff_m : |(a₁ : ℝ) - (a₂ : ℝ)| ≤ z₀.im * Real.exp (2 * ((b₂ : ℝ) + 1)) := by
      have hcoe := UpperHalfPlane.dist_coe_le (q a₁) (q a₂)
      have hd_eq : dist (q a₁ : ℂ) (q a₂ : ℂ) = |(a₁ : ℝ) - (a₂ : ℝ)| := by
        rw [hq_eq a₁, hq_eq a₂, Complex.dist_eq, add_sub_add_left_eq_sub, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs, ← sub_mul, abs_mul, hs_abs, mul_one]
      rw [hd_eq, hq_im a₂] at hcoe
      have hexp : Real.exp (dist (q a₁) (q a₂)) - 1 ≤ Real.exp (2 * ((b₂ : ℝ) + 1)) := by
        have h1 := Real.exp_le_exp.mpr hq_dist.le
        linarith
      exact hcoe.trans (mul_le_mul_of_nonneg_left hexp z₀.im_pos.le)
    have hx₁_big : x₁ ∈ uhpBall (uhpOrbitPt h hmaps a₂)
        (((b₂ : ℝ) + 2) + (z₀.im * Real.exp (2 * ((b₂ : ℝ) + 1))) * uhpOrbitStep h hmaps 0 + 1) :=
      mem_uhpBall_orbitPt_of_index_diff_le hh hmaps hx₁ hdiff_m (by
        have hbR : (b₁ : ℝ) ≤ (b₂ : ℝ) := Nat.cast_le.mpr hb
        linarith)
    have hx₂_big : x₂ ∈ uhpBall (uhpOrbitPt h hmaps a₂)
        (((b₂ : ℝ) + 2) +
          (z₀.im * Real.exp (2 * ((b₂ : ℝ) + 1))) * uhpOrbitStep h hmaps 0 + 1) := by
      obtain ⟨him, hd⟩ := mem_uhpBall_iff.mp hx₂
      have hnn : 0 ≤ (z₀.im * Real.exp (2 * ((b₂ : ℝ) + 1))) * uhpOrbitStep h hmaps 0 := by
        have hz0 : 0 ≤ z₀.im := z₀.im_pos.le
        have hd0 : 0 ≤ uhpOrbitStep h hmaps 0 := uhpOrbitStep_def h hmaps 0 ▸ dist_nonneg
        positivity
      exact mem_uhpBall_iff.mpr ⟨him, by linarith⟩
    exact hN_inj b₂ a₂ ha₂ hx₁_big hx₂_big
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ha_pos.ne') hσeq)
  rcases le_total k₁ k₂ with hle | hle
  · exact hcompat_le hm₂ hle hu₁ hu₂ hσu₁ hσu₂ heq
  · exact (hcompat_le hm₁ hle hu₂ hu₁ hσu₂ hσu₁ heq.symm).symm

private lemma posStep_simplyParabolic_graph_cov {s : ℝ} (hs2 : s ^ 2 = 1) (hs_abs : |s| = 1)
    {z₀ : ℍ} {q : ℕ → ℍ} (hq_re : ∀ m : ℕ, (q m).re = (m : ℝ) * s)
    (hq_im : ∀ m : ℕ, (q m).im = z₀.im) {N_big : ℕ → ℕ} {raw a : ℕ → ℝ} {M : ℝ → ℝ}
    (hraw_eq : ∀ k₀ : ℕ,
      raw k₀ = (N_big (Nat.ceil (2 * ((k₀ : ℝ) + 1) + |Real.log z₀.im|)) : ℝ) + 1)
    (ha_ge : ∀ k : ℕ, raw k ≤ a k) (hM_eq : ∀ k : ℕ, M (k : ℝ) = a k) (hM_mono : Monotone M)
    {ζ : ℂ} (hζ : ζ ∈ uhpRightGraph s M) :
    ∃ m k : ℕ, N_big k ≤ m ∧ ζ ∈ uhpBall (q m) ((k : ℝ) + 1) := by
  obtain ⟨hζ_im, hζ_re⟩ := mem_uhpRightGraph_iff.mp hζ
  let t : ℝ := max ζ.im ζ.im⁻¹
  have ht_ge1 : 1 ≤ t := by
    rcases le_total 1 ζ.im with hle | hle
    · exact hle.trans (le_max_left _ _)
    · exact ((one_le_inv₀ hζ_im).mpr hle).trans (le_max_right _ _)
  let k₀ : ℕ := Nat.floor t
  have hk₀_le : (k₀ : ℝ) ≤ t := Nat.floor_le (zero_le_one.trans ht_ge1)
  have hk₀_lt : t < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one t
  let k : ℕ := Nat.ceil (2 * ((k₀ : ℝ) + 1) + |Real.log z₀.im|)
  have hM_ge : ((N_big k + 1 : ℕ) : ℝ) ≤ s * ζ.re := by
    have h1 : raw k₀ ≤ a k₀ := ha_ge k₀
    have h2 : a k₀ = M (k₀ : ℝ) := (hM_eq k₀).symm
    have h3 : M (k₀ : ℝ) ≤ M t := hM_mono hk₀_le
    have h4 : raw k₀ < s * ζ.re := h1.trans_lt (h2 ▸ h3.trans_lt hζ_re)
    rw [hraw_eq k₀] at h4; push_cast; linarith
  let m : ℕ := Nat.floor (s * ζ.re)
  have hm_ge : N_big k ≤ m := by
    have hle : N_big k + 1 ≤ m := Nat.le_floor hM_ge
    omega
  have hm_le : (m : ℝ) ≤ s * ζ.re :=
    Nat.floor_le ((by positivity : (0 : ℝ) ≤ ((N_big k + 1 : ℕ) : ℝ)).trans hM_ge)
  have hm_lt : s * ζ.re < (m : ℝ) + 1 := Nat.lt_floor_add_one (s * ζ.re)
  refine ⟨m, k, hm_ge, mem_uhpBall_iff.mpr ⟨hζ_im, ?_⟩⟩
  let pMid : ℍ := ⟨(((m : ℝ) * s : ℝ) : ℂ) + (ζ.im : ℂ) * I, by simpa using hζ_im⟩
  have hd1 : dist (⟨ζ, hζ_im⟩ : ℍ) pMid ≤ t := by
    have h1 := UpperHalfPlane.dist_le_dist_coe_div_sqrt ⟨ζ, hζ_im⟩ pMid
    have hsqrt : √(ζ.im * pMid.im) = ζ.im := by
      have him : pMid.im = ζ.im := by simp [pMid]
      rw [him, Real.sqrt_mul_self hζ_im.le]
    have hnum : dist (ζ : ℂ) (pMid : ℂ) < 1 := by
      rw [Complex.dist_eq]
      have hsub : ζ - (pMid : ℂ) = ((ζ.re - (m : ℝ) * s : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [pMid]
      rw [hsub, Complex.norm_real, Real.norm_eq_abs]
      have habs : |ζ.re - (m : ℝ) * s| = |s * ζ.re - (m : ℝ)| := by
        calc |ζ.re - (m : ℝ) * s| = |s| * |ζ.re - (m : ℝ) * s| := by rw [hs_abs, one_mul]
          _ = |s * (ζ.re - (m : ℝ) * s)| := (abs_mul _ _).symm
          _ = |s * ζ.re - (m : ℝ)| := by congr 1; linear_combination -(m : ℝ) * hs2
      rw [habs, abs_of_nonneg (by linarith)]
      linarith
    rw [show (⟨ζ, hζ_im⟩ : ℍ).im = ζ.im from rfl, hsqrt] at h1
    exact h1.trans ((div_le_div_of_nonneg_right hnum.le hζ_im.le).trans
      (by rw [one_div]; exact le_max_right _ _))
  have hd2 : dist pMid (q m) ≤ t + |Real.log z₀.im| := by
    have hre : pMid.re = (q m).re := by simp [pMid, hq_re m]
    rw [UpperHalfPlane.dist_of_re_eq hre, Real.dist_eq, hq_im m]
    have hpim : pMid.im = ζ.im := by simp [pMid]
    rw [hpim]
    have hlog_le : |Real.log ζ.im| ≤ t := by
      rcases le_total 1 ζ.im with hle | hle
      · rw [abs_of_nonneg (Real.log_nonneg hle)]
        exact ((Real.log_le_sub_one_of_pos hζ_im).trans (by linarith)).trans (le_max_left _ _)
      · rw [abs_of_nonpos (Real.log_nonpos hζ_im.le hle), ← Real.log_inv]
        exact ((Real.log_le_sub_one_of_pos (inv_pos.mpr hζ_im)).trans
          (by linarith)).trans (le_max_right _ _)
    exact (abs_sub _ _).trans (by linarith)
  have htri := dist_triangle (⟨ζ, hζ_im⟩ : ℍ) pMid (q m)
  have hk_ge : 2 * ((k₀ : ℝ) + 1) + |Real.log z₀.im| ≤ (k : ℝ) := Nat.le_ceil _
  linarith

private lemma posStep_simplyParabolic_absorb {h σ : ℂ → ℂ} {s : ℝ} {q : ℕ → ℍ}
    (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
      (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet) (hs2 : s ^ 2 = 1)
    (hσ_diff : DifferentiableOn ℂ σ upperHalfPlaneSet)
      (hσ_maps : MapsTo σ upperHalfPlaneSet upperHalfPlaneSet)
    (hσ_iter : ∀ (n : ℕ) {w : ℂ}, w ∈ upperHalfPlaneSet → σ (h^[n] w) = σ w + ((n : ℝ) * s : ℝ))
    (hσ_orb : ∀ m : ℕ, σ (uhpOrbitPt h hmaps m) = (q m : ℂ))
    {M : ℝ → ℝ} (hM_cont : Continuous M) (N_big : ℕ → ℕ)
    {K : Set ℂ} (hKc : IsCompact K) (hKsub : K ⊆ upperHalfPlaneSet) :
    ∃ n k : ℕ, N_big k ≤ n ∧
      MapsTo (σ ∘ h^[n]) K (uhpRightGraph s M ∩ uhpBall (q n) ((k : ℝ) + 1)) ∧
      MapsTo (h^[n]) K (uhpBall (uhpOrbitPt h hmaps n) ((k : ℝ) + 2)) := by
  obtain ⟨R_K, -, hK_ball⟩ := exists_uhpClosedBall_I_superset hKc hKsub
  let k : ℕ := Nat.ceil R_K
  have hRK_le_k : R_K ≤ (k : ℝ) := Nat.le_ceil R_K
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨N_big k, k, le_rfl, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
  · let L : Set ℂ := σ '' K
    have hLc : IsCompact L := hKc.image_of_continuousOn (hσ_diff.continuousOn.mono hKsub)
    have hLne : L.Nonempty := hKne.image σ
    have hLsub : L ⊆ upperHalfPlaneSet := (Set.image_mono hKsub).trans hσ_maps.image_subset
    have hM_cont_L : ContinuousOn (fun ζ : ℂ ↦ M (max ζ.im ζ.im⁻¹)) L := by
      have him_ne : ∀ ζ ∈ L, ζ.im ≠ 0 := fun ζ hζ ↦ ((hLsub hζ)).ne'
      exact hM_cont.comp_continuousOn
        (Complex.continuous_im.continuousOn.sup (Complex.continuous_im.continuousOn.inv₀ him_ne))
    obtain ⟨ζ₁, _, hζ₁_max⟩ := hLc.exists_isMaxOn hLne hM_cont_L
    obtain ⟨ζ₀, _, hζ₀_min⟩ := hLc.exists_isMinOn hLne
      (continuous_const.mul Complex.continuous_re).continuousOn
    let C_M : ℝ := M (max ζ₁.im ζ₁.im⁻¹)
    let X_min : ℝ := s * ζ₀.re
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt (C_M - X_min)
    let n : ℕ := max (N_big k) n₀
    refine ⟨n, k, le_max_left _ _, fun w hw ↦ ⟨?_, ?_⟩, fun w hw ↦ ?_⟩
    · have hσn : σ (h^[n] w) = σ w + (((n : ℝ) * s : ℝ) : ℂ) := hσ_iter n (hKsub hw)
      rw [Function.comp_apply, mem_uhpRightGraph_iff, hσn]
      refine ⟨by simpa using (hσ_maps (hKsub hw)), ?_⟩
      simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.add_re, Complex.ofReal_re]
      have h1 : M (max (σ w).im (σ w).im⁻¹) ≤ C_M := hζ₁_max (mem_image_of_mem σ hw)
      have h2 : X_min ≤ s * (σ w).re := hζ₀_min (mem_image_of_mem σ hw)
      have h3 : C_M - X_min < (n : ℝ) :=
        hn₀.trans_le (Nat.cast_le.mpr (le_max_right (N_big k) n₀))
      have hmul : s * ((σ w).re + (n : ℝ) * s) = s * (σ w).re + (n : ℝ) := by
        linear_combination (n : ℝ) * hs2
      rw [hmul]; linarith
    · exact posStep_sigma_iterate_mem_uhpBall hh hmaps hσ_diff hσ_maps hσ_orb hRK_le_k (hK_ball hw)
    · exact posStep_iterate_mem_uhpBall hh hmaps hRK_le_k (hK_ball hw)

private lemma exists_isFundamentalSet_uhp_simplyParabolic {h f : ℂ → ℂ} {α : ℝ}
    (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
      (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (hα : α ≠ 0) (hf_diff : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hf_maps : MapsTo f upperHalfPlaneSet upperHalfPlaneSet) (hfI : f I = I)
    (hf_semi : ∀ w ∈ upperHalfPlaneSet, f (h w) = f w + (α : ℂ))
    (hf_inj : ∀ R : ℝ, 0 < R → ∃ N : ℕ, ∀ m ≥ N, InjOn f (uhpBall (uhpOrbitPt h hmaps m) R))
    (hf_cov : ∀ R : ℝ, 0 < R → ∃ N : ℕ, ∀ m ≥ N,
      uhpClosedBall ⟨f (uhpOrbitPt h hmaps m),
        (hf_maps ((uhpOrbitPt h hmaps m).im_pos))⟩ R ⊆
        f '' uhpBall (uhpOrbitPt h hmaps m) (R + 1)) :
    ∃ V : Set ℂ, IsFundamentalSet h upperHalfPlaneSet V := by
  have ha_pos : 0 < |α|⁻¹ := inv_pos.mpr (abs_pos.mpr hα)
  let s : ℝ := if 0 < α then 1 else -1
  have hs : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hs2 : s ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hs_abs : |s| = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hsu : |α|⁻¹ * α = s := by
    dsimp [s]
    split_ifs with hp
    · rw [abs_of_pos hp, inv_mul_cancel₀ hp.ne']
    · have hn : α < 0 := lt_of_le_of_ne (not_lt.mp hp) hα
      rw [abs_of_neg hn, inv_neg, neg_mul, inv_mul_cancel₀ hn.ne]
  let σ : ℂ → ℂ := fun w ↦ ((|α|⁻¹ : ℝ) : ℂ) * f w
  have hσ_diff : DifferentiableOn ℂ σ upperHalfPlaneSet := (differentiableOn_const _).mul hf_diff
  have hσ_maps : MapsTo σ upperHalfPlaneSet upperHalfPlaneSet := fun w hw ↦ by
    simp only [σ, upperHalfPlaneSet, Set.mem_ofPred_eq, Complex.im_ofReal_mul]
    exact mul_pos ha_pos ((hf_maps hw))
  have hσ_semi : ∀ w ∈ upperHalfPlaneSet, σ (h w) = σ w + (s : ℂ) := fun w hw ↦ by
    dsimp only [σ]
    rw [hf_semi w hw, mul_add, ← Complex.ofReal_mul, hsu]
  let z₀ : ℍ := ⟨((|α|⁻¹ : ℝ) : ℂ) * I, by
    rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]; exact ha_pos⟩
  have hσ_iter : ∀ (n : ℕ) {w : ℂ}, w ∈ upperHalfPlaneSet → σ (h^[n] w) = σ w + ((n : ℝ) * s : ℝ) :=
    fun n ↦ by
    induction n with
    | zero => intro _ _; simp
    | succ n ih =>
      intro w hw
      rw [Function.iterate_succ_apply', hσ_semi _ (hmaps.iterate n hw), ih hw]
      push_cast; ring
  let q : ℕ → ℍ := fun m ↦ ⟨(z₀ : ℂ) + (((m : ℝ) * s : ℝ) : ℂ), by
    simpa [Complex.add_im, Complex.ofReal_im] using z₀.im_pos⟩
  have hσ_orb : ∀ m : ℕ, σ (uhpOrbitPt h hmaps m) = (q m : ℂ) := fun m ↦ by
    rw [uhpOrbitPt_coe, hσ_iter m (by simp)]
    simp [q, σ, z₀, hfI]
  let d0 : ℝ := uhpOrbitStep h hmaps 0
  have hd0_nn : 0 ≤ d0 := by dsimp only [d0]; rw [uhpOrbitStep_def]; exact dist_nonneg
  let Rbig : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2) + (z₀.im * Real.exp (2 * ((k : ℝ) + 1))) * d0 + 1
  have hRbig_pos : ∀ k : ℕ, 0 < Rbig k := fun k ↦ by
    have : 0 ≤ z₀.im := z₀.im_pos.le
    dsimp only [Rbig]; positivity
  choose N_inj hN_inj using fun k : ℕ ↦ hf_inj (Rbig k) (hRbig_pos k)
  choose N_cov hN_cov using fun k : ℕ ↦ hf_cov ((k : ℝ) + 1) (by positivity)
  let N_big : ℕ → ℕ := fun k ↦ max (N_inj k) (N_cov k)
  let raw : ℕ → ℝ := fun k₀ ↦
    (N_big (Nat.ceil (2 * ((k₀ : ℝ) + 1) + |Real.log z₀.im|)) : ℝ) + 1
  let a : ℕ → ℝ := Nat.rec (motive := fun _ ↦ ℝ) (raw 0) (fun k prev ↦ max prev (raw (k + 1)))
  have ha_mono : Monotone a := monotone_nat_of_le_succ fun k ↦ le_max_left _ _
  have ha_ge : ∀ k : ℕ, raw k ≤ a k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  let M : ℝ → ℝ := pwlEnv a
  have hM_cont : Continuous M := continuous_pwlEnv a
  have hM_mono : Monotone M := monotone_pwlEnv ha_mono
  let B : ℕ → ℕ → Set ℂ := fun m k ↦ uhpBall (q m) ((k : ℝ) + 1)
  let U : ℕ → ℕ → Set ℂ := fun m k ↦ uhpBall (uhpOrbitPt h hmaps m) ((k : ℝ) + 2)
  have hU_sub_big : ∀ m k, U m k ⊆ uhpBall (uhpOrbitPt h hmaps m) (Rbig k) := fun m k z hz ↦ by
    obtain ⟨hz_im, hz_d⟩ := mem_uhpBall_iff.mp hz
    refine mem_uhpBall_iff.mpr ⟨hz_im, hz_d.trans_le ?_⟩
    have hnn : 0 ≤ (z₀.im * Real.exp (2 * ((k : ℝ) + 1))) * d0 := by
      have := z₀.im_pos.le; positivity
    dsimp only [Rbig]; linarith
  refine exists_isFundamentalSet_of_chartFamily (h := h) (σ := σ) (T := fun w ↦ w + (s : ℂ))
    (W := uhpRightGraph s M) hσ_diff hσ_semi
    (isOpen_uhpRightGraph hM_cont) (isConnected_uhpRightGraph hs hM_cont)
    (isSimplyConnected_uhpRightGraph hs hM_cont)
    (fun ζ hζ ↦ by
      obtain ⟨hζ_im, hζ_re⟩ := mem_uhpRightGraph_iff.mp hζ
      refine mem_uhpRightGraph_iff.mpr ⟨by simpa using hζ_im, ?_⟩
      simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.add_re, Complex.ofReal_re]
      rw [mul_add, ← sq, hs2]; linarith)
    (fun _ _ _ _ heq ↦ add_right_cancel heq)
    B U N_big (fun _ _ ↦ isOpen_uhpBall _ _) (fun _ _ ↦ isOpen_uhpBall _ _)
    (fun _ _ ↦ uhpBall_subset_upperHalfPlaneSet _ _)
    (fun m k ↦ mapsTo_uhpBall_h hh hmaps m ((k : ℝ) + 2))
    (fun m k ζ hζ ↦ by
      obtain ⟨hζ_im, hζ_d⟩ := mem_uhpBall_iff.mp hζ
      refine mem_uhpBall_iff.mpr ⟨by simpa using hζ_im, ?_⟩
      have hu1 : 0 < (((1 : ℝ) : ℂ) * (⟨ζ, hζ_im⟩ : ℍ) + (s : ℂ)).im := by simpa using hζ_im
      have hv1 : 0 < (((1 : ℝ) : ℂ) * (q m : ℂ) + (s : ℂ)).im := by simpa using (q m).im_pos
      have h1 : (⟨ζ + (s : ℂ), by simpa using hζ_im⟩ : ℍ) =
          ⟨((1 : ℝ) : ℂ) * (⟨ζ, hζ_im⟩ : ℍ) + (s : ℂ), hu1⟩ :=
        UpperHalfPlane.ext (by simp)
      have h2 : q (m + 1) = ⟨((1 : ℝ) : ℂ) * (q m : ℂ) + (s : ℂ), hv1⟩ :=
        UpperHalfPlane.ext (by dsimp only [q]; push_cast; ring)
      rw [h1, h2, dist_uhp_mul_add s one_pos ⟨ζ, hζ_im⟩ (q m) hu1 hv1]; exact hζ_d)
    (fun m k hm z₁ hz₁ z₂ hz₂ heq ↦
      (hN_inj k m (le_trans (le_max_left _ _) hm)).mono (hU_sub_big m k) hz₁ hz₂
        (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ha_pos.ne') heq))
    (fun m k hm ζ hζ ↦ by
      obtain ⟨hζ_im, hζ_d⟩ := mem_uhpBall_iff.mp hζ
      have hζ_sub : ((|α| : ℝ) : ℂ) * ζ ∈ uhpClosedBall ⟨f (uhpOrbitPt h hmaps m),
          (hf_maps ((uhpOrbitPt h hmaps m).im_pos))⟩
          ((k : ℝ) + 1) := by
        have him' : 0 < (((|α| : ℝ) : ℂ) * ζ).im := by
          rw [Complex.im_ofReal_mul]; exact mul_pos (abs_pos.mpr hα) hζ_im
        refine mem_uhpClosedBall_iff.mpr ⟨him', ?_⟩
        have hu1 : 0 < (((|α|⁻¹ : ℝ) : ℂ) * (((|α| : ℝ) : ℂ) * ζ) + ((0 : ℝ) : ℂ)).im := by
          rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
          exact mul_pos ha_pos him'
        have hv1 : 0 < (((|α|⁻¹ : ℝ) : ℂ) * f (uhpOrbitPt h hmaps m) + ((0 : ℝ) : ℂ)).im := by
          rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
          exact mul_pos ha_pos ((hf_maps (            (uhpOrbitPt h hmaps m).im_pos)))
        have hdist := (dist_uhp_mul_add 0 ha_pos ⟨((|α| : ℝ) : ℂ) * ζ, him'⟩
          ⟨f (uhpOrbitPt h hmaps m),
            (hf_maps ((uhpOrbitPt h hmaps m).im_pos))⟩
          hu1 hv1).symm
        have h1 : (⟨((|α|⁻¹ : ℝ) : ℂ) * (((|α| : ℝ) : ℂ) * ζ) + ((0 : ℝ) : ℂ), hu1⟩ : ℍ) =
            ⟨ζ, hζ_im⟩ :=
          UpperHalfPlane.ext (by
            change ((|α|⁻¹ : ℝ) : ℂ) * (((|α| : ℝ) : ℂ) * ζ) + ((0 : ℝ) : ℂ) = ζ
            rw [Complex.ofReal_zero, add_zero, ← mul_assoc, ← Complex.ofReal_mul,
              inv_mul_cancel₀ (abs_pos.mpr hα).ne', Complex.ofReal_one, one_mul])
        have h2 : (⟨((|α|⁻¹ : ℝ) : ℂ) * f (uhpOrbitPt h hmaps m) + ((0 : ℝ) : ℂ), hv1⟩ : ℍ) =
            q m :=
          UpperHalfPlane.ext (by rw [← hσ_orb m]; dsimp only [σ]; simp)
        rw [h1, h2] at hdist
        exact hdist.le.trans hζ_d.le
      obtain ⟨u, hu, hfu⟩ := hN_cov k m (le_trans (le_max_right _ _) hm) hζ_sub
      refine ⟨u, ?_, ?_⟩
      · simpa [U, add_assoc, (by norm_num : (1 : ℝ) + 1 = 2)] using hu
      · dsimp only [σ]
        rw [hfu, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (abs_pos.mpr hα).ne',
          Complex.ofReal_one, one_mul])
    (fun _ _ _ _ hm₁ hm₂ _ hu₁ _ hu₂ hσu₁ hσu₂ heq ↦ posStep_simplyParabolic_compat hh hmaps
      ha_pos hs_abs (fun m ↦ rfl) (fun m ↦ by simp [q])
      (fun k m hm ↦ hN_inj k m (le_trans (le_max_left _ _) hm)) hm₁ hm₂ hu₁ hu₂ hσu₁ hσu₂ heq)
    (fun _ hζ ↦ posStep_simplyParabolic_graph_cov hs2 hs_abs (fun m ↦ by simp [q, z₀])
      (fun m ↦ by simp [q]) (fun k₀ ↦ rfl) ha_ge (fun k ↦ pwlEnv_natCast a k) hM_mono hζ)
    (fun _ hKc hKsub ↦ posStep_simplyParabolic_absorb hh hmaps hs2 hσ_diff hσ_maps hσ_iter hσ_orb
      hM_cont N_big hKc hKsub)

/-- **Positive hyperbolic-step fundamental set**: every holomorphic self-map `h` of
`UpperHalfPlane.upperHalfPlaneSet`
whose iterates escape to `cobounded ℂ` with `0 < uhpOrbitInfStep h hmaps` admits a fundamental
set in `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem exists_isFundamentalSet_uhp_of_infStep_pos {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h upperHalfPlaneSet)
      (hmaps : MapsTo h upperHalfPlaneSet upperHalfPlaneSet)
    (hinf : ∀ w ∈ upperHalfPlaneSet, Tendsto (fun n : ℕ ↦ h^[n] w) atTop (cobounded ℂ))
    (hc_pos : 0 < uhpOrbitInfStep h hmaps) :
    ∃ V : Set ℂ, IsFundamentalSet h upperHalfPlaneSet V := by
  obtain ⟨f, β, α, hβ_ge, hα_ne, hf_diff, hf_maps, hfI, hf_semi, hf_inj, hf_cov⟩ :=
    exists_posStep_intertwiner_and_covering hh hmaps hinf hc_pos
  rcases eq_or_lt_of_le hβ_ge with hβ1 | hβ_gt
  · subst hβ1
    have hf_semi' : ∀ w ∈ upperHalfPlaneSet, f (h w) = f w + (α : ℂ) := fun w hw ↦ by
      simpa using hf_semi w hw
    exact exists_isFundamentalSet_uhp_simplyParabolic hh hmaps (hα_ne rfl) hf_diff hf_maps hfI
      hf_semi' hf_inj hf_cov
  · exact exists_isFundamentalSet_uhp_hyperbolic hh hmaps hβ_gt hf_diff hf_maps hfI
      hf_semi hf_inj hf_cov

end Complex
