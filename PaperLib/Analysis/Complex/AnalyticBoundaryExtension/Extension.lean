/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.AnalyticBoundaryExtension.JordanCurve
public import PaperLib.Analysis.Complex.SchwarzFunction
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Complex.Conformal.Biholomorph
import TauCeti.Analysis.Complex.Conformal.Caratheodory
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Jordan.Approach
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Complex.Conformal.UpperHalfPlane.AnalyticArc
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Conformal Extension Across Regular Analytic Boundaries

Establishes conformal extension of Riemann mappings across regular analytic boundaries onto enlarged
discs, holomorphic inverse extensions onto open supersets of `closure U`, and concrete positive and
negative domain witnesses.

## Main declarations

* `Complex.exists_conformal_extension_ball_of_isRegularAnalyticCurve`,
  `Complex.exists_conformal_extension_inv_ball_of_isRegularAnalyticCurve`: any Riemann map onto a
  bounded simply connected domain with regular analytic boundary extends conformally to an enlarged
  disc `Metric.ball 0 (1 + ρ₀)` with a holomorphic inverse on an open superset of `closure U`.
* Benchmark witnesses: `Complex.isRegularAnalyticCurve_frontier_ball`,
  `Complex.conformal_extension_ball_witness`, `Complex.quadraticPerturbedDisc_isSimplyConnected`,
  `Complex.isRegularAnalyticCurve_frontier_quadraticPerturbedDisc`,
  `Complex.quadraticPerturbedDisc_ne_ball`,
  `Complex.conformal_extension_quadraticPerturbedDisc_witness`,
  `Complex.not_isRegularAnalyticCurve_frontier_unitSquare`,
  `Complex.not_exists_conformal_extension_cuspDomain`,
  `Complex.not_isRegularAnalyticCurve_frontier_cuspDomain`.

## References

* Adi Glücksam, Leticia Pardo-Simón, *Simply Connected Wandering Domains of Small Order Entire
  Functions*, arXiv:2511.23343 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Complex

open Filter Metric Set Topology
open scoped ComplexConjugate

section ConformalExtension

private lemma norm_radialUnit_sub_le {z ζ : ℂ} (hz : 1 ≤ ‖z‖) (hζ : ‖ζ‖ = 1) :
    ‖((‖z‖⁻¹ : ℝ) • z) - ζ‖ ≤ ‖z - ζ‖ := by
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz
  let u : ℂ := (‖z‖⁻¹ : ℝ) • z
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz_pos), inv_mul_cancel₀ hz_pos.ne']
  have hz_eq : z = (‖z‖ : ℂ) * u := by
    dsimp only [u]; rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hz_pos.ne', Complex.ofReal_one, one_mul]
  let c : ℝ := (u * conj ζ).re
  have hc_le : c ≤ 1 := calc c ≤ ‖u * conj ζ‖ := Complex.re_le_norm _
    _ = ‖u‖ * ‖conj ζ‖ := norm_mul _ _
    _ = 1 := by rw [hu_norm, Complex.norm_conj, hζ, mul_one]
  have hzu_norm : ‖(‖z‖ : ℂ) * u‖ = ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hz_pos.le, hu_norm, mul_one]
  have hsq_u : ‖u - ζ‖ ^ 2 = 2 - 2 * c := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, hu_norm, hζ]; simp [c, mul_comm]; ring
  have hsq_z : ‖z - ζ‖ ^ 2 = ‖z‖ ^ 2 + 1 - 2 * ‖z‖ * c := by
    rw [hz_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, hzu_norm, hζ, show ((‖z‖ : ℂ) * u * conj ζ).re = ‖z‖ * c by
      rw [mul_assoc, Complex.re_ofReal_mul]]; ring
  have hnonneg : 0 ≤ ‖z - ζ‖ ^ 2 - ‖u - ζ‖ ^ 2 := by
    rw [show ‖z - ζ‖ ^ 2 - ‖u - ζ‖ ^ 2 = (‖z‖ - 1) ^ 2 + 2 * (‖z‖ - 1) * (1 - c) by
      rw [hsq_z, hsq_u]; ring]
    exact add_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hz)) (sub_nonneg.mpr hc_le))
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_nonneg.mp hnonneg)

/-- Any Riemann map `φ` onto a bounded simply connected domain `U ⊆ ℂ` whose frontier is a regular
analytic curve extends holomorphically, injectively, and with nonvanishing derivative to an
enlarged open disc `Metric.ball (0 : ℂ) (1 + ρ₀)`. -/
theorem exists_conformal_extension_ball_of_isRegularAnalyticCurve {U : Set ℂ}
    (hUo : IsOpen U) (hUc : IsConnected U) (hUb : Bornology.IsBounded U)
    (hUsc : IsSimplyConnected U) (hUΓ : IsRegularAnalyticCurve (frontier U))
    {φ : ℂ → ℂ} (hφd : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφbij : BijOn φ (ball (0 : ℂ) 1) U) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ Φ : ℂ → ℂ,
      DifferentiableOn ℂ Φ (ball (0 : ℂ) (1 + ρ₀)) ∧
      InjOn Φ (ball (0 : ℂ) (1 + ρ₀)) ∧
      EqOn Φ φ (ball (0 : ℂ) 1) ∧
      ∀ z ∈ ball (0 : ℂ) (1 + ρ₀), deriv Φ z ≠ 0 := by
  classical
  have hJ := isJordanDomain_of_isSimplyConnected_of_isRegularAnalyticCurve_frontier
    hUo hUc hUb hUsc hUΓ
  have hφ_img : φ '' ball (0 : ℂ) 1 = U := hφbij.image_eq
  have : LocallyConnectedSpace (frontier (φ '' ball (0 : ℂ) 1)) := by
    rw [hφ_img]; exact hJ.isJordanCurve_frontier.locallyConnectedSpace
  obtain ⟨φ_ext, hφ_ext_cont, hφ_ext_eq⟩ :=
    TauCeti.exists_continuousOn_closedBall_eqOn_of_locallyConnectedSpace_frontier
      hφd hφbij.injOn (hφ_img ▸ hUb)
  have hφ_ext_inj : InjOn φ_ext (closedBall (0 : ℂ) 1) :=
    TauCeti.injOn_closedBall_of_isJordanCurve_frontier hφd hφbij.injOn (hφ_img ▸ hUb)
      (hφ_img ▸ hJ.isJordanCurve_frontier) hφ_ext_cont hφ_ext_eq
  have hφ_ext_diff : DifferentiableOn ℂ φ_ext (ball (0 : ℂ) 1) := hφd.congr fun z hz ↦ hφ_ext_eq hz
  have hφ_ext_img : φ_ext '' ball (0 : ℂ) 1 = U := hφ_img ▸ image_congr fun z hz ↦ hφ_ext_eq hz
  have hφ_ext_fr : φ_ext '' sphere (0 : ℂ) 1 = frontier U := by
    rw [← frontier_ball (0 : ℂ) one_ne_zero, ← hφ_img]
    exact TauCeti.image_frontier_eq_frontier_image isOpen_ball isBounded_ball hφd hφbij.injOn
      (by rwa [closure_ball (0 : ℂ) one_ne_zero]) hφ_ext_eq
  have hex_loc : ∀ ζ ∈ sphere (0 : ℂ) 1, ∃ r > 0, ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F (ball ζ r) ∧ InjOn F (ball ζ r) ∧
      EqOn F φ (ball ζ r ∩ ball (0 : ℂ) 1) ∧ ∀ z ∈ ball ζ r, deriv F z ≠ 0 := by
    intro ζ hζ
    have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
    have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp (by rw [hζ_norm]; exact zero_lt_one)
    let η : ℂ := -ζ; have hη_norm : ‖η‖ = 1 := by simp [η, hζ_norm]
    have hη_ne : η ≠ 0 := norm_pos_iff.mp (by rw [hη_norm]; exact zero_lt_one)
    let c : ℂ → ℂ := fun z ↦ η * ((z - I) / (z + I))
    let c_inv : ℂ → ℂ := fun w ↦ I * (1 + η⁻¹ * w) / (1 - η⁻¹ * w)
    have hc_inv_maps_ball : MapsTo c_inv (ball (0 : ℂ) 1) UpperHalfPlane.upperHalfPlaneSet :=
      fun w hw ↦ TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo (by
        rw [mem_ball_zero_iff, norm_mul, norm_inv, hη_norm, inv_one, one_mul]
        exact mem_ball_zero_iff.mp hw)
    have hc_maps_uhp : MapsTo c UpperHalfPlane.upperHalfPlaneSet (ball (0 : ℂ) 1) := fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_mul, hη_norm, one_mul]
      exact mem_ball_zero_iff.mp (TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hz)
    have hc_maps_cl : MapsTo c {z : ℂ | 0 ≤ z.im} (closedBall (0 : ℂ) 1 \ {η}) := fun z hz ↦ by
      have h1 := TauCeti.bijOn_sub_I_div_add_I_im_nonneg.mapsTo hz
      refine ⟨by rw [mem_closedBall_zero_iff, norm_mul, hη_norm, one_mul]
                 exact mem_closedBall_zero_iff.mp h1.1,
        fun heq ↦ h1.2 (mul_left_cancel₀ hη_ne (by simpa [c] using heq))⟩
    have hc_diff : DifferentiableOn ℂ c UpperHalfPlane.upperHalfPlaneSet :=
      (differentiableOn_const η).mul (TauCeti.differentiableOn_sub_I_div_add_I.mono fun z hz ↦
        TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hz))
    have hc_cont : ContinuousOn c {z : ℂ | 0 ≤ z.im} :=
      continuousOn_const.mul TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.continuousOn
    have hc_inj : InjOn c {z : ℂ | 0 ≤ z.im} := fun z₁ hz₁ z₂ hz₂ h ↦
      TauCeti.injOn_sub_I_div_add_I (TauCeti.add_I_ne_zero_of_im_nonneg hz₁)
        (TauCeti.add_I_ne_zero_of_im_nonneg hz₂) (mul_left_cancel₀ hη_ne h)
    have hc_img : c '' UpperHalfPlane.upperHalfPlaneSet = ball (0 : ℂ) 1 := by
      refine Subset.antisymm hc_maps_uhp.image_subset fun w hw ↦ ?_
      have hw' : η⁻¹ * w ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, norm_inv, hη_norm, inv_one, one_mul]
        exact mem_ball_zero_iff.mp hw
      obtain ⟨z, hz, hcz⟩ := TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.surjOn hw'
      dsimp only at hcz
      exact ⟨z, hz, by dsimp only [c]; rw [hcz, ← mul_assoc, mul_inv_cancel₀ hη_ne, one_mul]⟩
    let f : ℂ → ℂ := φ_ext ∘ c
    have hc0 : c ((0 : ℝ) : ℂ) = ζ := by
      simp only [c, Complex.ofReal_zero, zero_sub, zero_add, neg_div, div_self I_ne_zero, η]; ring
    have hf0_fr : f ((0 : ℝ) : ℂ) ∈ frontier U := by
      rw [show f ((0 : ℝ) : ℂ) = φ_ext (c ((0 : ℝ) : ℂ)) from rfl, hc0, ← hφ_ext_fr]
      exact mem_image_of_mem _ hζ
    obtain ⟨d, hd_src, hd_diff, hd_symm, hdU⟩ :=
      exists_analyticChart_of_isSimplyConnected_of_isRegularAnalyticCurve_frontier
        hUo hUc hUb hUsc hUΓ hf0_fr
    obtain ⟨ru, hru, G, hGd, hGinj, hGeq, _, _⟩ :=
      TauCeti.exists_differentiableOn_injOn_eqOn_ball_of_analyticArc d hd_diff hd_symm hdU
        (hφ_ext_diff.comp hc_diff hc_maps_uhp)
        (hφ_ext_cont.comp hc_cont fun z hz ↦ (hc_maps_cl hz).1)
        (hφ_ext_inj.comp hc_inj fun z hz ↦ (hc_maps_cl hz).1)
        (by rw [image_comp, hc_img, hφ_ext_img]) hd_src
    have hc_inv_ne : ∀ w ∈ ball ζ 1, 1 - η⁻¹ * w ≠ 0 := fun w hw heq ↦ by
      have hwη : w = η := by
        calc w = η * (η⁻¹ * w) := by rw [← mul_assoc, mul_inv_cancel₀ hη_ne, one_mul]
          _ = η := by rw [(sub_eq_zero.mp heq).symm, mul_one]
      have hdist : ‖ζ - η‖ = 2 := by
        simp only [η, sub_neg_eq_add, ← two_mul, norm_mul, Complex.norm_ofNat, hζ_norm, mul_one]
      rw [mem_ball, dist_eq_norm, hwη, norm_sub_rev] at hw; linarith
    have hc_inv_diff : DifferentiableOn ℂ c_inv (ball ζ 1) :=
      ((differentiableOn_const I).mul ((differentiableOn_const 1).add
        ((differentiableOn_const _).mul differentiableOn_id))).div
        ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id))
        hc_inv_ne
    have hc_inv_right : ∀ w ∈ ball ζ 1, c (c_inv w) = w := fun w hw ↦ by
      have hden := hc_inv_ne w hw
      have hwη : η - w ≠ 0 := fun h ↦ hden <| by
        rw [sub_eq_zero]; rw [(sub_eq_zero.mp h).symm, inv_mul_cancel₀ hη_ne]
      dsimp only [c, c_inv]
      have hsub1 : I * (1 + η⁻¹ * w) / (1 - η⁻¹ * w) - I =
          2 * I * (η⁻¹ * w) / (1 - η⁻¹ * w) := by field_simp [hden]; ring
      have hadd1 : I * (1 + η⁻¹ * w) / (1 - η⁻¹ * w) + I = 2 * I / (1 - η⁻¹ * w) := by
        field_simp [hden]; ring
      rw [hsub1, hadd1]; field_simp [hden, hwη, I_ne_zero, hη_ne]
    have hc_inv_inj : InjOn c_inv (ball ζ 1) := fun w₁ hw₁ w₂ hw₂ heq ↦ by
      have h1 := hc_inv_right w₁ hw₁; rw [heq] at h1; exact h1.symm.trans (hc_inv_right w₂ hw₂)
    have hc_inv_ζ : c_inv ζ = 0 := by
      dsimp only [c_inv, η]; rw [inv_neg, neg_mul, inv_mul_cancel₀ hζ_ne]; ring
    obtain ⟨r₁, hr₁, hr₁_maps⟩ := Metric.continuousAt_iff.mp
      (hc_inv_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).continuousAt
      ru hru
    let r : ℝ := min r₁ 1; have hr : 0 < r := lt_min hr₁ zero_lt_one
    have hr_sub : ball ζ r ⊆ ball ζ 1 := ball_subset_ball (min_le_right _ _)
    have hr_maps : MapsTo c_inv (ball ζ r) (ball (0 : ℂ) ru) := fun w hw ↦ by
      rw [mem_ball_zero_iff, ← dist_zero_right, ← hc_inv_ζ]
      exact hr₁_maps ((mem_ball.mp hw).trans_le (min_le_left _ _))
    let F : ℂ → ℂ := G ∘ c_inv
    have hFd : DifferentiableOn ℂ F (ball ζ r) := hGd.comp (hc_inv_diff.mono hr_sub) hr_maps
    have hFinj : InjOn F (ball ζ r) := hGinj.comp (hc_inv_inj.mono hr_sub) hr_maps
    refine ⟨r, hr, F, hFd, hFinj, fun w ⟨hw_r, hw_ball⟩ ↦ ?_,
      fun z hz ↦ TauCeti.deriv_ne_zero_of_injOn hFd isOpen_ball hFinj hz⟩
    have hG_w := hGeq ⟨hr_maps hw_r, le_of_lt (mem_ofPred_eq.mp (hc_inv_maps_ball hw_ball))⟩
    dsimp only [F, Function.comp_apply, f] at hG_w ⊢
    rw [hG_w, hc_inv_right w (hr_sub hw_r), hφ_ext_eq hw_ball]
  choose r_loc hr_loc F_loc hF_diff hF_inj hF_eq hF_deriv using hex_loc
  let rad : ℂ → ℝ := fun ζ ↦ if hζ : ζ ∈ sphere (0 : ℂ) 1 then r_loc ζ hζ else 1
  let Floc : ℂ → ℂ → ℂ := fun ζ ↦ if hζ : ζ ∈ sphere (0 : ℂ) 1 then F_loc ζ hζ else id
  have hrad_pos : ∀ ζ, ζ ∈ sphere (0 : ℂ) 1 → 0 < rad ζ := fun ζ hζ ↦ by
    dsimp only [rad]; split_ifs; exact hr_loc ζ hζ
  have hFloc_diff : ∀ ζ, ζ ∈ sphere (0 : ℂ) 1 →
      DifferentiableOn ℂ (Floc ζ) (ball ζ (rad ζ)) := fun ζ hζ ↦ by
    dsimp only [Floc, rad]; split_ifs; exact hF_diff ζ hζ
  have hFloc_eq : ∀ ζ, ζ ∈ sphere (0 : ℂ) 1 →
      EqOn (Floc ζ) φ (ball ζ (rad ζ) ∩ ball (0 : ℂ) 1) := fun ζ hζ ↦ by
    dsimp only [Floc, rad]; split_ifs; exact hF_eq ζ hζ
  have hFloc_deriv : ∀ ζ, ζ ∈ sphere (0 : ℂ) 1 →
      ∀ z ∈ ball ζ (rad ζ), deriv (Floc ζ) z ≠ 0 := fun ζ hζ ↦ by
    dsimp only [Floc, rad]; split_ifs; exact hF_deriv ζ hζ
  obtain ⟨S, hS_sub, _, hS_cov⟩ := (isCompact_sphere (0 : ℂ) 1).elim_finite_subcover_image
    (b := sphere (0 : ℂ) 1) (c := fun ζ ↦ ball ζ (rad ζ)) (fun _ _ ↦ isOpen_ball)
    (fun ζ hζ ↦ mem_iUnion₂.mpr ⟨ζ, hζ, mem_ball_self (hrad_pos ζ hζ)⟩)
  have hoverlap : ∀ ζ₁ ∈ S, ∀ ζ₂ ∈ S,
      EqOn (Floc ζ₁) (Floc ζ₂) (ball ζ₁ (rad ζ₁) ∩ ball ζ₂ (rad ζ₂)) := by
    intro ζ₁ hζ₁ ζ₂ hζ₂ z hz
    let B := ball ζ₁ (rad ζ₁) ∩ ball ζ₂ (rad ζ₂)
    have hB_open : IsOpen B := isOpen_ball.inter isOpen_ball
    obtain ⟨w, hwB, hw_ball⟩ : (B ∩ ball (0 : ℂ) 1).Nonempty := by
      by_cases hz1 : ‖z‖ < 1
      · exact ⟨z, hz, mem_ball_zero_iff.mpr hz1⟩
      · push Not at hz1; let u : ℂ := (‖z‖⁻¹ : ℝ) • z
        have hu_norm : ‖u‖ = 1 := by
          have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz1
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz_pos),
            inv_mul_cancel₀ hz_pos.ne']
        have hu1 := (norm_radialUnit_sub_le hz1 (mem_sphere_zero_iff_norm.mp (hS_sub hζ₁))).trans_lt
          (dist_eq_norm z ζ₁ ▸ mem_ball.mp hz.1)
        have hu2 := (norm_radialUnit_sub_le hz1 (mem_sphere_zero_iff_norm.mp (hS_sub hζ₂))).trans_lt
          (dist_eq_norm z ζ₂ ▸ mem_ball.mp hz.2)
        let d : ℝ := min (rad ζ₁ - ‖u - ζ₁‖) (rad ζ₂ - ‖u - ζ₂‖)
        have hd : 0 < d := lt_min (sub_pos.mpr hu1) (sub_pos.mpr hu2)
        let t : ℝ := max (1 / 2) (1 - d / 2)
        have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
        have ht_lt1 : t < 1 := max_lt (by norm_num) (by linarith)
        have htu_sub : ∀ ζ : ℂ, ‖t • u - ζ‖ ≤ (1 - t) + ‖u - ζ‖ := fun ζ ↦ calc
          ‖t • u - ζ‖ = ‖(t • u - u) + (u - ζ)‖ := by ring_nf
          _ ≤ ‖t • u - u‖ + ‖u - ζ‖ := norm_add_le _ _
          _ = (1 - t) + ‖u - ζ‖ := by
            rw [show t • u - u = (-(1 - t) : ℝ) • u by rw [neg_smul, sub_smul, one_smul]; ring_nf,
              norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (sub_pos.mpr ht_lt1), hu_norm,
              mul_one]
        refine ⟨t • u, ⟨?_, ?_⟩, ?_⟩
        · rw [mem_ball, dist_eq_norm]
          linarith [htu_sub ζ₁, min_le_left (rad ζ₁ - ‖u - ζ₁‖) (rad ζ₂ - ‖u - ζ₂‖),
            le_max_right (1 / 2 : ℝ) (1 - d / 2)]
        · rw [mem_ball, dist_eq_norm]
          linarith [htu_sub ζ₂, min_le_right (rad ζ₁ - ‖u - ζ₁‖) (rad ζ₂ - ‖u - ζ₂‖),
            le_max_right (1 / 2 : ℝ) (1 - d / 2)]
        · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hu_norm, mul_one]
          exact ht_lt1
    have hev : Floc ζ₁ =ᶠ[𝓝 w] Floc ζ₂ :=
      Filter.eventually_of_mem ((hB_open.inter isOpen_ball).mem_nhds ⟨hwB, hw_ball⟩) fun y hy ↦ by
        rw [hFloc_eq ζ₁ (hS_sub hζ₁) ⟨hy.1.1, hy.2⟩, hFloc_eq ζ₂ (hS_sub hζ₂) ⟨hy.1.2, hy.2⟩]
    exact ((hFloc_diff ζ₁ (hS_sub hζ₁)).mono inter_subset_left |>.analyticOnNhd
      hB_open).eqOn_of_preconnected_of_eventuallyEq
      ((hFloc_diff ζ₂ (hS_sub hζ₂)).mono inter_subset_right |>.analyticOnNhd hB_open)
      ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected hwB hev hz
  let W₀ : Set ℂ := ball (0 : ℂ) 1 ∪ ⋃ (ζ ∈ S), ball ζ (rad ζ)
  have hW₀_open : IsOpen W₀ := isOpen_ball.union (isOpen_biUnion fun _ _ ↦ isOpen_ball)
  have hcl_sub_W₀ : closedBall (0 : ℂ) 1 ⊆ W₀ := fun z hz ↦ by
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz) with hlt | heq
    · exact Or.inl (mem_ball_zero_iff.mpr hlt)
    · obtain ⟨ζ, hζS, hz_ball⟩ := mem_iUnion₂.mp (hS_cov (mem_sphere_zero_iff_norm.mpr heq))
      exact Or.inr (mem_iUnion₂.mpr ⟨ζ, hζS, hz_ball⟩)
  obtain ⟨ρ₁, hρ₁, hball_sub_W₀⟩ : ∃ ρ₁ > 0, ball (0 : ℂ) (1 + ρ₁) ⊆ W₀ := by
    by_cases hWc : (W₀ᶜ).Nonempty
    · obtain ⟨z_min, hz_min_mem, hz_min⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
        ⟨0, mem_closedBall_self zero_le_one⟩ (continuous_infDist_pt W₀ᶜ).continuousOn
      have hpos : 0 < infDist z_min W₀ᶜ :=
        (hW₀_open.isClosed_compl.notMem_iff_infDist_pos hWc).mp fun h ↦ h (hcl_sub_W₀ hz_min_mem)
      refine ⟨infDist z_min W₀ᶜ, hpos, fun w hw ↦ ?_⟩
      by_cases hw1 : ‖w‖ ≤ 1
      · exact hcl_sub_W₀ (mem_closedBall_zero_iff.mpr hw1)
      · push Not at hw1; let z : ℂ := (‖w‖⁻¹ : ℝ) • w
        have hz_norm : ‖z‖ = 1 := by
          have hw_pos : 0 < ‖w‖ := zero_lt_one.trans hw1
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos),
            inv_mul_cancel₀ hw_pos.ne']
        have hdist : dist z w < infDist z W₀ᶜ := by
          have hw_eq : w = (‖w‖ : ℂ) * z := by
            dsimp only [z]; rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
              mul_inv_cancel₀ (zero_lt_one.trans hw1).ne', Complex.ofReal_one, one_mul]
          have hsub : z - w = ((1 - ‖w‖ : ℝ) : ℂ) * z := by
            conv_lhs => rw [hw_eq]
            push_cast; ring
          have hmin_le : infDist z_min W₀ᶜ ≤ infDist z W₀ᶜ :=
            hz_min (mem_closedBall_zero_iff.mpr hz_norm.le)
          have hwn := mem_ball_zero_iff.mp hw
          rw [dist_eq_norm, hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_neg (by linarith : 1 - ‖w‖ < 0), hz_norm, mul_one]
          linarith
        exact not_not.mp (notMem_of_dist_lt_infDist hdist)
    · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hWc
      exact ⟨1, zero_lt_one, by rw [hWc]; exact subset_univ _⟩
  let Φ : ℂ → ℂ := fun z ↦
    if z ∈ ball (0 : ℂ) 1 then φ z
    else if h : ∃ ζ ∈ S, z ∈ ball ζ (rad ζ) then Floc h.choose z else 0
  have hΦ_ball : EqOn Φ φ (ball (0 : ℂ) 1) := fun z hz ↦ by
    simp only [Φ, hz, ↓reduceIte]
  have hΦ_loc : ∀ ζ ∈ S, EqOn Φ (Floc ζ) (ball ζ (rad ζ)) := fun ζ hζ z hz ↦ by
    dsimp only [Φ]; split_ifs with h1 h2
    · exact (hFloc_eq ζ (hS_sub hζ) ⟨hz, h1⟩).symm
    · exact hoverlap h2.choose h2.choose_spec.1 ζ hζ ⟨h2.choose_spec.2, hz⟩
    · exact False.elim (h2 ⟨ζ, hζ, hz⟩)
  have hΦ_diff : DifferentiableOn ℂ Φ (ball (0 : ℂ) (1 + ρ₁)) := fun z hz ↦ by
    rcases hball_sub_W₀ hz with hzB | hzS
    · exact ((hφd.differentiableAt (isOpen_ball.mem_nhds hzB)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hzB) hΦ_ball)).differentiableWithinAt
    · obtain ⟨ζ, hζ, hz_ball⟩ := mem_iUnion₂.mp hzS
      exact (((hFloc_diff ζ (hS_sub hζ)).differentiableAt
          (isOpen_ball.mem_nhds hz_ball)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz_ball)
          (hΦ_loc ζ hζ))).differentiableWithinAt
  have hΦ_deriv : ∀ z ∈ ball (0 : ℂ) (1 + ρ₁), deriv Φ z ≠ 0 := fun z hz ↦ by
    rcases hball_sub_W₀ hz with hzB | hzS
    · rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hzB)
        hΦ_ball)]
      exact TauCeti.deriv_ne_zero_of_injOn hφd isOpen_ball hφbij.injOn hzB
    · obtain ⟨ζ, hζ, hz_ball⟩ := mem_iUnion₂.mp hzS
      rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz_ball)
        (hΦ_loc ζ hζ))]
      exact hFloc_deriv ζ (hS_sub hζ) z hz_ball
  have hΦ_ext : EqOn Φ φ_ext (closedBall (0 : ℂ) 1) := fun z hz ↦ by
    have hΦ_c : ContinuousOn Φ (closedBall (0 : ℂ) 1) :=
      hΦ_diff.continuousOn.mono (closedBall_subset_ball (by linarith))
    have hz_cl : z ∈ closure (ball (0 : ℂ) 1) := by rwa [closure_ball (0 : ℂ) one_ne_zero]
    let _ : (𝓝[ball (0 : ℂ) 1] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
    exact tendsto_nhds_unique ((hΦ_c z hz).mono ball_subset_closedBall)
      (((hφ_ext_cont z hz).mono ball_subset_closedBall).congr'
        (eventually_nhdsWithin_of_forall fun w hw ↦ (hφ_ext_eq hw).trans (hΦ_ball hw).symm))
  have h_ex_inj : ∃ ρ₀ ∈ Ioc 0 (ρ₁ / 2), InjOn Φ (ball (0 : ℂ) (1 + ρ₀)) := by
    by_contra hno; push Not at hno
    let r_n : ℕ → ℝ := fun n ↦ 1 + (ρ₁ / 2) / (n + 1)
    have hr_n_le : ∀ n : ℕ, (ρ₁ / 2) / (n + 1) ≤ ρ₁ / 2 :=
      fun n ↦ div_le_self (half_pos hρ₁).le (by linarith : (1 : ℝ) ≤ n + 1)
    have hex_pair : ∀ n : ℕ, ∃ p : ℂ × ℂ, p.1 ∈ ball (0 : ℂ) (r_n n) ∧
        p.2 ∈ ball (0 : ℂ) (r_n n) ∧ p.1 ≠ p.2 ∧ Φ p.1 = Φ p.2 := fun n ↦ by
      have hni := hno ((ρ₁ / 2) / (n + 1)) ⟨by positivity, hr_n_le n⟩
      simp only [InjOn, not_forall] at hni
      obtain ⟨x, hx, y, hy, heq, hne⟩ := hni; exact ⟨(x, y), hx, hy, hne, heq⟩
    choose p hp1 hp2 hpne hpeq using hex_pair
    obtain ⟨q, _, ψ, hψ_mono, hψ_lim⟩ :=
      ((isCompact_closedBall (0 : ℂ) (1 + ρ₁ / 2)).prod
        (isCompact_closedBall (0 : ℂ) (1 + ρ₁ / 2))).tendsto_subseq (x := p) fun n ↦
        ⟨(ball_subset_closedBall.trans (closedBall_subset_closedBall
            (by dsimp only [r_n]; linarith [hr_n_le n]))) (hp1 n),
          (ball_subset_closedBall.trans (closedBall_subset_closedBall
            (by dsimp only [r_n]; linarith [hr_n_le n]))) (hp2 n)⟩
    have hq1_lim := continuous_fst.continuousAt.tendsto.comp hψ_lim
    have hq2_lim := continuous_snd.continuousAt.tendsto.comp hψ_lim
    have hr_lim : Tendsto r_n atTop (𝓝 1) := by
      dsimp only [r_n]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := ρ₁ / 2)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    have hq1_cl : q.1 ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr
      (le_of_tendsto_of_tendsto' hq1_lim.norm (hr_lim.comp hψ_mono.tendsto_atTop)
        fun k ↦ (mem_ball_zero_iff.mp (hp1 (ψ k))).le)
    have hq2_cl : q.2 ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr
      (le_of_tendsto_of_tendsto' hq2_lim.norm (hr_lim.comp hψ_mono.tendsto_atTop)
        fun k ↦ (mem_ball_zero_iff.mp (hp2 (ψ k))).le)
    have hq1_in : q.1 ∈ ball (0 : ℂ) (1 + ρ₁) := (closedBall_subset_ball (by linarith)) hq1_cl
    have hq2_in : q.2 ∈ ball (0 : ℂ) (1 + ρ₁) := (closedBall_subset_ball (by linarith)) hq2_cl
    have hΦ_q : Φ q.1 = Φ q.2 := tendsto_nhds_unique
      ((hΦ_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hq1_in)).tendsto.comp hq1_lim)
      (((hΦ_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hq2_in)).tendsto.comp
        hq2_lim).congr fun k ↦ (hpeq (ψ k)).symm)
    have hq_eq : q.1 = q.2 := hφ_ext_inj hq1_cl hq2_cl
      (by rw [← hΦ_ext hq1_cl, ← hΦ_ext hq2_cl, hΦ_q])
    obtain ⟨N, hN_nhds, hN_inj⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero
      ((hΦ_diff.analyticOnNhd isOpen_ball) q.1 hq1_in)).mpr (hΦ_deriv q.1 hq1_in)
    obtain ⟨k, hk1, hk2⟩ :=
      ((hq1_lim.eventually hN_nhds).and ((hq_eq ▸ hq2_lim).eventually hN_nhds)).exists
    exact hpne (ψ k) (hN_inj hk1 hk2 (hpeq (ψ k)))
  obtain ⟨ρ₀, hρ₀, hΦ_inj⟩ := h_ex_inj
  have hsub₀ : ball (0 : ℂ) (1 + ρ₀) ⊆ ball (0 : ℂ) (1 + ρ₁) :=
    ball_subset_ball (by linarith [hρ₀.2])
  exact ⟨ρ₀, hρ₀.1, Φ, hΦ_diff.mono hsub₀, hΦ_inj, hΦ_ball, fun z hz ↦ hΦ_deriv z (hsub₀ hz)⟩

/-- Bundled conformal extension corollary for Riemann maps onto domains with regular analytic
frontier: provides an enlarged open disc `Metric.ball (0 : ℂ) (1 + ρ₀)` mapped biholomorphically
onto an open set containing `closure U`, together with a holomorphic inverse. -/
theorem exists_conformal_extension_inv_ball_of_isRegularAnalyticCurve {U : Set ℂ}
    (hUo : IsOpen U) (hUc : IsConnected U) (hUb : Bornology.IsBounded U)
    (hUsc : IsSimplyConnected U) (hUΓ : IsRegularAnalyticCurve (frontier U))
    {φ : ℂ → ℂ} (hφd : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφbij : BijOn φ (ball (0 : ℂ) 1) U) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ Φ : ℂ → ℂ,
      DifferentiableOn ℂ Φ (ball (0 : ℂ) (1 + ρ₀)) ∧
      BijOn Φ (ball (0 : ℂ) (1 + ρ₀)) (Φ '' ball (0 : ℂ) (1 + ρ₀)) ∧
      IsOpen (Φ '' ball (0 : ℂ) (1 + ρ₀)) ∧ closure U ⊆ Φ '' ball (0 : ℂ) (1 + ρ₀) ∧
      EqOn Φ φ (ball (0 : ℂ) 1) ∧ (∀ z ∈ ball (0 : ℂ) (1 + ρ₀), deriv Φ z ≠ 0) ∧
      DifferentiableOn ℂ (Function.invFunOn Φ (ball (0 : ℂ) (1 + ρ₀)))
        (Φ '' ball (0 : ℂ) (1 + ρ₀)) := by
  obtain ⟨ρ₀, hρ₀, Φ, hΦd, hΦinj, hΦeq, hΦderiv⟩ :=
    exists_conformal_extension_ball_of_isRegularAnalyticCurve hUo hUc hUb hUsc hUΓ hφd hφbij
  have hcl_sub : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) (1 + ρ₀) :=
    closedBall_subset_ball (by linarith)
  have hU_sub_img : U ⊆ Φ '' closedBall (0 : ℂ) 1 := by
    rw [← hφbij.image_eq]; rintro _ ⟨w, hw, rfl⟩; exact ⟨w, ball_subset_closedBall hw, hΦeq hw⟩
  exact ⟨ρ₀, hρ₀, Φ, hΦd, hΦinj.bijOn_image,
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hΦd hΦinj,
    (closure_minimal hU_sub_img ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (hΦd.continuousOn.mono hcl_sub)).isClosed).trans (image_mono hcl_sub),
    hΦeq, hΦderiv, DifferentiableOn.invFunOn hΦd isOpen_ball hΦinj⟩

end ConformalExtension

section Witnesses

/-- Positive benchmark: the unit circle `frontier (Metric.ball (0 : ℂ) 1)` is a regular analytic
curve. -/
theorem isRegularAnalyticCurve_frontier_ball :
    IsRegularAnalyticCurve (frontier (ball (0 : ℂ) 1)) := by
  rw [frontier_ball (0 : ℂ) one_ne_zero, ← image_id (sphere (0 : ℂ) 1)]
  exact isRegularAnalyticCurve_of_circle_image isOpen_univ (subset_univ _)
    differentiableOn_id (fun _ _ _ _ h ↦ h) fun ζ _ ↦ by simp

/-- Positive benchmark witness: the identity Riemann map on `Metric.ball (0 : ℂ) 1` extends
conformally across `frontier (Metric.ball (0 : ℂ) 1)`. -/
theorem conformal_extension_ball_witness :
    IsOpen (ball (0 : ℂ) 1) ∧ IsConnected (ball (0 : ℂ) 1) ∧
    Bornology.IsBounded (ball (0 : ℂ) 1) ∧ IsSimplyConnected (ball (0 : ℂ) 1) ∧
    IsRegularAnalyticCurve (frontier (ball (0 : ℂ) 1)) ∧
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ Φ : ℂ → ℂ,
      DifferentiableOn ℂ Φ (ball (0 : ℂ) (1 + ρ₀)) ∧ InjOn Φ (ball (0 : ℂ) (1 + ρ₀)) ∧
      EqOn Φ id (ball (0 : ℂ) 1) ∧ ∀ z ∈ ball (0 : ℂ) (1 + ρ₀), deriv Φ z ≠ 0 := by
  have hUc := (convex_ball (0 : ℂ) 1).isConnected (nonempty_ball.mpr one_pos)
  have hUsc := (TauCeti.isJordanDomain_ball (0 : ℂ) one_pos).isSimplyConnected
  obtain ⟨ρ₀, hρ₀, Φ, hΦd, hΦi, hΦe, hΦdv⟩ :=
    exists_conformal_extension_ball_of_isRegularAnalyticCurve isOpen_ball hUc isBounded_ball hUsc
      isRegularAnalyticCurve_frontier_ball differentiableOn_id (bijOn_id _)
  exact ⟨isOpen_ball, hUc, isBounded_ball, hUsc, isRegularAnalyticCurve_frontier_ball,
    ρ₀, hρ₀, Φ, hΦd, hΦi, hΦe, hΦdv⟩

private lemma quadraticMap_injOn_ball_two : InjOn (fun z : ℂ ↦ z + z ^ 2 / 4) (ball (0 : ℂ) 2) := by
  intro z₁ hz₁ z₂ hz₂ heq; by_contra hne
  have hsub : (z₁ - z₂) * (1 + (z₁ + z₂) / 4) = 0 := by linear_combination sub_eq_zero.mpr heq
  rcases mul_eq_zero.mp hsub with h0 | h0
  · exact hne (sub_eq_zero.mp h0)
  · have hlt : ‖(z₁ + z₂) / 4‖ < 1 := by
      rw [norm_div, Complex.norm_ofNat]
      linarith [norm_add_le z₁ z₂, mem_ball_zero_iff.mp hz₁, mem_ball_zero_iff.mp hz₂]
    have hge : 1 - ‖(z₁ + z₂) / 4‖ ≤ ‖1 + (z₁ + z₂) / 4‖ := by
      simpa [sub_neg_eq_add] using norm_sub_norm_le (1 : ℂ) (-((z₁ + z₂) / 4))
    rw [h0, norm_zero] at hge; linarith

private lemma quadraticMap_diff : Differentiable ℂ (fun z : ℂ ↦ z + z ^ 2 / 4) :=
  differentiable_id.add ((differentiable_id.pow 2).div_const 4)

private lemma frontier_quadraticPerturbedDisc :
    frontier ((fun z : ℂ ↦ z + z ^ 2 / 4) '' ball (0 : ℂ) 1) =
      (fun z : ℂ ↦ z + z ^ 2 / 4) '' sphere (0 : ℂ) 1 := by
  rw [← frontier_ball (0 : ℂ) one_ne_zero]
  exact (TauCeti.image_frontier_eq_frontier_image isOpen_ball isBounded_ball
    quadraticMap_diff.differentiableOn
    (quadraticMap_injOn_ball_two.mono (ball_subset_ball one_le_two))
    quadraticMap_diff.continuous.continuousOn fun _ _ ↦ rfl).symm

/-- The non-circular domain `(fun z : ℂ ↦ z + z ^ 2 / 4) '' Metric.ball (0 : ℂ) 1` is open,
connected, bounded, and simply connected. -/
theorem quadraticPerturbedDisc_isSimplyConnected :
    IsOpen ((fun z : ℂ ↦ z + z ^ 2 / 4) '' ball (0 : ℂ) 1) ∧
    IsConnected ((fun z : ℂ ↦ z + z ^ 2 / 4) '' ball (0 : ℂ) 1) ∧
    Bornology.IsBounded ((fun z : ℂ ↦ z + z ^ 2 / 4) '' ball (0 : ℂ) 1) ∧
    IsSimplyConnected ((fun z : ℂ ↦ z + z ^ 2 / 4) '' ball (0 : ℂ) 1) := by
  have hinj := quadraticMap_injOn_ball_two.mono (ball_subset_ball one_le_two)
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ z + z ^ 2 / 4) (ball (0 : ℂ) 1) :=
    quadraticMap_diff.differentiableOn
  refine ⟨TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hdiff hinj,
    ((convex_ball (0 : ℂ) 1).isConnected (nonempty_ball.mpr one_pos)).image _ hdiff.continuousOn,
    (isBounded_closedBall (x := (0 : ℂ)) (r := 5 / 4)).subset ?_,
    TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn isOpen_ball
      (TauCeti.isJordanDomain_ball (0 : ℂ) one_pos).isSimplyConnected hdiff hinj⟩
  rintro _ ⟨z, hz, rfl⟩; have hzn := mem_ball_zero_iff.mp hz; rw [mem_closedBall_zero_iff]
  calc ‖z + z ^ 2 / 4‖ ≤ ‖z‖ + ‖z ^ 2 / 4‖ := norm_add_le _ _
    _ = ‖z‖ + ‖z‖ ^ 2 / 4 := by rw [norm_div, norm_pow, Complex.norm_ofNat]
    _ ≤ 5 / 4 := by nlinarith [norm_nonneg z]

/-- The frontier of `(fun z : ℂ ↦ z + z ^ 2 / 4) '' Metric.ball (0 : ℂ) 1` is a regular analytic
curve. -/
theorem isRegularAnalyticCurve_frontier_quadraticPerturbedDisc :
    IsRegularAnalyticCurve (frontier ((fun z : ℂ ↦ z + z ^ 2 / 4) '' ball (0 : ℂ) 1)) := by
  rw [frontier_quadraticPerturbedDisc]
  refine isRegularAnalyticCurve_of_circle_image isOpen_ball (sphere_subset_ball (by norm_num))
    quadraticMap_diff.differentiableOn quadraticMap_injOn_ball_two fun ζ hζ ↦ ?_
  have hd : deriv (fun w : ℂ ↦ w + w ^ 2 / 4) ζ = 1 + ζ / 2 :=
    (((hasDerivAt_id ζ).add ((hasDerivAt_pow 2 ζ).div_const 4)).congr_deriv
      (show (1 : ℂ) + ↑(2 : ℕ) * ζ ^ (2 - 1) / 4 = 1 + ζ / 2 by norm_num; ring)).deriv
  rw [hd]; intro h0
  have h1 : ‖-(ζ / 2)‖ = 1 / 2 := by
    rw [norm_neg, norm_div, Complex.norm_ofNat, mem_sphere_zero_iff_norm.mp hζ]
  have h3 : 1 - ‖-(ζ / 2)‖ ≤ ‖1 + ζ / 2‖ := by
    simpa [sub_neg_eq_add] using norm_sub_norm_le (1 : ℂ) (-(ζ / 2))
  rw [h0, norm_zero] at h3; linarith

/-- The quadratic perturbed disc `(fun z : ℂ ↦ z + z ^ 2 / 4) '' Metric.ball (0 : ℂ) 1` does not
equal `Metric.ball c r` for any center `c` and radius `r`. -/
theorem quadraticPerturbedDisc_ne_ball (c : ℂ) (r : ℝ) :
    (fun z : ℂ ↦ z + z ^ 2 / 4) '' ball (0 : ℂ) 1 ≠ ball c r := by
  intro heq
  have hne : (ball c r).Nonempty := heq ▸ ⟨0, 0, mem_ball_self one_pos, by norm_num⟩
  have hr_pos : 0 < r := nonempty_ball.mp hne
  have hsphere : (fun z : ℂ ↦ z + z ^ 2 / 4) '' sphere (0 : ℂ) 1 = sphere c r := by
    rw [← frontier_quadraticPerturbedDisc, heq, frontier_ball c hr_pos.ne']
  have hmem : ∀ w ∈ (fun z : ℂ ↦ z + z ^ 2 / 4) '' sphere (0 : ℂ) 1,
      (w - c).re ^ 2 + (w - c).im ^ 2 = r ^ 2 := fun w hw ↦ by
    rw [hsphere] at hw
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, ← dist_eq_norm, mem_sphere.mp hw]
  have hn1 := hmem (5 / 4) ⟨1, by simp, by norm_num⟩
  have hn2 := hmem (-3 / 4) ⟨-1, by simp, by norm_num⟩
  have hn3 := hmem (-1 / 4 + I) ⟨I, by simp, by dsimp only; rw [I_sq]; ring⟩
  have hn4 := hmem (-1 / 4 - I) ⟨-I, by simp, by dsimp only; rw [neg_sq, I_sq]; ring⟩
  simp only [sub_re, sub_im, add_re, add_im, div_re, div_im, I_re, I_im] at hn1 hn2 hn3 hn4
  norm_num at hn1 hn2 hn3 hn4; linarith

/-- Non-circular witness: `z ↦ z + z ^ 2 / 4` on `Metric.ball (0 : ℂ) 1` extends conformally
beyond `closedBall 0 1` to match `z ↦ z + z ^ 2 / 4` on the extended disc. -/
theorem conformal_extension_quadraticPerturbedDisc_witness :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ Φ : ℂ → ℂ,
      DifferentiableOn ℂ Φ (ball (0 : ℂ) (1 + ρ₀)) ∧ InjOn Φ (ball (0 : ℂ) (1 + ρ₀)) ∧
      EqOn Φ (fun z ↦ z + z ^ 2 / 4) (ball (0 : ℂ) (1 + ρ₀)) ∧
      ∀ z ∈ ball (0 : ℂ) (1 + ρ₀), deriv Φ z ≠ 0 := by
  have ⟨hUo, hUc, hUb, hUsc⟩ := quadraticPerturbedDisc_isSimplyConnected
  obtain ⟨ρ₀, hρ₀, Φ, hΦd, hΦi, hΦe, hΦdv⟩ :=
    exists_conformal_extension_ball_of_isRegularAnalyticCurve hUo hUc hUb hUsc
      isRegularAnalyticCurve_frontier_quadraticPerturbedDisc quadraticMap_diff.differentiableOn
      ((quadraticMap_injOn_ball_two.mono (ball_subset_ball one_le_two)).bijOn_image)
  exact ⟨ρ₀, hρ₀, Φ, hΦd, hΦi,
    (hΦd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (quadraticMap_diff.differentiableOn.analyticOnNhd isOpen_ball)
      (convex_ball (0 : ℂ) (1 + ρ₀)).isPreconnected (mem_ball_self (by linarith))
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) hΦe), hΦdv⟩

private lemma norm_le_two_of_abs_le_one {z : ℂ} (h1 : |z.re| ≤ 1) (h2 : |z.im| ≤ 1) : ‖z‖ ≤ 2 := by
  have hsq : ‖z‖ ^ 2 ≤ 4 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have h1s : z.re * z.re ≤ 1 := by simpa [sq_abs] using mul_self_le_mul_self (abs_nonneg z.re) h1
    have h2s : z.im * z.im ≤ 1 := by simpa [sq_abs] using mul_self_le_mul_self (abs_nonneg z.im) h2
    linarith
  nlinarith [norm_nonneg z]

private lemma frontier_unitSquare :
    frontier {z : ℂ | |z.re| < 1 ∧ |z.im| < 1} = {z : ℂ | max |z.re| |z.im| = 1} := by
  let Q : Set ℂ := {z : ℂ | |z.re| < 1 ∧ |z.im| < 1}
  have hQ_eq : Q = {z : ℂ | max |z.re| |z.im| < 1} := by ext z; simp [Q, max_lt_iff]
  have hQ_open : IsOpen Q := by
    rw [hQ_eq]; exact isOpen_lt ((continuous_abs.comp Complex.continuous_re).max
      (continuous_abs.comp Complex.continuous_im)) continuous_const
  have hQ_cl : closure Q = {z : ℂ | max |z.re| |z.im| ≤ 1} := by
    refine Subset.antisymm (closure_minimal (fun z hz ↦ (mem_ofPred_eq.mp (hQ_eq.subset hz)).le)
      (isClosed_le ((continuous_abs.comp Complex.continuous_re).max
        (continuous_abs.comp Complex.continuous_im)) continuous_const)) fun z hz ↦ ?_
    rw [Metric.mem_closure_iff]; intro ε hε
    let δ : ℝ := min (ε / 4) (1 / 2)
    have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
    have h1m : 0 < 1 - δ := by linarith [min_le_right (ε / 4) (1 / 2)]
    have h1 : |z.re| ≤ 1 := (le_max_left _ _).trans hz
    have h2 : |z.im| ≤ 1 := (le_max_right _ _).trans hz
    refine ⟨((1 - δ : ℝ) : ℂ) * z, ?_, ?_⟩
    · rw [hQ_eq]; simp only [mem_ofPred_eq, re_ofReal_mul, im_ofReal_mul, abs_mul,
        abs_of_pos h1m, max_lt_iff]
      exact ⟨(mul_le_of_le_one_right h1m.le h1).trans_lt (by linarith),
        (mul_le_of_le_one_right h1m.le h2).trans_lt (by linarith)⟩
    · rw [dist_eq_norm, show z - ((1 - δ : ℝ) : ℂ) * z = (δ : ℂ) * z by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ0.le]
      exact (mul_le_mul_of_nonneg_left (norm_le_two_of_abs_le_one h1 h2) hδ0.le).trans_lt
        (by linarith [min_le_left (ε / 4) (1 / 2)])
  rw [frontier, hQ_open.interior_eq, hQ_cl, hQ_eq, Set.ext_iff]
  intro z; simp only [Set.mem_sdiff, mem_ofPred_eq]; rw [not_lt, le_antisymm_iff]

/-- Negative boundary witness: the open unit square `{z : ℂ | |z.re| < 1 ∧ |z.im| < 1}` is open,
connected, bounded, and simply connected, yet its frontier fails `IsRegularAnalyticCurve` because
no regular analytic chart can pass through the corner `1 + I`. -/
theorem not_isRegularAnalyticCurve_frontier_unitSquare :
    IsOpen {z : ℂ | |z.re| < 1 ∧ |z.im| < 1} ∧
    IsConnected {z : ℂ | |z.re| < 1 ∧ |z.im| < 1} ∧
    Bornology.IsBounded {z : ℂ | |z.re| < 1 ∧ |z.im| < 1} ∧
    IsSimplyConnected {z : ℂ | |z.re| < 1 ∧ |z.im| < 1} ∧
    ¬ IsRegularAnalyticCurve (frontier {z : ℂ | |z.re| < 1 ∧ |z.im| < 1}) := by
  let Q : Set ℂ := {z : ℂ | |z.re| < 1 ∧ |z.im| < 1}
  have hQ_conv : Convex ℝ Q := fun x hx y hy a b ha hb hab ↦ by
    simp only [Q, mem_ofPred_eq, smul_re, smul_im, add_re, add_im, smul_eq_mul] at hx hy ⊢
    have hbnd : ∀ u v : ℝ, |u| < 1 → |v| < 1 → |a * u + b * v| < 1 := fun u v hu hv ↦ calc
      |a * u + b * v| ≤ a * |u| + b * |v| := by
        have hle := abs_add_le (a * u) (b * v)
        simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using hle
      _ < a * 1 + b * 1 := by
        rcases eq_or_lt_of_le ha with rfl | _
        · rw [zero_add] at hab; subst hab; nlinarith
        · nlinarith
      _ = 1 := by linarith
    exact ⟨hbnd x.re y.re hx.1 hy.1, hbnd x.im y.im hx.2 hy.2⟩
  have hQ0 : (0 : ℂ) ∈ Q := by simp [Q]
  have hQo : IsOpen Q :=
    (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hQb : Bornology.IsBounded Q := (isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset
    fun z hz ↦ mem_closedBall_zero_iff.mpr (norm_le_two_of_abs_le_one hz.1.le hz.2.le)
  have hQsc : IsSimplyConnected Q := by
    let _ : ContractibleSpace Q := hQ_conv.contractibleSpace ⟨0, hQ0⟩
    exact (inferInstance : SimplyConnectedSpace Q)
  refine ⟨hQo, hQ_conv.isConnected ⟨0, hQ0⟩, hQb, hQsc, fun hΓ ↦ ?_⟩
  obtain ⟨r, V, φ, hr, _, _, hφ_diff, hφ0, hφ_deriv0, _, hVΓ⟩ :=
    hΓ (1 + I) (by rw [frontier_unitSquare]; simp)
  have hreal_mem : ∀ t : ℝ, |t| < r → φ (t : ℂ) ∈ frontier Q := fun t ht ↦
    (hVΓ.symm.subset ⟨(t : ℂ), ⟨by simpa [mem_ball_zero_iff], Complex.ofReal_im t⟩, rfl⟩).2
  have hre_max : IsLocalMax (fun t : ℝ ↦ (φ (t : ℂ)).re) 0 :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hr) fun t ht ↦ by
      have hm := hreal_mem t (by simpa [Real.dist_eq] using ht); rw [frontier_unitSquare] at hm
      simpa [hφ0] using (le_abs_self _).trans ((le_max_left _ _).trans hm.le)
  have him_max : IsLocalMax (fun t : ℝ ↦ (φ (t : ℂ)).im) 0 :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hr) fun t ht ↦ by
      have hm := hreal_mem t (by simpa [Real.dist_eq] using ht); rw [frontier_unitSquare] at hm
      simpa [hφ0] using (le_abs_self _).trans ((le_max_right _ _).trans hm.le)
  have hφ_at :=
    (hφ_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasDerivAt.comp_ofReal
  have hre0 : (deriv φ 0).re = 0 := by
    have hd := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hφ_at).deriv
    dsimp only [Function.comp_def, Complex.reCLM_apply] at hd
    rw [← hd]; exact hre_max.deriv_eq_zero
  have him0 : (deriv φ 0).im = 0 := by
    have hd := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hφ_at).deriv
    dsimp only [Function.comp_def, Complex.imCLM_apply] at hd
    rw [← hd]; exact him_max.deriv_eq_zero
  exact hφ_deriv0 (Complex.ext hre0 him0)

private lemma cuspMap_injOn_ball_one : InjOn (fun w : ℂ ↦ (1 - w) ^ 2) (ball (0 : ℂ) 1) := by
  intro w₁ hw₁ w₂ hw₂ heq; by_contra hne
  have hsub : (w₁ - w₂) * (w₁ + w₂ - 2) = 0 := by linear_combination sub_eq_zero.mpr heq
  rcases mul_eq_zero.mp hsub with h0 | h0
  · exact hne (sub_eq_zero.mp h0)
  · have hlt : ‖w₁ + w₂‖ < 2 := (norm_add_le w₁ w₂).trans_lt
      (by linarith [mem_ball_zero_iff.mp hw₁, mem_ball_zero_iff.mp hw₂])
    rw [sub_eq_zero.mp h0, Complex.norm_ofNat] at hlt; exact lt_irrefl 2 hlt

/-- Negative boundary/conformal witness (cusp domain): `U = (fun w ↦ (1 - w) ^ 2) '' ball 0 1`
is open, connected, bounded, and simply connected, and `w ↦ (1 - w) ^ 2` is a Riemann map onto `U`,
yet no conformal extension of `w ↦ (1 - w) ^ 2` to any larger disc `ball 0 (1 + ρ₀)` exists. -/
theorem not_exists_conformal_extension_cuspDomain :
    IsOpen ((fun w : ℂ ↦ (1 - w) ^ 2) '' ball (0 : ℂ) 1) ∧
    IsConnected ((fun w : ℂ ↦ (1 - w) ^ 2) '' ball (0 : ℂ) 1) ∧
    Bornology.IsBounded ((fun w : ℂ ↦ (1 - w) ^ 2) '' ball (0 : ℂ) 1) ∧
    IsSimplyConnected ((fun w : ℂ ↦ (1 - w) ^ 2) '' ball (0 : ℂ) 1) ∧
    BijOn (fun w : ℂ ↦ (1 - w) ^ 2) (ball (0 : ℂ) 1)
      ((fun w : ℂ ↦ (1 - w) ^ 2) '' ball (0 : ℂ) 1) ∧
    ¬ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ Φ : ℂ → ℂ,
      DifferentiableOn ℂ Φ (ball (0 : ℂ) (1 + ρ₀)) ∧
      EqOn Φ (fun w : ℂ ↦ (1 - w) ^ 2) (ball (0 : ℂ) 1) ∧
      (InjOn Φ (ball (0 : ℂ) (1 + ρ₀)) ∨ ∀ z ∈ ball (0 : ℂ) (1 + ρ₀), deriv Φ z ≠ 0) := by
  have hdiff : Differentiable ℂ (fun w : ℂ ↦ (1 - w) ^ 2) :=
    ((differentiable_const 1).sub differentiable_id).pow 2
  have hUb : Bornology.IsBounded ((fun w : ℂ ↦ (1 - w) ^ 2) '' ball (0 : ℂ) 1) := by
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := 4)).subset ?_
    rintro _ ⟨w, hw, rfl⟩; rw [mem_closedBall_zero_iff, norm_pow]
    have h1 : ‖1 - w‖ ≤ 2 :=
      (norm_sub_le (1 : ℂ) w).trans (by rw [norm_one]; linarith [mem_ball_zero_iff.mp hw])
    nlinarith [norm_nonneg (1 - w)]
  refine ⟨TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hdiff.differentiableOn
      cuspMap_injOn_ball_one,
    ((convex_ball (0 : ℂ) 1).isConnected (nonempty_ball.mpr one_pos)).image _
      hdiff.continuous.continuousOn,
    hUb, TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn isOpen_ball
      (TauCeti.isJordanDomain_ball (0 : ℂ) one_pos).isSimplyConnected hdiff.differentiableOn
      cuspMap_injOn_ball_one,
    cuspMap_injOn_ball_one.bijOn_image, ?_⟩
  rintro ⟨ρ₀, hρ₀, Φ, hΦd, hΦeq, hbad⟩
  have heq := (hΦd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (hdiff.differentiableOn.analyticOnNhd isOpen_ball)
    (convex_ball (0 : ℂ) (1 + ρ₀)).isPreconnected (mem_ball_self (by linarith))
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) hΦeq)
  have h1_mem : (1 : ℂ) ∈ ball (0 : ℂ) (1 + ρ₀) := by rw [mem_ball_zero_iff, norm_one]; linarith
  rcases hbad with hinj | hderiv
  · let δ : ℝ := min (ρ₀ / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hρ₀) (by norm_num)
    have hp_mem : ((1 + δ : ℝ) : ℂ) ∈ ball (0 : ℂ) (1 + ρ₀) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith [min_le_left (ρ₀ / 2) (1 / 2)]
    have hm_mem : ((1 - δ : ℝ) : ℂ) ∈ ball (0 : ℂ) (1 + ρ₀) := by
      rw [mem_ball_zero_iff, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [min_le_right (ρ₀ / 2) (1 / 2)])]; linarith
    have hval : Φ ((1 + δ : ℝ) : ℂ) = Φ ((1 - δ : ℝ) : ℂ) := by
      rw [heq hp_mem, heq hm_mem]; push_cast; ring
    have hre : ((1 + δ : ℝ) : ℂ).re = ((1 - δ : ℝ) : ℂ).re :=
      congrArg Complex.re (hinj hp_mem hm_mem hval)
    simp only [Complex.ofReal_re] at hre
    linarith
  · have hd1 : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ 2) 0 1 := by
      simpa [Pi.pow_def] using ((hasDerivAt_id (1 : ℂ)).const_sub 1).pow 2
    have hev1 : Φ =ᶠ[𝓝 (1 : ℂ)] fun w ↦ (1 - w) ^ 2 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds h1_mem) heq
    exact hderiv 1 h1_mem (hev1.deriv_eq ▸ hd1.deriv)

/-- The frontier of the cusp domain `(fun w : ℂ ↦ (1 - w) ^ 2) '' Metric.ball (0 : ℂ) 1` is not
a regular analytic curve. -/
theorem not_isRegularAnalyticCurve_frontier_cuspDomain :
    ¬ IsRegularAnalyticCurve (frontier ((fun w : ℂ ↦ (1 - w) ^ 2) '' ball (0 : ℂ) 1)) := by
  intro hΓ
  obtain ⟨hUo, hUc, hUb, hUsc, hbij, hno⟩ := not_exists_conformal_extension_cuspDomain
  obtain ⟨ρ₀, hρ₀, Φ, hΦd, hΦi, hΦe, _⟩ :=
    exists_conformal_extension_ball_of_isRegularAnalyticCurve hUo hUc hUb hUsc hΓ
      (((differentiable_const 1).sub differentiable_id).pow 2).differentiableOn hbij
  exact hno ⟨ρ₀, hρ₀, Φ, hΦd, hΦe, Or.inl hΦi⟩

end Witnesses

end Complex
