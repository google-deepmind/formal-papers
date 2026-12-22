/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.ZeroDetector

import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GammaBounds
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.TuranPowerSum

/-!
# Cauchy–Turán Higher-Derivative Approximation for Hecke L-Functions

This module combines the local Hadamard and zero-count bounds from `ZeroDetector` to establish the
Cauchy-integral higher-derivative near-zero approximation `cauchy_iteratedDeriv_near_zeros_bound`
used in the prime-polynomial zero detector (`PrimePolyDetector.lean`).

## Main declarations

* `TauCeti.LFunctions.cauchy_iteratedDeriv_near_zeros_bound`: Cauchy-integral higher-derivative
  approximation relating `((-1)^k / k!) (-L'/L)^{(k)}(s₀)` to the finite zero power sum over
  `‖ρ - s₀‖ ≤ 32 η`.
-/

public section

open scoped ComplexConjugate NumberField nonZeroDivisors Topology
open Complex Filter Metric Set IsDedekindDomain

namespace TauCeti.LFunctions

open PaperLib.LSeries

/-! ### 1. Cauchy Higher-Derivative Near-Zero Approximation -/

private lemma iteratedDeriv_inv_sub_eq (ρ : ℂ) : ∀ (k : ℕ) (z : ℂ), z ≠ ρ →
    iteratedDeriv k (fun w : ℂ ↦ (w - ρ)⁻¹) z =
      (-1 : ℂ) ^ k * (k.factorial : ℂ) * ((z - ρ)⁻¹) ^ (k + 1) := by
  intro k
  induction k with
  | zero => intro z _; simp
  | succ k ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {w : ℂ | w ≠ ρ} := isOpen_ne
    have hev : iteratedDeriv k (fun w : ℂ ↦ (w - ρ)⁻¹) =ᶠ[𝓝 z]
        (fun w : ℂ ↦ (-1 : ℂ) ^ k * (k.factorial : ℂ) * ((w - ρ)⁻¹) ^ (k + 1)) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hz) ih
    rw [hev.deriv_eq]
    have hz0 : z - ρ ≠ 0 := sub_ne_zero.mpr hz
    have hsub : HasDerivAt (fun w : ℂ ↦ w - ρ) 1 z := (hasDerivAt_id z).sub_const ρ
    have hinv : HasDerivAt (fun w : ℂ ↦ (w - ρ)⁻¹) (-(1 : ℂ) / (z - ρ) ^ 2) z := hsub.inv hz0
    have hpow : HasDerivAt (fun w : ℂ ↦ ((w - ρ)⁻¹) ^ (k + 1))
        (((k + 1 : ℕ) : ℂ) * ((z - ρ)⁻¹) ^ k * (-(1 : ℂ) / (z - ρ) ^ 2)) z := by
      simpa using hinv.fun_pow (k + 1)
    have hmul := hpow.const_mul ((-1 : ℂ) ^ k * (k.factorial : ℂ))
    rw [hmul.deriv, pow_succ (-1 : ℂ), Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, pow_succ ((z - ρ)⁻¹) (k + 1), pow_succ ((z - ρ)⁻¹) k]
    field_simp [hz0]

private lemma iteratedDeriv_sub_const_eq {f : ℂ → ℂ} {c s₀ : ℂ} {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv k (fun w : ℂ ↦ f w - c) s₀ = iteratedDeriv k f s₀ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [iteratedDeriv_succ', iteratedDeriv_succ']
  have hdeq : deriv (fun w : ℂ ↦ f w - c) = deriv f := funext fun w ↦ deriv_sub_const c
  rw [hdeq]

private lemma cauchy_phi0_sphere_bound {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} {χ : GlobalNumberFields.RayClassCharacter 𝔪}
    {T C_loc Cγ η γ : ℝ} (hT : 1 ≤ T)
    (hM2 : 2 ≤ (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
      (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) * T ^ Module.finrank ℚ K)
    {d : AnalyticLFunctionData}
    (hspec : HeckeTateDataSpec K (PrimitiveRayClassCharacter.of χ) d)
    (hCγ : 0 < Cγ)
    (hGam : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 →
      ‖logDeriv d.gammaFactor s‖ ≤ Cγ * (d.degree : ℝ) * Real.log (|s.im| + 3))
    (hη0 : 0 < η) (hη100 : η ≤ 1 / 100) (hγ : |γ| ≤ T)
    (hnotpole : ¬ (χ = 1 ∧ |γ| ≤ 32 * η))
    {hZ : ({ρ : ℂ | analyticOrderNatAt d.entireCompletion ρ ≠ 0 ∧
      ‖ρ - (((1 + η : ℝ) : ℂ) + (γ : ℂ) * Complex.I)‖ ≤ 32 * η}).Finite}
    (hsum_inv : Summable (fun ρ : ℂ ↦ (analyticOrderNatAt d.entireCompletion ρ : ℝ) /
      ‖(((1 + η : ℝ) : ℂ) + (γ : ℂ) * Complex.I) - ρ‖ ^ 2))
    (htsum_inv : (∑' ρ : ℂ, (analyticOrderNatAt d.entireCompletion ρ : ℝ) /
      ‖(((1 + η : ℝ) : ℂ) + (γ : ℂ) * Complex.I) - ρ‖ ^ 2) ≤
      (3 / η + C_loc * Real.log ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
        (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) * T ^ Module.finrank ℚ K)) / η) :
    let s₀ : ℂ := ((1 + η : ℝ) : ℂ) + (γ : ℂ) * Complex.I
    let L : ℝ := Real.log ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
      (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) * T ^ Module.finrank ℚ K)
    let farTerm : ℂ → ℂ → ℂ := fun ρ w ↦
      if ρ ∈ hZ.toFinset then 0
      else (analyticOrderNatAt d.entireCompletion ρ : ℂ) * ((w - ρ)⁻¹ - (s₀ - ρ)⁻¹)
    let Φ₀ : ℂ → ℂ := fun w ↦
      (∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) * ((w - p)⁻¹ - (s₀ - p)⁻¹)) +
      (logDeriv d.gammaFactor w - logDeriv d.gammaFactor s₀) -
      ∑' ρ : ℂ, farTerm ρ w
    DiffContOnCl ℂ Φ₀ (ball s₀ (16 * η)) ∧
    ∀ w ∈ sphere s₀ (16 * η), ‖Φ₀ w‖ ≤ (100 + 32 * (C_loc + Cγ) * (η * L)) / η := by
  set s₀ : ℂ := ((1 + η : ℝ) : ℂ) + (γ : ℂ) * Complex.I
  set L : ℝ := Real.log ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
    (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) * T ^ Module.finrank ℚ K)
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  have hs₀_re : s₀.re = 1 + η := by simp [s₀]
  have hs₀_im : s₀.im = γ := by simp [s₀]
  set U : Set ℂ := ball s₀ (17 * η)
  have hU_open : IsOpen U := isOpen_ball
  have hU_re : ∀ w ∈ U, 1 / 2 ≤ w.re ∧ w.re ≤ 3 := by
    intro w hw
    have hdist : ‖w - s₀‖ < 17 * η := by rwa [mem_ball, dist_eq_norm] at hw
    have hre_abs : |w.re - (1 + η)| < 17 * η := by
      have := (Complex.abs_re_le_norm (w - s₀)).trans_lt hdist
      simpa [hs₀_re] using this
    exact ⟨by linarith [(abs_lt.mp hre_abs).1], by linarith [(abs_lt.mp hre_abs).2]⟩
  have hpol_avoid : ∀ p ∈ d.polarOrder.support, ∀ w ∈ U, w ≠ p := by
    intro p hp w hw heq
    subst heq
    by_cases hψ1 : (PrimitiveRayClassCharacter.of χ).character = 1
    · have hχ1 : χ = 1 := by
        rw [← PrimitiveRayClassCharacter.induced_character_of χ, hψ1, map_one]
      have hγ_gt : 32 * η < |γ| := by
        by_contra hle; push Not at hle; exact hnotpole ⟨hχ1, hle⟩
      have hp_mem : w = 0 ∨ w = 1 := by
        rw [Finsupp.mem_support_iff, hspec.2.2.2.2.2.2.1 hψ1] at hp
        by_contra hne; push Not at hne
        exact hp (by simp [hne.1, hne.2])
      rcases hp_mem with rfl | rfl
      · have := (hU_re 0 hw).1; norm_num at this
      · have hdist : ‖(1 : ℂ) - s₀‖ < 17 * η := by rwa [mem_ball, dist_eq_norm] at hw
        have him : |γ| < 17 * η := by
          have := (Complex.abs_im_le_norm ((1 : ℂ) - s₀)).trans_lt hdist
          simpa [hs₀_im] using this
        linarith
    · rw [hspec.2.2.2.2.2.1 hψ1, Finsupp.support_zero] at hp
      exact absurd hp (Finset.notMem_empty _)
  let farTerm : ℂ → ℂ → ℂ := fun ρ w ↦
    if ρ ∈ hZ.toFinset then 0
    else (analyticOrderNatAt d.entireCompletion ρ : ℂ) * ((w - ρ)⁻¹ - (s₀ - ρ)⁻¹)
  have hfar_norm_U (ρ w : ℂ) (hw : w ∈ U) :
      ‖farTerm ρ w‖ ≤ 37 * η * ((analyticOrderNatAt d.entireCompletion ρ : ℝ) / ‖s₀ - ρ‖ ^ 2) := by
    dsimp only [farTerm]
    by_cases hρZ : ρ ∈ hZ.toFinset
    · simp only [hρZ, ↓reduceIte, norm_zero]; positivity
    · simp only [hρZ, ↓reduceIte]
      by_cases hm0 : analyticOrderNatAt d.entireCompletion ρ = 0
      · simp [hm0]
      · have hgt : 32 * η < ‖ρ - s₀‖ := by
          by_contra hle; push Not at hle
          exact hρZ (hZ.mem_toFinset.mpr ⟨hm0, hle⟩)
        have hws : ‖w - s₀‖ < 17 * η := by rwa [mem_ball, dist_eq_norm] at hw
        have hsρ_pos : 0 < ‖s₀ - ρ‖ := by rw [norm_sub_rev]; linarith
        have hwρ_ge : (15 / 32 : ℝ) * ‖s₀ - ρ‖ ≤ ‖w - ρ‖ := by
          have htri : ‖ρ - s₀‖ ≤ ‖ρ - w‖ + ‖w - s₀‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (ρ - w) (w - s₀)
          rw [norm_sub_rev ρ s₀, norm_sub_rev ρ w] at htri
          rw [norm_sub_rev] at hgt
          linarith
        have hwρ_pos : 0 < ‖w - ρ‖ := lt_of_lt_of_le (by positivity) hwρ_ge
        have hsub_inv : (w - ρ)⁻¹ - (s₀ - ρ)⁻¹ = -(w - s₀) / ((w - ρ) * (s₀ - ρ)) := by
          have h1 : w - ρ ≠ 0 := norm_ne_zero_iff.mp hwρ_pos.ne'
          have h2 : s₀ - ρ ≠ 0 := norm_ne_zero_iff.mp hsρ_pos.ne'
          field_simp [h1, h2]; ring
        rw [hsub_inv, norm_mul, Complex.norm_natCast, norm_div, norm_neg, norm_mul]
        calc (analyticOrderNatAt d.entireCompletion ρ : ℝ) * (‖w - s₀‖ / (‖w - ρ‖ * ‖s₀ - ρ‖))
            ≤ (analyticOrderNatAt d.entireCompletion ρ : ℝ) *
                ((17 * η) / (((15 / 32 : ℝ) * ‖s₀ - ρ‖) * ‖s₀ - ρ‖)) := by
              gcongr
          _ = (17 * 32 / 15 : ℝ) * η *
                ((analyticOrderNatAt d.entireCompletion ρ : ℝ) / ‖s₀ - ρ‖ ^ 2) := by ring
          _ ≤ 37 * η * ((analyticOrderNatAt d.entireCompletion ρ : ℝ) / ‖s₀ - ρ‖ ^ 2) := by
              have hnum : (17 * 32 / 15 : ℝ) ≤ 37 := by norm_num
              gcongr
  have hfar_diff_term (ρ : ℂ) : DifferentiableOn ℂ (farTerm ρ) U := by
    dsimp only [farTerm]
    by_cases hρZ : ρ ∈ hZ.toFinset
    · simp only [hρZ, ↓reduceIte]; exact differentiableOn_const 0
    · simp only [hρZ, ↓reduceIte]
      by_cases hm0 : analyticOrderNatAt d.entireCompletion ρ = 0
      · simp only [hm0, Nat.cast_zero, zero_mul]; exact differentiableOn_const 0
      · have hgt : 32 * η < ‖ρ - s₀‖ := by
          by_contra hle; push Not at hle
          exact hρZ (hZ.mem_toFinset.mpr ⟨hm0, hle⟩)
        refine (differentiableOn_const _).mul
          (((differentiableOn_id.sub (differentiableOn_const ρ)).inv fun w hw ↦ ?_).sub
            (differentiableOn_const _))
        have hws : ‖w - s₀‖ < 17 * η := by rwa [mem_ball, dist_eq_norm] at hw
        intro h0
        have h1 : w = ρ := sub_eq_zero.mp h0
        subst h1; linarith
  let Φ₀ : ℂ → ℂ := fun w ↦
    (∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) * ((w - p)⁻¹ - (s₀ - p)⁻¹)) +
    (logDeriv d.gammaFactor w - logDeriv d.gammaFactor s₀) -
    ∑' ρ : ℂ, farTerm ρ w
  have hΦ_diff_U : DifferentiableOn ℂ Φ₀ U := by
    have h1 : DifferentiableOn ℂ (fun w : ℂ ↦
        ∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) * ((w - p)⁻¹ - (s₀ - p)⁻¹)) U :=
      DifferentiableOn.fun_sum fun p hp ↦ (differentiableOn_const _).mul
        (((differentiableOn_id.sub (differentiableOn_const p)).inv fun w hw ↦
          sub_ne_zero.mpr (hpol_avoid p hp w hw)).sub (differentiableOn_const _))
    have h2_raw : DifferentiableOn ℂ (fun w : ℂ ↦ logDeriv d.gammaFactor w) U := by
      intro w hw
      have hγ_ne : d.gammaFactor w ≠ 0 :=
        gammaFactor_ne_zero_of_re_pos hspec.2.2.2.1 hspec.2.2.2.2.1 (by linarith [(hU_re w hw).1])
      have han := d.analyticAt_gammaFactor hγ_ne
      exact (han.deriv.differentiableAt.div han.differentiableAt hγ_ne).differentiableWithinAt
    have h2 : DifferentiableOn ℂ (fun w : ℂ ↦
        logDeriv d.gammaFactor w - logDeriv d.gammaFactor s₀) U :=
      h2_raw.sub (differentiableOn_const _)
    have h3 : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' ρ : ℂ, farTerm ρ w) U :=
      Complex.differentiableOn_tsum_of_summable_norm (hsum_inv.mul_left (37 * η))
        hfar_diff_term hU_open hfar_norm_U
    exact (h1.add h2).sub h3
  have hcl_sub : closure (ball s₀ (16 * η)) ⊆ U := by
    rw [closure_ball s₀ (by positivity : (16 * η) ≠ 0)]
    exact closedBall_subset_ball (by linarith)
  refine ⟨⟨hΦ_diff_U.mono (ball_subset_ball (by linarith)),
    hΦ_diff_U.continuousOn.mono hcl_sub⟩, fun w hw ↦ ?_⟩
  have hw_dist : ‖w - s₀‖ = 16 * η := by rwa [mem_sphere_iff_norm] at hw
  have hw_U : w ∈ U := by rw [mem_ball, dist_eq_norm, hw_dist]; linarith
  have hpol_bd : ‖∑ p ∈ d.polarOrder.support,
      (d.polarOrder p : ℂ) * ((w - p)⁻¹ - (s₀ - p)⁻¹)‖ ≤ 4 / η := by
    by_cases hψ1 : (PrimitiveRayClassCharacter.of χ).character = 1
    · have hχ1 : χ = 1 := by
        rw [← PrimitiveRayClassCharacter.induced_character_of χ, hψ1, map_one]
      have hγ_gt : 32 * η < |γ| := by
        by_contra hle; push Not at hle; exact hnotpole ⟨hχ1, hle⟩
      have hp1 := hspec.2.2.2.2.2.2.1 hψ1
      have hsupp : d.polarOrder.support = {0, 1} := by
        ext z; simp only [Finsupp.mem_support_iff, hp1, add_apply,
          Finset.mem_insert, Finset.mem_singleton]
        by_cases hz0 : z = 0
        · subst hz0; simp
        · by_cases hz1 : z = 1
          · subst hz1; simp
          · simp [hz0, hz1]
      rw [hsupp, Finset.sum_pair (by norm_num : (0 : ℂ) ≠ 1)]
      have hp0_v : d.polarOrder 0 = 1 := by rw [hp1]; simp
      have hp1_v : d.polarOrder 1 = 1 := by rw [hp1]; simp
      rw [hp0_v, hp1_v, Nat.cast_one, one_mul, one_mul, sub_zero, sub_zero]
      have hw0 : (1 / 2 : ℝ) ≤ ‖w‖ := by
        calc (1 / 2 : ℝ) ≤ w.re := (hU_re w hw_U).1
          _ ≤ |w.re| := le_abs_self _
          _ ≤ ‖w‖ := Complex.abs_re_le_norm w
      have hs0_n : (1 : ℝ) ≤ ‖s₀‖ := by
        calc (1 : ℝ) ≤ s₀.re := by linarith
          _ ≤ |s₀.re| := le_abs_self _
          _ ≤ ‖s₀‖ := Complex.abs_re_le_norm s₀
      have hs1_n : 32 * η ≤ ‖s₀ - 1‖ := by
        have him : (s₀ - 1).im = γ := by simp [hs₀_im]
        calc 32 * η ≤ |γ| := hγ_gt.le
          _ = |(s₀ - 1).im| := by rw [him]
          _ ≤ ‖s₀ - 1‖ := Complex.abs_im_le_norm _
      have hw1_n : 16 * η ≤ ‖w - 1‖ := by
        have htri : ‖s₀ - 1‖ ≤ ‖s₀ - w‖ + ‖w - 1‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (s₀ - w) (w - 1)
        rw [norm_sub_rev s₀ w, hw_dist] at htri; linarith
      have ht1 : ‖w⁻¹ - s₀⁻¹‖ ≤ 3 := by
        calc ‖w⁻¹ - s₀⁻¹‖ ≤ ‖w⁻¹‖ + ‖s₀⁻¹‖ := norm_sub_le _ _
          _ = ‖w‖⁻¹ + ‖s₀‖⁻¹ := by rw [norm_inv, norm_inv]
          _ ≤ (1 / 2 : ℝ)⁻¹ + (1 : ℝ)⁻¹ := add_le_add (inv_anti₀ (by norm_num) hw0)
              (inv_anti₀ zero_lt_one hs0_n)
          _ = 3 := by norm_num
      have ht2 : ‖(w - 1)⁻¹ - (s₀ - 1)⁻¹‖ ≤ 1 / (16 * η) + 1 / (32 * η) := by
        calc ‖(w - 1)⁻¹ - (s₀ - 1)⁻¹‖ ≤ ‖(w - 1)⁻¹‖ + ‖(s₀ - 1)⁻¹‖ := norm_sub_le _ _
          _ = ‖w - 1‖⁻¹ + ‖s₀ - 1‖⁻¹ := by rw [norm_inv, norm_inv]
          _ ≤ (16 * η)⁻¹ + (32 * η)⁻¹ := add_le_add (inv_anti₀ (by positivity) hw1_n)
              (inv_anti₀ (by positivity) hs1_n)
          _ = 1 / (16 * η) + 1 / (32 * η) := by rw [one_div, one_div]
      have h3_le : (3 : ℝ) ≤ 3 / η := by rw [le_div_iff₀ hη0]; nlinarith
      have h16_le : 1 / (16 * η) + 1 / (32 * η) ≤ 1 / η := by
        rw [show 1 / (16 * η) + 1 / (32 * η) = (3 / 32) / η by field_simp [hη0.ne']; ring]
        exact div_le_div_of_nonneg_right (by norm_num) hη0.le
      have h4eq : 3 / η + 1 / η = 4 / η := by ring
      exact (norm_add_le _ _).trans (by linarith)
    · rw [hspec.2.2.2.2.2.1 hψ1, Finsupp.support_zero, Finset.sum_empty, norm_zero]
      positivity
  have hgam_bd : ‖logDeriv d.gammaFactor w - logDeriv d.gammaFactor s₀‖ ≤ 8 * Cγ * L := by
    have hgw := hGam w (hU_re w hw_U).1 (hU_re w hw_U).2
    have hgs := hGam s₀ (by linarith) (by linarith)
    rw [hspec.1] at hgw hgs
    have hw_im : |w.im| + 3 ≤ |γ| + 4 := by
      have h1 : |w.im - γ| ≤ 16 * η := by
        have := (Complex.abs_im_le_norm (w - s₀)).trans_eq hw_dist
        simpa [hs₀_im] using this
      have h2 : |w.im| - |γ| ≤ |w.im - γ| := abs_sub_abs_le_abs_sub w.im γ
      linarith
    have hlog_w : (Module.finrank ℚ K : ℝ) * Real.log (|w.im| + 3) ≤ 4 * L :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hw_im) (Nat.cast_nonneg _)).trans
        (finrank_mul_log_add_four_le 𝔪 hT hγ hM2)
    have hlog_s : (Module.finrank ℚ K : ℝ) * Real.log (|s₀.im| + 3) ≤ 4 * L := by
      rw [hs₀_im]
      exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith))
        (Nat.cast_nonneg _)).trans (finrank_mul_log_add_four_le 𝔪 hT hγ hM2)
    calc ‖logDeriv d.gammaFactor w - logDeriv d.gammaFactor s₀‖
        ≤ ‖logDeriv d.gammaFactor w‖ + ‖logDeriv d.gammaFactor s₀‖ := norm_sub_le _ _
      _ ≤ Cγ * (Module.finrank ℚ K : ℝ) * Real.log (|w.im| + 3) +
            Cγ * (Module.finrank ℚ K : ℝ) * Real.log (|s₀.im| + 3) := add_le_add hgw hgs
      _ = Cγ * ((Module.finrank ℚ K : ℝ) * Real.log (|w.im| + 3)) +
            Cγ * ((Module.finrank ℚ K : ℝ) * Real.log (|s₀.im| + 3)) := by ring
      _ ≤ Cγ * (4 * L) + Cγ * (4 * L) :=
          add_le_add (mul_le_mul_of_nonneg_left hlog_w hCγ.le)
            (mul_le_mul_of_nonneg_left hlog_s hCγ.le)
      _ = 8 * Cγ * L := by ring
  have hfar_bd : ‖∑' ρ : ℂ, farTerm ρ w‖ ≤ (96 + 32 * C_loc * (η * L)) / η := by
    have hpt_sph (ρ : ℂ) : ‖farTerm ρ w‖ ≤
        32 * η * ((analyticOrderNatAt d.entireCompletion ρ : ℝ) / ‖s₀ - ρ‖ ^ 2) := by
      dsimp only [farTerm]
      by_cases hρZ : ρ ∈ hZ.toFinset
      · simp only [hρZ, ↓reduceIte, norm_zero]; positivity
      · simp only [hρZ, ↓reduceIte]
        by_cases hm0 : analyticOrderNatAt d.entireCompletion ρ = 0
        · simp [hm0]
        · have hgt : 32 * η < ‖ρ - s₀‖ := by
            by_contra hle; push Not at hle
            exact hρZ (hZ.mem_toFinset.mpr ⟨hm0, hle⟩)
          have hsρ_pos : 0 < ‖s₀ - ρ‖ := by rw [norm_sub_rev]; linarith
          have hwρ_ge : (1 / 2 : ℝ) * ‖s₀ - ρ‖ ≤ ‖w - ρ‖ := by
            have htri : ‖ρ - s₀‖ ≤ ‖ρ - w‖ + ‖w - s₀‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (ρ - w) (w - s₀)
            rw [norm_sub_rev ρ s₀, norm_sub_rev ρ w, hw_dist] at htri
            rw [norm_sub_rev] at hgt
            linarith
          have hwρ_pos : 0 < ‖w - ρ‖ := lt_of_lt_of_le (by positivity) hwρ_ge
          have hsub_inv : (w - ρ)⁻¹ - (s₀ - ρ)⁻¹ = -(w - s₀) / ((w - ρ) * (s₀ - ρ)) := by
            have h1 : w - ρ ≠ 0 := norm_ne_zero_iff.mp hwρ_pos.ne'
            have h2 : s₀ - ρ ≠ 0 := norm_ne_zero_iff.mp hsρ_pos.ne'
            field_simp [h1, h2]; ring
          rw [hsub_inv, norm_mul, Complex.norm_natCast, norm_div, norm_neg, norm_mul, hw_dist]
          calc (analyticOrderNatAt d.entireCompletion ρ : ℝ) *
                ((16 * η) / (‖w - ρ‖ * ‖s₀ - ρ‖))
              ≤ (analyticOrderNatAt d.entireCompletion ρ : ℝ) *
                  ((16 * η) / (((1 / 2 : ℝ) * ‖s₀ - ρ‖) * ‖s₀ - ρ‖)) := by
                gcongr
            _ = 32 * η * ((analyticOrderNatAt d.entireCompletion ρ : ℝ) / ‖s₀ - ρ‖ ^ 2) := by
                ring
    have hsum_f : Summable (fun ρ : ℂ ↦ ‖farTerm ρ w‖) :=
      (hsum_inv.mul_left (32 * η)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt_sph
    calc ‖∑' ρ : ℂ, farTerm ρ w‖
        ≤ ∑' ρ : ℂ, ‖farTerm ρ w‖ := norm_tsum_le_tsum_norm hsum_f
      _ ≤ ∑' ρ : ℂ, 32 * η * ((analyticOrderNatAt d.entireCompletion ρ : ℝ) / ‖s₀ - ρ‖ ^ 2) :=
          hsum_f.tsum_le_tsum hpt_sph (hsum_inv.mul_left (32 * η))
      _ = 32 * η * ∑' ρ : ℂ, (analyticOrderNatAt d.entireCompletion ρ : ℝ) / ‖s₀ - ρ‖ ^ 2 :=
          tsum_mul_left
      _ ≤ 32 * η * ((3 / η + C_loc * L) / η) :=
          mul_le_mul_of_nonneg_left htsum_inv (by positivity)
      _ = (96 + 32 * C_loc * (η * L)) / η := by field_simp [hη0.ne']; ring
  have htri : ‖Φ₀ w‖ ≤ ‖∑ p ∈ d.polarOrder.support,
        (d.polarOrder p : ℂ) * ((w - p)⁻¹ - (s₀ - p)⁻¹)‖ +
      ‖logDeriv d.gammaFactor w - logDeriv d.gammaFactor s₀‖ +
      ‖∑' ρ : ℂ, farTerm ρ w‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hgam_div : 8 * Cγ * L = (8 * Cγ * (η * L)) / η := by field_simp [hη0.ne']
  have hsum_le : 4 / η + 8 * Cγ * L + (96 + 32 * C_loc * (η * L)) / η ≤
      (100 + 32 * (C_loc + Cγ) * (η * L)) / η := by
    rw [hgam_div, ← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hη0.le
    nlinarith [mul_pos hη0 hL_pos, hCγ]
  linarith

/-- **Cauchy near-zero higher-derivative approximation**: at `s₀ = 1 + η + i γ` (with
`0 < η ≤ 1/100`, `|γ| ≤ T`, and avoiding `χ = 1 ∧ |γ| ≤ 32 η`), the normalized `k`-th derivative of
`-logDeriv L(ψ, ·)` at `s₀` equals minus the finite power sum over zeros in `‖ρ - s₀‖ ≤ 32 η`,
up to `2 * (100 + 32 * C_loc * (η * L)) * (1 / 8) ^ k`. -/
theorem cauchy_iteratedDeriv_near_zeros_bound :
    ∃ C_loc : ℝ, 1 ≤ C_loc ∧
      ∀ (K : Type) [Field K] [NumberField K] (𝔪 : GlobalNumberFields.Modulus K)
        (χ : GlobalNumberFields.RayClassCharacter 𝔪) (T : ℝ),
        1 ≤ T →
        2 ≤ (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
          (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) * T ^ Module.finrank ℚ K →
        ∀ (d : AnalyticLFunctionData),
          HeckeTateDataSpec K (PrimitiveRayClassCharacter.of χ) d →
          ∀ {η γ : ℝ}, 0 < η → η ≤ 1 / 100 → |γ| ≤ T →
          ¬ (χ = 1 ∧ |γ| ≤ 32 * η) →
          let L := Real.log ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
            (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) * T ^ Module.finrank ℚ K)
          let s₀ : ℂ := ((1 + η : ℝ) : ℂ) + (γ : ℂ) * Complex.I
          let Z : Set ℂ := {ρ : ℂ | analyticOrderNatAt d.entireCompletion ρ ≠ 0 ∧
            ‖ρ - s₀‖ ≤ 32 * η}
          Z.Finite ∧
          ∀ (hZ : Z.Finite),
            (∑ ρ ∈ hZ.toFinset, (analyticOrderNatAt d.entireCompletion ρ : ℝ)) ≤
              15 + 165 * C_loc * (η * L) ∧
            ∀ {k : ℕ}, 1 ≤ k →
              ‖((2 * η : ℝ) : ℂ) ^ (k + 1) *
                  (((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
                    iteratedDeriv k (fun z : ℂ ↦
                      -logDeriv (LSeries (TauCeti.normCoeff K
                        (PrimitiveRayClassCharacter.of
                          χ).character.toUnitaryIdealWeight.toIdealArithmeticFunction)) z) s₀) +
                ∑ ρ ∈ hZ.toFinset, (analyticOrderNatAt d.entireCompletion ρ : ℂ) *
                  (((2 * η : ℝ) : ℂ) / (s₀ - ρ)) ^ (k + 1)‖ ≤
                2 * (100 + 32 * C_loc * (η * L)) * (1 / 8 : ℝ) ^ k := by
  obtain ⟨C_loc, hCloc1, hLoc⟩ := zeroCount_disk_and_sum_inv_sq_le
  obtain ⟨Cγ, hCγ, hGamma⟩ := norm_logDeriv_gammaFactor_le
  refine ⟨C_loc + Cγ, by linarith, fun K _ _ 𝔪 χ T hT hM2 d hspec η γ hη0 hη100 hγ hnotpole ↦ ?_⟩
  set L : ℝ := Real.log ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
    (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) * T ^ Module.finrank ℚ K)
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  set s₀ : ℂ := ((1 + η : ℝ) : ℂ) + (γ : ℂ) * Complex.I
  have hs₀_re : s₀.re = 1 + η := by simp [s₀]
  set Z : Set ℂ := {ρ : ℂ | analyticOrderNatAt d.entireCompletion ρ ≠ 0 ∧ ‖ρ - s₀‖ ≤ 32 * η}
  obtain ⟨_, _, hdisk, _, hinvsq⟩ := hLoc K 𝔪 χ T hT hM2 d hspec
  obtain ⟨hZ33_fin, hZ33_le⟩ := hdisk (R := 33 * η) (t := γ) (by positivity) (by linarith) hγ
  have hZ_sub : Z ⊆ {ρ : ℂ | analyticOrderNatAt d.entireCompletion ρ ≠ 0 ∧
      ‖ρ - (1 + (γ : ℂ) * Complex.I)‖ ≤ 33 * η} := by
    intro ρ hρ
    refine ⟨hρ.1, ?_⟩
    have hdiff : ρ - (1 + (γ : ℂ) * Complex.I) = (ρ - s₀) + (η : ℂ) := by
      dsimp only [s₀]; push_cast; ring
    rw [hdiff]
    calc ‖(ρ - s₀) + (η : ℂ)‖ ≤ ‖ρ - s₀‖ + ‖(η : ℂ)‖ := norm_add_le _ _
      _ ≤ 32 * η + η := by
        rw [Complex.norm_real, Real.norm_of_nonneg hη0.le]; linarith [hρ.2]
      _ = 33 * η := by ring
  have hZ_fin : Z.Finite := hZ33_fin.subset hZ_sub
  refine ⟨hZ_fin, fun hZ ↦ ?_⟩
  have hN_le : (∑ ρ ∈ hZ.toFinset, (analyticOrderNatAt d.entireCompletion ρ : ℝ)) ≤
      15 + 165 * (C_loc + Cγ) * (η * L) := by
    have hsub_fin : hZ.toFinset ⊆ hZ33_fin.toFinset := fun ρ hρ ↦
      hZ33_fin.mem_toFinset.mpr (hZ_sub (hZ.mem_toFinset.mp hρ))
    calc (∑ ρ ∈ hZ.toFinset, (analyticOrderNatAt d.entireCompletion ρ : ℝ))
        ≤ ∑ ρ ∈ hZ33_fin.toFinset, (analyticOrderNatAt d.entireCompletion ρ : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_fin fun _ _ _ ↦ Nat.cast_nonneg _
      _ ≤ 15 + 5 * C_loc * (33 * η) * L := hZ33_le hZ33_fin
      _ ≤ 15 + 165 * (C_loc + Cγ) * (η * L) := by nlinarith [mul_pos hη0 hL_pos, hCγ]
  refine ⟨hN_le, fun {k} hk ↦ ?_⟩
  obtain ⟨hsum_inv, htsum_inv⟩ := hinvsq (η := η) (γ := γ) (by positivity) (by linarith) hγ
  have hord := orderLE_entireCompletion_of_heckeTateSpec hspec
  have hE_diff := hspec.2.2.2.2.2.2.2.2.1.differentiable_entireCompletion
  have hE_ne0 : d.entireCompletion ≠ 0 := fun h0 ↦
    entireCompletion_ne_zero_of_one_le_re_zd hspec (by norm_num : (1 : ℝ) ≤ (2 : ℂ).re)
      (by simp [h0])
  let farTerm : ℂ → ℂ → ℂ := fun ρ w ↦
    if ρ ∈ hZ.toFinset then 0
    else (analyticOrderNatAt d.entireCompletion ρ : ℂ) * ((w - ρ)⁻¹ - (s₀ - ρ)⁻¹)
  let Φ₀ : ℂ → ℂ := fun w ↦
    (∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) * ((w - p)⁻¹ - (s₀ - p)⁻¹)) +
    (logDeriv d.gammaFactor w - logDeriv d.gammaFactor s₀) -
    ∑' ρ : ℂ, farTerm ρ w
  obtain ⟨hΦ_diff, hΦ_sphere⟩ := cauchy_phi0_sphere_bound (hZ := hZ) hT hM2 hspec hCγ
    (hGamma d hspec.2.2.2.1 hspec.2.2.2.2.1).1 hη0 hη100 hγ hnotpole hsum_inv htsum_inv
  have hΦ_eq_nhds : Φ₀ =ᶠ[𝓝 s₀] fun w ↦
      ((-logDeriv (LSeries (TauCeti.normCoeff K
        (PrimitiveRayClassCharacter.of
          χ).character.toUnitaryIdealWeight.toIdealArithmeticFunction)) w) +
        ∑ ρ ∈ hZ.toFinset, (analyticOrderNatAt d.entireCompletion ρ : ℂ) * (w - ρ)⁻¹) -
      ((-logDeriv (LSeries (TauCeti.normCoeff K
        (PrimitiveRayClassCharacter.of
          χ).character.toUnitaryIdealWeight.toIdealArithmeticFunction)) s₀) +
        ∑ ρ ∈ hZ.toFinset, (analyticOrderNatAt d.entireCompletion ρ : ℂ) * (s₀ - ρ)⁻¹) := by
    have hopen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen1.mem_nhds (by linarith : 1 < s₀.re)] with w hw
    have hne_w : d.entireCompletion w ≠ 0 := entireCompletion_ne_zero_of_one_le_re_zd hspec hw.le
    have hne_s₀ : d.entireCompletion s₀ ≠ 0 :=
      entireCompletion_ne_zero_of_one_le_re_zd hspec (by linarith)
    have hL_eq_on (z : ℂ) (hz : 1 < z.re) :
        logDeriv (lFunction d) z = logDeriv (LSeries (TauCeti.normCoeff K
          (PrimitiveRayClassCharacter.of
            χ).character.toUnitaryIdealWeight.toIdealArithmeticFunction)) z ∧
        lFunction d z ≠ 0 ∧ d.polarOrder z = 0 ∧ d.gammaFactor z ≠ 0 := by
      have hzp : d.polarOrder z = 0 := polarOrder_eq_zero_of_ne_zero_one hspec
        (fun h0 ↦ by subst h0; norm_num at hz) (fun h1 ↦ by subst h1; norm_num at hz)
      have hzγ : d.gammaFactor z ≠ 0 :=
        gammaFactor_ne_zero_of_re_pos hspec.2.2.2.1 hspec.2.2.2.2.1 (by linarith)
      have hev_z : lFunction d =ᶠ[𝓝 z] LSeries d.coeff := by
        filter_upwards [hopen1.mem_nhds hz] with u hu
        exact HasDirichletAgreement.lFunction_eq_LSeries hspec.2.2.2.2.2.2.2.1
          hspec.2.2.2.2.2.2.2.2.1 hu
          (polarOrder_eq_zero_of_ne_zero_one hspec (fun h0 ↦ by subst h0; norm_num at hu)
            (fun h1 ↦ by subst h1; norm_num at hu))
          (gammaFactor_ne_zero_of_re_pos hspec.2.2.2.1 hspec.2.2.2.2.1 (by linarith))
      have hsum_id : Summable (TauCeti.idealTerm K
          (PrimitiveRayClassCharacter.of
            χ).character.toMultiplicativeIdealWeight.toIdealArithmeticFunction z) := by
        rw [← GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight,
          ← TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
        exact TauCeti.summable_idealTerm_of_unitary_of_one_lt_re _ hz
      have hLz_ne : lFunction d z ≠ 0 := by
        rw [hev_z.eq_of_nhds, hspec.2.2.1,
          TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
          GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight]
        exact (PrimitiveRayClassCharacter.of
          χ).character.toMultiplicativeIdealWeight.LSeries_ne_zero_of_summable_idealTerm hsum_id
      refine ⟨?_, hLz_ne, hzp, hzγ⟩
      rw [logDeriv_apply, logDeriv_apply, hev_z.deriv_eq, hev_z.eq_of_nhds, hspec.2.2.1]
    obtain ⟨hLw, hLw_ne, hwp, hwγ⟩ := hL_eq_on w hw
    obtain ⟨hLs₀, hLs₀_ne, hs₀p, hs₀γ⟩ := hL_eq_on s₀ (by linarith)
    have hdec_w := logDeriv_entireCompletion_eq_add_logDeriv_lFunction
      hspec.2.2.2.2.2.2.2.2.1 hwp hwγ hLw_ne
    have hdec_s₀ := logDeriv_entireCompletion_eq_add_logDeriv_lFunction
      hspec.2.2.2.2.2.2.2.2.1 hs₀p hs₀γ hLs₀_ne
    obtain ⟨hsum_had, hsub_had⟩ := logDeriv_sub_logDeriv_hadamard_orderOne hE_diff hE_ne0 hord
      hne_w hne_s₀
    have hsplit : (∑' ρ : ℂ, (analyticOrderNatAt d.entireCompletion ρ : ℂ) *
          ((w - ρ)⁻¹ - (s₀ - ρ)⁻¹)) =
        (∑ ρ ∈ hZ.toFinset, (analyticOrderNatAt d.entireCompletion ρ : ℂ) *
          ((w - ρ)⁻¹ - (s₀ - ρ)⁻¹)) + ∑' ρ : ℂ, farTerm ρ w := by
      rw [← hsum_had.sum_add_tsum_compl (s := hZ.toFinset)]
      congr 1
      rw [← tsum_subtype_eq_of_support_subset (s := (hZ.toFinset : Set ℂ)ᶜ)
        (f := fun ρ : ℂ ↦ farTerm ρ w) (fun ρ hρ ↦ by
          simp only [Function.mem_support, farTerm] at hρ
          by_contra hmem
          rw [Set.mem_compl_iff, Finset.mem_coe, not_not] at hmem
          exact hρ (by simp [hmem]))]
      exact tsum_congr fun ρ ↦ by
        have hnot : (ρ : ℂ) ∉ hZ.toFinset := ρ.property
        dsimp only [farTerm]; rw [ite_eq_right hnot]
    have hsub_pol : (∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) / (w - p)) -
        (∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) / (s₀ - p)) =
        ∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) * ((w - p)⁻¹ - (s₀ - p)⁻¹) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_sub]
    have hsum_near : (∑ ρ ∈ hZ.toFinset, (analyticOrderNatAt d.entireCompletion ρ : ℂ) *
          ((w - ρ)⁻¹ - (s₀ - ρ)⁻¹)) =
        (∑ ρ ∈ hZ.toFinset, (analyticOrderNatAt d.entireCompletion ρ : ℂ) * (w - ρ)⁻¹) -
        (∑ ρ ∈ hZ.toFinset, (analyticOrderNatAt d.entireCompletion ρ : ℂ) * (s₀ - ρ)⁻¹) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ρ _ ↦ mul_sub _ _ _
    rw [← logDeriv_apply, ← logDeriv_apply, hdec_w, hdec_s₀, hLw, hLs₀] at hsub_had
    dsimp only [Φ₀]
    linear_combination hsub_had + hsplit - hsub_pol + hsum_near
  have hiter_eq : iteratedDeriv k Φ₀ s₀ =
      iteratedDeriv k (fun z : ℂ ↦
        -logDeriv (LSeries (TauCeti.normCoeff K
          (PrimitiveRayClassCharacter.of
            χ).character.toUnitaryIdealWeight.toIdealArithmeticFunction)) z) s₀ +
      ∑ ρ ∈ hZ.toFinset, (analyticOrderNatAt d.entireCompletion ρ : ℂ) *
        ((-1 : ℂ) ^ k * (k.factorial : ℂ) * ((s₀ - ρ)⁻¹) ^ (k + 1)) := by
    rw [hΦ_eq_nhds.iteratedDeriv_eq, iteratedDeriv_sub_const_eq hk]
    have hf1 : ContDiffAt ℂ k (fun z : ℂ ↦
        -logDeriv (LSeries (TauCeti.normCoeff K
          (PrimitiveRayClassCharacter.of
            χ).character.toUnitaryIdealWeight.toIdealArithmeticFunction)) z) s₀ := by
      have hopen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have hev : (fun z : ℂ ↦ -logDeriv (LSeries (TauCeti.normCoeff K
          (PrimitiveRayClassCharacter.of
            χ).character.toUnitaryIdealWeight.toIdealArithmeticFunction)) z) =ᶠ[𝓝 s₀]
          (fun z : ℂ ↦ -logDeriv (lFunction d) z) := by
        filter_upwards [hopen1.mem_nhds (by linarith : 1 < s₀.re)] with z hz
        have hev_z : lFunction d =ᶠ[𝓝 z] LSeries d.coeff := by
          filter_upwards [hopen1.mem_nhds hz] with u hu
          exact HasDirichletAgreement.lFunction_eq_LSeries hspec.2.2.2.2.2.2.2.1
            hspec.2.2.2.2.2.2.2.2.1 hu
            (polarOrder_eq_zero_of_ne_zero_one hspec (fun h0 ↦ by subst h0; norm_num at hu)
              (fun h1 ↦ by subst h1; norm_num at hu))
            (gammaFactor_ne_zero_of_re_pos hspec.2.2.2.1 hspec.2.2.2.2.1 (by linarith))
        rw [logDeriv_apply, logDeriv_apply, hev_z.deriv_eq, hev_z.eq_of_nhds, hspec.2.2.1]
      have hL_an : AnalyticAt ℂ (lFunction d) s₀ :=
        HasMeromorphicContinuation.analyticAt_lFunction_of_polarOrder_eq_zero
          hspec.2.2.2.2.2.2.2.2.1
          (polarOrder_eq_zero_of_ne_zero_one hspec
            (fun h0 ↦ by have := congrArg Complex.re h0; rw [hs₀_re, zero_re] at this; linarith)
            (fun h1 ↦ by have := congrArg Complex.re h1; rw [hs₀_re, one_re] at this; linarith))
      have hLs₀_ne : lFunction d s₀ ≠ 0 := by
        have hsum_id : Summable (TauCeti.idealTerm K
            (PrimitiveRayClassCharacter.of
              χ).character.toMultiplicativeIdealWeight.toIdealArithmeticFunction s₀) := by
          rw [← GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight,
            ← TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
          exact TauCeti.summable_idealTerm_of_unitary_of_one_lt_re _ (by linarith)
        rw [HasDirichletAgreement.lFunction_eq_LSeries hspec.2.2.2.2.2.2.2.1
            hspec.2.2.2.2.2.2.2.2.1 (by linarith)
          (polarOrder_eq_zero_of_ne_zero_one hspec
            (fun h0 ↦ by have := congrArg Complex.re h0; rw [hs₀_re, zero_re] at this; linarith)
            (fun h1 ↦ by have := congrArg Complex.re h1; rw [hs₀_re, one_re] at this; linarith))
          (gammaFactor_ne_zero_of_re_pos hspec.2.2.2.1 hspec.2.2.2.2.1 (by linarith)),
          hspec.2.2.1, TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
          GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight]
        exact (PrimitiveRayClassCharacter.of
          χ).character.toMultiplicativeIdealWeight.LSeries_ne_zero_of_summable_idealTerm hsum_id
      exact ((hL_an.deriv.div hL_an hLs₀_ne).neg.contDiffAt.of_le le_top).congr_of_eventuallyEq hev
    have hf2_term (ρ : ℂ) (hρ : ρ ∈ hZ.toFinset) :
        ContDiffAt ℂ k (fun z : ℂ ↦
          (analyticOrderNatAt d.entireCompletion ρ : ℂ) * (z - ρ)⁻¹) s₀ := by
      have hρ_ne : s₀ ≠ ρ := by
        intro heq; subst heq
        have hm := (hZ.mem_toFinset.mp hρ).1
        exact hm (by
          rw [analyticOrderNatAt,
            (hE_diff.analyticAt s₀).analyticOrderAt_eq_zero.mpr
              (entireCompletion_ne_zero_of_one_le_re_zd hspec (by linarith))]; simp)
      exact contDiffAt_const.mul
        ((contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.mpr hρ_ne))
    have hf2 : ContDiffAt ℂ k (fun z : ℂ ↦
        ∑ ρ ∈ hZ.toFinset, (analyticOrderNatAt d.entireCompletion ρ : ℂ) * (z - ρ)⁻¹) s₀ :=
      ContDiffAt.sum fun ρ hρ ↦ hf2_term ρ hρ
    rw [iteratedDeriv_fun_add hf1 hf2, iteratedDeriv_fun_sum fun ρ hρ ↦ hf2_term ρ hρ]
    congr 1
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    have hρ_ne : s₀ ≠ ρ := by
      intro heq; subst heq
      have hm := (hZ.mem_toFinset.mp hρ).1
      exact hm (by
        rw [analyticOrderNatAt,
          (hE_diff.analyticAt s₀).analyticOrderAt_eq_zero.mpr
            (entireCompletion_ne_zero_of_one_le_re_zd hspec (by linarith))]; simp)
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_inv_sub_eq ρ k s₀ hρ_ne]
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
    (by positivity : 0 < 16 * η) hΦ_diff hΦ_sphere
  have hscaled : ((2 * η : ℝ) : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
        iteratedDeriv k Φ₀ s₀) =
      ((2 * η : ℝ) : ℂ) ^ (k + 1) *
        (((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
          iteratedDeriv k (fun z : ℂ ↦
            -logDeriv (LSeries (TauCeti.normCoeff K
              (PrimitiveRayClassCharacter.of
                χ).character.toUnitaryIdealWeight.toIdealArithmeticFunction)) z) s₀) +
      ∑ ρ ∈ hZ.toFinset, (analyticOrderNatAt d.entireCompletion ρ : ℂ) *
        (((2 * η : ℝ) : ℂ) / (s₀ - ρ)) ^ (k + 1) := by
    rw [hiter_eq, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hneg : ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    conv_rhs => rw [div_eq_mul_inv, mul_pow]
    calc ((2 * η : ℝ) : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
          ((analyticOrderNatAt d.entireCompletion ρ : ℂ) *
            ((-1 : ℂ) ^ k * (k.factorial : ℂ) * ((s₀ - ρ)⁻¹) ^ (k + 1))))
        = (analyticOrderNatAt d.entireCompletion ρ : ℂ) *
            (((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * ((k.factorial : ℂ) / (k.factorial : ℂ))) *
            (((2 * η : ℝ) : ℂ) ^ (k + 1) * ((s₀ - ρ)⁻¹) ^ (k + 1)) := by ring
      _ = _ := by rw [hneg, div_self hfac_ne, mul_one, mul_one]
  rw [← hscaled, norm_mul, norm_mul, norm_pow, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * η)]
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  calc (2 * η) ^ (k + 1) * (1 / (k.factorial : ℝ) * ‖iteratedDeriv k Φ₀ s₀‖)
      ≤ (2 * η) ^ (k + 1) * (1 / (k.factorial : ℝ) *
          ((k.factorial : ℝ) * ((100 + 32 * (C_loc + Cγ) * (η * L)) / η) / (16 * η) ^ k)) := by
        gcongr
    _ = 2 * (100 + 32 * (C_loc + Cγ) * (η * L)) * (1 / 8 : ℝ) ^ k := by
        rw [pow_succ, mul_pow, mul_pow, one_div_pow]
        field_simp [hfac_pos.ne', hη0.ne']
        rw [show (16 : ℝ) ^ k = (2 : ℝ) ^ k * (8 : ℝ) ^ k by rw [← mul_pow]; norm_num]

end TauCeti.LFunctions
