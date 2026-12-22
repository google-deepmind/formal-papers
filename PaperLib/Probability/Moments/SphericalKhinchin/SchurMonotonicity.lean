/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Convex.Majorization
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Probability.Moments.SphericalKhinchin.TwoSphereDerivative

/-!
# Pairwise Robin Hood Monotonicity and Schur Concavity/Convexity on Spheres

This module establishes pairwise Robin Hood monotonicity, sign-flip and permutation invariance, and
full Schur concavity ($p \ge 2$, $d \ge 2$) and Schur convexity ($1 \le q \le 2$, $d \ge 3$) for
linear combinations of independent uniformly distributed unit-sphere vectors, building on the
dimension-shifting two-sphere derivative identity in `TwoSphereDerivative`.

## Main declarations

* `ProbabilityTheory.integral_two_sphere_rpow_le_of_robinHood`,
  `ProbabilityTheory.integral_two_sphere_rpow_ge_of_robinHood`: pairwise Robin Hood monotonicity
  for $p \ge 2$ ($d \ge 2$) and $1 \le q \le 2$ ($d \ge 3$).
* `ProbabilityTheory.integral_rpow_norm_sum_smul_abs_eq`,
  `ProbabilityTheory.integral_rpow_norm_sum_smul_comp_perm`: sign-flip and permutation invariance
  for linear combinations of independent uniform sphere vectors.
* `ProbabilityTheory.integral_rpow_norm_sum_smul_le_of_majorizedBy`,
  `ProbabilityTheory.integral_rpow_norm_sum_smul_ge_of_majorizedBy`: Baernstein--Culverhouse
  Schur concavity ($p \ge 2$, $d \ge 2$) and Schur convexity ($1 \le q \le 2$, $d \ge 3$) on
  spheres.

## References

* Jacek Jakimiuk, Colin Tang, Tomasz Tkocz, *Khinchin inequalities for uniforms on spheres with
  a deficit*, arXiv:2506.22040 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module ProbabilityTheory Set
open TauCeti.Probability
open TauCeti (isAntitoneRobinHoodStep_iff robinHood robinHood_apply_left robinHood_apply_right
  robinHood_apply_of_ne)
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Pairwise Robin Hood Monotonicity -/

section PairwiseRobinHood

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma abs_inner_sphere_le_one (u e : sphere (0 : E) 1) :
    |⟪(u : E), (e : E)⟫| ≤ 1 := by
  have h := abs_real_inner_le_norm (u : E) (e : E)
  rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere e, mul_one] at h
  exact h

private lemma prod_le_of_robinHood {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : a₁ ≥ b₁) (hb : b₁ ≥ b₂)
    (hb₂ : b₂ ≥ a₂) (ha₂ : 0 ≤ a₂) (hsum : a₁ ^ 2 + a₂ ^ 2 = b₁ ^ 2 + b₂ ^ 2) :
    a₁ * a₂ ≤ b₁ * b₂ := by
  have h1 : 0 ≤ a₁ ^ 2 - b₁ ^ 2 := by nlinarith
  have h3 : 0 ≤ (a₁ ^ 2 - b₁ ^ 2) * (b₁ ^ 2 - a₂ ^ 2) :=
    mul_nonneg h1 (by nlinarith)
  have hsq : a₁ ^ 2 * a₂ ^ 2 ≤ b₁ ^ 2 * b₂ ^ 2 := by
    have hb2_sq : b₂ ^ 2 = a₁ ^ 2 + a₂ ^ 2 - b₁ ^ 2 := by linarith
    have hid : b₁ ^ 2 * b₂ ^ 2 - a₁ ^ 2 * a₂ ^ 2 =
        (a₁ ^ 2 - b₁ ^ 2) * (b₁ ^ 2 - a₂ ^ 2) := by
      rw [hb2_sq]; ring
    linarith
  have hab_nn : 0 ≤ b₁ * b₂ := mul_nonneg (by linarith) (by linarith)
  nlinarith [sq_nonneg (b₁ * b₂ - a₁ * a₂)]

private lemma two_sphere_regRadialPow_mono_of_sign {r δ a₁ a₂ b₁ b₂ : ℝ}
    (hd : 2 ≤ finrank ℝ E) (v : E) (hδ : 0 < δ)
    (ha₁ : a₁ ≥ b₁) (hb : b₁ ≥ b₂) (hb₂ : b₂ ≥ a₂) (ha₂ : 0 ≤ a₂)
    (hsum : a₁ ^ 2 + a₂ ^ 2 = b₁ ^ 2 + b₂ ^ 2)
    (hsign : ∀ w > 0, 0 ≤ iteratedDeriv 2 (shiftedSphereRegMoment v r δ) w) :
    ∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
        (‖v + a₁ • (ξ₁ : E) + a₂ • (ξ₂ : E)‖ ^ 2 + δ) ^ (r / 2)
          ∂uniformSphereMeasure E ∂uniformSphereMeasure E ≤
      ∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
        (‖v + b₁ • (ξ₁ : E) + b₂ • (ξ₂ : E)‖ ^ 2 + δ) ^ (r / 2)
          ∂uniformSphereMeasure E ∂uniformSphereMeasure E := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨x0, hx0⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1)).mpr zero_le_one
  let e : sphere (0 : E) 1 := ⟨x0, hx0⟩
  rw [integral_two_sphere_regRadialPow_eq hd e v hδ a₁ a₂,
    integral_two_sphere_regRadialPow_eq hd e v hδ b₁ b₂, ← hsum]
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg a₁) (sq_nonneg a₂)) with h0 | hσ2_pos
  · have ha1_0 : a₁ = 0 := by nlinarith [sq_nonneg a₁, sq_nonneg a₂]
    have ha2_0 : a₂ = 0 := by nlinarith [sq_nonneg a₁, sq_nonneg a₂]
    have hb1_0 : b₁ = 0 := by nlinarith [sq_nonneg b₁, sq_nonneg b₂]
    have hb2_0 : b₂ = 0 := by nlinarith [sq_nonneg b₁, sq_nonneg b₂]
    simp [ha1_0, ha2_0, hb1_0, hb2_0]
  set σ := Real.sqrt (a₁ ^ 2 + a₂ ^ 2)
  have hσ_sq : σ ^ 2 = a₁ ^ 2 + a₂ ^ 2 := Real.sq_sqrt hσ2_pos.le
  set s₁ := a₁ * a₂
  set s₂ := b₁ * b₂
  have hs₁ : 0 ≤ s₁ := mul_nonneg (by linarith) ha₂
  have hs₁₂ : s₁ ≤ s₂ := prod_le_of_robinHood ha₁ hb hb₂ ha₂ hsum
  have hs₂_le : 2 * s₂ ≤ σ ^ 2 := by rw [hσ_sq, hsum]; nlinarith [sq_nonneg (b₁ - b₂)]
  set d := finrank ℝ E
  let E' := EuclideanSpace ℝ (Fin (d + 2))
  have hE' : finrank ℝ E' = d + 2 := finrank_euclideanSpace_fin
  have : Nontrivial E' := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨x0', hx0'⟩ := (NormedSpace.sphere_nonempty (E := E') (x := 0) (r := 1)).mpr zero_le_one
  let e' : sphere (0 : E') 1 := ⟨x0', hx0'⟩
  let h : ℝ → ℝ := fun s ↦ ∫ θ : sphere (0 : E) 1,
    shiftedSphereRegMoment v r δ (σ ^ 2 + 2 * s * ⟪(θ : E), (e : E)⟫) ∂uniformSphereMeasure E
  have hh_cont : Continuous h := by
    have hc : Continuous (fun (s : ℝ) (θ : sphere (0 : E) 1) ↦
        shiftedSphereRegMoment v r δ (σ ^ 2 + 2 * s * ⟪(θ : E), (e : E)⟫)).uncurry :=
      (continuous_shiftedSphereRegMoment v r hδ).comp (by fun_prop)
    have heq : h = fun s : ℝ ↦ ∫ θ in Set.univ,
        shiftedSphereRegMoment v r δ (σ ^ 2 + 2 * s * ⟪(θ : E), (e : E)⟫)
          ∂uniformSphereMeasure E := by
      ext s; rw [setIntegral_univ]
    rw [heq]
    exact continuous_parametric_integral_of_continuous hc isCompact_univ
  have hmono_lt : ∀ s₂' < σ ^ 2 / 2, s₁ ≤ s₂' → h s₁ ≤ h s₂' := by
    intro s₂' hs₂'_lt hs₁_le
    have hsub := sub_integral_shiftedSphereRegMoment_two_sphere_eq hd rfl hE' e e' v r hδ
      hs₁ hs₁_le (show 2 * s₂' < σ ^ 2 by linarith)
    have hint_nn : 0 ≤ ∫ u in s₁..s₂', (2 * u) * ∫ θ' : sphere (0 : E') 1,
        iteratedDeriv 2 (shiftedSphereRegMoment v r δ) (σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫)
          ∂uniformSphereMeasure E' := by
      refine intervalIntegral.integral_nonneg hs₁_le fun u hu ↦ ?_
      refine mul_nonneg (mul_nonneg zero_le_two (hs₁.trans hu.1)) (integral_nonneg fun θ' ↦ ?_)
      have harg_pos : 0 < σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫ := by
        have hθ' : -1 ≤ ⟪(θ' : E'), (e' : E')⟫ := (abs_le.mp (abs_inner_sphere_le_one θ' e')).1
        have hu_nn : 0 ≤ u := hs₁.trans hu.1
        nlinarith [hu.2]
      exact hsign _ harg_pos
    have hdiff_nn : 0 ≤ h s₂' - h s₁ := by
      dsimp [h]
      rw [hsub]
      exact mul_nonneg (by positivity) hint_nn
    linarith
  have hres : h s₁ ≤ h s₂ := by
    rcases eq_or_lt_of_le hs₁₂ with heq | hlt
    · rw [heq]
    · rcases lt_or_eq_of_le hs₂_le with hs₂_lt | hs₂_eq
      · exact hmono_lt s₂ (by linarith) hs₁₂
      · have hhalf : s₂ = σ ^ 2 / 2 := by linarith
        have hlim : Tendsto (fun ε : ℝ ↦ h (s₂ - ε)) (𝓝[>] 0) (𝓝 (h s₂)) := by
          have hc : ContinuousAt (fun ε : ℝ ↦ h (s₂ - ε)) 0 :=
            hh_cont.continuousAt.comp (continuousAt_const.sub continuousAt_id)
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), h s₁ ≤ h (s₂ - ε) := by
          filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hlt)] with ε hε
          exact hmono_lt (s₂ - ε) (by linarith [hε.1, hhalf]) (by linarith [hε.2])
        exact ge_of_tendsto hlim hev
  rw [← hσ_sq]
  simpa [h, s₁, s₂] using hres

private lemma two_sphere_regRadialPow_anti_of_sign {r δ a₁ a₂ b₁ b₂ : ℝ}
    (hd : 2 ≤ finrank ℝ E) (v : E) (hδ : 0 < δ)
    (ha₁ : a₁ ≥ b₁) (hb : b₁ ≥ b₂) (hb₂ : b₂ ≥ a₂) (ha₂ : 0 ≤ a₂)
    (hsum : a₁ ^ 2 + a₂ ^ 2 = b₁ ^ 2 + b₂ ^ 2)
    (hsign : ∀ w > 0, iteratedDeriv 2 (shiftedSphereRegMoment v r δ) w ≤ 0) :
    ∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
        (‖v + b₁ • (ξ₁ : E) + b₂ • (ξ₂ : E)‖ ^ 2 + δ) ^ (r / 2)
          ∂uniformSphereMeasure E ∂uniformSphereMeasure E ≤
      ∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
        (‖v + a₁ • (ξ₁ : E) + a₂ • (ξ₂ : E)‖ ^ 2 + δ) ^ (r / 2)
          ∂uniformSphereMeasure E ∂uniformSphereMeasure E := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨x0, hx0⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1)).mpr zero_le_one
  let e : sphere (0 : E) 1 := ⟨x0, hx0⟩
  rw [integral_two_sphere_regRadialPow_eq hd e v hδ a₁ a₂,
    integral_two_sphere_regRadialPow_eq hd e v hδ b₁ b₂, ← hsum]
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg a₁) (sq_nonneg a₂)) with h0 | hσ2_pos
  · have ha1_0 : a₁ = 0 := by nlinarith [sq_nonneg a₁, sq_nonneg a₂]
    have ha2_0 : a₂ = 0 := by nlinarith [sq_nonneg a₁, sq_nonneg a₂]
    have hb1_0 : b₁ = 0 := by nlinarith [sq_nonneg b₁, sq_nonneg b₂]
    have hb2_0 : b₂ = 0 := by nlinarith [sq_nonneg b₁, sq_nonneg b₂]
    simp [ha1_0, ha2_0, hb1_0, hb2_0]
  set σ := Real.sqrt (a₁ ^ 2 + a₂ ^ 2)
  have hσ_sq : σ ^ 2 = a₁ ^ 2 + a₂ ^ 2 := Real.sq_sqrt hσ2_pos.le
  set s₁ := a₁ * a₂
  set s₂ := b₁ * b₂
  have hs₁ : 0 ≤ s₁ := mul_nonneg (by linarith) ha₂
  have hs₁₂ : s₁ ≤ s₂ := prod_le_of_robinHood ha₁ hb hb₂ ha₂ hsum
  have hs₂_le : 2 * s₂ ≤ σ ^ 2 := by rw [hσ_sq, hsum]; nlinarith [sq_nonneg (b₁ - b₂)]
  set d := finrank ℝ E
  let E' := EuclideanSpace ℝ (Fin (d + 2))
  have hE' : finrank ℝ E' = d + 2 := finrank_euclideanSpace_fin
  have : Nontrivial E' := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨x0', hx0'⟩ := (NormedSpace.sphere_nonempty (E := E') (x := 0) (r := 1)).mpr zero_le_one
  let e' : sphere (0 : E') 1 := ⟨x0', hx0'⟩
  let h : ℝ → ℝ := fun s ↦ ∫ θ : sphere (0 : E) 1,
    shiftedSphereRegMoment v r δ (σ ^ 2 + 2 * s * ⟪(θ : E), (e : E)⟫) ∂uniformSphereMeasure E
  have hh_cont : Continuous h := by
    have hc : Continuous (fun (s : ℝ) (θ : sphere (0 : E) 1) ↦
        shiftedSphereRegMoment v r δ (σ ^ 2 + 2 * s * ⟪(θ : E), (e : E)⟫)).uncurry :=
      (continuous_shiftedSphereRegMoment v r hδ).comp (by fun_prop)
    have heq : h = fun s : ℝ ↦ ∫ θ in Set.univ,
        shiftedSphereRegMoment v r δ (σ ^ 2 + 2 * s * ⟪(θ : E), (e : E)⟫)
          ∂uniformSphereMeasure E := by
      ext s; rw [setIntegral_univ]
    rw [heq]
    exact continuous_parametric_integral_of_continuous hc isCompact_univ
  have hanti_lt : ∀ s₂' < σ ^ 2 / 2, s₁ ≤ s₂' → h s₂' ≤ h s₁ := by
    intro s₂' hs₂'_lt hs₁_le
    have hsub := sub_integral_shiftedSphereRegMoment_two_sphere_eq hd rfl hE' e e' v r hδ
      hs₁ hs₁_le (show 2 * s₂' < σ ^ 2 by linarith)
    have hint_np : ∫ u in s₁..s₂', (2 * u) * ∫ θ' : sphere (0 : E') 1,
        iteratedDeriv 2 (shiftedSphereRegMoment v r δ) (σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫)
          ∂uniformSphereMeasure E' ≤ 0 := by
      rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg hs₁_le fun u hu ↦ ?_
      rw [neg_nonneg]
      refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two (hs₁.trans hu.1))
        (integral_nonpos fun θ' ↦ ?_)
      have harg_pos : 0 < σ ^ 2 + 2 * u * ⟪(θ' : E'), (e' : E')⟫ := by
        have hθ' : -1 ≤ ⟪(θ' : E'), (e' : E')⟫ := (abs_le.mp (abs_inner_sphere_le_one θ' e')).1
        have hu_nn : 0 ≤ u := hs₁.trans hu.1
        nlinarith [hu.2]
      exact hsign _ harg_pos
    have hdiff_np : h s₂' - h s₁ ≤ 0 := by
      dsimp [h]
      rw [hsub]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hint_np
    linarith
  have hres : h s₂ ≤ h s₁ := by
    rcases eq_or_lt_of_le hs₁₂ with heq | hlt
    · rw [heq]
    · rcases lt_or_eq_of_le hs₂_le with hs₂_lt | hs₂_eq
      · exact hanti_lt s₂ (by linarith) hs₁₂
      · have hhalf : s₂ = σ ^ 2 / 2 := by linarith
        have hlim : Tendsto (fun ε : ℝ ↦ h (s₂ - ε)) (𝓝[>] 0) (𝓝 (h s₂)) := by
          have hc : ContinuousAt (fun ε : ℝ ↦ h (s₂ - ε)) 0 :=
            hh_cont.continuousAt.comp (continuousAt_const.sub continuousAt_id)
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), h (s₂ - ε) ≤ h s₁ := by
          filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hlt)] with ε hε
          exact hanti_lt (s₂ - ε) (by linarith [hε.1, hhalf]) (by linarith [hε.2])
        exact le_of_tendsto hlim hev
  rw [← hσ_sq]
  simpa [h, s₁, s₂] using hres

private lemma tendsto_two_sphere_regRadialPow_nhdsGT_zero (v : E) {r : ℝ} (hr : 0 ≤ r)
    (c₁ c₂ : ℝ) :
    Tendsto (fun δ : ℝ ↦ ∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
        (‖v + c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)‖ ^ 2 + δ) ^ (r / 2)
          ∂uniformSphereMeasure E ∂uniformSphereMeasure E)
      (𝓝[>] 0)
      (𝓝 (∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
        ‖v + c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)‖ ^ r
          ∂uniformSphereMeasure E ∂uniformSphereMeasure E)) := by
  let μ := uniformSphereMeasure E
  have hhr : 0 ≤ r / 2 := by positivity
  set B : ℝ := ((‖v‖ + |c₁| + |c₂|) ^ 2 + 1) ^ (r / 2)
  have hprod : (fun δ : ℝ ↦ ∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
        (‖v + c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)‖ ^ 2 + δ) ^ (r / 2) ∂μ ∂μ) =
      fun δ : ℝ ↦ ∫ p : sphere (0 : E) 1 × sphere (0 : E) 1,
        (‖v + c₁ • (p.1 : E) + c₂ • (p.2 : E)‖ ^ 2 + δ) ^ (r / 2) ∂(μ.prod μ) := by
    ext δ
    have hc : Continuous fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
        (‖v + c₁ • (p.1 : E) + c₂ • (p.2 : E)‖ ^ 2 + δ) ^ (r / 2) :=
      (((continuous_norm.comp ((continuous_const.add (continuous_const.smul
        (continuous_subtypeVal.comp continuous_fst))).add
        (continuous_const.smul (continuous_subtypeVal.comp continuous_snd)))).pow 2).add
          continuous_const).rpow_const fun _ ↦ Or.inr hhr
    exact (integral_prod _ (hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).symm
  have hprod0 : (∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
        ‖v + c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E)‖ ^ r ∂μ ∂μ) =
      ∫ p : sphere (0 : E) 1 × sphere (0 : E) 1,
        (‖v + c₁ • (p.1 : E) + c₂ • (p.2 : E)‖ ^ 2 + 0) ^ (r / 2) ∂(μ.prod μ) := by
    have hc : Continuous fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
        (‖v + c₁ • (p.1 : E) + c₂ • (p.2 : E)‖ ^ 2 + 0) ^ (r / 2) :=
      (((continuous_norm.comp ((continuous_const.add (continuous_const.smul
        (continuous_subtypeVal.comp continuous_fst))).add
        (continuous_const.smul (continuous_subtypeVal.comp continuous_snd)))).pow 2).add
          continuous_const).rpow_const fun _ ↦ Or.inr hhr
    rw [integral_prod _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    refine integral_congr_ae (ae_of_all _ fun ξ₁ ↦ integral_congr_ae (ae_of_all _ fun ξ₂ ↦ ?_))
    dsimp only
    rw [add_zero, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  rw [hprod, hprod0]
  refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ B)
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun δ _ ↦
      ((((continuous_norm.comp ((continuous_const.add (continuous_const.smul
        (continuous_subtypeVal.comp continuous_fst))).add
        (continuous_const.smul (continuous_subtypeVal.comp continuous_snd)))).pow 2).add
          continuous_const).rpow_const fun _ ↦ Or.inr hhr).aestronglyMeasurable)
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun δ hδ ↦ ae_of_all _ fun p ↦ by
      have hnn : 0 ≤ ‖v + c₁ • (p.1 : E) + c₂ • (p.2 : E)‖ ^ 2 + δ :=
        add_nonneg (sq_nonneg _) hδ.1.le
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn _)]
      refine Real.rpow_le_rpow hnn ?_ hhr
      have htri : ‖v + c₁ • (p.1 : E) + c₂ • (p.2 : E)‖ ≤ ‖v‖ + |c₁| + |c₂| := by
        calc ‖v + c₁ • (p.1 : E) + c₂ • (p.2 : E)‖
            ≤ ‖v + c₁ • (p.1 : E)‖ + ‖c₂ • (p.2 : E)‖ := norm_add_le _ _
          _ ≤ ‖v‖ + ‖c₁ • (p.1 : E)‖ + ‖c₂ • (p.2 : E)‖ := add_le_add (norm_add_le _ _) le_rfl
          _ = ‖v‖ + |c₁| + |c₂| := by
              rw [norm_smul, norm_smul, norm_eq_of_mem_sphere p.1, norm_eq_of_mem_sphere p.2,
                mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
      have hsq : ‖v + c₁ • (p.1 : E) + c₂ • (p.2 : E)‖ ^ 2 ≤ (‖v‖ + |c₁| + |c₂|) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      linarith [hδ.2])
    (integrable_const B)
    (ae_of_all _ fun p ↦
      ((continuousAt_const.add continuousAt_id).rpow_const (Or.inr hhr)).tendsto.mono_left
        nhdsWithin_le_nhds)

/-- **Pairwise Robin Hood monotonicity for $p \ge 2$, $d \ge 2$.**
If $a_1 \ge b_1 \ge b_2 \ge a_2 \ge 0$ with $a_1^2 + a_2^2 = b_1^2 + b_2^2$, then for every shift
$v \in E$,
$\mathbb{E}\|v + a_1 \xi_1 + a_2 \xi_2\|^p \le \mathbb{E}\|v + b_1 \xi_1 + b_2 \xi_2\|^p$. -/
theorem integral_two_sphere_rpow_le_of_robinHood (hd : 2 ≤ finrank ℝ E) (v : E)
    {p a₁ a₂ b₁ b₂ : ℝ} (hp2 : 2 ≤ p)
    (ha₁ : a₁ ≥ b₁) (hb : b₁ ≥ b₂) (hb₂ : b₂ ≥ a₂) (ha₂ : 0 ≤ a₂)
    (hsum : a₁ ^ 2 + a₂ ^ 2 = b₁ ^ 2 + b₂ ^ 2) :
    ∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
        ‖v + a₁ • (ξ₁ : E) + a₂ • (ξ₂ : E)‖ ^ p
          ∂uniformSphereMeasure E ∂uniformSphereMeasure E ≤
      ∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
        ‖v + b₁ • (ξ₁ : E) + b₂ • (ξ₂ : E)‖ ^ p
          ∂uniformSphereMeasure E ∂uniformSphereMeasure E := by
  have hp0 : 0 ≤ p := by linarith
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
          (‖v + a₁ • (ξ₁ : E) + a₂ • (ξ₂ : E)‖ ^ 2 + δ) ^ (p / 2)
            ∂uniformSphereMeasure E ∂uniformSphereMeasure E) ≤
        ∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
          (‖v + b₁ • (ξ₁ : E) + b₂ • (ξ₂ : E)‖ ^ 2 + δ) ^ (p / 2)
            ∂uniformSphereMeasure E ∂uniformSphereMeasure E :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦
      two_sphere_regRadialPow_mono_of_sign hd v hδ ha₁ hb hb₂ ha₂ hsum
        (fun _ hw ↦ iteratedDeriv_two_shiftedSphereRegMoment_nonneg hd v hp2 hδ hw)
  exact le_of_tendsto_of_tendsto
    (tendsto_two_sphere_regRadialPow_nhdsGT_zero v hp0 a₁ a₂)
    (tendsto_two_sphere_regRadialPow_nhdsGT_zero v hp0 b₁ b₂) hev

/-- **Pairwise Robin Hood monotonicity for $1 \le q \le 2$, $d \ge 3$.**
If $a_1 \ge b_1 \ge b_2 \ge a_2 \ge 0$ with $a_1^2 + a_2^2 = b_1^2 + b_2^2$, then for every shift
$v \in E$,
$\mathbb{E}\|v + b_1 \xi_1 + b_2 \xi_2\|^q \le \mathbb{E}\|v + a_1 \xi_1 + a_2 \xi_2\|^q$. -/
theorem integral_two_sphere_rpow_ge_of_robinHood (hd : 3 ≤ finrank ℝ E) (v : E)
    {q a₁ a₂ b₁ b₂ : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    (ha₁ : a₁ ≥ b₁) (hb : b₁ ≥ b₂) (hb₂ : b₂ ≥ a₂) (ha₂ : 0 ≤ a₂)
    (hsum : a₁ ^ 2 + a₂ ^ 2 = b₁ ^ 2 + b₂ ^ 2) :
    ∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
        ‖v + b₁ • (ξ₁ : E) + b₂ • (ξ₂ : E)‖ ^ q
          ∂uniformSphereMeasure E ∂uniformSphereMeasure E ≤
      ∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
        ‖v + a₁ • (ξ₁ : E) + a₂ • (ξ₂ : E)‖ ^ q
          ∂uniformSphereMeasure E ∂uniformSphereMeasure E := by
  have hq0 : 0 ≤ q := by linarith
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
          (‖v + b₁ • (ξ₁ : E) + b₂ • (ξ₂ : E)‖ ^ 2 + δ) ^ (q / 2)
            ∂uniformSphereMeasure E ∂uniformSphereMeasure E) ≤
        ∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
          (‖v + a₁ • (ξ₁ : E) + a₂ • (ξ₂ : E)‖ ^ 2 + δ) ^ (q / 2)
            ∂uniformSphereMeasure E ∂uniformSphereMeasure E :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦
      two_sphere_regRadialPow_anti_of_sign (by omega : 2 ≤ finrank ℝ E) v hδ ha₁ hb hb₂ ha₂ hsum
        (fun _ hw ↦ iteratedDeriv_two_shiftedSphereRegMoment_nonpos hd v hq1 hq2 hδ hw)
  exact le_of_tendsto_of_tendsto
    (tendsto_two_sphere_regRadialPow_nhdsGT_zero v hq0 b₁ b₂)
    (tendsto_two_sphere_regRadialPow_nhdsGT_zero v hq0 a₁ a₂) hev

end PairwiseRobinHood

/-! ### 4. Sign-Flip and Permutation Invariance -/

section SignAndPermInvariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma smul_mem_sphere {s : ℝ} (hs : s = 1 ∨ s = -1) (u : sphere (0 : E) 1) :
    s • (u : E) ∈ sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs]
  rcases hs with rfl | rfl <;> norm_num

omit [FiniteDimensional ℝ E] in
private def signSphereEquiv (s : ℝ) (hs : s = 1 ∨ s = -1) :
    sphere (0 : E) 1 ≃ᵐ sphere (0 : E) 1 where
  toFun u := ⟨s • (u : E), smul_mem_sphere hs u⟩
  invFun u := ⟨s • (u : E), smul_mem_sphere hs u⟩
  left_inv u := by ext; dsimp; rcases hs with rfl | rfl <;> simp
  right_inv u := by ext; dsimp; rcases hs with rfl | rfl <;> simp
  measurable_toFun :=
    ((continuous_const.smul continuous_subtypeVal).subtype_mk (smul_mem_sphere hs)).measurable
  measurable_invFun :=
    ((continuous_const.smul continuous_subtypeVal).subtype_mk (smul_mem_sphere hs)).measurable

private lemma measurePreserving_sign_uniformSphereMeasure (s : ℝ) (hs : s = 1 ∨ s = -1) :
    MeasurePreserving (signSphereEquiv (E := E) s hs)
      (uniformSphereMeasure E) (uniformSphereMeasure E) := by
  rcases hs with rfl | rfl
  · have hid : (signSphereEquiv (E := E) 1 (Or.inl rfl) : sphere (0 : E) 1 → sphere (0 : E) 1) =
        id := by
      ext u; simp [signSphereEquiv]
    rw [hid]
    exact MeasurePreserving.id _
  · let f := LinearIsometryEquiv.neg ℝ (E := E)
    let g : sphere (0 : E) 1 → sphere (0 : E) 1 := Subtype.map f fun x hx ↦ by simpa using hx
    have hg_eq :
        (signSphereEquiv (E := E) (-1) (Or.inr rfl) : sphere (0 : E) 1 → sphere (0 : E) 1) = g := by
      ext u
      simp [signSphereEquiv, g, f, Subtype.map]
    rw [hg_eq]
    exact ⟨f.continuous.measurable.subtype_map _, f.map_uniformSphereMeasure⟩

/-- **Sign-flip invariance** for sums of independent `uniformSphereMeasure E` vectors: replacing
each coefficient `a i` by `|a i|` does not change `∫ ω, ‖∑ i, a i • ξ i ω‖ ^ p ∂P`. -/
theorem integral_rpow_norm_sum_smul_abs_eq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Fin n → Ω → sphere (0 : E) 1} (hind : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) (uniformSphereMeasure E) P) (a : Fin n → ℝ) (p : ℝ) :
    ∫ ω, ‖∑ i, |a i| • (ξ i ω : E)‖ ^ p ∂P = ∫ ω, ‖∑ i, a i • (ξ i ω : E)‖ ^ p ∂P := by
  classical
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hpi := hind.hasLaw_pi hξ
  let μ := uniformSphereMeasure E
  let sgn : Fin n → ℝ := fun i ↦ if 0 ≤ a i then 1 else -1
  have hsgn : ∀ i, sgn i = 1 ∨ sgn i = -1 := fun i ↦ by
    by_cases h : 0 ≤ a i <;> simp [sgn, h]
  have ha_eq : ∀ i, |a i| = a i * sgn i := fun i ↦ by
    by_cases h : 0 ≤ a i
    · simp [sgn, h, abs_of_nonneg h]
    · simp [sgn, h, abs_of_neg (lt_of_not_ge h)]
  let e_sign : ∀ i : Fin n, sphere (0 : E) 1 ≃ᵐ sphere (0 : E) 1 :=
    fun i ↦ signSphereEquiv (sgn i) (hsgn i)
  let T : (Fin n → sphere (0 : E) 1) ≃ᵐ (Fin n → sphere (0 : E) 1) :=
    MeasurableEquiv.piCongrRight e_sign
  have hmp : MeasurePreserving T (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ μ) := by
    change MeasurePreserving (fun u i ↦ (e_sign i) (u i))
      (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ μ)
    exact measurePreserving_pi (fun _ : Fin n ↦ μ) (fun _ : Fin n ↦ μ)
      fun i ↦ measurePreserving_sign_uniformSphereMeasure (sgn i) (hsgn i)
  let F : (Fin n → sphere (0 : E) 1) → ℝ := fun u ↦ ‖∑ i, a i • (u i : E)‖ ^ p
  have hF_meas : Measurable F :=
    (continuous_norm.measurable.pow_const p).comp
      (Finset.measurable_sum _ fun i _ ↦ measurable_const.smul
        (continuous_subtypeVal.comp (continuous_apply i)).measurable)
  have h1 : (∫ ω, ‖∑ i, a i • (ξ i ω : E)‖ ^ p ∂P) =
      ∫ u : Fin n → sphere (0 : E) 1, F u ∂Measure.pi fun _ ↦ μ :=
    hpi.integral_comp (f := F) hF_meas.aestronglyMeasurable
  have h2 : (∫ ω, ‖∑ i, |a i| • (ξ i ω : E)‖ ^ p ∂P) =
      ∫ u : Fin n → sphere (0 : E) 1, F (T u) ∂Measure.pi fun _ ↦ μ := by
    have hcomp : (fun ω ↦ ‖∑ i, |a i| • (ξ i ω : E)‖ ^ p) =
        (fun u ↦ F (T u)) ∘ (fun ω i ↦ ξ i ω) := by
      ext ω
      simp only [Function.comp_apply, F]
      congr 2
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change |a i| • (ξ i ω : E) = a i • (e_sign i (ξ i ω) : E)
      dsimp [e_sign, signSphereEquiv]
      rw [ha_eq i, mul_smul]
    rw [hcomp]
    exact hpi.integral_comp (f := fun u ↦ F (T u))
      (hF_meas.comp hmp.measurable).aestronglyMeasurable
  rw [h1, h2]
  exact hmp.integral_comp' F

/-- **Permutation invariance** for sums of independent `uniformSphereMeasure E` vectors:
permuting the coefficients by `σ : Equiv.Perm (Fin n)` does not change
`∫ ω, ‖∑ i, a i • ξ i ω‖ ^ p ∂P`. -/
theorem integral_rpow_norm_sum_smul_comp_perm {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Fin n → Ω → sphere (0 : E) 1} (hind : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) (uniformSphereMeasure E) P) (a : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (p : ℝ) :
    ∫ ω, ‖∑ i, (a ∘ σ) i • (ξ i ω : E)‖ ^ p ∂P = ∫ ω, ‖∑ i, a i • (ξ i ω : E)‖ ^ p ∂P := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hpi := hind.hasLaw_pi hξ
  let μ := uniformSphereMeasure E
  let F : (Fin n → sphere (0 : E) 1) → ℝ := fun u ↦ ‖∑ i, a i • (u i : E)‖ ^ p
  have hF_meas : Measurable F :=
    (continuous_norm.measurable.pow_const p).comp
      (Finset.measurable_sum _ fun i _ ↦ measurable_const.smul
        (continuous_subtypeVal.comp (continuous_apply i)).measurable)
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ sphere (0 : E) 1) σ)
      (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ μ) :=
    measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ
  have h1 : (∫ ω, ‖∑ i, a i • (ξ i ω : E)‖ ^ p ∂P) =
      ∫ u : Fin n → sphere (0 : E) 1, F u ∂Measure.pi fun _ ↦ μ :=
    hpi.integral_comp (f := F) hF_meas.aestronglyMeasurable
  have h2 : (∫ ω, ‖∑ i, (a ∘ σ) i • (ξ i ω : E)‖ ^ p ∂P) =
      ∫ u : Fin n → sphere (0 : E) 1,
        F (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ sphere (0 : E) 1) σ u)
        ∂Measure.pi fun _ ↦ μ := by
    have hcomp : (fun ω ↦ ‖∑ i, (a ∘ σ) i • (ξ i ω : E)‖ ^ p) =
        (fun u ↦ F (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ sphere (0 : E) 1) σ u)) ∘
          (fun ω i ↦ ξ i ω) := by
      ext ω
      simp only [Function.comp_apply, F]
      congr 2
      rw [← Equiv.sum_comp σ (fun j ↦ a j •
        (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ sphere (0 : E) 1) σ
          (fun i ↦ ξ i ω) j : E))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [MeasurableEquiv.piCongrLeft_apply_apply]
    rw [hcomp]
    exact hpi.integral_comp
      (f := fun u ↦ F (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ sphere (0 : E) 1) σ u))
      (hF_meas.comp hmp.measurable).aestronglyMeasurable
  rw [h1, h2]
  exact hmp.integral_comp' F

end SignAndPermInvariance

/-! ### 5. Full Schur Concavity and Convexity on Spheres -/

section FullSchur

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_rpow_norm_sum_smul_pi {n : ℕ} (c : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun u : Fin n → sphere (0 : E) 1 ↦ ‖∑ i, c i • (u i : E)‖ ^ r)
      (Measure.pi fun _ : Fin n ↦ uniformSphereMeasure E) := by
  have hc : Continuous fun u : Fin n → sphere (0 : E) 1 ↦ ‖∑ i, c i • (u i : E)‖ ^ r := by
    fun_prop
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma sum_update_update_eq {n : ℕ} (c : Fin n → ℝ) (z : Fin n → sphere (0 : E) 1)
    {i j : Fin n} (hij : i ≠ j) (q₁ q₂ : sphere (0 : E) 1) :
    (∑ k, c k • (Function.update (Function.update z i q₁) j q₂ k : E)) =
      (∑ k ∈ (Finset.univ.erase i).erase j, c k • (z k : E)) +
        c i • (q₁ : E) + c j • (q₂ : E) := by
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) _ hj_mem]
  have h1 : Function.update (Function.update z i q₁) j q₂ i = q₁ := by
    rw [Function.update_of_ne hij, Function.update_self]
  have h2 : Function.update (Function.update z i q₁) j q₂ j = q₂ :=
    Function.update_self _ _ _
  have h3 : ∑ k ∈ (Finset.univ.erase i).erase j,
      c k • (Function.update (Function.update z i q₁) j q₂ k : E) =
      ∑ k ∈ (Finset.univ.erase i).erase j, c k • (z k : E) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [Function.update_of_ne hkj, Function.update_of_ne hki]
  rw [h1, h2, h3]
  abel

private lemma continuous_integral_two_update {n : ℕ} (c : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r)
    {i j : Fin n} (hij : i ≠ j) :
    Continuous fun z : Fin n → sphere (0 : E) 1 ↦
      ∫ q : sphere (0 : E) 1 × sphere (0 : E) 1,
        ‖∑ k, c k • (Function.update (Function.update z i q.1) j q.2 k : E)‖ ^ r
          ∂(uniformSphereMeasure E).prod (uniformSphereMeasure E) := by
  let μ := uniformSphereMeasure E
  have hrew : (fun z : Fin n → sphere (0 : E) 1 ↦ ∫ q : sphere (0 : E) 1 × sphere (0 : E) 1,
        ‖∑ k, c k • (Function.update (Function.update z i q.1) j q.2 k : E)‖ ^ r ∂μ.prod μ) =
      fun z : Fin n → sphere (0 : E) 1 ↦ ∫ q in Set.univ,
        ‖(∑ k ∈ (Finset.univ.erase i).erase j, c k • (z k : E)) +
          c i • (q.1 : E) + c j • (q.2 : E)‖ ^ r ∂μ.prod μ := by
    ext z
    rw [setIntegral_univ]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    dsimp only
    rw [sum_update_update_eq c z hij q.1 q.2]
  rw [hrew]
  refine continuous_parametric_integral_of_continuous ?_ isCompact_univ
  have h1 : Continuous fun p : (Fin n → sphere (0 : E) 1) × sphere (0 : E) 1 × sphere (0 : E) 1 ↦
      (∑ k ∈ (Finset.univ.erase i).erase j, c k • (p.1 k : E)) +
        c i • (p.2.1 : E) + c j • (p.2.2 : E) := by fun_prop
  exact (continuous_norm.rpow_const fun _ ↦ Or.inr hr).comp h1

private lemma integral_pi_rpow_step_le {n : ℕ} (hd : 2 ≤ finrank ℝ E)
    {p : ℝ} (hp2 : 2 ≤ p) {u v : Fin n → ℝ} (hstep : TauCeti.IsAntitoneRobinHoodStep u v)
    (hu0 : ∀ i, 0 ≤ u i) (hv0 : ∀ i, 0 ≤ v i) :
    ∫ ω : Fin n → sphere (0 : E) 1, ‖∑ i, Real.sqrt (u i) • (ω i : E)‖ ^ p
        ∂Measure.pi (fun _ : Fin n ↦ uniformSphereMeasure E) ≤
      ∫ ω : Fin n → sphere (0 : E) 1, ‖∑ i, Real.sqrt (v i) • (ω i : E)‖ ^ p
        ∂Measure.pi (fun _ : Fin n ↦ uniformSphereMeasure E) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hp0 : 0 ≤ p := by linarith
  rcases isAntitoneRobinHoodStep_iff.mp hstep with ⟨_, hv_anti, i, j, δ, hij, hδ0, hδ_le, hveq⟩
  subst hveq
  have hij_ne : i ≠ j := hij.ne
  let μ := uniformSphereMeasure E
  have hpi_l := TauCeti.integral_pi_eq_integral_integral_update (fun _ : Fin n ↦ μ) i j
    (integrable_rpow_norm_sum_smul_pi (fun k ↦ Real.sqrt (u k)) hp0)
  have hpi_r := TauCeti.integral_pi_eq_integral_integral_update (fun _ : Fin n ↦ μ) i j
    (integrable_rpow_norm_sum_smul_pi (fun k ↦ Real.sqrt (robinHood u i j δ k)) hp0)
  rw [hpi_l, hpi_r]
  refine integral_mono
    ((continuous_integral_two_update _ hp0 hij_ne).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((continuous_integral_two_update _ hp0 hij_ne).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    fun z ↦ ?_
  have hcont_fn : ∀ (c₁ c₂ : ℝ) (w : E), Continuous fun q : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
      ‖w + c₁ • (q.1 : E) + c₂ • (q.2 : E)‖ ^ p := fun c₁ c₂ w ↦ by fun_prop
  set w : E := ∑ k ∈ (Finset.univ.erase i).erase j, Real.sqrt (u k) • (z k : E)
  have hw_eq : (∑ k ∈ (Finset.univ.erase i).erase j,
      Real.sqrt (robinHood u i j δ k) • (z k : E)) = w := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [robinHood_apply_of_ne u hki hkj]
  have hlhs_eq : (∫ q : sphere (0 : E) 1 × sphere (0 : E) 1,
        ‖∑ k, Real.sqrt (u k) • (Function.update (Function.update z i q.1) j q.2 k : E)‖ ^ p
        ∂μ.prod μ) =
      ∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
        ‖w + Real.sqrt (u i) • (ξ₁ : E) + Real.sqrt (u j) • (ξ₂ : E)‖ ^ p ∂μ ∂μ := by
    have hcongr : (fun q : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
        ‖∑ k, Real.sqrt (u k) • (Function.update (Function.update z i q.1) j q.2 k : E)‖ ^ p) =
        fun q ↦ ‖w + Real.sqrt (u i) • (q.1 : E) + Real.sqrt (u j) • (q.2 : E)‖ ^ p := by
      ext q; rw [sum_update_update_eq _ z hij_ne q.1 q.2]
    rw [hcongr, integral_prod _ ((hcont_fn _ _ w).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  have hrhs_eq : (∫ q : sphere (0 : E) 1 × sphere (0 : E) 1,
        ‖∑ k, Real.sqrt (robinHood u i j δ k) •
          (Function.update (Function.update z i q.1) j q.2 k : E)‖ ^ p ∂μ.prod μ) =
      ∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
        ‖w + Real.sqrt (robinHood u i j δ i) • (ξ₁ : E) +
          Real.sqrt (robinHood u i j δ j) • (ξ₂ : E)‖ ^ p ∂μ ∂μ := by
    have hcongr : (fun q : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
        ‖∑ k, Real.sqrt (robinHood u i j δ k) •
          (Function.update (Function.update z i q.1) j q.2 k : E)‖ ^ p) =
        fun q ↦ ‖w + Real.sqrt (robinHood u i j δ i) • (q.1 : E) +
          Real.sqrt (robinHood u i j δ j) • (q.2 : E)‖ ^ p := by
      ext q; rw [sum_update_update_eq _ z hij_ne q.1 q.2, hw_eq]
    rw [hcongr, integral_prod _ ((hcont_fn _ _ w).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  rw [hlhs_eq, hrhs_eq]
  refine integral_two_sphere_rpow_le_of_robinHood hd w hp2 ?_ ?_ ?_ (Real.sqrt_nonneg _) ?_
  · exact Real.sqrt_le_sqrt (by rw [robinHood_apply_left u hij_ne]; linarith)
  · exact Real.sqrt_le_sqrt (hv_anti hij.le)
  · exact Real.sqrt_le_sqrt (by rw [robinHood_apply_right u hij_ne]; linarith)
  · rw [robinHood_apply_left u hij_ne, robinHood_apply_right u hij_ne,
      Real.sq_sqrt (hu0 i), Real.sq_sqrt (hu0 j),
      Real.sq_sqrt (by simpa [robinHood_apply_left u hij_ne] using hv0 i),
      Real.sq_sqrt (by simpa [robinHood_apply_right u hij_ne] using hv0 j)]
    ring

private lemma integral_pi_rpow_step_ge {n : ℕ} (hd : 3 ≤ finrank ℝ E)
    {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) {u v : Fin n → ℝ}
    (hstep : TauCeti.IsAntitoneRobinHoodStep u v)
    (hu0 : ∀ i, 0 ≤ u i) (hv0 : ∀ i, 0 ≤ v i) :
    ∫ ω : Fin n → sphere (0 : E) 1, ‖∑ i, Real.sqrt (v i) • (ω i : E)‖ ^ q
        ∂Measure.pi (fun _ : Fin n ↦ uniformSphereMeasure E) ≤
      ∫ ω : Fin n → sphere (0 : E) 1, ‖∑ i, Real.sqrt (u i) • (ω i : E)‖ ^ q
        ∂Measure.pi (fun _ : Fin n ↦ uniformSphereMeasure E) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hq0 : 0 ≤ q := by linarith
  rcases isAntitoneRobinHoodStep_iff.mp hstep with ⟨_, hv_anti, i, j, δ, hij, hδ0, hδ_le, hveq⟩
  subst hveq
  have hij_ne : i ≠ j := hij.ne
  let μ := uniformSphereMeasure E
  have hpi_l := TauCeti.integral_pi_eq_integral_integral_update (fun _ : Fin n ↦ μ) i j
    (integrable_rpow_norm_sum_smul_pi (fun k ↦ Real.sqrt (robinHood u i j δ k)) hq0)
  have hpi_r := TauCeti.integral_pi_eq_integral_integral_update (fun _ : Fin n ↦ μ) i j
    (integrable_rpow_norm_sum_smul_pi (fun k ↦ Real.sqrt (u k)) hq0)
  rw [hpi_l, hpi_r]
  refine integral_mono
    ((continuous_integral_two_update _ hq0 hij_ne).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((continuous_integral_two_update _ hq0 hij_ne).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    fun z ↦ ?_
  have hcont_fn : ∀ (c₁ c₂ : ℝ) (w : E), Continuous fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
      ‖w + c₁ • (p.1 : E) + c₂ • (p.2 : E)‖ ^ q := fun c₁ c₂ w ↦ by fun_prop
  set w : E := ∑ k ∈ (Finset.univ.erase i).erase j, Real.sqrt (u k) • (z k : E)
  have hw_eq : (∑ k ∈ (Finset.univ.erase i).erase j,
      Real.sqrt (robinHood u i j δ k) • (z k : E)) = w := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [robinHood_apply_of_ne u hki hkj]
  have hlhs_eq : (∫ p : sphere (0 : E) 1 × sphere (0 : E) 1,
        ‖∑ k, Real.sqrt (robinHood u i j δ k) •
          (Function.update (Function.update z i p.1) j p.2 k : E)‖ ^ q ∂μ.prod μ) =
      ∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
        ‖w + Real.sqrt (robinHood u i j δ i) • (ξ₁ : E) +
          Real.sqrt (robinHood u i j δ j) • (ξ₂ : E)‖ ^ q ∂μ ∂μ := by
    have hcongr : (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
        ‖∑ k, Real.sqrt (robinHood u i j δ k) •
          (Function.update (Function.update z i p.1) j p.2 k : E)‖ ^ q) =
        fun p ↦ ‖w + Real.sqrt (robinHood u i j δ i) • (p.1 : E) +
          Real.sqrt (robinHood u i j δ j) • (p.2 : E)‖ ^ q := by
      ext p; rw [sum_update_update_eq _ z hij_ne p.1 p.2, hw_eq]
    rw [hcongr, integral_prod _ ((hcont_fn _ _ w).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  have hrhs_eq : (∫ p : sphere (0 : E) 1 × sphere (0 : E) 1,
        ‖∑ k, Real.sqrt (u k) • (Function.update (Function.update z i p.1) j p.2 k : E)‖ ^ q
        ∂μ.prod μ) =
      ∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
        ‖w + Real.sqrt (u i) • (ξ₁ : E) + Real.sqrt (u j) • (ξ₂ : E)‖ ^ q ∂μ ∂μ := by
    have hcongr : (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
        ‖∑ k, Real.sqrt (u k) • (Function.update (Function.update z i p.1) j p.2 k : E)‖ ^ q) =
        fun p ↦ ‖w + Real.sqrt (u i) • (p.1 : E) + Real.sqrt (u j) • (p.2 : E)‖ ^ q := by
      ext p; rw [sum_update_update_eq _ z hij_ne p.1 p.2]
    rw [hcongr, integral_prod _ ((hcont_fn _ _ w).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  rw [hlhs_eq, hrhs_eq]
  refine integral_two_sphere_rpow_ge_of_robinHood hd w hq1 hq2 ?_ ?_ ?_ (Real.sqrt_nonneg _) ?_
  · exact Real.sqrt_le_sqrt (by rw [robinHood_apply_left u hij_ne]; linarith)
  · exact Real.sqrt_le_sqrt (hv_anti hij.le)
  · exact Real.sqrt_le_sqrt (by rw [robinHood_apply_right u hij_ne]; linarith)
  · rw [robinHood_apply_left u hij_ne, robinHood_apply_right u hij_ne,
      Real.sq_sqrt (hu0 i), Real.sq_sqrt (hu0 j),
      Real.sq_sqrt (by simpa [robinHood_apply_left u hij_ne] using hv0 i),
      Real.sq_sqrt (by simpa [robinHood_apply_right u hij_ne] using hv0 j)]
    ring

private lemma integral_rpow_norm_sum_smul_sqrt_decSort_eq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Fin n → Ω → sphere (0 : E) 1} (hind : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) (uniformSphereMeasure E) P) (a : Fin n → ℝ) (p : ℝ) :
    ∫ ω, ‖∑ i, Real.sqrt (TauCeti.decSort (fun i ↦ a i ^ 2) i) • (ξ i ω : E)‖ ^ p ∂P =
      ∫ ω, ‖∑ i, a i • (ξ i ω : E)‖ ^ p ∂P := by
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort (fun i ↦ a i ^ 2)
  have hsqrt : ∀ i, Real.sqrt (TauCeti.decSort (fun i ↦ a i ^ 2) i) = ((fun j ↦ |a j|) ∘ σ) i := by
    intro i
    rw [hσ, Function.comp_apply, Function.comp_apply, Real.sqrt_sq_eq_abs]
  rw [show (fun ω ↦ ‖∑ i, Real.sqrt (TauCeti.decSort (fun i ↦ a i ^ 2) i) • (ξ i ω : E)‖ ^ p) =
      fun ω ↦ ‖∑ i, ((fun j ↦ |a j|) ∘ σ) i • (ξ i ω : E)‖ ^ p by
    ext ω; congr 2; exact Finset.sum_congr rfl fun i _ ↦ by rw [hsqrt i]]
  rw [integral_rpow_norm_sum_smul_comp_perm hind hξ (fun i ↦ |a i|) σ p,
    integral_rpow_norm_sum_smul_abs_eq hind hξ a p]

/-- **Schur concavity of radial $p$-th moments on spheres ($p \ge 2$, $d \ge 2$).**
Let $\xi_1, \dots, \xi_n$ be independent random vectors uniformly distributed on the unit sphere
of $E$ ($\dim_{\mathbb{R}} E \ge 2$). If $(b_1^2, \dots, b_n^2) \prec (a_1^2, \dots, a_n^2)$, then
for every $p \ge 2$,
$\mathbb{E}\|\sum_i a_i \xi_i\|^p \le \mathbb{E}\|\sum_i b_i \xi_i\|^p$. -/
theorem integral_rpow_norm_sum_smul_le_of_majorizedBy {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (hd : 2 ≤ finrank ℝ E) {ξ : Fin n → Ω → sphere (0 : E) 1}
    (hind : iIndepFun ξ P) (hξ : ∀ i, HasLaw (ξ i) (uniformSphereMeasure E) P)
    {a b : Fin n → ℝ} (hmaj : TauCeti.MajorizedBy (fun i ↦ b i ^ 2) (fun i ↦ a i ^ 2))
    {p : ℝ} (hp2 : 2 ≤ p) :
    ∫ ω, ‖∑ i, a i • (ξ i ω : E)‖ ^ p ∂P ≤ ∫ ω, ‖∑ i, b i • (ξ i ω : E)‖ ^ p ∂P := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hpi := hind.hasLaw_pi hξ
  let μ := uniformSphereMeasure E
  let ua := TauCeti.decSort (fun i ↦ a i ^ 2)
  let ub := TauCeti.decSort (fun i ↦ b i ^ 2)
  have hmaj_sort : TauCeti.MajorizedBy ub ua := by
    obtain ⟨σb, hσb⟩ := TauCeti.exists_perm_decSort (fun i ↦ b i ^ 2)
    obtain ⟨σa, hσa⟩ := TauCeti.exists_perm_decSort (fun i ↦ a i ^ 2)
    change TauCeti.MajorizedBy (TauCeti.decSort (fun i ↦ b i ^ 2))
      (TauCeti.decSort (fun i ↦ a i ^ 2))
    rw [hσb, hσa]
    exact (hmaj.comp_perm_left σb).comp_perm_right σa
  obtain ⟨m, φ, -, -, hφ0, hφlast, _, hφstep⟩ :=
    TauCeti.exists_antitone_robinHood_chain_of_majorizedBy
      (TauCeti.decSort_antitone _) (TauCeti.decSort_antitone _) hmaj_sort
  have hφ_nonneg : ∀ k i, 0 ≤ φ k i := by
    intro k i
    have hmaj_k : TauCeti.MajorizedBy (φ k) ua := by
      clear hφlast
      induction k using Fin.induction with
      | zero => rw [hφ0]; exact TauCeti.MajorizedBy.refl _
      | succ k ih => exact (hφstep k).majorizedBy.trans ih
    have hua_nonneg : ∀ j, ua j ∈ Ici (0 : ℝ) := by
      intro j
      obtain ⟨σa, hσa⟩ := TauCeti.exists_perm_decSort (fun i ↦ a i ^ 2)
      simp only [ua, hσa, Function.comp_apply, mem_Ici]
      exact sq_nonneg _
    exact hmaj_k.mem_of_convex (convex_Ici 0) hua_nonneg i
  let val : (Fin n → ℝ) → ℝ := fun w ↦
    ∫ ω : Fin n → sphere (0 : E) 1, ‖∑ i, Real.sqrt (w i) • (ω i : E)‖ ^ p
      ∂Measure.pi (fun _ : Fin n ↦ μ)
  have hchain_mono : ∀ (k : Fin (m + 1)), val (φ 0) ≤ val (φ k) := by
    intro k
    induction k using Fin.induction with
    | zero => exact le_rfl
    | succ k ih =>
      exact ih.trans (integral_pi_rpow_step_le hd hp2 (hφstep k) (hφ_nonneg k.castSucc)
        (hφ_nonneg k.succ))
  have hlhs_eq : (∫ ω, ‖∑ i, a i • (ξ i ω : E)‖ ^ p ∂P) = val ua := by
    rw [← integral_rpow_norm_sum_smul_sqrt_decSort_eq hind hξ a p]
    have hmeas : Measurable (fun ω : Fin n → sphere (0 : E) 1 ↦
        ‖∑ i, Real.sqrt (ua i) • (ω i : E)‖ ^ p) :=
      (continuous_norm.measurable.pow_const p).comp
        (Finset.measurable_sum _ fun i _ ↦ measurable_const.smul
          (continuous_subtypeVal.comp (continuous_apply i)).measurable)
    exact hpi.integral_comp hmeas.aestronglyMeasurable
  have hrhs_eq : (∫ ω, ‖∑ i, b i • (ξ i ω : E)‖ ^ p ∂P) = val ub := by
    rw [← integral_rpow_norm_sum_smul_sqrt_decSort_eq hind hξ b p]
    have hmeas : Measurable (fun ω : Fin n → sphere (0 : E) 1 ↦
        ‖∑ i, Real.sqrt (ub i) • (ω i : E)‖ ^ p) :=
      (continuous_norm.measurable.pow_const p).comp
        (Finset.measurable_sum _ fun i _ ↦ measurable_const.smul
          (continuous_subtypeVal.comp (continuous_apply i)).measurable)
    exact hpi.integral_comp hmeas.aestronglyMeasurable
  rw [hlhs_eq, hrhs_eq]
  change val ua ≤ val ub
  rw [show ua = φ 0 from hφ0.symm, show ub = φ (Fin.last m) from hφlast.symm]
  exact hchain_mono (Fin.last m)

/-- **Schur convexity of radial $q$-th moments on spheres ($1 \le q \le 2$, $d \ge 3$).**
Let $\xi_1, \dots, \xi_n$ be independent random vectors uniformly distributed on the unit sphere
of $E$ ($\dim_{\mathbb{R}} E \ge 3$). If $(b_1^2, \dots, b_n^2) \prec (a_1^2, \dots, a_n^2)$, then
for every $1 \le q \le 2$,
$\mathbb{E}\|\sum_i b_i \xi_i\|^q \le \mathbb{E}\|\sum_i a_i \xi_i\|^q$. -/
theorem integral_rpow_norm_sum_smul_ge_of_majorizedBy {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (hd : 3 ≤ finrank ℝ E) {ξ : Fin n → Ω → sphere (0 : E) 1}
    (hind : iIndepFun ξ P) (hξ : ∀ i, HasLaw (ξ i) (uniformSphereMeasure E) P)
    {a b : Fin n → ℝ} (hmaj : TauCeti.MajorizedBy (fun i ↦ b i ^ 2) (fun i ↦ a i ^ 2))
    {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    ∫ ω, ‖∑ i, b i • (ξ i ω : E)‖ ^ q ∂P ≤ ∫ ω, ‖∑ i, a i • (ξ i ω : E)‖ ^ q ∂P := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hpi := hind.hasLaw_pi hξ
  let μ := uniformSphereMeasure E
  let ua := TauCeti.decSort (fun i ↦ a i ^ 2)
  let ub := TauCeti.decSort (fun i ↦ b i ^ 2)
  have hmaj_sort : TauCeti.MajorizedBy ub ua := by
    obtain ⟨σb, hσb⟩ := TauCeti.exists_perm_decSort (fun i ↦ b i ^ 2)
    obtain ⟨σa, hσa⟩ := TauCeti.exists_perm_decSort (fun i ↦ a i ^ 2)
    change TauCeti.MajorizedBy (TauCeti.decSort (fun i ↦ b i ^ 2))
      (TauCeti.decSort (fun i ↦ a i ^ 2))
    rw [hσb, hσa]
    exact (hmaj.comp_perm_left σb).comp_perm_right σa
  obtain ⟨m, φ, -, -, hφ0, hφlast, _, hφstep⟩ :=
    TauCeti.exists_antitone_robinHood_chain_of_majorizedBy
      (TauCeti.decSort_antitone _) (TauCeti.decSort_antitone _) hmaj_sort
  have hφ_nonneg : ∀ k i, 0 ≤ φ k i := by
    intro k i
    have hmaj_k : TauCeti.MajorizedBy (φ k) ua := by
      clear hφlast
      induction k using Fin.induction with
      | zero => rw [hφ0]; exact TauCeti.MajorizedBy.refl _
      | succ k ih => exact (hφstep k).majorizedBy.trans ih
    have hua_nonneg : ∀ j, ua j ∈ Ici (0 : ℝ) := by
      intro j
      obtain ⟨σa, hσa⟩ := TauCeti.exists_perm_decSort (fun i ↦ a i ^ 2)
      simp only [ua, hσa, Function.comp_apply, mem_Ici]
      exact sq_nonneg _
    exact hmaj_k.mem_of_convex (convex_Ici 0) hua_nonneg i
  let val : (Fin n → ℝ) → ℝ := fun w ↦
    ∫ ω : Fin n → sphere (0 : E) 1, ‖∑ i, Real.sqrt (w i) • (ω i : E)‖ ^ q
      ∂Measure.pi (fun _ : Fin n ↦ μ)
  have hchain_anti : ∀ (k : Fin (m + 1)), val (φ k) ≤ val (φ 0) := by
    intro k
    induction k using Fin.induction with
    | zero => exact le_rfl
    | succ k ih =>
      exact (integral_pi_rpow_step_ge hd hq1 hq2 (hφstep k) (hφ_nonneg k.castSucc)
        (hφ_nonneg k.succ)).trans ih
  have hlhs_eq : (∫ ω, ‖∑ i, b i • (ξ i ω : E)‖ ^ q ∂P) = val ub := by
    rw [← integral_rpow_norm_sum_smul_sqrt_decSort_eq hind hξ b q]
    have hmeas : Measurable (fun ω : Fin n → sphere (0 : E) 1 ↦
        ‖∑ i, Real.sqrt (ub i) • (ω i : E)‖ ^ q) :=
      (continuous_norm.measurable.pow_const q).comp
        (Finset.measurable_sum _ fun i _ ↦ measurable_const.smul
          (continuous_subtypeVal.comp (continuous_apply i)).measurable)
    exact hpi.integral_comp hmeas.aestronglyMeasurable
  have hrhs_eq : (∫ ω, ‖∑ i, a i • (ξ i ω : E)‖ ^ q ∂P) = val ua := by
    rw [← integral_rpow_norm_sum_smul_sqrt_decSort_eq hind hξ a q]
    have hmeas : Measurable (fun ω : Fin n → sphere (0 : E) 1 ↦
        ‖∑ i, Real.sqrt (ua i) • (ω i : E)‖ ^ q) :=
      (continuous_norm.measurable.pow_const q).comp
        (Finset.measurable_sum _ fun i _ ↦ measurable_const.smul
          (continuous_subtypeVal.comp (continuous_apply i)).measurable)
    exact hpi.integral_comp hmeas.aestronglyMeasurable
  rw [hlhs_eq, hrhs_eq]
  change val ub ≤ val ua
  rw [show ua = φ 0 from hφ0.symm, show ub = φ (Fin.last m) from hφlast.symm]
  exact hchain_anti (Fin.last m)

end FullSchur

end ProbabilityTheory

end

end
