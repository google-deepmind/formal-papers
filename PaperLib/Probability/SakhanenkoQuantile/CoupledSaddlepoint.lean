/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SakhanenkoQuantile.SmoothSumDensity

/-!
# Coupled Saddlepoint Expansions for Independent Sakhanenko Sums

This module establishes the coupled parameter identities, cumulant-generating-function MVT and
cubic Taylor bounds, saddlepoint shift bounds, harmonic conditional variance bounds, and coupled
saddlepoint rate-function expansion for two independent Sakhanenko sums.

## Main declarations

* `ProbabilityTheory.coupled_param_identities`: coupled variance and weight identities.
* `ProbabilityTheory.coupled_reconstruct_args`: linear reconstruction argument decomposition.
* `ProbabilityTheory.deriv_cgf_finsetSumLaw_mvt_bounds`: mean-value bounds for `cgf` derivatives.
* `ProbabilityTheory.cgf_finsetSumLaw_taylor_cube`: cubic Taylor bounds for `cgf` on
  `[-1/50, 1/50]`.
* `ProbabilityTheory.coupled_saddlepoint_shift_le`: shift bound on `t₀`.
* `ProbabilityTheory.coupled_saddlepoint_var_bounds`: harmonic conditional variance bounds.
* `ProbabilityTheory.coupled_saddlepoint_rate_and_var_approx`: coupled cubic rate expansion and
  variance-ratio perturbation bounds.

## References

* Ion Grama, Michael Nussbaum, *A functional Hungarian construction for sums of independent
  random variables*, arXiv:2412.15043 (2002) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Coupled Parameter Identities and CGF Taylor Estimates -/

section CoupledSaddlepoint

/-- Coupled variance, harmonic-mean, and weight-reconstruction identities for two positive
component variances `B₁sq` and `B₂sq`. -/
theorem coupled_param_identities {B₁sq B₂sq : ℝ} (h₁ : 0 < B₁sq) (h₂ : 0 < B₂sq) :
    let B₀sq : ℝ := B₁sq + B₂sq; let Bsq : ℝ := B₁sq * B₂sq / B₀sq
    let B : ℝ := Real.sqrt Bsq; let B₀ : ℝ := Real.sqrt B₀sq
    let B₁ : ℝ := Real.sqrt B₁sq; let B₂ : ℝ := Real.sqrt B₂sq
    let α₁ : ℝ := Real.sqrt (B₁sq / B₂sq); let α₂ : ℝ := Real.sqrt (B₂sq / B₁sq)
    let α₀ : ℝ := α₁ + α₂
    (0 < B₀sq ∧ 0 < Bsq ∧ 0 < B ∧ 0 < B₀ ∧ 0 < B₁ ∧ 0 < B₂ ∧
      0 < α₁ ∧ 0 < α₂ ∧ 0 < α₀) ∧
    (B * B₀ = B₁ * B₂ ∧ α₀ = B₀ / B ∧ α₀ = B₀sq / (B₁ * B₂) ∧
      α₂ * B₁sq = B * B₀ ∧ α₁ * B₂sq = B * B₀) ∧
    (1 / (α₀ * B₁sq) = (B₂sq / B₀sq) / (B * B₀) ∧ 1 / (α₀ * B₁sq) ≤ 1 / (B * B₀) ∧
      1 / (α₀ * B₂sq) = (B₁sq / B₀sq) / (B * B₀) ∧ 1 / (α₀ * B₂sq) ≤ 1 / (B * B₀)) ∧
    (B ≤ B₁ ∧ B ≤ B₂ ∧ 2 * B ≤ B₀ ∧ 4 * Bsq ≤ B₀sq ∧
      (B₁sq / B₀sq) ^ 2 + (B₂sq / B₀sq) ^ 2 ≤ 1) := by
  intro B₀sq Bsq B B₀ B₁ B₂ α₁ α₂ α₀
  have hB₀sq : 0 < B₀sq := add_pos h₁ h₂; have hBsq : 0 < Bsq := by positivity
  have hB := Real.sqrt_pos.mpr hBsq; have hB₀ := Real.sqrt_pos.mpr hB₀sq
  have hB₁ := Real.sqrt_pos.mpr h₁; have hB₂ := Real.sqrt_pos.mpr h₂
  have hα₁ := Real.sqrt_pos.mpr (div_pos h₁ h₂); have hα₂ := Real.sqrt_pos.mpr (div_pos h₂ h₁)
  have hα₀ : 0 < α₀ := add_pos hα₁ hα₂
  have hsq1 := Real.sq_sqrt h₁.le; have hsq2 := Real.sq_sqrt h₂.le
  have hBB₀ : B * B₀ = B₁ * B₂ := by
    dsimp only [B, B₀, Bsq, B₁, B₂]
    rw [← Real.sqrt_mul hBsq.le, div_mul_cancel₀ _ hB₀sq.ne', Real.sqrt_mul h₁.le]
  have hα₁_eq := Real.sqrt_div h₁.le B₂sq; have hα₂_eq := Real.sqrt_div h₂.le B₁sq
  have hα₀_eq1 : α₀ = B₀sq / (B₁ * B₂) := by
    dsimp only [α₀, α₁, α₂, B₁, B₂]
    rw [hα₁_eq, hα₂_eq]; field_simp [hB₁.ne', hB₂.ne']
    dsimp only [B₀sq]; linarith
  have hα₀_eq2 : α₀ = B₀ / B := by
    rw [hα₀_eq1, ← hBB₀, ← Real.sq_sqrt hB₀sq.le]
    change B₀ ^ 2 / (B * B₀) = B₀ / B; field_simp [hB.ne', hB₀.ne']
  have hα₂B₁ : α₂ * B₁sq = B * B₀ := by
    rw [hBB₀]; dsimp only [α₂, B₁, B₂]; rw [hα₂_eq, div_mul_eq_mul_div, div_eq_iff hB₁.ne']
    symm; calc (√B₁sq * √B₂sq) * √B₁sq = √B₂sq * (√B₁sq * √B₁sq) := by ring
      _ = √B₂sq * B₁sq := by rw [Real.mul_self_sqrt h₁.le]
  have hα₁B₂ : α₁ * B₂sq = B * B₀ := by
    rw [hBB₀]; dsimp only [α₁, B₁, B₂]; rw [hα₁_eq, div_mul_eq_mul_div, div_eq_iff hB₂.ne']
    symm; calc (√B₁sq * √B₂sq) * √B₂sq = √B₁sq * (√B₂sq * √B₂sq) := by ring
      _ = √B₁sq * B₂sq := by rw [Real.mul_self_sqrt h₂.le]
  have hinv1 : 1 / (α₀ * B₁sq) = (B₂sq / B₀sq) / (B * B₀) := by
    rw [hα₀_eq1, hBB₀]; dsimp only [B₁, B₂]
    rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
    calc 1 * (B₀sq * (√B₁sq * √B₂sq)) = B₀sq * √B₂sq * √B₁sq := by ring
      _ = B₂sq * (B₀sq / (√B₁sq * √B₂sq) * (√B₁sq ^ 2)) := by
            field_simp [hB₁.ne', hB₂.ne']; exact Real.sq_sqrt h₂.le
      _ = B₂sq * (B₀sq / (√B₁sq * √B₂sq) * B₁sq) := by rw [hsq1]
  have hinv2 : 1 / (α₀ * B₂sq) = (B₁sq / B₀sq) / (B * B₀) := by
    rw [hα₀_eq1, hBB₀]; dsimp only [B₁, B₂]
    rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
    calc 1 * (B₀sq * (√B₁sq * √B₂sq)) = B₀sq * √B₁sq * √B₂sq := by ring
      _ = B₁sq * (B₀sq / (√B₁sq * √B₂sq) * (√B₂sq ^ 2)) := by
            field_simp [hB₁.ne', hB₂.ne']; exact Real.sq_sqrt h₁.le
      _ = B₁sq * (B₀sq / (√B₁sq * √B₂sq) * B₂sq) := by rw [hsq2]
  have h4Bsq : 4 * Bsq ≤ B₀sq := by
    dsimp only [Bsq, B₀sq]; rw [mul_div_assoc', div_le_iff₀ hB₀sq]
    nlinarith [sq_nonneg (B₁sq - B₂sq)]
  refine ⟨⟨hB₀sq, hBsq, hB, hB₀, hB₁, hB₂, hα₁, hα₂, hα₀⟩,
    ⟨hBB₀, hα₀_eq2, hα₀_eq1, hα₂B₁, hα₁B₂⟩,
    ⟨hinv1, hinv1 ▸ div_le_div_of_nonneg_right ((div_le_one hB₀sq).mpr
        (by dsimp only [B₀sq]; linarith)) (mul_pos hB hB₀).le,
      hinv2, hinv2 ▸ div_le_div_of_nonneg_right ((div_le_one hB₀sq).mpr
        (by dsimp only [B₀sq]; linarith)) (mul_pos hB hB₀).le⟩,
    ⟨Real.sqrt_le_sqrt <| by rw [div_le_iff₀ hB₀sq]; nlinarith [sq_nonneg B₁, h₁, h₂],
     Real.sqrt_le_sqrt <| by rw [div_le_iff₀ hB₀sq]; nlinarith [sq_nonneg B₂, h₁, h₂],
     Real.le_sqrt_of_sq_le <| by rw [mul_pow, Real.sq_sqrt hBsq.le]; linarith, h4Bsq, ?_⟩⟩
  have hsum1 : B₁sq / B₀sq + B₂sq / B₀sq = 1 := by rw [← add_div]; exact div_self hB₀sq.ne'
  nlinarith [div_nonneg h₁.le hB₀sq.le, div_nonneg h₂.le hB₀sq.le]

/-- Linear reconstruction argument decomposition around the coupled saddlepoint means
`(μ₁₀, μ₂₀)` and shift `t₀ = α₂ * μ₁₀ - α₁ * μ₂₀`. -/
theorem coupled_reconstruct_args {α₁ α₂ s t μ₁₀ μ₂₀ t₀ : ℝ}
    (hα : α₁ + α₂ ≠ 0) (hs : μ₁₀ + μ₂₀ = s) (ht : t₀ = α₂ * μ₁₀ - α₁ * μ₂₀) :
    (t + α₁ * s) / (α₁ + α₂) = μ₁₀ + (t - t₀) / (α₁ + α₂) ∧
      (α₂ * s - t) / (α₁ + α₂) = μ₂₀ - (t - t₀) / (α₁ + α₂) := by
  rw [← hs, ht]; constructor <;> (field_simp [hα]; ring)

private lemma hasDerivAt_iteratedDeriv_cgf {n : ℕ} {μ : Fin n → Measure ℝ}
    (hs : IsSakhanenkoSum μ 1) {x : ℝ} (hx : |x| < 1) (k : ℕ) :
    HasDerivAt (iteratedDeriv k (cgf id (finsetSumLaw μ)))
      (iteratedDeriv (k + 1) (cgf id (finsetSumLaw μ)) x) x := by
  have han : AnalyticAt ℝ (iteratedDeriv k (cgf id (finsetSumLaw μ))) x := by
    have hm := mem_interior_integrableExpSet_finsetSumLaw hs hx
    induction k with
    | zero => simpa [iteratedDeriv_zero] using analyticAt_cgf hm
    | succ k ih => simpa [iteratedDeriv_succ] using ih.deriv
  rw [iteratedDeriv_succ]; exact han.differentiableAt.hasDerivAt

/-- Mean-value theorem lower and upper increment bounds for the first and second derivatives of
`cgf id (finsetSumLaw μ)` on `[-1 / 50, 1 / 50]`. -/
theorem deriv_cgf_finsetSumLaw_mvt_bounds {n : ℕ} {μ : Fin n → Measure ℝ}
    (hs : IsSakhanenkoSum μ 1) {h₀ h₁ : ℝ} (hh₀ : |h₀| ≤ 1 / 50) (hh₁ : |h₁| ≤ 1 / 50) :
    let Bsq : ℝ := ∫ x, x ^ 2 ∂finsetSumLaw μ; let Λ := cgf id (finsetSumLaw μ)
    (1 / 2 : ℝ) * Bsq * |h₁ - h₀| ≤ |deriv Λ h₁ - deriv Λ h₀| ∧
      |deriv Λ h₁ - deriv Λ h₀| ≤ 2 * Bsq * |h₁ - h₀| ∧
      |iteratedDeriv 2 Λ h₁ - iteratedDeriv 2 Λ h₀| ≤ 25 * Bsq * |h₁ - h₀| := by
  intro Bsq Λ
  have hda1 : ∀ x ∈ Icc (-(1 / 50 : ℝ)) (1 / 50),
      HasDerivAt (deriv Λ) (iteratedDeriv 2 Λ x) x := fun x hx ↦ by
    have hd := hasDerivAt_iteratedDeriv_cgf hs (lt_of_le_of_lt (abs_le.mpr hx) (by norm_num)) 1
    rwa [iteratedDeriv_one] at hd
  have hda2 : ∀ x ∈ Icc (-(1 / 50 : ℝ)) (1 / 50),
      HasDerivAt (iteratedDeriv 2 Λ) (iteratedDeriv 3 Λ x) x := fun x hx ↦
    hasDerivAt_iteratedDeriv_cgf hs (lt_of_le_of_lt (abs_le.mpr hx) (by norm_num)) 2
  have hseg : ∀ {a b : ℝ}, a ∈ Icc (-(1 / 50 : ℝ)) (1 / 50) →
      b ∈ Icc (-(1 / 50 : ℝ)) (1 / 50) → a < b →
      (1 / 2 : ℝ) * Bsq * (b - a) ≤ deriv Λ b - deriv Λ a ∧
        deriv Λ b - deriv Λ a ≤ 2 * Bsq * (b - a) ∧
        |iteratedDeriv 2 Λ b - iteratedDeriv 2 Λ a| ≤ 25 * Bsq * (b - a) := by
    intro a b ha hb hab
    obtain ⟨c₁, hc₁, hm₁⟩ := exists_deriv_eq_slope (deriv Λ) hab
      (fun x hx ↦ (hda1 x ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hda1 x ⟨ha.1.trans hx.1.le,
        hx.2.le.trans hb.2⟩).differentiableAt.differentiableWithinAt)
    have hc₁_mem : |c₁| ≤ 1 / 50 := abs_le.mpr ⟨ha.1.trans hc₁.1.le, hc₁.2.le.trans hb.2⟩
    rw [(hda1 c₁ (abs_le.mp hc₁_mem)).deriv, eq_div_iff (sub_pos.mpr hab).ne'] at hm₁
    have hvb := iteratedDeriv_two_cgf_finsetSumLaw_bounds hs hc₁_mem
    change (1 / 2 : ℝ) * Bsq ≤ iteratedDeriv 2 Λ c₁ ∧ iteratedDeriv 2 Λ c₁ ≤ 2 * Bsq at hvb
    obtain ⟨c₂, hc₂, hm₂⟩ := exists_deriv_eq_slope (iteratedDeriv 2 Λ) hab
      (fun x hx ↦ (hda2 x ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hda2 x ⟨ha.1.trans hx.1.le,
        hx.2.le.trans hb.2⟩).differentiableAt.differentiableWithinAt)
    have hc₂_mem : |c₂| ≤ 1 / 2 :=
      (abs_le.mpr ⟨ha.1.trans hc₂.1.le, hc₂.2.le.trans hb.2⟩).trans (by norm_num)
    rw [(hda2 c₂ ⟨ha.1.trans hc₂.1.le, hc₂.2.le.trans hb.2⟩).deriv,
      eq_div_iff (sub_pos.mpr hab).ne'] at hm₂
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    rw [← hm₂, abs_mul, abs_of_pos (sub_pos.mpr hab)]
    exact mul_le_mul_of_nonneg_right (abs_iteratedDeriv_three_cgf_finsetSumLaw_le hs hc₂_mem)
      (sub_pos.mpr hab).le
  rcases lt_trichotomy h₀ h₁ with hlt | rfl | hgt
  · obtain ⟨hlo, hhi, h2⟩ := hseg (abs_le.mp hh₀) (abs_le.mp hh₁) hlt
    rw [abs_of_pos (sub_pos.mpr hlt), abs_of_nonneg (by nlinarith : 0 ≤ deriv Λ h₁ - deriv Λ h₀)]
    exact ⟨hlo, hhi, h2⟩
  · simp
  · obtain ⟨hlo, hhi, h2⟩ := hseg (abs_le.mp hh₁) (abs_le.mp hh₀) hgt
    rw [abs_sub_comm h₁ h₀, abs_sub_comm (deriv Λ h₁) (deriv Λ h₀),
      abs_sub_comm (iteratedDeriv 2 Λ h₁) (iteratedDeriv 2 Λ h₀),
      abs_of_pos (sub_pos.mpr hgt), abs_of_nonneg (by nlinarith : 0 ≤ deriv Λ h₀ - deriv Λ h₁)]
    exact ⟨hlo, hhi, h2⟩

private lemma abs_sum_deriv_cgf_ge {n₁ n₂ : ℕ} {μ₁ : Fin n₁ → Measure ℝ}
    {μ₂ : Fin n₂ → Measure ℝ} (hs₁ : IsSakhanenkoSum μ₁ 1) (hs₂ : IsSakhanenkoSum μ₂ 1)
    {h₀ : ℝ} (hh₀ : |h₀| ≤ 1 / 50) :
    let B₀sq : ℝ := (∫ x, x ^ 2 ∂finsetSumLaw μ₁) + ∫ x, x ^ 2 ∂finsetSumLaw μ₂
    (1 / 2 : ℝ) * B₀sq * |h₀| ≤
      |deriv (cgf id (finsetSumLaw μ₁)) h₀ + deriv (cgf id (finsetSumLaw μ₂)) h₀| := by
  have _ := hs₁.isProbabilityMeasure_coord; have _ := hs₂.isProbabilityMeasure_coord
  have hs_app := hs₁.append hs₂
  have _ := hs_app.isProbabilityMeasure_sum
  have hB_app : ∫ x, x ^ 2 ∂finsetSumLaw (Fin.append μ₁ μ₂) =
      (∫ x, x ^ 2 ∂finsetSumLaw μ₁) + ∫ x, x ^ 2 ∂finsetSumLaw μ₂ := by
    rw [hs_app.integral_sq_finsetSumLaw, Fin.sum_univ_add]
    simp_rw [Fin.append_left, Fin.append_right]
    rw [← hs₁.integral_sq_finsetSumLaw, ← hs₂.integral_sq_finsetSumLaw]
  have hderiv_app : deriv (cgf id (finsetSumLaw (Fin.append μ₁ μ₂))) h₀ =
      deriv (cgf id (finsetSumLaw μ₁)) h₀ + deriv (cgf id (finsetSumLaw μ₂)) h₀ := by
    have hh_lt : |h₀| < 1 := lt_of_le_of_lt hh₀ (by norm_num)
    rw [deriv_cgf_finsetSumLaw hs_app hh_lt, Fin.sum_univ_add, deriv_cgf_finsetSumLaw hs₁ hh_lt,
      deriv_cgf_finsetSumLaw hs₂ hh_lt]; simp_rw [Fin.append_left, Fin.append_right]
  have h0_app : deriv (cgf id (finsetSumLaw (Fin.append μ₁ μ₂))) 0 = 0 := by
    simp [deriv_cgf_zero (mem_interior_integrableExpSet_finsetSumLaw hs_app
      (by norm_num : |(0 : ℝ)| < 1)), hs_app.integral_id_finsetSumLaw]
  have hmvt :=
    (deriv_cgf_finsetSumLaw_mvt_bounds hs_app (by norm_num : |(0 : ℝ)| ≤ 1 / 50) hh₀).1
  rwa [h0_app, sub_zero, sub_zero, hB_app, hderiv_app] at hmvt

private lemma nonneg_pow_le_of_deriv_on_Icc {g : ℝ → ℝ} {t C : ℝ} (ht : 0 ≤ t) (k : ℕ)
    (hg0 : g 0 = 0) (hdiff : ∀ x ∈ Icc 0 t, DifferentiableAt ℝ g x)
    (hderiv : ∀ x ∈ Icc 0 t, deriv g x ≤ C * x ^ k) :
    g t ≤ C / ((k + 1 : ℕ) : ℝ) * t ^ (k + 1) := by
  let φ : ℝ → ℝ := fun x ↦ g x - C / ((k + 1 : ℕ) : ℝ) * x ^ (k + 1)
  have hmono : AntitoneOn φ (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun x hx ↦ ((hdiff x hx).sub (by fun_prop)).continuousAt.continuousWithinAt)
      (fun x hx ↦ ((hdiff x (interior_subset hx)).sub (by fun_prop)).differentiableWithinAt)
      fun x hx ↦ ?_
    have hx' : x ∈ Icc 0 t := interior_subset hx
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have h2 : HasDerivAt (fun y : ℝ ↦ C / ((k + 1 : ℕ) : ℝ) * y ^ (k + 1)) (C * x ^ k) x := by
      convert (hasDerivAt_pow (k + 1) x).const_mul (C / ((k + 1 : ℕ) : ℝ)) using 1
      simp only [Nat.add_sub_cancel]; field_simp [hk]
    have hd := ((hdiff x hx').hasDerivAt.fun_sub h2).deriv
    change deriv (fun y ↦ g y - C / ((k + 1 : ℕ) : ℝ) * y ^ (k + 1)) x ≤ 0
    rw [hd]; linarith [hderiv x hx']
  have hle := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp only [φ] at hle; rw [hg0, zero_pow (Nat.succ_ne_zero k), mul_zero, sub_zero] at hle
  linarith

private lemma abs_le_pow_of_deriv_on_seg {f : ℝ → ℝ} {δ C : ℝ} (k : ℕ) (hf0 : f 0 = 0)
    (hdiff : ∀ x ∈ Icc (min 0 δ) (max 0 δ), DifferentiableAt ℝ f x)
    (hderiv : ∀ x ∈ Icc (min 0 δ) (max 0 δ), |deriv f x| ≤ C * |x| ^ k) :
    |f δ| ≤ C / ((k + 1 : ℕ) : ℝ) * |δ| ^ (k + 1) := by
  wlog hδ : 0 ≤ δ generalizing f δ
  · have hseg : ∀ x ∈ Icc (min 0 (-δ)) (max 0 (-δ)), -x ∈ Icc (min 0 δ) (max 0 δ) := by
      intro x hx
      rw [min_eq_right (le_of_not_ge hδ), max_eq_left (le_of_not_ge hδ)]
      rw [min_eq_left (by linarith : 0 ≤ -δ), max_eq_right (by linarith : 0 ≤ -δ)] at hx
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hg := this (f := fun y ↦ f (-y)) (δ := -δ) (by simp [hf0])
      (fun x hx ↦ (hdiff (-x) (hseg x hx)).comp x (hasDerivAt_neg x).differentiableAt)
      (fun x hx ↦ by
        have hd := ((hdiff (-x) (hseg x hx)).hasDerivAt.comp x (hasDerivAt_neg x)).deriv
        change deriv (fun y ↦ f (-y)) x = deriv f (-x) * (-1) at hd
        rw [hd, mul_neg_one, abs_neg]; simpa only [abs_neg] using hderiv (-x) (hseg x hx))
      (by linarith)
    simpa [abs_neg] using hg
  rw [min_eq_left hδ, max_eq_right hδ] at hdiff hderiv
  rw [abs_of_nonneg hδ]
  have hup := nonneg_pow_le_of_deriv_on_Icc hδ k hf0 hdiff fun x hx ↦
    (abs_le.mp (hderiv x hx)).2.trans_eq (by rw [abs_of_nonneg hx.1])
  have hlo := nonneg_pow_le_of_deriv_on_Icc (g := fun y ↦ -f y) hδ k (by simp [hf0])
    (fun x hx ↦ (hdiff x hx).neg) fun x hx ↦ by
    have hd := (hdiff x hx).hasDerivAt.neg.deriv
    change deriv (fun y ↦ -f y) x = -deriv f x at hd; rw [hd]
    have h1 := (abs_le.mp (hderiv x hx)).1; rw [abs_of_nonneg hx.1] at h1; linarith
  exact abs_le.mpr ⟨by linarith, hup⟩

/-- Cubic Taylor remainder bounds and global quadratic upper bound for `cgf id (finsetSumLaw μ)`
on `[-1 / 50, 1 / 50]`. -/
theorem cgf_finsetSumLaw_taylor_cube {n : ℕ} {μ : Fin n → Measure ℝ}
    (hs : IsSakhanenkoSum μ 1) {h₀ h₁ : ℝ} (hh₀ : |h₀| ≤ 1 / 50) (hh₁ : |h₁| ≤ 1 / 50) :
    let Bsq : ℝ := ∫ x, x ^ 2 ∂finsetSumLaw μ; let Λ := cgf id (finsetSumLaw μ)
    let δ : ℝ := h₁ - h₀
    |deriv Λ h₁ - deriv Λ h₀ - iteratedDeriv 2 Λ h₀ * δ| ≤ (25 / 2 : ℝ) * Bsq * δ ^ 2 ∧
      |Λ h₁ - Λ h₀ - deriv Λ h₀ * δ - (iteratedDeriv 2 Λ h₀ / 2) * δ ^ 2| ≤
        (25 / 6 : ℝ) * Bsq * |δ| ^ 3 ∧
      Λ h₁ - Λ h₀ - deriv Λ h₀ * δ ≤ Bsq * δ ^ 2 := by
  intro Bsq Λ δ
  set u₀ : ℝ := deriv Λ h₀; set v₀ : ℝ := iteratedDeriv 2 Λ h₀
  have hseg : ∀ x ∈ Icc (min 0 δ) (max 0 δ), |h₀ + x| ≤ 1 / 50 := fun x hx ↦ by
    have h0' := abs_le.mp hh₀; have h1' := abs_le.mp hh₁
    rcases le_total 0 δ with hδ | hδ
    · rw [min_eq_left hδ, max_eq_right hδ] at hx
      exact abs_le.mpr ⟨by linarith [hx.1], by dsimp only [δ] at hx; linarith [hx.2]⟩
    · rw [min_eq_right hδ, max_eq_left hδ] at hx
      exact abs_le.mpr ⟨by dsimp only [δ] at hx; linarith [hx.1], by linarith [hx.2]⟩
  have hda : ∀ k : ℕ, ∀ x ∈ Icc (min 0 δ) (max 0 δ),
      HasDerivAt (fun y ↦ iteratedDeriv k Λ (h₀ + y)) (iteratedDeriv (k + 1) Λ (h₀ + x)) x :=
    fun k x hx ↦ by
      have h := (hasDerivAt_iteratedDeriv_cgf hs (lt_of_le_of_lt (hseg x hx) (by norm_num)) k).comp
        x ((hasDerivAt_id x).const_add h₀)
      simpa only [Function.comp_def, mul_one] using h
  have hsub : ∀ t ∈ Icc (min 0 δ) (max 0 δ),
      Icc (min 0 t) (max 0 t) ⊆ Icc (min 0 δ) (max 0 δ) := fun t ht x hx ↦ by
    rcases le_total 0 δ with hδ | hδ
    · rw [min_eq_left hδ, max_eq_right hδ] at ht ⊢
      rw [min_eq_left ht.1, max_eq_right ht.1] at hx; exact ⟨hx.1, hx.2.trans ht.2⟩
    · rw [min_eq_right hδ, max_eq_left hδ] at ht ⊢
      rw [min_eq_right ht.2, max_eq_left ht.2] at hx; exact ⟨ht.1.trans hx.1, hx.2⟩
  have h2 : ∀ t ∈ Icc (min 0 δ) (max 0 δ),
      |iteratedDeriv 2 Λ (h₀ + t) - v₀| ≤ 25 * Bsq * |t| := fun t ht ↦ by
    have hd2 : ∀ x ∈ Icc (min 0 t) (max 0 t),
        HasDerivAt (fun y ↦ iteratedDeriv 2 Λ (h₀ + y) - v₀) (iteratedDeriv 3 Λ (h₀ + x)) x :=
      fun x hx ↦ (hda 2 x (hsub t ht hx)).sub_const v₀
    simpa using abs_le_pow_of_deriv_on_seg (f := fun y ↦ iteratedDeriv 2 Λ (h₀ + y) - v₀)
      (δ := t) (C := 25 * Bsq) 0 (by simp [v₀]) (fun x hx ↦ (hd2 x hx).differentiableAt)
      (fun x hx ↦ by
        rw [(hd2 x hx).deriv, pow_zero, mul_one]
        exact abs_iteratedDeriv_three_cgf_finsetSumLaw_le hs
          ((hseg x (hsub t ht hx)).trans (by norm_num)))
  have h1 : ∀ t ∈ Icc (min 0 δ) (max 0 δ),
      |deriv Λ (h₀ + t) - u₀ - v₀ * t| ≤ (25 / 2 : ℝ) * Bsq * t ^ 2 := fun t ht ↦ by
    have hd1 : ∀ x ∈ Icc (min 0 t) (max 0 t),
        HasDerivAt (fun y ↦ deriv Λ (h₀ + y) - u₀ - v₀ * y)
          (iteratedDeriv 2 Λ (h₀ + x) - v₀) x := fun x hx ↦ by
      have ha1 : HasDerivAt (fun y ↦ deriv Λ (h₀ + y)) (iteratedDeriv 2 Λ (h₀ + x)) x := by
        simpa [iteratedDeriv_one] using hda 1 x (hsub t ht hx)
      simpa [mul_one] using (ha1.sub_const u₀).fun_sub ((hasDerivAt_id x).const_mul v₀)
    have hres := abs_le_pow_of_deriv_on_seg (f := fun y ↦ deriv Λ (h₀ + y) - u₀ - v₀ * y)
      (δ := t) (C := 25 * Bsq) 1 (by simp [u₀]) (fun x hx ↦ (hd1 x hx).differentiableAt)
      (fun x hx ↦ by rw [(hd1 x hx).deriv, pow_one]; exact h2 x (hsub t ht hx))
    exact hres.trans_eq (by rw [sq_abs]; push_cast; ring)
  have h0 : |Λ (h₀ + δ) - Λ h₀ - u₀ * δ - (v₀ / 2) * δ ^ 2| ≤ (25 / 6 : ℝ) * Bsq * |δ| ^ 3 := by
    have hd0 : ∀ x ∈ Icc (min 0 δ) (max 0 δ),
        HasDerivAt (fun y ↦ Λ (h₀ + y) - Λ h₀ - u₀ * y - (v₀ / 2) * y ^ 2)
          (deriv Λ (h₀ + x) - u₀ - v₀ * x) x := fun x hx ↦ by
      have ha0 : HasDerivAt (fun y ↦ Λ (h₀ + y)) (deriv Λ (h₀ + x)) x := by
        simpa [iteratedDeriv_zero, iteratedDeriv_one] using hda 0 x hx
      have hp2 : HasDerivAt (fun y : ℝ ↦ (v₀ / 2) * y ^ 2) (v₀ * x) x := by
        convert (hasDerivAt_pow 2 x).const_mul (v₀ / 2) using 1; ring
      simpa [mul_one] using
        ((ha0.sub_const (Λ h₀)).fun_sub ((hasDerivAt_id x).const_mul u₀)).fun_sub hp2
    have hres := abs_le_pow_of_deriv_on_seg
      (f := fun y ↦ Λ (h₀ + y) - Λ h₀ - u₀ * y - (v₀ / 2) * y ^ 2)
      (δ := δ) (C := (25 / 2 : ℝ) * Bsq) 2 (by simp) (fun x hx ↦ (hd0 x hx).differentiableAt)
      (fun x hx ↦ by rw [(hd0 x hx).deriv, sq_abs]; exact h1 x hx)
    exact hres.trans_eq (by push_cast; ring)
  have hquad_up : Λ (h₀ + δ) - Λ h₀ - u₀ * δ ≤ Bsq * δ ^ 2 := by
    have hdq : ∀ x ∈ Icc (min 0 δ) (max 0 δ),
        HasDerivAt (fun y ↦ Λ (h₀ + y) - Λ h₀ - u₀ * y) (deriv Λ (h₀ + x) - u₀) x :=
      fun x hx ↦ by
        have ha0 : HasDerivAt (fun y ↦ Λ (h₀ + y)) (deriv Λ (h₀ + x)) x := by
          simpa [iteratedDeriv_zero, iteratedDeriv_one] using hda 0 x hx
        simpa [mul_one] using (ha0.sub_const (Λ h₀)).fun_sub ((hasDerivAt_id x).const_mul u₀)
    have hres := abs_le_pow_of_deriv_on_seg (f := fun y ↦ Λ (h₀ + y) - Λ h₀ - u₀ * y)
      (δ := δ) (C := 2 * Bsq) 1 (by simp) (fun x hx ↦ (hdq x hx).differentiableAt)
      (fun x hx ↦ by
        rw [(hdq x hx).deriv, pow_one]
        have hm := (deriv_cgf_finsetSumLaw_mvt_bounds hs hh₀ (hseg x hx)).2.1
        rwa [add_sub_cancel_left] at hm)
    exact (abs_le.mp hres).2.trans_eq (by rw [sq_abs]; push_cast; ring)
  have hadd : h₀ + δ = h₁ := by dsimp only [δ]; ring
  rw [hadd] at h0 hquad_up
  refine ⟨?_, h0, hquad_up⟩
  have h1δ := h1 δ ⟨min_le_right 0 δ, le_max_right 0 δ⟩; rwa [hadd] at h1δ

private lemma single_saddlepoint_rate_error {n : ℕ} {μ : Fin n → Measure ℝ}
    (hs : IsSakhanenkoSum μ 1) {h₀ h₁ : ℝ} (hh₀ : |h₀| ≤ 1 / 120) (hh₁ : |h₁| ≤ 1 / 120) :
    let Bsq : ℝ := ∫ x, x ^ 2 ∂finsetSumLaw μ; let Λ := cgf id (finsetSumLaw μ)
    let x : ℝ := deriv Λ h₁ - deriv Λ h₀
    let v₀ : ℝ := iteratedDeriv 2 Λ h₀; let v₁ : ℝ := iteratedDeriv 2 Λ h₁
    let I (h : ℝ) : ℝ := h * deriv Λ h - Λ h
    |(I h₁ - I h₀ - h₀ * x) - x ^ 2 / (2 * v₀)| ≤ 120 * |x| ^ 3 / Bsq ^ 2 ∧
      |v₀ / v₁ - 1| ≤ 100 * |x| / Bsq := by
  intro Bsq Λ x v₀ v₁ I
  have hBsq_pos := hs.integral_sq_finsetSumLaw_pos
  have hh₀_50 : |h₀| ≤ 1 / 50 := hh₀.trans (by norm_num)
  have hh₁_50 : |h₁| ≤ 1 / 50 := hh₁.trans (by norm_num)
  obtain ⟨hmvt_lo, hmvt_hi, hv_diff⟩ := deriv_cgf_finsetSumLaw_mvt_bounds hs hh₀_50 hh₁_50
  obtain ⟨hvb0_lo, _⟩ := iteratedDeriv_two_cgf_finsetSumLaw_bounds hs hh₀_50
  obtain ⟨hvb1_lo, _⟩ := iteratedDeriv_two_cgf_finsetSumLaw_bounds hs hh₁_50
  change (1 / 2 : ℝ) * Bsq ≤ v₀ at hvb0_lo; change (1 / 2 : ℝ) * Bsq ≤ v₁ at hvb1_lo
  have hv₀_pos : 0 < v₀ := by linarith
  have hv₁_pos : 0 < v₁ := by linarith
  set δ : ℝ := h₁ - h₀
  have hδ_le : |δ| ≤ 2 * |x| / Bsq := by
    change (1 / 2 : ℝ) * Bsq * |δ| ≤ |x| at hmvt_lo; rw [le_div_iff₀ hBsq_pos]; linarith
  have hx_le : |x| ≤ Bsq / 30 := by
    change |x| ≤ 2 * Bsq * |δ| at hmvt_hi
    calc |x| ≤ 2 * Bsq * |δ| := hmvt_hi
      _ ≤ 2 * Bsq * (1 / 60) := mul_le_mul_of_nonneg_left ((abs_sub h₁ h₀).trans (by linarith))
          (by positivity)
      _ = Bsq / 30 := by ring
  obtain ⟨hR1_bd, hR0_bd, _⟩ := cgf_finsetSumLaw_taylor_cube hs hh₀_50 hh₁_50
  set R₁ : ℝ := x - v₀ * δ; set R₀ : ℝ := Λ h₁ - Λ h₀ - deriv Λ h₀ * δ - (v₀ / 2) * δ ^ 2
  have hR₁_le : |R₁| ≤ 50 * x ^ 2 / Bsq := by
    have hδ2 : δ ^ 2 ≤ 4 * x ^ 2 / Bsq ^ 2 := by
      rw [← sq_abs δ, ← sq_abs x]
      exact (pow_le_pow_left₀ (abs_nonneg _) hδ_le 2).trans_eq (by ring)
    change |R₁| ≤ (25 / 2 : ℝ) * Bsq * δ ^ 2 at hR1_bd
    calc |R₁| ≤ (25 / 2 : ℝ) * Bsq * δ ^ 2 := hR1_bd
      _ ≤ (25 / 2 : ℝ) * Bsq * (4 * x ^ 2 / Bsq ^ 2) :=
          mul_le_mul_of_nonneg_left hδ2 (by positivity)
      _ = 50 * x ^ 2 / Bsq := by field_simp [hBsq_pos.ne']; ring
  have hR₁_sq : R₁ ^ 2 / (2 * v₀) ≤ 84 * |x| ^ 3 / Bsq ^ 2 := by
    have hx4 : x ^ 4 ≤ (Bsq / 30) * |x| ^ 3 := by
      rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, ← sq_abs x, show (|x| ^ 2) ^ 2 = |x| * |x| ^ 3 by ring]
      exact mul_le_mul_of_nonneg_right hx_le (by positivity)
    have hR1_2 : R₁ ^ 2 ≤ 2500 * ((Bsq / 30) * |x| ^ 3) / Bsq ^ 2 := by
      calc R₁ ^ 2 = |R₁| ^ 2 := (sq_abs R₁).symm
        _ ≤ (50 * x ^ 2 / Bsq) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hR₁_le 2
        _ = 2500 * x ^ 4 / Bsq ^ 2 := by ring
        _ ≤ 2500 * ((Bsq / 30) * |x| ^ 3) / Bsq ^ 2 := by gcongr
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc R₁ ^ 2 * Bsq ^ 2 ≤ (2500 * ((Bsq / 30) * |x| ^ 3) / Bsq ^ 2) * Bsq ^ 2 := by gcongr
      _ = (2500 / 30 : ℝ) * Bsq * |x| ^ 3 := by field_simp [hBsq_pos.ne']
      _ ≤ 84 * |x| ^ 3 * (2 * v₀) := by nlinarith [pow_nonneg (abs_nonneg x) 3]
  have hR₀_le : |R₀| ≤ 34 * |x| ^ 3 / Bsq ^ 2 := by
    have hδ3 : |δ| ^ 3 ≤ 8 * |x| ^ 3 / Bsq ^ 3 :=
      (pow_le_pow_left₀ (abs_nonneg _) hδ_le 3).trans_eq (by ring)
    change |R₀| ≤ (25 / 6 : ℝ) * Bsq * |δ| ^ 3 at hR0_bd
    calc |R₀| ≤ (25 / 6 : ℝ) * Bsq * |δ| ^ 3 := hR0_bd
      _ ≤ (25 / 6 : ℝ) * Bsq * (8 * |x| ^ 3 / Bsq ^ 3) :=
          mul_le_mul_of_nonneg_left hδ3 (by positivity)
      _ = (100 / 3 : ℝ) * |x| ^ 3 / Bsq ^ 2 := by field_simp [hBsq_pos.ne']; ring
      _ ≤ 34 * |x| ^ 3 / Bsq ^ 2 :=
          div_le_div_of_nonneg_right (by nlinarith [pow_nonneg (abs_nonneg x) 3]) (sq_nonneg Bsq)
  have hid : (I h₁ - I h₀ - h₀ * x) - x ^ 2 / (2 * v₀) = -(R₁ ^ 2 / (2 * v₀)) - R₀ := by
    dsimp only [I, R₁, R₀, x, δ]; field_simp [hv₀_pos.ne']; ring
  constructor
  · rw [hid]
    have htri : |-(R₁ ^ 2 / (2 * v₀)) - R₀| ≤ R₁ ^ 2 / (2 * v₀) + |R₀| := by
      have h1 := abs_sub (-(R₁ ^ 2 / (2 * v₀))) R₀
      rwa [abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg R₁) (by positivity))] at h1
    have hsum : 84 * |x| ^ 3 / Bsq ^ 2 + 34 * |x| ^ 3 / Bsq ^ 2 ≤ 120 * |x| ^ 3 / Bsq ^ 2 := by
      rw [← add_div, ← add_mul]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
        (sq_nonneg Bsq)
    exact htri.trans (by linarith)
  · change |v₁ - v₀| ≤ 25 * Bsq * |δ| at hv_diff
    rw [show v₀ / v₁ - 1 = (v₀ - v₁) / v₁ by field_simp [hv₁_pos.ne'], abs_div,
      abs_of_pos hv₁_pos, div_le_iff₀ hv₁_pos, abs_sub_comm]
    calc |v₁ - v₀| ≤ 25 * Bsq * |δ| := hv_diff
      _ ≤ 25 * Bsq * (2 * |x| / Bsq) := mul_le_mul_of_nonneg_left hδ_le (by positivity)
      _ = (100 * |x| / Bsq) * ((1 / 2 : ℝ) * Bsq) := by field_simp [hBsq_pos.ne']; ring
      _ ≤ (100 * |x| / Bsq) * v₁ := mul_le_mul_of_nonneg_left hvb1_lo (by positivity)

/-- Coupled saddlepoint shift bound at `|h₀| ≤ 1 / 120`:
`|t₀| ≤ 25 * h₀ ^ 2 * (B * B₀)` and `|t₀| ≤ 100 * s ^ 2 * B / B₀ ^ 3`. -/
theorem coupled_saddlepoint_shift_le {n₁ n₂ : ℕ} {μ₁ : Fin n₁ → Measure ℝ}
    {μ₂ : Fin n₂ → Measure ℝ} (hs₁ : IsSakhanenkoSum μ₁ 1) (hs₂ : IsSakhanenkoSum μ₂ 1)
    {h₀ : ℝ} (hh₀ : |h₀| ≤ 1 / 120) :
    let ν₁ := finsetSumLaw μ₁; let ν₂ := finsetSumLaw μ₂
    let B₁sq := ∫ x, x ^ 2 ∂ν₁; let B₂sq := ∫ x, x ^ 2 ∂ν₂; let B₀sq := B₁sq + B₂sq
    let B := Real.sqrt (B₁sq * B₂sq / B₀sq); let B₀ := Real.sqrt B₀sq
    let α₁ := Real.sqrt (B₁sq / B₂sq); let α₂ := Real.sqrt (B₂sq / B₁sq)
    let μ₁₀ := deriv (cgf id ν₁) h₀; let μ₂₀ := deriv (cgf id ν₂) h₀
    let s := μ₁₀ + μ₂₀; let t₀ := α₂ * μ₁₀ - α₁ * μ₂₀
    |t₀| ≤ 25 * h₀ ^ 2 * (B * B₀) ∧ |t₀| ≤ 100 * s ^ 2 * B / B₀ ^ 3 := by
  intro ν₁ ν₂ B₁sq B₂sq B₀sq B B₀ α₁ α₂ μ₁₀ μ₂₀ s t₀
  have hB₁ := hs₁.integral_sq_finsetSumLaw_pos; have hB₂ := hs₂.integral_sq_finsetSumLaw_pos
  obtain ⟨⟨hB₀sq_pos, _, _, hB₀_pos, _, _, hα₁_pos, hα₂_pos, _⟩,
    ⟨_, _, _, hα₂B₁, hα₁B₂⟩, _, _⟩ := coupled_param_identities hB₁ hB₂
  change 0 < B₀sq at hB₀sq_pos; change 0 < B₀ at hB₀_pos
  have hh₀_half : |h₀| ≤ 1 / 2 := hh₀.trans (by norm_num)
  have hm₁ := abs_deriv_cgf_finsetSumLaw_sub_le hs₁ hh₀_half
  have hm₂ := abs_deriv_cgf_finsetSumLaw_sub_le hs₂ hh₀_half
  have ht₀_eq : t₀ = α₂ * (μ₁₀ - B₁sq * h₀) - α₁ * (μ₂₀ - B₂sq * h₀) := by
    dsimp only [t₀]; linear_combination h₀ * hα₂B₁ - h₀ * hα₁B₂
  have ht₀_h : |t₀| ≤ 25 * h₀ ^ 2 * (B * B₀) := by
    rw [ht₀_eq]
    calc |α₂ * (μ₁₀ - B₁sq * h₀) - α₁ * (μ₂₀ - B₂sq * h₀)|
        ≤ α₂ * |μ₁₀ - B₁sq * h₀| + α₁ * |μ₂₀ - B₂sq * h₀| := by
          refine (abs_sub _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_pos hα₂_pos, abs_of_pos hα₁_pos]
      _ ≤ α₂ * ((25 / 2 : ℝ) * B₁sq * h₀ ^ 2) + α₁ * ((25 / 2 : ℝ) * B₂sq * h₀ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hm₁ hα₂_pos.le)
            (mul_le_mul_of_nonneg_left hm₂ hα₁_pos.le)
      _ = (25 / 2 : ℝ) * h₀ ^ 2 * (α₂ * B₁sq + α₁ * B₂sq) := by ring
      _ = 25 * h₀ ^ 2 * (B * B₀) := by rw [hα₂B₁, hα₁B₂]; ring
  have hs_lo := abs_sum_deriv_cgf_ge hs₁ hs₂ (hh₀.trans (by norm_num))
  have hh₀_sq : h₀ ^ 2 ≤ 4 * s ^ 2 / B₀sq ^ 2 := by
    have hh₀_le : |h₀| ≤ 2 * |s| / B₀sq := by rw [le_div_iff₀ hB₀sq_pos]; linarith
    rw [← sq_abs h₀, ← sq_abs s]
    exact (pow_le_pow_left₀ (abs_nonneg h₀) hh₀_le 2).trans_eq (by ring)
  refine ⟨ht₀_h, ht₀_h.trans ?_⟩
  have hB₀_sq := Real.sq_sqrt hB₀sq_pos.le
  calc 25 * h₀ ^ 2 * (B * B₀) ≤ 25 * (4 * s ^ 2 / B₀sq ^ 2) * (B * B₀) := by gcongr
    _ = 100 * s ^ 2 * B / B₀ ^ 3 := by rw [← hB₀_sq]; field_simp [hB₀_pos.ne']; ring

private lemma harmonic_var_bounds_aux {B₁sq B₂sq v₁ v₂ : ℝ}
    (hB₁ : 0 < B₁sq) (hB₂ : 0 < B₂sq)
    (hv1_lo : 1 / 2 * B₁sq ≤ v₁) (hv1_hi : v₁ ≤ 2 * B₁sq)
    (hv2_lo : 1 / 2 * B₂sq ≤ v₂) (hv2_hi : v₂ ≤ 2 * B₂sq) :
    (1 / 2 : ℝ) * (B₁sq + B₂sq) ≤ (B₁sq + B₂sq) ^ 2 / (B₁sq * B₂sq) * v₁ * v₂ / (v₁ + v₂) ∧
      (B₁sq + B₂sq) ^ 2 / (B₁sq * B₂sq) * v₁ * v₂ / (v₁ + v₂) ≤ 2 * (B₁sq + B₂sq) := by
  have hv1_pos : 0 < v₁ := by linarith
  have hv2_pos : 0 < v₂ := by linarith
  have hv_sum : 0 < v₁ + v₂ := add_pos hv1_pos hv2_pos
  have hB₁_le : B₁sq ≤ 2 * v₁ := by linarith
  have hB₂_le : B₂sq ≤ 2 * v₂ := by linarith
  constructor
  · rw [le_div_iff₀ hv_sum]
    have hmul : (B₁sq * B₂sq) * (v₁ + v₂) ≤ 2 * (B₁sq + B₂sq) * (v₁ * v₂) := by
      have h1 : B₁sq * B₂sq * v₁ ≤ 2 * B₁sq * (v₁ * v₂) := calc
        B₁sq * B₂sq * v₁ = B₁sq * v₁ * B₂sq := by ring
        _ ≤ B₁sq * v₁ * (2 * v₂) := mul_le_mul_of_nonneg_left hB₂_le (mul_pos hB₁ hv1_pos).le
        _ = 2 * B₁sq * (v₁ * v₂) := by ring
      have h2 : B₁sq * B₂sq * v₂ ≤ 2 * B₂sq * (v₁ * v₂) := calc
        B₁sq * B₂sq * v₂ = B₂sq * v₂ * B₁sq := by ring
        _ ≤ B₂sq * v₂ * (2 * v₁) := mul_le_mul_of_nonneg_left hB₁_le (mul_pos hB₂ hv2_pos).le
        _ = 2 * B₂sq * (v₁ * v₂) := by ring
      linarith
    calc (1 / 2 : ℝ) * (B₁sq + B₂sq) * (v₁ + v₂)
        = ((B₁sq + B₂sq) / (2 * (B₁sq * B₂sq))) * ((B₁sq * B₂sq) * (v₁ + v₂)) := by
            field_simp [hB₁.ne', hB₂.ne']
      _ ≤ ((B₁sq + B₂sq) / (2 * (B₁sq * B₂sq))) * (2 * (B₁sq + B₂sq) * (v₁ * v₂)) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (B₁sq + B₂sq) ^ 2 / (B₁sq * B₂sq) * v₁ * v₂ := by field_simp [hB₁.ne', hB₂.ne']
  · rw [div_le_iff₀ hv_sum]
    have hmul : (B₁sq + B₂sq) * (v₁ * v₂) ≤ 2 * (B₁sq * B₂sq) * (v₁ + v₂) := by
      have ha : B₂sq * (v₁ * v₂) ≤ 2 * B₁sq * B₂sq * v₂ := calc
        B₂sq * (v₁ * v₂) = B₂sq * v₂ * v₁ := by ring
        _ ≤ B₂sq * v₂ * (2 * B₁sq) := mul_le_mul_of_nonneg_left hv1_hi (mul_pos hB₂ hv2_pos).le
        _ = 2 * B₁sq * B₂sq * v₂ := by ring
      have hb : B₁sq * (v₁ * v₂) ≤ 2 * B₁sq * B₂sq * v₁ := calc
        B₁sq * (v₁ * v₂) = B₁sq * v₁ * v₂ := by ring
        _ ≤ B₁sq * v₁ * (2 * B₂sq) := mul_le_mul_of_nonneg_left hv2_hi (mul_pos hB₁ hv1_pos).le
        _ = 2 * B₁sq * B₂sq * v₁ := by ring
      linarith
    calc (B₁sq + B₂sq) ^ 2 / (B₁sq * B₂sq) * v₁ * v₂
        = ((B₁sq + B₂sq) / (B₁sq * B₂sq)) * ((B₁sq + B₂sq) * (v₁ * v₂)) := by ring
      _ ≤ ((B₁sq + B₂sq) / (B₁sq * B₂sq)) * (2 * (B₁sq * B₂sq) * (v₁ + v₂)) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = 2 * (B₁sq + B₂sq) * (v₁ + v₂) := by field_simp [hB₁.ne', hB₂.ne']

/-- Coupled harmonic conditional variance bounds at `|h₀| ≤ 1 / 120`:
`(1 / 2) * B₀sq ≤ vs ≤ 2 * B₀sq` and `|vs - B₀sq| ≤ 200 * |s|`. -/
theorem coupled_saddlepoint_var_bounds {n₁ n₂ : ℕ} {μ₁ : Fin n₁ → Measure ℝ}
    {μ₂ : Fin n₂ → Measure ℝ} (hs₁ : IsSakhanenkoSum μ₁ 1) (hs₂ : IsSakhanenkoSum μ₂ 1)
    {h₀ : ℝ} (hh₀ : |h₀| ≤ 1 / 120) :
    let ν₁ := finsetSumLaw μ₁; let ν₂ := finsetSumLaw μ₂
    let B₁sq := ∫ x, x ^ 2 ∂ν₁; let B₂sq := ∫ x, x ^ 2 ∂ν₂; let B₀sq := B₁sq + B₂sq
    let α₁ := Real.sqrt (B₁sq / B₂sq); let α₂ := Real.sqrt (B₂sq / B₁sq); let α₀ := α₁ + α₂
    let μ₁₀ := deriv (cgf id ν₁) h₀; let μ₂₀ := deriv (cgf id ν₂) h₀; let s := μ₁₀ + μ₂₀
    let v₁ := iteratedDeriv 2 (cgf id ν₁) h₀; let v₂ := iteratedDeriv 2 (cgf id ν₂) h₀
    let vs := α₀ ^ 2 * v₁ * v₂ / (v₁ + v₂)
    (1 / 2 : ℝ) * B₀sq ≤ vs ∧ vs ≤ 2 * B₀sq ∧ |vs - B₀sq| ≤ 200 * |s| := by
  intro ν₁ ν₂ B₁sq B₂sq B₀sq α₁ α₂ α₀ μ₁₀ μ₂₀ s v₁ v₂ vs
  have hB₁ := hs₁.integral_sq_finsetSumLaw_pos; have hB₂ := hs₂.integral_sq_finsetSumLaw_pos
  obtain ⟨⟨hB₀sq_pos, _, _, _, _, _, _, _, _⟩, ⟨_, _, hα₀_eq, _, _⟩, _, _⟩ :=
    coupled_param_identities hB₁ hB₂
  change 0 < B₀sq at hB₀sq_pos; change α₀ = B₀sq / (Real.sqrt B₁sq * Real.sqrt B₂sq) at hα₀_eq
  have hh₀_50 : |h₀| ≤ 1 / 50 := hh₀.trans (by norm_num)
  have hh₀_half : |h₀| ≤ 1 / 2 := hh₀.trans (by norm_num)
  obtain ⟨hv1_lo, hv1_hi⟩ := iteratedDeriv_two_cgf_finsetSumLaw_bounds hs₁ hh₀_50
  obtain ⟨hv2_lo, hv2_hi⟩ := iteratedDeriv_two_cgf_finsetSumLaw_bounds hs₂ hh₀_50
  have hv1_pos : 0 < v₁ := by linarith
  have hv2_pos : 0 < v₂ := by linarith
  have hα₀_sq : α₀ ^ 2 = B₀sq ^ 2 / (B₁sq * B₂sq) := by
    rw [hα₀_eq, div_pow, mul_pow, Real.sq_sqrt hB₁.le, Real.sq_sqrt hB₂.le]
  have hvs_bd : (1 / 2 : ℝ) * B₀sq ≤ vs ∧ vs ≤ 2 * B₀sq := by
    simpa only [vs, hα₀_sq] using harmonic_var_bounds_aux hB₁ hB₂ hv1_lo hv1_hi hv2_lo hv2_hi
  have hv1_sub := abs_iteratedDeriv_two_cgf_finsetSumLaw_sub_le hs₁ hh₀_half
  have hv2_sub := abs_iteratedDeriv_two_cgf_finsetSumLaw_sub_le hs₂ hh₀_half
  change |v₁ - B₁sq| ≤ 25 * B₁sq * |h₀| at hv1_sub
  change |v₂ - B₂sq| ≤ 25 * B₂sq * |h₀| at hv2_sub
  have hdiff_id : vs - B₀sq =
      B₀sq * (v₁ * ((v₂ - B₂sq) / B₂sq) + v₂ * ((v₁ - B₁sq) / B₁sq)) / (v₁ + v₂) := by
    have hB₁_ne : B₁sq ≠ 0 := hB₁.ne'; have hB₂_ne : B₂sq ≠ 0 := hB₂.ne'
    have hv_ne : v₁ + v₂ ≠ 0 := (add_pos hv1_pos hv2_pos).ne'
    dsimp only [vs]; rw [hα₀_sq]; dsimp only [B₀sq]
    field_simp [hB₁_ne, hB₂_ne, hv_ne]; ring
  have hs_lo := abs_sum_deriv_cgf_ge hs₁ hs₂ hh₀_50
  refine ⟨hvs_bd.1, hvs_bd.2, ?_⟩
  rw [hdiff_id, abs_div, abs_mul, abs_of_pos hB₀sq_pos, abs_of_pos (add_pos hv1_pos hv2_pos)]
  have he1 : |(v₁ - B₁sq) / B₁sq| ≤ 25 * |h₀| := by
    rw [abs_div, abs_of_pos hB₁, div_le_iff₀ hB₁]; linarith
  have he2 : |(v₂ - B₂sq) / B₂sq| ≤ 25 * |h₀| := by
    rw [abs_div, abs_of_pos hB₂, div_le_iff₀ hB₂]; linarith
  have hnum : |v₁ * ((v₂ - B₂sq) / B₂sq) + v₂ * ((v₁ - B₁sq) / B₁sq)| ≤
      (v₁ + v₂) * (25 * |h₀|) :=
    (abs_add_le _ _).trans <| by
      rw [abs_mul, abs_mul, abs_of_pos hv1_pos, abs_of_pos hv2_pos]
      calc v₁ * |(v₂ - B₂sq) / B₂sq| + v₂ * |(v₁ - B₁sq) / B₁sq|
          ≤ v₁ * (25 * |h₀|) + v₂ * (25 * |h₀|) :=
            add_le_add (mul_le_mul_of_nonneg_left he2 hv1_pos.le)
              (mul_le_mul_of_nonneg_left he1 hv2_pos.le)
        _ = (v₁ + v₂) * (25 * |h₀|) := by ring
  calc B₀sq * |v₁ * ((v₂ - B₂sq) / B₂sq) + v₂ * ((v₁ - B₁sq) / B₁sq)| / (v₁ + v₂)
      ≤ B₀sq * ((v₁ + v₂) * (25 * |h₀|)) / (v₁ + v₂) := by gcongr
    _ = 50 * ((1 / 2 : ℝ) * B₀sq * |h₀|) := by field_simp [(add_pos hv1_pos hv2_pos).ne']; ring
    _ ≤ 50 * |s| := mul_le_mul_of_nonneg_left hs_lo (by norm_num)
    _ ≤ 200 * |s| := by linarith [abs_nonneg s]

/-- Coupled saddlepoint cubic rate-function expansion and variance-ratio perturbation bounds for
`(μ₁₀ + u / α₀ = deriv Λ₁ h₁)` and `(μ₂₀ - u / α₀ = deriv Λ₂ h₂)` across
`|h₀|, |h₁|, |h₂| ≤ 1 / 120`. -/
theorem coupled_saddlepoint_rate_and_var_approx {n₁ n₂ : ℕ} {μ₁ : Fin n₁ → Measure ℝ}
    {μ₂ : Fin n₂ → Measure ℝ} (hs₁ : IsSakhanenkoSum μ₁ 1) (hs₂ : IsSakhanenkoSum μ₂ 1)
    {h₀ h₁ h₂ u : ℝ} (hh₀ : |h₀| ≤ 1 / 120) (hh₁ : |h₁| ≤ 1 / 120) (hh₂ : |h₂| ≤ 1 / 120)
    (hu₁ : deriv (cgf id (finsetSumLaw μ₁)) h₀ +
        u / (Real.sqrt ((∫ x, x ^ 2 ∂finsetSumLaw μ₁) / (∫ x, x ^ 2 ∂finsetSumLaw μ₂)) +
          Real.sqrt ((∫ x, x ^ 2 ∂finsetSumLaw μ₂) / (∫ x, x ^ 2 ∂finsetSumLaw μ₁))) =
      deriv (cgf id (finsetSumLaw μ₁)) h₁)
    (hu₂ : deriv (cgf id (finsetSumLaw μ₂)) h₀ -
        u / (Real.sqrt ((∫ x, x ^ 2 ∂finsetSumLaw μ₁) / (∫ x, x ^ 2 ∂finsetSumLaw μ₂)) +
          Real.sqrt ((∫ x, x ^ 2 ∂finsetSumLaw μ₂) / (∫ x, x ^ 2 ∂finsetSumLaw μ₁))) =
      deriv (cgf id (finsetSumLaw μ₂)) h₂) :
    let ν₁ := finsetSumLaw μ₁; let ν₂ := finsetSumLaw μ₂
    let B₁sq := ∫ x, x ^ 2 ∂ν₁; let B₂sq := ∫ x, x ^ 2 ∂ν₂; let B₀sq := B₁sq + B₂sq
    let B := Real.sqrt (B₁sq * B₂sq / B₀sq); let B₀ := Real.sqrt B₀sq
    let α₁ := Real.sqrt (B₁sq / B₂sq); let α₂ := Real.sqrt (B₂sq / B₁sq); let α₀ := α₁ + α₂
    let Λ₁ := cgf id ν₁; let Λ₂ := cgf id ν₂
    let v₁ := iteratedDeriv 2 Λ₁ h₀; let v₂ := iteratedDeriv 2 Λ₂ h₀
    let vs := α₀ ^ 2 * v₁ * v₂ / (v₁ + v₂)
    let I₁ := h₁ * deriv Λ₁ h₁ - Λ₁ h₁; let I₂ := h₂ * deriv Λ₂ h₂ - Λ₂ h₂
    let I₀ := (h₀ * deriv Λ₁ h₀ - Λ₁ h₀) + (h₀ * deriv Λ₂ h₀ - Λ₂ h₀)
    let v₁h := iteratedDeriv 2 Λ₁ h₁; let v₂h := iteratedDeriv 2 Λ₂ h₂
    |(I₁ + I₂ - I₀) - u ^ 2 / (2 * vs)| ≤ 120 * |u| ^ 3 / (B * B₀ ^ 3) ∧
      |v₁ / v₁h - 1| ≤ 100 * |u| / (B * B₀) ∧
      |v₂ / v₂h - 1| ≤ 100 * |u| / (B * B₀) := by
  intro ν₁ ν₂ B₁sq B₂sq B₀sq B B₀ α₁ α₂ α₀ Λ₁ Λ₂ v₁ v₂ vs I₁ I₂ I₀ v₁h v₂h
  have hB₁ := hs₁.integral_sq_finsetSumLaw_pos; have hB₂ := hs₂.integral_sq_finsetSumLaw_pos
  obtain ⟨⟨hB₀sq_pos, _, hB_pos, hB₀_pos, _, _, _, _, hα₀_pos⟩, ⟨_, hα₀_eq, _, _, _⟩,
    ⟨hinv1_eq, hinv1_le, hinv2_eq, hinv2_le⟩, ⟨_, _, _, _, hsq_sum⟩⟩ :=
    coupled_param_identities hB₁ hB₂
  change 0 < B at hB_pos; change 0 < B₀ at hB₀_pos; change 0 < α₀ at hα₀_pos
  change α₀ = B₀ / B at hα₀_eq
  change 1 / (α₀ * B₁sq) = (B₂sq / B₀sq) / (B * B₀) at hinv1_eq
  change 1 / (α₀ * B₂sq) = (B₁sq / B₀sq) / (B * B₀) at hinv2_eq
  have hh₀_50 : |h₀| ≤ 1 / 50 := hh₀.trans (by norm_num)
  have hv1_pos : 0 < v₁ := by linarith [(iteratedDeriv_two_cgf_finsetSumLaw_bounds hs₁ hh₀_50).1]
  have hv2_pos : 0 < v₂ := by linarith [(iteratedDeriv_two_cgf_finsetSumLaw_bounds hs₂ hh₀_50).1]
  obtain ⟨hR1, hV1⟩ := single_saddlepoint_rate_error hs₁ hh₀ hh₁
  obtain ⟨hR2, hV2⟩ := single_saddlepoint_rate_error hs₂ hh₀ hh₂
  have hx1 : deriv Λ₁ h₁ - deriv Λ₁ h₀ = u / α₀ := by linarith
  have hx2 : deriv Λ₂ h₂ - deriv Λ₂ h₀ = -(u / α₀) := by linarith
  change |((h₁ * deriv Λ₁ h₁ - Λ₁ h₁) - (h₀ * deriv Λ₁ h₀ - Λ₁ h₀) -
    h₀ * (deriv Λ₁ h₁ - deriv Λ₁ h₀)) - (deriv Λ₁ h₁ - deriv Λ₁ h₀) ^ 2 / (2 * v₁)| ≤
    120 * |deriv Λ₁ h₁ - deriv Λ₁ h₀| ^ 3 / B₁sq ^ 2 at hR1
  change |v₁ / v₁h - 1| ≤ 100 * |deriv Λ₁ h₁ - deriv Λ₁ h₀| / B₁sq at hV1
  change |((h₂ * deriv Λ₂ h₂ - Λ₂ h₂) - (h₀ * deriv Λ₂ h₀ - Λ₂ h₀) -
    h₀ * (deriv Λ₂ h₂ - deriv Λ₂ h₀)) - (deriv Λ₂ h₂ - deriv Λ₂ h₀) ^ 2 / (2 * v₂)| ≤
    120 * |deriv Λ₂ h₂ - deriv Λ₂ h₀| ^ 3 / B₂sq ^ 2 at hR2
  change |v₂ / v₂h - 1| ≤ 100 * |deriv Λ₂ h₂ - deriv Λ₂ h₀| / B₂sq at hV2
  rw [hx1] at hR1 hV1; rw [hx2, abs_neg] at hR2 hV2
  have hquad_id : (u / α₀) ^ 2 / (2 * v₁) + (-(u / α₀)) ^ 2 / (2 * v₂) = u ^ 2 / (2 * vs) := by
    dsimp only [vs]
    field_simp [hα₀_pos.ne', hv1_pos.ne', hv2_pos.ne', (add_pos hv1_pos hv2_pos).ne']; ring
  have hrate : |(I₁ + I₂ - I₀) - u ^ 2 / (2 * vs)| ≤ 120 * |u| ^ 3 / (B * B₀ ^ 3) := by
    have hid : (I₁ + I₂ - I₀) - u ^ 2 / (2 * vs) =
        (((h₁ * deriv Λ₁ h₁ - Λ₁ h₁) - (h₀ * deriv Λ₁ h₀ - Λ₁ h₀) - h₀ * (u / α₀)) -
          (u / α₀) ^ 2 / (2 * v₁)) +
        (((h₂ * deriv Λ₂ h₂ - Λ₂ h₂) - (h₀ * deriv Λ₂ h₀ - Λ₂ h₀) - h₀ * (-(u / α₀))) -
          (-(u / α₀)) ^ 2 / (2 * v₂)) := by
      rw [← hquad_id]; dsimp only [I₁, I₂, I₀]; ring
    rw [hid]
    have htri := (abs_add_le _ _).trans (add_le_add hR1 hR2)
    have hcube : ∀ {B_side w_side : ℝ}, 1 / (α₀ * B_side) = w_side / (B * B₀) →
        120 * |u / α₀| ^ 3 / B_side ^ 2 = w_side ^ 2 * (120 * |u| ^ 3 / (B * B₀ ^ 3)) := by
      intro B_side w_side hinv
      have h1 : 1 / (α₀ * B_side) ^ 2 = w_side ^ 2 / (B * B₀) ^ 2 := by
        rw [← one_div_pow, hinv, div_pow]
      rw [abs_div, abs_of_pos hα₀_pos, div_pow]
      calc 120 * (|u| ^ 3 / α₀ ^ 3) / B_side ^ 2
          = 120 * |u| ^ 3 * (1 / α₀) * (1 / (α₀ * B_side) ^ 2) := by ring
        _ = 120 * |u| ^ 3 * (B / B₀) * (w_side ^ 2 / (B * B₀) ^ 2) := by
            rw [h1, hα₀_eq, one_div_div]
        _ = w_side ^ 2 * (120 * |u| ^ 3 / (B * B₀ ^ 3)) := by field_simp [hB_pos.ne', hB₀_pos.ne']
    rw [hcube hinv1_eq, hcube hinv2_eq, ← add_mul] at htri
    exact htri.trans (mul_le_of_le_one_left (by positivity) (by linarith [hsq_sum]))
  have hvar_bd : ∀ {v_a v_b B_side : ℝ}, |v_a / v_b - 1| ≤ 100 * |u / α₀| / B_side →
      1 / (α₀ * B_side) ≤ 1 / (B * B₀) → |v_a / v_b - 1| ≤ 100 * |u| / (B * B₀) := by
    intro v_a v_b B_side hV hinv
    refine hV.trans ?_; rw [abs_div, abs_of_pos hα₀_pos]
    calc 100 * (|u| / α₀) / B_side = 100 * |u| * (1 / (α₀ * B_side)) := by ring
      _ ≤ 100 * |u| * (1 / (B * B₀)) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 100 * |u| / (B * B₀) := by ring
  exact ⟨hrate, hvar_bd hV1 hinv1_le, hvar_bd hV2 hinv2_le⟩

end CoupledSaddlepoint

end ProbabilityTheory
