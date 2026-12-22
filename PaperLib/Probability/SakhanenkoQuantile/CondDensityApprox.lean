/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SakhanenkoQuantile.CoupledSaddlepoint

import PaperLib.Probability.Concentration.KmtQuantileCoupling
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Conditional Density Gaussian Sandwich for Smooth Sakhanenko Sums

This module establishes a two-sided pointwise Gaussian sandwich and exponential outer tail decay
bounds for `ProbabilityTheory.smoothCondDensity` of two independent smooth Sakhanenko sums
`(finsetSumLaw μ₁, finsetSumLaw μ₂)`.

## Main declarations

* `ProbabilityTheory.sakhanenko_smoothCondDensity_sandwich`: two-sided pointwise Gaussian sandwich
  on `|t - t₀| ≤ c₂ * B * B₀` (with `16 * CE * c₂ ≤ 1`) and exponential outer tail integral bounds
  on `Ioi (t₀ + c₂ * B * B₀)` and `Iio (t₀ - c₂ * B * B₀)` for `smoothCondDensity`.

## References

* Ion Grama, Michael Nussbaum, *A functional Hungarian construction for sums of independent
  random variables*, arXiv:2412.15043 (2002) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Conditional Density Gaussian Sandwich and Outer Tail Decay -/

section CondDensitySandwich

private lemma sqrt_ratio_sandwich {r δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ_half : δ ≤ 1 / 2)
    (hr : |r - 1| ≤ δ) :
    Real.exp (-2 * δ) ≤ Real.sqrt r ∧ Real.sqrt r ≤ Real.exp δ := by
  have hr_pos : 0 < r := by linarith [(abs_le.mp hr).1]
  have hfac : (Real.sqrt r - 1) * (Real.sqrt r + 1) = r - 1 := by
    have hsq := Real.sq_sqrt hr_pos.le; nlinarith
  have habs_sq : |Real.sqrt r - 1| ≤ δ := by
    have hmul : |Real.sqrt r - 1| * (Real.sqrt r + 1) = |r - 1| := by
      rw [← abs_of_pos (by linarith [Real.sqrt_nonneg r] : 0 < Real.sqrt r + 1), ← abs_mul, hfac]
    nlinarith [abs_nonneg (Real.sqrt r - 1), Real.sqrt_nonneg r]
  exact ⟨(exp_neg_two_mul_le_one_sub hδ_nn hδ_half).trans (by linarith [(abs_le.mp habs_sq).1]),
    (by linarith [(abs_le.mp habs_sq).2] : Real.sqrt r ≤ 1 + δ).trans
      (by linarith [Real.add_one_le_exp δ])⟩

private lemma ratio_le_one_add_cube {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a / b ≤ 1 + a ^ 3 / b ^ 3 := by
  rcases le_total (a / b) 1 with hr | hr
  · linarith [show 0 ≤ a ^ 3 / b ^ 3 by positivity]
  · rw [← div_pow]; nlinarith [sq_nonneg (a / b)]

private lemma sqrt_harmonic_prefactor {α₀ v₁ v₂ v₁h v₂h vs : ℝ}
    (hα₀ : 0 < α₀) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hv₁h : 0 < v₁h) (hv₂h : 0 < v₂h)
    (hvs : vs = α₀ ^ 2 * v₁ * v₂ / (v₁ + v₂)) :
    α₀⁻¹ * (Real.sqrt (2 * Real.pi * v₁h))⁻¹ * (Real.sqrt (2 * Real.pi * v₂h))⁻¹ /
        (Real.sqrt (2 * Real.pi * (v₁ + v₂)))⁻¹ =
      (Real.sqrt (2 * Real.pi * vs))⁻¹ * (Real.sqrt (v₁ / v₁h) * Real.sqrt (v₂ / v₂h)) := by
  have hv₀ := add_pos hv₁ hv₂
  have hvs_pos : 0 < vs := by rw [hvs]; positivity
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  simp only [div_pow, mul_pow, inv_pow]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hvs]
  field_simp [hα₀.ne', hv₁.ne', hv₂.ne', hv₁h.ne', hv₂h.ne', hv₀.ne', Real.pi_ne_zero]

private lemma condDensity_exp_sandwich
    {α₀ p₁ p₂ M G₀ G₁ G₂ φu r d ε₁ ε₀ δv ed err : ℝ}
    (hα₀ : 0 < α₀) (hG₀ : 0 < G₀) (hG₁ : 0 < G₁) (hG₂ : 0 < G₂) (hφu : 0 < φu) (hM : 0 < M)
    (hp₁_lo : G₁ * Real.exp (-2 * ε₁) ≤ p₁) (hp₁_hi : p₁ ≤ G₁ * Real.exp ε₁)
    (hp₂_lo : G₂ * Real.exp (-2 * ε₁) ≤ p₂) (hp₂_hi : p₂ ≤ G₂ * Real.exp ε₁)
    (hM_lo : G₀ * Real.exp (-2 * ε₀) ≤ M) (hM_hi : M ≤ G₀ * Real.exp ε₀)
    (hpref : α₀⁻¹ * G₁ * G₂ / G₀ = φu * r * Real.exp (-d))
    (hr_lo : Real.exp (-4 * δv) ≤ r) (hr_hi : r ≤ Real.exp (2 * δv)) (hd : |d| ≤ ed)
    (hlo_sum : 4 * ε₁ + ε₀ + 4 * δv + ed ≤ err)
    (hhi_sum : 2 * ε₁ + 2 * ε₀ + 2 * δv + ed ≤ err) :
    φu * Real.exp (-err) ≤ α₀⁻¹ * p₁ * p₂ / M ∧ α₀⁻¹ * p₁ * p₂ / M ≤ φu * Real.exp err := by
  have hp₁_nn : 0 ≤ p₁ := (mul_pos hG₁ (Real.exp_pos _)).le.trans hp₁_lo
  have hp₂_nn : 0 ≤ p₂ := (mul_pos hG₂ (Real.exp_pos _)).le.trans hp₂_lo
  have hd_lo : Real.exp (-ed) ≤ Real.exp (-d) :=
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp hd).2])
  have hd_hi : Real.exp (-d) ≤ Real.exp ed :=
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp hd).1])
  constructor
  · have hnum : α₀⁻¹ * G₁ * G₂ * Real.exp (-4 * ε₁) ≤ α₀⁻¹ * p₁ * p₂ := by
      rw [show (-4 : ℝ) * ε₁ = -2 * ε₁ + -2 * ε₁ by ring, Real.exp_add]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul hp₁_lo hp₂_lo (by positivity) hp₁_nn)
        (inv_nonneg.mpr hα₀.le)
      linarith
    have hdiv := div_le_div₀ (by positivity) hnum hM hM_hi
    rw [show α₀⁻¹ * G₁ * G₂ * Real.exp (-4 * ε₁) / (G₀ * Real.exp ε₀) =
      (α₀⁻¹ * G₁ * G₂ / G₀) * (Real.exp (-4 * ε₁) / Real.exp ε₀) by ring, hpref, ← Real.exp_sub,
      show -4 * ε₁ - ε₀ = -(4 * ε₁ + ε₀) by ring] at hdiv
    refine le_trans ?_ hdiv
    calc φu * Real.exp (-err) ≤ φu * Real.exp (-(4 * ε₁ + ε₀ + 4 * δv + ed)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hφu.le
      _ = φu * (Real.exp (-4 * δv) * Real.exp (-ed) * Real.exp (-(4 * ε₁ + ε₀))) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ φu * (r * Real.exp (-d) * Real.exp (-(4 * ε₁ + ε₀))) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul hr_lo hd_lo (Real.exp_pos _).le ((Real.exp_pos _).le.trans hr_lo))
            (Real.exp_pos _).le) hφu.le
      _ = _ := by ring
  · have hnum : α₀⁻¹ * p₁ * p₂ ≤ α₀⁻¹ * G₁ * G₂ * Real.exp (2 * ε₁) := by
      rw [show (2 : ℝ) * ε₁ = ε₁ + ε₁ by ring, Real.exp_add]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul hp₁_hi hp₂_hi hp₂_nn (by positivity))
        (inv_nonneg.mpr hα₀.le)
      linarith
    have hdiv := div_le_div₀ (by positivity)
      hnum (mul_pos hG₀ (Real.exp_pos _)) hM_lo
    rw [show α₀⁻¹ * G₁ * G₂ * Real.exp (2 * ε₁) / (G₀ * Real.exp (-2 * ε₀)) =
      (α₀⁻¹ * G₁ * G₂ / G₀) * (Real.exp (2 * ε₁) / Real.exp (-2 * ε₀)) by ring, hpref,
      ← Real.exp_sub, show 2 * ε₁ - (-2 * ε₀) = 2 * ε₁ + 2 * ε₀ by ring] at hdiv
    refine hdiv.trans ?_
    calc φu * r * Real.exp (-d) * Real.exp (2 * ε₁ + 2 * ε₀)
        = φu * (r * Real.exp (-d) * Real.exp (2 * ε₁ + 2 * ε₀)) := by ring
      _ ≤ φu * (Real.exp (2 * δv) * Real.exp ed * Real.exp (2 * ε₁ + 2 * ε₀)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul hr_hi hd_hi (Real.exp_pos _).le (Real.exp_pos (2 * δv)).le)
            (Real.exp_pos _).le) hφu.le
      _ = φu * Real.exp (2 * ε₁ + 2 * ε₀ + 2 * δv + ed) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ φu * Real.exp err := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hhi_sum) hφu.le

private lemma local_clt_density_sandwich {n : ℕ} {μ : Fin n → Measure ℝ} {mu h : ℝ}
    (hs : IsSmoothSakhanenkoSum μ 1 mu) (hB : 1 ≤ Real.sqrt (∫ y, y ^ 2 ∂finsetSumLaw μ))
    (hh : |h| ≤ 1 / 120) (err : ℝ)
    (herr_le : 700000 * (1 + mu) / Real.sqrt (∫ y, y ^ 2 ∂finsetSumLaw μ) ≤ err)
    (herr_half : err ≤ 1 / 2) :
    let ν := finsetSumLaw μ; let μh := deriv (cgf id ν) h; let vh := iteratedDeriv 2 (cgf id ν) h
    let G := (Real.sqrt (2 * Real.pi * vh))⁻¹ * Real.exp (-(h * μh - cgf id ν h))
    G * Real.exp (-2 * err) ≤ ν.charFunDensity μh ∧
      ν.charFunDensity μh ≤ G * Real.exp err ∧ (1 / 2 : ℝ) * G ≤ ν.charFunDensity μh := by
  intro ν μh vh G
  have hmu : 0 < mu := ((isSmoothSakhanenkoSum_def _ _ _).mp hs).2.1
  have herr_nn : 0 ≤ err := le_trans (by positivity) herr_le
  have hvh_pos : 0 < vh := by
    have h1 := (iteratedDeriv_two_cgf_finsetSumLaw_bounds hs.1 (hh.trans (by norm_num))).1
    linarith [hs.1.integral_sq_finsetSumLaw_pos]
  have hG_pos : 0 < G := by dsimp only [G]; positivity
  have hclt := (sakhanenko_charFunDensity_local_clt_explicit hs hB hh).trans herr_le
  change |ν.charFunDensity μh / G - 1| ≤ err at hclt
  obtain ⟨hlo, hhi⟩ := abs_le.mp hclt
  have h1 : Real.exp (-2 * err) ≤ ν.charFunDensity μh / G :=
    (exp_neg_two_mul_le_one_sub herr_nn herr_half).trans (by linarith)
  have h2 : ν.charFunDensity μh / G ≤ Real.exp err :=
    (by linarith : ν.charFunDensity μh / G ≤ 1 + err).trans
      (by linarith [Real.add_one_le_exp err])
  have h3 : (1 / 2 : ℝ) ≤ ν.charFunDensity μh / G := by linarith
  exact ⟨by rw [mul_comm]; exact (le_div_iff₀ hG_pos).mp h1,
    by rw [mul_comm]; exact (div_le_iff₀ hG_pos).mp h2, (le_div_iff₀ hG_pos).mp h3⟩

private lemma outer_tail_exponent_bound {n₁ n₂ : ℕ} {μ₁ : Fin n₁ → Measure ℝ}
    {μ₂ : Fin n₂ → Measure ℝ} (hs₁ : IsSakhanenkoSum μ₁ 1) (hs₂ : IsSakhanenkoSum μ₂ 1)
    {h₀ c₂ : ℝ} (hh₀ : |h₀| ≤ 1 / 240) (hc₂_nn : 0 ≤ c₂) (hc₂_le : c₂ ≤ 1 / 240)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    let ν₁ := finsetSumLaw μ₁; let ν₂ := finsetSumLaw μ₂
    let B₁sq := ∫ x, x ^ 2 ∂ν₁; let B₂sq := ∫ x, x ^ 2 ∂ν₂; let B₀sq := B₁sq + B₂sq
    let Bsq := B₁sq * B₂sq / B₀sq; let B := Real.sqrt Bsq; let B₀ := Real.sqrt B₀sq
    let α₀ := Real.sqrt (B₁sq / B₂sq) + Real.sqrt (B₂sq / B₁sq)
    let Λ₁ := cgf id ν₁; let Λ₂ := cgf id ν₂
    let μ₁₀ := deriv Λ₁ h₀; let μ₂₀ := deriv Λ₂ h₀
    let h₁ := h₀ + sgn * ((c₂ / 2) * (B₂sq / B₀sq))
    let h₂ := h₀ - sgn * ((c₂ / 2) * (B₁sq / B₀sq))
    |h₁| ≤ 1 / 120 ∧ |h₂| ≤ 1 / 120 ∧
      ∀ {u : ℝ}, c₂ * B * B₀ ≤ sgn * u →
        (c₂ / 4) * (B / B₀) * (sgn * u) ≤
          (h₁ * (μ₁₀ + u / α₀) - Λ₁ h₁) + (h₂ * (μ₂₀ - u / α₀) - Λ₂ h₂) -
            ((h₀ * μ₁₀ - Λ₁ h₀) + (h₀ * μ₂₀ - Λ₂ h₀)) := by
  intro ν₁ ν₂ B₁sq B₂sq B₀sq Bsq B B₀ α₀ Λ₁ Λ₂ μ₁₀ μ₂₀ h₁ h₂
  have hB₁ := hs₁.integral_sq_finsetSumLaw_pos; have hB₂ := hs₂.integral_sq_finsetSumLaw_pos
  obtain ⟨⟨hB₀sq_pos, hBsq_pos, hB_pos, hB₀_pos, _, _, _, _, _⟩,
    ⟨_, hα₀_eq, _, _, _⟩, _, _⟩ := coupled_param_identities hB₁ hB₂
  change 0 < B₀sq at hB₀sq_pos; change 0 < Bsq at hBsq_pos
  change 0 < B at hB_pos; change 0 < B₀ at hB₀_pos; change α₀ = B₀ / B at hα₀_eq
  set δ₁ : ℝ := (c₂ / 2) * (B₂sq / B₀sq); set δ₂ : ℝ := (c₂ / 2) * (B₁sq / B₀sq)
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hδ₁_nn : 0 ≤ δ₁ := by positivity
  have hδ₂_nn : 0 ≤ δ₂ := by positivity
  have hδ₁_le : δ₁ ≤ c₂ / 2 := mul_le_of_le_one_right (by positivity)
    ((div_le_one hB₀sq_pos).mpr (by change B₂sq ≤ B₁sq + B₂sq; linarith))
  have hδ₂_le : δ₂ ≤ c₂ / 2 := mul_le_of_le_one_right (by positivity)
    ((div_le_one hB₀sq_pos).mpr (by change B₁sq ≤ B₁sq + B₂sq; linarith))
  have hh₁ : |h₁| ≤ 1 / 120 := (abs_add_le _ _).trans <| by
    rw [abs_mul, hsgn_abs, one_mul, abs_of_nonneg hδ₁_nn]; linarith
  have hh₂ : |h₂| ≤ 1 / 120 := (abs_sub _ _).trans <| by
    rw [abs_mul, hsgn_abs, one_mul, abs_of_nonneg hδ₂_nn]; linarith
  refine ⟨hh₁, hh₂, fun {u} hu ↦ ?_⟩
  have hq1 := (cgf_finsetSumLaw_taylor_cube hs₁ (hh₀.trans (by norm_num))
    (hh₁.trans (by norm_num))).2.2
  have hq2 := (cgf_finsetSumLaw_taylor_cube hs₂ (hh₀.trans (by norm_num))
    (hh₂.trans (by norm_num))).2.2
  change Λ₁ h₁ - Λ₁ h₀ - μ₁₀ * (h₁ - h₀) ≤ B₁sq * (h₁ - h₀) ^ 2 at hq1
  change Λ₂ h₂ - Λ₂ h₀ - μ₂₀ * (h₂ - h₀) ≤ B₂sq * (h₂ - h₀) ^ 2 at hq2
  have hd1 : h₁ - h₀ = sgn * δ₁ := by dsimp only [h₁]; ring
  have hd2 : h₂ - h₀ = -(sgn * δ₂) := by dsimp only [h₂]; ring
  have hsq1 : (sgn * δ₁) ^ 2 = δ₁ ^ 2 := by rcases hsgn with rfl | rfl <;> ring
  have hsq2 : (-(sgn * δ₂)) ^ 2 = δ₂ ^ 2 := by rcases hsgn with rfl | rfl <;> ring
  rw [hd1, hsq1] at hq1; rw [hd2, hsq2] at hq2
  have hsum_quad : B₁sq * δ₁ ^ 2 + B₂sq * δ₂ ^ 2 = (c₂ ^ 2 / 4) * Bsq := by
    dsimp only [δ₁, δ₂, Bsq, B₀sq] at *; field_simp [hB₀sq_pos.ne']; ring
  have hδ_sum : δ₁ + δ₂ = c₂ / 2 := by
    dsimp only [δ₁, δ₂]; rw [← mul_add, ← add_div,
      show B₂sq + B₁sq = B₀sq by dsimp only [B₀sq]; ring, div_self hB₀sq_pos.ne', mul_one]
  have hid_exp : (h₁ * (μ₁₀ + u / α₀) - Λ₁ h₁) + (h₂ * (μ₂₀ - u / α₀) - Λ₂ h₂) -
      ((h₀ * μ₁₀ - Λ₁ h₀) + (h₀ * μ₂₀ - Λ₂ h₀)) =
      (sgn * δ₁ + sgn * δ₂) * (u / α₀) -
        (Λ₁ h₁ - Λ₁ h₀ - μ₁₀ * (sgn * δ₁)) - (Λ₂ h₂ - Λ₂ h₀ - μ₂₀ * (-(sgn * δ₂))) := by
    dsimp only [h₁, h₂]; ring
  have hlin : (sgn * δ₁ + sgn * δ₂) * (u / α₀) = (c₂ / 2) * (B / B₀) * (sgn * u) := by
    rw [show sgn * δ₁ + sgn * δ₂ = sgn * (δ₁ + δ₂) by ring, hδ_sum, hα₀_eq]
    field_simp [hB₀_pos.ne', hB_pos.ne']
  have htail_bd : (c₂ ^ 2 / 4) * Bsq ≤ (c₂ / 4) * (B / B₀) * (sgn * u) := by
    have hB_sq := Real.sq_sqrt hBsq_pos.le
    calc (c₂ ^ 2 / 4) * Bsq = (c₂ / 4) * (B / B₀) * (c₂ * B * B₀) := by
          rw [← hB_sq]; field_simp [hB₀_pos.ne']; ring
      _ ≤ (c₂ / 4) * (B / B₀) * (sgn * u) := mul_le_mul_of_nonneg_left hu (by positivity)
  rw [hid_exp, hlin]; linarith

private lemma setIntegral_Ioi_exp_neg_sub {a t₀ R : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (t₀ + R), Real.exp (-a * (t - t₀)) = a⁻¹ * Real.exp (-a * R) := by
  have hshift : ∫ t in Ioi (t₀ + R), Real.exp (-a * (t - t₀)) =
      ∫ u in Ioi R, Real.exp (-a * u) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self (fun t ↦ (Ioi (t₀ + R)).indicator
        (fun y ↦ Real.exp (-a * (y - t₀))) t) t₀]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only
    by_cases hu : R < u
    · rw [Set.indicator_of_mem (mem_Ioi.mpr (by linarith)), Set.indicator_of_mem hu,
        add_sub_cancel_right]
    · rw [Set.indicator_of_notMem (mt mem_Ioi.mp (by linarith)), Set.indicator_of_notMem hu]
  have h2 := integral_mul_exp_neg_Ici (a := R) ha
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi, integral_const_mul] at h2
  rw [hshift, show ∫ u in Ioi R, Real.exp (-a * u) = a⁻¹ * (a * ∫ u in Ioi R, Real.exp (-a * u))
    by field_simp [ha.ne'], h2]

private lemma setIntegral_Iio_exp_neg_sub {a t₀ R : ℝ} (ha : 0 < a) :
    ∫ t in Iio (t₀ - R), Real.exp (-a * (t₀ - t)) = a⁻¹ * Real.exp (-a * R) := by
  have hshift : ∫ t in Iio (t₀ - R), Real.exp (-a * (t₀ - t)) =
      ∫ u in Ioi R, Real.exp (-a * u) := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
      ← integral_sub_left_eq_self (fun u ↦ (Ioi R).indicator (fun w ↦ Real.exp (-a * w)) u)
        volume t₀]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only
    by_cases ht : t < t₀ - R
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (mem_Ioi.mpr (by linarith))]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (mt mem_Ioi.mp (by linarith))]
  have h2 := integral_mul_exp_neg_Ici (a := R) ha
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi, integral_const_mul] at h2
  rw [hshift, show ∫ u in Ioi R, Real.exp (-a * u) = a⁻¹ * (a * ∫ u in Ioi R, Real.exp (-a * u))
    by field_simp [ha.ne'], h2]

private lemma coupled_cramer_invert_half {n : ℕ} {ρ : Fin n → Measure ℝ}
    (hsρ : IsSakhanenkoSum ρ 1) {h₀ x_u : ℝ} (hh₀ : |h₀| ≤ 1 / 960)
    (hx : |x_u| ≤ (1 / 480 : ℝ) * ∫ x, x ^ 2 ∂finsetSumLaw ρ) :
    ∃ h_s : ℝ, |h_s| ≤ 1 / 120 ∧
      deriv (cgf id (finsetSumLaw ρ)) h_s = deriv (cgf id (finsetSumLaw ρ)) h₀ + x_u := by
  set ν := finsetSumLaw ρ; set Bsq : ℝ := ∫ x, x ^ 2 ∂ν
  have hBsq := hsρ.integral_sq_finsetSumLaw_pos
  have _ := hsρ.isProbabilityMeasure_sum
  have h0 : deriv (cgf id ν) 0 = 0 := by
    rw [deriv_cgf_zero (mem_interior_integrableExpSet_finsetSumLaw hsρ
      (by norm_num : |(0 : ℝ)| < 1))]
    simp [hsρ.integral_id_finsetSumLaw]
  have hm := (deriv_cgf_finsetSumLaw_mvt_bounds hsρ (by norm_num : |(0 : ℝ)| ≤ 1 / 50)
    (hh₀.trans (by norm_num))).2.1
  rw [h0, sub_zero, sub_zero] at hm
  have hμ_abs : |deriv (cgf id ν) h₀| ≤ (1 / 480 : ℝ) * Bsq := calc
    |deriv (cgf id ν) h₀| ≤ 2 * Bsq * |h₀| := hm
    _ ≤ 2 * Bsq * (1 / 960) := by gcongr
    _ = (1 / 480 : ℝ) * Bsq := by ring
  have hbx : |deriv (cgf id ν) h₀ + x_u| ≤ (1 / 100 : ℝ) * Bsq :=
    (abs_add_le _ _).trans (by linarith)
  obtain ⟨h_s, _, h_eq, _, hh_le, _⟩ := cramer_invert_mean_finsetSumLaw hsρ hbx
  refine ⟨h_s, ?_, h_eq⟩
  have hBsq_ne : Bsq ≠ 0 := hBsq.ne'
  calc |h_s| ≤ 2 * |deriv (cgf id ν) h₀ + x_u| / Bsq := hh_le
    _ ≤ 2 * ((1 / 240 : ℝ) * Bsq) / Bsq := by
        gcongr; exact (abs_add_le _ _).trans (by linarith)
    _ = 1 / 120 := by field_simp [hBsq_ne]; ring

private lemma smoothCondDensity_inner_sandwich {n₁ n₂ : ℕ} {μ₁ : Fin n₁ → Measure ℝ}
    {μ₂ : Fin n₂ → Measure ℝ} {mu h₀ s : ℝ}
    (hsm₁ : IsSmoothSakhanenkoSum μ₁ 1 mu) (hsm₂ : IsSmoothSakhanenkoSum μ₂ 1 mu)
    (hh₀_960 : |h₀| ≤ 1 / 960) :
    let ν₁ := finsetSumLaw μ₁; let ν₂ := finsetSumLaw μ₂
    let B₁sq := ∫ x, x ^ 2 ∂ν₁; let B₂sq := ∫ x, x ^ 2 ∂ν₂; let B₀sq := B₁sq + B₂sq
    let B := Real.sqrt (B₁sq * B₂sq / B₀sq); let B₀ := Real.sqrt B₀sq
    let α₁ := Real.sqrt (B₁sq / B₂sq); let α₂ := Real.sqrt (B₂sq / B₁sq); let α₀ := α₁ + α₂
    let t₀ := α₂ * deriv (cgf id ν₁) h₀ - α₁ * deriv (cgf id ν₂) h₀
    let v₁ := iteratedDeriv 2 (cgf id ν₁) h₀; let v₂ := iteratedDeriv 2 (cgf id ν₂) h₀
    let vs := α₀ ^ 2 * v₁ * v₂ / (v₁ + v₂)
    let I₀ := (h₀ * deriv (cgf id ν₁) h₀ - cgf id ν₁ h₀) +
      (h₀ * deriv (cgf id ν₂) h₀ - cgf id ν₂ h₀)
    let G₀ := (Real.sqrt (2 * Real.pi * (v₁ + v₂)))⁻¹ * Real.exp (-I₀)
    let ε₀ := 700000 * (1 + 4 * mu) / B; let CF := 700000 * (6 + 12 * mu) + 400
    deriv (cgf id ν₁) h₀ + deriv (cgf id ν₂) h₀ = s →
    max 1 (1400000 * (1 + 4 * mu)) ≤ B →
    G₀ * Real.exp (-2 * ε₀) ≤ smoothMargDensity ν₁ ν₂ α₁ α₂ s →
    smoothMargDensity ν₁ ν₂ α₁ α₂ s ≤ G₀ * Real.exp ε₀ →
    ∀ t : ℝ, |t - t₀| ≤ (1 / 480 : ℝ) * B * B₀ →
      ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-((t - t₀) ^ 2 / (2 * vs)))) *
          Real.exp (-(CF / B + 520 * |t - t₀| ^ 3 / (B * B₀ ^ 3))) ≤
        smoothCondDensity ν₁ ν₂ α₁ α₂ s t ∧
      smoothCondDensity ν₁ ν₂ α₁ α₂ s t ≤
        ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-((t - t₀) ^ 2 / (2 * vs)))) *
          Real.exp (CF / B + 520 * |t - t₀| ^ 3 / (B * B₀ ^ 3)) := by
  intro ν₁ ν₂ B₁sq B₂sq B₀sq B B₀ α₁ α₂ α₀ t₀ v₁ v₂ vs I₀ G₀ ε₀ CF hs_eq hB_ge
    hmarg_lo hmarg_hi t ht
  have hs₁ := hsm₁.1; have hs₂ := hsm₂.1
  have hmu : 0 < mu := ((isSmoothSakhanenkoSum_def _ _ _).mp hsm₁).2.1
  have hB₁ := hs₁.integral_sq_finsetSumLaw_pos; have hB₂ := hs₂.integral_sq_finsetSumLaw_pos
  obtain ⟨⟨_, _, hB_pos, hB₀_pos, _, _, _, _, hα₀_pos⟩, _, ⟨_, hinv1_le, _, hinv2_le⟩,
    ⟨hB_le_B₁, hB_le_B₂, _, _, _⟩⟩ := coupled_param_identities hB₁ hB₂
  change 0 < B at hB_pos; change 0 < B₀ at hB₀_pos; change 0 < α₀ at hα₀_pos
  change 1 / (α₀ * B₁sq) ≤ 1 / (B * B₀) at hinv1_le
  change 1 / (α₀ * B₂sq) ≤ 1 / (B * B₀) at hinv2_le
  have hh₀_120 : |h₀| ≤ 1 / 120 := hh₀_960.trans (by norm_num)
  have hh₀_50 : |h₀| ≤ 1 / 50 := hh₀_960.trans (by norm_num)
  have h1_le_B : 1 ≤ B := (le_max_left _ _).trans hB_ge
  have hC₃_big : 1400000 * (1 + 4 * mu) ≤ B := (le_max_right _ _).trans hB_ge
  have hv₁_pos : 0 < v₁ := by linarith [(iteratedDeriv_two_cgf_finsetSumLaw_bounds hs₁ hh₀_50).1]
  have hv₂_pos : 0 < v₂ := by linarith [(iteratedDeriv_two_cgf_finsetSumLaw_bounds hs₂ hh₀_50).1]
  have hG₀_pos : 0 < G₀ := by dsimp only [G₀]; positivity
  have hmarg_pos : 0 < smoothMargDensity ν₁ ν₂ α₁ α₂ s :=
    lt_of_lt_of_le (mul_pos hG₀_pos (Real.exp_pos _)) hmarg_lo
  set μ₁₀ := deriv (cgf id ν₁) h₀; set μ₂₀ := deriv (cgf id ν₂) h₀; set u := t - t₀
  have hu_α : ∀ {B_side : ℝ}, 0 < B_side → 1 / (α₀ * B_side) ≤ 1 / (B * B₀) →
      |u / α₀| ≤ (1 / 480 : ℝ) * B_side := fun {B_side} hBs hinv ↦ by
    rw [abs_div, abs_of_pos hα₀_pos]
    calc |u| / α₀ ≤ ((1 / 480 : ℝ) * B * B₀) / α₀ := div_le_div_of_nonneg_right ht hα₀_pos.le
      _ = (1 / 480 : ℝ) * B_side * (B * B₀ * (1 / (α₀ * B_side))) := by
          field_simp [hBs.ne', hα₀_pos.ne']
      _ ≤ (1 / 480 : ℝ) * B_side * (B * B₀ * (1 / (B * B₀))) := by gcongr
      _ = (1 / 480 : ℝ) * B_side := by field_simp [hB_pos.ne', hB₀_pos.ne']
  obtain ⟨h₁, hh₁_120, hμ₁_eq⟩ := coupled_cramer_invert_half hs₁ hh₀_960 (hu_α hB₁ hinv1_le)
  obtain ⟨h₂, hh₂_120, hμ₂_eq⟩ := coupled_cramer_invert_half hs₂ hh₀_960
    (x_u := -(u / α₀)) (by rw [abs_neg]; exact hu_α hB₂ hinv2_le)
  rw [← sub_eq_add_neg] at hμ₂_eq
  set ε₁ := 700000 * (1 + mu) / B
  have hε₁_half : ε₁ ≤ 1 / 2 := calc
    ε₁ ≤ ε₀ := div_le_div_of_nonneg_right (by linarith) hB_pos.le
    _ ≤ 1 / 2 := by dsimp only [ε₀]; rw [div_le_iff₀ hB_pos]; linarith
  have hclt1 := local_clt_density_sandwich hsm₁ (h1_le_B.trans hB_le_B₁) hh₁_120 ε₁
    (div_le_div_of_nonneg_left (by positivity) hB_pos hB_le_B₁) hε₁_half
  have hclt2 := local_clt_density_sandwich hsm₂ (h1_le_B.trans hB_le_B₂) hh₂_120 ε₁
    (div_le_div_of_nonneg_left (by positivity) hB_pos hB_le_B₂) hε₁_half
  change _ * _ ≤ ν₁.charFunDensity (deriv (cgf id ν₁) h₁) ∧
    ν₁.charFunDensity (deriv (cgf id ν₁) h₁) ≤ _ ∧ _ at hclt1
  change _ * _ ≤ ν₂.charFunDensity (deriv (cgf id ν₂) h₂) ∧
    ν₂.charFunDensity (deriv (cgf id ν₂) h₂) ≤ _ ∧ _ at hclt2
  rw [hμ₁_eq] at hclt1; rw [hμ₂_eq] at hclt2
  set v₁h := iteratedDeriv 2 (cgf id ν₁) h₁; set v₂h := iteratedDeriv 2 (cgf id ν₂) h₂
  have hv₁h_pos : 0 < v₁h := by
    linarith [(iteratedDeriv_two_cgf_finsetSumLaw_bounds hs₁ (hh₁_120.trans (by norm_num))).1]
  have hv₂h_pos : 0 < v₂h := by
    linarith [(iteratedDeriv_two_cgf_finsetSumLaw_bounds hs₂ (hh₂_120.trans (by norm_num))).1]
  set I₁ := h₁ * (μ₁₀ + u / α₀) - cgf id ν₁ h₁; set I₂ := h₂ * (μ₂₀ - u / α₀) - cgf id ν₂ h₂
  set G₁ := (Real.sqrt (2 * Real.pi * v₁h))⁻¹ * Real.exp (-I₁)
  set G₂ := (Real.sqrt (2 * Real.pi * v₂h))⁻¹ * Real.exp (-I₂)
  have hcs := coupled_saddlepoint_rate_and_var_approx hs₁ hs₂ hh₀_120 hh₁_120 hh₂_120
    hμ₁_eq.symm hμ₂_eq.symm
  have hrate_bd : |(I₁ + I₂ - I₀) - u ^ 2 / (2 * vs)| ≤ 120 * |u| ^ 3 / (B * B₀ ^ 3) := by
    simpa only [I₁, I₂, I₀, hμ₁_eq, hμ₂_eq] using hcs.1
  set δv := 100 * |u| / (B * B₀)
  have hδv_half : δv ≤ 1 / 2 := by
    dsimp only [δv]
    calc 100 * |u| / (B * B₀) ≤ 100 * ((1 / 480 : ℝ) * B * B₀) / (B * B₀) := by gcongr
      _ = 100 / 480 := by field_simp [hB_pos.ne', hB₀_pos.ne']
      _ ≤ 1 / 2 := by norm_num
  have hsq1 := sqrt_ratio_sandwich (by positivity) hδv_half hcs.2.1
  have hsq2 := sqrt_ratio_sandwich (by positivity) hδv_half hcs.2.2
  have hr_lo : Real.exp (-4 * δv) ≤ Real.sqrt (v₁ / v₁h) * Real.sqrt (v₂ / v₂h) := by
    rw [show -4 * δv = -2 * δv + -2 * δv by ring, Real.exp_add]
    exact mul_le_mul hsq1.1 hsq2.1 (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have hr_hi : Real.sqrt (v₁ / v₁h) * Real.sqrt (v₂ / v₂h) ≤ Real.exp (2 * δv) := by
    rw [show 2 * δv = δv + δv by ring, Real.exp_add]
    exact mul_le_mul hsq1.2 hsq2.2 (Real.sqrt_nonneg _) (Real.exp_pos _).le
  set φu := (Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(u ^ 2 / (2 * vs)))
  have hφu_pos : 0 < φu := by dsimp only [φu]; positivity
  have hpref : α₀⁻¹ * G₁ * G₂ / G₀ = φu * (Real.sqrt (v₁ / v₁h) * Real.sqrt (v₂ / v₂h)) *
      Real.exp (-((I₁ + I₂ - I₀) - u ^ 2 / (2 * vs))) := by
    have hsq_num := sqrt_harmonic_prefactor hα₀_pos hv₁_pos hv₂_pos hv₁h_pos hv₂h_pos rfl
    have hexp_num : Real.exp (-I₁) * Real.exp (-I₂) / Real.exp (-I₀) =
        Real.exp (-(u ^ 2 / (2 * vs))) * Real.exp (-((I₁ + I₂ - I₀) - u ^ 2 / (2 * vs))) := by
      rw [← Real.exp_add, ← Real.exp_sub, ← Real.exp_add]; congr 1; ring
    rw [show α₀⁻¹ * G₁ * G₂ / G₀ =
      (α₀⁻¹ * (Real.sqrt (2 * Real.pi * v₁h))⁻¹ * (Real.sqrt (2 * Real.pi * v₂h))⁻¹ /
        (Real.sqrt (2 * Real.pi * (v₁ + v₂)))⁻¹) *
        (Real.exp (-I₁) * Real.exp (-I₂) / Real.exp (-I₀)) by dsimp only [G₁, G₂, G₀]; ring,
      hsq_num, hexp_num]; dsimp only [φu]; ring
  have hδv_split : δv ≤ 100 / B + 100 * |u| ^ 3 / (B * B₀ ^ 3) := by
    have hratio := ratio_le_one_add_cube (abs_nonneg u) hB₀_pos
    calc δv = 100 * (|u| / B₀) / B := by dsimp only [δv]; ring
      _ ≤ 100 * (1 + |u| ^ 3 / B₀ ^ 3) / B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by norm_num)) hB_pos.le
      _ = 100 / B + 100 * |u| ^ 3 / (B * B₀ ^ 3) := by ring
  have hcf_lo : 4 * ε₁ + ε₀ + 4 * δv + 120 * |u| ^ 3 / (B * B₀ ^ 3) ≤
      CF / B + 520 * |u| ^ 3 / (B * B₀ ^ 3) := by
    have h1 : 4 * ε₁ + ε₀ + 400 / B ≤ CF / B := by
      rw [show 4 * ε₁ + ε₀ + 400 / B = (700000 * (5 + 8 * mu) + 400) / B by
        dsimp only [ε₁, ε₀]; ring]
      exact div_le_div_of_nonneg_right (by dsimp only [CF]; linarith) hB_pos.le
    calc 4 * ε₁ + ε₀ + 4 * δv + 120 * |u| ^ 3 / (B * B₀ ^ 3)
        ≤ 4 * ε₁ + ε₀ + 4 * (100 / B + 100 * |u| ^ 3 / (B * B₀ ^ 3)) +
            120 * |u| ^ 3 / (B * B₀ ^ 3) := by gcongr
      _ = (4 * ε₁ + ε₀ + 400 / B) + 520 * |u| ^ 3 / (B * B₀ ^ 3) := by ring
      _ ≤ CF / B + 520 * |u| ^ 3 / (B * B₀ ^ 3) := by gcongr
  have hcf_hi : 2 * ε₁ + 2 * ε₀ + 2 * δv + 120 * |u| ^ 3 / (B * B₀ ^ 3) ≤
      CF / B + 520 * |u| ^ 3 / (B * B₀ ^ 3) := by
    have h1 : 2 * ε₁ + 2 * ε₀ + 200 / B ≤ CF / B := by
      rw [show 2 * ε₁ + 2 * ε₀ + 200 / B = (700000 * (4 + 10 * mu) + 200) / B by
        dsimp only [ε₁, ε₀]; ring]
      exact div_le_div_of_nonneg_right (by dsimp only [CF]; linarith) hB_pos.le
    have h3 : 0 ≤ |u| ^ 3 / (B * B₀ ^ 3) := by positivity
    calc 2 * ε₁ + 2 * ε₀ + 2 * δv + 120 * |u| ^ 3 / (B * B₀ ^ 3)
        ≤ 2 * ε₁ + 2 * ε₀ + 2 * (100 / B + 100 * |u| ^ 3 / (B * B₀ ^ 3)) +
            120 * |u| ^ 3 / (B * B₀ ^ 3) := by gcongr
      _ = (2 * ε₁ + 2 * ε₀ + 200 / B) + 320 * (|u| ^ 3 / (B * B₀ ^ 3)) := by ring
      _ ≤ CF / B + 520 * (|u| ^ 3 / (B * B₀ ^ 3)) := by linarith
      _ = CF / B + 520 * |u| ^ 3 / (B * B₀ ^ 3) := by ring
  obtain ⟨harg1, harg2⟩ := coupled_reconstruct_args (t := t) hα₀_pos.ne' hs_eq rfl
  rw [smoothCondDensity_of_pos hα₀_pos hmarg_pos, smoothJointDensity_def, harg1, harg2]
  exact condDensity_exp_sandwich hα₀_pos hG₀_pos (by dsimp only [G₁]; positivity)
    (by dsimp only [G₂]; positivity) hφu_pos hmarg_pos hclt1.1 hclt1.2.1 hclt2.1 hclt2.2.1
    hmarg_lo hmarg_hi hpref hr_lo hr_hi hrate_bd hcf_lo hcf_hi

private lemma smoothCondDensity_outer_tail_pt {n₁ n₂ : ℕ} {μ₁ : Fin n₁ → Measure ℝ}
    {μ₂ : Fin n₂ → Measure ℝ} {mu h₀ s c₂ : ℝ}
    (hsm₁ : IsSmoothSakhanenkoSum μ₁ 1 mu) (hsm₂ : IsSmoothSakhanenkoSum μ₂ 1 mu)
    (hh₀_240 : |h₀| ≤ 1 / 240) (hc₂_pos : 0 < c₂) (hc₂_le : c₂ ≤ 1 / 240)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    let ν₁ := finsetSumLaw μ₁; let ν₂ := finsetSumLaw μ₂
    let B₁sq := ∫ x, x ^ 2 ∂ν₁; let B₂sq := ∫ x, x ^ 2 ∂ν₂; let B₀sq := B₁sq + B₂sq
    let B := Real.sqrt (B₁sq * B₂sq / B₀sq); let B₀ := Real.sqrt B₀sq
    let α₁ := Real.sqrt (B₁sq / B₂sq); let α₂ := Real.sqrt (B₂sq / B₁sq)
    let t₀ := α₂ * deriv (cgf id ν₁) h₀ - α₁ * deriv (cgf id ν₂) h₀
    let v₀ := iteratedDeriv 2 (cgf id ν₁) h₀ + iteratedDeriv 2 (cgf id ν₂) h₀
    let I₀ := (h₀ * deriv (cgf id ν₁) h₀ - cgf id ν₁ h₀) +
      (h₀ * deriv (cgf id ν₂) h₀ - cgf id ν₂ h₀)
    let G₀ := (Real.sqrt (2 * Real.pi * v₀))⁻¹ * Real.exp (-I₀)
    let a := (c₂ / 4) * (B / B₀)
    deriv (cgf id ν₁) h₀ + deriv (cgf id ν₂) h₀ = s →
    1 ≤ B → v₀ ≤ 2 * B₀sq →
    (1 / 2 : ℝ) * G₀ ≤ smoothMargDensity ν₁ ν₂ α₁ α₂ s →
    ∀ t : ℝ, c₂ * B * B₀ ≤ sgn * (t - t₀) →
      smoothCondDensity ν₁ ν₂ α₁ α₂ s t ≤
        (3200 * (1 + mu) ^ 2 / B₀) * Real.exp (-a * (sgn * (t - t₀))) := by
  intro ν₁ ν₂ B₁sq B₂sq B₀sq B B₀ α₁ α₂ t₀ v₀ I₀ G₀ a hs_eq h1_le_B hv₀_le hmarg_half t ht
  have hs₁ := hsm₁.1; have hs₂ := hsm₂.1
  have _ := hs₁.isProbabilityMeasure_coord; have _ := hs₂.isProbabilityMeasure_coord
  have _ := hs₁.isProbabilityMeasure_sum; have _ := hs₂.isProbabilityMeasure_sum
  have hmu : 0 < mu := ((isSmoothSakhanenkoSum_def _ _ _).mp hsm₁).2.1
  have hB₁ := hs₁.integral_sq_finsetSumLaw_pos; have hB₂ := hs₂.integral_sq_finsetSumLaw_pos
  obtain ⟨⟨hB₀sq_pos, _, _, hB₀_pos, _, _, _, _, hα₀_pos⟩, ⟨_, _, hα₀_eq1, _, _⟩,
    _, ⟨hB_le_B₁, hB_le_B₂, _, _, _⟩⟩ := coupled_param_identities hB₁ hB₂
  change 0 < B₀sq at hB₀sq_pos; change 0 < B₀ at hB₀_pos
  set α₀ := α₁ + α₂; set B₁ := Real.sqrt B₁sq; set B₂ := Real.sqrt B₂sq
  change α₀ = B₀sq / (B₁ * B₂) at hα₀_eq1
  have hv₀_pos : 0 < v₀ := by
    have h1 := (iteratedDeriv_two_cgf_finsetSumLaw_bounds hs₁ (hh₀_240.trans (by norm_num))).1
    have h2 := (iteratedDeriv_two_cgf_finsetSumLaw_bounds hs₂ (hh₀_240.trans (by norm_num))).1
    linarith
  have hG₀_pos : 0 < G₀ := by dsimp only [G₀]; positivity
  have hmarg_pos : 0 < smoothMargDensity ν₁ ν₂ α₁ α₂ s :=
    lt_of_lt_of_le (mul_pos (by norm_num) hG₀_pos) hmarg_half
  have hsqrt_v₀ : Real.sqrt (2 * Real.pi * v₀) ≤ 4 * B₀ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hpi := Real.pi_lt_four; nlinarith [Real.sq_sqrt hB₀sq_pos.le]
  have hmarg_inv : (smoothMargDensity ν₁ ν₂ α₁ α₂ s)⁻¹ ≤ 8 * B₀ * Real.exp I₀ := by
    have hG₀_ge : (4 * B₀)⁻¹ * Real.exp (-I₀) ≤ G₀ :=
      mul_le_mul_of_nonneg_right (inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt_v₀)
        (Real.exp_pos _).le
    have hlo : (8 * B₀)⁻¹ * Real.exp (-I₀) ≤ smoothMargDensity ν₁ ν₂ α₁ α₂ s := calc
      (8 * B₀)⁻¹ * Real.exp (-I₀) = (1 / 2 : ℝ) * ((4 * B₀)⁻¹ * Real.exp (-I₀)) := by ring
      _ ≤ (1 / 2 : ℝ) * G₀ := mul_le_mul_of_nonneg_left hG₀_ge (by norm_num)
      _ ≤ smoothMargDensity ν₁ ν₂ α₁ α₂ s := hmarg_half
    calc (smoothMargDensity ν₁ ν₂ α₁ α₂ s)⁻¹
        ≤ ((8 * B₀)⁻¹ * Real.exp (-I₀))⁻¹ := inv_anti₀ (by positivity) hlo
      _ = 8 * B₀ * Real.exp I₀ := by rw [mul_inv, inv_inv, Real.exp_neg, inv_inv]
  obtain ⟨hh₁, hh₂, hexp_bd⟩ :=
    outer_tail_exponent_bound hs₁ hs₂ hh₀_240 hc₂_pos.le hc₂_le sgn hsgn
  set h₁ := h₀ + sgn * ((c₂ / 2) * (B₂sq / B₀sq))
  set h₂ := h₀ - sgn * ((c₂ / 2) * (B₁sq / B₀sq))
  set μ₁₀ := deriv (cgf id ν₁) h₀; set μ₂₀ := deriv (cgf id ν₂) h₀
  have hexp_t := hexp_bd ht
  obtain ⟨harg1, harg2⟩ := coupled_reconstruct_args (t := t) hα₀_pos.ne' hs_eq rfl
  have hc1 := sakhanenko_charFunDensity_chernoff_le_explicit hsm₁ (h1_le_B.trans hB_le_B₁) hh₁
    (μ₁₀ + (t - t₀) / α₀)
  have hc2 := sakhanenko_charFunDensity_chernoff_le_explicit hsm₂ (h1_le_B.trans hB_le_B₂) hh₂
    (μ₂₀ - (t - t₀) / α₀)
  rw [smoothCondDensity_of_pos hα₀_pos hmarg_pos, smoothJointDensity_def, harg1, harg2,
    div_eq_mul_inv]
  have hpref : α₀⁻¹ * (20 * ((1 + mu) / B₁)) * (20 * ((1 + mu) / B₂)) =
      400 * (1 + mu) ^ 2 / B₀sq := by
    rw [hα₀_eq1]; field_simp [(Real.sqrt_pos.mpr hB₁).ne', (Real.sqrt_pos.mpr hB₂).ne',
      hB₀sq_pos.ne']; ring
  have hjoint_le : α₀⁻¹ * ν₁.charFunDensity (μ₁₀ + (t - t₀) / α₀) *
        ν₂.charFunDensity (μ₂₀ - (t - t₀) / α₀) ≤
      (400 * (1 + mu) ^ 2 / B₀sq) * Real.exp (-I₀) * Real.exp (-a * (sgn * (t - t₀))) := by
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul hc1 hc2 (Measure.charFunDensity_nonneg _)
      (by positivity)) (inv_nonneg.mpr hα₀_pos.le)
    rw [← mul_assoc] at hmul
    have hexp_le : Real.exp (-(h₁ * (μ₁₀ + (t - t₀) / α₀) - cgf id ν₁ h₁)) *
          Real.exp (-(h₂ * (μ₂₀ - (t - t₀) / α₀) - cgf id ν₂ h₂)) ≤
        Real.exp (-I₀) * Real.exp (-a * (sgn * (t - t₀))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by dsimp only [a, I₀]; linarith)
    calc α₀⁻¹ * ν₁.charFunDensity (μ₁₀ + (t - t₀) / α₀) * ν₂.charFunDensity (μ₂₀ - (t - t₀) / α₀)
        ≤ (400 * (1 + mu) ^ 2 / B₀sq) *
            (Real.exp (-(h₁ * (μ₁₀ + (t - t₀) / α₀) - cgf id ν₁ h₁)) *
              Real.exp (-(h₂ * (μ₂₀ - (t - t₀) / α₀) - cgf id ν₂ h₂))) := by
            refine hmul.trans_eq ?_; rw [← hpref]; ring
      _ ≤ (400 * (1 + mu) ^ 2 / B₀sq) * (Real.exp (-I₀) * Real.exp (-a * (sgn * (t - t₀)))) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = _ := by ring
  calc α₀⁻¹ * ν₁.charFunDensity (μ₁₀ + (t - t₀) / α₀) *
        ν₂.charFunDensity (μ₂₀ - (t - t₀) / α₀) * (smoothMargDensity ν₁ ν₂ α₁ α₂ s)⁻¹
      ≤ ((400 * (1 + mu) ^ 2 / B₀sq) * Real.exp (-I₀) * Real.exp (-a * (sgn * (t - t₀)))) *
          (8 * B₀ * Real.exp I₀) :=
          mul_le_mul hjoint_le hmarg_inv (inv_nonneg.mpr hmarg_pos.le) (by positivity)
    _ = (3200 * (1 + mu) ^ 2 / B₀) * (Real.exp (-I₀) * Real.exp I₀) *
          Real.exp (-a * (sgn * (t - t₀))) := by
        rw [← Real.sq_sqrt hB₀sq_pos.le]; field_simp [hB₀_pos.ne']; ring
    _ = (3200 * (1 + mu) ^ 2 / B₀) * Real.exp (-a * (sgn * (t - t₀))) := by
        rw [show Real.exp (-I₀) * Real.exp I₀ = 1 by rw [← Real.exp_add]; simp, mul_one]

/-- Two-sided pointwise Gaussian sandwich and exponential outer tail decay for `smoothCondDensity`
of two independent smooth Sakhanenko sums `(finsetSumLaw μ₁, finsetSumLaw μ₂)`. -/
theorem sakhanenko_smoothCondDensity_sandwich {mu : ℝ} (hmu : 0 < mu) :
    ∃ c₀ c₂ η CE CF Cout C₃ : ℝ,
      0 < c₀ ∧ 0 < c₂ ∧ 0 < η ∧ 0 < CE ∧ 0 < CF ∧ 0 < Cout ∧ 1 ≤ C₃ ∧
      16 * CE * c₂ ≤ 1 ∧
      ∀ {n₁ n₂ : ℕ} {μ₁ : Fin n₁ → Measure ℝ} {μ₂ : Fin n₂ → Measure ℝ},
        IsSmoothSakhanenkoSum μ₁ 1 mu → IsSmoothSakhanenkoSum μ₂ 1 mu →
        let ν₁ := finsetSumLaw μ₁; let ν₂ := finsetSumLaw μ₂
        let B₁sq := ∫ x, x ^ 2 ∂ν₁; let B₂sq := ∫ x, x ^ 2 ∂ν₂; let B₀sq := B₁sq + B₂sq
        let Bsq := B₁sq * B₂sq / B₀sq; let B := Real.sqrt Bsq; let B₀ := Real.sqrt B₀sq
        let α₁ := Real.sqrt (B₁sq / B₂sq); let α₂ := Real.sqrt (B₂sq / B₁sq)
        C₃ ≤ B → ∀ {s : ℝ}, |s| ≤ c₀ * Bsq →
        ∃ t₀ vs : ℝ,
          |t₀| ≤ 100 * s ^ 2 * B / B₀ ^ 3 ∧
          (1 / 2 : ℝ) * B₀sq ≤ vs ∧ vs ≤ 2 * B₀sq ∧ |vs - B₀sq| ≤ 200 * |s| ∧
          0 < smoothMargDensity ν₁ ν₂ α₁ α₂ s ∧
          (∀ t : ℝ, |t - t₀| ≤ c₂ * B * B₀ →
            ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-((t - t₀) ^ 2 / (2 * vs)))) *
                Real.exp (-(CF / B + CE * |t - t₀| ^ 3 / (B * B₀ ^ 3))) ≤
              smoothCondDensity ν₁ ν₂ α₁ α₂ s t ∧
            smoothCondDensity ν₁ ν₂ α₁ α₂ s t ≤
              ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-((t - t₀) ^ 2 / (2 * vs)))) *
                Real.exp (CF / B + CE * |t - t₀| ^ 3 / (B * B₀ ^ 3))) ∧
          ∫ t in Ioi (t₀ + c₂ * B * B₀), smoothCondDensity ν₁ ν₂ α₁ α₂ s t ≤
            (Cout / B) * Real.exp (-η * Bsq) ∧
          ∫ t in Iio (t₀ - c₂ * B * B₀), smoothCondDensity ν₁ ν₂ α₁ α₂ s t ≤
            (Cout / B) * Real.exp (-η * Bsq) := by
  let c₀ : ℝ := 1 / 480; let c₂ : ℝ := 1 / 10000; let η : ℝ := c₂ ^ 2 / 4
  let CE : ℝ := 520; let CF : ℝ := 700000 * (6 + 12 * mu) + 400
  let Cout : ℝ := 128000000 * (1 + mu) ^ 2; let C₃ : ℝ := max 1 (1400000 * (1 + 4 * mu))
  refine ⟨c₀, c₂, η, CE, CF, Cout, C₃, by norm_num, by norm_num, by positivity, by norm_num,
    by positivity, by positivity, le_max_left _ _, by norm_num [CE, c₂], ?_⟩
  intro n₁ n₂ μ₁ μ₂ hsm₁ hsm₂ ν₁ ν₂ B₁sq B₂sq B₀sq Bsq B B₀ α₁ α₂ hB_ge s hs
  have hs₁ := hsm₁.1; have hs₂ := hsm₂.1
  have _ := hs₁.isProbabilityMeasure_coord; have _ := hs₂.isProbabilityMeasure_coord
  have hB₁ := hs₁.integral_sq_finsetSumLaw_pos; have hB₂ := hs₂.integral_sq_finsetSumLaw_pos
  obtain ⟨⟨hB₀sq_pos, hBsq_pos, hB_pos, hB₀_pos, _, _, _, _, hα₀_pos⟩, _, _,
    ⟨_, _, h2B_le, h4Bsq, _⟩⟩ := coupled_param_identities hB₁ hB₂
  change 0 < B₀sq at hB₀sq_pos; change 0 < Bsq at hBsq_pos
  change 0 < B at hB_pos; change 0 < B₀ at hB₀_pos
  have h1_le_B : 1 ≤ B := (le_max_left _ _).trans hB_ge
  have hC₃_big : 1400000 * (1 + 4 * mu) ≤ B := (le_max_right _ _).trans hB_ge
  have h_app := (hsm₁.append hsm₂).mono_mu (by linarith : 2 * (mu + mu) ≤ 4 * mu)
  have hs_app := h_app.1
  have hB_app : ∫ x, x ^ 2 ∂finsetSumLaw (Fin.append μ₁ μ₂) = B₀sq := by
    rw [hs_app.integral_sq_finsetSumLaw, Fin.sum_univ_add]
    simp_rw [Fin.append_left, Fin.append_right]
    rw [← hs₁.integral_sq_finsetSumLaw, ← hs₂.integral_sq_finsetSumLaw]
  have hs_le_app : |s| ≤ (1 / 100 : ℝ) * ∫ x, x ^ 2 ∂finsetSumLaw (Fin.append μ₁ μ₂) := by
    rw [hB_app]; calc |s| ≤ (1 / 480 : ℝ) * Bsq := hs
      _ ≤ (1 / 480 : ℝ) * (B₀sq / 4) := by linarith
      _ ≤ (1 / 100 : ℝ) * B₀sq := by linarith
  obtain ⟨h₀, _, hμ₀_app, _, hh₀_le_u, _⟩ := cramer_invert_mean_finsetSumLaw hs_app hs_le_app
  rw [hB_app] at hh₀_le_u
  have hh₀_960 : |h₀| ≤ 1 / 960 := calc
    |h₀| ≤ 2 * |s| / B₀sq := hh₀_le_u
    _ ≤ 2 * ((1 / 480 : ℝ) * Bsq) / B₀sq := by gcongr
    _ ≤ 2 * ((1 / 480 : ℝ) * (B₀sq / 4)) / B₀sq := by gcongr; linarith
    _ = 1 / 960 := by field_simp [hB₀sq_pos.ne']; ring
  have hh₀_240 : |h₀| ≤ 1 / 240 := hh₀_960.trans (by norm_num)
  have hh₀_120 : |h₀| ≤ 1 / 120 := hh₀_960.trans (by norm_num)
  have hh_lt : |h₀| < 1 := lt_of_le_of_lt hh₀_120 (by norm_num)
  have hderiv_app : deriv (cgf id (finsetSumLaw (Fin.append μ₁ μ₂))) h₀ =
      deriv (cgf id ν₁) h₀ + deriv (cgf id ν₂) h₀ := by
    rw [deriv_cgf_finsetSumLaw hs_app hh_lt, Fin.sum_univ_add, deriv_cgf_finsetSumLaw hs₁ hh_lt,
      deriv_cgf_finsetSumLaw hs₂ hh_lt]; simp_rw [Fin.append_left, Fin.append_right]
  have hvar_app : iteratedDeriv 2 (cgf id (finsetSumLaw (Fin.append μ₁ μ₂))) h₀ =
      iteratedDeriv 2 (cgf id ν₁) h₀ + iteratedDeriv 2 (cgf id ν₂) h₀ := by
    rw [iteratedDeriv_cgf_finsetSumLaw hs_app hh_lt 2, Fin.sum_univ_add,
      iteratedDeriv_cgf_finsetSumLaw hs₁ hh_lt 2, iteratedDeriv_cgf_finsetSumLaw hs₂ hh_lt 2]
    simp_rw [Fin.append_left, Fin.append_right]
  have hcgf_app : cgf id (finsetSumLaw (Fin.append μ₁ μ₂)) h₀ = cgf id ν₁ h₀ + cgf id ν₂ h₀ := by
    have hh1 : |h₀| ≤ 1 := hh₀_120.trans (by norm_num)
    rw [cgf_finsetSumLaw hs_app hh1, Fin.sum_univ_add, cgf_finsetSumLaw hs₁ hh1,
      cgf_finsetSumLaw hs₂ hh1]; simp_rw [Fin.append_left, Fin.append_right]
  set μ₁₀ := deriv (cgf id ν₁) h₀; set μ₂₀ := deriv (cgf id ν₂) h₀
  have hs_eq : μ₁₀ + μ₂₀ = s := by rw [← hderiv_app, hμ₀_app]
  have hs_eq_raw : deriv (cgf id (finsetSumLaw μ₁)) h₀ +
      deriv (cgf id (finsetSumLaw μ₂)) h₀ = s := hs_eq
  set t₀ := α₂ * μ₁₀ - α₁ * μ₂₀
  set v₁ := iteratedDeriv 2 (cgf id ν₁) h₀; set v₂ := iteratedDeriv 2 (cgf id ν₂) h₀
  set α₀ := α₁ + α₂; set vs := α₀ ^ 2 * v₁ * v₂ / (v₁ + v₂)
  have ht₀_bd := coupled_saddlepoint_shift_le hs₁ hs₂ hh₀_120
  have hvs_bd := coupled_saddlepoint_var_bounds hs₁ hs₂ hh₀_120
  dsimp only at ht₀_bd hvs_bd; rw [hs_eq_raw] at ht₀_bd hvs_bd
  have hv₀_bounds := iteratedDeriv_two_cgf_finsetSumLaw_bounds hs_app (hh₀_120.trans (by norm_num))
  rw [hvar_app, hB_app] at hv₀_bounds
  have hv₀_pos : 0 < v₁ + v₂ := by linarith [hv₀_bounds.1]
  have hv₀_le : v₁ + v₂ ≤ 2 * B₀sq := hv₀_bounds.2
  set I₀ := (h₀ * μ₁₀ - cgf id ν₁ h₀) + (h₀ * μ₂₀ - cgf id ν₂ h₀)
  have hI₀_eq : h₀ * s - cgf id (finsetSumLaw (Fin.append μ₁ μ₂)) h₀ = I₀ := by
    rw [← hs_eq, hcgf_app]; dsimp only [I₀]; ring
  set G₀ := (Real.sqrt (2 * Real.pi * (v₁ + v₂)))⁻¹ * Real.exp (-I₀)
  set ε₀ := 700000 * (1 + 4 * mu) / B
  have h1_le_B₀ : 1 ≤ Real.sqrt (∫ y, y ^ 2 ∂finsetSumLaw (Fin.append μ₁ μ₂)) := by
    rw [hB_app]; exact h1_le_B.trans (by linarith)
  have hε₀_le : 700000 * (1 + 4 * mu) /
      Real.sqrt (∫ y, y ^ 2 ∂finsetSumLaw (Fin.append μ₁ μ₂)) ≤ ε₀ := by
    rw [hB_app]; exact div_le_div_of_nonneg_left (by positivity) hB_pos (by linarith)
  have hε₀_half : ε₀ ≤ 1 / 2 := by dsimp only [ε₀]; rw [div_le_iff₀ hB_pos]; linarith
  have hmarg_clt := local_clt_density_sandwich h_app h1_le_B₀ hh₀_120 ε₀ hε₀_le hε₀_half
  dsimp only at hmarg_clt
  rw [hμ₀_app, hvar_app, hI₀_eq,
    ← smoothMargDensity_eq_charFunDensity hsm₁ hsm₂ hα₀_pos s] at hmarg_clt
  have hmarg_pos : 0 < smoothMargDensity ν₁ ν₂ α₁ α₂ s :=
    lt_of_lt_of_le (mul_pos (by positivity) (Real.exp_pos _)) hmarg_clt.1
  set a := (c₂ / 4) * (B / B₀)
  have ha_pos : 0 < a := by positivity
  have harg_tail : -a * (c₂ * B * B₀) = -η * Bsq := by
    dsimp only [a, η]; rw [← Real.sq_sqrt hBsq_pos.le]; field_simp [hB₀_pos.ne']; ring
  have hinner := smoothCondDensity_inner_sandwich hsm₁ hsm₂ hh₀_960 hs_eq hB_ge hmarg_clt.1
    hmarg_clt.2.1
  refine ⟨t₀, vs, ht₀_bd.2, hvs_bd.1, hvs_bd.2.1, hvs_bd.2.2, hmarg_pos, ?_, ?_, ?_⟩
  · intro t ht
    refine hinner t (ht.trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num [c₂]) hB_pos.le)
      hB₀_pos.le
  · have hpt := smoothCondDensity_outer_tail_pt hsm₁ hsm₂ hh₀_240 (c₂ := c₂)
      (by norm_num [c₂]) (by norm_num [c₂]) 1 (Or.inl rfl) hs_eq h1_le_B hv₀_le hmarg_clt.2.2
    have hdom : IntegrableOn (fun t : ℝ ↦ (3200 * (1 + mu) ^ 2 / B₀) * Real.exp (-a * (t - t₀)))
        (Ioi (t₀ + c₂ * B * B₀)) := by
      rw [show (fun t : ℝ ↦ (3200 * (1 + mu) ^ 2 / B₀) * Real.exp (-a * (t - t₀))) =
        fun t ↦ ((3200 * (1 + mu) ^ 2 / B₀) * Real.exp (a * t₀)) * Real.exp (-a * t) by
        ext t; rw [mul_assoc, ← Real.exp_add]; congr 2; ring]
      exact (integrableOn_exp_mul_Ioi (by linarith : -a < 0) _).const_mul _
    have hmono := setIntegral_mono_on (integrable_smoothCondDensity ν₁ ν₂ α₁ α₂ s).integrableOn
      hdom measurableSet_Ioi fun t ht ↦ by
        have ht' : c₂ * B * B₀ ≤ 1 * (t - t₀) := by
          have hmem : t₀ + c₂ * B * B₀ < t := ht; linarith
        simpa only [one_mul] using hpt t ht'
    rw [integral_const_mul, setIntegral_Ioi_exp_neg_sub ha_pos, harg_tail] at hmono
    refine hmono.trans_eq ?_; dsimp only [a, Cout, c₂]; field_simp [hB_pos.ne', hB₀_pos.ne']; ring
  · have hpt := smoothCondDensity_outer_tail_pt hsm₁ hsm₂ hh₀_240 (c₂ := c₂)
      (by norm_num [c₂]) (by norm_num [c₂]) (-1) (Or.inr rfl) hs_eq h1_le_B hv₀_le hmarg_clt.2.2
    have hdom : IntegrableOn (fun t : ℝ ↦ (3200 * (1 + mu) ^ 2 / B₀) * Real.exp (-a * (t₀ - t)))
        (Iio (t₀ - c₂ * B * B₀)) := by
      have hint_oi := (integrable_indicator_iff (s := Ioi (c₂ * B * B₀)) measurableSet_Ioi).mpr
        (integrableOn_exp_mul_Ioi (by linarith : -a < 0) _)
      have hcomp : Integrable (fun t : ℝ ↦ (Iio (t₀ - c₂ * B * B₀)).indicator
          (fun y ↦ Real.exp (-a * (t₀ - y))) t) volume := by
        refine (hint_oi.comp_sub_left t₀).congr (ae_of_all _ fun t ↦ ?_)
        dsimp only
        by_cases ht : t < t₀ - c₂ * B * B₀
        · rw [Set.indicator_of_mem (mem_Ioi.mpr (by linarith)), Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem (by simp only [mem_Ioi, not_lt]; linarith),
            Set.indicator_of_notMem ht]
      exact ((integrable_indicator_iff measurableSet_Iio).mp hcomp).const_mul _
    have hmono := setIntegral_mono_on (integrable_smoothCondDensity ν₁ ν₂ α₁ α₂ s).integrableOn
      hdom measurableSet_Iio fun t ht ↦ by
        have ht' : c₂ * B * B₀ ≤ -1 * (t - t₀) := by
          have hmem : t < t₀ - c₂ * B * B₀ := ht; linarith
        simpa only [neg_one_mul, neg_sub] using hpt t ht'
    rw [integral_const_mul, setIntegral_Iio_exp_neg_sub ha_pos, harg_tail] at hmono
    refine hmono.trans_eq ?_; dsimp only [a, Cout, c₂]; field_simp [hB_pos.ne', hB₀_pos.ne']; ring

end CondDensitySandwich

end ProbabilityTheory
