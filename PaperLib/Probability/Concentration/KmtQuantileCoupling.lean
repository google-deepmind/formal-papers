/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.KmtCramerTilt
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Dimensional Cramér Moderate-Deviation Quantile Coupling

This module turns the Laplace-tilted tail approximation `cramer_tail_approx_le` from
`PaperLib.Probability.Concentration.KmtCramerTilt` into:
1. two-sided relative Cramér moderate-deviation tail bounds comparing `(kmtSumLaw ν m).real (Ioi x)`
   with `gaussianQ (x / √m)` for `0 < x ≤ c₂ * m`;
2. quadratic quantile deviation bounds `|Q_m(y) - y| ≤ D * (1 + y ^ 2 / m)` on the moderate
   window `|y| ≤ c₁ * m`, for both the lower and upper quantile functions;
3. uniform exponential-moment control
   `∫⁻ y, ENNReal.ofReal (Real.exp (lam₀ * |Q_m(y) - y|)) ∂(gaussianReal 0 m) ≤ ENNReal.ofReal C₁`
   across all `m ≥ 1`.

## Main declarations

* `ProbabilityTheory.cramer_invert_mean`: solves `deriv (cgf id ν) h = u` on `[0, p.h₁ / 2]`.
* `ProbabilityTheory.cramer_rel_tail_bounds`: two-sided relative Cramér moderate-deviation bounds
  for `(kmtSumLaw ν m).real (Ioi x)` against `gaussianQ (x / √m)`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Inverting the tilted mean and Cramér relative tail bounds -/

section CramerRelativeTail

/-- Elementary bound `exp (-2 * ε) ≤ 1 - ε` on `[0, 1 / 2]`. -/
lemma exp_neg_two_mul_le_one_sub {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    Real.exp (-2 * ε) ≤ 1 - ε := by
  have h2 : Real.exp (-2 * ε) = (Real.exp (2 * ε))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  have h3 : 1 + 2 * ε ≤ Real.exp (2 * ε) := by
    linarith [Real.add_one_le_exp (2 * ε)]
  have h4 : (Real.exp (2 * ε))⁻¹ ≤ (1 + 2 * ε)⁻¹ :=
    inv_anti₀ (by linarith) h3
  have h5 : (1 + 2 * ε)⁻¹ ≤ 1 - ε := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  exact h2.le.trans (h4.trans h5)

private lemma hasDerivAt_deriv_cgf {ν : Measure ℝ}
    (p : KmtTiltParams ν) {t : ℝ} (ht : |t| ≤ p.h₁) :
    HasDerivAt (deriv (cgf id ν)) (iteratedDeriv 2 (cgf id ν) t) t := by
  have hda : DifferentiableAt ℝ (deriv (cgf id ν)) t :=
    (analyticAt_cgf (p.mem_interior t ht)).deriv.differentiableAt
  have heq : deriv (deriv (cgf id ν)) t = iteratedDeriv 2 (cgf id ν) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [← heq]
  exact hda.hasDerivAt

private lemma mean_bounds_of_nonneg {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0) (p : KmtTiltParams ν) {h : ℝ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ p.h₁) :
    (1 / 2) * h ≤ deriv (cgf id ν) h ∧ deriv (cgf id ν) h ≤ 2 * h := by
  have h0_mem : (0 : ℝ) ∈ interior (integrableExpSet id ν) :=
    p.mem_interior 0 (by simp [p.h₁_pos.le])
  have hμ0 : deriv (cgf id ν) 0 = 0 := by
    rw [deriv_cgf_zero h0_mem]; simpa [id_eq] using hmean
  rcases eq_or_lt_of_le hh0 with rfl | hhpos
  · simp [hμ0]
  · have hdiff : ∀ t ∈ Icc (0 : ℝ) h,
        HasDerivAt (deriv (cgf id ν)) (iteratedDeriv 2 (cgf id ν) t) t := fun t ht ↦
      hasDerivAt_deriv_cgf p (abs_le.mpr ⟨by linarith [p.h₁_pos, ht.1], ht.2.trans hh1⟩)
    obtain ⟨c, hc, hmc⟩ := exists_deriv_eq_slope (deriv (cgf id ν)) hhpos
      (fun t ht ↦ (hdiff t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hdiff t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
    have hc_abs : |c| ≤ p.h₁ := abs_le.mpr ⟨by linarith [p.h₁_pos, hc.1], hc.2.le.trans hh1⟩
    rw [(hdiff c ⟨hc.1.le, hc.2.le⟩).deriv, hμ0, sub_zero, sub_zero, eq_div_iff hhpos.ne'] at hmc
    have hv1 := p.var_ge_half c hc_abs
    have hv2 := p.var_le_two c hc_abs
    constructor <;> nlinarith

/-- For `u ∈ [0, p.h₁ / 2]`, there exists a tilting parameter `h ∈ [0, p.h₁]` solving
`deriv (cgf id ν) h = u`, with `(1 / 2) * u ≤ h ≤ 2 * u`. -/
lemma cramer_invert_mean {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0) (p : KmtTiltParams ν) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ p.h₁ / 2) :
    ∃ h : ℝ, 0 ≤ h ∧ h ≤ p.h₁ ∧ deriv (cgf id ν) h = u ∧
      (1 / 2) * u ≤ h ∧ h ≤ 2 * u := by
  have hcont : ContinuousOn (deriv (cgf id ν)) (Icc 0 p.h₁) := fun t ht ↦
    (hasDerivAt_deriv_cgf p
      (abs_le.mpr ⟨by linarith [p.h₁_pos, ht.1], ht.2⟩)).continuousAt.continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ interior (integrableExpSet id ν) :=
    p.mem_interior 0 (by simp [p.h₁_pos.le])
  have hμ0 : deriv (cgf id ν) 0 = 0 := by
    rw [deriv_cgf_zero h0_mem]; simpa [id_eq] using hmean
  have hμh₁ : p.h₁ / 2 ≤ deriv (cgf id ν) p.h₁ := by
    have := (mean_bounds_of_nonneg hmean p p.h₁_pos.le le_rfl).1
    linarith
  have hu_mem : u ∈ Icc (deriv (cgf id ν) 0) (deriv (cgf id ν) p.h₁) := by
    rw [hμ0]; exact ⟨hu0, hu1.trans hμh₁⟩
  obtain ⟨h, hhIcc, hμh⟩ := intermediate_value_Icc p.h₁_pos.le hcont hu_mem
  have hb := mean_bounds_of_nonneg hmean p hhIcc.1 hhIcc.2
  rw [hμh] at hb
  exact ⟨h, hhIcc.1, hhIcc.2, hμh, by linarith, by linarith⟩

/-- Exponent mismatch between `cgf id ν h - h * μh` and `-μh ^ 2 / 2`. -/
lemma cramer_exponent_error_le {ν : Measure ℝ}
    (p : KmtTiltParams ν) {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ p.h₁) :
    let μh := deriv (cgf id ν) h
    |cgf id ν h - h * μh + μh ^ 2 / 2| ≤ (p.C₃ / 6 + p.C₃ ^ 2 * p.h₁ / 8) * h ^ 3 := by
  intro μh
  have habs : |h| ≤ p.h₁ := by rwa [abs_of_nonneg hh0]
  have hcgf := p.cgf_sub_le h habs
  have hmean := p.mean_sub_le h habs
  rw [abs_of_nonneg hh0] at hcgf
  have hid : cgf id ν h - h * μh + μh ^ 2 / 2 =
      (cgf id ν h - h ^ 2 / 2) + (μh - h) ^ 2 / 2 := by ring
  rw [hid]
  have hsq : (μh - h) ^ 2 / 2 ≤ (p.C₃ ^ 2 / 8) * h ^ 4 := by
    have h1 : |μh - h| ^ 2 ≤ ((p.C₃ / 2) * h ^ 2) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hmean 2
    rw [sq_abs] at h1
    nlinarith
  have h4 : h ^ 4 ≤ p.h₁ * h ^ 3 := by
    have : h ^ 4 = h * h ^ 3 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hh1 (by positivity)
  have hnn : 0 ≤ (μh - h) ^ 2 / 2 := by positivity
  calc |(cgf id ν h - h ^ 2 / 2) + (μh - h) ^ 2 / 2|
      ≤ |cgf id ν h - h ^ 2 / 2| + |(μh - h) ^ 2 / 2| := abs_add_le _ _
    _ = |cgf id ν h - h ^ 2 / 2| + (μh - h) ^ 2 / 2 := by rw [abs_of_nonneg hnn]
    _ ≤ p.C₃ / 6 * h ^ 3 + (p.C₃ ^ 2 / 8) * (p.h₁ * h ^ 3) := by
        have hC2 : 0 ≤ p.C₃ ^ 2 / 8 := by positivity
        nlinarith
    _ = (p.C₃ / 6 + p.C₃ ^ 2 * p.h₁ / 8) * h ^ 3 := by ring

/-- Logarithmic Mills-ratio discrepancy between `u = h * √(m * vh)` and `v = √m * μh`. -/
lemma cramer_log_millsRatio_error_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0) (p : KmtTiltParams ν) {m : ℕ} (hm : 1 ≤ m)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ p.h₁) :
    let μh := deriv (cgf id ν) h
    let vh := iteratedDeriv 2 (cgf id ν) h
    let u := h * Real.sqrt ((m : ℝ) * vh)
    let v := Real.sqrt (m : ℝ) * μh
    |Real.log (millsRatio u) - Real.log (millsRatio v)| ≤ 6 * p.C₃ * h := by
  intro μh vh u v
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have habs : |h| ≤ p.h₁ := by rwa [abs_of_pos hh0]
  have hvh_ge : 1 / 2 ≤ vh := p.var_ge_half h habs
  have hvh_pos : 0 < vh := by linarith
  have hμh_ge : (1 / 2) * h ≤ μh := (mean_bounds_of_nonneg hmean p hh0.le hh1).1
  have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
  have hv_nn : 0 ≤ v := by dsimp only [v]; nlinarith [Real.sqrt_nonneg (m : ℝ)]
  have hsqrt_vh_ge : (1 / 2 : ℝ) ≤ Real.sqrt vh :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hu_ge : (1 / 2) * (Real.sqrt (m : ℝ) * h) ≤ u := by
    have : u = Real.sqrt (m : ℝ) * (h * Real.sqrt vh) := by
      dsimp only [u]; rw [Real.sqrt_mul hm_pos.le]; ring
    rw [this]
    nlinarith [Real.sqrt_nonneg (m : ℝ)]
  have hv_ge : (1 / 2) * (Real.sqrt (m : ℝ) * h) ≤ v := by
    dsimp only [v]; nlinarith [Real.sqrt_nonneg (m : ℝ)]
  have hmin_ge : (1 / 2) * (Real.sqrt (m : ℝ) * h) ≤ min u v := le_min hu_ge hv_ge
  have hsqrt_diff : |Real.sqrt vh - 1| ≤ p.C₃ * h := by
    have hpos : 0 < Real.sqrt vh + 1 := by linarith
    have hfac : (Real.sqrt vh - 1) * (Real.sqrt vh + 1) = vh - 1 := by
      have := Real.sq_sqrt hvh_pos.le
      nlinarith
    have hmul : |Real.sqrt vh - 1| * (Real.sqrt vh + 1) = |vh - 1| := by
      rw [← abs_of_pos hpos, ← abs_mul, hfac]
    have hvar : |vh - 1| ≤ p.C₃ * h := by
      have hv := p.var_sub_one_le h habs
      rwa [abs_of_pos hh0] at hv
    nlinarith [abs_nonneg (Real.sqrt vh - 1)]
  have huv_diff : |u - v| ≤ (3 / 2) * p.C₃ * Real.sqrt (m : ℝ) * h ^ 2 := by
    have hu_eq : u = Real.sqrt (m : ℝ) * (h * Real.sqrt vh) := by
      dsimp only [u]; rw [Real.sqrt_mul hm_pos.le]; ring
    have hsub : u - v = Real.sqrt (m : ℝ) * (h * (Real.sqrt vh - 1) + (h - μh)) := by
      rw [hu_eq]; dsimp only [v]; ring
    rw [hsub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg (m : ℝ))]
    have hmean_err : |h - μh| ≤ (p.C₃ / 2) * h ^ 2 := by
      rw [abs_sub_comm]; exact p.mean_sub_le h habs
    have htri : |h * (Real.sqrt vh - 1) + (h - μh)| ≤ (3 / 2) * p.C₃ * h ^ 2 := by
      calc |h * (Real.sqrt vh - 1) + (h - μh)|
          ≤ |h * (Real.sqrt vh - 1)| + |h - μh| := abs_add_le _ _
        _ = h * |Real.sqrt vh - 1| + |h - μh| := by rw [abs_mul, abs_of_pos hh0]
        _ ≤ h * (p.C₃ * h) + (p.C₃ / 2) * h ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hsqrt_diff hh0.le) hmean_err
        _ = (3 / 2) * p.C₃ * h ^ 2 := by ring
    calc Real.sqrt (m : ℝ) * |h * (Real.sqrt vh - 1) + (h - μh)|
        ≤ Real.sqrt (m : ℝ) * ((3 / 2) * p.C₃ * h ^ 2) :=
          mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _)
      _ = (3 / 2) * p.C₃ * Real.sqrt (m : ℝ) * h ^ 2 := by ring
  have hlog := abs_log_millsRatio_sub_le hu_nn hv_nn
  have hden_pos : 0 < min u v + 1 := by linarith [le_min hu_nn hv_nn]
  have hden_ge : (1 / 2) * (Real.sqrt (m : ℝ) * h) ≤ min u v + 1 := by linarith
  have hC₃_pos : 0 < p.C₃ := by linarith [p.C₃_ge_one]
  refine hlog.trans ?_
  rw [div_le_iff₀ hden_pos]
  calc 2 * |u - v|
      ≤ 2 * ((3 / 2) * p.C₃ * Real.sqrt (m : ℝ) * h ^ 2) := by linarith
    _ = 6 * p.C₃ * h * ((1 / 2) * (Real.sqrt (m : ℝ) * h)) := by ring
    _ ≤ 6 * p.C₃ * h * (min u v + 1) :=
        mul_le_mul_of_nonneg_left hden_ge (by positivity)

private lemma cramer_main_ratio_eq (m : ℕ) (hm : (0 : ℝ) < (m : ℝ))
    (κ h μh u v : ℝ) (hv_eq : v = Real.sqrt (m : ℝ) * μh) :
    Real.exp ((m : ℝ) * (κ - h * μh)) * (Real.exp (u ^ 2 / 2) * gaussianQ u) =
      Real.exp ((m : ℝ) * (κ - h * μh + μh ^ 2 / 2) +
        (Real.log (millsRatio u) - Real.log (millsRatio v))) * gaussianQ v := by
  have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hRv : millsRatio v ≠ 0 := millsRatio_ne_zero v
  have hmv : -(v ^ 2 / 2) = -((m : ℝ) * (μh ^ 2 / 2)) := by
    rw [hv_eq, mul_pow, Real.sq_sqrt hm.le]; ring
  have hQv : gaussianQ v = Real.exp (-(v ^ 2 / 2)) * (millsRatio v / Real.sqrt (2 * Real.pi)) := by
    have h1 := exp_mul_gaussianQ_eq_millsRatio_div v
    have h2 : Real.exp (-(v ^ 2 / 2)) * (Real.exp (v ^ 2 / 2) * gaussianQ v) = gaussianQ v := by
      rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    rw [← h1, h2]
  rw [exp_mul_gaussianQ_eq_millsRatio_div u, hQv, hmv, Real.exp_add, Real.exp_sub,
    Real.exp_log (millsRatio_pos u), Real.exp_log (millsRatio_pos v)]
  have hcancel : Real.exp ((m : ℝ) * (κ - h * μh + μh ^ 2 / 2)) *
      Real.exp (-((m : ℝ) * (μh ^ 2 / 2))) = Real.exp ((m : ℝ) * (κ - h * μh)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp ((m : ℝ) * (κ - h * μh)) * (millsRatio u / Real.sqrt (2 * Real.pi))
      = (Real.exp ((m : ℝ) * (κ - h * μh + μh ^ 2 / 2)) *
          Real.exp (-((m : ℝ) * (μh ^ 2 / 2)))) *
          ((millsRatio u / millsRatio v) * (millsRatio v / Real.sqrt (2 * Real.pi))) := by
            rw [hcancel]; field_simp [hRv, hpi_ne]
    _ = Real.exp ((m : ℝ) * (κ - h * μh + μh ^ 2 / 2)) * (millsRatio u / millsRatio v) *
          (Real.exp (-((m : ℝ) * (μh ^ 2 / 2))) * (millsRatio v / Real.sqrt (2 * Real.pi))) := by
            ring

private lemma cramer_rel_eps_le {B m_r σ h : ℝ}
    (hB : 0 < B) (hm : 0 < m_r) (hh : 0 < h) (hσ_pos : 0 < σ)
    (hσ_le : σ ≤ 2 * Real.sqrt m_r) :
    let u := h * σ
    let M₀ := Real.exp (u ^ 2 / 2) * gaussianQ u
    (2 * B / Real.sqrt m_r) / M₀ ≤ 6 * B * (1 / Real.sqrt m_r + 2 * h) := by
  intro u M₀
  have hsm_pos : 0 < Real.sqrt m_r := Real.sqrt_pos.mpr hm
  have hu_pos : 0 < u := mul_pos hh hσ_pos
  have hpi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hpi_le : Real.sqrt (2 * Real.pi) ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  have hM₀_eq : M₀ = millsRatio u / Real.sqrt (2 * Real.pi) :=
    exp_mul_gaussianQ_eq_millsRatio_div u
  have hR_ge : 1 / (u + 1) ≤ millsRatio u := inv_add_one_le_millsRatio hu_pos.le
  have hM₀_ge : 1 / (3 * (u + 1)) ≤ M₀ := by
    rw [hM₀_eq]
    have h1 : 1 / (3 * (u + 1)) = (1 / (u + 1)) / 3 := by
      have : (u + 1) ≠ 0 := by linarith
      field_simp [this]
    rw [h1]
    exact (div_le_div_of_nonneg_right hR_ge (by norm_num)).trans
      (div_le_div_of_nonneg_left (millsRatio_nonneg u) hpi_pos hpi_le)
  have hu_div : u / Real.sqrt m_r ≤ 2 * h := by
    rw [div_le_iff₀ hsm_pos]
    calc u = h * σ := rfl
      _ ≤ h * (2 * Real.sqrt m_r) := mul_le_mul_of_nonneg_left hσ_le hh.le
      _ = 2 * h * Real.sqrt m_r := by ring
  have hdiv_eq : (2 * B / Real.sqrt m_r) / (1 / (3 * (u + 1))) =
      6 * B * (u / Real.sqrt m_r + 1 / Real.sqrt m_r) := by
    field_simp [hsm_pos.ne']
    ring
  calc (2 * B / Real.sqrt m_r) / M₀
      ≤ (2 * B / Real.sqrt m_r) / (1 / (3 * (u + 1))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hM₀_ge
    _ = 6 * B * (u / Real.sqrt m_r + 1 / Real.sqrt m_r) := hdiv_eq
    _ ≤ 6 * B * (2 * h + 1 / Real.sqrt m_r) := by nlinarith
    _ = 6 * B * (1 / Real.sqrt m_r + 2 * h) := by ring

/-- Two-sided relative Cramér moderate-deviation tail bounds for `(kmtSumLaw ν m).real (Ioi x)`
compared with `gaussianQ (x / √m)`. -/
theorem cramer_rel_tail_bounds {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0) (p : KmtTiltParams ν) :
    ∃ (c₂ C₆ : ℝ) (m₀ : ℕ), 0 < c₂ ∧ 0 < C₆ ∧ 1 ≤ m₀ ∧
      ∀ {m : ℕ}, m₀ ≤ m → ∀ {x : ℝ}, 0 < x → x ≤ c₂ * (m : ℝ) →
        Real.exp (-C₆ * (1 / Real.sqrt (m : ℝ) + x / (m : ℝ) + x ^ 3 / (m : ℝ) ^ 2)) *
            gaussianQ (x / Real.sqrt (m : ℝ)) ≤
          (kmtSumLaw ν m).real (Ioi x) ∧
        (kmtSumLaw ν m).real (Ioi x) ≤
          Real.exp (C₆ * (1 / Real.sqrt (m : ℝ) + x / (m : ℝ) + x ^ 3 / (m : ℝ) ^ 2)) *
            gaussianQ (x / Real.sqrt (m : ℝ)) := by
  let B : ℝ := 27 * (2 : ℝ) ^ (3 / 2 : ℝ) * p.ρ₃
  have hB_pos : 0 < B := by
    have hρ := p.ρ₃_pos
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    dsimp only [B]; positivity
  have hC₃_pos : 0 < p.C₃ := by linarith [p.C₃_ge_one]
  let h₂ : ℝ := min p.h₁ (1 / (48 * B))
  have hh₂_pos : 0 < h₂ := lt_min p.h₁_pos (by positivity)
  let c₂ : ℝ := h₂ / 2
  have hc₂_pos : 0 < c₂ := half_pos hh₂_pos
  let m₀ : ℕ := max 1 (Nat.ceil ((24 * B) ^ (2 : ℕ)))
  have hm₀_ge1 : 1 ≤ m₀ := le_max_left _ _
  have hm₀_B : 24 * B ≤ Real.sqrt (m₀ : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : (Nat.ceil ((24 * B) ^ (2 : ℕ)) : ℝ) ≤ (m₀ : ℝ) :=
      Nat.cast_le.mpr (le_max_right 1 (Nat.ceil ((24 * B) ^ (2 : ℕ))))
    exact (Nat.le_ceil ((24 * B) ^ (2 : ℕ))).trans h1
  let C_exp : ℝ := p.C₃ / 6 + p.C₃ ^ 2 * p.h₁ / 8
  have hCexp_pos : 0 < C_exp := by
    have := p.h₁_pos; dsimp only [C_exp]; positivity
  let C₆ : ℝ := max (12 * B) (max (12 * p.C₃ + 48 * B) (8 * C_exp))
  have hC₆_pos : 0 < C₆ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨c₂, C₆, m₀, hc₂_pos, hC₆_pos, hm₀_ge1, fun {m} hm {x} hx0 hx1 ↦ ?_⟩
  have hm1 : 1 ≤ m := hm₀_ge1.trans hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hxm_pos : 0 < x / (m : ℝ) := div_pos hx0 hm_pos
  have hxm_le_h₂ : x / (m : ℝ) ≤ h₂ / 2 := (div_le_iff₀ hm_pos).mpr hx1
  have hxm_le_h₁ : x / (m : ℝ) ≤ p.h₁ / 2 :=
    hxm_le_h₂.trans (by linarith [min_le_left p.h₁ (1 / (48 * B))])
  obtain ⟨h, _, hh_le_h₁, hμh_eq, hh_ge_u, hh_le_u⟩ :=
    cramer_invert_mean hmean p hxm_pos.le hxm_le_h₁
  have hh0 : 0 < h := by linarith
  have hh_le_h₂ : h ≤ h₂ := by linarith
  set μh := deriv (cgf id ν) h
  set vh := iteratedDeriv 2 (cgf id ν) h
  set σ := Real.sqrt ((m : ℝ) * vh)
  set u := h * σ
  set v := x / Real.sqrt (m : ℝ)
  have hx_eq : (m : ℝ) * μh = x := by
    rw [hμh_eq]; field_simp [hm_pos.ne']
  have hv_eq : v = Real.sqrt (m : ℝ) * μh := by
    dsimp only [v]
    rw [hμh_eq]
    have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    field_simp [hm_pos.ne', hsm_pos.ne']
    linarith [hsq]
  have habs_h : |h| ≤ p.h₁ := by rwa [abs_of_pos hh0]
  have hvh_pos : 0 < vh := lt_of_lt_of_le (by norm_num) (p.var_ge_half h habs_h)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (mul_pos hm_pos hvh_pos)
  have hσ_le : σ ≤ 2 * Real.sqrt (m : ℝ) := by
    dsimp only [σ]
    rw [Real.sqrt_mul hm_pos.le]
    have hvh_le : vh ≤ 2 := p.var_le_two h habs_h
    have : Real.sqrt vh ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    nlinarith [hsm_pos]
  have happrox := cramer_tail_approx_le p hm1 hh0 hh_le_h₁
  dsimp only at happrox
  rw [hx_eq] at happrox
  set E₀ : ℝ := Real.exp ((m : ℝ) * (cgf id ν h - h * μh))
  set M₀ : ℝ := Real.exp (u ^ 2 / 2) * gaussianQ u
  have hE₀_pos : 0 < E₀ := Real.exp_pos _
  have hM₀_pos : 0 < M₀ := mul_pos (Real.exp_pos _) (gaussianQ_pos u)
  set ε : ℝ := (2 * B / Real.sqrt (m : ℝ)) / M₀
  have hε_nn : 0 ≤ ε := by positivity
  have hε_le : ε ≤ 6 * B * (1 / Real.sqrt (m : ℝ) + 2 * h) :=
    cramer_rel_eps_le hB_pos hm_pos hh0 hσ_pos hσ_le
  have hε_half : ε ≤ 1 / 2 := by
    have hsm_ge : 24 * B ≤ Real.sqrt (m : ℝ) :=
      hm₀_B.trans (Real.sqrt_le_sqrt (by exact_mod_cast hm))
    have h1 : 1 / Real.sqrt (m : ℝ) ≤ 1 / (24 * B) :=
      one_div_le_one_div_of_le (by positivity) hsm_ge
    have h2 : 2 * h ≤ 1 / (24 * B) := by
      have hhB : h ≤ 1 / (48 * B) := hh_le_h₂.trans (min_le_right _ _)
      have hmul : 2 * (1 / (48 * B)) = 1 / (24 * B) := by field_simp [hB_pos.ne']; ring
      linarith
    have h3 : 6 * B * (1 / Real.sqrt (m : ℝ) + 2 * h) ≤
        6 * B * (1 / (24 * B) + 1 / (24 * B)) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
    have h4 : 6 * B * (1 / (24 * B) + 1 / (24 * B)) = 1 / 2 := by
      field_simp [hB_pos.ne']; ring
    exact hε_le.trans (h3.trans_eq h4)
  have hratio : E₀ * M₀ =
      Real.exp ((m : ℝ) * (cgf id ν h - h * μh + μh ^ 2 / 2) +
        (Real.log (millsRatio u) - Real.log (millsRatio v))) * gaussianQ v :=
    cramer_main_ratio_eq m hm_pos (cgf id ν h) h μh u v hv_eq
  set Δ₁ : ℝ := (m : ℝ) * (cgf id ν h - h * μh + μh ^ 2 / 2)
  set Δ₂ : ℝ := Real.log (millsRatio u) - Real.log (millsRatio v)
  have hΔ₁ : |Δ₁| ≤ (8 * C_exp) * (x ^ 3 / (m : ℝ) ^ 2) := by
    have hce := cramer_exponent_error_le p hh0.le hh_le_h₁
    dsimp only at hce
    have hh3_le : (m : ℝ) * h ^ 3 ≤ 8 * (x ^ 3 / (m : ℝ) ^ 2) := by
      have h1 : h ^ 3 ≤ (2 * (x / (m : ℝ))) ^ 3 := pow_le_pow_left₀ hh0.le hh_le_u 3
      calc (m : ℝ) * h ^ 3 ≤ (m : ℝ) * (2 * (x / (m : ℝ))) ^ 3 :=
            mul_le_mul_of_nonneg_left h1 hm_pos.le
        _ = 8 * (x ^ 3 / (m : ℝ) ^ 2) := by field_simp [hm_pos.ne']; ring
    calc |Δ₁| = (m : ℝ) * |cgf id ν h - h * μh + μh ^ 2 / 2| := by
          dsimp only [Δ₁]; rw [abs_mul, abs_of_pos hm_pos]
      _ ≤ (m : ℝ) * (C_exp * h ^ 3) := mul_le_mul_of_nonneg_left hce hm_pos.le
      _ = C_exp * ((m : ℝ) * h ^ 3) := by ring
      _ ≤ C_exp * (8 * (x ^ 3 / (m : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hh3_le hCexp_pos.le
      _ = (8 * C_exp) * (x ^ 3 / (m : ℝ) ^ 2) := by ring
  have hΔ₂ : |Δ₂| ≤ 6 * p.C₃ * h := by
    have hlog := cramer_log_millsRatio_error_le hmean p hm1 hh0 hh_le_h₁
    dsimp only at hlog
    simpa only [Δ₂, u, σ, v, hv_eq, μh, vh] using hlog
  set Err : ℝ := C₆ * (1 / Real.sqrt (m : ℝ) + x / (m : ℝ) + x ^ 3 / (m : ℝ) ^ 2)
  have htot : |Δ₁| + |Δ₂| + 2 * ε ≤ Err := by
    have hC₆_1 : 12 * B ≤ C₆ := le_max_left _ _
    have hC₆_2 : 12 * p.C₃ + 48 * B ≤ C₆ := (le_max_left _ _).trans (le_max_right _ _)
    have hC₆_3 : 8 * C_exp ≤ C₆ := (le_max_right _ _).trans (le_max_right _ _)
    have h1 : 0 ≤ 1 / Real.sqrt (m : ℝ) := by positivity
    have h2 : 0 ≤ x / (m : ℝ) := by positivity
    have h3 : 0 ≤ x ^ 3 / (m : ℝ) ^ 2 := by positivity
    have hterm2 : |Δ₂| + 2 * ε ≤
        (12 * B) * (1 / Real.sqrt (m : ℝ)) + (12 * p.C₃ + 48 * B) * (x / (m : ℝ)) := by
      have h2ε : 2 * ε ≤ 12 * B * (1 / Real.sqrt (m : ℝ)) + 24 * B * h := by
        calc 2 * ε ≤ 2 * (6 * B * (1 / Real.sqrt (m : ℝ) + 2 * h)) :=
              mul_le_mul_of_nonneg_left hε_le (by norm_num)
          _ = 12 * B * (1 / Real.sqrt (m : ℝ)) + 24 * B * h := by ring
      have hcoef : (6 * p.C₃ + 24 * B) * h ≤ (12 * p.C₃ + 48 * B) * (x / (m : ℝ)) := by
        calc (6 * p.C₃ + 24 * B) * h
            ≤ (6 * p.C₃ + 24 * B) * (2 * (x / (m : ℝ))) :=
              mul_le_mul_of_nonneg_left hh_le_u (by positivity)
          _ = (12 * p.C₃ + 48 * B) * (x / (m : ℝ)) := by ring
      linarith
    have ha : (12 * B) * (1 / Real.sqrt (m : ℝ)) ≤ C₆ * (1 / Real.sqrt (m : ℝ)) :=
      mul_le_mul_of_nonneg_right hC₆_1 h1
    have hb : (12 * p.C₃ + 48 * B) * (x / (m : ℝ)) ≤ C₆ * (x / (m : ℝ)) :=
      mul_le_mul_of_nonneg_right hC₆_2 h2
    have hc : (8 * C_exp) * (x ^ 3 / (m : ℝ) ^ 2) ≤ C₆ * (x ^ 3 / (m : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hC₆_3 h3
    have hErr_eq : Err = C₆ * (1 / Real.sqrt (m : ℝ)) + C₆ * (x / (m : ℝ)) +
        C₆ * (x ^ 3 / (m : ℝ) ^ 2) := by dsimp only [Err]; ring
    linarith
  have hε_eq : ε * (E₀ * M₀) = E₀ * (2 * B / Real.sqrt (m : ℝ)) := by
    dsimp only [ε]; field_simp [hM₀_pos.ne']
  have hmul_lo : (1 - ε) * (E₀ * M₀) ≤ (kmtSumLaw ν m).real (Ioi x) := by
    have hsub := (abs_le.mp happrox).1
    have : E₀ * M₀ - ε * (E₀ * M₀) ≤ (kmtSumLaw ν m).real (Ioi x) := by
      dsimp only [B] at hε_eq; linarith
    linarith
  have hmul_hi : (kmtSumLaw ν m).real (Ioi x) ≤ (1 + ε) * (E₀ * M₀) := by
    have hsub := (abs_le.mp happrox).2
    have : (kmtSumLaw ν m).real (Ioi x) ≤ E₀ * M₀ + ε * (E₀ * M₀) := by
      dsimp only [B] at hε_eq; linarith
    linarith
  have hQ_pos : 0 < gaussianQ v := gaussianQ_pos v
  constructor
  · have hneg : -C₆ * (1 / Real.sqrt (m : ℝ) + x / (m : ℝ) + x ^ 3 / (m : ℝ) ^ 2) = -Err := by
      dsimp only [Err]; ring
    rw [hneg]
    have h1 : Real.exp (-2 * ε) ≤ 1 - ε := exp_neg_two_mul_le_one_sub hε_nn hε_half
    have h2 : Real.exp (-Err) ≤ Real.exp (-2 * ε + (Δ₁ + Δ₂)) :=
      Real.exp_le_exp.mpr (by linarith [neg_abs_le Δ₁, neg_abs_le Δ₂])
    calc Real.exp (-Err) * gaussianQ v
        ≤ Real.exp (-2 * ε + (Δ₁ + Δ₂)) * gaussianQ v :=
          mul_le_mul_of_nonneg_right h2 hQ_pos.le
      _ = Real.exp (-2 * ε) * (E₀ * M₀) := by rw [hratio, Real.exp_add, mul_assoc]
      _ ≤ (1 - ε) * (E₀ * M₀) :=
          mul_le_mul_of_nonneg_right h1 (mul_pos hE₀_pos hM₀_pos).le
      _ ≤ (kmtSumLaw ν m).real (Ioi x) := hmul_lo
  · have h1 : 1 + ε ≤ Real.exp ε := by linarith [Real.add_one_le_exp ε]
    have h2 : Real.exp (ε + (Δ₁ + Δ₂)) ≤ Real.exp Err :=
      Real.exp_le_exp.mpr (by linarith [le_abs_self Δ₁, le_abs_self Δ₂])
    calc (kmtSumLaw ν m).real (Ioi x)
        ≤ (1 + ε) * (E₀ * M₀) := hmul_hi
      _ ≤ Real.exp ε * (E₀ * M₀) :=
          mul_le_mul_of_nonneg_right h1 (mul_pos hE₀_pos hM₀_pos).le
      _ = Real.exp (ε + (Δ₁ + Δ₂)) * gaussianQ v := by rw [hratio, ← mul_assoc, ← Real.exp_add]
      _ ≤ Real.exp Err * gaussianQ v := mul_le_mul_of_nonneg_right h2 hQ_pos.le

end CramerRelativeTail

/-! ### Quadratic quantile deviation bounds on the moderate-deviation window -/

section QuantileDeviation

/-- Monotonicity of the Mills ratio yields an exact Gaussian tail ratio bound
`gaussianQ w ≤ exp (-(w - v) * (w + v) / 2) * gaussianQ v` for all `v ≤ w`. -/
lemma gaussianQ_le_exp_mul_gaussianQ {v w : ℝ} (hvw : v ≤ w) :
    gaussianQ w ≤ Real.exp (-(w - v) * (w + v) / 2) * gaussianQ v := by
  have hpi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hRm : millsRatio w ≤ millsRatio v := antitone_millsRatio hvw
  have hQw : gaussianQ w = Real.exp (-(w ^ 2 / 2)) * (millsRatio w / Real.sqrt (2 * Real.pi)) := by
    have h1 := exp_mul_gaussianQ_eq_millsRatio_div w
    have h2 : Real.exp (-(w ^ 2 / 2)) * (Real.exp (w ^ 2 / 2) * gaussianQ w) = gaussianQ w := by
      rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    rw [← h1, h2]
  have hQv : gaussianQ v = Real.exp (-(v ^ 2 / 2)) * (millsRatio v / Real.sqrt (2 * Real.pi)) := by
    have h1 := exp_mul_gaussianQ_eq_millsRatio_div v
    have h2 : Real.exp (-(v ^ 2 / 2)) * (Real.exp (v ^ 2 / 2) * gaussianQ v) = gaussianQ v := by
      rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    rw [← h1, h2]
  have hexp_eq : Real.exp (-(w ^ 2 / 2)) =
      Real.exp (-(w - v) * (w + v) / 2) * Real.exp (-(v ^ 2 / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hQw, hQv, hexp_eq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hRm hpi_pos.le) (Real.exp_pos _).le

/-- Lower bound on the standard normal PDF over `[-3, 3]`: `1 / 1000 ≤ gaussianPDFReal 0 1 s`. -/
lemma inv_thousand_le_gaussianPDFReal_of_abs_le_three {s : ℝ} (hs : |s| ≤ 3) :
    (1 / 1000 : ℝ) ≤ gaussianPDFReal 0 1 s := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hpi : Real.sqrt (2 * Real.pi) ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  have hinv_pi : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [one_div]; exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hpi
  have hs2 : s ^ 2 / 2 ≤ 5 := by
    have h1 : s ^ 2 ≤ 9 := by nlinarith [abs_le.mp hs]
    linarith
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have he5 : Real.exp 5 ≤ 243 := by
    have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by
      rw [← Real.exp_natCast_mul]; norm_num
    rw [h5]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le he3 5).trans (by norm_num)
  have hexp_ge : (1 / 243 : ℝ) ≤ Real.exp (-s ^ 2 / 2) := by
    have h1 : Real.exp (-5) ≤ Real.exp (-s ^ 2 / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : (1 / 243 : ℝ) ≤ Real.exp (-5) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 5) he5
    exact h2.trans h1
  calc (1 / 1000 : ℝ) ≤ (1 / 3) * (1 / 243) := by norm_num
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-s ^ 2 / 2) :=
        mul_le_mul hinv_pi hexp_ge (by positivity) (by positivity)

/-- Berry–Esseen CDF bound for `kmtSumLaw ν m` at tilt `h = 0`. -/
lemma kmtSumLaw_berry_esseen_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0) (hvar : ∫ x, x ^ 2 ∂ν = 1) (p : KmtTiltParams ν)
    {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    |cdf (kmtSumLaw ν m) x - cdf (gaussianReal 0 1) (x / Real.sqrt (m : ℝ))| ≤
      27 * (2 : ℝ) ^ (3 / 2 : ℝ) * p.ρ₃ / Real.sqrt (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have h0_abs : |(0 : ℝ)| ≤ p.h₁ := by simp [p.h₁_pos.le]
  have h0_mem : (0 : ℝ) ∈ interior (integrableExpSet id ν) := p.mem_interior 0 h0_abs
  have hμ0 : deriv (cgf id ν) 0 = 0 := by
    rw [deriv_cgf_zero h0_mem]; simpa [id_eq] using hmean
  have hv0 : iteratedDeriv 2 (cgf id ν) 0 = 1 := by
    rw [← variance_tilted_mul (X := id) h0_mem]
    have htz : (ν.tilted fun x ↦ (0 : ℝ) * id x) = ν := by simp
    rw [htz, variance_eq_integral (by fun_prop)]
    simp [hmean, hvar]
  have htil0 : ν.tilted ((0 : ℝ) * ·) = ν := by
    have : ((fun x : ℝ ↦ (0 : ℝ) * x) : ℝ → ℝ) = 0 := by ext x; simp
    rw [this, tilted_zero]
  have hbe := tilted_berry_esseen_le p hm h0_abs (x / Real.sqrt (m : ℝ))
  dsimp only at hbe
  rw [hμ0, hv0, htil0, mul_one, div_mul_cancel₀ x hsm_pos.ne'] at hbe
  have hcdf_eq : cdf (kmtSumLaw ν m) x = (Measure.pi fun _ : Fin m ↦ ν).real
      {z : Fin m → ℝ | ∑ i : Fin m, (z i - 0) ≤ x} := by
    rw [cdf_eq_real, kmtSumLaw_def, Measure.real, Measure.real,
      Measure.map_apply (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
        measurableSet_Iic]
    congr 2; ext z; simp
  rwa [← hcdf_eq] at hbe

/-- Generic quantile sandwich from strict CDF inequalities: if `cdf μ a < t` and `t < cdf μ b`
for `t ∈ (0, 1)`, then `a ≤ μ.quantile t` and `μ.upperQuantile t ≤ b`. -/
lemma quantile_sandwich_of_cdf_lt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (ha : cdf μ a < t) (hb : t < cdf μ b) :
    a ≤ μ.quantile t ∧ μ.upperQuantile t ≤ b := by
  constructor
  · exact ((Measure.lt_quantile_iff μ ht0 ht1).mpr ha).le
  · refine le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_
    have hsub : Iic b ⊆ Iio z := fun x hx ↦ lt_of_le_of_lt hx hz
    have hlt : t < μ.real (Iio z) := by
      have h1 : cdf μ b = μ.real (Iic b) := cdf_eq_real μ b
      exact hb.trans_le (h1 ▸ measureReal_mono hsub)
    exact ((Measure.upperQuantile_lt_iff μ ht0 ht1).mpr hlt).le

/-- On the central region `|y| ≤ 2 * √m`, Berry–Esseen directly bounds both lower and upper
quantiles of `kmtSumLaw ν m` at `cdf (gaussianReal 0 m) y` by `2000 * B`. -/
lemma kmt_quantile_center_dev_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0) (hvar : ∫ x, x ^ 2 ∂ν = 1) (p : KmtTiltParams ν)
    {m : ℕ} (hm : 1 ≤ m)
    (hm_big : 2000 * (27 * (2 : ℝ) ^ (3 / 2 : ℝ) * p.ρ₃) ≤ Real.sqrt (m : ℝ))
    {y : ℝ} (hy : |y| ≤ 2 * Real.sqrt (m : ℝ)) :
    let δ₀ := 2000 * (27 * (2 : ℝ) ^ (3 / 2 : ℝ) * p.ρ₃)
    y - δ₀ ≤ (kmtSumLaw ν m).quantile (cdf (gaussianReal 0 (m : ℝ≥0)) y) ∧
    (kmtSumLaw ν m).upperQuantile (cdf (gaussianReal 0 (m : ℝ≥0)) y) ≤ y + δ₀ := by
  intro δ₀
  set B : ℝ := 27 * (2 : ℝ) ^ (3 / 2 : ℝ) * p.ρ₃
  have hB_pos : 0 < B := by
    have hρ := p.ρ₃_pos
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    dsimp only [B]; positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ≥0) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hcdf_g : cdf (gaussianReal 0 (m : ℝ≥0)) y =
      cdf (gaussianReal 0 1) (y / Real.sqrt (m : ℝ)) := by
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hm_ne y]
    simp
  have ht0 : 0 < cdf (gaussianReal 0 (m : ℝ≥0)) y :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 hm_ne y
  have ht1 : cdf (gaussianReal 0 (m : ℝ≥0)) y < 1 :=
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 hm_ne y
  have hgauss_inc : ∀ a b : ℝ, a ≤ b → -3 ≤ a → b ≤ 3 →
      (b - a) / 1000 ≤ cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a := fun a b hab ha hb ↦ by
    have hderiv : ∀ s ∈ Icc a b,
        HasDerivAt (fun t ↦ cdf (gaussianReal 0 1) t - t / 1000)
          (gaussianPDFReal 0 1 s - 1 / 1000) s := fun s _ ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero s).sub
        ((hasDerivAt_id s).div_const 1000)
    have hmono : MonotoneOn (fun t ↦ cdf (gaussianReal 0 1) t - t / 1000) (Icc a b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
        (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        fun s hs ↦ ?_
      rw [(hderiv s (interior_subset hs)).deriv]
      have hs3 : |s| ≤ 3 := abs_le.mpr ⟨by linarith [(interior_subset hs).1],
        by linarith [(interior_subset hs).2]⟩
      linarith [inv_thousand_le_gaussianPDFReal_of_abs_le_three hs3]
    have := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    linarith
  have hy_div : |y / Real.sqrt (m : ℝ)| ≤ 2 := by
    rw [abs_div, abs_of_pos hsm_pos, div_le_iff₀ hsm_pos]; exact hy
  have hδ_div : δ₀ / Real.sqrt (m : ℝ) ≤ 1 := (div_le_one hsm_pos).mpr hm_big
  have hB_sm : 0 < B / Real.sqrt (m : ℝ) := div_pos hB_pos hsm_pos
  refine quantile_sandwich_of_cdf_lt ht0 ht1 ?_ ?_
  · have hbe := (abs_le.mp (kmtSumLaw_berry_esseen_le hmean hvar p hm (y - δ₀))).2
    have hinc := hgauss_inc ((y - δ₀) / Real.sqrt (m : ℝ)) (y / Real.sqrt (m : ℝ))
      (div_le_div_of_nonneg_right (by dsimp only [δ₀]; linarith) hsm_pos.le)
      (by rw [sub_div]; linarith [(abs_le.mp hy_div).1])
      (by linarith [(abs_le.mp hy_div).2])
    have hgap : (y / Real.sqrt (m : ℝ) - (y - δ₀) / Real.sqrt (m : ℝ)) / 1000 =
        2 * (B / Real.sqrt (m : ℝ)) := by
      dsimp only [δ₀, B]; field_simp [hsm_pos.ne']; ring
    rw [hcdf_g]
    dsimp only [B] at hgap hB_sm
    linarith
  · have hbe := (abs_le.mp (kmtSumLaw_berry_esseen_le hmean hvar p hm (y + δ₀))).1
    have hinc := hgauss_inc (y / Real.sqrt (m : ℝ)) ((y + δ₀) / Real.sqrt (m : ℝ))
      (div_le_div_of_nonneg_right (by dsimp only [δ₀]; linarith) hsm_pos.le)
      (by linarith [(abs_le.mp hy_div).1])
      (by rw [add_div]; linarith [(abs_le.mp hy_div).2])
    have hgap : ((y + δ₀) / Real.sqrt (m : ℝ) - y / Real.sqrt (m : ℝ)) / 1000 =
        2 * (B / Real.sqrt (m : ℝ)) := by
      dsimp only [δ₀, B]; field_simp [hsm_pos.ne']; ring
    rw [hcdf_g]
    dsimp only [B] at hgap hB_sm
    linarith

/-- On the right moderate-deviation window `0 ≤ y ≤ c₁ * m`, both lower and upper quantiles of
`kmtSumLaw ν m` at `cdf (gaussianReal 0 m) y` stay within `D * (1 + y ^ 2 / m)` of `y`. -/
lemma kmt_quantile_right_dev_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0) (hvar : ∫ x, x ^ 2 ∂ν = 1) (p : KmtTiltParams ν) :
    ∃ (c₁ D : ℝ) (m₁ : ℕ), 0 < c₁ ∧ 1 ≤ D ∧ 1 ≤ m₁ ∧
      ∀ {m : ℕ}, m₁ ≤ m → ∀ {y : ℝ}, 0 ≤ y → y ≤ c₁ * (m : ℝ) →
        y - D * (1 + y ^ 2 / (m : ℝ)) ≤
          (kmtSumLaw ν m).quantile (cdf (gaussianReal 0 (m : ℝ≥0)) y) ∧
        (kmtSumLaw ν m).upperQuantile (cdf (gaussianReal 0 (m : ℝ≥0)) y) ≤
          y + D * (1 + y ^ 2 / (m : ℝ)) := by
  obtain ⟨c₂, C₆, m₀, hc₂_pos, hC₆_pos, hm₀_ge1, hrel⟩ := cramer_rel_tail_bounds hmean p
  let B : ℝ := 27 * (2 : ℝ) ^ (3 / 2 : ℝ) * p.ρ₃
  have hB_pos : 0 < B := by
    have hρ := p.ρ₃_pos
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    dsimp only [B]; positivity
  let δ₀ : ℝ := 2000 * B
  let D : ℝ := max 1 (max δ₀ (16 * C₆))
  have hD_ge1 : 1 ≤ D := le_max_left _ _
  have hD_pos : 0 < D := by linarith
  have hD_ge_δ₀ : δ₀ ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hD_ge_C₆ : 16 * C₆ ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  let c₁ : ℝ := min (c₂ / 2) (1 / (4 * D))
  have hc₁_pos : 0 < c₁ := lt_min (half_pos hc₂_pos) (by positivity)
  let m₁ : ℕ := max m₀ (Nat.ceil (D ^ (2 : ℕ)))
  have hm₁_ge1 : 1 ≤ m₁ := hm₀_ge1.trans (le_max_left _ _)
  have hm₁_D : D ≤ Real.sqrt (m₁ : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : (Nat.ceil (D ^ (2 : ℕ)) : ℝ) ≤ (m₁ : ℝ) :=
      Nat.cast_le.mpr (le_max_right m₀ (Nat.ceil (D ^ (2 : ℕ))))
    exact (Nat.le_ceil (D ^ (2 : ℕ))).trans h1
  refine ⟨c₁, D, m₁, hc₁_pos, hD_ge1, hm₁_ge1, fun {m} hm {y} hy0 hy1 ↦ ?_⟩
  have hm_ge_m₀ : m₀ ≤ m := (le_max_left _ _).trans hm
  have hm1 : 1 ≤ m := hm₁_ge1.trans hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ≥0) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hD_le_sm : D ≤ Real.sqrt (m : ℝ) :=
    hm₁_D.trans (Real.sqrt_le_sqrt (Nat.cast_le.mpr hm))
  by_cases hy_ctr : y ≤ 2 * Real.sqrt (m : ℝ)
  · have hctr := kmt_quantile_center_dev_le hmean hvar p hm1 (hD_ge_δ₀.trans hD_le_sm)
      (by rwa [abs_of_nonneg hy0])
    dsimp only at hctr
    have hδ_le : δ₀ ≤ D * (1 + y ^ 2 / (m : ℝ)) := by
      have : 0 ≤ y ^ 2 / (m : ℝ) := by positivity
      calc δ₀ ≤ D := hD_ge_δ₀
        _ ≤ D * (1 + y ^ 2 / (m : ℝ)) := by nlinarith
    exact ⟨by linarith [hctr.1], by linarith [hctr.2]⟩
  · have hy_ctr : 2 * Real.sqrt (m : ℝ) < y := lt_of_not_ge hy_ctr
    have hy_pos : 0 < y := by linarith
    set δ : ℝ := D * (1 + y ^ 2 / (m : ℝ))
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    have hδ_le_34 : δ ≤ (3 / 4) * y := by
      have h1 : D ≤ y / 2 := by linarith
      have h2 : D * (y ^ 2 / (m : ℝ)) ≤ y / 4 := by
        have hc₁D : c₁ ≤ 1 / (4 * D) := min_le_right _ _
        have hym : y / (m : ℝ) ≤ 1 / (4 * D) :=
          ((div_le_iff₀ hm_pos).mpr hy1).trans hc₁D
        calc D * (y ^ 2 / (m : ℝ)) = y * (D * (y / (m : ℝ))) := by ring
          _ ≤ y * (D * (1 / (4 * D))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hym hD_pos.le) hy0
          _ = y / 4 := by field_simp [hD_pos.ne']
      calc δ = D + D * (y ^ 2 / (m : ℝ)) := by dsimp only [δ]; ring
        _ ≤ y / 2 + y / 4 := add_le_add h1 h2
        _ = (3 / 4) * y := by ring
    have hxm_lo : 0 < y - δ := by linarith
    have hxm_hi : y + δ ≤ c₂ * (m : ℝ) := by
      have hc₁c₂ : c₁ ≤ c₂ / 2 := min_le_left _ _
      calc y + δ ≤ 2 * y := by linarith
        _ ≤ 2 * (c₁ * (m : ℝ)) := by linarith
        _ ≤ 2 * ((c₂ / 2) * (m : ℝ)) := by
            have : c₁ * (m : ℝ) ≤ (c₂ / 2) * (m : ℝ) :=
              mul_le_mul_of_nonneg_right hc₁c₂ hm_pos.le
            linarith
        _ = c₂ * (m : ℝ) := by ring
    have hcdf_g : cdf (gaussianReal 0 (m : ℝ≥0)) y = 1 - gaussianQ (y / Real.sqrt (m : ℝ)) := by
      rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hm_ne y]
      simp only [sub_zero, NNReal.coe_natCast]
      linarith [gaussianQ_eq_one_sub_cdf (y / Real.sqrt (m : ℝ))]
    have hcdf_sum (z : ℝ) : cdf (kmtSumLaw ν m) z = 1 - (kmtSumLaw ν m).real (Ioi z) := by
      rw [cdf_eq_real]
      have hcompl : (Iic z)ᶜ = Ioi z := compl_Iic
      rw [← hcompl, probReal_compl_eq_one_sub measurableSet_Iic]
      ring
    have ht0 : 0 < cdf (gaussianReal 0 (m : ℝ≥0)) y :=
      TauCeti.Probability.cdf_gaussianReal_pos 0 hm_ne y
    have ht1 : cdf (gaussianReal 0 (m : ℝ≥0)) y < 1 :=
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 hm_ne y
    have h1sm : 1 / Real.sqrt (m : ℝ) ≤ y / (m : ℝ) := by
      rw [div_le_div_iff₀ hsm_pos hm_pos]
      have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      nlinarith
    have hQ_pos : 0 < gaussianQ (y / Real.sqrt (m : ℝ)) := gaussianQ_pos _
    refine quantile_sandwich_of_cdf_lt ht0 ht1 ?_ ?_
    · -- Lower bound: cdf (kmtSumLaw ν m) (y - δ) < cdf (gaussianReal 0 m) y
      -- Equivalent to: gaussianQ (y / √m) < (kmtSumLaw ν m).real (Ioi (y - δ))
      rw [hcdf_sum, hcdf_g]
      have hlo := (hrel hm_ge_m₀ hxm_lo (by linarith)).1
      have hrat := gaussianQ_le_exp_mul_gaussianQ (v := (y - δ) / Real.sqrt (m : ℝ))
        (w := y / Real.sqrt (m : ℝ)) (div_le_div_of_nonneg_right (by linarith) hsm_pos.le)
      have hexp_drop : (y / Real.sqrt (m : ℝ) - (y - δ) / Real.sqrt (m : ℝ)) *
          (y / Real.sqrt (m : ℝ) + (y - δ) / Real.sqrt (m : ℝ)) / 2 =
          δ * (2 * y - δ) / (2 * (m : ℝ)) := by
        have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
        field_simp [hsm_pos.ne']
        rw [hsq]; ring
      have hgain_gt :
          C₆ * (1 / Real.sqrt (m : ℝ) + (y - δ) / (m : ℝ) + (y - δ) ^ 3 / (m : ℝ) ^ 2) <
            δ * (2 * y - δ) / (2 * (m : ℝ)) := by
        have h3 : (y - δ) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hxm_lo.le (by linarith) 3
        have herr : 1 / Real.sqrt (m : ℝ) + (y - δ) / (m : ℝ) + (y - δ) ^ 3 / (m : ℝ) ^ 2 ≤
            2 * (y / (m : ℝ) + y ^ 3 / (m : ℝ) ^ 2) := by
          have ha : (y - δ) / (m : ℝ) ≤ y / (m : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hm_pos.le
          have hb : (y - δ) ^ 3 / (m : ℝ) ^ 2 ≤ y ^ 3 / (m : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right h3 (by positivity)
          have hc : 0 ≤ y ^ 3 / (m : ℝ) ^ 2 := by positivity
          linarith
        have hdrop_ge : (D / 2) * (y / (m : ℝ) + y ^ 3 / (m : ℝ) ^ 2) ≤
            δ * (2 * y - δ) / (2 * (m : ℝ)) := by
          have h2y : y ≤ 2 * y - δ := by linarith
          calc (D / 2) * (y / (m : ℝ) + y ^ 3 / (m : ℝ) ^ 2)
              = δ * y / (2 * (m : ℝ)) := by dsimp only [δ]; field_simp [hm_pos.ne']
            _ ≤ δ * (2 * y - δ) / (2 * (m : ℝ)) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2y hδ_pos.le) (by positivity)
        have hy_sum_pos : 0 < y / (m : ℝ) + y ^ 3 / (m : ℝ) ^ 2 := by positivity
        have h1 : C₆ * (1 / Real.sqrt (m : ℝ) + (y - δ) / (m : ℝ) +
            (y - δ) ^ 3 / (m : ℝ) ^ 2) ≤ (2 * C₆) * (y / (m : ℝ) + y ^ 3 / (m : ℝ) ^ 2) := by
          calc C₆ * _ ≤ C₆ * (2 * (y / (m : ℝ) + y ^ 3 / (m : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_left herr hC₆_pos.le
            _ = (2 * C₆) * (y / (m : ℝ) + y ^ 3 / (m : ℝ) ^ 2) := by ring
        have h2 : (2 * C₆) * (y / (m : ℝ) + y ^ 3 / (m : ℝ) ^ 2) <
            (D / 2) * (y / (m : ℝ) + y ^ 3 / (m : ℝ) ^ 2) :=
          mul_lt_mul_of_pos_right (by linarith) hy_sum_pos
        linarith
      have hQ_lt : gaussianQ (y / Real.sqrt (m : ℝ)) <
          Real.exp (-C₆ * (1 / Real.sqrt (m : ℝ) + (y - δ) / (m : ℝ) +
            (y - δ) ^ 3 / (m : ℝ) ^ 2)) * gaussianQ ((y - δ) / Real.sqrt (m : ℝ)) := by
        have hexp_lt : Real.exp (-(δ * (2 * y - δ) / (2 * (m : ℝ)))) <
            Real.exp (-C₆ * (1 / Real.sqrt (m : ℝ) + (y - δ) / (m : ℝ) +
              (y - δ) ^ 3 / (m : ℝ) ^ 2)) := by
          refine Real.exp_lt_exp.mpr ?_
          linarith
        have hneg_eq : -(y / Real.sqrt (m : ℝ) - (y - δ) / Real.sqrt (m : ℝ)) *
            (y / Real.sqrt (m : ℝ) + (y - δ) / Real.sqrt (m : ℝ)) / 2 =
            -(δ * (2 * y - δ) / (2 * (m : ℝ))) := by
          rw [← hexp_drop]; ring
        rw [hneg_eq] at hrat
        exact hrat.trans_lt (mul_lt_mul_of_pos_right hexp_lt (gaussianQ_pos _))
      linarith
    · -- Upper bound: cdf (gaussianReal 0 m) y < cdf (kmtSumLaw ν m) (y + δ)
      -- Equivalent to: (kmtSumLaw ν m).real (Ioi (y + δ)) < gaussianQ (y / √m)
      rw [hcdf_sum, hcdf_g]
      have hhi := (hrel hm_ge_m₀ (by linarith) hxm_hi).2
      have hrat := gaussianQ_le_exp_mul_gaussianQ (v := y / Real.sqrt (m : ℝ))
        (w := (y + δ) / Real.sqrt (m : ℝ)) (div_le_div_of_nonneg_right (by linarith) hsm_pos.le)
      have hexp_drop : ((y + δ) / Real.sqrt (m : ℝ) - y / Real.sqrt (m : ℝ)) *
          ((y + δ) / Real.sqrt (m : ℝ) + y / Real.sqrt (m : ℝ)) / 2 =
          δ * (2 * y + δ) / (2 * (m : ℝ)) := by
        have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
        field_simp [hsm_pos.ne']
        rw [hsq]; ring
      have hgain_gt :
          C₆ * (1 / Real.sqrt (m : ℝ) + (y + δ) / (m : ℝ) + (y + δ) ^ 3 / (m : ℝ) ^ 2) <
            δ * (2 * y + δ) / (2 * (m : ℝ)) := by
        have h3 : (y + δ) ^ 3 ≤ 8 * y ^ 3 := by
          have : (y + δ) ^ 3 ≤ (2 * y) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
          linarith
        have herr : 1 / Real.sqrt (m : ℝ) + (y + δ) / (m : ℝ) + (y + δ) ^ 3 / (m : ℝ) ^ 2 ≤
            8 * (y / (m : ℝ) + y ^ 3 / (m : ℝ) ^ 2) := by
          have ha : (y + δ) / (m : ℝ) ≤ 2 * (y / (m : ℝ)) := by
            have : (y + δ) / (m : ℝ) ≤ (2 * y) / (m : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hm_pos.le
            linarith [mul_div_assoc (2 : ℝ) y (m : ℝ)]
          have hb : (y + δ) ^ 3 / (m : ℝ) ^ 2 ≤ 8 * (y ^ 3 / (m : ℝ) ^ 2) := by
            have : (y + δ) ^ 3 / (m : ℝ) ^ 2 ≤ (8 * y ^ 3) / (m : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right h3 (by positivity)
            linarith [mul_div_assoc (8 : ℝ) (y ^ 3) ((m : ℝ) ^ 2)]
          have hc : 0 ≤ y / (m : ℝ) := by positivity
          linarith
        have hdrop_ge : D * (y / (m : ℝ) + y ^ 3 / (m : ℝ) ^ 2) ≤
            δ * (2 * y + δ) / (2 * (m : ℝ)) := by
          have h2y : 2 * y ≤ 2 * y + δ := by linarith
          calc D * (y / (m : ℝ) + y ^ 3 / (m : ℝ) ^ 2)
              = δ * (2 * y) / (2 * (m : ℝ)) := by dsimp only [δ]; field_simp [hm_pos.ne']
            _ ≤ δ * (2 * y + δ) / (2 * (m : ℝ)) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2y hδ_pos.le) (by positivity)
        have hy_sum_pos : 0 < y / (m : ℝ) + y ^ 3 / (m : ℝ) ^ 2 := by positivity
        have h1 : C₆ * (1 / Real.sqrt (m : ℝ) + (y + δ) / (m : ℝ) +
            (y + δ) ^ 3 / (m : ℝ) ^ 2) ≤ (8 * C₆) * (y / (m : ℝ) + y ^ 3 / (m : ℝ) ^ 2) := by
          calc C₆ * _ ≤ C₆ * (8 * (y / (m : ℝ) + y ^ 3 / (m : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_left herr hC₆_pos.le
            _ = (8 * C₆) * (y / (m : ℝ) + y ^ 3 / (m : ℝ) ^ 2) := by ring
        have h2 : (8 * C₆) * (y / (m : ℝ) + y ^ 3 / (m : ℝ) ^ 2) <
            D * (y / (m : ℝ) + y ^ 3 / (m : ℝ) ^ 2) :=
          mul_lt_mul_of_pos_right (by linarith) hy_sum_pos
        linarith
      have hneg_eq : -((y + δ) / Real.sqrt (m : ℝ) - y / Real.sqrt (m : ℝ)) *
          ((y + δ) / Real.sqrt (m : ℝ) + y / Real.sqrt (m : ℝ)) / 2 =
          -(δ * (2 * y + δ) / (2 * (m : ℝ))) := by
        rw [← hexp_drop]; ring
      rw [hneg_eq] at hrat
      have hprod_lt :
          Real.exp (C₆ * (1 / Real.sqrt (m : ℝ) + (y + δ) / (m : ℝ) +
            (y + δ) ^ 3 / (m : ℝ) ^ 2)) *
            Real.exp (-(δ * (2 * y + δ) / (2 * (m : ℝ)))) < 1 := by
        rw [← Real.exp_add, Real.exp_lt_one_iff]
        linarith
      have htail_lt : (kmtSumLaw ν m).real (Ioi (y + δ)) < gaussianQ (y / Real.sqrt (m : ℝ)) := by
        calc (kmtSumLaw ν m).real (Ioi (y + δ))
            ≤ Real.exp (C₆ * (1 / Real.sqrt (m : ℝ) + (y + δ) / (m : ℝ) +
                (y + δ) ^ 3 / (m : ℝ) ^ 2)) * gaussianQ ((y + δ) / Real.sqrt (m : ℝ)) := hhi
          _ ≤ Real.exp (C₆ * (1 / Real.sqrt (m : ℝ) + (y + δ) / (m : ℝ) +
                (y + δ) ^ 3 / (m : ℝ) ^ 2)) *
                (Real.exp (-(δ * (2 * y + δ) / (2 * (m : ℝ)))) *
                  gaussianQ (y / Real.sqrt (m : ℝ))) :=
              mul_le_mul_of_nonneg_left hrat (Real.exp_pos _).le
          _ = (Real.exp (C₆ * (1 / Real.sqrt (m : ℝ) + (y + δ) / (m : ℝ) +
                (y + δ) ^ 3 / (m : ℝ) ^ 2)) *
                Real.exp (-(δ * (2 * y + δ) / (2 * (m : ℝ))))) *
                gaussianQ (y / Real.sqrt (m : ℝ)) := by ring
          _ < 1 * gaussianQ (y / Real.sqrt (m : ℝ)) :=
              mul_lt_mul_of_pos_right hprod_lt hQ_pos
          _ = gaussianQ (y / Real.sqrt (m : ℝ)) := one_mul _
      linarith

/-- CDF of the reflected law `μ.map (-·)` in terms of `μ.real (Iio (-z))`. -/
lemma cdf_map_neg_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (z : ℝ) :
    cdf (μ.map (fun x : ℝ ↦ -x)) z = 1 - μ.real (Iio (-z)) := by
  have hmeas : Measurable (fun x : ℝ ↦ -x) := measurable_neg
  have _ : IsProbabilityMeasure (μ.map (fun x : ℝ ↦ -x)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  rw [cdf_eq_real, Measure.real, Measure.map_apply hmeas measurableSet_Iic]
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iic z = Ici (-z) := by
    ext x; simp only [mem_preimage, mem_Iic, mem_Ici, neg_le]
  rw [hpre]
  have hcompl : (Iio (-z))ᶜ = Ici (-z) := compl_Iio
  rw [← hcompl, ← Measure.real, probReal_compl_eq_one_sub measurableSet_Iio]

/-- Reflection inequality for lower quantiles:
`- (μ.map (-·)).upperQuantile (1 - t) ≤ μ.quantile t` for `t ∈ (0, 1)`. -/
lemma neg_upperQuantile_map_neg_le_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    -(μ.map (fun x : ℝ ↦ -x)).upperQuantile (1 - t) ≤ μ.quantile t := by
  have _ : IsProbabilityMeasure (μ.map (fun x : ℝ ↦ -x)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  by_contra hlt
  have hlt' : μ.quantile t < -(μ.map (fun x : ℝ ↦ -x)).upperQuantile (1 - t) :=
    lt_of_not_ge hlt
  set u : ℝ := (μ.map (fun x : ℝ ↦ -x)).upperQuantile (1 - t)
  set x : ℝ := (μ.quantile t + (-u)) / 2
  have hx_gt : μ.quantile t < x := by dsimp only [x]; linarith
  have hx_lt : x < -u := by dsimp only [x]; linarith
  set z : ℝ := (u + (-x)) / 2
  have hz_gt : u < z := by dsimp only [z]; linarith
  have hz_lt : z < -x := by dsimp only [z]; linarith
  have hcdf_neg : 1 - t < cdf (μ.map (fun w : ℝ ↦ -w)) z :=
    Measure.lt_cdf_of_upperQuantile_lt (μ.map (fun w : ℝ ↦ -w)) (by linarith) hz_gt
  rw [cdf_map_neg_eq] at hcdf_neg
  have hIio : μ.real (Iio (-z)) < t := by linarith
  have hIic : cdf μ x ≤ μ.real (Iio (-z)) := by
    rw [cdf_eq_real]
    exact measureReal_mono (fun w hw ↦ lt_of_le_of_lt hw (by linarith))
  have hx_lt_q : x < μ.quantile t :=
    (Measure.lt_quantile_iff μ ht0 ht1).mpr (hIic.trans_lt hIio)
  linarith

/-- Reflection inequality for upper quantiles:
`μ.upperQuantile t ≤ - (μ.map (-·)).quantile (1 - t)` for `t ∈ (0, 1)`. -/
lemma upperQuantile_le_neg_quantile_map_neg (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    μ.upperQuantile t ≤ -(μ.map (fun x : ℝ ↦ -x)).quantile (1 - t) := by
  have _ : IsProbabilityMeasure (μ.map (fun x : ℝ ↦ -x)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  by_contra hlt
  have hlt' : -(μ.map (fun x : ℝ ↦ -x)).quantile (1 - t) < μ.upperQuantile t :=
    lt_of_not_ge hlt
  set q : ℝ := (μ.map (fun x : ℝ ↦ -x)).quantile (1 - t)
  set x : ℝ := (-q + μ.upperQuantile t) / 2
  have hx_gt : -q < x := by dsimp only [x]; linarith
  have hx_lt : x < μ.upperQuantile t := by dsimp only [x]; linarith
  have hcdf_neg : cdf (μ.map (fun w : ℝ ↦ -w)) (-x) < 1 - t :=
    (Measure.lt_quantile_iff (μ.map (fun w : ℝ ↦ -w)) (by linarith) (by linarith)).mp
      (by linarith)
  rw [cdf_map_neg_eq, neg_neg] at hcdf_neg
  have ht_lt : t < cdf μ x := by
    rw [cdf_eq_real]
    have hmono : μ.real (Iio x) ≤ μ.real (Iic x) := measureReal_mono Iio_subset_Iic_self
    linarith
  have hle : μ.upperQuantile t ≤ x := Measure.upperQuantile_le_of_lt_cdf μ ht0 ht_lt
  linarith

/-- Reflecting `kmtSumLaw ν m` equals `kmtSumLaw (ν.map (-·)) m`. -/
lemma kmtSumLaw_map_neg (ν : Measure ℝ) [IsProbabilityMeasure ν] (m : ℕ) :
    (kmtSumLaw ν m).map (fun x : ℝ ↦ -x) = kmtSumLaw (ν.map (fun x : ℝ ↦ -x)) m := by
  have _ : IsProbabilityMeasure (ν.map (fun x : ℝ ↦ -x)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have hsum_meas : Measurable (fun z : Fin m → ℝ ↦ ∑ i : Fin m, z i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hneg_pi : Measure.pi (fun _ : Fin m ↦ ν.map (fun x : ℝ ↦ -x)) =
      (Measure.pi (fun _ : Fin m ↦ ν)).map (fun z : Fin m → ℝ ↦ fun i ↦ -z i) := by
    symm
    exact Measure.pi_map_pi fun _ ↦ measurable_neg.aemeasurable
  have hneg_vec : Measurable (fun z : Fin m → ℝ ↦ fun i : Fin m ↦ -z i) :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply i).neg
  rw [kmtSumLaw_def, kmtSumLaw_def, hneg_pi,
    Measure.map_map measurable_neg hsum_meas,
    Measure.map_map hsum_meas hneg_vec]
  congr 1
  ext z
  simp [Finset.sum_neg_distrib]

/-- Symmetry of the centered Gaussian CDF:
`cdf (gaussianReal 0 v) (-y) = 1 - cdf (gaussianReal 0 v) y`. -/
lemma cdf_gaussianReal_zero_neg {v : ℝ≥0} (hv : v ≠ 0) (y : ℝ) :
    cdf (gaussianReal 0 v) (-y) = 1 - cdf (gaussianReal 0 v) y := by
  rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv (-y),
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv y]
  simp only [sub_zero, neg_div]
  exact TauCeti.Probability.cdf_gaussianReal_zero_one_neg (y / Real.sqrt (v : ℝ))

/-- Two-sided moderate-deviation quantile bound: on `|y| ≤ c₁ * m`, both lower and upper quantiles
of `kmtSumLaw ν m` at `cdf (gaussianReal 0 m) y` stay within `D * (1 + y ^ 2 / m)` of `y`. -/
theorem kmt_quantile_dev_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0) (hvar : ∫ x, x ^ 2 ∂ν = 1)
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hexp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν) :
    ∃ (c₁ D : ℝ) (m₁ : ℕ), 0 < c₁ ∧ 1 ≤ D ∧ 1 ≤ m₁ ∧
      ∀ {m : ℕ}, m₁ ≤ m → ∀ {y : ℝ}, |y| ≤ c₁ * (m : ℝ) →
        y - D * (1 + y ^ 2 / (m : ℝ)) ≤
          (kmtSumLaw ν m).quantile (cdf (gaussianReal 0 (m : ℝ≥0)) y) ∧
        (kmtSumLaw ν m).upperQuantile (cdf (gaussianReal 0 (m : ℝ≥0)) y) ≤
          y + D * (1 + y ^ 2 / (m : ℝ)) := by
  obtain ⟨p⟩ := exists_kmtTiltParams hmean hvar ht₀ hexp
  obtain ⟨cR, DR, mR, hcR, hDR, hmR, hR⟩ := kmt_quantile_right_dev_le hmean hvar p
  let ν' : Measure ℝ := ν.map (fun x : ℝ ↦ -x)
  have _ : IsProbabilityMeasure ν' :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have hmean' : ∫ x, x ∂ν' = 0 := by
    dsimp only [ν']
    rw [integral_map (by fun_prop) (by fun_prop), integral_neg, hmean, neg_zero]
  have hvar' : ∫ x, x ^ 2 ∂ν' = 1 := by
    dsimp only [ν']
    rw [integral_map (by fun_prop) (by fun_prop)]
    simpa [neg_sq] using hvar
  have hexp' : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν' := by
    dsimp only [ν']
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def, abs_neg] using hexp
  obtain ⟨p'⟩ := exists_kmtTiltParams hmean' hvar' ht₀ hexp'
  obtain ⟨cL, DL, mL, hcL, hDL, hmL, hL⟩ := kmt_quantile_right_dev_le hmean' hvar' p'
  refine ⟨min cR cL, max DR DL, max mR mL, lt_min hcR hcL, hDR.trans (le_max_left _ _),
    hmR.trans (le_max_left _ _), fun {m} hm {y} hy ↦ ?_⟩
  have hm_ge_R : mR ≤ m := (le_max_left _ _).trans hm
  have hm_ge_L : mL ≤ m := (le_max_right _ _).trans hm
  have hm1 : 1 ≤ m := hmR.trans hm_ge_R
  have hm_ne : (m : ℝ≥0) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy2_nonneg : 0 ≤ 1 + y ^ 2 / (m : ℝ) := by positivity
  rcases le_or_gt 0 y with hy0 | hy0
  · have hyR : y ≤ cR * (m : ℝ) := by
      calc y = |y| := (abs_of_nonneg hy0).symm
        _ ≤ min cR cL * (m : ℝ) := hy
        _ ≤ cR * (m : ℝ) := mul_le_mul_of_nonneg_right (min_le_left _ _) hm_pos.le
    have hbd := hR hm_ge_R hy0 hyR
    have hD_le : DR * (1 + y ^ 2 / (m : ℝ)) ≤ max DR DL * (1 + y ^ 2 / (m : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hy2_nonneg
    exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩
  · have hny0 : 0 ≤ -y := by linarith
    have hnyL : -y ≤ cL * (m : ℝ) := by
      calc -y = |y| := (abs_of_neg hy0).symm
        _ ≤ min cR cL * (m : ℝ) := hy
        _ ≤ cL * (m : ℝ) := mul_le_mul_of_nonneg_right (min_le_right _ _) hm_pos.le
    have hbd := hL hm_ge_L hny0 hnyL
    have ht0 : 0 < cdf (gaussianReal 0 (m : ℝ≥0)) y :=
      TauCeti.Probability.cdf_gaussianReal_pos 0 hm_ne y
    have ht1 : cdf (gaussianReal 0 (m : ℝ≥0)) y < 1 :=
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 hm_ne y
    have hcdf_neg : cdf (gaussianReal 0 (m : ℝ≥0)) (-y) =
        1 - cdf (gaussianReal 0 (m : ℝ≥0)) y := cdf_gaussianReal_zero_neg hm_ne y
    have hmap : (kmtSumLaw ν m).map (fun x : ℝ ↦ -x) = kmtSumLaw ν' m :=
      kmtSumLaw_map_neg ν m
    have hlo_ref := neg_upperQuantile_map_neg_le_quantile (kmtSumLaw ν m) ht0 ht1
    have hhi_ref := upperQuantile_le_neg_quantile_map_neg (kmtSumLaw ν m) ht0 ht1
    rw [hmap, ← hcdf_neg] at hlo_ref hhi_ref
    have hD_le : DL * (1 + (-y) ^ 2 / (m : ℝ)) ≤ max DR DL * (1 + y ^ 2 / (m : ℝ)) := by
      rw [neg_sq]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hy2_nonneg
    exact ⟨by linarith [hlo_ref, hbd.2], by linarith [hhi_ref, hbd.1]⟩

end QuantileDeviation

section UniformExpMoment

/-- Inverse transform sampling for `upperQuantile` on `(0, 1)`. -/
lemma map_upperQuantile_volume_Ioo (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (volume.restrict (Ioo (0 : ℝ) 1)).map μ.upperQuantile = μ := by
  have huniform : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have _ : IsProbabilityMeasure ((volume.restrict (Ioo (0 : ℝ) 1)).map μ.upperQuantile) :=
    (Measure.isProbabilityMeasure_map_iff (Measure.measurable_upperQuantile μ).aemeasurable).mpr
      huniform
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [Measure.map_apply (Measure.measurable_upperQuantile μ) measurableSet_Iic,
    Measure.restrict_apply (Measure.measurable_upperQuantile μ measurableSet_Iic),
    ← ofReal_cdf μ x]
  have hlo : Ioo (0 : ℝ) (cdf μ x) ⊆ μ.upperQuantile ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 := by
    intro t ⟨ht0, htc⟩
    have ht1 : t < 1 := lt_of_lt_of_le htc (cdf_le_one μ x)
    exact ⟨Measure.upperQuantile_le_of_lt_cdf μ ht0 htc, ht0, ht1⟩
  have hhi : μ.upperQuantile ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 ⊆ Ioc (0 : ℝ) (cdf μ x) := by
    intro t ⟨hu, ht0, ht1⟩
    have hq : μ.quantile t ≤ x := (Measure.quantile_le_upperQuantile μ ht0 ht1).trans hu
    exact ⟨ht0, (Measure.quantile_le_iff μ ht0 ht1).mp hq⟩
  have hle1 : ENNReal.ofReal (cdf μ x) ≤ volume (μ.upperQuantile ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1) := by
    simpa [Real.volume_Ioo, sub_zero] using measure_mono (μ := volume) hlo
  have hle2 : volume (μ.upperQuantile ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1) ≤ ENNReal.ofReal (cdf μ x) := by
    simpa [Real.volume_Ioc, sub_zero] using measure_mono (μ := volume) hhi
  exact le_antisymm hle2 hle1

/-- Pushing `gaussianReal 0 v` (`v ≠ 0`) through `μ.quantile ∘ cdf (gaussianReal 0 v)`
yields `μ`. -/
lemma map_quantile_cdf_gaussianReal (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal 0 v).map (fun y ↦ μ.quantile (cdf (gaussianReal 0 v) y)) = μ := by
  have _ : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  have hcdf_meas : Measurable (cdf (gaussianReal 0 v)) := (cdf (gaussianReal 0 v)).mono.measurable
  change (gaussianReal 0 v).map (μ.quantile ∘ cdf (gaussianReal 0 v)) = μ
  rw [← Measure.map_map (Measure.measurable_quantile μ) hcdf_meas,
    Measure.cdf_map_eq_volume_restrict (gaussianReal 0 v),
    ← MeasureTheory.restrict_Ioo_eq_restrict_Icc,
    Measure.map_quantile_volume_Ioo μ]

/-- Pushing `gaussianReal 0 v` (`v ≠ 0`) through `μ.upperQuantile ∘ cdf (gaussianReal 0 v)` yields
`μ`. -/
lemma map_upperQuantile_cdf_gaussianReal (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal 0 v).map (fun y ↦ μ.upperQuantile (cdf (gaussianReal 0 v) y)) = μ := by
  have _ : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  have hcdf_meas : Measurable (cdf (gaussianReal 0 v)) := (cdf (gaussianReal 0 v)).mono.measurable
  change (gaussianReal 0 v).map (μ.upperQuantile ∘ cdf (gaussianReal 0 v)) = μ
  rw [← Measure.map_map (Measure.measurable_upperQuantile μ) hcdf_meas,
    Measure.cdf_map_eq_volume_restrict (gaussianReal 0 v),
    ← MeasureTheory.restrict_Ioo_eq_restrict_Icc,
    map_upperQuantile_volume_Ioo μ]

/-- Quadratic Gaussian exponential moment:
`∫⁻ y, ENNReal.ofReal (exp (y ^ 2 / (4 * m))) ∂(gaussianReal 0 m) ≤ ENNReal.ofReal 2`. -/
lemma lintegral_exp_sq_div_four_mul_gaussianReal {m : ℕ} (hm : 1 ≤ m) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (y ^ 2 / (4 * (m : ℝ)))) ∂(gaussianReal 0 (m : ℝ≥0)) ≤
      ENNReal.ofReal 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ≥0) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have h2m_ne : (2 * (m : ℝ≥0)) ≠ 0 := mul_ne_zero two_ne_zero hm_ne
  rw [gaussianReal_of_var_ne_zero 0 hm_ne,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 (m : ℝ≥0))
      (by fun_prop)]
  have hpt : ∀ y : ℝ,
      gaussianPDF 0 (m : ℝ≥0) y * ENNReal.ofReal (Real.exp (y ^ 2 / (4 * (m : ℝ)))) =
        ENNReal.ofReal (Real.sqrt 2) * gaussianPDF 0 (2 * (m : ℝ≥0)) y := by
    intro y
    rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
    congr 1
    rw [gaussianPDFReal_def, gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast]
    have hsqrt_eq : Real.sqrt (2 * Real.pi * (2 * (m : ℝ))) =
        Real.sqrt 2 * Real.sqrt (2 * Real.pi * (m : ℝ)) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    rw [hsqrt_eq, mul_inv, mul_assoc, ← Real.exp_add]
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hexp_eq : -(y ^ 2) / (2 * (m : ℝ)) + y ^ 2 / (4 * (m : ℝ)) =
        -(y ^ 2) / (2 * (2 * (m : ℝ))) := by
      field_simp [hm_pos.ne']; ring
    rw [hexp_eq]
    field_simp [hne]
  refine (lintegral_congr fun y ↦ (Pi.mul_apply _ _ y).trans (hpt y)).trans_le ?_
  rw [lintegral_const_mul _ (measurable_gaussianPDF 0 (2 * (m : ℝ≥0)))]
  have hmass : ∫⁻ y, gaussianPDF 0 (2 * (m : ℝ≥0)) y ∂volume = 1 := by
    have h1 := measure_univ (μ := gaussianReal 0 (2 * (m : ℝ≥0)))
    rwa [gaussianReal_of_var_ne_zero 0 h2m_ne, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at h1
  rw [hmass, mul_one]
  refine ENNReal.ofReal_le_ofReal ?_
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

/-- Exponential moment of `|S_m|` under `kmtSumLaw ν m` for small `h ≥ 0`. -/
lemma lintegral_exp_abs_kmtSumLaw_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (p : KmtTiltParams ν) {m : ℕ} {h : ℝ} (hh0 : 0 ≤ h)
    (hh1 : h ≤ p.h₁) (hhC : h ≤ 1 / p.C₃) :
    ∫⁻ s, ENNReal.ofReal (Real.exp (h * |s|)) ∂(kmtSumLaw ν m) ≤
      ENNReal.ofReal (2 * Real.exp ((m : ℝ) * h ^ 2)) := by
  have hpt : ∀ s : ℝ, ENNReal.ofReal (Real.exp (h * |s|)) ≤
      ENNReal.ofReal (Real.exp (h * s)) + ENNReal.ofReal (Real.exp (-h * s)) := by
    intro s
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_or_gt 0 s with hs | hs
    · rw [abs_of_nonneg hs]
      linarith [Real.exp_pos (-h * s)]
    · rw [abs_of_neg hs, mul_neg, ← neg_mul]
      linarith [Real.exp_pos (h * s)]
  have hside : ∀ t : ℝ, |t| = h →
      ∫⁻ s, ENNReal.ofReal (Real.exp (t * s)) ∂(kmtSumLaw ν m) ≤
        ENNReal.ofReal (Real.exp ((m : ℝ) * h ^ 2)) := by
    intro t ht
    have ht_le_h1 : |t| ≤ p.h₁ := ht.le.trans hh1
    have ht_int_ν : Integrable (fun x : ℝ ↦ Real.exp (t * x)) ν :=
      interior_subset (p.mem_interior t ht_le_h1)
    have ht_int_sum : Integrable (fun s : ℝ ↦ Real.exp (t * s)) (kmtSumLaw ν m) := by
      rw [kmtSumLaw_def, integrable_map_measure (by fun_prop)
        (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).aemeasurable]
      have heq : (fun z : Fin m → ℝ ↦ Real.exp (t * ∑ i : Fin m, z i)) =
          fun z ↦ ∏ i : Fin m, Real.exp (t * z i) := by
        ext z; rw [Finset.mul_sum, Real.exp_sum]
      simpa [Function.comp_def, heq] using
        Integrable.fintype_prod (μ := fun _ : Fin m ↦ ν) (f := fun _ x ↦ Real.exp (t * x))
          (fun _ ↦ ht_int_ν)
    rw [← ofReal_integral_eq_lintegral_ofReal ht_int_sum (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    have hmgf : ∫ s, Real.exp (t * s) ∂(kmtSumLaw ν m) =
        Real.exp ((m : ℝ) * cgf id ν t) := by
      have hpos : 0 < mgf id (kmtSumLaw ν m) t :=
        mgf_pos' (IsProbabilityMeasure.ne_zero (kmtSumLaw ν m)) ht_int_sum
      have hcgf := cgf_kmtSumLaw (interior_subset (p.mem_interior t ht_le_h1)) m
      have h1 : Real.exp (cgf id (kmtSumLaw ν m) t) = mgf id (kmtSumLaw ν m) t :=
        Real.exp_log hpos
      change mgf id (kmtSumLaw ν m) t = Real.exp ((m : ℝ) * cgf id ν t)
      rw [← h1, hcgf]
    rw [hmgf]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hcgf_le : cgf id ν t ≤ h ^ 2 := by
      have hsub := (abs_le.mp (p.cgf_sub_le t ht_le_h1)).2
      have hC_pos : 0 < p.C₃ := lt_of_lt_of_le zero_lt_one p.C₃_ge_one
      have hC_mul : p.C₃ * h ≤ 1 := (le_div_iff₀' hC_pos).mp hhC
      have hcube : (p.C₃ / 6) * |t| ^ 3 ≤ h ^ 2 / 6 := by
        rw [ht]
        have : p.C₃ * h ^ 3 = (p.C₃ * h) * h ^ 2 := by ring
        nlinarith [sq_nonneg h]
      have ht2 : t ^ 2 = h ^ 2 := by rw [← sq_abs t, ht]
      nlinarith [sq_nonneg h]
    exact mul_le_mul_of_nonneg_left hcgf_le (Nat.cast_nonneg m)
  calc ∫⁻ s, ENNReal.ofReal (Real.exp (h * |s|)) ∂(kmtSumLaw ν m)
      ≤ ∫⁻ s, (ENNReal.ofReal (Real.exp (h * s)) + ENNReal.ofReal (Real.exp (-h * s)))
          ∂(kmtSumLaw ν m) := lintegral_mono hpt
    _ = (∫⁻ s, ENNReal.ofReal (Real.exp (h * s)) ∂(kmtSumLaw ν m)) +
          (∫⁻ s, ENNReal.ofReal (Real.exp (-h * s)) ∂(kmtSumLaw ν m)) :=
        lintegral_add_left (by fun_prop) _
    _ ≤ ENNReal.ofReal (Real.exp ((m : ℝ) * h ^ 2)) +
          ENNReal.ofReal (Real.exp ((m : ℝ) * h ^ 2)) :=
        add_le_add (hside h (abs_of_nonneg hh0)) (hside (-h) (by rw [abs_neg, abs_of_nonneg hh0]))
    _ = ENNReal.ofReal (2 * Real.exp ((m : ℝ) * h ^ 2)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

/-- Exponential moment of `|Y|` under `gaussianReal 0 m`. -/
lemma lintegral_exp_abs_gaussianReal_le {m : ℕ} {h : ℝ} :
    ∫⁻ y, ENNReal.ofReal (Real.exp (h * |y|)) ∂(gaussianReal 0 (m : ℝ≥0)) ≤
      ENNReal.ofReal (2 * Real.exp ((m : ℝ) * h ^ 2 / 2)) := by
  have hpt : ∀ y : ℝ, ENNReal.ofReal (Real.exp (h * |y|)) ≤
      ENNReal.ofReal (Real.exp (h * y)) + ENNReal.ofReal (Real.exp (-h * y)) := by
    intro y
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hy]; linarith [Real.exp_pos (-h * y)]
    · rw [abs_of_neg hy, mul_neg, ← neg_mul]; linarith [Real.exp_pos (h * y)]
  have hside : ∀ t : ℝ, t ^ 2 = h ^ 2 →
      ∫⁻ y, ENNReal.ofReal (Real.exp (t * y)) ∂(gaussianReal 0 (m : ℝ≥0)) =
        ENNReal.ofReal (Real.exp ((m : ℝ) * h ^ 2 / 2)) := by
    intro t ht
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal t)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    have hmgf := congrFun (mgf_id_gaussianReal (μ := 0) (v := (m : ℝ≥0))) t
    simp only [mgf, id_eq, zero_mul, zero_add, NNReal.coe_natCast] at hmgf
    rw [hmgf, ht]
  calc ∫⁻ y, ENNReal.ofReal (Real.exp (h * |y|)) ∂(gaussianReal 0 (m : ℝ≥0))
      ≤ ∫⁻ y, (ENNReal.ofReal (Real.exp (h * y)) + ENNReal.ofReal (Real.exp (-h * y)))
          ∂(gaussianReal 0 (m : ℝ≥0)) := lintegral_mono hpt
    _ = (∫⁻ y, ENNReal.ofReal (Real.exp (h * y)) ∂(gaussianReal 0 (m : ℝ≥0))) +
          (∫⁻ y, ENNReal.ofReal (Real.exp (-h * y)) ∂(gaussianReal 0 (m : ℝ≥0))) :=
        lintegral_add_left (by fun_prop) _
    _ = ENNReal.ofReal (Real.exp ((m : ℝ) * h ^ 2 / 2)) +
          ENNReal.ofReal (Real.exp ((m : ℝ) * h ^ 2 / 2)) := by
        rw [hside h rfl, hside (-h) (neg_sq h)]
    _ = ENNReal.ofReal (2 * Real.exp ((m : ℝ) * h ^ 2 / 2)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

/-- Weighted AM-GM helper: for `a, b ≥ 0` and `w > 0`, `a * b ≤ w⁻¹ * a ^ 2 + w * b ^ 2`. -/
private lemma mul_le_weighted_sq {a b w : ℝ} (hw : 0 < w) :
    a * b ≤ w⁻¹ * a ^ 2 + w * b ^ 2 := by
  have h1 : 0 ≤ (a - w * b) ^ 2 := sq_nonneg _
  have h2 : 2 * (w * (a * b)) ≤ a ^ 2 + w ^ 2 * b ^ 2 := by nlinarith
  have h3 : a * b ≤ (a ^ 2 + w ^ 2 * b ^ 2) / w := by
    rw [le_div_iff₀ hw]; nlinarith [sq_nonneg a, sq_nonneg (w * b)]
  calc a * b ≤ (a ^ 2 + w ^ 2 * b ^ 2) / w := h3
    _ = w⁻¹ * a ^ 2 + w * b ^ 2 := by field_simp [hw.ne']

/-- Generic uniform exponential-moment bound for any measurable coupling `q` pushing
`gaussianReal 0 m` to `kmtSumLaw ν m` and satisfying the quadratic moderate-deviation bound
`|q y - y| ≤ D * (1 + y ^ 2 / m)` on `|y| ≤ c₁ * m`. -/
private lemma kmt_pushforward_exp_moment_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (p : KmtTiltParams ν) {c₁ D lam₀ : ℝ} {m₁ m : ℕ}
    (hc₁ : 0 < c₁) (hD : 1 ≤ D) (hm1 : 1 ≤ m)
    (hlam0 : 0 < lam₀) (hlamD : lam₀ ≤ 1 / (4 * D))
    (hlamh : 2 * lam₀ ≤ p.h₁) (hlamC : 2 * lam₀ ≤ 1 / p.C₃) (hlamc : lam₀ ≤ c₁ / 16)
    {q : ℝ → ℝ} (hq_meas : Measurable q)
    (hq_law : (gaussianReal 0 (m : ℝ≥0)).map q = kmtSumLaw ν m)
    (hq_dev : m₁ ≤ m → ∀ y : ℝ, |y| ≤ c₁ * (m : ℝ) →
      |q y - y| ≤ D * (1 + y ^ 2 / (m : ℝ))) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (lam₀ * |q y - y|)) ∂(gaussianReal 0 (m : ℝ≥0)) ≤
      ENNReal.ofReal (4 * Real.exp (4 * lam₀ ^ 2 * (m₁ : ℝ)) + 2 * Real.exp (1 / 4) + 4) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_exp : ∫⁻ y, ENNReal.ofReal (Real.exp (2 * lam₀ * |q y|))
      ∂(gaussianReal 0 (m : ℝ≥0)) ≤ ENNReal.ofReal (2 * Real.exp ((m : ℝ) * (2 * lam₀) ^ 2)) := by
    have hcomp := lintegral_map (μ := gaussianReal 0 (m : ℝ≥0))
      (f := fun s : ℝ ↦ ENNReal.ofReal (Real.exp (2 * lam₀ * |s|))) (by fun_prop) hq_meas
    rw [hq_law] at hcomp
    rw [← hcomp]
    exact lintegral_exp_abs_kmtSumLaw_le p (by positivity) hlamh hlamC
  by_cases hm_big : m₁ ≤ m
  · let W : ℝ := Real.exp (c₁ ^ 2 * (m : ℝ) / 8)
    have hW_pos : 0 < W := Real.exp_pos _
    have hpt : ∀ y : ℝ,
        ENNReal.ofReal (Real.exp (lam₀ * |q y - y|)) ≤
          ENNReal.ofReal (Real.exp (1 / 4) + 1) *
            ENNReal.ofReal (Real.exp (y ^ 2 / (4 * (m : ℝ)))) +
          ENNReal.ofReal W⁻¹ * ENNReal.ofReal (Real.exp (2 * lam₀ * |q y|)) := by
      intro y
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hy : |y| ≤ c₁ * (m : ℝ)
      · have hdev := hq_dev hm_big y hy
        have hlamD_mul : lam₀ * D ≤ 1 / 4 := by
          have hD_pos : 0 < D := by linarith
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * D)).mp hlamD
          linarith
        have hexp1 : lam₀ * |q y - y| ≤ 1 / 4 + y ^ 2 / (4 * (m : ℝ)) := by
          have h1 : lam₀ * |q y - y| ≤ (lam₀ * D) * (1 + y ^ 2 / (m : ℝ)) := by
            calc lam₀ * |q y - y| ≤ lam₀ * (D * (1 + y ^ 2 / (m : ℝ))) :=
                  mul_le_mul_of_nonneg_left hdev hlam0.le
              _ = (lam₀ * D) * (1 + y ^ 2 / (m : ℝ)) := by ring
          have h2 : (lam₀ * D) * (1 + y ^ 2 / (m : ℝ)) ≤ (1 / 4) * (1 + y ^ 2 / (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hlamD_mul (by positivity)
          linarith [show (1 / 4 : ℝ) * (1 + y ^ 2 / (m : ℝ)) = 1 / 4 + y ^ 2 / (4 * (m : ℝ)) by
            ring]
        have hle : Real.exp (lam₀ * |q y - y|) ≤
            Real.exp (1 / 4) * Real.exp (y ^ 2 / (4 * (m : ℝ))) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hexp1
        have hpos1 : 0 ≤ Real.exp (y ^ 2 / (4 * (m : ℝ))) := (Real.exp_pos _).le
        have hpos2 : 0 ≤ W⁻¹ * Real.exp (2 * lam₀ * |q y|) := by positivity
        nlinarith
      · have hy_gt : c₁ * (m : ℝ) < |y| := lt_of_not_ge hy
        have htri : |q y - y| ≤ |q y| + |y| := by
          simpa [sub_eq_add_neg, abs_neg] using abs_add_le (q y) (-y)
        have hsplit : Real.exp (lam₀ * |q y - y|) ≤
            Real.exp (lam₀ * |q y|) * Real.exp (lam₀ * |y|) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith)
        have hamgm := mul_le_weighted_sq (a := Real.exp (lam₀ * |q y|))
          (b := Real.exp (lam₀ * |y|)) hW_pos
        have hsq_q : Real.exp (lam₀ * |q y|) ^ 2 = Real.exp (2 * lam₀ * |q y|) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have hsq_y : Real.exp (lam₀ * |y|) ^ 2 = Real.exp (2 * lam₀ * |y|) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rw [hsq_q, hsq_y] at hamgm
        have htail_exp : W * Real.exp (2 * lam₀ * |y|) ≤ Real.exp (y ^ 2 / (4 * (m : ℝ))) := by
          dsimp only [W]
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h1 : c₁ ^ 2 * (m : ℝ) / 8 ≤ (c₁ / 8) * |y| := by
            have : c₁ * (c₁ * (m : ℝ)) ≤ c₁ * |y| :=
              mul_le_mul_of_nonneg_left hy_gt.le hc₁.le
            linarith [show c₁ ^ 2 * (m : ℝ) = c₁ * (c₁ * (m : ℝ)) by ring]
          have h2 : 2 * lam₀ * |y| ≤ (c₁ / 8) * |y| := by
            have := mul_le_mul_of_nonneg_right (show 2 * lam₀ ≤ c₁ / 8 by linarith) (abs_nonneg y)
            linarith
          have h3 : (c₁ / 4) * |y| ≤ y ^ 2 / (4 * (m : ℝ)) := by
            rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (m : ℝ))]
            have hmul : (c₁ * (m : ℝ)) * |y| ≤ |y| * |y| :=
              mul_le_mul_of_nonneg_right hy_gt.le (abs_nonneg y)
            rw [← sq, sq_abs] at hmul
            linarith
          linarith
        have hpos_e : 0 ≤ Real.exp (1 / 4) * Real.exp (y ^ 2 / (4 * (m : ℝ))) := by positivity
        nlinarith
    have hW_cancel : W⁻¹ * (2 * Real.exp ((m : ℝ) * (2 * lam₀) ^ 2)) ≤ 2 := by
      dsimp only [W]
      rw [← Real.exp_neg]
      have hmul : Real.exp (-(c₁ ^ 2 * (m : ℝ) / 8)) * (2 * Real.exp ((m : ℝ) * (2 * lam₀) ^ 2)) =
          2 * Real.exp ((m : ℝ) * (4 * lam₀ ^ 2 - c₁ ^ 2 / 8)) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      rw [hmul]
      have hnonpos : (m : ℝ) * (4 * lam₀ ^ 2 - c₁ ^ 2 / 8) ≤ 0 := by
        have hsq : 4 * lam₀ ^ 2 ≤ c₁ ^ 2 / 8 := by nlinarith
        exact mul_nonpos_of_nonneg_of_nonpos hm_pos.le (by linarith)
      have hexp1 : Real.exp ((m : ℝ) * (4 * lam₀ ^ 2 - c₁ ^ 2 / 8)) ≤ 1 :=
        Real.exp_le_one_iff.mpr hnonpos
      linarith
    calc ∫⁻ y, ENNReal.ofReal (Real.exp (lam₀ * |q y - y|)) ∂(gaussianReal 0 (m : ℝ≥0))
        ≤ ∫⁻ y, (ENNReal.ofReal (Real.exp (1 / 4) + 1) *
              ENNReal.ofReal (Real.exp (y ^ 2 / (4 * (m : ℝ)))) +
            ENNReal.ofReal W⁻¹ * ENNReal.ofReal (Real.exp (2 * lam₀ * |q y|)))
            ∂(gaussianReal 0 (m : ℝ≥0)) := lintegral_mono hpt
      _ = ENNReal.ofReal (Real.exp (1 / 4) + 1) *
            (∫⁻ y, ENNReal.ofReal (Real.exp (y ^ 2 / (4 * (m : ℝ))))
              ∂(gaussianReal 0 (m : ℝ≥0))) +
          ENNReal.ofReal W⁻¹ *
            (∫⁻ y, ENNReal.ofReal (Real.exp (2 * lam₀ * |q y|))
              ∂(gaussianReal 0 (m : ℝ≥0))) := by
          rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
            lintegral_const_mul _ (by fun_prop)]
      _ ≤ ENNReal.ofReal (Real.exp (1 / 4) + 1) * ENNReal.ofReal 2 +
          ENNReal.ofReal W⁻¹ * ENNReal.ofReal (2 * Real.exp ((m : ℝ) * (2 * lam₀) ^ 2)) := by
          gcongr
          exact lintegral_exp_sq_div_four_mul_gaussianReal hm1
      _ = ENNReal.ofReal ((Real.exp (1 / 4) + 1) * 2 +
            W⁻¹ * (2 * Real.exp ((m : ℝ) * (2 * lam₀) ^ 2))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (4 * Real.exp (4 * lam₀ ^ 2 * (m₁ : ℝ)) + 2 * Real.exp (1 / 4) + 4) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hpos_m1 : 0 ≤ 4 * Real.exp (4 * lam₀ ^ 2 * (m₁ : ℝ)) := by positivity
          linarith
  · have hm_lt : (m : ℝ) ≤ (m₁ : ℝ) := Nat.cast_le.mpr (le_of_not_ge hm_big)
    have hpt : ∀ y : ℝ,
        ENNReal.ofReal (Real.exp (lam₀ * |q y - y|)) ≤
          ENNReal.ofReal (Real.exp (2 * lam₀ * |q y|)) +
          ENNReal.ofReal (Real.exp (2 * lam₀ * |y|)) := by
      intro y
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have htri : |q y - y| ≤ |q y| + |y| := by
        simpa [sub_eq_add_neg, abs_neg] using abs_add_le (q y) (-y)
      have hsplit : Real.exp (lam₀ * |q y - y|) ≤
          Real.exp (lam₀ * |q y|) * Real.exp (lam₀ * |y|) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      have hamgm := mul_le_weighted_sq (a := Real.exp (lam₀ * |q y|))
        (b := Real.exp (lam₀ * |y|)) (w := 1) zero_lt_one
      have hsq_q : Real.exp (lam₀ * |q y|) ^ 2 = Real.exp (2 * lam₀ * |q y|) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hsq_y : Real.exp (lam₀ * |y|) ^ 2 = Real.exp (2 * lam₀ * |y|) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [inv_one, one_mul, one_mul, hsq_q, hsq_y] at hamgm
      exact hsplit.trans hamgm
    have hy_exp := lintegral_exp_abs_gaussianReal_le (m := m) (h := 2 * lam₀)
    calc ∫⁻ y, ENNReal.ofReal (Real.exp (lam₀ * |q y - y|)) ∂(gaussianReal 0 (m : ℝ≥0))
        ≤ ∫⁻ y, (ENNReal.ofReal (Real.exp (2 * lam₀ * |q y|)) +
            ENNReal.ofReal (Real.exp (2 * lam₀ * |y|))) ∂(gaussianReal 0 (m : ℝ≥0)) :=
          lintegral_mono hpt
      _ = (∫⁻ y, ENNReal.ofReal (Real.exp (2 * lam₀ * |q y|)) ∂(gaussianReal 0 (m : ℝ≥0))) +
          (∫⁻ y, ENNReal.ofReal (Real.exp (2 * lam₀ * |y|)) ∂(gaussianReal 0 (m : ℝ≥0))) :=
          lintegral_add_left (by fun_prop) _
      _ ≤ ENNReal.ofReal (2 * Real.exp ((m : ℝ) * (2 * lam₀) ^ 2)) +
          ENNReal.ofReal (2 * Real.exp ((m : ℝ) * (2 * lam₀) ^ 2 / 2)) :=
          add_le_add hq_exp hy_exp
      _ = ENNReal.ofReal (2 * Real.exp ((m : ℝ) * (2 * lam₀) ^ 2) +
            2 * Real.exp ((m : ℝ) * (2 * lam₀) ^ 2 / 2)) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal (4 * Real.exp (4 * lam₀ ^ 2 * (m₁ : ℝ)) + 2 * Real.exp (1 / 4) + 4) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : Real.exp ((m : ℝ) * (2 * lam₀) ^ 2) ≤
              Real.exp (4 * lam₀ ^ 2 * (m₁ : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have : (m : ℝ) * (2 * lam₀) ^ 2 = 4 * lam₀ ^ 2 * (m : ℝ) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left hm_lt (by positivity)
          have h2 : Real.exp ((m : ℝ) * (2 * lam₀) ^ 2 / 2) ≤
              Real.exp (4 * lam₀ ^ 2 * (m₁ : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have : (m : ℝ) * (2 * lam₀) ^ 2 / 2 = 2 * lam₀ ^ 2 * (m : ℝ) := by ring
            rw [this]
            nlinarith [sq_nonneg lam₀]
          have h3 : 0 ≤ 2 * Real.exp (1 / 4) + 4 := by positivity
          linarith

/-- Uniform exponential-moment bound for the 1D Cramér quantile coupling across all `m ≥ 1`,
for both the lower and upper quantile functions. -/
theorem kmt_quantile_exp_moment_uniform {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0) (hvar : ∫ x, x ^ 2 ∂ν = 1)
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hexp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν) :
    ∃ lam₀ C₁ : ℝ, 0 < lam₀ ∧ 1 ≤ C₁ ∧
      ∀ (m : ℕ), 1 ≤ m →
        (∫⁻ y, ENNReal.ofReal (Real.exp (lam₀ *
            |(kmtSumLaw ν m).quantile (cdf (gaussianReal 0 (m : ℝ≥0)) y) - y|))
          ∂(gaussianReal 0 (m : ℝ≥0)) ≤ ENNReal.ofReal C₁) ∧
        (∫⁻ y, ENNReal.ofReal (Real.exp (lam₀ *
            |(kmtSumLaw ν m).upperQuantile (cdf (gaussianReal 0 (m : ℝ≥0)) y) - y|))
          ∂(gaussianReal 0 (m : ℝ≥0)) ≤ ENNReal.ofReal C₁) := by
  obtain ⟨p⟩ := exists_kmtTiltParams hmean hvar ht₀ hexp
  obtain ⟨c₁, D, m₁, hc₁, hD, hm₁, hdev⟩ := kmt_quantile_dev_le hmean hvar ht₀ hexp
  have hD_pos : 0 < D := by linarith
  have hC₃_pos : 0 < p.C₃ := lt_of_lt_of_le zero_lt_one p.C₃_ge_one
  let lam₀ : ℝ := min (min (1 / (4 * D)) (p.h₁ / 2)) (min (1 / (2 * p.C₃)) (c₁ / 16))
  have hlam0 : 0 < lam₀ := lt_min (lt_min (by positivity) (half_pos p.h₁_pos))
    (lt_min (by positivity) (by positivity))
  have hlamD : lam₀ ≤ 1 / (4 * D) := (min_le_left _ _).trans (min_le_left _ _)
  have hlamh : 2 * lam₀ ≤ p.h₁ := by
    have : lam₀ ≤ p.h₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hlamC : 2 * lam₀ ≤ 1 / p.C₃ := by
    have : lam₀ ≤ 1 / (2 * p.C₃) := (min_le_right _ _).trans (min_le_left _ _)
    have hmul : lam₀ * (2 * p.C₃) ≤ 1 := (le_div_iff₀ (by positivity)).mp this
    rw [le_div_iff₀ hC₃_pos]; linarith
  have hlamc : lam₀ ≤ c₁ / 16 := (min_le_right _ _).trans (min_le_right _ _)
  let C₁ : ℝ := 4 * Real.exp (4 * lam₀ ^ 2 * (m₁ : ℝ)) + 2 * Real.exp (1 / 4) + 4
  have hC₁ : 1 ≤ C₁ := by
    dsimp only [C₁]
    have : 0 ≤ 4 * Real.exp (4 * lam₀ ^ 2 * (m₁ : ℝ)) + 2 * Real.exp (1 / 4) := by positivity
    linarith
  refine ⟨lam₀, C₁, hlam0, hC₁, fun m hm1 ↦ ?_⟩
  have hm_ne : (m : ℝ≥0) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hcdf_meas : Measurable (cdf (gaussianReal 0 (m : ℝ≥0))) :=
    (cdf (gaussianReal 0 (m : ℝ≥0))).mono.measurable
  have hdev_both : m₁ ≤ m → ∀ y : ℝ, |y| ≤ c₁ * (m : ℝ) →
      |(kmtSumLaw ν m).quantile (cdf (gaussianReal 0 (m : ℝ≥0)) y) - y| ≤
        D * (1 + y ^ 2 / (m : ℝ)) ∧
      |(kmtSumLaw ν m).upperQuantile (cdf (gaussianReal 0 (m : ℝ≥0)) y) - y| ≤
        D * (1 + y ^ 2 / (m : ℝ)) := by
    intro hm_ge y hy
    have hbd := hdev hm_ge hy
    have ht0 := TauCeti.Probability.cdf_gaussianReal_pos 0 hm_ne y
    have ht1 := TauCeti.Probability.cdf_gaussianReal_lt_one 0 hm_ne y
    have hqu := Measure.quantile_le_upperQuantile (kmtSumLaw ν m) ht0 ht1
    exact ⟨abs_le.mpr ⟨by linarith [hbd.1], by linarith [hqu, hbd.2]⟩,
      abs_le.mpr ⟨by linarith [hqu, hbd.1], by linarith [hbd.2]⟩⟩
  refine ⟨?_, ?_⟩
  · exact kmt_pushforward_exp_moment_le p hc₁ hD hm1 hlam0 hlamD hlamh hlamC hlamc
      ((Measure.measurable_quantile (kmtSumLaw ν m)).comp hcdf_meas)
      (map_quantile_cdf_gaussianReal (kmtSumLaw ν m) hm_ne)
      (fun hm_ge y hy ↦ (hdev_both hm_ge y hy).1)
  · exact kmt_pushforward_exp_moment_le p hc₁ hD hm1 hlam0 hlamD hlamh hlamC hlamc
      ((Measure.measurable_upperQuantile (kmtSumLaw ν m)).comp hcdf_meas)
      (map_upperQuantile_cdf_gaussianReal (kmtSumLaw ν m) hm_ne)
      (fun hm_ge y hy ↦ (hdev_both hm_ge y hy).2)

end UniformExpMoment

end ProbabilityTheory
