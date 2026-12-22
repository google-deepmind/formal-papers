/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.KmtRademacherQuantile

import PaperLib.Probability.Concentration.KmtRadTail

/-!
# Exponential-Moment Quantile Coupling Bounds for Rademacher Sums

This module combines the same-variance quantile deviation bounds `rad_quantile_same_var_dev_le` and
`rad_quantile_both_same_var_dev_le` from `PaperLib.Probability.Concentration.KmtRadTail` with
Gaussian variance rescaling to establish uniform exponential-moment bounds for randomized Gaussian
quantile couplings of bounded Rademacher linear combinations under standard Lean axioms.

## Main declarations

* `PaperLib.ProbabilityTheory.rad_quantile_exp_moment`: uniform exponential-moment bound for
  `randGaussianQuantile (radSumLaw k d) v` against any nonzero target variance `v : ℝ≥0`.
* `PaperLib.ProbabilityTheory.rad_pointwise_exp_moment_le`: deterministic pointwise
  exponential-moment bound over the randomization parameter `u ∈ (0, 1)` for target variance
  `(2 * k : ℕ)`.

## References

* J. Komlós, P. Major, and G. Tusnády (1975), *An approximation of partial sums of independent
  RV'-s, and the sample DF. I*, Z. Wahrsch. Verw. Gebiete 32, 111–131.
* J. Bretagnolle and P. Massart (1989), *Hungarian Constructions from the Nonasymptotic Viewpoint*,
  Ann. Probab. 17(1), 239–256.
* S. J. Montgomery-Smith (1990), *The Distribution of Rademacher Sums*, Proc. Amer. Math. Soc.
  109(2), 517–522.
* M. Csörgő and P. Révész (1981), *Strong Approximations in Probability and Statistics*, Academic
  Press.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

public section

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Uniform Exponential-Moment Bound for `randGaussianQuantile (radSumLaw k d)` -/

section RadExpMoment

private lemma gaussianReal_map_scale_eq {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) {α : ℝ}
    (hα : α ^ 2 = (v₂ : ℝ) / (v₁ : ℝ)) :
    (gaussianReal 0 v₁).map (fun y : ℝ ↦ α * y) = gaussianReal 0 v₂ := by
  have hv₁_pos : (0 : ℝ) < (v₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  rw [gaussianReal_map_const_mul]
  congr 1
  · ring
  · ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, hα]
    field_simp [hv₁_pos.ne']

private lemma cdf_gaussianReal_zero_scale {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) {α : ℝ}
    (hα_pos : 0 < α) (hα : α ^ 2 = (v₂ : ℝ) / (v₁ : ℝ)) (y : ℝ) :
    cdf (gaussianReal 0 v₁) y = cdf (gaussianReal 0 v₂) (α * y) := by
  rw [cdf_eq_real, cdf_eq_real, ← gaussianReal_map_scale_eq hv₁ hα,
    Measure.real_def, Measure.real_def, Measure.map_apply (by fun_prop) measurableSet_Iic]
  have hpre : (fun z : ℝ ↦ α * z) ⁻¹' Iic (α * y) = Iic y := by
    ext z; simp [mul_le_mul_iff_right₀ hα_pos]
  rw [hpre]

private lemma lintegral_exp_abs_gaussianReal_var_le {v : ℝ≥0} (h : ℝ) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (h * |y|)) ∂(gaussianReal 0 v) ≤
      ENNReal.ofReal (2 * Real.exp (h ^ 2 * (v : ℝ) / 2)) := by
  have hint (s : ℝ) : Integrable (fun y : ℝ ↦ Real.exp (s * y)) (gaussianReal 0 v) := by
    have h1 := integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := v) s
    simpa [mul_comm] using h1
  have hmgf (s : ℝ) : ∫ y, Real.exp (s * y) ∂(gaussianReal 0 v) =
      Real.exp (s ^ 2 * (v : ℝ) / 2) := by
    have h1 := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := v)) s
    simp only [mgf, id_eq] at h1
    rw [zero_mul, zero_add] at h1
    convert h1 using 2
    ring
  have hle (y : ℝ) : ENNReal.ofReal (Real.exp (h * |y|)) ≤
      ENNReal.ofReal (Real.exp (h * y)) + ENNReal.ofReal (Real.exp ((-h) * y)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]; linarith [Real.exp_pos ((-h) * y)]
    · rw [abs_of_nonpos hy, mul_neg, ← neg_mul]; linarith [Real.exp_pos (h * y)]
  calc ∫⁻ y, ENNReal.ofReal (Real.exp (h * |y|)) ∂(gaussianReal 0 v)
      ≤ ∫⁻ y, (ENNReal.ofReal (Real.exp (h * y)) +
          ENNReal.ofReal (Real.exp ((-h) * y))) ∂(gaussianReal 0 v) := lintegral_mono hle
    _ = (∫⁻ y, ENNReal.ofReal (Real.exp (h * y)) ∂(gaussianReal 0 v)) +
        (∫⁻ y, ENNReal.ofReal (Real.exp ((-h) * y)) ∂(gaussianReal 0 v)) :=
        lintegral_add_left (by fun_prop) _
    _ = ENNReal.ofReal (∫ y, Real.exp (h * y) ∂(gaussianReal 0 v)) +
        ENNReal.ofReal (∫ y, Real.exp ((-h) * y) ∂(gaussianReal 0 v)) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hint h) (ae_of_all _ fun _ ↦ by positivity),
          ofReal_integral_eq_lintegral_ofReal (hint (-h)) (ae_of_all _ fun _ ↦ by positivity)]
    _ = ENNReal.ofReal (Real.exp (h ^ 2 * (v : ℝ) / 2)) +
        ENNReal.ofReal (Real.exp ((-h) ^ 2 * (v : ℝ) / 2)) := by rw [hmgf h, hmgf (-h)]
    _ = ENNReal.ofReal (2 * Real.exp (h ^ 2 * (v : ℝ) / 2)) := by
        rw [neg_sq, ← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]

private lemma lintegral_exp_sq_div_four_mul_gaussianReal_var {v : ℝ≥0} (hv : v ≠ 0) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (y ^ 2 / (4 * (v : ℝ)))) ∂(gaussianReal 0 v) ≤
      ENNReal.ofReal 2 := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hmap : (gaussianReal 0 1).map (fun z : ℝ ↦ Real.sqrt (v : ℝ) * z) = gaussianReal 0 v :=
    gaussianReal_map_scale_eq one_ne_zero (by simp [Real.sq_sqrt hv_pos.le])
  rw [← hmap, lintegral_map (by fun_prop) (by fun_prop)]
  have hcongr : (fun z : ℝ ↦ ENNReal.ofReal (Real.exp ((Real.sqrt (v : ℝ) * z) ^ 2 /
        (4 * (v : ℝ))))) =
      fun z : ℝ ↦ ENNReal.ofReal (Real.exp (z ^ 2 / (4 * ((1 : ℕ) : ℝ)))) := by
    ext z; congr 2
    rw [mul_pow, Real.sq_sqrt hv_pos.le, Nat.cast_one]
    field_simp [hv_pos.ne']
  rw [hcongr]
  have h1 := lintegral_exp_sq_div_four_mul_gaussianReal (m := 1) le_rfl
  simpa using h1

private lemma gaussianReal_tail_abs_le {v : ℝ≥0} {c : ℝ} (hc : 0 ≤ c) :
    (gaussianReal 0 v) {y : ℝ | c * (v : ℝ) < |y|} ≤
      ENNReal.ofReal (2 * Real.exp (-(c ^ 2 * (v : ℝ) / 2))) := by
  have h1 : ∀ y : ℝ, c * (v : ℝ) < |y| →
      ENNReal.ofReal (Real.exp (c ^ 2 * (v : ℝ))) ≤ ENNReal.ofReal (Real.exp (c * |y|)) := by
    intro y hy
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have : c * (c * (v : ℝ)) ≤ c * |y| := mul_le_mul_of_nonneg_left hy.le hc
    linarith [show c * (c * (v : ℝ)) = c ^ 2 * (v : ℝ) by ring]
  have hmarkov : ENNReal.ofReal (Real.exp (c ^ 2 * (v : ℝ))) *
      (gaussianReal 0 v) {y : ℝ | c * (v : ℝ) < |y|} ≤
      ∫⁻ y, ENNReal.ofReal (Real.exp (c * |y|)) ∂(gaussianReal 0 v) := by
    calc ENNReal.ofReal (Real.exp (c ^ 2 * (v : ℝ))) *
          (gaussianReal 0 v) {y : ℝ | c * (v : ℝ) < |y|}
        = ∫⁻ _ in {y : ℝ | c * (v : ℝ) < |y|},
            ENNReal.ofReal (Real.exp (c ^ 2 * (v : ℝ))) ∂(gaussianReal 0 v) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ y in {y : ℝ | c * (v : ℝ) < |y|},
            ENNReal.ofReal (Real.exp (c * |y|)) ∂(gaussianReal 0 v) :=
          setLIntegral_mono' (measurableSet_lt measurable_const continuous_abs.measurable) h1
      _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (c * |y|)) ∂(gaussianReal 0 v) :=
          setLIntegral_le_lintegral _ _
  have h2 := hmarkov.trans (lintegral_exp_abs_gaussianReal_var_le (v := v) c)
  have hexp_pos : 0 < Real.exp (c ^ 2 * (v : ℝ)) := Real.exp_pos _
  have hne0 : ENNReal.ofReal (Real.exp (c ^ 2 * (v : ℝ))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hexp_pos).ne'
  have hnetop : ENNReal.ofReal (Real.exp (c ^ 2 * (v : ℝ))) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc (gaussianReal 0 v) {y : ℝ | c * (v : ℝ) < |y|}
      = (ENNReal.ofReal (Real.exp (c ^ 2 * (v : ℝ))))⁻¹ *
          (ENNReal.ofReal (Real.exp (c ^ 2 * (v : ℝ))) *
            (gaussianReal 0 v) {y : ℝ | c * (v : ℝ) < |y|}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
    _ ≤ (ENNReal.ofReal (Real.exp (c ^ 2 * (v : ℝ))))⁻¹ *
          ENNReal.ofReal (2 * Real.exp (c ^ 2 * (v : ℝ) / 2)) :=
        mul_le_mul_right h2 _
    _ = ENNReal.ofReal (2 * Real.exp (-(c ^ 2 * (v : ℝ) / 2))) := by
        rw [← ENNReal.ofReal_inv_of_pos hexp_pos, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← Real.exp_neg]
        calc Real.exp (-(c ^ 2 * (v : ℝ))) * (2 * Real.exp (c ^ 2 * (v : ℝ) / 2))
            = 2 * (Real.exp (-(c ^ 2 * (v : ℝ))) * Real.exp (c ^ 2 * (v : ℝ) / 2)) := by ring
          _ = 2 * Real.exp (-(c ^ 2 * (v : ℝ) / 2)) := by
              rw [← Real.exp_add]; congr 2; ring

private lemma lintegral_mul_le_sqrt_prod {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ x, f x * g x ∂μ ≤
      (∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
  simpa [ENNReal.rpow_two] using h

private lemma rad_quantile_same_var_exp_moment {k : ℕ} {d : Fin k → ℝ}
    {c₁ D lam : ℝ} (hc₁_pos : 0 < c₁) (hV_pos : 0 < ∑ j : Fin k, d j ^ 2)
    (hlam0 : 0 ≤ lam) (h2lamD : 2 * lam * D ≤ 1 / 4) (hlc : lam ≤ c₁ / 8)
    (hdev : ∀ {y : ℝ}, |y| ≤ c₁ * (∑ j : Fin k, d j ^ 2) →
      |(radSumLaw k d).quantile
          (cdf (gaussianReal 0 ⟨∑ j : Fin k, d j ^ 2, hV_pos.le⟩) y) - y| ≤
        D * (1 + y ^ 2 / (∑ j : Fin k, d j ^ 2))) :
    ∫⁻ z, ENNReal.ofReal (Real.exp ((2 * lam) *
        |(radSumLaw k d).quantile
            (cdf (gaussianReal 0 ⟨∑ j : Fin k, d j ^ 2, hV_pos.le⟩) z) - z|))
        ∂(gaussianReal 0 ⟨∑ j : Fin k, d j ^ 2, hV_pos.le⟩) ≤
      ENNReal.ofReal (2 * Real.sqrt 2 * Real.exp (1 / 4) + 2 * Real.sqrt 2) := by
  set V : ℝ := ∑ j : Fin k, d j ^ 2
  set vNN : ℝ≥0 := ⟨V, hV_pos.le⟩
  have hvNN_coe : (vNN : ℝ) = V := rfl
  have hv_ne : vNN ≠ 0 := by
    intro h; have := congr_arg NNReal.toReal h; rw [hvNN_coe] at this; simp at this; linarith
  set Q : ℝ → ℝ := fun z ↦ (radSumLaw k d).quantile (cdf (gaussianReal 0 vNN) z)
  have hQ_meas : Measurable Q :=
    (Measure.measurable_quantile (radSumLaw k d)).comp (cdf (gaussianReal 0 vNN)).mono.measurable
  have hf_meas : Measurable (fun z : ℝ ↦ ENNReal.ofReal (Real.exp ((2 * lam) * |Q z - z|))) :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp
        (measurable_const.mul (continuous_abs.measurable.comp (hQ_meas.sub measurable_id))))
  set S : Set ℝ := {z : ℝ | |z| ≤ c₁ * V}
  have hS_meas : MeasurableSet S := measurableSet_le continuous_abs.measurable measurable_const
  rw [(lintegral_add_compl _ hS_meas).symm]
  have hcore : ∫⁻ z in S, ENNReal.ofReal (Real.exp ((2 * lam) * |Q z - z|))
      ∂(gaussianReal 0 vNN) ≤ ENNReal.ofReal (2 * Real.sqrt 2 * Real.exp (1 / 4)) := by
    have hmono : ∫⁻ z in S, ENNReal.ofReal (Real.exp ((2 * lam) * |Q z - z|))
        ∂(gaussianReal 0 vNN) ≤
        ∫⁻ z in S, ENNReal.ofReal (Real.exp (1 / 4) * Real.exp (z ^ 2 / (4 * V)))
        ∂(gaussianReal 0 vNN) := by
      refine setLIntegral_mono' hS_meas fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hq := hdev hz
      have h1 : 2 * lam * |Q z - z| ≤ 2 * lam * (D * (1 + z ^ 2 / V)) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
      have h2 : 2 * lam * (D * (1 + z ^ 2 / V)) =
          (2 * lam * D) + (2 * lam * D) * (z ^ 2 / V) := by ring
      have h3 : (2 * lam * D) * (z ^ 2 / V) ≤ (1 / 4) * (z ^ 2 / V) :=
        mul_le_mul_of_nonneg_right h2lamD (by positivity)
      linarith [show (1 / 4 : ℝ) * (z ^ 2 / V) = z ^ 2 / (4 * V) by ring]
    calc ∫⁻ z in S, ENNReal.ofReal (Real.exp ((2 * lam) * |Q z - z|))
          ∂(gaussianReal 0 vNN)
        ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (1 / 4) * Real.exp (z ^ 2 / (4 * V)))
            ∂(gaussianReal 0 vNN) := hmono.trans (setLIntegral_le_lintegral _ _)
      _ = ENNReal.ofReal (Real.exp (1 / 4)) *
          ∫⁻ z, ENNReal.ofReal (Real.exp (z ^ 2 / (4 * (vNN : ℝ))))
            ∂(gaussianReal 0 vNN) := by
          simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
          exact lintegral_const_mul _ (by fun_prop)
      _ ≤ ENNReal.ofReal (Real.exp (1 / 4)) * ENNReal.ofReal 2 :=
          mul_le_mul_right (lintegral_exp_sq_div_four_mul_gaussianReal_var hv_ne) _
      _ = ENNReal.ofReal (2 * Real.exp (1 / 4)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
      _ ≤ ENNReal.ofReal (2 * Real.sqrt 2 * Real.exp (1 / 4)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hs2 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
          nlinarith [Real.exp_pos (1 / 4)]
  have htail_bd : ∫⁻ z in Sᶜ, ENNReal.ofReal (Real.exp ((2 * lam) * |Q z - z|))
      ∂(gaussianReal 0 vNN) ≤ ENNReal.ofReal (2 * Real.sqrt 2) := by
    have hSc_eq : Sᶜ = {z : ℝ | c₁ * (vNN : ℝ) < |z|} := by ext z; simp [S, hvNN_coe]
    have hcs : ∫⁻ z in Sᶜ, ENNReal.ofReal (Real.exp ((2 * lam) * |Q z - z|))
        ∂(gaussianReal 0 vNN) =
        ∫⁻ z, (Sᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) z) *
          ENNReal.ofReal (Real.exp ((2 * lam) * |Q z - z|)) ∂(gaussianReal 0 vNN) := by
      rw [← lintegral_indicator hS_meas.compl]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ Sᶜ <;> simp [hz]
    rw [hcs]
    have hhold := lintegral_mul_le_sqrt_prod (μ := gaussianReal 0 vNN)
      (f := Sᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)))
      (g := fun z ↦ ENNReal.ofReal (Real.exp ((2 * lam) * |Q z - z|)))
      (measurable_const.indicator hS_meas.compl).aemeasurable hf_meas.aemeasurable
    have h1sq : ∫⁻ z, (Sᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) z) ^ 2 ∂(gaussianReal 0 vNN) =
        (gaussianReal 0 vNN) Sᶜ := by
      have heq : (fun z ↦ (Sᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) z) ^ 2) =
          Sᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext z; by_cases hz : z ∈ Sᶜ <;> simp [hz]
      rw [heq, lintegral_indicator hS_meas.compl, setLIntegral_one]
    have h2sq : ∫⁻ z, (ENNReal.ofReal (Real.exp ((2 * lam) * |Q z - z|))) ^ 2
        ∂(gaussianReal 0 vNN) ≤ ENNReal.ofReal (2 * Real.exp (32 * lam ^ 2 * V)) := by
      have hpt2 (z : ℝ) : (ENNReal.ofReal (Real.exp ((2 * lam) * |Q z - z|))) ^ 2 ≤
          ENNReal.ofReal (Real.exp ((4 * lam) * |Q z|)) *
          ENNReal.ofReal (Real.exp ((4 * lam) * |z|)) := by
        rw [sq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← Real.exp_add, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have htri : |Q z - z| ≤ |Q z| + |z| := by
          simpa [sub_eq_add_neg, abs_neg] using abs_add_le (Q z) (-z)
        nlinarith
      have hq2 : ∫⁻ z, (ENNReal.ofReal (Real.exp ((4 * lam) * |Q z|))) ^ 2
          ∂(gaussianReal 0 vNN) ≤ ENNReal.ofReal (2 * Real.exp (32 * lam ^ 2 * V)) := by
        have heq2 : (fun z ↦ (ENNReal.ofReal (Real.exp ((4 * lam) * |Q z|))) ^ 2) =
            fun z ↦ ENNReal.ofReal (Real.exp ((8 * lam) * |Q z|)) := by
          ext z; rw [sq, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
          congr 2; ring
        rw [heq2]
        have hmQ := lintegral_map (μ := gaussianReal 0 vNN)
          (f := fun x : ℝ ↦ ENNReal.ofReal (Real.exp ((8 * lam) * |x|)))
          (by fun_prop) hQ_meas
        rw [map_quantile_cdf_gaussianReal (radSumLaw k d) hv_ne] at hmQ
        rw [← hmQ]
        have hr := lintegral_exp_abs_radSumLaw_le k d (8 * lam)
        rwa [show ((8 * lam) ^ 2 * ∑ j, d j ^ 2) / 2 = 32 * lam ^ 2 * V by
          dsimp only [V]; ring] at hr
      have hz2 : ∫⁻ z, (ENNReal.ofReal (Real.exp ((4 * lam) * |z|))) ^ 2
          ∂(gaussianReal 0 vNN) ≤ ENNReal.ofReal (2 * Real.exp (32 * lam ^ 2 * V)) := by
        have heq2 : (fun z ↦ (ENNReal.ofReal (Real.exp ((4 * lam) * |z|))) ^ 2) =
            fun z ↦ ENNReal.ofReal (Real.exp ((8 * lam) * |z|)) := by
          ext z; rw [sq, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
          congr 2; ring
        rw [heq2]
        have hg := lintegral_exp_abs_gaussianReal_var_le (v := vNN) (8 * lam)
        rwa [show (8 * lam) ^ 2 * (vNN : ℝ) / 2 = 32 * lam ^ 2 * V by
          rw [hvNN_coe]; ring] at hg
      calc ∫⁻ z, (ENNReal.ofReal (Real.exp ((2 * lam) * |Q z - z|))) ^ 2
            ∂(gaussianReal 0 vNN)
          ≤ ∫⁻ z, ENNReal.ofReal (Real.exp ((4 * lam) * |Q z|)) *
              ENNReal.ofReal (Real.exp ((4 * lam) * |z|)) ∂(gaussianReal 0 vNN) :=
            lintegral_mono hpt2
        _ ≤ (∫⁻ z, (ENNReal.ofReal (Real.exp ((4 * lam) * |Q z|))) ^ 2
              ∂(gaussianReal 0 vNN)) ^ (1 / 2 : ℝ) *
            (∫⁻ z, (ENNReal.ofReal (Real.exp ((4 * lam) * |z|))) ^ 2
              ∂(gaussianReal 0 vNN)) ^ (1 / 2 : ℝ) :=
            lintegral_mul_le_sqrt_prod
              (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
                (measurable_const.mul (continuous_abs.measurable.comp hQ_meas)))).aemeasurable
              (by fun_prop)
        _ ≤ (ENNReal.ofReal (2 * Real.exp (32 * lam ^ 2 * V))) ^ (1 / 2 : ℝ) *
            (ENNReal.ofReal (2 * Real.exp (32 * lam ^ 2 * V))) ^ (1 / 2 : ℝ) :=
            mul_le_mul' (ENNReal.rpow_le_rpow hq2 (by norm_num))
              (ENNReal.rpow_le_rpow hz2 (by norm_num))
        _ = ENNReal.ofReal (2 * Real.exp (32 * lam ^ 2 * V)) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
              ← ENNReal.ofReal_mul (by positivity), ← Real.sqrt_eq_rpow,
              Real.mul_self_sqrt (by positivity)]
    have hprob_tail : (gaussianReal 0 vNN) Sᶜ ≤
        ENNReal.ofReal (2 * Real.exp (-(c₁ ^ 2 * V / 2))) := by
      rw [hSc_eq]; exact gaussianReal_tail_abs_le hc₁_pos.le
    have h32 : 32 * lam ^ 2 * V ≤ c₁ ^ 2 * V / 2 := by
      have hsq : lam ^ 2 ≤ c₁ ^ 2 / 64 := by nlinarith
      nlinarith
    calc ∫⁻ z, (Sᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) z) *
          ENNReal.ofReal (Real.exp ((2 * lam) * |Q z - z|)) ∂(gaussianReal 0 vNN)
        ≤ ((gaussianReal 0 vNN) Sᶜ) ^ (1 / 2 : ℝ) *
          (∫⁻ z, (ENNReal.ofReal (Real.exp ((2 * lam) * |Q z - z|))) ^ 2
            ∂(gaussianReal 0 vNN)) ^ (1 / 2 : ℝ) := by rwa [h1sq] at hhold
      _ ≤ (ENNReal.ofReal (2 * Real.exp (-(c₁ ^ 2 * V / 2)))) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal (2 * Real.exp (32 * lam ^ 2 * V))) ^ (1 / 2 : ℝ) :=
          mul_le_mul' (ENNReal.rpow_le_rpow hprob_tail (by norm_num))
            (ENNReal.rpow_le_rpow h2sq (by norm_num))
      _ = ENNReal.ofReal (2 * Real.exp ((32 * lam ^ 2 * V - c₁ ^ 2 * V / 2) / 2)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.sqrt_eq_rpow]
          have hp : (2 * Real.exp (-(c₁ ^ 2 * V / 2))) *
              (2 * Real.exp (32 * lam ^ 2 * V)) =
              (2 * Real.exp ((32 * lam ^ 2 * V - c₁ ^ 2 * V / 2) / 2)) ^ 2 := by
            rw [mul_pow, ← Real.exp_natCast_mul]
            ring_nf
            rw [← Real.exp_add]
          rw [hp, Real.sqrt_sq (by positivity)]
      _ ≤ ENNReal.ofReal (2 * Real.sqrt 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hexp1 : Real.exp ((32 * lam ^ 2 * V - c₁ ^ 2 * V / 2) / 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith)
          have hs2 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
          nlinarith
  calc (∫⁻ z in S, ENNReal.ofReal (Real.exp ((2 * lam) * |Q z - z|))
          ∂(gaussianReal 0 vNN)) +
        (∫⁻ z in Sᶜ, ENNReal.ofReal (Real.exp ((2 * lam) * |Q z - z|))
          ∂(gaussianReal 0 vNN))
      ≤ ENNReal.ofReal (2 * Real.sqrt 2 * Real.exp (1 / 4)) +
        ENNReal.ofReal (2 * Real.sqrt 2) := add_le_add hcore htail_bd
    _ = ENNReal.ofReal (2 * Real.sqrt 2 * Real.exp (1 / 4) + 2 * Real.sqrt 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- **Uniform exponential-moment bound for Rademacher quantile coupling**: for every `M ≥ 1`,
there exist `lam₀ > 0` and `C₀ ≥ 1` depending solely on `M` such that for every `k : ℕ`,
every nonzero target variance `v : ℝ≥0`, every weight vector `d : Fin k → ℝ` with
`∀ j, |d j| ≤ M`, and every `0 ≤ lam ≤ lam₀`, the randomized Gaussian quantile coupling
`randGaussianQuantile (radSumLaw k d) v` satisfies
`∫⁻ p, ENNReal.ofReal (Real.exp (lam * |p.1 - randGaussianQuantile (radSumLaw k d) v p.1 p.2|))`
`≤ ENNReal.ofReal (C₀ * Real.exp (C₀ * lam ^ 2 * ((∑ j, d j ^ 2) - v) ^ 2 / v))`. -/
theorem rad_quantile_exp_moment {M : ℝ} (hM : 1 ≤ M) :
    ∃ (lam₀ C₀ : ℝ), 0 < lam₀ ∧ 1 ≤ C₀ ∧
      ∀ {k : ℕ} {v : ℝ≥0}, v ≠ 0 →
        ∀ {d : Fin k → ℝ}, (∀ j : Fin k, |d j| ≤ M) →
          ∀ {lam : ℝ}, 0 ≤ lam → lam ≤ lam₀ →
            ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (lam *
                |p.1 - randGaussianQuantile (radSumLaw k d) v p.1 p.2|))
                ∂((radSumLaw k d).prod (volume.restrict (Ioo (0 : ℝ) 1))) ≤
              ENNReal.ofReal (C₀ * Real.exp
                (C₀ * lam ^ 2 * ((∑ j : Fin k, d j ^ 2) - (v : ℝ)) ^ 2 / (v : ℝ))) := by
  obtain ⟨c₁, D, V₁, hc₁_pos, hD_ge1, hV₁_ge1, hdev⟩ := rad_quantile_same_var_dev_le hM
  have hD_pos : 0 < D := by linarith
  let lam₀ : ℝ := min (1 / (8 * D)) (c₁ / 8)
  have hlam₀_pos : 0 < lam₀ := lt_min (by positivity) (by positivity)
  have hlam₀_D : lam₀ ≤ 1 / (8 * D) := min_le_left _ _
  have hlam₀_c₁ : lam₀ ≤ c₁ / 8 := min_le_right _ _
  let C_sm : ℝ := 2 * Real.exp (lam₀ ^ 2 * (3 * V₁))
  let C_lg : ℝ := Real.sqrt 2 * Real.sqrt (2 * Real.sqrt 2 * Real.exp (1 / 4) + 2 * Real.sqrt 2)
  let C₀ : ℝ := max 8 (max C_sm C_lg)
  have hC₀_ge8 : 8 ≤ C₀ := le_max_left _ _
  have hC₀_ge1 : 1 ≤ C₀ := by linarith
  have hC₀_sm : C_sm ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hC₀_lg : C_lg ≤ C₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨lam₀, C₀, hlam₀_pos, hC₀_ge1, fun {k} {v} hv {d} hd {lam} hlam0 hlam1 ↦ ?_⟩
  set V : ℝ := ∑ j : Fin k, d j ^ 2
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hV_nonneg : 0 ≤ V := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  -- Rewrite the randomized coupling integral as a `gaussianReal 0 v` quantile integral
  have hrewrite : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (lam *
        |p.1 - randGaussianQuantile (radSumLaw k d) v p.1 p.2|))
        ∂((radSumLaw k d).prod (volume.restrict (Ioo (0 : ℝ) 1))) =
      ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (lam *
        |(radSumLaw k d).quantile (cdf (gaussianReal 0 v) y) - y|))
        ∂(gaussianReal 0 v) :=
    lintegral_sub_randGaussianQuantile (radSumLaw k d) hv
      (f := fun z ↦ ENNReal.ofReal (Real.exp (lam * |z|))) (by fun_prop)
  rw [hrewrite]
  -- General coarse Cauchy–Schwarz bound valid for ALL `k`, `v ≠ 0`, `V ≥ 0`
  have hcoarse : ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (lam *
        |(radSumLaw k d).quantile (cdf (gaussianReal 0 v) y) - y|))
        ∂(gaussianReal 0 v) ≤
      ENNReal.ofReal (2 * Real.exp (lam ^ 2 * (V + (v : ℝ)))) := by
    let Q : ℝ → ℝ := fun y ↦ (radSumLaw k d).quantile (cdf (gaussianReal 0 v) y)
    have hQ_meas : Measurable Q :=
      (Measure.measurable_quantile _).comp (cdf (gaussianReal 0 v)).mono.measurable
    have hpt (y : ℝ) : ENNReal.ofReal (Real.exp (lam * |Q y - y|)) ≤
        ENNReal.ofReal (Real.exp (lam * |Q y|)) * ENNReal.ofReal (Real.exp (lam * |y|)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have htri : |Q y - y| ≤ |Q y| + |y| := by
        simpa [sub_eq_add_neg, abs_neg] using abs_add_le (Q y) (-y)
      nlinarith
    have hsq1 : ∫⁻ y, (ENNReal.ofReal (Real.exp (lam * |Q y|))) ^ 2 ∂(gaussianReal 0 v) ≤
        ENNReal.ofReal (2 * Real.exp (2 * lam ^ 2 * V)) := by
      have heq : (fun y ↦ (ENNReal.ofReal (Real.exp (lam * |Q y|))) ^ 2) =
          fun y ↦ ENNReal.ofReal (Real.exp ((2 * lam) * |Q y|)) := by
        ext y
        rw [sq, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
        congr 2; ring
      rw [heq]
      have hmapQ := lintegral_map (μ := gaussianReal 0 v)
        (f := fun x : ℝ ↦ ENNReal.ofReal (Real.exp ((2 * lam) * |x|))) (by fun_prop) hQ_meas
      rw [map_quantile_cdf_gaussianReal (radSumLaw k d) hv] at hmapQ
      rw [← hmapQ]
      have hrad := lintegral_exp_abs_radSumLaw_le k d (2 * lam)
      rwa [show ((2 * lam) ^ 2 * ∑ j, d j ^ 2) / 2 = 2 * lam ^ 2 * V by dsimp only [V]; ring]
        at hrad
    have hsq2 : ∫⁻ y, (ENNReal.ofReal (Real.exp (lam * |y|))) ^ 2 ∂(gaussianReal 0 v) ≤
        ENNReal.ofReal (2 * Real.exp (2 * lam ^ 2 * (v : ℝ))) := by
      have heq : (fun y ↦ (ENNReal.ofReal (Real.exp (lam * |y|))) ^ 2) =
          fun y ↦ ENNReal.ofReal (Real.exp ((2 * lam) * |y|)) := by
        ext y
        rw [sq, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
        congr 2; ring
      rw [heq]
      have hg := lintegral_exp_abs_gaussianReal_var_le (v := v) (2 * lam)
      rwa [show (2 * lam) ^ 2 * (v : ℝ) / 2 = 2 * lam ^ 2 * (v : ℝ) by ring] at hg
    calc ∫⁻ y, ENNReal.ofReal (Real.exp (lam * |Q y - y|)) ∂(gaussianReal 0 v)
        ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (lam * |Q y|)) *
            ENNReal.ofReal (Real.exp (lam * |y|)) ∂(gaussianReal 0 v) :=
          lintegral_mono hpt
      _ ≤ (∫⁻ y, (ENNReal.ofReal (Real.exp (lam * |Q y|))) ^ 2 ∂(gaussianReal 0 v)) ^
              (1 / 2 : ℝ) *
            (∫⁻ y, (ENNReal.ofReal (Real.exp (lam * |y|))) ^ 2 ∂(gaussianReal 0 v)) ^
              (1 / 2 : ℝ) :=
          lintegral_mul_le_sqrt_prod (by fun_prop) (by fun_prop)
      _ ≤ (ENNReal.ofReal (2 * Real.exp (2 * lam ^ 2 * V))) ^ (1 / 2 : ℝ) *
            (ENNReal.ofReal (2 * Real.exp (2 * lam ^ 2 * (v : ℝ)))) ^ (1 / 2 : ℝ) :=
          mul_le_mul' (ENNReal.rpow_le_rpow hsq1 (by norm_num))
            (ENNReal.rpow_le_rpow hsq2 (by norm_num))
      _ = ENNReal.ofReal (2 * Real.exp (lam ^ 2 * (V + (v : ℝ)))) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.sqrt_eq_rpow]
          have hprod : (2 * Real.exp (2 * lam ^ 2 * V)) *
              (2 * Real.exp (2 * lam ^ 2 * (v : ℝ))) =
              (2 * Real.exp (lam ^ 2 * (V + (v : ℝ)))) ^ 2 := by
            rw [mul_pow, ← Real.exp_natCast_mul]
            ring_nf
            rw [← Real.exp_add]
          rw [hprod, Real.sqrt_sq (by positivity)]
  -- Case split: `V < v / 2 ∨ 2 * v < V`, `V < V₁`, or `V ≥ V₁`
  by_cases hV_mismatch : V < (v : ℝ) / 2 ∨ 2 * (v : ℝ) < V
  · refine hcoarse.trans (ENNReal.ofReal_le_ofReal ?_)
    have hV_ratio : V + (v : ℝ) ≤ 6 * (V - (v : ℝ)) ^ 2 / (v : ℝ) := by
      rw [le_div_iff₀ hv_pos]
      rcases hV_mismatch with hlt | hgt
      · have h1 : (v : ℝ) / 2 < (v : ℝ) - V := by linarith
        have h2 : (v : ℝ) ^ 2 / 4 ≤ (V - (v : ℝ)) ^ 2 := by nlinarith
        nlinarith
      · have h1 : 0 < 3 * V - 5 * (v : ℝ) := by linarith
        have h2 : 0 < 2 * V - (v : ℝ) := by linarith
        nlinarith
    have hexp_le : lam ^ 2 * (V + (v : ℝ)) ≤
        C₀ * lam ^ 2 * (V - (v : ℝ)) ^ 2 / (v : ℝ) := by
      calc lam ^ 2 * (V + (v : ℝ))
          ≤ lam ^ 2 * (6 * (V - (v : ℝ)) ^ 2 / (v : ℝ)) :=
            mul_le_mul_of_nonneg_left hV_ratio (sq_nonneg _)
        _ = 6 * (lam ^ 2 * (V - (v : ℝ)) ^ 2 / (v : ℝ)) := by ring
        _ ≤ C₀ * (lam ^ 2 * (V - (v : ℝ)) ^ 2 / (v : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith : (6 : ℝ) ≤ C₀) (by positivity)
        _ = C₀ * lam ^ 2 * (V - (v : ℝ)) ^ 2 / (v : ℝ) := by ring
    calc 2 * Real.exp (lam ^ 2 * (V + (v : ℝ)))
        ≤ C₀ * Real.exp (lam ^ 2 * (V + (v : ℝ))) :=
          mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ C₀) (Real.exp_pos _).le
      _ ≤ C₀ * Real.exp (C₀ * lam ^ 2 * (V - (v : ℝ)) ^ 2 / (v : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by linarith)
  · have hV_ge_half : (v : ℝ) / 2 ≤ V :=
      not_lt.mp fun h ↦ hV_mismatch (Or.inl h)
    by_cases hV_small : V < V₁
    · refine hcoarse.trans (ENNReal.ofReal_le_ofReal ?_)
      have hv_lt : (v : ℝ) ≤ 2 * V₁ := by linarith
      have hlam_sq : lam ^ 2 ≤ lam₀ ^ 2 := by nlinarith
      have hexp1 : lam ^ 2 * (V + (v : ℝ)) ≤ lam₀ ^ 2 * (3 * V₁) := by
        have hsum : V + (v : ℝ) ≤ 3 * V₁ := by linarith
        calc lam ^ 2 * (V + (v : ℝ)) ≤ lam₀ ^ 2 * (V + (v : ℝ)) :=
              mul_le_mul_of_nonneg_right hlam_sq (by positivity)
          _ ≤ lam₀ ^ 2 * (3 * V₁) := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      have h1 : 2 * Real.exp (lam ^ 2 * (V + (v : ℝ))) ≤ C_sm :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp1) (by norm_num)
      have hge1 : 1 ≤ Real.exp (C₀ * lam ^ 2 * (V - (v : ℝ)) ^ 2 / (v : ℝ)) :=
        Real.one_le_exp (by positivity)
      calc 2 * Real.exp (lam ^ 2 * (V + (v : ℝ))) ≤ C_sm := h1
        _ ≤ C₀ := hC₀_sm
        _ = C₀ * 1 := (mul_one C₀).symm
        _ ≤ C₀ * Real.exp (C₀ * lam ^ 2 * (V - (v : ℝ)) ^ 2 / (v : ℝ)) :=
            mul_le_mul_of_nonneg_left hge1 (by linarith)
    · -- Main regime: `V ≥ V₁ ≥ 1`
      have hV_ge_V₁ : V₁ ≤ V := not_lt.mp hV_small
      have hV_pos : 0 < V := by linarith
      set vNN : ℝ≥0 := ⟨V, hV_pos.le⟩
      have hv_ne : vNN ≠ 0 := by
        intro h0
        have : V = 0 := congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) h0
        linarith
      set α : ℝ := Real.sqrt (V / (v : ℝ))
      have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
      have hα_sq : α ^ 2 = V / (v : ℝ) := Real.sq_sqrt (by positivity)
      have hcdf_scale (y : ℝ) :
          cdf (gaussianReal 0 v) y = cdf (gaussianReal 0 vNN) (α * y) :=
        cdf_gaussianReal_zero_scale (v₂ := vNN) hv hα_pos hα_sq y
      -- Split `|Q(Φ_v(y)) - y| ≤ |Q(Φ_V(α*y)) - α*y| + |(α - 1) * y|` via Cauchy–Schwarz
      let Q : ℝ → ℝ := fun z ↦ (radSumLaw k d).quantile (cdf (gaussianReal 0 vNN) z)
      have hQ_meas : Measurable Q :=
        (Measure.measurable_quantile _).comp (cdf (gaussianReal 0 vNN)).mono.measurable
      have hsplit_pt (y : ℝ) :
          ENNReal.ofReal (Real.exp (lam *
            |(radSumLaw k d).quantile (cdf (gaussianReal 0 v) y) - y|)) ≤
          ENNReal.ofReal (Real.exp (lam * |Q (α * y) - α * y|)) *
          ENNReal.ofReal (Real.exp (lam * |α - 1| * |y|)) := by
        rw [hcdf_scale y, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have htri : |Q (α * y) - y| ≤ |Q (α * y) - α * y| + |α - 1| * |y| := by
          have heq : Q (α * y) - y = (Q (α * y) - α * y) + (α - 1) * y := by ring
          rw [heq, ← abs_mul]
          exact abs_add_le _ _
        nlinarith
      -- Factor 1: rescaling mismatch `|α - 1| ≤ |V - v| / v`
      have hα_sub : |α - 1| ≤ |V - (v : ℝ)| / (v : ℝ) := by
        have h1 : α - 1 = (V - (v : ℝ)) / ((v : ℝ) * (α + 1)) := by
          rw [eq_div_iff (by positivity : (v : ℝ) * (α + 1) ≠ 0)]
          have hdiff : (α - 1) * (α + 1) = α ^ 2 - 1 := by ring
          calc (α - 1) * ((v : ℝ) * (α + 1))
              = (v : ℝ) * ((α - 1) * (α + 1)) := by ring
            _ = (v : ℝ) * (V / (v : ℝ) - 1) := by rw [hdiff, hα_sq]
            _ = V - (v : ℝ) := by field_simp [hv_pos.ne']
        rw [h1, abs_div, abs_of_pos (by positivity : 0 < (v : ℝ) * (α + 1))]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
          (le_mul_of_one_le_right (by positivity) (by linarith))
      have hfac2 : ∫⁻ y, (ENNReal.ofReal (Real.exp (lam * |α - 1| * |y|))) ^ 2
          ∂(gaussianReal 0 v) ≤
          ENNReal.ofReal (2 * Real.exp (2 * lam ^ 2 * (V - (v : ℝ)) ^ 2 / (v : ℝ))) := by
        have heq : (fun y : ℝ ↦ (ENNReal.ofReal (Real.exp (lam * |α - 1| * |y|))) ^ 2) =
            fun y ↦ ENNReal.ofReal (Real.exp ((2 * lam * |α - 1|) * |y|)) := by
          ext y
          rw [sq, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
          congr 2; ring
        rw [heq]
        refine (lintegral_exp_abs_gaussianReal_var_le (v := v)
          (2 * lam * |α - 1|)).trans (ENNReal.ofReal_le_ofReal ?_)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have hsq : |α - 1| ^ 2 ≤ (V - (v : ℝ)) ^ 2 / (v : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) hα_sub 2
          rw [div_pow, sq_abs] at this
          simpa [sq_abs] using this
        calc (2 * lam * |α - 1|) ^ 2 * (v : ℝ) / 2
            = 2 * lam ^ 2 * |α - 1| ^ 2 * (v : ℝ) := by ring
          _ ≤ 2 * lam ^ 2 * ((V - (v : ℝ)) ^ 2 / (v : ℝ) ^ 2) * (v : ℝ) := by gcongr
          _ = 2 * lam ^ 2 * (V - (v : ℝ)) ^ 2 / (v : ℝ) := by field_simp [hv_pos.ne']
      -- Factor 2: same-variance quantile deviation under `z = α * y ~ gaussianReal 0 vNN`
      have hmap_α : (gaussianReal 0 v).map (fun y : ℝ ↦ α * y) = gaussianReal 0 vNN :=
        gaussianReal_map_scale_eq (v₂ := vNN) hv hα_sq
      have hfac1 : ∫⁻ y, (ENNReal.ofReal (Real.exp (lam * |Q (α * y) - α * y|))) ^ 2
          ∂(gaussianReal 0 v) ≤
          ENNReal.ofReal (2 * Real.sqrt 2 * Real.exp (1 / 4) + 2 * Real.sqrt 2) := by
        have heq : (fun y : ℝ ↦ (ENNReal.ofReal (Real.exp (lam * |Q (α * y) - α * y|))) ^ 2) =
            (fun z : ℝ ↦ ENNReal.ofReal (Real.exp ((2 * lam) * |Q z - z|))) ∘ (fun y ↦ α * y) := by
          ext y
          simp only [Function.comp_apply]
          rw [sq, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
          congr 2; ring
        rw [heq]
        have hf_meas : Measurable (fun z : ℝ ↦ ENNReal.ofReal (Real.exp ((2 * lam) * |Q z - z|))) :=
          ENNReal.measurable_ofReal.comp
            (Real.measurable_exp.comp
              (measurable_const.mul (continuous_abs.measurable.comp (hQ_meas.sub measurable_id))))
        have hlm := lintegral_map (μ := gaussianReal 0 v) hf_meas
          (show Measurable (fun y : ℝ ↦ α * y) by fun_prop)
        rw [hmap_α] at hlm
        change ∫⁻ y, ENNReal.ofReal (Real.exp ((2 * lam) * |Q (α * y) - α * y|))
          ∂(gaussianReal 0 v) ≤ _
        rw [← hlm]
        have h2lamD : 2 * lam * D ≤ 1 / 4 := by
          have h1 : lam ≤ 1 / (8 * D) := hlam1.trans hlam₀_D
          calc 2 * lam * D ≤ 2 * (1 / (8 * D)) * D := by gcongr
            _ = 1 / 4 := by field_simp [hD_pos.ne']; ring
        exact rad_quantile_same_var_exp_moment hc₁_pos hV_pos hlam0 h2lamD
          (hlam1.trans hlam₀_c₁) (fun {y} hy ↦ hdev hd hV_ge_V₁ hy)
      -- Combine Factor 1 and Factor 2 via Cauchy–Schwarz
      calc ∫⁻ y, ENNReal.ofReal (Real.exp (lam *
            |(radSumLaw k d).quantile (cdf (gaussianReal 0 v) y) - y|))
            ∂(gaussianReal 0 v)
          ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (lam * |Q (α * y) - α * y|)) *
              ENNReal.ofReal (Real.exp (lam * |α - 1| * |y|))
              ∂(gaussianReal 0 v) := lintegral_mono hsplit_pt
        _ ≤ (∫⁻ y, (ENNReal.ofReal (Real.exp (lam * |Q (α * y) - α * y|))) ^ 2
              ∂(gaussianReal 0 v)) ^ (1 / 2 : ℝ) *
            (∫⁻ y, (ENNReal.ofReal (Real.exp (lam * |α - 1| * |y|))) ^ 2
              ∂(gaussianReal 0 v)) ^ (1 / 2 : ℝ) :=
            lintegral_mul_le_sqrt_prod
              (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
                (measurable_const.mul (continuous_abs.measurable.comp
                  ((hQ_meas.comp (measurable_const.mul measurable_id)).sub
                    (measurable_const.mul measurable_id)))))).aemeasurable
              (by fun_prop)
        _ ≤ (ENNReal.ofReal (2 * Real.sqrt 2 * Real.exp (1 / 4) + 2 * Real.sqrt 2)) ^ (1 / 2 : ℝ) *
            (ENNReal.ofReal (2 * Real.exp (2 * lam ^ 2 * (V - (v : ℝ)) ^ 2 / (v : ℝ)))) ^
              (1 / 2 : ℝ) :=
            mul_le_mul' (ENNReal.rpow_le_rpow hfac1 (by norm_num))
              (ENNReal.rpow_le_rpow hfac2 (by norm_num))
        _ = ENNReal.ofReal (C_lg * Real.exp (lam ^ 2 * (V - (v : ℝ)) ^ 2 / (v : ℝ))) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
            have hs2 : Real.sqrt (2 * Real.exp (2 * lam ^ 2 * (V - (v : ℝ)) ^ 2 / (v : ℝ))) =
                Real.sqrt 2 * Real.exp (lam ^ 2 * (V - (v : ℝ)) ^ 2 / (v : ℝ)) := by
              rw [Real.sqrt_mul (by norm_num)]
              congr 1
              have he : Real.exp (2 * lam ^ 2 * (V - (v : ℝ)) ^ 2 / (v : ℝ)) =
                  (Real.exp (lam ^ 2 * (V - (v : ℝ)) ^ 2 / (v : ℝ))) ^ 2 := by
                rw [← Real.exp_natCast_mul]; congr 1; ring
              rw [he, Real.sqrt_sq (Real.exp_pos _).le]
            rw [hs2]; dsimp only [C_lg]; ring
        _ ≤ ENNReal.ofReal (C₀ * Real.exp (C₀ * lam ^ 2 * (V - (v : ℝ)) ^ 2 / (v : ℝ))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hexp_mono : Real.exp (lam ^ 2 * (V - (v : ℝ)) ^ 2 / (v : ℝ)) ≤
                Real.exp (C₀ * lam ^ 2 * (V - (v : ℝ)) ^ 2 / (v : ℝ)) := by
              refine Real.exp_le_exp.mpr ?_
              have hnn : 0 ≤ lam ^ 2 * (V - (v : ℝ)) ^ 2 / (v : ℝ) := by positivity
              calc lam ^ 2 * (V - (v : ℝ)) ^ 2 / (v : ℝ)
                  = 1 * (lam ^ 2 * (V - (v : ℝ)) ^ 2 / (v : ℝ)) := by ring
                _ ≤ C₀ * (lam ^ 2 * (V - (v : ℝ)) ^ 2 / (v : ℝ)) :=
                    mul_le_mul_of_nonneg_right hC₀_ge1 hnn
                _ = C₀ * lam ^ 2 * (V - (v : ℝ)) ^ 2 / (v : ℝ) := by ring
            exact mul_le_mul hC₀_lg hexp_mono (Real.exp_pos _).le (by linarith)

end RadExpMoment

/-! ### Section 2: Pointwise Exponential-Moment Bound Over Randomization `u ∈ (0, 1)` -/

section RadPointwiseExpMoment

/-- Tail-based upper bound on the centered Gaussian quantile: for `v ≠ 0` and `t ∈ (0, 1)`,
`|(gaussianReal 0 v).quantile t| ≤ √(2 * v * log (2 / min t (1 - t)))`. -/
private lemma gaussianReal_quantile_abs_le {v : ℝ≥0} (hv : v ≠ 0)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    |(gaussianReal 0 v).quantile t| ≤
      Real.sqrt (2 * (v : ℝ) * Real.log (2 / min t (1 - t))) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  set m : ℝ := min t (1 - t)
  have hm_pos : 0 < m := lt_min ht0 (by linarith)
  have hm_le_half : m ≤ 1 / 2 := by
    have h1 : m ≤ t := min_le_left _ _
    have h2 : m ≤ 1 - t := min_le_right _ _
    linarith
  have h2m_gt1 : 1 < 2 / m := by
    rw [one_lt_div hm_pos]; linarith
  have hlog_pos : 0 < Real.log (2 / m) := Real.log_pos h2m_gt1
  set R : ℝ := Real.sqrt (2 * (v : ℝ) * Real.log (2 / m))
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = 2 * (v : ℝ) * Real.log (2 / m) := Real.sq_sqrt (by positivity)
  have hexp_eq : Real.exp (-(R ^ 2 / (2 * (v : ℝ)))) = m / 2 := by
    have harg : R ^ 2 / (2 * (v : ℝ)) = Real.log (2 / m) := by
      rw [hR_sq]; field_simp [hv_pos.ne']
    rw [harg, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hmgf (s : ℝ) : ∫ y, Real.exp (s * y) ∂(gaussianReal 0 v) =
      Real.exp (s ^ 2 * (v : ℝ) / 2) := by
    have h1 := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := v)) s
    simp only [mgf, id_eq] at h1
    rw [zero_mul, zero_add] at h1
    convert h1 using 2
    ring
  have hint (s : ℝ) : Integrable (fun y : ℝ ↦ Real.exp (s * y)) (gaussianReal 0 v) := by
    simpa [mul_comm] using integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := v) s
  -- Right tail Chernoff bound: `(gaussianReal 0 v).real (Ioi R) ≤ m / 2`
  have hright : (gaussianReal 0 v).real (Ioi R) ≤ m / 2 := by
    set s : ℝ := R / (v : ℝ)
    have hs_pos : 0 < s := by positivity
    have hmarkov : Real.exp (s * R) * (gaussianReal 0 v).real (Ioi R) ≤
        ∫ y, Real.exp (s * y) ∂(gaussianReal 0 v) := by
      have h1 : Real.exp (s * R) * (gaussianReal 0 v).real (Ioi R) =
          ∫ _y in Ioi R, Real.exp (s * R) ∂(gaussianReal 0 v) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [h1]
      refine (setIntegral_mono_on (integrableOn_const (by simp)) (hint s).integrableOn
        measurableSet_Ioi fun y hy ↦ Real.exp_le_exp.mpr (by
          exact mul_le_mul_of_nonneg_left (le_of_lt hy) hs_pos.le)).trans ?_
      exact setIntegral_le_integral (hint s) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    rw [hmgf s] at hmarkov
    have hle : (gaussianReal 0 v).real (Ioi R) ≤
        Real.exp (s ^ 2 * (v : ℝ) / 2 - s * R) := by
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact hmarkov
    have hexp_s : s ^ 2 * (v : ℝ) / 2 - s * R = -(R ^ 2 / (2 * (v : ℝ))) := by
      dsimp only [s]; field_simp [hv_pos.ne']; ring
    rw [hexp_s, hexp_eq] at hle
    exact hle
  -- Left tail Chernoff bound: `(gaussianReal 0 v).real (Iic (-R)) ≤ m / 2`
  have hleft : (gaussianReal 0 v).real (Iic (-R)) ≤ m / 2 := by
    set s : ℝ := -(R / (v : ℝ))
    have hmarkov : Real.exp (R ^ 2 / (v : ℝ)) * (gaussianReal 0 v).real (Iic (-R)) ≤
        ∫ y, Real.exp (s * y) ∂(gaussianReal 0 v) := by
      have h1 : Real.exp (R ^ 2 / (v : ℝ)) * (gaussianReal 0 v).real (Iic (-R)) =
          ∫ _y in Iic (-R), Real.exp (R ^ 2 / (v : ℝ)) ∂(gaussianReal 0 v) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [h1]
      refine (setIntegral_mono_on (integrableOn_const (by simp)) (hint s).integrableOn
        measurableSet_Iic fun y hy ↦ Real.exp_le_exp.mpr ?_).trans ?_
      · have hneg : R ≤ -y := by linarith [show y ≤ -R from hy]
        have hsy : s * y = (R / (v : ℝ)) * (-y) := by dsimp only [s]; ring
        rw [hsy]
        calc R ^ 2 / (v : ℝ) = (R / (v : ℝ)) * R := by ring
          _ ≤ (R / (v : ℝ)) * (-y) := mul_le_mul_of_nonneg_left hneg (by positivity)
      · exact setIntegral_le_integral (hint s) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    rw [hmgf s] at hmarkov
    have hle : (gaussianReal 0 v).real (Iic (-R)) ≤
        Real.exp (s ^ 2 * (v : ℝ) / 2 - R ^ 2 / (v : ℝ)) := by
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact hmarkov
    have hexp_s : s ^ 2 * (v : ℝ) / 2 - R ^ 2 / (v : ℝ) = -(R ^ 2 / (2 * (v : ℝ))) := by
      dsimp only [s]; field_simp [hv_pos.ne']; ring
    rw [hexp_s, hexp_eq] at hle
    exact hle
  have hcdf_lo : cdf (gaussianReal 0 v) (-R) < t := by
    rw [cdf_eq_real]
    have hmt : m ≤ t := min_le_left _ _
    linarith
  have hcdf_hi : t < cdf (gaussianReal 0 v) R := by
    rw [cdf_eq_real]
    have hcompl : (gaussianReal 0 v).real (Iic R) = 1 - (gaussianReal 0 v).real (Ioi R) := by
      have h1 := probReal_compl_eq_one_sub (μ := gaussianReal 0 v) (s := Iic R) measurableSet_Iic
      rw [Set.compl_Iic] at h1
      linarith
    have hm1t : m ≤ 1 - t := min_le_right _ _
    linarith
  have hsand := quantile_sandwich_of_cdf_lt ht0 ht1 hcdf_lo hcdf_hi
  have hqu := Measure.quantile_le_upperQuantile (gaussianReal 0 v) ht0 ht1
  exact abs_le.mpr ⟨hsand.1, hqu.trans hsand.2⟩

/-- Point-mass lower bound at the all-plus sum `s = ∑ j, d j` under `radSumLaw k d`. -/
private lemma radSumLaw_singleton_ge {k : ℕ} (d : Fin k → ℝ) :
    (2 : ℝ)⁻¹ ^ k ≤ (radSumLaw k d).real {∑ j : Fin k, d j} := by
  have htrue : radSum k d (fun _ ↦ true) = ∑ j : Fin k, d j := by
    rw [radSum_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [radSign_true]
  have hsub : ({fun _ : Fin k ↦ true} : Set (Fin k → Bool)) ⊆
      (radSum k d) ⁻¹' {∑ j : Fin k, d j} := by
    intro b hb
    rw [Set.mem_singleton_iff] at hb
    rw [Set.mem_preimage, Set.mem_singleton_iff, hb, htrue]
  have hmeas_ge : ((2 : ℝ≥0∞) ^ k)⁻¹ ≤ (radSumLaw k d) {∑ j : Fin k, d j} := by
    rw [radSumLaw_def, Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
    calc ((2 : ℝ≥0∞) ^ k)⁻¹
        = (radUnifMeasure k) {fun _ : Fin k ↦ true} := by
          rw [radUnifMeasure_def, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]
      _ ≤ (radUnifMeasure k) ((radSum k d) ⁻¹' {∑ j : Fin k, d j}) := measure_mono hsub
  have hne : (radSumLaw k d) {∑ j : Fin k, d j} ≠ ⊤ := measure_ne_top _ _
  have hreal := ENNReal.toReal_mono hne hmeas_ge
  simpa [Measure.real, ENNReal.toReal_inv, ENNReal.toReal_pow, inv_pow] using hreal

/-- Elementary integral bound: `∫⁻ u in Ioo 0 1, (min u (1 - u)) ^ (-1/4) ≤ 4`. -/
private lemma lintegral_min_u_rpow_le :
    ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal ((min u (1 - u)) ^ (-(1 / 4 : ℝ))) ∂volume ≤
      ENNReal.ofReal 4 := by
  have hpt : ∀ u ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal ((min u (1 - u)) ^ (-(1 / 4 : ℝ))) ≤
        ENNReal.ofReal (u ^ (-(1 / 4 : ℝ))) + ENNReal.ofReal ((1 - u) ^ (-(1 / 4 : ℝ))) := by
    intro u hu
    rw [← ENNReal.ofReal_add (Real.rpow_nonneg hu.1.le _)
      (Real.rpow_nonneg (by linarith [hu.2]) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total u (1 - u) with h | h
    · rw [min_eq_left h]
      linarith [Real.rpow_nonneg (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u) (-(1 / 4 : ℝ))]
    · rw [min_eq_right h]
      linarith [Real.rpow_nonneg hu.1.le (-(1 / 4 : ℝ))]
  have hint_id : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 4 : ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hint_id_Ioc : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 / 4 : ℝ))) (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hint_id
  have hint_id_Ioo : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 / 4 : ℝ))) (Ioo 0 1) volume :=
    hint_id_Ioc.mono_set Ioo_subset_Ioc_self
  have hval_id : ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (u ^ (-(1 / 4 : ℝ))) ∂volume =
      ENNReal.ofReal (4 / 3) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_id_Ioo
      ((ae_restrict_iff' measurableSet_Ioo).mpr
        (ae_of_all _ fun u hu ↦ Real.rpow_nonneg hu.1.le _))]
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_rpow (Or.inl (by norm_num))]
    norm_num
  have hval_sub : ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - u) ^ (-(1 / 4 : ℝ))) ∂volume =
      ENNReal.ofReal (4 / 3) := by
    have hint_sub : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ (-(1 / 4 : ℝ))) volume 0 1 := by
      have := (hint_id.comp_sub_left 1).symm
      simpa using this
    have hint_sub_Ioo : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (-(1 / 4 : ℝ))) (Ioo 0 1) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hint_sub).mono_set
        Ioo_subset_Ioc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sub_Ioo
      ((ae_restrict_iff' measurableSet_Ioo).mpr
        (ae_of_all _ fun u hu ↦ Real.rpow_nonneg (by linarith [hu.2]) _))]
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ (-(1 / 4 : ℝ))) 1]
    simp only [sub_self, sub_zero]
    rw [integral_rpow (Or.inl (by norm_num))]
    norm_num
  have hmeas1 : Measurable (fun u : ℝ ↦ ENNReal.ofReal (u ^ (-(1 / 4 : ℝ)))) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  calc ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal ((min u (1 - u)) ^ (-(1 / 4 : ℝ))) ∂volume
      ≤ ∫⁻ u in Ioo (0 : ℝ) 1,
          (ENNReal.ofReal (u ^ (-(1 / 4 : ℝ))) +
            ENNReal.ofReal ((1 - u) ^ (-(1 / 4 : ℝ)))) ∂volume :=
        setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hpt)
    _ = (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (u ^ (-(1 / 4 : ℝ))) ∂volume) +
        (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - u) ^ (-(1 / 4 : ℝ))) ∂volume) :=
        lintegral_add_left hmeas1 _
    _ = ENNReal.ofReal (4 / 3) + ENNReal.ofReal (4 / 3) := by rw [hval_id, hval_sub]
    _ ≤ ENNReal.ofReal 4 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)

private lemma rad_pointwise_randCdf_bounds {k : ℕ} (d : Fin k → ℝ)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    min u (1 - u) * (2 : ℝ)⁻¹ ^ k ≤
      min (randCdf (radSumLaw k d) (∑ j : Fin k, d j) u)
        (1 - randCdf (radSumLaw k d) (∑ j : Fin k, d j) u) ∧
    0 < randCdf (radSumLaw k d) (∑ j : Fin k, d j) u ∧
    randCdf (radSumLaw k d) (∑ j : Fin k, d j) u < 1 := by
  set s : ℝ := ∑ j : Fin k, d j
  set μ : Measure ℝ := radSumLaw k d
  have hmass_ge : (2 : ℝ)⁻¹ ^ k ≤ μ.real {s} := radSumLaw_singleton_ge d
  have hmin_pos : 0 < min u (1 - u) := lt_min hu.1 (by linarith [hu.2])
  have hlo : min u (1 - u) * (2 : ℝ)⁻¹ ^ k ≤ randCdf μ s u := by
    rw [randCdf_def]
    have h1 : min u (1 - u) * (2 : ℝ)⁻¹ ^ k ≤ u * μ.real {s} :=
      mul_le_mul (min_le_left _ _) hmass_ge (by positivity) hu.1.le
    linarith [measureReal_nonneg (μ := μ) (s := Iio s)]
  have hhi : min u (1 - u) * (2 : ℝ)⁻¹ ^ k ≤ 1 - randCdf μ s u := by
    rw [randCdf_def]
    have hsplit := measureReal_Iic_eq_add_singleton μ s
    have hic_le : μ.real (Iic s) ≤ 1 := by rw [← cdf_eq_real]; exact cdf_le_one μ s
    have h1 : min u (1 - u) * (2 : ℝ)⁻¹ ^ k ≤ (1 - u) * μ.real {s} :=
      mul_le_mul (min_le_right _ _) hmass_ge (by positivity) (by linarith [hu.2])
    nlinarith
  have hmin_le := le_min hlo hhi
  have h1_sub : 0 < 1 - randCdf μ s u := lt_of_lt_of_le (by positivity) hhi
  exact ⟨hmin_le, lt_of_lt_of_le (by positivity) hlo, by linarith⟩

private lemma rad_pointwise_coarse_le {M : ℝ} {k : ℕ} (hk : 1 ≤ k)
    {d : Fin k → ℝ} (hd : ∀ j : Fin k, |d j| ≤ M)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1 / 4) :
    ∫⁻ u in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (Real.exp (lam *
          |(∑ j : Fin k, d j) -
            randGaussianQuantile (radSumLaw k d) (2 * k : ℕ) (∑ j : Fin k, d j) u|)) ∂volume ≤
      ENNReal.ofReal (4 * Real.exp (lam * (M + 4) * (k : ℝ))) := by
  set s : ℝ := ∑ j : Fin k, d j
  set μ : Measure ℝ := radSumLaw k d
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h2k_ne : ((2 * k : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs_le : |s| ≤ M * (k : ℝ) := by
    calc |s| ≤ ∑ j : Fin k, |d j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin k, M := Finset.sum_le_sum fun j _ ↦ hd j
      _ = M * (k : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hpt : ∀ u ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (Real.exp (lam * |s - randGaussianQuantile μ (2 * k : ℕ) s u|)) ≤
        ENNReal.ofReal (Real.exp (lam * (M + 4) * (k : ℝ))) *
          ENNReal.ofReal ((min u (1 - u)) ^ (-(1 / 4 : ℝ))) := by
    intro u hu
    obtain ⟨hmin_ge, ht0, ht1⟩ := rad_pointwise_randCdf_bounds d hu
    set t : ℝ := randCdf μ s u
    set L : ℝ := Real.log (1 / min u (1 - u))
    have hm_u_pos : 0 < min u (1 - u) := lt_min hu.1 (by linarith [hu.2])
    have hm_u_le1 : min u (1 - u) ≤ 1 := (min_le_left _ _).trans hu.2.le
    have hm_t_pos : 0 < min t (1 - t) := lt_min ht0 (by linarith)
    have hq_le := gaussianReal_quantile_abs_le h2k_ne ht0 ht1
    have hL_nn : 0 ≤ L := Real.log_nonneg (by rw [one_le_div hm_u_pos]; exact hm_u_le1)
    have hlog_le : Real.log (2 / min t (1 - t)) ≤ (k + 1 : ℝ) * Real.log 2 + L := by
      have hdiv : 2 / min t (1 - t) ≤ (2 : ℝ) ^ (k + 1) * (1 / min u (1 - u)) := by
        rw [div_le_iff₀ hm_t_pos]
        have h1 : (2 : ℝ) ^ (k + 1) * (1 / min u (1 - u)) * (min u (1 - u) * (2 : ℝ)⁻¹ ^ k) =
            2 := by
          rw [pow_succ, inv_pow]; field_simp [hm_u_pos.ne']
        calc (2 : ℝ) = (2 : ℝ) ^ (k + 1) * (1 / min u (1 - u)) *
              (min u (1 - u) * (2 : ℝ)⁻¹ ^ k) := h1.symm
          _ ≤ (2 : ℝ) ^ (k + 1) * (1 / min u (1 - u)) * min t (1 - t) :=
              mul_le_mul_of_nonneg_left hmin_ge (by positivity)
      calc Real.log (2 / min t (1 - t))
          ≤ Real.log ((2 : ℝ) ^ (k + 1) * (1 / min u (1 - u))) :=
            Real.log_le_log (by positivity) hdiv
        _ = Real.log ((2 : ℝ) ^ (k + 1)) + L := Real.log_mul (by positivity) (by positivity)
        _ = (k + 1 : ℝ) * Real.log 2 + L := by rw [Real.log_pow]; push_cast; ring
    have hlog2_lt : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hrad_le : 2 * (((2 * k : ℕ) : ℝ≥0) : ℝ) * Real.log (2 / min t (1 - t)) ≤
        (3 * (k : ℝ) + 2 * Real.sqrt ((k : ℝ) * L)) ^ 2 := by
      have h2k_eq : (((2 * k : ℕ) : ℝ≥0) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
      rw [h2k_eq]
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      have h1 : (k + 1 : ℝ) * Real.log 2 ≤ 2 * (k : ℝ) := by nlinarith
      have hsq : (2 * Real.sqrt ((k : ℝ) * L)) ^ 2 = 4 * (k : ℝ) * L := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hcross : 0 ≤ 12 * (k : ℝ) * Real.sqrt ((k : ℝ) * L) := by positivity
      calc 2 * (2 * (k : ℝ)) * Real.log (2 / min t (1 - t))
          ≤ 4 * (k : ℝ) * (2 * (k : ℝ) + L) := by nlinarith
        _ = 8 * (k : ℝ) ^ 2 + 4 * (k : ℝ) * L := by ring
        _ ≤ 9 * (k : ℝ) ^ 2 + 12 * (k : ℝ) * Real.sqrt ((k : ℝ) * L) +
            (2 * Real.sqrt ((k : ℝ) * L)) ^ 2 := by rw [hsq]; nlinarith
        _ = (3 * (k : ℝ) + 2 * Real.sqrt ((k : ℝ) * L)) ^ 2 := by ring
    have hq_coarse : |randGaussianQuantile μ (2 * k : ℕ) s u| ≤
        3 * (k : ℝ) + 2 * Real.sqrt ((k : ℝ) * L) := by
      rw [randGaussianQuantile_def]
      refine hq_le.trans ?_
      calc Real.sqrt (2 * (((2 * k : ℕ) : ℝ≥0) : ℝ) * Real.log (2 / min t (1 - t)))
          ≤ Real.sqrt ((3 * (k : ℝ) + 2 * Real.sqrt ((k : ℝ) * L)) ^ 2) :=
            Real.sqrt_le_sqrt hrad_le
        _ = 3 * (k : ℝ) + 2 * Real.sqrt ((k : ℝ) * L) := Real.sqrt_sq (by positivity)
    have hamgm : 2 * lam * Real.sqrt ((k : ℝ) * L) ≤ lam * (k : ℝ) + (1 / 4 : ℝ) * L := by
      set a : ℝ := 2 * lam * Real.sqrt (k : ℝ)
      set b : ℝ := (1 / 2 : ℝ) * Real.sqrt L
      have hab : 2 * a * b ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
      have hlhs : 2 * lam * Real.sqrt ((k : ℝ) * L) = 2 * a * b := by
        dsimp only [a, b]; rw [Real.sqrt_mul hk_pos.le L]; ring
      have ha2 : a ^ 2 = 4 * lam ^ 2 * (k : ℝ) := by
        dsimp only [a]; rw [mul_pow, mul_pow, Real.sq_sqrt hk_pos.le]; ring
      have hb2 : b ^ 2 = (1 / 4 : ℝ) * L := by
        dsimp only [b]; rw [mul_pow, Real.sq_sqrt hL_nn]; ring
      have h4lam : 4 * lam ^ 2 * (k : ℝ) ≤ lam * (k : ℝ) := by
        have : 4 * lam ^ 2 ≤ lam := by nlinarith
        exact mul_le_mul_of_nonneg_right this hk_pos.le
      rw [hlhs]; linarith
    have hexp_bound : lam * |s - randGaussianQuantile μ (2 * k : ℕ) s u| ≤
        lam * (M + 4) * (k : ℝ) + (1 / 4 : ℝ) * L := by
      have htri : |s - randGaussianQuantile μ (2 * k : ℕ) s u| ≤
          |s| + |randGaussianQuantile μ (2 * k : ℕ) s u| := abs_sub _ _
      have hsum : |s - randGaussianQuantile μ (2 * k : ℕ) s u| ≤
          (M + 3) * (k : ℝ) + 2 * Real.sqrt ((k : ℝ) * L) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsum hlam0
      linarith
    have hrpow_eq : Real.exp ((1 / 4 : ℝ) * L) = (min u (1 - u)) ^ (-(1 / 4 : ℝ)) := by
      dsimp only [L]
      rw [one_div (min u (1 - u)), Real.log_inv, mul_neg, ← neg_mul,
        Real.rpow_def_of_pos hm_u_pos, mul_comm]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← hrpow_eq, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp_bound)
  calc ∫⁻ u in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (Real.exp (lam * |s - randGaussianQuantile μ (2 * k : ℕ) s u|)) ∂volume
      ≤ ∫⁻ u in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (Real.exp (lam * (M + 4) * (k : ℝ))) *
            ENNReal.ofReal ((min u (1 - u)) ^ (-(1 / 4 : ℝ))) ∂volume :=
        setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hpt)
    _ = ENNReal.ofReal (Real.exp (lam * (M + 4) * (k : ℝ))) *
          ∫⁻ u in Ioo (0 : ℝ) 1,
            ENNReal.ofReal ((min u (1 - u)) ^ (-(1 / 4 : ℝ))) ∂volume :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (lam * (M + 4) * (k : ℝ))) * ENNReal.ofReal 4 :=
        mul_le_mul_of_nonneg_left lintegral_min_u_rpow_le bot_le
    _ = ENNReal.ofReal (4 * Real.exp (lam * (M + 4) * (k : ℝ))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

/-- Pure algebra helper for the good regime of `rad_pointwise_exp_moment_le`. -/
private lemma rad_good_algebra_le {D c₁' k V s yu Vr α : ℝ}
    (hD : 1 ≤ D) (hDc₁' : D * c₁' ≤ 1 / 4) (hk_pos : 0 < k)
    (hV_ge_k : k ≤ V) (hV_ge1 : 1 ≤ V) (hV_good : |V - 2 * k| ≤ k / 2)
    (hα_ge_half : 1 / 2 ≤ α) (hα_sub : |α - 1| ≤ |V - 2 * k| / (2 * k))
    (hyu_abs : |yu| ≤ c₁' * V) (hs_yu : |s - yu| ≤ D * (1 + yu ^ 2 / V))
    (hyu_eq : yu = α * Vr) :
    |s - Vr| ≤ (2 * D + 8 * D ^ 3) + (8 * D + 2) * (s ^ 2 + (V - 2 * k) ^ 2) / k := by
  have hV_pos : 0 < V := by linarith
  have hα_pos : 0 < α := by linarith
  have hyu_self : |yu| ≤ 2 * (|s| + D) := by
    have hquad : D * (yu ^ 2 / V) ≤ (1 / 4 : ℝ) * |yu| := by
      have h1 : yu ^ 2 = |yu| * |yu| := by rw [← sq, sq_abs]
      rw [h1, mul_div_assoc]
      have h2 : |yu| / V ≤ c₁' := by rw [div_le_iff₀ hV_pos]; exact hyu_abs
      calc D * (|yu| * (|yu| / V))
          = (D * (|yu| / V)) * |yu| := by ring
        _ ≤ (D * c₁') * |yu| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2 (by linarith)) (abs_nonneg _)
        _ ≤ (1 / 4 : ℝ) * |yu| := mul_le_mul_of_nonneg_right hDc₁' (abs_nonneg _)
    have htri : |yu| ≤ |s| + |s - yu| := by
      have := abs_sub_abs_le_abs_sub yu s
      rw [abs_sub_comm] at this; linarith
    have h3 : (3 / 4 : ℝ) * |yu| ≤ |s| + D := by
      linarith [show D * (1 + yu ^ 2 / V) = D + D * (yu ^ 2 / V) by ring]
    linarith [abs_nonneg s]
  have hs_yu_clean : |s - yu| ≤ (D + 8 * D ^ 3) + 8 * D * s ^ 2 / k := by
    have hyu_sq : yu ^ 2 ≤ 8 * (s ^ 2 + D ^ 2) := by
      have h1 : yu ^ 2 ≤ (2 * (|s| + D)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hyu_self 2
      have h2 : (|s| + D) ^ 2 ≤ 2 * (s ^ 2 + D ^ 2) := by
        have : 0 ≤ (|s| - D) ^ 2 := sq_nonneg _
        rw [sub_sq, sq_abs] at this
        rw [add_sq, sq_abs]; linarith
      nlinarith
    calc |s - yu| ≤ D + D * (yu ^ 2 / V) := by linarith
      _ ≤ D + D * (8 * (s ^ 2 + D ^ 2) / V) := by gcongr
      _ = D + 8 * D * D ^ 2 / V + 8 * D * s ^ 2 / V := by ring
      _ ≤ D + 8 * D ^ 3 / 1 + 8 * D * s ^ 2 / k := by
          have hterm1 : 8 * D * D ^ 2 / V ≤ 8 * D ^ 3 / 1 := by
            rw [show 8 * D * D ^ 2 = 8 * D ^ 3 by ring]
            exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hV_ge1
          have hterm2 : 8 * D * s ^ 2 / V ≤ 8 * D * s ^ 2 / k :=
            div_le_div_of_nonneg_left (by positivity) hk_pos hV_ge_k
          linarith
      _ = (D + 8 * D ^ 3) + 8 * D * s ^ 2 / k := by ring
  have hyu_Vr : |yu - Vr| ≤ D + (s ^ 2 + 2 * (V - 2 * k) ^ 2) / k := by
    have heq : yu - Vr = (α - 1) / α * yu := by
      rw [hyu_eq]; field_simp [hα_pos.ne']
    rw [heq, abs_mul, abs_div, abs_of_pos hα_pos]
    have hinv : |α - 1| / α ≤ |V - 2 * k| / k := by
      calc |α - 1| / α ≤ |α - 1| / (1 / 2) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hα_ge_half
        _ = 2 * |α - 1| := by ring
        _ ≤ 2 * (|V - 2 * k| / (2 * k)) := mul_le_mul_of_nonneg_left hα_sub (by norm_num)
        _ = |V - 2 * k| / k := by ring
    have hprod : |α - 1| / α * |yu| ≤ (|V - 2 * k| / k) * (2 * (|s| + D)) :=
      mul_le_mul hinv hyu_self (abs_nonneg _) (by positivity)
    have ham : 2 * |V - 2 * k| * |s| ≤ s ^ 2 + (V - 2 * k) ^ 2 := by
      have : 0 ≤ (|V - 2 * k| - |s|) ^ 2 := sq_nonneg _
      rw [sub_sq, sq_abs, sq_abs] at this; linarith
    have hDterm : 2 * D * |V - 2 * k| / k ≤ D := by
      rw [div_le_iff₀ hk_pos]
      have := mul_le_mul_of_nonneg_left hV_good (by positivity : (0 : ℝ) ≤ 2 * D)
      linarith
    calc |α - 1| / α * |yu|
        ≤ (|V - 2 * k| / k) * (2 * (|s| + D)) := hprod
      _ = (2 * |V - 2 * k| * |s|) / k + 2 * D * |V - 2 * k| / k := by ring
      _ ≤ (s ^ 2 + (V - 2 * k) ^ 2) / k + D := by
          have h1 : (2 * |V - 2 * k| * |s|) / k ≤ (s ^ 2 + (V - 2 * k) ^ 2) / k :=
            div_le_div_of_nonneg_right ham hk_pos.le
          linarith
      _ ≤ D + (s ^ 2 + 2 * (V - 2 * k) ^ 2) / k := by
          have h2 : (s ^ 2 + (V - 2 * k) ^ 2) / k ≤ (s ^ 2 + 2 * (V - 2 * k) ^ 2) / k := by
            refine div_le_div_of_nonneg_right ?_ hk_pos.le
            linarith [sq_nonneg (V - 2 * k)]
          linarith
  have htri : |s - Vr| ≤ |s - yu| + |yu - Vr| := by
    have heq : s - Vr = (s - yu) + (yu - Vr) := by ring
    rw [heq]; exact abs_add_le _ _
  calc |s - Vr| ≤ |s - yu| + |yu - Vr| := htri
    _ ≤ ((D + 8 * D ^ 3) + 8 * D * s ^ 2 / k) +
        (D + (s ^ 2 + 2 * (V - 2 * k) ^ 2) / k) := add_le_add hs_yu_clean hyu_Vr
    _ = (2 * D + 8 * D ^ 3) + ((8 * D + 1) * s ^ 2 + 2 * (V - 2 * k) ^ 2) / k := by ring
    _ ≤ (2 * D + 8 * D ^ 3) + (8 * D + 2) * (s ^ 2 + (V - 2 * k) ^ 2) / k := by
        have hnum : (8 * D + 1) * s ^ 2 + 2 * (V - 2 * k) ^ 2 ≤
            (8 * D + 2) * (s ^ 2 + (V - 2 * k) ^ 2) := by
          nlinarith [sq_nonneg s, sq_nonneg (V - 2 * k)]
        have hdiv := div_le_div_of_nonneg_right hnum hk_pos.le
        linarith

private lemma rad_pointwise_good_pt_le {c₁ D V₁ c₁' : ℝ}
    (hD : 1 ≤ D) (hV₁ : 1 ≤ V₁) (hc₁'_pos : 0 < c₁') (hc₁'_le_c₁ : c₁' ≤ c₁)
    (hDc₁' : D * c₁' ≤ 1 / 4)
    {k : ℕ} (hk : 1 ≤ k) {d : Fin k → ℝ}
    (hboth : V₁ ≤ ∑ j : Fin k, d j ^ 2 →
      ∀ {y : ℝ}, |y| ≤ c₁ * (∑ j : Fin k, d j ^ 2) →
        |(radSumLaw k d).quantile (cdf (gaussianReal 0 ⟨∑ j : Fin k, d j ^ 2,
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩) y) - y| ≤
          D * (1 + y ^ 2 / (∑ j : Fin k, d j ^ 2)) ∧
        |(radSumLaw k d).upperQuantile (cdf (gaussianReal 0 ⟨∑ j : Fin k, d j ^ 2,
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩) y) - y| ≤
          D * (1 + y ^ 2 / (∑ j : Fin k, d j ^ 2)))
    (hk_ge : max (2 * V₁) (8 * D / c₁') ≤ (k : ℝ))
    (hV_good : |(∑ j : Fin k, d j ^ 2) - 2 * (k : ℝ)| ≤ (k : ℝ) / 2)
    (hs_good : |∑ j : Fin k, d j| ≤ (c₁' / 2) * (k : ℝ))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    |(∑ j : Fin k, d j) -
        randGaussianQuantile (radSumLaw k d) (2 * k : ℕ) (∑ j : Fin k, d j) u| ≤
      (2 * D + 8 * D ^ 3) +
        (8 * D + 2) *
          ((∑ j : Fin k, d j) ^ 2 + ((∑ j : Fin k, d j ^ 2) - 2 * (k : ℝ)) ^ 2) / (k : ℝ) := by
  set s : ℝ := ∑ j : Fin k, d j
  set V : ℝ := ∑ j : Fin k, d j ^ 2
  set μ : Measure ℝ := radSumLaw k d
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h2k_ne : ((2 * k : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmass_pos : 0 < μ.real {s} := lt_of_lt_of_le (by positivity) (radSumLaw_singleton_ge d)
  have hV_lo : (3 / 2 : ℝ) * (k : ℝ) ≤ V := by linarith [(abs_le.mp hV_good).1]
  have hV_ge_V₁ : V₁ ≤ V := by
    have : 2 * V₁ ≤ (k : ℝ) := (le_max_left _ _).trans hk_ge
    linarith
  have hV_pos : 0 < V := by linarith
  set vNN : ℝ≥0 := ⟨V, hV_pos.le⟩
  have hv_ne : vNN ≠ 0 := by
    intro h0
    have : V = 0 := congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) h0
    linarith
  have _ : NullSingletonClass (gaussianReal 0 vNN) :=
    ⟨fun x ↦ by
      rw [gaussianReal_of_var_ne_zero 0 hv_ne, withDensity_apply _ (measurableSet_singleton x),
        Measure.restrict_singleton]
      simp⟩
  have hD_le : D ≤ (1 / 8 : ℝ) * c₁' * (k : ℝ) := by
    have hk8 : 8 * D / c₁' ≤ (k : ℝ) := (le_max_right _ _).trans hk_ge
    rw [div_le_iff₀ hc₁'_pos] at hk8
    linarith
  set α : ℝ := Real.sqrt (V / (2 * (k : ℝ)))
  have hα_ge_half : (1 / 2 : ℝ) ≤ α := by
    have h1 : (1 / 4 : ℝ) ≤ V / (2 * (k : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ α := Real.sqrt_le_sqrt h1
  have hα_pos : 0 < α := by linarith
  have hα_sub : |α - 1| ≤ |V - 2 * (k : ℝ)| / (2 * (k : ℝ)) := by
    have h1 : α - 1 = (V - 2 * (k : ℝ)) / (2 * (k : ℝ) * (α + 1)) := by
      have hα2 : α ^ 2 = V / (2 * (k : ℝ)) := Real.sq_sqrt (by positivity)
      rw [eq_div_iff (by positivity : 2 * (k : ℝ) * (α + 1) ≠ 0)]
      have hdiff : (α - 1) * (α + 1) = α ^ 2 - 1 := by ring
      calc (α - 1) * (2 * (k : ℝ) * (α + 1))
          = 2 * (k : ℝ) * ((α - 1) * (α + 1)) := by ring
        _ = 2 * (k : ℝ) * (V / (2 * (k : ℝ)) - 1) := by rw [hdiff, hα2]
        _ = V - 2 * (k : ℝ) := by field_simp [hk_pos.ne']
    rw [h1, abs_div, abs_of_pos (by positivity : 0 < 2 * (k : ℝ) * (α + 1))]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (le_mul_of_one_le_right (by positivity) (by linarith))
  have hcdf_scale (z : ℝ) :
      cdf (gaussianReal 0 (2 * k : ℕ)) z = cdf (gaussianReal 0 vNN) (α * z) := by
    refine cdf_gaussianReal_zero_scale h2k_ne hα_pos ?_ z
    dsimp only [α, vNN]
    push_cast
    exact Real.sq_sqrt (by positivity)
  have hmargin : |s| < c₁' * V - D * (1 + (c₁' * V) ^ 2 / V) := by
    have hsq : D * ((c₁' * V) ^ 2 / V) = (D * c₁') * (c₁' * V) := by
      field_simp [hV_pos.ne']
    have h1 : D * (1 + (c₁' * V) ^ 2 / V) ≤ D + (1 / 4 : ℝ) * (c₁' * V) := by
      rw [mul_add, mul_one, hsq]
      nlinarith [mul_le_mul_of_nonneg_right hDc₁' (by positivity : 0 ≤ c₁' * V)]
    have h2 : c₁' * (k : ℝ) ≤ (2 / 3 : ℝ) * (c₁' * V) := by nlinarith
    nlinarith
  have hpos_barrier : s < μ.quantile (cdf (gaussianReal 0 vNN) (c₁' * V)) := by
    have hb := (hboth hV_ge_V₁ (y := c₁' * V) (by
      rw [abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_right hc₁'_le_c₁ hV_pos.le)).1
    have hlo := (abs_le.mp hb).1
    linarith [le_abs_self s]
  have hneg_barrier : μ.upperQuantile (cdf (gaussianReal 0 vNN) (-(c₁' * V))) < s := by
    have hb := (hboth hV_ge_V₁ (y := -(c₁' * V)) (by
      rw [abs_neg, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_right hc₁'_le_c₁ hV_pos.le)).2
    have hhi := (abs_le.mp hb).2
    rw [neg_sq] at hhi
    linarith [neg_le_abs s]
  obtain ⟨_, ht0, ht1⟩ := rad_pointwise_randCdf_bounds d hu
  set t : ℝ := randCdf μ s u
  set Vr : ℝ := randGaussianQuantile μ (2 * k : ℕ) s u
  set yu : ℝ := (gaussianReal 0 vNN).quantile t
  have ht_lt_cdf : t < cdf μ s := by
    rw [show t = randCdf μ s u from rfl, randCdf_def, cdf_eq_real,
      measureReal_Iic_eq_add_singleton μ s]
    nlinarith [hu.2, hmass_pos]
  have hIio_lt_t : μ.real (Iio s) < t := by
    rw [show t = randCdf μ s u from rfl, randCdf_def]
    linarith [mul_pos hu.1 hmass_pos]
  have hyu_hi : yu ≤ c₁' * V := by
    have hΦ0 := TauCeti.Probability.cdf_gaussianReal_pos 0 hv_ne (c₁' * V)
    have hΦ1 := TauCeti.Probability.cdf_gaussianReal_lt_one 0 hv_ne (c₁' * V)
    have hcdf_lt : cdf μ s < cdf (gaussianReal 0 vNN) (c₁' * V) :=
      (Measure.lt_quantile_iff μ hΦ0 hΦ1).mp hpos_barrier
    exact (Measure.quantile_le_iff (gaussianReal 0 vNN) ht0 ht1).mpr
      (ht_lt_cdf.trans hcdf_lt).le
  have hyu_lo : -(c₁' * V) ≤ yu := by
    have hΦ1 := TauCeti.Probability.cdf_gaussianReal_lt_one 0 hv_ne (-(c₁' * V))
    set qneg : ℝ := μ.upperQuantile (cdf (gaussianReal 0 vNN) (-(c₁' * V)))
    set x₀ : ℝ := (qneg + s) / 2
    have hx₀_gt : qneg < x₀ := by dsimp only [x₀]; linarith
    have hx₀_lt : x₀ < s := by dsimp only [x₀]; linarith
    have hΦ_lt_cdf : cdf (gaussianReal 0 vNN) (-(c₁' * V)) < cdf μ x₀ :=
      Measure.lt_cdf_of_upperQuantile_lt μ hΦ1 hx₀_gt
    have hcdf_le_Iio : cdf μ x₀ ≤ μ.real (Iio s) := by
      rw [cdf_eq_real]
      exact measureReal_mono (Iic_subset_Iio.mpr hx₀_lt)
    exact ((Measure.lt_quantile_iff (gaussianReal 0 vNN) ht0 ht1).mpr
      (hΦ_lt_cdf.trans_le hcdf_le_Iio |>.trans hIio_lt_t)).le
  have hyu_abs : |yu| ≤ c₁' * V := abs_le.mpr ⟨hyu_lo, hyu_hi⟩
  have hyu_c₁ : |yu| ≤ c₁ * V := hyu_abs.trans (mul_le_mul_of_nonneg_right hc₁'_le_c₁ hV_pos.le)
  have hcdf_yu : cdf (gaussianReal 0 vNN) yu = t :=
    Measure.cdf_quantile_of_noAtoms (gaussianReal 0 vNN) ht0 ht1
  have hq_le_s : μ.quantile t ≤ s :=
    (Measure.quantile_le_iff μ ht0 ht1).mpr ht_lt_cdf.le
  have hs_le_uq : s ≤ μ.upperQuantile t := by
    by_contra hlt
    have hlt' : μ.upperQuantile t < s := not_le.mp hlt
    set x₀ : ℝ := (μ.upperQuantile t + s) / 2
    have h1 : t < cdf μ x₀ :=
      Measure.lt_cdf_of_upperQuantile_lt μ ht1 (by dsimp only [x₀]; linarith)
    have h2 : cdf μ x₀ ≤ μ.real (Iio s) := by
      rw [cdf_eq_real]
      exact measureReal_mono (Iic_subset_Iio.mpr (by dsimp only [x₀]; linarith))
    linarith
  have hdev_both := hboth hV_ge_V₁ hyu_c₁
  rw [hcdf_yu] at hdev_both
  have hs_yu : |s - yu| ≤ D * (1 + yu ^ 2 / V) := by
    have h1 := abs_le.mp hdev_both.1
    have h2 := abs_le.mp hdev_both.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hyu_eq : yu = α * Vr := by
    have hle1 : Vr ≤ yu / α := by
      refine (Measure.quantile_le_iff (gaussianReal 0 (2 * k : ℕ)) ht0 ht1).mpr ?_
      rw [hcdf_scale, mul_div_cancel₀ _ hα_pos.ne', hcdf_yu]
    have hle2 : yu / α ≤ Vr := by
      refine le_of_forall_lt fun z hz ↦ ?_
      refine (Measure.lt_quantile_iff (gaussianReal 0 (2 * k : ℕ)) ht0 ht1).mpr ?_
      rw [hcdf_scale]
      have hαz : α * z < yu := by
        have := (lt_div_iff₀ hα_pos).mp hz
        linarith
      exact (Measure.lt_quantile_iff (gaussianReal 0 vNN) ht0 ht1).mp hαz
    have hdiv : Vr = yu / α := le_antisymm hle1 hle2
    rw [hdiv, mul_div_cancel₀ _ hα_pos.ne']
  exact rad_good_algebra_le hD hDc₁' hk_pos (by linarith) (by linarith) hV_good
    hα_ge_half hα_sub hyu_abs hs_yu hyu_eq

/-- **Pointwise exponential-moment bound over randomization**: deterministic bound in `d`
over `u ∈ (0, 1)` for `randGaussianQuantile (radSumLaw k d) (2 * k : ℕ) (∑ j, d j) u`, valid for
every `k ≥ 1`, every `d : Fin k → ℝ` with `∀ j, |d j| ≤ M`, and every `0 ≤ lam ≤ 1 / 4`. -/
theorem rad_pointwise_exp_moment_le {M : ℝ} (hM : 1 ≤ M) :
    ∃ C₂ : ℝ, 1 ≤ C₂ ∧
      ∀ {k : ℕ}, 1 ≤ k → ∀ {d : Fin k → ℝ}, (∀ j : Fin k, |d j| ≤ M) →
        ∀ {lam : ℝ}, 0 ≤ lam → lam ≤ 1 / 4 →
          ∫⁻ u in Ioo (0 : ℝ) 1,
              ENNReal.ofReal (Real.exp (lam *
                |(∑ j : Fin k, d j) -
                  randGaussianQuantile (radSumLaw k d) (2 * k : ℕ) (∑ j : Fin k, d j) u|))
              ∂volume ≤
            ENNReal.ofReal (C₂ * Real.exp (C₂ * lam *
              ((∑ j : Fin k, d j) ^ 2 + ((∑ j : Fin k, d j ^ 2) - 2 * (k : ℝ)) ^ 2) /
                (k : ℝ))) := by
  obtain ⟨c₁, D, V₁, hc₁, hD, hV₁, hboth⟩ := rad_quantile_both_same_var_dev_le hM
  set c₁' : ℝ := min c₁ (1 / (4 * D))
  have hc₁'_pos : 0 < c₁' := lt_min hc₁ (by positivity)
  have hc₁'_le_c₁ : c₁' ≤ c₁ := min_le_left _ _
  have hDc₁' : D * c₁' ≤ 1 / 4 := by
    have h1 : c₁' ≤ 1 / (4 * D) := min_le_right _ _
    have hD_pos : 0 < D := by linarith
    have h2 : D * (1 / (4 * D)) = 1 / 4 := by field_simp [hD_pos.ne']
    nlinarith
  set k₀ : ℝ := max (2 * V₁) (8 * D / c₁')
  have hk₀_pos : 0 < k₀ := lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 * V₁) (le_max_left _ _)
  set C_sm : ℝ := 4 * Real.exp ((M + 4) * k₀ / 4)
  set C_good : ℝ := Real.exp ((2 * D + 8 * D ^ 3) / 4)
  set C₂ : ℝ := max (max (max 4 C_sm) C_good)
    (max (max (8 * D + 2) (4 * (M + 4))) (4 * (M + 4) / (c₁' / 2) ^ 2))
  have hC₂_ge4 : 4 ≤ C₂ :=
    (le_max_left 4 C_sm).trans ((le_max_left _ C_good).trans (le_max_left _ _))
  have hC₂_ge1 : 1 ≤ C₂ := by linarith
  have hC₂_sm : C_sm ≤ C₂ :=
    (le_max_right 4 C_sm).trans ((le_max_left _ C_good).trans (le_max_left _ _))
  have hC₂_good : C_good ≤ C₂ :=
    (le_max_right _ C_good).trans (le_max_left _ _)
  have hC₂_quad : 8 * D + 2 ≤ C₂ :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hC₂_var : 4 * (M + 4) ≤ C₂ :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hC₂_sum : 4 * (M + 4) / (c₁' / 2) ^ 2 ≤ C₂ :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C₂, hC₂_ge1, fun {k} hk {d} hd {lam} hlam0 hlam1 ↦ ?_⟩
  set s : ℝ := ∑ j : Fin k, d j
  set V : ℝ := ∑ j : Fin k, d j ^ 2
  set μ : Measure ℝ := radSumLaw k d
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcoarse :
      ∫⁻ u in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (Real.exp (lam * |s - randGaussianQuantile μ (2 * k : ℕ) s u|)) ∂volume ≤
        ENNReal.ofReal (4 * Real.exp (lam * (M + 4) * (k : ℝ))) :=
    rad_pointwise_coarse_le hk hd hlam0 hlam1
  -- Case 1: small `k < k₀`
  by_cases hk_sm : (k : ℝ) < k₀
  · refine hcoarse.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : 4 * Real.exp (lam * (M + 4) * (k : ℝ)) ≤ C_sm := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      calc lam * (M + 4) * (k : ℝ)
          ≤ (1 / 4 : ℝ) * (M + 4) * (k : ℝ) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hlam1 (by linarith)) hk_pos.le
        _ ≤ (1 / 4 : ℝ) * (M + 4) * k₀ :=
            mul_le_mul_of_nonneg_left hk_sm.le (by positivity)
        _ = (M + 4) * k₀ / 4 := by ring
    have hge1 : 1 ≤ Real.exp (C₂ * lam * (s ^ 2 + (V - 2 * (k : ℝ)) ^ 2) / (k : ℝ)) :=
      Real.one_le_exp (by positivity)
    calc 4 * Real.exp (lam * (M + 4) * (k : ℝ)) ≤ C_sm := h1
      _ ≤ C₂ := hC₂_sm
      _ = C₂ * 1 := (mul_one C₂).symm
      _ ≤ C₂ * Real.exp (C₂ * lam * (s ^ 2 + (V - 2 * (k : ℝ)) ^ 2) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hge1 (by linarith)
  -- Case 2: large variance mismatch `|V - 2 * k| > k / 2`
  · by_cases hV_bad : (k : ℝ) / 2 < |V - 2 * (k : ℝ)|
    · refine hcoarse.trans (ENNReal.ofReal_le_ofReal ?_)
      have hsq : (k : ℝ) ^ 2 / 4 ≤ (V - 2 * (k : ℝ)) ^ 2 := by
        have h1 : ((k : ℝ) / 2) ^ 2 ≤ |V - 2 * (k : ℝ)| ^ 2 :=
          pow_le_pow_left₀ (by positivity) hV_bad.le 2
        rw [sq_abs] at h1; linarith
      have hk_le : (k : ℝ) ≤ 4 * (V - 2 * (k : ℝ)) ^ 2 / (k : ℝ) := by
        rw [le_div_iff₀ hk_pos]; linarith
      have hexp_le : lam * (M + 4) * (k : ℝ) ≤
          C₂ * lam * (s ^ 2 + (V - 2 * (k : ℝ)) ^ 2) / (k : ℝ) := by
        calc lam * (M + 4) * (k : ℝ)
            ≤ lam * (M + 4) * (4 * (V - 2 * (k : ℝ)) ^ 2 / (k : ℝ)) :=
              mul_le_mul_of_nonneg_left hk_le (by positivity)
          _ = (4 * (M + 4)) * (lam * (V - 2 * (k : ℝ)) ^ 2 / (k : ℝ)) := by ring
          _ ≤ C₂ * (lam * (V - 2 * (k : ℝ)) ^ 2 / (k : ℝ)) :=
              mul_le_mul_of_nonneg_right hC₂_var (by positivity)
          _ = C₂ * lam * (V - 2 * (k : ℝ)) ^ 2 / (k : ℝ) := by ring
          _ ≤ C₂ * lam * (s ^ 2 + (V - 2 * (k : ℝ)) ^ 2) / (k : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ hk_pos.le
              refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg s)) (by positivity)
      exact mul_le_mul hC₂_ge4 (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by linarith)
    -- Case 3: large sum `|s| > (c₁' / 2) * k`
    · by_cases hs_bad : (c₁' / 2) * (k : ℝ) < |s|
      · refine hcoarse.trans (ENNReal.ofReal_le_ofReal ?_)
        have hsq : (c₁' / 2) ^ 2 * (k : ℝ) ^ 2 ≤ s ^ 2 := by
          have h1 : ((c₁' / 2) * (k : ℝ)) ^ 2 ≤ |s| ^ 2 :=
            pow_le_pow_left₀ (by positivity) hs_bad.le 2
          rw [mul_pow, sq_abs] at h1; exact h1
        have hk_le : (k : ℝ) ≤ (1 / (c₁' / 2) ^ 2) * s ^ 2 / (k : ℝ) := by
          rw [le_div_iff₀ hk_pos]
          have hc2 : 0 < (c₁' / 2) ^ 2 := by positivity
          calc (k : ℝ) * (k : ℝ) = (1 / (c₁' / 2) ^ 2) * ((c₁' / 2) ^ 2 * (k : ℝ) ^ 2) := by
                field_simp [hc2.ne']
            _ ≤ (1 / (c₁' / 2) ^ 2) * s ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
        have hexp_le : lam * (M + 4) * (k : ℝ) ≤
            C₂ * lam * (s ^ 2 + (V - 2 * (k : ℝ)) ^ 2) / (k : ℝ) := by
          have hC_s : (M + 4) / (c₁' / 2) ^ 2 ≤ C₂ := by
            have hnn : 0 ≤ (M + 4) / (c₁' / 2) ^ 2 := by positivity
            have h4 : 4 * ((M + 4) / (c₁' / 2) ^ 2) = 4 * (M + 4) / (c₁' / 2) ^ 2 := by ring
            linarith [hC₂_sum]
          calc lam * (M + 4) * (k : ℝ)
              ≤ lam * (M + 4) * ((1 / (c₁' / 2) ^ 2) * s ^ 2 / (k : ℝ)) :=
                mul_le_mul_of_nonneg_left hk_le (by positivity)
            _ = ((M + 4) / (c₁' / 2) ^ 2) * (lam * s ^ 2 / (k : ℝ)) := by ring
            _ ≤ C₂ * (lam * s ^ 2 / (k : ℝ)) :=
                mul_le_mul_of_nonneg_right hC_s (by positivity)
            _ = C₂ * lam * s ^ 2 / (k : ℝ) := by ring
            _ ≤ C₂ * lam * (s ^ 2 + (V - 2 * (k : ℝ)) ^ 2) / (k : ℝ) := by
                refine div_le_div_of_nonneg_right ?_ hk_pos.le
                refine mul_le_mul_of_nonneg_left
                  (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
        exact mul_le_mul hC₂_ge4 (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by linarith)
      -- Case 4 (Good regime): `k ≥ k₀`, `|V - 2 * k| ≤ k / 2`, `|s| ≤ (c₁' / 2) * k`
      · have hk_ge : k₀ ≤ (k : ℝ) := not_lt.mp hk_sm
        have hV_good : |V - 2 * (k : ℝ)| ≤ (k : ℝ) / 2 := not_lt.mp hV_bad
        have hs_good : |s| ≤ (c₁' / 2) * (k : ℝ) := not_lt.mp hs_bad
        have hconst_bound : ∀ u ∈ Ioo (0 : ℝ) 1,
            ENNReal.ofReal (Real.exp (lam * |s - randGaussianQuantile μ (2 * k : ℕ) s u|)) ≤
              ENNReal.ofReal (C₂ * Real.exp (C₂ * lam *
                (s ^ 2 + (V - 2 * (k : ℝ)) ^ 2) / (k : ℝ))) := by
          intro u hu
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := rad_pointwise_good_pt_le hD hV₁ hc₁'_pos hc₁'_le_c₁ hDc₁' hk
            (fun hV {_} hy ↦ hboth hd hV hy) hk_ge hV_good hs_good hu
          have hmul : lam * |s - randGaussianQuantile μ (2 * k : ℕ) s u| ≤
              (2 * D + 8 * D ^ 3) / 4 +
                C₂ * lam * (s ^ 2 + (V - 2 * (k : ℝ)) ^ 2) / (k : ℝ) := by
            have ha : lam * (2 * D + 8 * D ^ 3) ≤ (2 * D + 8 * D ^ 3) / 4 := by
              have hpos : 0 ≤ 2 * D + 8 * D ^ 3 := by positivity
              nlinarith
            have hb : lam * ((8 * D + 2) * (s ^ 2 + (V - 2 * (k : ℝ)) ^ 2) / (k : ℝ)) ≤
                C₂ * lam * (s ^ 2 + (V - 2 * (k : ℝ)) ^ 2) / (k : ℝ) := by
              have hnn : 0 ≤ lam * (s ^ 2 + (V - 2 * (k : ℝ)) ^ 2) / (k : ℝ) := by positivity
              calc lam * ((8 * D + 2) * (s ^ 2 + (V - 2 * (k : ℝ)) ^ 2) / (k : ℝ))
                  = (8 * D + 2) * (lam * (s ^ 2 + (V - 2 * (k : ℝ)) ^ 2) / (k : ℝ)) := by ring
                _ ≤ C₂ * (lam * (s ^ 2 + (V - 2 * (k : ℝ)) ^ 2) / (k : ℝ)) :=
                    mul_le_mul_of_nonneg_right hC₂_quad hnn
                _ = C₂ * lam * (s ^ 2 + (V - 2 * (k : ℝ)) ^ 2) / (k : ℝ) := by ring
            have hmul1 := mul_le_mul_of_nonneg_left h1 hlam0
            rw [mul_add] at hmul1
            linarith
          calc Real.exp (lam * |s - randGaussianQuantile μ (2 * k : ℕ) s u|)
              ≤ Real.exp ((2 * D + 8 * D ^ 3) / 4 +
                  C₂ * lam * (s ^ 2 + (V - 2 * (k : ℝ)) ^ 2) / (k : ℝ)) :=
                Real.exp_le_exp.mpr hmul
            _ = C_good * Real.exp (C₂ * lam * (s ^ 2 + (V - 2 * (k : ℝ)) ^ 2) / (k : ℝ)) := by
                rw [Real.exp_add]
            _ ≤ C₂ * Real.exp (C₂ * lam * (s ^ 2 + (V - 2 * (k : ℝ)) ^ 2) / (k : ℝ)) :=
                mul_le_mul_of_nonneg_right hC₂_good (Real.exp_pos _).le
        calc ∫⁻ u in Ioo (0 : ℝ) 1,
                ENNReal.ofReal (Real.exp (lam * |s - randGaussianQuantile μ (2 * k : ℕ) s u|))
                ∂volume
            ≤ ∫⁻ _u in Ioo (0 : ℝ) 1,
                ENNReal.ofReal (C₂ * Real.exp (C₂ * lam *
                  (s ^ 2 + (V - 2 * (k : ℝ)) ^ 2) / (k : ℝ))) ∂volume :=
              setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hconst_bound)
          _ = ENNReal.ofReal (C₂ * Real.exp (C₂ * lam *
                (s ^ 2 + (V - 2 * (k : ℝ)) ^ 2) / (k : ℝ))) * volume (Ioo (0 : ℝ) 1) := by
              rw [setLIntegral_const]
          _ = ENNReal.ofReal (C₂ * Real.exp (C₂ * lam *
                (s ^ 2 + (V - 2 * (k : ℝ)) ^ 2) / (k : ℝ))) := by
              rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]

end RadPointwiseExpMoment

end PaperLib.ProbabilityTheory
