/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Convex.LogConcave

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# One-Dimensional Log-Concave Weighted $L^1$ Poincaré Inequalities

This module develops the one-dimensional Payne–Weinberger / Acosta–Durán optimal weighted $L^1$
Poincaré inequality on bounded open intervals `(a, b) ⊂ ℝ` with respect to arbitrary positive
log-concave weights `w : ℝ → ℝ≥0∞` (`TauCeti.LogConcave w`).

## Main declarations

* `Real.inv_one_sub_exp_neg_add_inv_exp_sub_one_ge`: hyperbolic exponential lower bound
  `4 / (x + y) ≤ 1 / (1 - exp (-x)) + 1 / (exp y - 1)` for `0 < x` and `0 < y`.
* `TauCeti.LogConcave.concaveOn_log_toReal`, `TauCeti.LogConcave.continuousOn_toReal_Ioo`,
  `TauCeti.LogConcave.exists_forall_Ioo_toReal_le_mul_exp`,
  `TauCeti.LogConcave.exists_forall_Ioo_toReal_le`, `TauCeti.LogConcave.iSup_Ioo_ne_top`,
  `TauCeti.LogConcave.integrableOn_toReal_Ioo_and_pos`: concavity of `log ∘ toReal`, continuity,
  supporting exponential majorants, and automatic boundedness/integrability of positive finite
  log-concave weights on `(a, b)`.
* `MeasureTheory.two_mul_setLIntegral_Ioo_mul_le_of_logConcave`,
  `MeasureTheory.two_mul_setIntegral_Ioo_mul_le_of_logConcave`: split-interval product inequality
  `2 * (∫_a^τ w) * (∫_τ^b w) ≤ ((b - a) / 2) * w τ * (∫_a^b w)` in `ℝ≥0∞` and `ℝ`.
* `MeasureTheory.setIntegral_Ioo_abs_mul_le_half_sub_of_logConcave`,
  `MeasureTheory.setIntegral_Ioo_abs_mul_le_half_sub_of_logConcave_of_iSup_ne_top`,
  `MeasureTheory.setIntegral_Ioo_abs_mul_le_half_sub_of_logConcave_of_support`,
  `MeasureTheory.setIntegral_Ioo_abs_sub_avg_mul_le_half_sub_of_logConcave`: one-dimensional
  log-concave weighted $L^1$ Poincaré inequality in zero-mean and weighted-average forms.
* `MeasureTheory.exists_logConcave_Ioo_weighted_poincare_pos`,
  `MeasureTheory.not_forall_contDiff_Ioo_poincare_of_lt_half`: exponential positive witness and
  sharpness of the constant `1 / 2` on `C^1(ℝ)`.

## References

* William Ford, *Quantitative Stability, Coercivity and Uniqueness of Optimal Transport Plans*,
  arXiv:2609.35574 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Filter TauCeti
open scoped ENNReal Topology

namespace Real

/-! ### Hyperbolic exponential lower bound -/

/-- Auxiliary monotonicity bound `e ^ (2 * z) - 1 ≤ z * (e ^ (2 * z) + 1)` for `0 ≤ z`. -/
private theorem exp_two_mul_sub_one_le_mul_exp_two_mul_add_one {z : ℝ} (hz : 0 ≤ z) :
    Real.exp (2 * z) - 1 ≤ z * (Real.exp (2 * z) + 1) := by
  let φ : ℝ → ℝ := fun t ↦ t * (Real.exp (2 * t) + 1) - (Real.exp (2 * t) - 1)
  have hderiv : ∀ t : ℝ, HasDerivAt φ ((2 * t - 1) * Real.exp (2 * t) + 1) t := fun t ↦ by
    have he0 : HasDerivAt (fun s : ℝ ↦ 2 * s) (2 * 1) t := (hasDerivAt_id t).const_mul 2
    have he : HasDerivAt (fun s ↦ Real.exp (2 * s)) (Real.exp (2 * t) * (2 * 1)) t :=
      (Real.hasDerivAt_exp (2 * t)).comp t he0
    have h1 : HasDerivAt (fun s ↦ s * (Real.exp (2 * s) + 1))
        (1 * (Real.exp (2 * t) + 1) + t * (Real.exp (2 * t) * (2 * 1))) t :=
      (hasDerivAt_id t).mul (he.add_const 1)
    have h2 : HasDerivAt (fun s ↦ Real.exp (2 * s) - 1) (Real.exp (2 * t) * (2 * 1)) t :=
      he.sub_const 1
    exact (h1.sub h2).congr_deriv (by ring)
  have hφ_nonneg : ∀ t : ℝ, 0 ≤ deriv φ t := fun t ↦ by
    rw [(hderiv t).deriv]
    have hle : 1 - 2 * t ≤ Real.exp (-2 * t) := by
      linarith [Real.add_one_le_exp (-2 * t)]
    have hmul : (1 - 2 * t) * Real.exp (2 * t) ≤ 1 := by
      calc (1 - 2 * t) * Real.exp (2 * t)
          ≤ Real.exp (-2 * t) * Real.exp (2 * t) :=
            mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    linarith
  have hmono : Monotone φ :=
    monotone_of_deriv_nonneg (fun t ↦ (hderiv t).differentiableAt) hφ_nonneg
  have h0 : φ 0 ≤ φ z := hmono hz
  simp only [φ, zero_mul, mul_zero, Real.exp_zero, sub_self] at h0
  linarith

/-- **Hyperbolic exponential lower bound.** For all `x > 0` and `y > 0`,
`4 / (x + y) ≤ 1 / (1 - exp (-x)) + 1 / (exp y - 1)`. -/
theorem inv_one_sub_exp_neg_add_inv_exp_sub_one_ge {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    4 / (x + y) ≤ 1 / (1 - Real.exp (-x)) + 1 / (Real.exp y - 1) := by
  set a := Real.exp (x / 2)
  set b := Real.exp (y / 2)
  have ha1 : 1 < a := Real.one_lt_exp_iff.2 (by linarith)
  have hb1 : 1 < b := Real.one_lt_exp_iff.2 (by linarith)
  have ha2 : a ^ 2 = Real.exp x := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have hb2 : b ^ 2 = Real.exp y := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have hab1 : 1 < a * b := one_lt_mul_of_lt_of_le ha1 hb1.le
  have hex_pos : 0 < Real.exp x - 1 := by linarith [Real.one_lt_exp_iff.2 hx]
  have h1_neg : 0 < 1 - Real.exp (-x) := by
    have : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have hid : 1 / (1 - Real.exp (-x)) = 1 + 1 / (Real.exp x - 1) := by
    have hprod : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp [h1_neg.ne', hex_pos.ne']
    linarith
  have hconv : 2 / (a * b - 1) ≤ 1 / (a ^ 2 - 1) + 1 / (b ^ 2 - 1) := by
    have ha2_pos : 0 < a ^ 2 - 1 := by nlinarith
    have hb2_pos : 0 < b ^ 2 - 1 := by nlinarith
    have hab_pos : 0 < a * b - 1 := sub_pos.2 hab1
    rw [div_add_div _ _ ha2_pos.ne' hb2_pos.ne', div_le_div_iff₀ hab_pos (mul_pos ha2_pos hb2_pos)]
    have hdiff : (1 * (b ^ 2 - 1) + (a ^ 2 - 1) * 1) * (a * b - 1) -
        2 * ((a ^ 2 - 1) * (b ^ 2 - 1)) = (a * b + 1) * (a - b) ^ 2 := by ring
    have hnn : 0 ≤ (a * b + 1) * (a - b) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  set z := (x + y) / 4
  have hz : 0 < z := by positivity
  have hab_exp : a * b = Real.exp (2 * z) := by
    simp only [a, b, z, ← Real.exp_add]
    congr 1
    ring
  have hcoth : 1 / z ≤ 1 + 2 / (Real.exp (2 * z) - 1) := by
    have hz2 : 0 < 2 * z := by linarith
    have he2z : 0 < Real.exp (2 * z) - 1 := by linarith [Real.one_lt_exp_iff.2 hz2]
    have hphi := exp_two_mul_sub_one_le_mul_exp_two_mul_add_one hz.le
    rw [one_add_div he2z.ne', div_le_div_iff₀ hz he2z]
    linarith
  have h4z : 4 / (x + y) = 1 / z := by
    simp only [z]
    field_simp [(by linarith : x + y ≠ 0)]
  rw [hid, ← ha2, ← hb2, h4z]
  linarith [hab_exp ▸ hconv]

end Real

/-! ### Regularity and supporting slopes of log-concave weights on open intervals -/

namespace TauCeti.LogConcave

/-- If `w : E → ℝ≥0∞` is log-concave and positive and finite on a convex set `s`, then
`x ↦ Real.log (w x).toReal` is concave on `s`. -/
theorem concaveOn_log_toReal {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {w : E → ℝ≥0∞} (hw : LogConcave w) {s : Set E} (hs : Convex ℝ s)
    (h0 : ∀ x ∈ s, w x ≠ 0) (htop : ∀ x ∈ s, w x ≠ ⊤) :
    ConcaveOn ℝ s (fun x ↦ Real.log (w x).toReal) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hwx : 0 < (w x).toReal := ENNReal.toReal_pos (h0 x hx) (htop x hx)
  have hwy : 0 < (w y).toReal := ENNReal.toReal_pos (h0 y hy) (htop y hy)
  have hwz_mem : a • x + b • y ∈ s := hs hx hy ha hb hab
  have hwz_top : w (a • x + b • y) ≠ ⊤ := htop _ hwz_mem
  have hineq := hw.rpow_mul_rpow_le (x := x) (y := y) ha hb hab
  have hprod_eq : (w x ^ a * w y ^ b).toReal = (w x).toReal ^ a * (w y).toReal ^ b := by
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow]
  have hprod_top : w x ^ a * w y ^ b ≠ ⊤ := ne_top_of_le_ne_top hwz_top hineq
  have htoReal : (w x).toReal ^ a * (w y).toReal ^ b ≤ (w (a • x + b • y)).toReal := by
    rw [← hprod_eq]
    exact (ENNReal.toReal_le_toReal hprod_top hwz_top).2 hineq
  have hpos_prod : 0 < (w x).toReal ^ a * (w y).toReal ^ b :=
    mul_pos (Real.rpow_pos_of_pos hwx a) (Real.rpow_pos_of_pos hwy b)
  calc a • Real.log (w x).toReal + b • Real.log (w y).toReal
      = Real.log ((w x).toReal ^ a * (w y).toReal ^ b) := by
        rw [Real.log_mul (Real.rpow_pos_of_pos hwx a).ne' (Real.rpow_pos_of_pos hwy b).ne',
          Real.log_rpow hwx, Real.log_rpow hwy, smul_eq_mul, smul_eq_mul]
    _ ≤ Real.log (w (a • x + b • y)).toReal := Real.log_le_log hpos_prod htoReal

/-- A concave real function on an open interval `(a, b)` admits a supporting affine majorant at
every interior point `τ ∈ (a, b)`. -/
private theorem exists_forall_Ioo_le_add_mul_of_concaveOn {a b τ : ℝ} (hτ : τ ∈ Ioo a b)
    {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Ioo a b) g) :
    ∃ α : ℝ, ∀ t ∈ Ioo a b, g t ≤ g τ + α * (t - τ) := by
  let S : Set ℝ := (fun y ↦ (g y - g τ) / (y - τ)) '' Ioo τ b
  have hmidR : (τ + b) / 2 ∈ Ioo τ b := ⟨by linarith [hτ.2], by linarith [hτ.2]⟩
  have hmidL : (a + τ) / 2 ∈ Ioo a τ := ⟨by linarith [hτ.1], by linarith [hτ.1]⟩
  have hS_ne : S.Nonempty := ⟨_, ⟨(τ + b) / 2, hmidR, rfl⟩⟩
  have hslope : ∀ x ∈ Ioo a τ, ∀ y ∈ Ioo τ b, (g y - g τ) / (y - τ) ≤ (g τ - g x) / (τ - x) :=
    fun x hx y hy ↦ hg.slope_anti_adjacent ⟨hx.1, hx.2.trans hτ.2⟩ ⟨hτ.1.trans hy.1, hy.2⟩ hx.2 hy.1
  have hS_bdd : BddAbove S := by
    refine ⟨(g τ - g ((a + τ) / 2)) / (τ - (a + τ) / 2), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hslope _ hmidL y hy
  refine ⟨sSup S, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t τ with htlt | rfl | htgt
  · have hub : sSup S ≤ (g τ - g t) / (τ - t) := by
      refine csSup_le hS_ne ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hslope t ⟨ht.1, htlt⟩ y hy
    have hpos : 0 < τ - t := sub_pos.2 htlt
    have hmul := (le_div_iff₀ hpos).1 hub
    linarith
  · simp
  · have hmem : (g t - g τ) / (t - τ) ≤ sSup S := le_csSup hS_bdd ⟨t, ⟨htgt, ht.2⟩, rfl⟩
    have hpos : 0 < t - τ := sub_pos.2 htgt
    have hmul := (div_le_iff₀ hpos).1 hmem
    linarith

/-- A log-concave weight `w : ℝ → ℝ≥0∞` positive and finite on `(a, b)` is continuous in real
values on `(a, b)`. -/
theorem continuousOn_toReal_Ioo {a b : ℝ} {w : ℝ → ℝ≥0∞} (hw : LogConcave w)
    (h0 : ∀ t ∈ Ioo a b, w t ≠ 0) (htop : ∀ t ∈ Ioo a b, w t ≠ ⊤) :
    ContinuousOn (fun t ↦ (w t).toReal) (Ioo a b) := by
  have hg : ContinuousOn (fun t ↦ Real.log (w t).toReal) (Ioo a b) :=
    (hw.concaveOn_log_toReal (convex_Ioo a b) h0 htop).continuousOn isOpen_Ioo
  refine (Real.continuous_exp.comp_continuousOn hg).congr fun t ht ↦ ?_
  exact (Real.exp_log (ENNReal.toReal_pos (h0 t ht) (htop t ht))).symm

/-- Supporting exponential majorant for a positive finite log-concave weight on `(a, b)`. -/
theorem exists_forall_Ioo_toReal_le_mul_exp {a b τ : ℝ} (hτ : τ ∈ Ioo a b)
    {w : ℝ → ℝ≥0∞} (hw : LogConcave w)
    (h0 : ∀ t ∈ Ioo a b, w t ≠ 0) (htop : ∀ t ∈ Ioo a b, w t ≠ ⊤) :
    ∃ α : ℝ, ∀ t ∈ Ioo a b, (w t).toReal ≤ (w τ).toReal * Real.exp (α * (t - τ)) := by
  have hg := hw.concaveOn_log_toReal (convex_Ioo a b) h0 htop
  obtain ⟨α, hα⟩ := exists_forall_Ioo_le_add_mul_of_concaveOn hτ hg
  refine ⟨α, fun t ht ↦ ?_⟩
  have hwt : 0 < (w t).toReal := ENNReal.toReal_pos (h0 t ht) (htop t ht)
  have hwτ : 0 < (w τ).toReal := ENNReal.toReal_pos (h0 τ hτ) (htop τ hτ)
  calc (w t).toReal = Real.exp (Real.log (w t).toReal) := (Real.exp_log hwt).symm
    _ ≤ Real.exp (Real.log (w τ).toReal + α * (t - τ)) := Real.exp_le_exp.2 (hα t ht)
    _ = (w τ).toReal * Real.exp (α * (t - τ)) := by rw [Real.exp_add, Real.exp_log hwτ]

/-- A log-concave weight `w : ℝ → ℝ≥0∞` positive and finite on `(a, b)` is automatically bounded
above on `(a, b)`. -/
theorem exists_forall_Ioo_toReal_le {a b : ℝ} {w : ℝ → ℝ≥0∞} (hw : LogConcave w)
    (h0 : ∀ t ∈ Ioo a b, w t ≠ 0) (htop : ∀ t ∈ Ioo a b, w t ≠ ⊤) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioo a b, (w t).toReal ≤ B := by
  rcases le_or_gt b a with hba | hab
  · exact ⟨0, le_rfl, fun t ht ↦ (lt_irrefl a ((ht.1.trans ht.2).trans_le hba)).elim⟩
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨α, hα⟩ := hw.exists_forall_Ioo_toReal_le_mul_exp hmid h0 htop
  refine ⟨(w ((a + b) / 2)).toReal * Real.exp (|α| * (b - a)), by positivity, fun t ht ↦ ?_⟩
  refine (hα t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ENNReal.toReal_nonneg)
  calc α * (t - (a + b) / 2) ≤ |α * (t - (a + b) / 2)| := le_abs_self _
    _ = |α| * |t - (a + b) / 2| := abs_mul _ _
    _ ≤ |α| * (b - a) := by
        gcongr
        rw [abs_le]
        exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩

/-- A log-concave weight `w : ℝ → ℝ≥0∞` positive and finite on `(a, b)` has finite supremum on
`(a, b)`. -/
theorem iSup_Ioo_ne_top {a b : ℝ} {w : ℝ → ℝ≥0∞} (hw : LogConcave w)
    (h0 : ∀ t ∈ Ioo a b, w t ≠ 0) (htop : ∀ t ∈ Ioo a b, w t ≠ ⊤) :
    (⨆ t ∈ Ioo a b, w t) ≠ ⊤ := by
  obtain ⟨B, _, hB⟩ := hw.exists_forall_Ioo_toReal_le h0 htop
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal B) ENNReal.ofReal_ne_top
    (iSup₂_le fun t ht ↦ ?_)
  rw [← ENNReal.ofReal_toReal (htop t ht)]
  exact ENNReal.ofReal_le_ofReal (hB t ht)

/-- A log-concave weight positive and finite on `(a, b)` (`a < b`) is integrable on `(a, b)` with
strictly positive integral. -/
theorem integrableOn_toReal_Ioo_and_pos {a b : ℝ} (hab : a < b) {w : ℝ → ℝ≥0∞}
    (hw : LogConcave w) (h0 : ∀ t ∈ Ioo a b, w t ≠ 0) (htop : ∀ t ∈ Ioo a b, w t ≠ ⊤) :
    IntegrableOn (fun t ↦ (w t).toReal) (Ioo a b) volume ∧
      0 < ∫ t in Ioo a b, (w t).toReal := by
  obtain ⟨B, _, hB⟩ := hw.exists_forall_Ioo_toReal_le h0 htop
  have hcont := hw.continuousOn_toReal_Ioo h0 htop
  have hint : IntegrableOn (fun t ↦ (w t).toReal) (Ioo a b) volume := by
    refine IntegrableOn.of_bound measure_Ioo_lt_top
      (hcont.aestronglyMeasurable measurableSet_Ioo) B ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact hB t ht
  refine ⟨hint, ?_⟩
  let x₁ : ℝ := (2 * a + b) / 3
  let x₂ : ℝ := (a + 2 * b) / 3
  have hx₁ : x₁ ∈ Ioo a b := ⟨by dsimp [x₁]; linarith, by dsimp [x₁]; linarith⟩
  have hx₂ : x₂ ∈ Ioo a b := ⟨by dsimp [x₂]; linarith, by dsimp [x₂]; linarith⟩
  have hx12 : x₁ < x₂ := by dsimp [x₁, x₂]; linarith
  have hsub : Icc x₁ x₂ ⊆ Ioo a b := fun t ht ↦ ⟨hx₁.1.trans_le ht.1, ht.2.trans_lt hx₂.2⟩
  let m : ℝ := min (w x₁).toReal (w x₂).toReal
  have hm_pos : 0 < m := lt_min (ENNReal.toReal_pos (h0 x₁ hx₁) (htop x₁ hx₁))
    (ENNReal.toReal_pos (h0 x₂ hx₂) (htop x₂ hx₂))
  have hm_le : ∀ t ∈ Icc x₁ x₂, m ≤ (w t).toReal := fun t ht ↦ by
    have ha_nn : 0 ≤ (x₂ - t) / (x₂ - x₁) := div_nonneg (sub_nonneg.2 ht.2) (sub_pos.2 hx12).le
    have hb_nn : 0 ≤ (t - x₁) / (x₂ - x₁) := div_nonneg (sub_nonneg.2 ht.1) (sub_pos.2 hx12).le
    have hab_sum : (x₂ - t) / (x₂ - x₁) + (t - x₁) / (x₂ - x₁) = 1 := by
      field_simp [(sub_pos.2 hx12).ne']
      ring
    have hcomb : ((x₂ - t) / (x₂ - x₁)) • x₁ + ((t - x₁) / (x₂ - x₁)) • x₂ = t := by
      simp only [smul_eq_mul]
      field_simp [(sub_pos.2 hx12).ne']
      ring
    have hmin_enn := hw.ge_on_segment' (x := x₁) (y := x₂) ha_nn hb_nn hab_sum
    rw [hcomb] at hmin_enn
    have hmin_fin : min (w x₁) (w x₂) ≠ ⊤ := ne_top_of_le_ne_top (htop x₁ hx₁) (min_le_left _ _)
    have htr := (ENNReal.toReal_le_toReal hmin_fin (htop t (hsub ht))).2 hmin_enn
    rcases le_total (w x₁) (w x₂) with hle | hle
    · rw [min_eq_left hle] at htr
      exact (min_le_left _ _).trans htr
    · rw [min_eq_right hle] at htr
      exact (min_le_right _ _).trans htr
  have hint_sub : IntegrableOn (fun t ↦ (w t).toReal) (Icc x₁ x₂) volume := hint.mono_set hsub
  calc 0 < m * (x₂ - x₁) := mul_pos hm_pos (sub_pos.2 hx12)
    _ = ∫ _ in Icc x₁ x₂, m := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le hx12.le, smul_eq_mul, mul_comm]
    _ ≤ ∫ t in Icc x₁ x₂, (w t).toReal :=
        setIntegral_mono_on (integrableOn_const (by simp)) hint_sub measurableSet_Icc hm_le
    _ ≤ ∫ t in Ioo a b, (w t).toReal :=
        setIntegral_mono_set hint (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) hsub.eventuallySubset

end TauCeti.LogConcave

namespace MeasureTheory

/-- A continuous function on `ℝ` is integrable on every bounded open interval `(a, b)`. -/
private theorem integrableOn_Ioo_of_continuous {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (Ioo a b) volume :=
  hf.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self

/-! ### Split-interval product inequality -/

/-- Integral of `s ↦ exp (α * (s - τ))` over `(a, τ)` for `α ≠ 0` and `a < τ`. -/
private theorem setIntegral_Ioo_exp_mul_sub_left {a τ α : ℝ} (haτ : a < τ) (hα : α ≠ 0) :
    ∫ s in Ioo a τ, Real.exp (α * (s - τ)) = (1 - Real.exp (-α * (τ - a))) / α := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le haτ.le]
  let F : ℝ → ℝ := fun s ↦ Real.exp (α * (s - τ)) / α
  have hderiv : ∀ s ∈ uIcc a τ, HasDerivAt F (Real.exp (α * (s - τ))) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun u ↦ α * (u - τ)) α s := by
      simpa using ((hasDerivAt_id s).sub_const τ).const_mul α
    have h2 : HasDerivAt (fun u ↦ Real.exp (α * (u - τ))) (Real.exp (α * (s - τ)) * α) s :=
      (Real.hasDerivAt_exp _).comp s h1
    exact (h2.div_const α).congr_deriv (mul_div_cancel_right₀ _ hα)
  have hcont : Continuous fun s ↦ Real.exp (α * (s - τ)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a τ)]
  simp only [F, sub_self, mul_zero, Real.exp_zero]
  rw [div_sub_div_same]
  congr 2
  ring_nf

/-- Integral of `s ↦ exp (α * (s - τ))` over `(τ, b)` for `α ≠ 0` and `τ < b`. -/
private theorem setIntegral_Ioo_exp_mul_sub_right {τ b α : ℝ} (hτb : τ < b) (hα : α ≠ 0) :
    ∫ s in Ioo τ b, Real.exp (α * (s - τ)) = (Real.exp (α * (b - τ)) - 1) / α := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτb.le]
  let F : ℝ → ℝ := fun s ↦ Real.exp (α * (s - τ)) / α
  have hderiv : ∀ s ∈ uIcc τ b, HasDerivAt F (Real.exp (α * (s - τ))) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun u ↦ α * (u - τ)) α s := by
      simpa using ((hasDerivAt_id s).sub_const τ).const_mul α
    have h2 : HasDerivAt (fun u ↦ Real.exp (α * (u - τ))) (Real.exp (α * (s - τ)) * α) s :=
      (Real.hasDerivAt_exp _).comp s h1
    exact (h2.div_const α).congr_deriv (mul_div_cancel_right₀ _ hα)
  have hcont : Continuous fun s ↦ Real.exp (α * (s - τ)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable τ b)]
  simp only [F, sub_self, mul_zero, Real.exp_zero]
  rw [div_sub_div_same]

/-- **Log-concave split-interval product inequality (real Bochner-integral form).** For `a < b`,
`τ ∈ (a, b)`, and a log-concave weight `w : ℝ → ℝ≥0∞` positive and finite on `(a, b)`,
`2 * (∫_a^τ w) * (∫_τ^b w) ≤ ((b - a) / 2) * w τ * (∫_a^b w)`. -/
theorem two_mul_setIntegral_Ioo_mul_le_of_logConcave {a b τ : ℝ} (hτ : τ ∈ Ioo a b)
    {w : ℝ → ℝ≥0∞} (hw : LogConcave w)
    (h0 : ∀ t ∈ Ioo a b, w t ≠ 0) (htop : ∀ t ∈ Ioo a b, w t ≠ ⊤) :
    2 * (∫ s in Ioo a τ, (w s).toReal) * (∫ s in Ioo τ b, (w s).toReal) ≤
      (b - a) / 2 * (w τ).toReal * ∫ s in Ioo a b, (w s).toReal := by
  have hab : a < b := hτ.1.trans hτ.2
  have hsubL : Ioo a τ ⊆ Ioo a b := fun s hs ↦ ⟨hs.1, hs.2.trans hτ.2⟩
  have hsubR : Ioo τ b ⊆ Ioo a b := fun s hs ↦ ⟨hτ.1.trans hs.1, hs.2⟩
  obtain ⟨hintL, hA_pos⟩ := hw.integrableOn_toReal_Ioo_and_pos hτ.1
    (fun s hs ↦ h0 s (hsubL hs)) (fun s hs ↦ htop s (hsubL hs))
  obtain ⟨hintR, hB_pos⟩ := hw.integrableOn_toReal_Ioo_and_pos hτ.2
    (fun s hs ↦ h0 s (hsubR hs)) (fun s hs ↦ htop s (hsubR hs))
  let A : ℝ := ∫ s in Ioo a τ, (w s).toReal
  let B : ℝ := ∫ s in Ioo τ b, (w s).toReal
  have hAB_sum : ∫ s in Ioo a b, (w s).toReal = A + B := by
    have h1 : IntervalIntegrable (fun s ↦ (w s).toReal) volume a τ :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.1.le).2 hintL
    have h2 : IntervalIntegrable (fun s ↦ (w s).toReal) volume τ b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.2.le).2 hintR
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
      ← intervalIntegral.integral_add_adjacent_intervals h1 h2,
      intervalIntegral.integral_of_le hτ.1.le, intervalIntegral.integral_of_le hτ.2.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  obtain ⟨α, hα⟩ := hw.exists_forall_Ioo_toReal_le_mul_exp hτ h0 htop
  suffices hinv : 4 / (b - a) ≤ (w τ).toReal / A + (w τ).toReal / B by
    rw [hAB_sum]
    have hpos_prod : 0 < (b - a) / 2 * (A * B) :=
      mul_pos (half_pos (sub_pos.2 hab)) (mul_pos hA_pos hB_pos)
    have hmul := mul_le_mul_of_nonneg_left hinv hpos_prod.le
    have hLHS : (b - a) / 2 * (A * B) * (4 / (b - a)) = 2 * A * B := by
      have hba0 : b - a ≠ 0 := (sub_pos.2 hab).ne'
      field_simp [hba0]
      ring
    have hRHS : (b - a) / 2 * (A * B) * ((w τ).toReal / A + (w τ).toReal / B) =
        (b - a) / 2 * (w τ).toReal * (A + B) := by
      have hA0 : A ≠ 0 := hA_pos.ne'
      have hB0 : B ≠ 0 := hB_pos.ne'
      field_simp [hA0, hB0]
      ring
    linarith
  have hexp_cont : Continuous fun s ↦ (w τ).toReal * Real.exp (α * (s - τ)) :=
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.sub continuous_const))).const_mul _
  have hexpL_int : IntegrableOn (fun s ↦ (w τ).toReal * Real.exp (α * (s - τ))) (Ioo a τ) :=
    integrableOn_Ioo_of_continuous hexp_cont
  have hexpR_int : IntegrableOn (fun s ↦ (w τ).toReal * Real.exp (α * (s - τ))) (Ioo τ b) :=
    integrableOn_Ioo_of_continuous hexp_cont
  rcases lt_trichotomy α 0 with hα_neg | rfl | hα_pos
  · set β := -α
    have hβ : 0 < β := neg_pos.2 hα_neg
    have hA_le : A ≤ (w τ).toReal * ((Real.exp (β * (τ - a)) - 1) / β) := by
      calc A ≤ ∫ s in Ioo a τ, (w τ).toReal * Real.exp (α * (s - τ)) :=
            setIntegral_mono_on hintL hexpL_int measurableSet_Ioo fun s hs ↦ hα s (hsubL hs)
        _ = (w τ).toReal * ∫ s in Ioo a τ, Real.exp (α * (s - τ)) := integral_const_mul _ _
        _ = (w τ).toReal * ((1 - Real.exp (-α * (τ - a))) / α) := by
            rw [setIntegral_Ioo_exp_mul_sub_left hτ.1 hα_neg.ne]
        _ = (w τ).toReal * ((Real.exp (β * (τ - a)) - 1) / β) := by
            congr 1
            simp only [β]
            field_simp [hα_neg.ne]
            ring
    have hB_le : B ≤ (w τ).toReal * ((1 - Real.exp (-(β * (b - τ)))) / β) := by
      calc B ≤ ∫ s in Ioo τ b, (w τ).toReal * Real.exp (α * (s - τ)) :=
            setIntegral_mono_on hintR hexpR_int measurableSet_Ioo fun s hs ↦ hα s (hsubR hs)
        _ = (w τ).toReal * ∫ s in Ioo τ b, Real.exp (α * (s - τ)) := integral_const_mul _ _
        _ = (w τ).toReal * ((Real.exp (α * (b - τ)) - 1) / α) := by
            rw [setIntegral_Ioo_exp_mul_sub_right hτ.2 hα_neg.ne]
        _ = (w τ).toReal * ((1 - Real.exp (-(β * (b - τ)))) / β) := by
            congr 1
            simp only [β, neg_mul]
            field_simp [hα_neg.ne]
            ring
    set x := β * (b - τ)
    set y := β * (τ - a)
    have hx : 0 < x := mul_pos hβ (sub_pos.2 hτ.2)
    have hy : 0 < y := mul_pos hβ (sub_pos.2 hτ.1)
    have hey : 0 < Real.exp y - 1 := by linarith [Real.one_lt_exp_iff.2 hy]
    have hex : 0 < 1 - Real.exp (-x) := by linarith [Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx)]
    have hA_inv : β / (Real.exp y - 1) ≤ (w τ).toReal / A := by
      rw [div_le_div_iff₀ hey hA_pos]
      have h1 := mul_le_mul_of_nonneg_left hA_le hβ.le
      have hsimp : β * ((w τ).toReal * ((Real.exp y - 1) / β)) =
          (w τ).toReal * (Real.exp y - 1) := by field_simp [hβ.ne']
      linarith
    have hB_inv : β / (1 - Real.exp (-x)) ≤ (w τ).toReal / B := by
      rw [div_le_div_iff₀ hex hB_pos]
      have h1 := mul_le_mul_of_nonneg_left hB_le hβ.le
      have hsimp : β * ((w τ).toReal * ((1 - Real.exp (-x)) / β)) =
          (w τ).toReal * (1 - Real.exp (-x)) := by field_simp [hβ.ne']
      linarith
    have hcoth := mul_le_mul_of_nonneg_left
      (Real.inv_one_sub_exp_neg_add_inv_exp_sub_one_ge hx hy) hβ.le
    have hxy : β * (4 / (x + y)) = 4 / (b - a) := by
      simp only [x, y]
      have hsum : β * (b - τ) + β * (τ - a) = β * (b - a) := by ring
      rw [hsum]
      field_simp [hβ.ne', (sub_pos.2 hab).ne']
    have hrhs : β * (1 / (1 - Real.exp (-x)) + 1 / (Real.exp y - 1)) =
        β / (1 - Real.exp (-x)) + β / (Real.exp y - 1) := by ring
    linarith
  · have hA_le : A ≤ (τ - a) * (w τ).toReal := by
      calc A ≤ ∫ _ in Ioo a τ, (w τ).toReal :=
            setIntegral_mono_on hintL (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo
              fun s hs ↦ by simpa using hα s (hsubL hs)
        _ = (τ - a) * (w τ).toReal := by
            rw [setIntegral_const, Real.volume_real_Ioo_of_le hτ.1.le, smul_eq_mul]
    have hB_le : B ≤ (b - τ) * (w τ).toReal := by
      calc B ≤ ∫ _ in Ioo τ b, (w τ).toReal :=
            setIntegral_mono_on hintR (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo
              fun s hs ↦ by simpa using hα s (hsubR hs)
        _ = (b - τ) * (w τ).toReal := by
            rw [setIntegral_const, Real.volume_real_Ioo_of_le hτ.2.le, smul_eq_mul]
    set u := τ - a
    set v := b - τ
    have hu : 0 < u := sub_pos.2 hτ.1
    have hv : 0 < v := sub_pos.2 hτ.2
    have hA_inv : 1 / u ≤ (w τ).toReal / A := by
      rw [div_le_div_iff₀ hu hA_pos]
      linarith
    have hB_inv : 1 / v ≤ (w τ).toReal / B := by
      rw [div_le_div_iff₀ hv hB_pos]
      linarith
    have huv : 4 / (b - a) ≤ 1 / u + 1 / v := by
      have hsum : b - a = u + v := by simp [u, v]
      rw [hsum, div_add_div _ _ hu.ne' hv.ne', div_le_div_iff₀ (by positivity) (mul_pos hu hv)]
      nlinarith [sq_nonneg (u - v)]
    linarith
  · have hA_le : A ≤ (w τ).toReal * ((1 - Real.exp (-(α * (τ - a)))) / α) := by
      calc A ≤ ∫ s in Ioo a τ, (w τ).toReal * Real.exp (α * (s - τ)) :=
            setIntegral_mono_on hintL hexpL_int measurableSet_Ioo fun s hs ↦ hα s (hsubL hs)
        _ = (w τ).toReal * ∫ s in Ioo a τ, Real.exp (α * (s - τ)) := integral_const_mul _ _
        _ = (w τ).toReal * ((1 - Real.exp (-(α * (τ - a)))) / α) := by
            rw [setIntegral_Ioo_exp_mul_sub_left hτ.1 hα_pos.ne', neg_mul]
    have hB_le : B ≤ (w τ).toReal * ((Real.exp (α * (b - τ)) - 1) / α) := by
      calc B ≤ ∫ s in Ioo τ b, (w τ).toReal * Real.exp (α * (s - τ)) :=
            setIntegral_mono_on hintR hexpR_int measurableSet_Ioo fun s hs ↦ hα s (hsubR hs)
        _ = (w τ).toReal * ∫ s in Ioo τ b, Real.exp (α * (s - τ)) := integral_const_mul _ _
        _ = (w τ).toReal * ((Real.exp (α * (b - τ)) - 1) / α) := by
            rw [setIntegral_Ioo_exp_mul_sub_right hτ.2 hα_pos.ne']
    set x := α * (τ - a)
    set y := α * (b - τ)
    have hx : 0 < x := mul_pos hα_pos (sub_pos.2 hτ.1)
    have hy : 0 < y := mul_pos hα_pos (sub_pos.2 hτ.2)
    have hex : 0 < 1 - Real.exp (-x) := by linarith [Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx)]
    have hey : 0 < Real.exp y - 1 := by linarith [Real.one_lt_exp_iff.2 hy]
    have hA_inv : α / (1 - Real.exp (-x)) ≤ (w τ).toReal / A := by
      rw [div_le_div_iff₀ hex hA_pos]
      have h1 := mul_le_mul_of_nonneg_left hA_le hα_pos.le
      have hsimp : α * ((w τ).toReal * ((1 - Real.exp (-x)) / α)) =
          (w τ).toReal * (1 - Real.exp (-x)) := by field_simp [hα_pos.ne']
      linarith
    have hB_inv : α / (Real.exp y - 1) ≤ (w τ).toReal / B := by
      rw [div_le_div_iff₀ hey hB_pos]
      have h1 := mul_le_mul_of_nonneg_left hB_le hα_pos.le
      have hsimp : α * ((w τ).toReal * ((Real.exp y - 1) / α)) =
          (w τ).toReal * (Real.exp y - 1) := by field_simp [hα_pos.ne']
      linarith
    have hcoth := mul_le_mul_of_nonneg_left
      (Real.inv_one_sub_exp_neg_add_inv_exp_sub_one_ge hx hy) hα_pos.le
    have hxy : α * (4 / (x + y)) = 4 / (b - a) := by
      simp only [x, y]
      have hsum : α * (τ - a) + α * (b - τ) = α * (b - a) := by ring
      rw [hsum]
      field_simp [hα_pos.ne', (sub_pos.2 hab).ne']
    have hrhs : α * (1 / (1 - Real.exp (-x)) + 1 / (Real.exp y - 1)) =
        α / (1 - Real.exp (-x)) + α / (Real.exp y - 1) := by ring
    linarith

/-- **Log-concave split-interval product inequality (`ℝ≥0∞` Lebesgue-integral form).** For `a < b`,
`τ ∈ (a, b)`, and a log-concave weight `w : ℝ → ℝ≥0∞` positive and finite on `(a, b)`,
`2 * (∫⁻ s in Ioo a τ, w s) * (∫⁻ s in Ioo τ b, w s) ≤
  ENNReal.ofReal ((b - a) / 2) * w τ * ∫⁻ s in Ioo a b, w s`. -/
theorem two_mul_setLIntegral_Ioo_mul_le_of_logConcave {a b τ : ℝ} (hτ : τ ∈ Ioo a b)
    {w : ℝ → ℝ≥0∞} (hw : LogConcave w)
    (h0 : ∀ t ∈ Ioo a b, w t ≠ 0) (htop : ∀ t ∈ Ioo a b, w t ≠ ⊤) :
    2 * (∫⁻ s in Ioo a τ, w s) * (∫⁻ s in Ioo τ b, w s) ≤
      ENNReal.ofReal ((b - a) / 2) * w τ * ∫⁻ s in Ioo a b, w s := by
  have hab : a < b := hτ.1.trans hτ.2
  obtain ⟨hint, _⟩ := hw.integrableOn_toReal_Ioo_and_pos hab h0 htop
  have hsubL : Ioo a τ ⊆ Ioo a b := fun s hs ↦ ⟨hs.1, hs.2.trans hτ.2⟩
  have hsubR : Ioo τ b ⊆ Ioo a b := fun s hs ↦ ⟨hτ.1.trans hs.1, hs.2⟩
  have hl_eq : ∀ {u v : ℝ} (huv : Ioo u v ⊆ Ioo a b),
      ∫⁻ s in Ioo u v, w s = ENNReal.ofReal (∫ s in Ioo u v, (w s).toReal) := fun {u v} huv ↦ by
    rw [ofReal_integral_eq_lintegral_ofReal (hint.mono_set huv)
      (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
    exact setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦
      (ENNReal.ofReal_toReal (htop s (huv hs))).symm
  rw [hl_eq hsubL, hl_eq hsubR, hl_eq Subset.rfl]
  have hwτ : w τ = ENNReal.ofReal (w τ).toReal := (ENNReal.ofReal_toReal (htop τ hτ)).symm
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hA_nn : 0 ≤ ∫ s in Ioo a τ, (w s).toReal :=
    integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
  rw [h2, hwτ, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_mul (mul_nonneg zero_le_two hA_nn),
    ← ENNReal.ofReal_mul (by linarith : 0 ≤ (b - a) / 2),
    ← ENNReal.ofReal_mul (mul_nonneg (by linarith) ENNReal.toReal_nonneg)]
  exact ENNReal.ofReal_le_ofReal (two_mul_setIntegral_Ioo_mul_le_of_logConcave hτ hw h0 htop)

/-! ### One-dimensional log-concave weighted $L^1$ Poincaré inequality -/

/-- Pointwise bound `|v t - v s| ≤ ∫⁻ τ in Ioo a b, |v' τ| * K(τ, s, t)` on `(a, b)`. -/
private theorem ofReal_abs_sub_le_setLIntegral_Ioo {a b s t : ℝ} (hs : s ∈ Ioo a b)
    (ht : t ∈ Ioo a b) {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) :
    ENNReal.ofReal |v t - v s| ≤
      ∫⁻ τ in Ioo a b, ENNReal.ofReal |deriv v τ| *
        ({τ | s < τ ∧ τ < t}.indicator 1 τ + {τ | t < τ ∧ τ < s}.indicator 1 τ) := by
  have hcd : Continuous (deriv v) := hv.continuous_deriv le_rfl
  have hdiff : Differentiable ℝ v := hv.differentiable one_ne_zero
  rcases lt_trichotomy s t with hst | rfl | hts
  · have hsub : Ioo s t ⊆ Ioo a b := fun τ hτ ↦ ⟨hs.1.trans hτ.1, hτ.2.trans ht.2⟩
    have hftc : v t - v s = ∫ τ in Ioo s t, deriv v τ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hst.le]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ _ ↦ (hdiff τ).hasDerivAt) (hcd.intervalIntegrable s t)).symm
    calc ENNReal.ofReal |v t - v s|
        = ENNReal.ofReal |∫ τ in Ioo s t, deriv v τ| := by rw [hftc]
      _ ≤ ENNReal.ofReal (∫ τ in Ioo s t, |deriv v τ|) :=
          ENNReal.ofReal_le_ofReal (by simpa using norm_integral_le_integral_norm (deriv v))
      _ = ∫⁻ τ in Ioo s t, ENNReal.ofReal |deriv v τ| :=
          ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioo_of_continuous hcd.abs)
            (ae_of_all _ fun _ ↦ abs_nonneg _)
      _ = ∫⁻ τ in Ioo a b, (Ioo s t).indicator (fun τ ↦ ENNReal.ofReal |deriv v τ|) τ := by
          rw [setLIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_left hsub]
      _ ≤ _ := lintegral_mono fun τ ↦ by
          by_cases hτ : τ ∈ Ioo s t
          · have hnot : τ ∉ {τ | t < τ ∧ τ < s} := fun h ↦ lt_irrefl τ (hτ.2.trans h.1)
            have hmem : τ ∈ {τ | s < τ ∧ τ < t} := hτ
            simp [hτ, hmem, hnot]
          · simp [hτ]
  · simp
  · have hsub : Ioo t s ⊆ Ioo a b := fun τ hτ ↦ ⟨ht.1.trans hτ.1, hτ.2.trans hs.2⟩
    have hftc : v s - v t = ∫ τ in Ioo t s, deriv v τ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hts.le]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ _ ↦ (hdiff τ).hasDerivAt) (hcd.intervalIntegrable t s)).symm
    calc ENNReal.ofReal |v t - v s|
        = ENNReal.ofReal |v s - v t| := by rw [abs_sub_comm]
      _ = ENNReal.ofReal |∫ τ in Ioo t s, deriv v τ| := by rw [hftc]
      _ ≤ ENNReal.ofReal (∫ τ in Ioo t s, |deriv v τ|) :=
          ENNReal.ofReal_le_ofReal (by simpa using norm_integral_le_integral_norm (deriv v))
      _ = ∫⁻ τ in Ioo t s, ENNReal.ofReal |deriv v τ| :=
          ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioo_of_continuous hcd.abs)
            (ae_of_all _ fun _ ↦ abs_nonneg _)
      _ = ∫⁻ τ in Ioo a b, (Ioo t s).indicator (fun τ ↦ ENNReal.ofReal |deriv v τ|) τ := by
          rw [setLIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_left hsub]
      _ ≤ _ := lintegral_mono fun τ ↦ by
          by_cases hτ : τ ∈ Ioo t s
          · have hnot : τ ∉ {τ | s < τ ∧ τ < t} := fun h ↦ lt_irrefl τ (hτ.2.trans h.1)
            have hmem : τ ∈ {τ | t < τ ∧ τ < s} := hτ
            simp [hτ, hmem, hnot]
          · simp [hτ]

/-- **One-dimensional log-concave weighted $L^1$ Poincaré inequality (zero-mean form).** Let
`a, b : ℝ`, let `w : ℝ → ℝ≥0∞` be log-concave with `0 < w t < ⊤` on `(a, b)`, and let `v : ℝ → ℝ`
be `C^1` with `∫ t in Ioo a b, v t * (w t).toReal = 0`. Then
`∫ t in Ioo a b, |v t| * (w t).toReal ≤ (b - a) / 2 * ∫ t in Ioo a b, |deriv v t| * (w t).toReal`.
-/
theorem setIntegral_Ioo_abs_mul_le_half_sub_of_logConcave {a b : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) {w : ℝ → ℝ≥0∞} (hw : LogConcave w)
    (h0 : ∀ t ∈ Ioo a b, w t ≠ 0) (htop : ∀ t ∈ Ioo a b, w t ≠ ⊤)
    (hmean : ∫ t in Ioo a b, v t * (w t).toReal = 0) :
    ∫ t in Ioo a b, |v t| * (w t).toReal ≤
      (b - a) / 2 * ∫ t in Ioo a b, |deriv v t| * (w t).toReal := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba]
  obtain ⟨hint_w, hM_pos⟩ := hw.integrableOn_toReal_Ioo_and_pos hab h0 htop
  let M : ℝ := ∫ s in Ioo a b, (w s).toReal
  have hcont_v : Continuous v := hv.continuous
  have hcont_dv : Continuous (deriv v) := hv.continuous_deriv le_rfl
  have hint_mul : ∀ {f : ℝ → ℝ}, Continuous f →
      IntegrableOn (fun t ↦ f t * (w t).toReal) (Ioo a b) volume := fun {f} hf ↦ by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      hf.continuousOn
    have hbdd : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖f t‖ ≤ C := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hC t (Ioo_subset_Icc_self ht)
    exact Integrable.bdd_mul hint_w
      (hf.aestronglyMeasurable.mono_measure Measure.restrict_le_self) hbdd
  have hint_vw := hint_mul hcont_v
  have hint_avw := hint_mul hcont_v.abs
  have hint_dvw := hint_mul hcont_dv.abs
  -- Measurability of the restricted weight `W : ℝ → ℝ≥0∞` equal to `w` on `(a, b)` and `0` outside.
  let W : ℝ → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((Ioo a b).piecewise (fun t ↦ (w t).toReal) (fun _ ↦ 0) x)
  have hW_meas : Measurable W :=
    ENNReal.measurable_ofReal.comp
      ((hw.continuousOn_toReal_Ioo h0 htop).measurable_piecewise continuous_const.continuousOn
        measurableSet_Ioo)
  have hW_mem : ∀ x ∈ Ioo a b, W x = ENNReal.ofReal (w x).toReal := fun x hx ↦ by
    simp [W, Set.piecewise_eq_of_mem _ _ _ hx]
  have hW_mem_w : ∀ x ∈ Ioo a b, W x = w x := fun x hx ↦ by
    rw [hW_mem x hx, ENNReal.ofReal_toReal (htop x hx)]
  have hW_notMem : ∀ x ∉ Ioo a b, W x = 0 := fun x hx ↦ by
    simp [W, Set.piecewise_eq_of_notMem _ _ _ hx]
  have hW_lint : ∀ {u₁ u₂ : ℝ}, Ioo u₁ u₂ ⊆ Ioo a b →
      ∫⁻ x, (Ioo u₁ u₂).indicator W x = ∫⁻ x in Ioo u₁ u₂, w x := fun huv ↦ by
    rw [lintegral_indicator measurableSet_Ioo]
    exact setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ hW_mem_w x (huv hx)
  -- Pointwise identity `M * |v t| * w t ≤ ∫⁻ s, |v t - v s| * W s * W t` for `t ∈ (a, b)`.
  have hpt : ∀ t : ℝ,
      ENNReal.ofReal (M * |v t|) * W t ≤
        ∫⁻ s, (Ioo a b).indicator (fun s ↦ ENNReal.ofReal |v t - v s| * W s * W t) s :=
    fun t ↦ by
      by_cases ht : t ∈ Ioo a b
      · have hdiff_eq : M * v t = ∫ s in Ioo a b, (v t - v s) * (w s).toReal := by
          have h1 : IntegrableOn (fun s ↦ v t * (w s).toReal) (Ioo a b) := hint_w.const_mul (v t)
          have hsub_eq : (fun s ↦ (v t - v s) * (w s).toReal) =
              fun s ↦ v t * (w s).toReal - v s * (w s).toReal := by ext s; ring
          rw [hsub_eq, integral_sub h1 hint_vw, hmean, sub_zero, integral_const_mul, mul_comm]
        have hdiff_int : IntegrableOn (fun s ↦ |v t - v s| * (w s).toReal) (Ioo a b) :=
          hint_mul (continuous_const.sub hcont_v).abs
        have habs_le : M * |v t| ≤ ∫ s in Ioo a b, |v t - v s| * (w s).toReal := by
          calc M * |v t| = |M * v t| := by rw [abs_mul, abs_of_pos hM_pos]
            _ = |∫ s in Ioo a b, (v t - v s) * (w s).toReal| := by rw [hdiff_eq]
            _ ≤ ∫ s in Ioo a b, |(v t - v s) * (w s).toReal| := by
                simpa using norm_integral_le_integral_norm fun s ↦ (v t - v s) * (w s).toReal
            _ = ∫ s in Ioo a b, |v t - v s| * (w s).toReal := by
                refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
                rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        have hm_sub : Measurable fun s : ℝ ↦ ENNReal.ofReal |v t - v s| * W s :=
          (ENNReal.measurable_ofReal.comp (continuous_const.sub hcont_v).abs.measurable).mul
            hW_meas
        rw [lintegral_indicator measurableSet_Ioo,
          lintegral_mul_const (W t) hm_sub]
        refine mul_le_mul_left ?_ (W t)
        calc ENNReal.ofReal (M * |v t|)
            ≤ ENNReal.ofReal (∫ s in Ioo a b, |v t - v s| * (w s).toReal) :=
              ENNReal.ofReal_le_ofReal habs_le
          _ = ∫⁻ s in Ioo a b, ENNReal.ofReal (|v t - v s| * (w s).toReal) :=
              ofReal_integral_eq_lintegral_ofReal hdiff_int
                (ae_of_all _ fun _ ↦ mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)
          _ = ∫⁻ s in Ioo a b, ENNReal.ofReal |v t - v s| * W s := by
              refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
              rw [ENNReal.ofReal_mul (abs_nonneg _), hW_mem s hs]
      · simp [hW_notMem t ht]
  -- Nonnegative triple kernel on `ℝ × ℝ × ℝ` (supported on `(a, b)³`).
  let G : ℝ → ℝ → ℝ → ℝ≥0∞ := fun τ s t ↦
    (Ioo a b).indicator (fun τ ↦ ENNReal.ofReal |deriv v τ|) τ *
      (({p : ℝ × ℝ | p.1 < τ ∧ τ < p.2}.indicator 1 (s, t)) +
        ({p : ℝ × ℝ | p.2 < τ ∧ τ < p.1}.indicator 1 (s, t))) *
      W s * W t
  have hG_meas1 : Measurable fun q : ℝ × (ℝ × ℝ) ↦ G q.1 q.2.1 q.2.2 := by
    have hdv_m : Measurable fun q : ℝ × (ℝ × ℝ) ↦
        (Ioo a b).indicator (fun τ ↦ ENNReal.ofReal |deriv v τ|) q.1 :=
      ((ENNReal.measurable_ofReal.comp hcont_dv.abs.measurable).indicator measurableSet_Ioo).comp
        measurable_fst
    have hS1 : MeasurableSet {q : ℝ × (ℝ × ℝ) | q.2.1 < q.1 ∧ q.1 < q.2.2} :=
      (measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst).inter
        (measurableSet_lt measurable_fst (measurable_snd.comp measurable_snd))
    have hS2 : MeasurableSet {q : ℝ × (ℝ × ℝ) | q.2.2 < q.1 ∧ q.1 < q.2.1} :=
      (measurableSet_lt (measurable_snd.comp measurable_snd) measurable_fst).inter
        (measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd))
    have hind1 : Measurable fun q : ℝ × (ℝ × ℝ) ↦
        ({p : ℝ × ℝ | p.1 < q.1 ∧ q.1 < p.2}.indicator (1 : ℝ × ℝ → ℝ≥0∞) q.2) :=
      measurable_const.indicator hS1
    have hind2 : Measurable fun q : ℝ × (ℝ × ℝ) ↦
        ({p : ℝ × ℝ | p.2 < q.1 ∧ q.1 < p.1}.indicator (1 : ℝ × ℝ → ℝ≥0∞) q.2) :=
      measurable_const.indicator hS2
    exact ((hdv_m.mul (hind1.add hind2)).mul
      (hW_meas.comp (measurable_fst.comp measurable_snd))).mul
      (hW_meas.comp (measurable_snd.comp measurable_snd))
  have hst_le : ∀ s t : ℝ,
      (Ioo a b).indicator (fun s ↦ ENNReal.ofReal |v t - v s| * W s * W t) s ≤
        ∫⁻ τ, G τ s t := fun s t ↦ by
    by_cases hs : s ∈ Ioo a b
    · rw [indicator_of_mem hs]
      by_cases ht : t ∈ Ioo a b
      · have hftc := ofReal_abs_sub_le_setLIntegral_Ioo hs ht hv
        have hmul1 := mul_le_mul_left (mul_le_mul_left hftc (W s)) (W t)
        refine hmul1.trans_eq ?_
        have hm_ind : Measurable fun τ : ℝ ↦
            ENNReal.ofReal |deriv v τ| *
              ({τ | s < τ ∧ τ < t}.indicator 1 τ + {τ | t < τ ∧ τ < s}.indicator 1 τ) :=
          (ENNReal.measurable_ofReal.comp hcont_dv.abs.measurable).mul
            ((measurable_const.indicator measurableSet_Ioo).add
              (measurable_const.indicator measurableSet_Ioo))
        have hm_ind_s : Measurable fun τ : ℝ ↦
            ENNReal.ofReal |deriv v τ| *
              ({τ | s < τ ∧ τ < t}.indicator 1 τ + {τ | t < τ ∧ τ < s}.indicator 1 τ) * W s :=
          hm_ind.mul measurable_const
        rw [← lintegral_mul_const _ hm_ind, ← lintegral_mul_const _ hm_ind_s,
          ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun τ ↦ ?_
        by_cases hτ : τ ∈ Ioo a b
        · by_cases h1 : s < τ ∧ τ < t <;> by_cases h2 : t < τ ∧ τ < s <;>
            simp [G, hτ, h1, h2, mul_assoc]
        · simp [G, hτ]
      · simp [hW_notMem t ht]
    · simp [hs]
  -- Evaluate `∫⁻ t, ∫⁻ s, G τ s t` for each `τ`.
  have hG_eval : ∀ τ : ℝ,
      (∫⁻ t, ∫⁻ s, G τ s t) ≤
        (Ioo a b).indicator (fun τ ↦
          ENNReal.ofReal |deriv v τ| *
            (ENNReal.ofReal ((b - a) / 2) * w τ * ∫⁻ s in Ioo a b, w s)) τ := fun τ ↦ by
    by_cases hτ : τ ∈ Ioo a b
    · rw [indicator_of_mem hτ]
      have hsubL : Ioo a τ ⊆ Ioo a b := fun x hx ↦ ⟨hx.1, hx.2.trans hτ.2⟩
      have hsubR : Ioo τ b ⊆ Ioo a b := fun x hx ↦ ⟨hτ.1.trans hx.1, hx.2⟩
      have hsplit : ∀ s t, G τ s t =
          ENNReal.ofReal |deriv v τ| *
            ((Ioo a τ).indicator W s * (Ioo τ b).indicator W t +
              (Ioo τ b).indicator W s * (Ioo a τ).indicator W t) := fun s t ↦ by
        simp only [G, indicator_of_mem hτ]
        by_cases hsL : s ∈ Ioo a τ
        · have hs_notR : s ∉ Ioo τ b := fun h ↦ lt_irrefl s (hsL.2.trans h.1)
          by_cases htR : t ∈ Ioo τ b
          · have ht_notL : t ∉ Ioo a τ := fun h ↦ lt_irrefl τ (htR.1.trans h.2)
            have hp1 : (s, t) ∈ {p : ℝ × ℝ | p.1 < τ ∧ τ < p.2} := ⟨hsL.2, htR.1⟩
            have hp2 : (s, t) ∉ {p : ℝ × ℝ | p.2 < τ ∧ τ < p.1} :=
              fun h ↦ lt_irrefl τ (htR.1.trans h.1)
            simp [hsL, hs_notR, htR, ht_notL, hp1, hp2]
            ring
          · by_cases ht_ab : t ∈ Ioo a b
            · have ht_le : t ≤ τ := not_lt.1 fun hgt ↦ htR ⟨hgt, ht_ab.2⟩
              have hp1 : (s, t) ∉ {p : ℝ × ℝ | p.1 < τ ∧ τ < p.2} :=
                fun h ↦ not_lt_of_ge ht_le h.2
              have hp2 : (s, t) ∉ {p : ℝ × ℝ | p.2 < τ ∧ τ < p.1} :=
                fun h ↦ lt_irrefl s (hsL.2.trans h.2)
              simp [hsL, hs_notR, htR, hp1, hp2]
            · have ht_notL : t ∉ Ioo a τ := fun h ↦ ht_ab (hsubL h)
              simp [hsL, hs_notR, htR, ht_notL, hW_notMem t ht_ab]
        · by_cases hsR : s ∈ Ioo τ b
          · by_cases htL : t ∈ Ioo a τ
            · have ht_notR : t ∉ Ioo τ b := fun h ↦ lt_irrefl t (htL.2.trans h.1)
              have hp1 : (s, t) ∉ {p : ℝ × ℝ | p.1 < τ ∧ τ < p.2} :=
                fun h ↦ lt_irrefl τ (hsR.1.trans h.1)
              have hp2 : (s, t) ∈ {p : ℝ × ℝ | p.2 < τ ∧ τ < p.1} := ⟨htL.2, hsR.1⟩
              simp [hsL, hsR, htL, ht_notR, hp1, hp2]
              ring
            · by_cases ht_ab : t ∈ Ioo a b
              · have ht_ge : τ ≤ t := not_lt.1 fun hlt ↦ htL ⟨ht_ab.1, hlt⟩
                have hp1 : (s, t) ∉ {p : ℝ × ℝ | p.1 < τ ∧ τ < p.2} :=
                  fun h ↦ lt_irrefl τ (hsR.1.trans h.1)
                have hp2 : (s, t) ∉ {p : ℝ × ℝ | p.2 < τ ∧ τ < p.1} :=
                  fun h ↦ not_lt_of_ge ht_ge h.1
                simp [hsL, hsR, htL, hp1, hp2]
              · have ht_notR : t ∉ Ioo τ b := fun h ↦ ht_ab (hsubR h)
                simp [hsL, hsR, htL, ht_notR, hW_notMem t ht_ab]
          · by_cases hs_ab : s ∈ Ioo a b
            · have hs_eq : s = τ := le_antisymm
                (not_lt.1 fun hgt ↦ hsR ⟨hgt, hs_ab.2⟩)
                (not_lt.1 fun hlt ↦ hsL ⟨hs_ab.1, hlt⟩)
              subst hs_eq
              simp [hsL, hsR]
            · simp [hsL, hsR, hW_notMem s hs_ab]
      simp_rw [hsplit]
      have hmL : Measurable ((Ioo a τ).indicator W) := hW_meas.indicator measurableSet_Ioo
      have hmR : Measurable ((Ioo τ b).indicator W) := hW_meas.indicator measurableSet_Ioo
      have hinner_s : ∀ t, ∫⁻ s, ENNReal.ofReal |deriv v τ| *
          ((Ioo a τ).indicator W s * (Ioo τ b).indicator W t +
            (Ioo τ b).indicator W s * (Ioo a τ).indicator W t) =
          ENNReal.ofReal |deriv v τ| *
            ((∫⁻ s in Ioo a τ, w s) * (Ioo τ b).indicator W t +
              (∫⁻ s in Ioo τ b, w s) * (Ioo a τ).indicator W t) := fun t ↦ by
        have hm1 : Measurable fun s ↦ (Ioo a τ).indicator W s * (Ioo τ b).indicator W t :=
          hmL.mul measurable_const
        have hm2 : Measurable fun s ↦ (Ioo τ b).indicator W s * (Ioo a τ).indicator W t :=
          hmR.mul measurable_const
        have hm12 : Measurable fun s ↦
            (Ioo a τ).indicator W s * (Ioo τ b).indicator W t +
              (Ioo τ b).indicator W s * (Ioo a τ).indicator W t := Measurable.add hm1 hm2
        rw [lintegral_const_mul _ hm12, lintegral_add_left hm1,
          lintegral_mul_const _ hmL, lintegral_mul_const _ hmR, hW_lint hsubL, hW_lint hsubR]
      simp_rw [hinner_s]
      have hm1' : Measurable fun t ↦ (∫⁻ s in Ioo a τ, w s) * (Ioo τ b).indicator W t :=
        measurable_const.mul hmR
      have hm2' : Measurable fun t ↦ (∫⁻ s in Ioo τ b, w s) * (Ioo a τ).indicator W t :=
        measurable_const.mul hmL
      have hm12' : Measurable fun t ↦
          (∫⁻ s in Ioo a τ, w s) * (Ioo τ b).indicator W t +
            (∫⁻ s in Ioo τ b, w s) * (Ioo a τ).indicator W t := Measurable.add hm1' hm2'
      rw [lintegral_const_mul _ hm12', lintegral_add_left hm1',
        lintegral_const_mul _ hmR, lintegral_const_mul _ hmL, hW_lint hsubR, hW_lint hsubL]
      have h2mul : (∫⁻ s in Ioo a τ, w s) * (∫⁻ t in Ioo τ b, w t) +
          (∫⁻ s in Ioo τ b, w s) * (∫⁻ t in Ioo a τ, w t) =
          2 * (∫⁻ s in Ioo a τ, w s) * (∫⁻ t in Ioo τ b, w t) := by ring
      rw [h2mul]
      exact mul_le_mul_right (two_mul_setLIntegral_Ioo_mul_le_of_logConcave hτ hw h0 htop) _
    · have hzero : ∀ s t, G τ s t = 0 := fun s t ↦ by simp [G, hτ]
      simp [hzero, hτ]
  -- Chain the triple Tonelli inequality in `ℝ≥0∞`.
  have hmain_enn :
      ENNReal.ofReal (M * ∫ t in Ioo a b, |v t| * (w t).toReal) ≤
        ENNReal.ofReal (M * ((b - a) / 2 * ∫ τ in Ioo a b, |deriv v τ| * (w τ).toReal)) := by
    have hLHS_eq :
        ENNReal.ofReal (M * ∫ t in Ioo a b, |v t| * (w t).toReal) =
          ∫⁻ t, ENNReal.ofReal (M * |v t|) * W t := by
      rw [← integral_const_mul,
        ofReal_integral_eq_lintegral_ofReal (hint_avw.const_mul M)
          (ae_of_all _ fun _ ↦ mul_nonneg hM_pos.le
            (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)),
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht : t ∈ Ioo a b
      · rw [indicator_of_mem ht, ← mul_assoc,
          ENNReal.ofReal_mul (mul_nonneg hM_pos.le (abs_nonneg _)), hW_mem t ht]
      · simp [ht, hW_notMem t ht]
    have hM_enn : ∫⁻ s in Ioo a b, w s = ENNReal.ofReal M := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_w (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
      exact setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦
        (ENNReal.ofReal_toReal (htop s hs)).symm
    have hRHS_eq :
        (∫⁻ τ, (Ioo a b).indicator (fun τ ↦
          ENNReal.ofReal |deriv v τ| *
            (ENNReal.ofReal ((b - a) / 2) * w τ * ∫⁻ s in Ioo a b, w s)) τ) =
          ENNReal.ofReal (M * ((b - a) / 2 * ∫ τ in Ioo a b, |deriv v τ| * (w τ).toReal)) := by
      rw [lintegral_indicator measurableSet_Ioo, hM_enn]
      have hcongr : ∫⁻ τ in Ioo a b, ENNReal.ofReal |deriv v τ| *
            (ENNReal.ofReal ((b - a) / 2) * w τ * ENNReal.ofReal M) =
          ∫⁻ τ in Ioo a b,
            ENNReal.ofReal (M * ((b - a) / 2 * (|deriv v τ| * (w τ).toReal))) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
        rw [ENNReal.ofReal_mul hM_pos.le,
          ENNReal.ofReal_mul (by linarith : 0 ≤ (b - a) / 2),
          ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_toReal (htop τ hτ)]
        ring
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal
        ((hint_dvw.const_mul ((b - a) / 2)).const_mul M)
        (ae_of_all _ fun _ ↦ mul_nonneg hM_pos.le
          (mul_nonneg (by linarith) (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg))),
        integral_const_mul, integral_const_mul]
    rw [hLHS_eq, ← hRHS_eq]
    have hG_st : ∀ t, Measurable fun p : ℝ × ℝ ↦ G p.1 p.2 t := fun t ↦
      hG_meas1.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    have hG_ts : Measurable fun p : ℝ × ℝ ↦ ∫⁻ s, G p.1 s p.2 := by
      have hreord : Measurable fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.2 q.1.2 :=
        hG_meas1.comp (measurable_fst.comp measurable_fst |>.prodMk
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
      exact hreord.lintegral_prod_right'
    calc ∫⁻ t, ENNReal.ofReal (M * |v t|) * W t
        ≤ ∫⁻ t, ∫⁻ s, (Ioo a b).indicator
            (fun s ↦ ENNReal.ofReal |v t - v s| * W s * W t) s := lintegral_mono hpt
      _ ≤ ∫⁻ t, ∫⁻ s, ∫⁻ τ, G τ s t :=
          lintegral_mono fun t ↦ lintegral_mono fun s ↦ hst_le s t
      _ = ∫⁻ t, ∫⁻ τ, ∫⁻ s, G τ s t :=
          lintegral_congr fun t ↦ (lintegral_lintegral_swap (hG_st t).aemeasurable).symm
      _ = ∫⁻ τ, ∫⁻ t, ∫⁻ s, G τ s t := (lintegral_lintegral_swap hG_ts.aemeasurable).symm
      _ ≤ _ := lintegral_mono hG_eval
  have hRHS_nn : 0 ≤ M * ((b - a) / 2 * ∫ τ in Ioo a b, |deriv v τ| * (w τ).toReal) :=
    mul_nonneg hM_pos.le (mul_nonneg (by linarith)
      (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg))
  have hreal := (ENNReal.ofReal_le_ofReal_iff hRHS_nn).1 hmain_enn
  exact le_of_mul_le_mul_left hreal hM_pos

/-- Zero-mean weighted $L^1$ Poincaré inequality formulated with `0 < w t` on `(a, b)` and
`⨆ t ∈ Ioo a b, w t ≠ ⊤`. -/
theorem setIntegral_Ioo_abs_mul_le_half_sub_of_logConcave_of_iSup_ne_top {a b : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) {w : ℝ → ℝ≥0∞} (hw : LogConcave w)
    (hpos : ∀ t ∈ Ioo a b, 0 < w t) (hsup : (⨆ t ∈ Ioo a b, w t) ≠ ⊤)
    (hmean : ∫ t in Ioo a b, v t * (w t).toReal = 0) :
    ∫ t in Ioo a b, |v t| * (w t).toReal ≤
      (b - a) / 2 * ∫ t in Ioo a b, |deriv v t| * (w t).toReal :=
  setIntegral_Ioo_abs_mul_le_half_sub_of_logConcave hv hw
    (fun t ht ↦ (hpos t ht).ne')
    (fun t ht ↦ ne_top_of_le_ne_top hsup (le_iSup₂ (f := fun t _ ↦ w t) t ht)) hmean

/-- Zero-mean weighted $L^1$ Poincaré inequality specialized to a log-concave weight with
`Function.support w = Ioo a b` and `⨆ t, w t ≠ ⊤` (for direct compatibility with
Prékopa–Leindler marginals). -/
theorem setIntegral_Ioo_abs_mul_le_half_sub_of_logConcave_of_support {a b : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) {w : ℝ → ℝ≥0∞} (hw : LogConcave w)
    (hsupp : Function.support w = Ioo a b) (hsup : (⨆ t, w t) ≠ ⊤)
    (hmean : ∫ t in Ioo a b, v t * (w t).toReal = 0) :
    ∫ t in Ioo a b, |v t| * (w t).toReal ≤
      (b - a) / 2 * ∫ t in Ioo a b, |deriv v t| * (w t).toReal :=
  setIntegral_Ioo_abs_mul_le_half_sub_of_logConcave hv hw
    (fun _ ht ↦ Function.mem_support.1 (hsupp.symm ▸ ht))
    (fun t _ ↦ ne_top_of_le_ne_top hsup (le_iSup w t)) hmean

/-- **One-dimensional log-concave weighted $L^1$ Poincaré inequality (weighted-average form).**
Let `a, b : ℝ`, let `w : ℝ → ℝ≥0∞` be log-concave with `0 < w t < ⊤` on `(a, b)`, and let
`u : ℝ → ℝ` be `C^1`. Then
`∫ t in Ioo a b, |u t - (∫ s in Ioo a b, w s)⁻¹ * ∫ s in Ioo a b, u s * w s| * w t ≤
  (b - a) / 2 * ∫ t in Ioo a b, |deriv u t| * w t`. -/
theorem setIntegral_Ioo_abs_sub_avg_mul_le_half_sub_of_logConcave {a b : ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) {w : ℝ → ℝ≥0∞} (hw : LogConcave w)
    (h0 : ∀ t ∈ Ioo a b, w t ≠ 0) (htop : ∀ t ∈ Ioo a b, w t ≠ ⊤) :
    ∫ t in Ioo a b,
        |u t - (∫ s in Ioo a b, (w s).toReal)⁻¹ * ∫ s in Ioo a b, u s * (w s).toReal| *
          (w t).toReal ≤
      (b - a) / 2 * ∫ t in Ioo a b, |deriv u t| * (w t).toReal := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba]
  obtain ⟨hint_w, hM_pos⟩ := hw.integrableOn_toReal_Ioo_and_pos hab h0 htop
  let M : ℝ := ∫ s in Ioo a b, (w s).toReal
  let c : ℝ := M⁻¹ * ∫ s in Ioo a b, u s * (w s).toReal
  let v : ℝ → ℝ := fun t ↦ u t - c
  have hv : ContDiff ℝ 1 v := hu.sub contDiff_const
  have hdv : deriv v = deriv u := by
    ext t
    exact deriv_sub_const (f := u) c
  have hint_uw : IntegrableOn (fun s ↦ u s * (w s).toReal) (Ioo a b) volume := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      hu.continuous.continuousOn
    have hbdd : ∀ᵐ s ∂volume.restrict (Ioo a b), ‖u s‖ ≤ C := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact hC s (Ioo_subset_Icc_self hs)
    exact Integrable.bdd_mul hint_w
      (hu.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self) hbdd
  have hmean : ∫ t in Ioo a b, v t * (w t).toReal = 0 := by
    have hsub_eq : (fun t ↦ v t * (w t).toReal) =
        fun t ↦ u t * (w t).toReal - c * (w t).toReal := by ext t; simp [v, sub_mul]
    rw [hsub_eq, integral_sub hint_uw (hint_w.const_mul c), integral_const_mul]
    have hM0 : M ≠ 0 := hM_pos.ne'
    change (∫ t in Ioo a b, u t * (w t).toReal) -
      M⁻¹ * (∫ s in Ioo a b, u s * (w s).toReal) * M = 0
    field_simp [hM0]
    ring
  simpa only [v, c, M, hdv] using
    setIntegral_Ioo_abs_mul_le_half_sub_of_logConcave hv hw h0 htop hmean

/-! ### Non-vacuity witness and sharpness of the factor `1 / 2` -/

/-- **Non-degenerate exponential-weight witness.** On `(-1, 1)`, the non-constant exponential
weight `w(t) = ENNReal.ofReal (exp (-t))` is log-concave and positive, and for `u(t) = t` both
sides of the weighted Poincaré inequality are strictly positive. -/
theorem exists_logConcave_Ioo_weighted_poincare_pos :
    ∃ (w : ℝ → ℝ≥0∞) (u : ℝ → ℝ),
      Measurable w ∧ LogConcave w ∧
      (∀ t ∈ Ioo (-1 : ℝ) 1, w t ≠ 0 ∧ w t ≠ ⊤) ∧
      w (-1 / 2) ≠ w (1 / 2) ∧
      ContDiff ℝ 1 u ∧
      0 < ∫ t in Ioo (-1 : ℝ) 1,
        |u t - (∫ s in Ioo (-1 : ℝ) 1, (w s).toReal)⁻¹ *
          ∫ s in Ioo (-1 : ℝ) 1, u s * (w s).toReal| * (w t).toReal ∧
      ∫ t in Ioo (-1 : ℝ) 1,
        |u t - (∫ s in Ioo (-1 : ℝ) 1, (w s).toReal)⁻¹ *
          ∫ s in Ioo (-1 : ℝ) 1, u s * (w s).toReal| * (w t).toReal ≤
        ∫ t in Ioo (-1 : ℝ) 1, |deriv u t| * (w t).toReal := by
  let w : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.exp (-t))
  let u : ℝ → ℝ := id
  have hw_meas : Measurable w :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp continuous_neg).measurable
  have hw_lc : LogConcave w :=
    logConcave_ofReal_exp_iff.2 (convexOn_id (convex_univ (𝕜 := ℝ) (E := ℝ))).neg
  have hw_pos : ∀ t ∈ Ioo (-1 : ℝ) 1, w t ≠ 0 ∧ w t ≠ ⊤ := fun t _ ↦
    ⟨(ENNReal.ofReal_pos.2 (Real.exp_pos (-t))).ne', ENNReal.ofReal_ne_top⟩
  have hw_nonconst : w (-1 / 2) ≠ w (1 / 2) := by
    intro h
    have htr := congrArg ENNReal.toReal h
    simp only [w, ENNReal.toReal_ofReal (Real.exp_pos _).le] at htr
    have hinj := Real.exp_injective htr
    linarith
  have hu_cd : ContDiff ℝ 1 u := contDiff_id
  have hpoinc := setIntegral_Ioo_abs_sub_avg_mul_le_half_sub_of_logConcave
    (a := -1) (b := 1) hu_cd hw_lc (fun t ht ↦ (hw_pos t ht).1) (fun t ht ↦ (hw_pos t ht).2)
  have hb_sub : ((1 : ℝ) - -1) / 2 = 1 := by norm_num
  rw [hb_sub, one_mul] at hpoinc
  refine ⟨w, u, hw_meas, hw_lc, hw_pos, hw_nonconst, hu_cd, ?_, hpoinc⟩
  -- Strict positivity of the LHS via continuity on a small subinterval where `|t - c| > 0`.
  let c : ℝ := (∫ s in Ioo (-1 : ℝ) 1, (w s).toReal)⁻¹ *
    ∫ s in Ioo (-1 : ℝ) 1, u s * (w s).toReal
  let f : ℝ → ℝ := fun t ↦ |u t - c| * (w t).toReal
  have hf_cont : Continuous f := by
    have hfeq : f = fun t ↦ |t - c| * Real.exp (-t) := by
      ext t
      simp only [f, u, id_eq, w, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    rw [hfeq]
    exact (continuous_id.sub continuous_const).abs.mul (Real.continuous_exp.comp continuous_neg)
  have hf_nn : ∀ t, 0 ≤ f t := fun t ↦ mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  have hex_pos : ∃ t₀ ∈ Ioo (-1 : ℝ) 1, 0 < f t₀ := by
    by_cases hc : c ≤ 0
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      have h1 : 0 < |(1 / 2 : ℝ) - c| := abs_pos.2 (by linarith)
      have h2 : 0 < (w (1 / 2)).toReal :=
        ENNReal.toReal_pos (hw_pos _ ⟨by norm_num, by norm_num⟩).1
          (hw_pos _ ⟨by norm_num, by norm_num⟩).2
      exact mul_pos h1 h2
    · refine ⟨-1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      have h1 : 0 < |(-1 / 2 : ℝ) - c| := abs_pos.2 (by linarith)
      have h2 : 0 < (w (-1 / 2)).toReal :=
        ENNReal.toReal_pos (hw_pos _ ⟨by norm_num, by norm_num⟩).1
          (hw_pos _ ⟨by norm_num, by norm_num⟩).2
      exact mul_pos h1 h2
  obtain ⟨t₀, ht₀, hft₀⟩ := hex_pos
  refine (integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun t ↦ hf_nn t)
    (integrableOn_Ioo_of_continuous hf_cont)).2 ?_
  rw [Measure.restrict_apply hf_cont.isOpen_support.measurableSet]
  exact (hf_cont.isOpen_support.inter isOpen_Ioo).measure_pos volume
    ⟨t₀, Function.mem_support.2 hft₀.ne', ht₀⟩

/-- Smooth odd approximation `u_ε(t) = t / √(t^2 + ε^2)` and its derivative and integrals on
`(-1, 1)` for `0 < ε`. -/
private theorem contDiff_and_integrals_div_sqrt_sq_add {ε : ℝ} (hε : 0 < ε) :
    let u : ℝ → ℝ := fun t ↦ t / Real.sqrt (t ^ 2 + ε ^ 2)
    ContDiff ℝ 1 u ∧
      (∫ s in Ioo (-1 : ℝ) 1, u s = 0) ∧
      (∫ t in Ioo (-1 : ℝ) 1, |u t| = 2 * (Real.sqrt (1 + ε ^ 2) - ε)) ∧
      (∫ t in Ioo (-1 : ℝ) 1, |deriv u t| = 2 / Real.sqrt (1 + ε ^ 2)) := by
  intro u
  have hpos : ∀ t : ℝ, 0 < t ^ 2 + ε ^ 2 := fun t ↦ by positivity
  have hsqrt_pos : ∀ t : ℝ, 0 < Real.sqrt (t ^ 2 + ε ^ 2) := fun t ↦ Real.sqrt_pos.2 (hpos t)
  have hcd_q : ContDiff ℝ 1 (fun t : ℝ ↦ t ^ 2 + ε ^ 2) := (contDiff_id.pow 2).add contDiff_const
  have hcd_sqrt : ContDiff ℝ 1 (fun t : ℝ ↦ Real.sqrt (t ^ 2 + ε ^ 2)) :=
    hcd_q.sqrt fun t ↦ (hpos t).ne'
  have hu_cd : ContDiff ℝ 1 u := contDiff_id.div hcd_sqrt fun t ↦ (hsqrt_pos t).ne'
  -- Antiderivative `F(t) = √(t^2 + ε^2)` has `HasDerivAt F (u t) t`.
  let F : ℝ → ℝ := fun t ↦ Real.sqrt (t ^ 2 + ε ^ 2)
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (u t) t := fun t ↦ by
    have hq : HasDerivAt (fun s : ℝ ↦ s ^ 2 + ε ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_id t).pow 2).add_const (ε ^ 2)
    refine (hq.sqrt (hpos t).ne').congr_deriv ?_
    simp only [u]
    ring
  -- Derivative of `u`: `HasDerivAt u (ε^2 / (t^2 + ε^2) / √(t^2 + ε^2)) t`.
  let u' : ℝ → ℝ := fun t ↦ ε ^ 2 / (t ^ 2 + ε ^ 2) / Real.sqrt (t ^ 2 + ε ^ 2)
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (u' t) t := fun t ↦ by
    have hd := (hasDerivAt_id t).div (hF_deriv t) (hsqrt_pos t).ne'
    refine hd.congr_deriv ?_
    have hsq : Real.sqrt (t ^ 2 + ε ^ 2) ^ 2 = t ^ 2 + ε ^ 2 := Real.sq_sqrt (hpos t).le
    have hs0 : Real.sqrt (t ^ 2 + ε ^ 2) ≠ 0 := (hsqrt_pos t).ne'
    have hp0 : t ^ 2 + ε ^ 2 ≠ 0 := (hpos t).ne'
    simp only [F, u, u', id_eq]
    field_simp [hs0, hp0]
    nlinarith [hsq]
  have hderiv_eq : deriv u = u' := by ext t; exact (hu_deriv t).deriv
  have hu_cont : Continuous u := hu_cd.continuous
  have hu'_cont : Continuous u' := hderiv_eq ▸ hu_cd.continuous_deriv le_rfl
  -- 1. Mean of `u` on `(-1, 1)` is `0`.
  have hmean : ∫ s in Ioo (-1 : ℝ) 1, u s = 0 := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF_deriv s)
        (hu_cont.intervalIntegrable (-1) 1)]
    simp [F]
  -- 2. Integral of `|u|` on `(-1, 1)` by splitting at `0`.
  have habs_u : ∫ t in Ioo (-1 : ℝ) 1, |u t| = 2 * (Real.sqrt (1 + ε ^ 2) - ε) := by
    have h1 : IntervalIntegrable (fun t ↦ |u t|) volume (-1) 0 :=
      hu_cont.abs.intervalIntegrable (-1) 0
    have h2 : IntervalIntegrable (fun t ↦ |u t|) volume 0 1 :=
      hu_cont.abs.intervalIntegrable 0 1
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hL : (∫ t in (-1 : ℝ)..0, |u t|) = Real.sqrt (1 + ε ^ 2) - ε := by
      have hcongr : EqOn (fun t ↦ |u t|) (fun t ↦ -u t) (uIoc (-1) 0) := fun t ht ↦ by
        rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at ht
        have hut : u t ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht.2 (hsqrt_pos t).le
        exact abs_of_nonpos hut
      rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ hcongr ht),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ -F t)
          (fun t _ ↦ (hF_deriv t).neg) (hu_cont.neg.intervalIntegrable (-1) 0)]
      simp [F, Real.sqrt_sq hε.le]
      ring
    have hR : (∫ t in (0 : ℝ)..1, |u t|) = Real.sqrt (1 + ε ^ 2) - ε := by
      have hcongr : EqOn (fun t ↦ |u t|) u (uIoc 0 1) := fun t ht ↦ by
        rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact abs_of_nonneg (div_nonneg ht.1.le (hsqrt_pos t).le)
      rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ hcongr ht),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF_deriv t)
          (hu_cont.intervalIntegrable 0 1)]
      simp [F, Real.sqrt_sq hε.le]
    rw [hL, hR]
    ring
  -- 3. Integral of `|deriv u|` on `(-1, 1)` via `u' > 0` and FTC.
  have habs_du : ∫ t in Ioo (-1 : ℝ) 1, |deriv u t| = 2 / Real.sqrt (1 + ε ^ 2) := by
    rw [hderiv_eq]
    have hu'_nn : ∀ t, 0 ≤ u' t := fun t ↦ by
      simp only [u']
      positivity
    have hcongr : ∫ t in Ioo (-1 : ℝ) 1, |u' t| = ∫ t in Ioo (-1 : ℝ) 1, u' t :=
      setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ abs_of_nonneg (hu'_nn t)
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hu_deriv t)
        (hu'_cont.intervalIntegrable (-1) 1)]
    simp only [u]
    norm_num
    ring
  exact ⟨hu_cd, hmean, habs_u, habs_du⟩

/-- **Sharpness of the optimal factor `1 / 2` on intervals.** No constant `c < 1 / 2` satisfies
`∫_{-1}^1 |u(t) - (1 / 2) ∫_{-1}^1 u| dt ≤ 2 c ∫_{-1}^1 |u'(t)| dt` for all `u ∈ C^1(ℝ)`. -/
theorem not_forall_contDiff_Ioo_poincare_of_lt_half {c : ℝ} (hc : c < 1 / 2) :
    ¬ ∀ u : ℝ → ℝ, ContDiff ℝ 1 u →
      ∫ t in Ioo (-1 : ℝ) 1, |u t - (1 / 2) * ∫ s in Ioo (-1 : ℝ) 1, u s| ≤
        c * 2 * ∫ t in Ioo (-1 : ℝ) 1, |deriv u t| := by
  intro hall
  rcases le_or_gt c 0 with hc0 | hc_pos
  · obtain ⟨hu_cd, hmean, habs_u, habs_du⟩ :=
      contDiff_and_integrals_div_sqrt_sq_add (ε := 1) one_pos
    have h := hall _ hu_cd
    rw [hmean, mul_zero] at h
    simp only [sub_zero] at h
    rw [habs_u, habs_du] at h
    have hsqrt2 : 1 < Real.sqrt (1 + 1 ^ 2) := by
      rw [Real.lt_sqrt zero_le_one]
      norm_num
    have hLHS : 0 < 2 * (Real.sqrt (1 + 1 ^ 2) - 1) := by linarith
    have hRHS : c * 2 * (2 / Real.sqrt (1 + 1 ^ 2)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    exact not_lt_of_ge (h.trans hRHS) hLHS
  · let ε : ℝ := (1 - 2 * c) / 4
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨hu_cd, hmean, habs_u, habs_du⟩ := contDiff_and_integrals_div_sqrt_sq_add hε
    have h := hall _ hu_cd
    rw [hmean, mul_zero] at h
    simp only [sub_zero] at h
    rw [habs_u, habs_du] at h
    have hsqrt_ge : 1 ≤ Real.sqrt (1 + ε ^ 2) := by
      rw [Real.le_sqrt zero_le_one (by positivity)]
      nlinarith
    have hdiv_le : 2 / Real.sqrt (1 + ε ^ 2) ≤ 2 := by
      rw [div_le_iff₀ (zero_lt_one.trans_le hsqrt_ge)]
      linarith
    have hRHS_le : c * 2 * (2 / Real.sqrt (1 + ε ^ 2)) ≤ 4 * c := by
      calc c * 2 * (2 / Real.sqrt (1 + ε ^ 2)) ≤ c * 2 * 2 :=
            mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ = 4 * c := by ring
    have hLHS_ge : 2 * (1 - ε) ≤ 2 * (Real.sqrt (1 + ε ^ 2) - ε) := by linarith
    have hstrict : 4 * c < 2 * (1 - ε) := by dsimp [ε]; linarith
    linarith

end MeasureTheory
