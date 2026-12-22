/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Variation-of-Constants Comparison for Absolutely Continuous Functions

Proves the scalar variation-of-constants comparison inequality (Grönwall comparison lemma) for
absolutely continuous functions satisfying `u'(t) ≤ a(t) u(t) + b(t)` almost everywhere on a
compact interval `[t₀, t₁]`, together with explicit exponential convolution integral estimates.

## Main declarations

* `ODE.le_variation_of_constants_of_ae_deriv_le`: if `u` is absolutely continuous on `[t₀, t₁]`,
  `a, b` are interval-integrable on `t₀..t₁`, and `deriv u t ≤ a t * u t + b t` a.e. where `u` is
  differentiable, then `u t ≤ exp (∫ σ in t₀..t, a σ) * u t₀ +`
  `∫ τ in t₀..t, exp (∫ σ in τ..t, a σ) * b τ`.
* `ODE.intervalIntegral_exp_neg_mul_sub_eq`, `ODE.intervalIntegral_exp_neg_mul_sub_le`: exact
  formula and `1 / lam` upper bound for `∫ τ in t₀..t, exp (-lam * (t - τ))`.
* `ODE.intervalIntegral_exp_mul_sub_le`: `1 / |c|` upper bound for `∫ τ in t₀..t, exp (c * (t - τ))`
  when `c < 0`.
* `ODE.intervalIntegral_exp_mul_sub_mul_exp_neg_le`: `1 / lam` upper bound for the mixed
  convolution `∫ τ in t₀..t, exp (c * (t - τ)) * exp (-lam * (τ - t₀))`.

## References

* Emiliano Dall'Anese, *Local Safety Filters for Networked Systems via Two-Time-Scale Design*,
  arXiv:2603.03632 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace ODE

section VariationComparison

/-- **Absolutely continuous variation-of-constants comparison**: if `u : ℝ → ℝ` is absolutely
continuous on `[t₀, t₁]`, `a, b : ℝ → ℝ` are interval-integrable on `t₀..t₁`, and
`deriv u t ≤ a t * u t + b t` for almost every `t ∈ [t₀, t₁]` where `u` is differentiable, then
for all `t ∈ [t₀, t₁]`,
`u t ≤ exp (∫ σ in t₀..t, a σ) * u t₀ + ∫ τ in t₀..t, exp (∫ σ in τ..t, a σ) * b τ`. -/
theorem le_variation_of_constants_of_ae_deriv_le {u a b : ℝ → ℝ} {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    (hu_ac : AbsolutelyContinuousOnInterval u t₀ t₁)
    (ha : IntervalIntegrable a volume t₀ t₁) (hb : IntervalIntegrable b volume t₀ t₁)
    (hd : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      DifferentiableAt ℝ u t → deriv u t ≤ a t * u t + b t)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    u t ≤ Real.exp (∫ σ in t₀..t, a σ) * u t₀ +
      ∫ τ in t₀..t, Real.exp (∫ σ in τ..t, a σ) * b τ := by
  have hsub : uIcc t₀ t ⊆ uIcc t₀ t₁ := by
    rw [uIcc_of_le ht.1, uIcc_of_le ht₀₁]
    exact Icc_subset_Icc_right ht.2
  have hu_t : AbsolutelyContinuousOnInterval u t₀ t := hu_ac.mono hsub
  let A : ℝ → ℝ := fun s ↦ ∫ σ in t₀..s, a σ
  let Eneg : ℝ → ℝ := fun s ↦ Real.exp (-A s)
  have hA_ac : AbsolutelyContinuousOnInterval A t₀ t₁ :=
    ha.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hEneg_ac : AbsolutelyContinuousOnInterval Eneg t₀ t₁ :=
    hA_ac.comp_of_contDiffAt (φ := fun x : ℝ ↦ Real.exp (-x)) fun _ _ ↦
      (Real.contDiff_exp.comp contDiff_neg).contDiffAt
  have hEneg_cont : ContinuousOn Eneg (uIcc t₀ t₁) := hEneg_ac.continuousOn
  have hEb_int : IntervalIntegrable (fun τ ↦ Eneg τ * b τ) volume t₀ t₁ :=
    hb.continuousOn_mul hEneg_cont
  let J : ℝ → ℝ := fun s ↦ ∫ τ in t₀..s, Eneg τ * b τ
  have hJ_ac : AbsolutelyContinuousOnInterval J t₀ t₁ :=
    hEb_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  let Φ : ℝ → ℝ := fun s ↦ u s * Eneg s - J s
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ t₀ t :=
    (hu_t.mul (hEneg_ac.mono hsub)).sub (hJ_ac.mono hsub)
  have hΦ_deriv : ∀ᵐ s ∂volume.restrict (Icc t₀ t), deriv Φ s ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hd, hu_t.ae_differentiableAt,
      IntervalIntegrable.ae_hasDerivAt_integral ha,
      IntervalIntegrable.ae_hasDerivAt_integral hEb_int] with s hsd hsu hsA hsJ hst
    have hsb : s ∈ Icc t₀ t₁ := ⟨hst.1, hst.2.trans ht.2⟩
    have hsu_d : DifferentiableAt ℝ u s := hsu (uIcc_of_le ht.1 ▸ hst)
    have hsA_d : HasDerivAt A (a s) s := hsA (uIcc_of_le ht₀₁ ▸ hsb) t₀ left_mem_uIcc
    have hsE_d : HasDerivAt Eneg (-a s * Eneg s) s := by
      convert hsA_d.neg.exp using 1
      simp [Eneg]
      ring
    have hsJ_d : HasDerivAt J (Eneg s * b s) s := hsJ (uIcc_of_le ht₀₁ ▸ hsb) t₀ left_mem_uIcc
    have hsΦ_d : HasDerivAt Φ ((deriv u s - a s * u s - b s) * Eneg s) s := by
      convert (hsu_d.hasDerivAt.mul hsE_d).sub hsJ_d using 1
      ring
    rw [hsΦ_d.deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hsd hsb hsu_d]) (Real.exp_nonneg _)
  have hΦ_le : Φ t - Φ t₀ ≤ 0 := by
    rw [← hΦ_ac.integral_deriv_eq_sub, ← intervalIntegral.integral_zero (a := t₀) (b := t)]
    exact intervalIntegral.integral_mono_ae_restrict ht.1 hΦ_ac.intervalIntegrable_deriv
      intervalIntegrable_const hΦ_deriv
  have hΦ_t0 : Φ t₀ = u t₀ := by
    simp [Φ, Eneg, A, J]
  have hmul := mul_le_mul_of_nonneg_right (show u t * Eneg t ≤ u t₀ + J t by linarith)
    (Real.exp_nonneg (A t))
  have hcancel : u t * Eneg t * Real.exp (A t) = u t := by
    dsimp [Eneg]
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hrhs_eq : (u t₀ + J t) * Real.exp (A t) =
      Real.exp (A t) * u t₀ + ∫ τ in t₀..t, Real.exp (∫ σ in τ..t, a σ) * b τ := by
    rw [add_mul, mul_comm (u t₀) (Real.exp (A t))]
    congr 1
    dsimp [J]
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le ht.1]
    filter_upwards with τ (hτ : τ ∈ Ioc t₀ t)
    dsimp [Eneg, A]
    rw [mul_assoc, mul_comm (b τ) (Real.exp _), ← mul_assoc, ← Real.exp_add]
    congr 2
    have hτ1 : t₀ ≤ τ := hτ.1.le
    have hτ2 : τ ≤ t := hτ.2
    have ha_t₀τ : IntervalIntegrable a volume t₀ τ :=
      ha.mono_set (by
        rw [uIcc_of_le hτ1, uIcc_of_le ht₀₁]
        exact Icc_subset_Icc_right (hτ2.trans ht.2))
    have ha_τt : IntervalIntegrable a volume τ t :=
      ha.mono_set (by rw [uIcc_of_le hτ2, uIcc_of_le ht₀₁]; exact Icc_subset_Icc hτ1 ht.2)
    have hadd := intervalIntegral.integral_add_adjacent_intervals ha_t₀τ ha_τt
    linarith
  rw [hcancel, hrhs_eq] at hmul
  exact hmul

/-- Exact evaluation for `∫ τ in t₀..t, exp (-lam * (t - τ))` when `0 < lam`. -/
theorem intervalIntegral_exp_neg_mul_sub_eq {lam t₀ t : ℝ} (hlam : 0 < lam) :
    ∫ τ in t₀..t, Real.exp (-lam * (t - τ)) = (1 - Real.exp (-lam * (t - t₀))) / lam := by
  let F : ℝ → ℝ := fun τ ↦ Real.exp (-lam * (t - τ)) / lam
  have hderiv : ∀ τ ∈ uIcc t₀ t, HasDerivAt F (Real.exp (-lam * (t - τ))) τ := fun τ _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -lam * (t - s)) lam τ := by
      simpa using ((hasDerivAt_id τ).const_sub t).const_mul (-lam)
    refine (hlin.exp.div_const lam).congr_deriv ?_
    field_simp [hlam.ne']
  have hint : IntervalIntegrable (fun τ ↦ Real.exp (-lam * (t - τ))) volume t₀ t :=
    (Continuous.intervalIntegrable (by fun_prop) t₀ t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F, sub_div]

/-- Upper bound `∫ τ in t₀..t, exp (-lam * (t - τ)) ≤ 1 / lam` for `0 < lam`. -/
theorem intervalIntegral_exp_neg_mul_sub_le {lam t₀ t : ℝ} (hlam : 0 < lam) :
    ∫ τ in t₀..t, Real.exp (-lam * (t - τ)) ≤ 1 / lam := by
  rw [intervalIntegral_exp_neg_mul_sub_eq hlam]
  refine div_le_div_of_nonneg_right ?_ hlam.le
  linarith [Real.exp_pos (-lam * (t - t₀))]

/-- Upper bound `∫ τ in t₀..t, exp (c * (t - τ)) ≤ 1 / |c|` for `c < 0`. -/
theorem intervalIntegral_exp_mul_sub_le {c t₀ t : ℝ} (hc : c < 0) :
    ∫ τ in t₀..t, Real.exp (c * (t - τ)) ≤ 1 / |c| := by
  have hpos : 0 < -c := neg_pos.mpr hc
  rw [abs_of_neg hc]
  simpa [neg_neg] using intervalIntegral_exp_neg_mul_sub_le hpos

/-- Mixed exponential convolution bound
`∫ τ in t₀..t, exp (c * (t - τ)) * exp (-lam * (τ - t₀)) ≤ 1 / lam` for `c < 0`, `0 < lam`,
and `t₀ ≤ t`. -/
theorem intervalIntegral_exp_mul_sub_mul_exp_neg_le {c lam : ℝ} (t₀ t : ℝ) (hc : c < 0)
    (hlam : 0 < lam) (ht : t₀ ≤ t) :
    ∫ τ in t₀..t, Real.exp (c * (t - τ)) * Real.exp (-lam * (τ - t₀)) ≤ 1 / lam := by
  have h1 : IntervalIntegrable (fun τ ↦ Real.exp (c * (t - τ)) * Real.exp (-lam * (τ - t₀)))
      volume t₀ t := Continuous.intervalIntegrable (by fun_prop) t₀ t
  have h2 : IntervalIntegrable (fun τ ↦ Real.exp (-lam * (τ - t₀))) volume t₀ t :=
    Continuous.intervalIntegrable (by fun_prop) t₀ t
  have hle : ∫ τ in t₀..t, Real.exp (c * (t - τ)) * Real.exp (-lam * (τ - t₀)) ≤
      ∫ τ in t₀..t, Real.exp (-lam * (τ - t₀)) := by
    refine intervalIntegral.integral_mono_on ht h1 h2 fun τ hτ ↦ ?_
    have hexp : Real.exp (c * (t - τ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hc.le (sub_nonneg.mpr hτ.2))
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
  refine hle.trans ?_
  let G : ℝ → ℝ := fun τ ↦ -Real.exp (-lam * (τ - t₀)) / lam
  have hderiv : ∀ τ ∈ uIcc t₀ t, HasDerivAt G (Real.exp (-lam * (τ - t₀))) τ := fun τ _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -lam * (s - t₀)) (-lam) τ := by
      simpa using ((hasDerivAt_id τ).sub_const t₀).const_mul (-lam)
    refine (hlin.exp.neg.div_const lam).congr_deriv ?_
    field_simp [hlam.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv h2]
  dsimp [G]
  simp only [sub_self, mul_zero, Real.exp_zero]
  calc -Real.exp (-lam * (t - t₀)) / lam - -1 / lam
    _ = (1 - Real.exp (-lam * (t - t₀))) / lam := by ring
    _ ≤ 1 / lam :=
        div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-lam * (t - t₀))]) hlam.le

end VariationComparison

end ODE
