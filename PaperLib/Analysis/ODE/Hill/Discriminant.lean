/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Hill.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Green Identities, Parameter Regularity, and Discriminant Behavior for Hill Equations

Spectral-parameter regularity and discriminant calculus for $-y'' + q(x) y = \lambda y$ with
$q \in L^1([0, 1])$:

1. **Green identities and exact finite differences**: `ODE.IsRealHillSolOn.green_identity`,
   `ODE.hillTheta_sub_hillTheta_eq`, `ODE.hillPhi_sub_hillPhi_eq`,
   `ODE.hillPhiDeriv_sub_hillPhiDeriv_eq`, and `ODE.hillDiscriminant_sub_eq`.
2. **$\lambda$-Continuity and differentiation**: `ODE.continuous_hillTheta_param`,
   `ODE.continuous_hillPhi_param`, `ODE.continuous_hillPhiDeriv_param`,
   `ODE.continuous_hillDiscriminant`, `ODE.hillDiscriminantDeriv`, and
   `ODE.hasDerivAt_hillDiscriminant`.
3. **Derivative sign and double-eigenvalue extrema**:
   `ODE.neg_hillPhi_mul_hillDiscriminantDeriv_pos` and
   `ODE.hillDiscriminant_strictLocalExtremum_of_eq_smul`.
4. **Hyperbolic growth as $\lambda \to -\infty$**: `ODE.tendsto_hillDiscriminant_atBot`.

## Main declarations

* `ODE.IsRealHillSolOn.green_identity`, `ODE.hillTheta_sub_hillTheta_eq`,
  `ODE.hillPhi_sub_hillPhi_eq`, `ODE.hillPhiDeriv_sub_hillPhiDeriv_eq`,
  `ODE.hillDiscriminant_sub_eq`.
* `ODE.continuous_hillTheta_param`, `ODE.continuous_hillPhi_param`,
  `ODE.continuous_hillPhiDeriv_param`, `ODE.continuous_hillDiscriminant`.
* `ODE.hillDiscriminantDeriv`, `ODE.hillDiscriminantDeriv_def`,
  `ODE.hasDerivAt_hillDiscriminant`, `ODE.neg_hillPhi_mul_hillDiscriminantDeriv_pos`,
  `ODE.hillDiscriminant_strictLocalExtremum_of_eq_smul`,
  `ODE.tendsto_hillDiscriminant_atBot`.

## References

* Alp Arslan Kıraç, *Some inverse problems associated with Hill operator*, arXiv:1504.06547
  (2015) (source licensed under CC-PDDC).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace ODE

section GreenAndRegularity

private lemma intervalIntegrable_real_prod {f g : ℝ → ℝ} {a b t : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) (ht : t ∈ Icc a b) :
    IntervalIntegrable (fun s ↦ f s * g s) volume a t :=
  ((hf.mul hg).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1

private lemma intervalIntegrable_real_pot_mul {q y : ℝ → ℝ} {a b t : ℝ} (hab : a ≤ b)
    (hq : IntervalIntegrable q volume a b) (lam : ℝ) (hy : ContinuousOn y (Icc a b))
    (ht : t ∈ Icc a b) : IntervalIntegrable (fun s ↦ (q s - lam) * y s) volume a t := by
  have hqI : IntegrableOn (fun s ↦ q s - lam) (Icc a b) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hq).sub
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  have hi : IntegrableOn (fun s ↦ (q s - lam) * y s) (Icc a b) := by
    refine (hqI.norm.mul_const (max M 0)).mono'
      (hqI.aestronglyMeasurable.mul (hy.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (hi.mono_set (Icc_subset_Icc_right ht.2))

private lemma hasDerivWithinAt_primitive_Icc_real {f : ℝ → ℝ} {a b r : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hr : r ∈ Icc a b) :
    HasDerivWithinAt (fun x ↦ ∫ t in a..x, f t) (f r) (Icc a b) r := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have hr' : r = a := le_antisymm hr.2 hr.1; subst hr'
    rw [Icc_self, hasDerivWithinAt_iff_tendsto, nhdsWithin_singleton, tendsto_pure_left]
    exact fun s hs ↦ by simpa using mem_of_mem_nhds hs
  · have h1 : IntervalIntegrable f volume a r :=
      (hf.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
    rcases eq_or_lt_of_le hr.1 with har_eq | har
    · subst har_eq
      have hnhds : 𝓝[Ioo a b] a = 𝓝[>] a := nhdsWithin_Ioo_eq_nhdsGT hab_lt
      have hm : StronglyMeasurableAtFilter f (𝓝[>] a) volume := by
        rw [← hnhds]
        exact (hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter_nhdsWithin
          measurableSet_Ioo a
      have hc : ContinuousWithinAt f (Ioi a) a := by
        rw [ContinuousWithinAt, ← hnhds]
        exact (hf a hr).mono Ioo_subset_Icc_self
      exact (intervalIntegral.integral_hasDerivWithinAt_right h1 hm hc).mono Icc_subset_Ici_self
    · rcases eq_or_lt_of_le hr.2 with hrb_eq | hrb
      · subst hrb_eq
        have hnhds : 𝓝[Icc a r] r = 𝓝[≤] r := nhdsWithin_Icc_eq_nhdsLE hab_lt
        exact (intervalIntegral.integral_hasDerivWithinAt_right h1
          (by rw [← hnhds]; exact hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r)
          (by rw [ContinuousWithinAt, ← hnhds]; exact hf r hr)).mono Icc_subset_Iic_self
      · have hmem : Icc a b ∈ 𝓝 r := Icc_mem_nhds har hrb
        exact (intervalIntegral.integral_hasDerivAt_right h1
          ⟨Icc a b, hmem, hf.aestronglyMeasurable measurableSet_Icc⟩
          (hf.continuousAt hmem)).hasDerivWithinAt

/-- **Green's boundary identity** for two real Carathéodory Hill solutions at parameters
`lam₁` and `lam₂` on `[a, b]`. -/
theorem IsRealHillSolOn.green_identity {q : ℝ → ℝ} {lam₁ lam₂ : ℝ} {y₁ y₁' y₂ y₂' : ℝ → ℝ}
    {a b t : ℝ} (h₁ : IsRealHillSolOn q lam₁ y₁ y₁' a b)
    (h₂ : IsRealHillSolOn q lam₂ y₂ y₂' a b) (hq : IntervalIntegrable q volume a b)
    (ht : t ∈ Icc a b) :
    (lam₁ - lam₂) * ∫ s in a..t, y₁ s * y₂ s =
      (y₁ t * y₂' t - y₁' t * y₂ t) - (y₁ a * y₂' a - y₁' a * y₂ a) := by
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le h₁.le]; exact Icc_subset_Icc_right ht.2
  have restrict_ae {P : ℝ → Prop} (hp : ∀ᵐ s ∂volume.restrict (Icc a b), P s) :
      ∀ᵐ s, s ∈ uIoc a t → P s := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hp] with s hs hst
    exact hs (Icc_subset_Icc_right ht.2 (Ioc_subset_Icc_self (uIoc_of_le ht.1 ▸ hst)))
  have hibp1 :=
    ((h₁.absolutelyContinuousOnInterval hq).mono
      hsub).integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      ((h₂.absolutelyContinuousOnInterval_deriv hq).mono hsub)
      (restrict_ae (h₁.ae_hasDerivAt hq)) (restrict_ae (h₂.ae_hasDerivAt_deriv hq))
  have hibp2 :=
    ((h₁.absolutelyContinuousOnInterval_deriv hq).mono
      hsub).integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      ((h₂.absolutelyContinuousOnInterval hq).mono hsub)
      (restrict_ae (h₁.ae_hasDerivAt_deriv hq)) (restrict_ae (h₂.ae_hasDerivAt hq))
  have hi1 : IntervalIntegrable (fun s ↦ y₁ s * ((q s - lam₂) * y₂ s)) volume a t :=
    (intervalIntegrable_real_pot_mul h₁.le hq lam₂ h₂.continuousOn ht).continuousOn_mul
      ((h₁.continuousOn.mono (Icc_subset_Icc_right ht.2)).mono (by rw [uIcc_of_le ht.1]))
  have hi2 : IntervalIntegrable (fun s ↦ ((q s - lam₁) * y₁ s) * y₂ s) volume a t :=
    (intervalIntegrable_real_pot_mul h₁.le hq lam₁ h₁.continuousOn ht).mul_continuousOn
      ((h₂.continuousOn.mono (Icc_subset_Icc_right ht.2)).mono (by rw [uIcc_of_le ht.1]))
  calc (lam₁ - lam₂) * ∫ s in a..t, y₁ s * y₂ s
    _ = ∫ s in a..t, (lam₁ - lam₂) * (y₁ s * y₂ s) :=
        (intervalIntegral.integral_const_mul _ _).symm
    _ = ∫ s in a..t, (y₁ s * ((q s - lam₂) * y₂ s) - ((q s - lam₁) * y₁ s) * y₂ s) :=
        intervalIntegral.integral_congr fun s _ ↦ by ring
    _ = (∫ s in a..t, y₁ s * ((q s - lam₂) * y₂ s)) -
          ∫ s in a..t, ((q s - lam₁) * y₁ s) * y₂ s := intervalIntegral.integral_sub hi1 hi2
    _ = (y₁ t * y₂' t - y₁' t * y₂ t) - (y₁ a * y₂' a - y₁' a * y₂ a) := by rw [hibp1, hibp2]; ring

private lemma hillFundMat_det_id {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) (lam : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    hillTheta q lam t * hillPhiDeriv q lam t - hillPhi q lam t * hillThetaDeriv q lam t = 1 := by
  have h := det_hillFundMat_eq_one hq lam ht
  rw [Matrix.det_fin_two, hillFundMat_def] at h
  simpa using h

/-- Exact finite-difference identity for `hillTheta` on `[0, 1]`. -/
theorem hillTheta_sub_hillTheta_eq {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (μ lam : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    hillTheta q μ t - hillTheta q lam t = (μ - lam) *
      (hillTheta q lam t * (∫ s in (0 : ℝ)..t, hillTheta q μ s * hillPhi q lam s) -
        hillPhi q lam t * (∫ s in (0 : ℝ)..t, hillTheta q μ s * hillTheta q lam s)) := by
  have h1 := (isRealHillSolOn_hillTheta hq μ).green_identity
    (isRealHillSolOn_hillTheta hq lam) hq ht
  have h2 := (isRealHillSolOn_hillTheta hq μ).green_identity
    (isRealHillSolOn_hillPhi hq lam) hq ht
  simp only [hillTheta_zero, hillThetaDeriv_zero, hillPhi_zero, hillPhiDeriv_zero,
    mul_zero, mul_one, sub_zero, sub_self] at h1 h2
  have hdet := hillFundMat_det_id hq lam ht
  symm
  calc (μ - lam) *
        (hillTheta q lam t * (∫ s in (0 : ℝ)..t, hillTheta q μ s * hillPhi q lam s) -
          hillPhi q lam t * (∫ s in (0 : ℝ)..t, hillTheta q μ s * hillTheta q lam s))
      = hillTheta q lam t *
            ((μ - lam) * ∫ s in (0 : ℝ)..t, hillTheta q μ s * hillPhi q lam s) -
          hillPhi q lam t *
            ((μ - lam) * ∫ s in (0 : ℝ)..t, hillTheta q μ s * hillTheta q lam s) := by ring
    _ = hillTheta q lam t *
            (hillTheta q μ t * hillPhiDeriv q lam t - hillThetaDeriv q μ t * hillPhi q lam t - 1) -
          hillPhi q lam t *
            (hillTheta q μ t * hillThetaDeriv q lam t -
              hillThetaDeriv q μ t * hillTheta q lam t) := by rw [h2, h1]
    _ = hillTheta q μ t *
            (hillTheta q lam t * hillPhiDeriv q lam t - hillPhi q lam t * hillThetaDeriv q lam t) -
          hillTheta q lam t := by ring
    _ = hillTheta q μ t - hillTheta q lam t := by rw [hdet, mul_one]

/-- Exact finite-difference identity for `hillPhi` on `[0, 1]`. -/
theorem hillPhi_sub_hillPhi_eq {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (μ lam : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    hillPhi q μ t - hillPhi q lam t = (μ - lam) *
      (hillTheta q lam t * (∫ s in (0 : ℝ)..t, hillPhi q μ s * hillPhi q lam s) -
        hillPhi q lam t * (∫ s in (0 : ℝ)..t, hillPhi q μ s * hillTheta q lam s)) := by
  have h1 := (isRealHillSolOn_hillPhi hq μ).green_identity
    (isRealHillSolOn_hillTheta hq lam) hq ht
  have h2 := (isRealHillSolOn_hillPhi hq μ).green_identity
    (isRealHillSolOn_hillPhi hq lam) hq ht
  simp only [hillTheta_zero, hillThetaDeriv_zero, hillPhi_zero, hillPhiDeriv_zero,
    mul_zero, mul_one, sub_zero, zero_sub] at h1 h2
  have hdet := hillFundMat_det_id hq lam ht
  symm
  calc (μ - lam) *
        (hillTheta q lam t * (∫ s in (0 : ℝ)..t, hillPhi q μ s * hillPhi q lam s) -
          hillPhi q lam t * (∫ s in (0 : ℝ)..t, hillPhi q μ s * hillTheta q lam s))
      = hillTheta q lam t *
            ((μ - lam) * ∫ s in (0 : ℝ)..t, hillPhi q μ s * hillPhi q lam s) -
          hillPhi q lam t *
            ((μ - lam) * ∫ s in (0 : ℝ)..t, hillPhi q μ s * hillTheta q lam s) := by ring
    _ = hillTheta q lam t *
            (hillPhi q μ t * hillPhiDeriv q lam t - hillPhiDeriv q μ t * hillPhi q lam t) -
          hillPhi q lam t *
            (hillPhi q μ t * hillThetaDeriv q lam t -
              hillPhiDeriv q μ t * hillTheta q lam t - -1) := by rw [h2, h1]
    _ = hillPhi q μ t *
            (hillTheta q lam t * hillPhiDeriv q lam t - hillPhi q lam t * hillThetaDeriv q lam t) -
          hillPhi q lam t := by ring
    _ = hillPhi q μ t - hillPhi q lam t := by rw [hdet, mul_one]

/-- Exact finite-difference identity for `hillPhiDeriv` on `[0, 1]`. -/
theorem hillPhiDeriv_sub_hillPhiDeriv_eq {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (μ lam : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    hillPhiDeriv q μ t - hillPhiDeriv q lam t = (μ - lam) *
      (hillThetaDeriv q lam t * (∫ s in (0 : ℝ)..t, hillPhi q μ s * hillPhi q lam s) -
        hillPhiDeriv q lam t * (∫ s in (0 : ℝ)..t, hillPhi q μ s * hillTheta q lam s)) := by
  have h1 := (isRealHillSolOn_hillPhi hq μ).green_identity
    (isRealHillSolOn_hillTheta hq lam) hq ht
  have h2 := (isRealHillSolOn_hillPhi hq μ).green_identity
    (isRealHillSolOn_hillPhi hq lam) hq ht
  simp only [hillTheta_zero, hillThetaDeriv_zero, hillPhi_zero, hillPhiDeriv_zero,
    mul_zero, mul_one, sub_zero, zero_sub] at h1 h2
  have hdet := hillFundMat_det_id hq lam ht
  symm
  calc (μ - lam) *
        (hillThetaDeriv q lam t * (∫ s in (0 : ℝ)..t, hillPhi q μ s * hillPhi q lam s) -
          hillPhiDeriv q lam t * (∫ s in (0 : ℝ)..t, hillPhi q μ s * hillTheta q lam s))
      = hillThetaDeriv q lam t *
            ((μ - lam) * ∫ s in (0 : ℝ)..t, hillPhi q μ s * hillPhi q lam s) -
          hillPhiDeriv q lam t *
            ((μ - lam) * ∫ s in (0 : ℝ)..t, hillPhi q μ s * hillTheta q lam s) := by ring
    _ = hillThetaDeriv q lam t *
            (hillPhi q μ t * hillPhiDeriv q lam t - hillPhiDeriv q μ t * hillPhi q lam t) -
          hillPhiDeriv q lam t *
            (hillPhi q μ t * hillThetaDeriv q lam t -
              hillPhiDeriv q μ t * hillTheta q lam t - -1) := by rw [h2, h1]
    _ = hillPhiDeriv q μ t *
            (hillTheta q lam t * hillPhiDeriv q lam t - hillPhi q lam t * hillThetaDeriv q lam t) -
          hillPhiDeriv q lam t := by ring
    _ = hillPhiDeriv q μ t - hillPhiDeriv q lam t := by rw [hdet, mul_one]

/-- Exact finite-difference identity for `hillDiscriminant` on `[0, 1]`. -/
theorem hillDiscriminant_sub_eq {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) (μ lam : ℝ) :
    hillDiscriminant q μ - hillDiscriminant q lam = (μ - lam) *
      (hillTheta q lam 1 * (∫ s in (0 : ℝ)..1, hillTheta q μ s * hillPhi q lam s) -
        hillPhi q lam 1 * (∫ s in (0 : ℝ)..1, hillTheta q μ s * hillTheta q lam s) +
        hillThetaDeriv q lam 1 * (∫ s in (0 : ℝ)..1, hillPhi q μ s * hillPhi q lam s) -
        hillPhiDeriv q lam 1 * (∫ s in (0 : ℝ)..1, hillPhi q μ s * hillTheta q lam s)) := by
  rw [hillDiscriminant_def, hillDiscriminant_def]
  have h1 := hillTheta_sub_hillTheta_eq hq μ lam (right_mem_Icc.mpr zero_le_one)
  have h2 := hillPhiDeriv_sub_hillPhiDeriv_eq hq μ lam (right_mem_Icc.mpr zero_le_one)
  linear_combination h1 + h2

private lemma isCaratheodoryLipschitzOn_hillVec {q : ℝ → ℝ} (lam : ℝ)
    (hq : IntervalIntegrable q volume 0 1) :
    IsCaratheodoryLipschitzOn (fun t (v : Fin 2 → ℝ) ↦ ![v 1, (q t - lam) * v 0])
      0 1 (fun t ↦ 1 + |q t - lam|) := by
  have hqI : IntegrableOn (fun t ↦ q t - lam) (Icc 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hq).sub
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
  refine ⟨zero_le_one, (integrableOn_const (hs := measure_Icc_lt_top.ne)).add hqI.norm,
    Eventually.of_forall fun _ ↦ by positivity, fun v ↦ (integrable_pi_iff.mpr fun i ↦ ?_).1,
    by simp, Eventually.of_forall fun t u v ↦ ?_⟩
  · fin_cases i <;> [exact integrableOn_const (hs := measure_Icc_lt_top.ne);
      exact hqI.mul_const (v 0)]
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; fin_cases i
    · change ‖u 1 - v 1‖ ≤ (1 + |q t - lam|) * ‖u - v‖
      calc ‖u 1 - v 1‖ ≤ ‖u - v‖ := norm_le_pi_norm (u - v) 1
        _ ≤ (1 + |q t - lam|) * ‖u - v‖ :=
            le_mul_of_one_le_left (norm_nonneg _) (by linarith [abs_nonneg (q t - lam)])
    · change ‖(q t - lam) * u 0 - (q t - lam) * v 0‖ ≤ (1 + |q t - lam|) * ‖u - v‖
      rw [← mul_sub, Real.norm_eq_abs, abs_mul]
      calc |q t - lam| * |u 0 - v 0|
        _ ≤ |q t - lam| * ‖u - v‖ :=
            mul_le_mul_of_nonneg_left (norm_le_pi_norm (u - v) 0) (abs_nonneg _)
        _ ≤ (1 + |q t - lam|) * ‖u - v‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

private lemma intervalIntegral_fin_two_real {g₀ g₁ : ℝ → ℝ} {a b : ℝ}
    (h₀ : IntervalIntegrable g₀ volume a b) (h₁ : IntervalIntegrable g₁ volume a b) :
    ∫ s in a..b, (![g₀ s, g₁ s] : Fin 2 → ℝ) = ![∫ s in a..b, g₀ s, ∫ s in a..b, g₁ s] := by
  have hpi : IntervalIntegrable (fun s ↦ (![g₀ s, g₁ s] : Fin 2 → ℝ)) volume a b := by
    refine ⟨integrable_pi_iff.mpr fun i ↦ ?_, integrable_pi_iff.mpr fun i ↦ ?_⟩
    · fin_cases i <;> [exact h₀.1; exact h₁.1]
    · fin_cases i <;> [exact h₀.2; exact h₁.2]
  ext i
  have hproj :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).intervalIntegral_comp_comm hpi
  fin_cases i <;> simpa using hproj.symm

private lemma isRealHillSolOn_param_diff_le {q y₁ y₁' y₂ y₂' : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) {μ lam : ℝ}
    (h₁ : IsRealHillSolOn q μ y₁ y₁' 0 1) (h₂ : IsRealHillSolOn q lam y₂ y₂' 0 1)
    (h0 : y₁ 0 = y₂ 0) (h'0 : y₁' 0 = y₂' 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖![y₁ t - y₂ t, y₁' t - y₂' t]‖ ≤
      |μ - lam| * (∫ s in (0 : ℝ)..1, |y₂ s|) * Real.exp (∫ s in (0 : ℝ)..1, (1 + |q s - μ|)) := by
  have hf₁ := isCaratheodoryLipschitzOn_hillVec μ hq
  let x₁ : ℝ → Fin 2 → ℝ := fun s ↦ ![y₁ s, y₁' s]
  let x₂ : ℝ → Fin 2 → ℝ := fun s ↦ ![y₂ s, y₂' s]
  have hx₁ : ContinuousOn x₁ (Icc 0 1) := continuousOn_pi.mpr fun i ↦ by
    fin_cases i <;> [exact h₁.continuousOn; exact h₁.continuousOn_deriv]
  have hx₂ : ContinuousOn x₂ (Icc 0 1) := continuousOn_pi.mpr fun i ↦ by
    fin_cases i <;> [exact h₂.continuousOn; exact h₂.continuousOn_deriv]
  have hsol₁ : ∀ s ∈ Icc (0 : ℝ) 1,
      x₁ s = x₁ 0 + ∫ u in (0 : ℝ)..s, ![x₁ u 1, (q u - μ) * x₁ u 0] := fun s hs ↦ by
    have hi₀ : IntervalIntegrable y₁' volume 0 s :=
      (h₁.continuousOn_deriv.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
    have hi₁ := intervalIntegrable_real_pot_mul zero_le_one hq μ h₁.continuousOn hs
    dsimp only [x₁]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [intervalIntegral_fin_two_real hi₀ hi₁]
    ext i
    fin_cases i <;> [simpa using h₁.eq_add_integral hs; simpa using h₁.deriv_eq_add_integral hs]
  have hsol₂ : ∀ s ∈ Icc (0 : ℝ) 1,
      x₂ s = x₂ 0 + ∫ u in (0 : ℝ)..s, ![x₂ u 1, (q u - lam) * x₂ u 0] := fun s hs ↦ by
    have hi₀ : IntervalIntegrable y₂' volume 0 s :=
      (h₂.continuousOn_deriv.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
    have hi₁ := intervalIntegrable_real_pot_mul zero_le_one hq lam h₂.continuousOn hs
    dsimp only [x₂]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [intervalIntegral_fin_two_real hi₀ hi₁]
    ext i
    fin_cases i <;> [simpa using h₂.eq_add_integral hs; simpa using h₂.deriv_eq_add_integral hs]
  have hf₂_int : IntegrableOn (fun s ↦ ![x₂ s 1, (q s - lam) * x₂ s 0]) (Icc 0 1) :=
    (isCaratheodoryLipschitzOn_hillVec lam hq).integrableOn_comp hx₂
  have hbound := norm_sub_le_of_eq_add_intervalIntegral
    (f₂ := fun s (v : Fin 2 → ℝ) ↦ ![v 1, (q s - lam) * v 0])
    hf₁ hx₁ hx₂ hf₂_int hsol₁ hsol₂ t ht
  have hx0 : ‖x₁ 0 - x₂ 0‖ = 0 := by
    rw [norm_eq_zero, sub_eq_zero]; ext i; fin_cases i <;> [exact h0; exact h'0]
  have hdiff_pt : ∀ s : ℝ,
      ‖(![x₂ s 1, (q s - μ) * x₂ s 0] : Fin 2 → ℝ) - ![x₂ s 1, (q s - lam) * x₂ s 0]‖ ≤
        |μ - lam| * |y₂ s| := fun s ↦ by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; fin_cases i
    · simp only [x₂, Fin.isValue, Fin.zero_eta, Pi.sub_apply, Matrix.cons_val_zero,
        sub_self, norm_zero]
      positivity
    · change |(q s - μ) * x₂ s 0 - (q s - lam) * x₂ s 0| ≤ |μ - lam| * |y₂ s|
      rw [show (q s - μ) * x₂ s 0 - (q s - lam) * x₂ s 0 = (lam - μ) * y₂ s by dsimp [x₂]; ring,
        abs_mul, abs_sub_comm]
  have hi_diff_01 : IntervalIntegrable
      (fun s ↦ ‖(![x₂ s 1, (q s - μ) * x₂ s 0] : Fin 2 → ℝ) - ![x₂ s 1, (q s - lam) * x₂ s 0]‖)
      volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      ((hf₁.integrableOn_comp hx₂).sub hf₂_int).norm
  have hi_diff : IntervalIntegrable
      (fun s ↦ ‖(![x₂ s 1, (q s - μ) * x₂ s 0] : Fin 2 → ℝ) - ![x₂ s 1, (q s - lam) * x₂ s 0]‖)
      volume 0 t :=
    hi_diff_01.mono_set
      (by rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht.2)
  have hi_y2 : IntervalIntegrable (fun s ↦ |μ - lam| * |y₂ s|) volume 0 1 :=
    (h₂.continuousOn.abs.intervalIntegrable_of_Icc zero_le_one).const_mul _
  have hint_le : (∫ s in (0 : ℝ)..t,
      ‖(![x₂ s 1, (q s - μ) * x₂ s 0] : Fin 2 → ℝ) - ![x₂ s 1, (q s - lam) * x₂ s 0]‖) ≤
      |μ - lam| * ∫ s in (0 : ℝ)..1, |y₂ s| := by
    calc (∫ s in (0 : ℝ)..t,
          ‖(![x₂ s 1, (q s - μ) * x₂ s 0] : Fin 2 → ℝ) - ![x₂ s 1, (q s - lam) * x₂ s 0]‖)
        ≤ ∫ s in (0 : ℝ)..t, |μ - lam| * |y₂ s| :=
          intervalIntegral.integral_mono_on ht.1 hi_diff
            (hi_y2.mono_set (by
              rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht.2))
            (fun s _ ↦ hdiff_pt s)
      _ ≤ ∫ s in (0 : ℝ)..1, |μ - lam| * |y₂ s| :=
          intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
            (Eventually.of_forall fun _ ↦ by positivity) hi_y2
      _ = |μ - lam| * ∫ s in (0 : ℝ)..1, |y₂ s| := intervalIntegral.integral_const_mul _ _
  have hk_int : IntervalIntegrable (fun s ↦ 1 + |q s - μ|) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hf₁.integrableOn_bound
  have hk_le : (∫ s in (0 : ℝ)..t, (1 + |q s - μ|)) ≤ ∫ s in (0 : ℝ)..1, (1 + |q s - μ|) :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall fun _ ↦ by positivity) hk_int
  have hx_eq : x₁ t - x₂ t = ![y₁ t - y₂ t, y₁' t - y₂' t] := by
    ext i; fin_cases i <;> rfl
  rw [← hx_eq]
  refine hbound.trans ?_
  rw [hx0, zero_add]
  have hy2_nn : 0 ≤ ∫ s in (0 : ℝ)..1, |y₂ s| :=
    intervalIntegral.integral_nonneg (μ := volume) zero_le_one fun _ _ ↦ abs_nonneg _
  exact mul_le_mul hint_le (Real.exp_le_exp.mpr hk_le) (Real.exp_nonneg _)
    (mul_nonneg (abs_nonneg _) hy2_nn)

private lemma exists_lip_bound_hillTheta_hillPhi {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (lam : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ ∈ Icc (lam - 1) (lam + 1), ∀ t ∈ Icc (0 : ℝ) 1,
      |hillTheta q μ t - hillTheta q lam t| ≤ C * |μ - lam| ∧
      |hillPhi q μ t - hillPhi q lam t| ≤ C * |μ - lam| ∧
      |hillPhiDeriv q μ t - hillPhiDeriv q lam t| ≤ C * |μ - lam| := by
  have hqI : IntervalIntegrable (fun s ↦ 2 + |q s - lam|) volume 0 1 :=
    intervalIntegrable_const.add ((hq.sub intervalIntegrable_const).abs)
  let E : ℝ := Real.exp (∫ s in (0 : ℝ)..1, (2 + |q s - lam|))
  let Iθ := ∫ s in (0 : ℝ)..1, |hillTheta q lam s|
  let Iφ := ∫ s in (0 : ℝ)..1, |hillPhi q lam s|
  have hIθ_nn : 0 ≤ Iθ :=
    intervalIntegral.integral_nonneg (μ := volume) zero_le_one fun _ _ ↦ abs_nonneg _
  have hIφ_nn : 0 ≤ Iφ :=
    intervalIntegral.integral_nonneg (μ := volume) zero_le_one fun _ _ ↦ abs_nonneg _
  refine ⟨max Iθ Iφ * E, by positivity, fun μ hμ t ht ↦ ?_⟩
  have hqμ : IntervalIntegrable (fun s ↦ 1 + |q s - μ|) volume 0 1 :=
    intervalIntegrable_const.add ((hq.sub intervalIntegrable_const).abs)
  have hle_int : (∫ s in (0 : ℝ)..1, (1 + |q s - μ|)) ≤ ∫ s in (0 : ℝ)..1, (2 + |q s - lam|) := by
    refine intervalIntegral.integral_mono zero_le_one hqμ hqI fun s ↦ ?_
    have h1 : |lam - μ| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [hμ.1], by linarith [hμ.2]⟩
    calc 1 + |q s - μ| = 1 + |(q s - lam) + (lam - μ)| := by ring_nf
      _ ≤ 1 + (|q s - lam| + |lam - μ|) := by gcongr; exact abs_add_le _ _
      _ ≤ 2 + |q s - lam| := by linarith
  have hE : Real.exp (∫ s in (0 : ℝ)..1, (1 + |q s - μ|)) ≤ E := Real.exp_le_exp.mpr hle_int
  have hθ := isRealHillSolOn_param_diff_le hq (isRealHillSolOn_hillTheta hq μ)
    (isRealHillSolOn_hillTheta hq lam) (by simp) (by simp) ht
  have hφ := isRealHillSolOn_param_diff_le hq (isRealHillSolOn_hillPhi hq μ)
    (isRealHillSolOn_hillPhi hq lam) (by simp) (by simp) ht
  refine ⟨?_, ?_, ?_⟩
  · have hn := (norm_le_pi_norm ![hillTheta q μ t - hillTheta q lam t,
        hillThetaDeriv q μ t - hillThetaDeriv q lam t] 0).trans hθ
    calc |hillTheta q μ t - hillTheta q lam t|
        ≤ |μ - lam| * Iθ * Real.exp (∫ s in (0 : ℝ)..1, (1 + |q s - μ|)) := hn
      _ ≤ |μ - lam| * max Iθ Iφ * E := by gcongr; exact le_max_left _ _
      _ = max Iθ Iφ * E * |μ - lam| := by ring
  · have hn := (norm_le_pi_norm ![hillPhi q μ t - hillPhi q lam t,
        hillPhiDeriv q μ t - hillPhiDeriv q lam t] 0).trans hφ
    calc |hillPhi q μ t - hillPhi q lam t|
        ≤ |μ - lam| * Iφ * Real.exp (∫ s in (0 : ℝ)..1, (1 + |q s - μ|)) := hn
      _ ≤ |μ - lam| * max Iθ Iφ * E := by gcongr; exact le_max_right _ _
      _ = max Iθ Iφ * E * |μ - lam| := by ring
  · have hn := (norm_le_pi_norm ![hillPhi q μ t - hillPhi q lam t,
        hillPhiDeriv q μ t - hillPhiDeriv q lam t] 1).trans hφ
    calc |hillPhiDeriv q μ t - hillPhiDeriv q lam t|
        ≤ |μ - lam| * Iφ * Real.exp (∫ s in (0 : ℝ)..1, (1 + |q s - μ|)) := hn
      _ ≤ |μ - lam| * max Iθ Iφ * E := by gcongr; exact le_max_right _ _
      _ = max Iθ Iφ * E * |μ - lam| := by ring

private lemma continuous_of_local_lip {f : ℝ → ℝ}
    (hf : ∀ lam, ∃ C : ℝ, 0 ≤ C ∧ ∀ μ ∈ Icc (lam - 1) (lam + 1), |f μ - f lam| ≤ C * |μ - lam|) :
    Continuous f := by
  rw [Metric.continuous_iff]
  intro lam ε hε
  obtain ⟨C, hC, hlip⟩ := hf lam
  refine ⟨min 1 (ε / (2 * (C + 1))), by positivity, fun {μ} hμ ↦ ?_⟩
  rw [Real.dist_eq] at hμ ⊢
  have h1 : |μ - lam| ≤ 1 := hμ.le.trans (min_le_left _ _)
  have hmem : μ ∈ Icc (lam - 1) (lam + 1) := by
    have := abs_le.mp h1; exact ⟨by linarith, by linarith⟩
  have h_lt : |μ - lam| < ε / (2 * (C + 1)) := hμ.trans_le (min_le_right 1 _)
  calc |f μ - f lam| ≤ C * |μ - lam| := hlip μ hmem
    _ ≤ (C + 1) * |μ - lam| := by gcongr; linarith
    _ < (C + 1) * (ε / (2 * (C + 1))) := by gcongr
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- Spectral-parameter continuity of `hillTheta q · t` for `t ∈ [0, 1]`. -/
theorem continuous_hillTheta_param {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Continuous (fun lam ↦ hillTheta q lam t) :=
  continuous_of_local_lip fun lam ↦ let ⟨C, hC, h⟩ := exists_lip_bound_hillTheta_hillPhi hq lam
    ⟨C, hC, fun μ hμ ↦ (h μ hμ t ht).1⟩

/-- Spectral-parameter continuity of `hillPhi q · t` for `t ∈ [0, 1]`. -/
theorem continuous_hillPhi_param {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Continuous (fun lam ↦ hillPhi q lam t) :=
  continuous_of_local_lip fun lam ↦ let ⟨C, hC, h⟩ := exists_lip_bound_hillTheta_hillPhi hq lam
    ⟨C, hC, fun μ hμ ↦ (h μ hμ t ht).2.1⟩

/-- Spectral-parameter continuity of `hillPhiDeriv q · t` for `t ∈ [0, 1]`. -/
theorem continuous_hillPhiDeriv_param {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Continuous (fun lam ↦ hillPhiDeriv q lam t) :=
  continuous_of_local_lip fun lam ↦ let ⟨C, hC, h⟩ := exists_lip_bound_hillTheta_hillPhi hq lam
    ⟨C, hC, fun μ hμ ↦ (h μ hμ t ht).2.2⟩

/-- Continuity of the Hill discriminant `lam ↦ hillDiscriminant q lam`. -/
theorem continuous_hillDiscriminant {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    Continuous (hillDiscriminant q) :=
  (continuous_hillTheta_param hq (right_mem_Icc.mpr zero_le_one)).add
    (continuous_hillPhiDeriv_param hq (right_mem_Icc.mpr zero_le_one))

/-- Explicit λ-derivative of `hillDiscriminant q lam`. -/
@[expose] noncomputable def hillDiscriminantDeriv (q : ℝ → ℝ) (lam : ℝ) : ℝ :=
  (hillTheta q lam 1 - hillPhiDeriv q lam 1) *
      (∫ s in (0 : ℝ)..1, hillTheta q lam s * hillPhi q lam s) -
    hillPhi q lam 1 * (∫ s in (0 : ℝ)..1, hillTheta q lam s ^ 2) +
    hillThetaDeriv q lam 1 * (∫ s in (0 : ℝ)..1, hillPhi q lam s ^ 2)

/-- Definitional unfolding of `ODE.hillDiscriminantDeriv`. -/
theorem hillDiscriminantDeriv_def (q : ℝ → ℝ) (lam : ℝ) :
    hillDiscriminantDeriv q lam =
      (hillTheta q lam 1 - hillPhiDeriv q lam 1) *
          (∫ s in (0 : ℝ)..1, hillTheta q lam s * hillPhi q lam s) -
        hillPhi q lam 1 * (∫ s in (0 : ℝ)..1, hillTheta q lam s ^ 2) +
        hillThetaDeriv q lam 1 * (∫ s in (0 : ℝ)..1, hillPhi q lam s ^ 2) := rfl

private lemma abs_integral_sub_mul_le {f₁ f₂ g : ℝ → ℝ} (hf₁ : ContinuousOn f₁ (Icc 0 1))
    (hf₂ : ContinuousOn f₂ (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) {B : ℝ}
    (hB : ∀ s ∈ Icc (0 : ℝ) 1, |f₁ s - f₂ s| ≤ B) :
    |(∫ s in (0 : ℝ)..1, f₁ s * g s) - ∫ s in (0 : ℝ)..1, f₂ s * g s| ≤
      B * ∫ s in (0 : ℝ)..1, |g s| := by
  have hi1 := intervalIntegrable_real_prod hf₁ hg (right_mem_Icc.mpr zero_le_one)
  have hi2 := intervalIntegrable_real_prod hf₂ hg (right_mem_Icc.mpr zero_le_one)
  rw [← intervalIntegral.integral_sub hi1 hi2]
  have hsub : IntervalIntegrable (fun s ↦ f₁ s * g s - f₂ s * g s) volume 0 1 := hi1.sub hi2
  have hBg : IntervalIntegrable (fun s ↦ B * |g s|) volume 0 1 :=
    (hg.abs.intervalIntegrable_of_Icc zero_le_one).const_mul B
  calc |∫ s in (0 : ℝ)..1, (f₁ s * g s - f₂ s * g s)|
      ≤ ∫ s in (0 : ℝ)..1, |f₁ s * g s - f₂ s * g s| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ s in (0 : ℝ)..1, B * |g s| := by
        refine intervalIntegral.integral_mono_on zero_le_one hsub.abs hBg fun s hs ↦ ?_
        rw [← sub_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (hB s hs) (abs_nonneg _)
    _ = B * ∫ s in (0 : ℝ)..1, |g s| := intervalIntegral.integral_const_mul _ _

/-- **Exact λ-differentiability** of `hillDiscriminant q`. -/
theorem hasDerivAt_hillDiscriminant {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (lam : ℝ) : HasDerivAt (hillDiscriminant q) (hillDiscriminantDeriv q lam) lam := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨C, hC, hlip⟩ := exists_lip_bound_hillTheta_hillPhi hq lam
  let M : ℝ := (|hillTheta q lam 1| + |hillPhi q lam 1| + |hillThetaDeriv q lam 1| +
    |hillPhiDeriv q lam 1|) * C * ((∫ s in (0 : ℝ)..1, |hillTheta q lam s|) +
      ∫ s in (0 : ℝ)..1, |hillPhi q lam s|)
  have hIθ_nn : 0 ≤ ∫ s in (0 : ℝ)..1, |hillTheta q lam s| :=
    intervalIntegral.integral_nonneg (μ := volume) zero_le_one fun _ _ ↦ abs_nonneg _
  have hIφ_nn : 0 ≤ ∫ s in (0 : ℝ)..1, |hillPhi q lam s| :=
    intervalIntegral.integral_nonneg (μ := volume) zero_le_one fun _ _ ↦ abs_nonneg _
  have hM : 0 ≤ M := by positivity
  refine ⟨min 1 (ε / (2 * (M + 1))), by positivity, fun {μ} hne hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hne' : μ - lam ≠ 0 := sub_ne_zero.mpr hne
  have h1 : |μ - lam| ≤ 1 := hdist.le.trans (min_le_left _ _)
  have hmem : μ ∈ Icc (lam - 1) (lam + 1) := by
    have := abs_le.mp h1; exact ⟨by linarith, by linarith⟩
  have hθ_c := (isRealHillSolOn_hillTheta hq lam).continuousOn
  have hφ_c := (isRealHillSolOn_hillPhi hq lam).continuousOn
  have hθμ_c := (isRealHillSolOn_hillTheta hq μ).continuousOn
  have hφμ_c := (isRealHillSolOn_hillPhi hq μ).continuousOn
  have hd := hillDiscriminant_sub_eq hq μ lam
  have hslope : slope (hillDiscriminant q) lam μ =
      (μ - lam)⁻¹ * (hillDiscriminant q μ - hillDiscriminant q lam) := rfl
  rw [hslope, hd, ← mul_assoc, inv_mul_cancel₀ hne', one_mul]
  have hsub_eq :
      (hillTheta q lam 1 * (∫ s in (0 : ℝ)..1, hillTheta q μ s * hillPhi q lam s) -
          hillPhi q lam 1 * (∫ s in (0 : ℝ)..1, hillTheta q μ s * hillTheta q lam s) +
          hillThetaDeriv q lam 1 * (∫ s in (0 : ℝ)..1, hillPhi q μ s * hillPhi q lam s) -
          hillPhiDeriv q lam 1 * (∫ s in (0 : ℝ)..1, hillPhi q μ s * hillTheta q lam s)) -
        hillDiscriminantDeriv q lam =
      hillTheta q lam 1 * ((∫ s in (0 : ℝ)..1, hillTheta q μ s * hillPhi q lam s) -
          ∫ s in (0 : ℝ)..1, hillTheta q lam s * hillPhi q lam s) -
        hillPhi q lam 1 * ((∫ s in (0 : ℝ)..1, hillTheta q μ s * hillTheta q lam s) -
          ∫ s in (0 : ℝ)..1, hillTheta q lam s * hillTheta q lam s) +
        hillThetaDeriv q lam 1 * ((∫ s in (0 : ℝ)..1, hillPhi q μ s * hillPhi q lam s) -
          ∫ s in (0 : ℝ)..1, hillPhi q lam s * hillPhi q lam s) -
        hillPhiDeriv q lam 1 * ((∫ s in (0 : ℝ)..1, hillPhi q μ s * hillTheta q lam s) -
          ∫ s in (0 : ℝ)..1, hillPhi q lam s * hillTheta q lam s) := by
    rw [hillDiscriminantDeriv_def]
    have hsym : (∫ s in (0 : ℝ)..1, hillPhi q lam s * hillTheta q lam s) =
        ∫ s in (0 : ℝ)..1, hillTheta q lam s * hillPhi q lam s :=
      intervalIntegral.integral_congr fun s _ ↦ mul_comm _ _
    have hsq1 : (∫ s in (0 : ℝ)..1, hillTheta q lam s ^ 2) =
        ∫ s in (0 : ℝ)..1, hillTheta q lam s * hillTheta q lam s := by simp_rw [sq]
    have hsq2 : (∫ s in (0 : ℝ)..1, hillPhi q lam s ^ 2) =
        ∫ s in (0 : ℝ)..1, hillPhi q lam s * hillPhi q lam s := by simp_rw [sq]
    rw [hsym, hsq1, hsq2]; ring
  rw [hsub_eq]
  have e1 := abs_integral_sub_mul_le hθμ_c hθ_c hφ_c fun s hs ↦ (hlip μ hmem s hs).1
  have e2 := abs_integral_sub_mul_le hθμ_c hθ_c hθ_c fun s hs ↦ (hlip μ hmem s hs).1
  have e3 := abs_integral_sub_mul_le hφμ_c hφ_c hφ_c fun s hs ↦ (hlip μ hmem s hs).2.1
  have e4 := abs_integral_sub_mul_le hφμ_c hφ_c hθ_c fun s hs ↦ (hlip μ hmem s hs).2.1
  have htri : ∀ a b c d : ℝ, |a - b + c - d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦
    (abs_sub _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
  have hle_M :
      |hillTheta q lam 1 * ((∫ s in (0 : ℝ)..1, hillTheta q μ s * hillPhi q lam s) -
          ∫ s in (0 : ℝ)..1, hillTheta q lam s * hillPhi q lam s) -
        hillPhi q lam 1 * ((∫ s in (0 : ℝ)..1, hillTheta q μ s * hillTheta q lam s) -
          ∫ s in (0 : ℝ)..1, hillTheta q lam s * hillTheta q lam s) +
        hillThetaDeriv q lam 1 * ((∫ s in (0 : ℝ)..1, hillPhi q μ s * hillPhi q lam s) -
          ∫ s in (0 : ℝ)..1, hillPhi q lam s * hillPhi q lam s) -
        hillPhiDeriv q lam 1 * ((∫ s in (0 : ℝ)..1, hillPhi q μ s * hillTheta q lam s) -
          ∫ s in (0 : ℝ)..1, hillPhi q lam s * hillTheta q lam s)| ≤ M * |μ - lam| := by
    refine (htri _ _ _ _).trans ?_
    simp only [abs_mul]
    let S := (∫ s in (0 : ℝ)..1, |hillTheta q lam s|) + ∫ s in (0 : ℝ)..1, |hillPhi q lam s|
    have hc1 : C * |μ - lam| * ∫ s in (0 : ℝ)..1, |hillPhi q lam s| ≤ C * |μ - lam| * S := by
      gcongr; exact le_add_of_nonneg_left hIθ_nn
    have hc2 : C * |μ - lam| * ∫ s in (0 : ℝ)..1, |hillTheta q lam s| ≤ C * |μ - lam| * S := by
      gcongr; exact le_add_of_nonneg_right hIφ_nn
    calc |hillTheta q lam 1| * _ + |hillPhi q lam 1| * _ +
          |hillThetaDeriv q lam 1| * _ + |hillPhiDeriv q lam 1| * _
        ≤ |hillTheta q lam 1| * (C * |μ - lam| * S) +
            |hillPhi q lam 1| * (C * |μ - lam| * S) +
            |hillThetaDeriv q lam 1| * (C * |μ - lam| * S) +
            |hillPhiDeriv q lam 1| * (C * |μ - lam| * S) := by
          gcongr <;>
            [exact e1.trans hc1; exact e2.trans hc2; exact e3.trans hc1; exact e4.trans hc2]
      _ = M * |μ - lam| := by dsimp only [M, S]; ring
  have hlt : M * |μ - lam| < ε := by
    calc M * |μ - lam| ≤ (M + 1) * |μ - lam| := by nlinarith [abs_nonneg (μ - lam)]
      _ < (M + 1) * (ε / (2 * (M + 1))) := by
          gcongr; exact hdist.trans_le (min_le_right _ _)
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  exact hle_M.trans_lt hlt

/-- Sign of `Δ'(λ)` inside stability intervals and at non-Dirichlet boundary points:
whenever `|Δ(q, lam)| < 2` or (`|Δ(q, lam)| ≤ 2` and `hillPhi q lam 1 ≠ 0`), we have
`-hillPhi q lam 1 * hillDiscriminantDeriv q lam > 0`. -/
theorem neg_hillPhi_mul_hillDiscriminantDeriv_pos {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) {lam : ℝ}
    (h : |hillDiscriminant q lam| < 2 ∨ (|hillDiscriminant q lam| ≤ 2 ∧ hillPhi q lam 1 ≠ 0)) :
    0 < -hillPhi q lam 1 * hillDiscriminantDeriv q lam := by
  set A := hillTheta q lam 1
  set B := hillPhi q lam 1
  set C := hillThetaDeriv q lam 1
  set D := hillPhiDeriv q lam 1
  have hdet : A * D - B * C = 1 := hillFundMat_det_id hq lam (right_mem_Icc.mpr zero_le_one)
  have hθ_c := (isRealHillSolOn_hillTheta hq lam).continuousOn
  have hφ_c := (isRealHillSolOn_hillPhi hq lam).continuousOn
  have hcomb_c : ContinuousOn (fun s ↦ B * hillTheta q lam s - ((A - D) / 2) * hillPhi q lam s)
      (Icc 0 1) := (continuousOn_const.mul hθ_c).sub (continuousOn_const.mul hφ_c)
  have hi_θφ := intervalIntegrable_real_prod hθ_c hφ_c (right_mem_Icc.mpr zero_le_one)
  have hi_θ2 := intervalIntegrable_real_prod hθ_c hθ_c (right_mem_Icc.mpr zero_le_one)
  have hi_φ2 := intervalIntegrable_real_prod hφ_c hφ_c (right_mem_Icc.mpr zero_le_one)
  have hsq_id : (∫ s in (0 : ℝ)..1, (B * hillTheta q lam s - ((A - D) / 2) * hillPhi q lam s) ^ 2) =
      B ^ 2 * (∫ s in (0 : ℝ)..1, hillTheta q lam s ^ 2) -
        B * (A - D) * (∫ s in (0 : ℝ)..1, hillTheta q lam s * hillPhi q lam s) +
        ((A - D) ^ 2 / 4) * (∫ s in (0 : ℝ)..1, hillPhi q lam s ^ 2) := by
    have hfun : (fun s ↦ (B * hillTheta q lam s - ((A - D) / 2) * hillPhi q lam s) ^ 2) =
        fun s ↦ B ^ 2 * hillTheta q lam s ^ 2 -
          B * (A - D) * (hillTheta q lam s * hillPhi q lam s) +
          ((A - D) ^ 2 / 4) * hillPhi q lam s ^ 2 := by ext s; ring
    rw [hfun, intervalIntegral.integral_add
        (((hi_θ2.congr (fun s _ ↦ by simp [sq])).const_mul _).sub (hi_θφ.const_mul _))
        ((hi_φ2.congr (fun s _ ↦ by simp [sq])).const_mul _),
      intervalIntegral.integral_sub ((hi_θ2.congr (fun s _ ↦ by simp [sq])).const_mul _)
        (hi_θφ.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hid : -B * hillDiscriminantDeriv q lam =
      (∫ s in (0 : ℝ)..1, (B * hillTheta q lam s - ((A - D) / 2) * hillPhi q lam s) ^ 2) +
        (1 - hillDiscriminant q lam ^ 2 / 4) * (∫ s in (0 : ℝ)..1, hillPhi q lam s ^ 2) := by
    rw [hillDiscriminantDeriv_def, hillDiscriminant_def, hsq_id]
    change -B * ((A - D) * _ - B * _ + C * _) = _
    have hBC : B * C = A * D - 1 := by linarith
    calc -B * ((A - D) * (∫ s in (0 : ℝ)..1, hillTheta q lam s * hillPhi q lam s) -
          B * (∫ s in (0 : ℝ)..1, hillTheta q lam s ^ 2) +
          C * (∫ s in (0 : ℝ)..1, hillPhi q lam s ^ 2))
        = B ^ 2 * (∫ s in (0 : ℝ)..1, hillTheta q lam s ^ 2) -
            B * (A - D) * (∫ s in (0 : ℝ)..1, hillTheta q lam s * hillPhi q lam s) -
            (B * C) * (∫ s in (0 : ℝ)..1, hillPhi q lam s ^ 2) := by ring
      _ = B ^ 2 * (∫ s in (0 : ℝ)..1, hillTheta q lam s ^ 2) -
            B * (A - D) * (∫ s in (0 : ℝ)..1, hillTheta q lam s * hillPhi q lam s) -
            (A * D - 1) * (∫ s in (0 : ℝ)..1, hillPhi q lam s ^ 2) := by rw [hBC]
      _ = _ := by ring
  have hφ_pos : 0 < ∫ s in (0 : ℝ)..1, hillPhi q lam s ^ 2 := by
    obtain ⟨t, ht, hne⟩ := (isRealHillSolOn_hillPhi hq lam).complex.exists_ne_zero_of_init_ne_zero
      zero_lt_one (Or.inr (by simp))
    exact intervalIntegral.integral_pos zero_lt_one (hφ_c.pow 2) (fun _ _ ↦ sq_nonneg _)
      ⟨t, ht, sq_pos_iff.mpr (Complex.ofReal_ne_zero.mp hne)⟩
  have h1_nn : 0 ≤ ∫ s in (0 : ℝ)..1,
      (B * hillTheta q lam s - ((A - D) / 2) * hillPhi q lam s) ^ 2 :=
    intervalIntegral.integral_nonneg (μ := volume) zero_le_one fun _ _ ↦ sq_nonneg _
  rw [hid]
  rcases h with hlt | ⟨hle, hB⟩
  · have hΔ : 0 < 1 - hillDiscriminant q lam ^ 2 / 4 := by
      have : hillDiscriminant q lam ^ 2 < 4 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (hillDiscriminant q lam)]
      linarith
    linarith [mul_pos hΔ hφ_pos]
  · have hΔ : 0 ≤ 1 - hillDiscriminant q lam ^ 2 / 4 := by
      have : hillDiscriminant q lam ^ 2 ≤ 4 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (hillDiscriminant q lam)]
      linarith
    have h1_pos : 0 < ∫ s in (0 : ℝ)..1,
        (B * hillTheta q lam s - ((A - D) / 2) * hillPhi q lam s) ^ 2 :=
      intervalIntegral.integral_pos zero_lt_one (hcomb_c.pow 2) (fun _ _ ↦ sq_nonneg _)
        ⟨0, left_mem_Icc.mpr zero_le_one, by
          simp only [hillTheta_zero, mul_one, hillPhi_zero, mul_zero, sub_zero]
          exact sq_pos_of_ne_zero hB⟩
    linarith [mul_nonneg hΔ hφ_pos.le]

/-- **Strict local extremum at double eigenvalues**: if `hillFundMat q lam 1 = s • 1` (`s = ±1`),
then `s * (hillDiscriminant q μ - 2 * s) < 0` on a punctured neighborhood of `lam`. -/
theorem hillDiscriminant_strictLocalExtremum_of_eq_smul {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) {lam s : ℝ} (hs : s ^ 2 = 1)
    (hM : hillFundMat q lam 1 = s • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    ∃ δ > 0, ∀ μ : ℝ, 0 < |μ - lam| → |μ - lam| < δ →
      s * (hillDiscriminant q μ - 2 * s) < 0 := by
  have hA : hillTheta q lam 1 = s := by
    have := congrFun (congrFun hM 0) 0; rw [hillFundMat_def] at this; simpa using this
  have hC : hillThetaDeriv q lam 1 = 0 := by
    have := congrFun (congrFun hM 1) 0; rw [hillFundMat_def] at this; simpa using this
  have hB : hillPhi q lam 1 = 0 := by
    have := congrFun (congrFun hM 0) 1; rw [hillFundMat_def] at this; simpa using this
  have hD : hillPhiDeriv q lam 1 = s := by
    have := congrFun (congrFun hM 1) 1; rw [hillFundMat_def] at this; simpa using this
  have hθ_c := (isRealHillSolOn_hillTheta hq lam).continuousOn
  have hφ_c := (isRealHillSolOn_hillPhi hq lam).continuousOn
  let I : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ := fun f g t ↦ ∫ u in (0 : ℝ)..t, f u * g u
  have hI_cont : ∀ f g : ℝ → ℝ, ContinuousOn f (Icc 0 1) → ContinuousOn g (Icc 0 1) →
      ContinuousOn (I f g) (Icc 0 1) := fun f g hf hg ↦ by
    have hi : IntervalIntegrable (fun u ↦ f u * g u) volume 0 1 :=
      intervalIntegrable_real_prod hf hg (right_mem_Icc.mpr zero_le_one)
    have hio : IntegrableOn (fun u ↦ f u * g u) (uIcc 0 1) volume := by
      rw [uIcc_of_le (zero_le_one (α := ℝ))]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hi
    rw [← uIcc_of_le (zero_le_one (α := ℝ))]
    exact intervalIntegral.continuousOn_primitive_interval hio
  let G : ℝ → ℝ := fun μ ↦
    ∫ t in (0 : ℝ)..1,
      ((hillTheta q lam t * I (hillTheta q μ) (hillPhi q lam) t -
          hillPhi q lam t * I (hillTheta q μ) (hillTheta q lam) t) * hillPhi q lam t -
        (hillTheta q lam t * I (hillPhi q μ) (hillPhi q lam) t -
          hillPhi q lam t * I (hillPhi q μ) (hillTheta q lam) t) * hillTheta q lam t)
  have hG_eq : ∀ μ : ℝ, s * (hillDiscriminant q μ - 2 * s) = (μ - lam) ^ 2 * G μ := by
    intro μ
    have hd := hillDiscriminant_sub_eq hq μ lam
    have hΔlam : hillDiscriminant q lam = 2 * s := by rw [hillDiscriminant_def, hA, hD]; ring
    rw [hΔlam, hA, hB, hC, hD] at hd
    have hdiff_int : (∫ s in (0 : ℝ)..1, hillTheta q μ s * hillPhi q lam s) -
        ∫ s in (0 : ℝ)..1, hillPhi q μ s * hillTheta q lam s =
        (μ - lam) * G μ := by
      have hi_θμ := (isRealHillSolOn_hillTheta hq μ).continuousOn
      have hi_φμ := (isRealHillSolOn_hillPhi hq μ).continuousOn
      have hi1 := intervalIntegrable_real_prod hi_θμ hφ_c (right_mem_Icc.mpr zero_le_one)
      have hi2 := intervalIntegrable_real_prod hi_φμ hθ_c (right_mem_Icc.mpr zero_le_one)
      have heq0 : (∫ s in (0 : ℝ)..1, hillTheta q μ s * hillPhi q lam s) -
          ∫ s in (0 : ℝ)..1, hillPhi q μ s * hillTheta q lam s =
          ∫ t in (0 : ℝ)..1, ((hillTheta q μ t - hillTheta q lam t) * hillPhi q lam t -
            (hillPhi q μ t - hillPhi q lam t) * hillTheta q lam t) := by
        rw [← intervalIntegral.integral_sub hi1 hi2]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        ring
      rw [heq0, ← intervalIntegral.integral_const_mul (μ - lam)]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      rw [hillTheta_sub_hillTheta_eq hq μ lam ht, hillPhi_sub_hillPhi_eq hq μ lam ht]
      dsimp only [I]; ring
    have hs1 : s * s = 1 := by simpa [sq] using hs
    calc s * (hillDiscriminant q μ - 2 * s)
        = s * ((μ - lam) * (s * (∫ u in (0 : ℝ)..1, hillTheta q μ u * hillPhi q lam u) -
            0 * (∫ u in (0 : ℝ)..1, hillTheta q μ u * hillTheta q lam u) +
            0 * (∫ u in (0 : ℝ)..1, hillPhi q μ u * hillPhi q lam u) -
            s * (∫ u in (0 : ℝ)..1, hillPhi q μ u * hillTheta q lam u))) := by rw [hd]
      _ = (s * s) * (μ - lam) * ((∫ u in (0 : ℝ)..1, hillTheta q μ u * hillPhi q lam u) -
            ∫ u in (0 : ℝ)..1, hillPhi q μ u * hillTheta q lam u) := by ring
      _ = (μ - lam) ^ 2 * G μ := by rw [hs1, one_mul, hdiff_int]; ring
  let F : ℝ → ℝ := fun t ↦
    I (hillTheta q lam) (hillTheta q lam) t * I (hillPhi q lam) (hillPhi q lam) t -
      (I (hillTheta q lam) (hillPhi q lam) t) ^ 2
  have hF_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt F
        (-((hillTheta q lam t * I (hillTheta q lam) (hillPhi q lam) t -
            hillPhi q lam t * I (hillTheta q lam) (hillTheta q lam) t) * hillPhi q lam t -
          (hillTheta q lam t * I (hillPhi q lam) (hillPhi q lam) t -
            hillPhi q lam t * I (hillPhi q lam) (hillTheta q lam) t) * hillTheta q lam t))
        (Icc 0 1) t := fun t ht ↦ by
    have hd1 := hasDerivWithinAt_primitive_Icc_real zero_le_one
      (f := fun u ↦ hillTheta q lam u * hillTheta q lam u) (hθ_c.mul hθ_c) ht
    have hd2 := hasDerivWithinAt_primitive_Icc_real zero_le_one
      (f := fun u ↦ hillPhi q lam u * hillPhi q lam u) (hφ_c.mul hφ_c) ht
    have hd3 := hasDerivWithinAt_primitive_Icc_real zero_le_one
      (f := fun u ↦ hillTheta q lam u * hillPhi q lam u) (hθ_c.mul hφ_c) ht
    have hI_sym : I (hillPhi q lam) (hillTheta q lam) t = I (hillTheta q lam) (hillPhi q lam) t :=
      intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
    have hF_eq : F = fun t ↦ I (hillTheta q lam) (hillTheta q lam) t *
        I (hillPhi q lam) (hillPhi q lam) t -
        I (hillTheta q lam) (hillPhi q lam) t * I (hillTheta q lam) (hillPhi q lam) t := by
      ext u; simp only [F, sq]
    rw [hF_eq]
    refine ((hd1.mul hd2).sub (hd3.mul hd3)).congr_deriv ?_
    dsimp only [I] at hI_sym ⊢
    rw [hI_sym]; ring
  have hG_lam : G lam = -F 1 := by
    have hF_cont : ContinuousOn F (Icc 0 1) :=
      ((hI_cont _ _ hθ_c hθ_c).mul (hI_cont _ _ hφ_c hφ_c)).sub ((hI_cont _ _ hθ_c hφ_c).pow 2)
    have hint_g : IntervalIntegrable (fun t ↦
        (hillTheta q lam t * I (hillTheta q lam) (hillPhi q lam) t -
            hillPhi q lam t * I (hillTheta q lam) (hillTheta q lam) t) * hillPhi q lam t -
          (hillTheta q lam t * I (hillPhi q lam) (hillPhi q lam) t -
            hillPhi q lam t * I (hillPhi q lam) (hillTheta q lam) t) * hillTheta q lam t)
        volume 0 1 :=
      ((((hθ_c.mul (hI_cont _ _ hθ_c hφ_c)).sub (hφ_c.mul (hI_cont _ _ hθ_c hθ_c))).mul hφ_c).sub
        (((hθ_c.mul (hI_cont _ _ hφ_c hφ_c)).sub (hφ_c.mul (hI_cont _ _ hφ_c hθ_c))).mul
          hθ_c)).intervalIntegrable_of_Icc zero_le_one
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont
      (fun t ht ↦ (hF_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      hint_g.neg
    have hF0 : F 0 = 0 := by simp [F, I]
    rw [intervalIntegral.integral_neg] at hftc
    change -G lam = F 1 - F 0 at hftc
    linarith
  have hF1_pos : 0 < F 1 := by
    let a := I (hillTheta q lam) (hillTheta q lam) 1
    let b := I (hillTheta q lam) (hillPhi q lam) 1
    let d := I (hillPhi q lam) (hillPhi q lam) 1
    have hd_pos : 0 < d := by
      obtain ⟨t, ht, hne⟩ := (isRealHillSolOn_hillPhi hq lam).complex.exists_ne_zero_of_init_ne_zero
        zero_lt_one (Or.inr (by simp))
      simpa [d, I, sq] using intervalIntegral.integral_pos zero_lt_one (hφ_c.pow 2)
        (fun _ _ ↦ sq_nonneg _) ⟨t, ht, sq_pos_iff.mpr (Complex.ofReal_ne_zero.mp hne)⟩
    let c : ℝ := b / d
    have hcomb_pos : 0 < ∫ s in (0 : ℝ)..1, (hillTheta q lam s - c * hillPhi q lam s) ^ 2 :=
      intervalIntegral.integral_pos zero_lt_one ((hθ_c.sub (continuousOn_const.mul hφ_c)).pow 2)
        (fun _ _ ↦ sq_nonneg _) ⟨0, left_mem_Icc.mpr zero_le_one, by simp⟩
    have hi_θ2 := intervalIntegrable_real_prod hθ_c hθ_c (right_mem_Icc.mpr zero_le_one)
    have hi_θφ := intervalIntegrable_real_prod hθ_c hφ_c (right_mem_Icc.mpr zero_le_one)
    have hi_φ2 := intervalIntegrable_real_prod hφ_c hφ_c (right_mem_Icc.mpr zero_le_one)
    have hcomb_eq : (∫ s in (0 : ℝ)..1, (hillTheta q lam s - c * hillPhi q lam s) ^ 2) =
        F 1 / d := by
      have hfun : (fun s ↦ (hillTheta q lam s - c * hillPhi q lam s) ^ 2) =
          fun s ↦ hillTheta q lam s * hillTheta q lam s -
            2 * c * (hillTheta q lam s * hillPhi q lam s) +
            c ^ 2 * (hillPhi q lam s * hillPhi q lam s) := by ext s; ring
      rw [hfun, intervalIntegral.integral_add (hi_θ2.sub (hi_θφ.const_mul _))
          (hi_φ2.const_mul _),
        intervalIntegral.integral_sub hi_θ2 (hi_θφ.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      change a - 2 * c * b + c ^ 2 * d = (a * d - b ^ 2) / d
      dsimp only [c]; field_simp [hd_pos.ne']; ring
    rw [hcomb_eq] at hcomb_pos
    exact (div_pos_iff_of_pos_right hd_pos).mp hcomb_pos
  have hG_lam_neg : G lam < 0 := by linarith
  have hG_pos : 0 < -G lam := neg_pos.mpr hG_lam_neg
  obtain ⟨C, hC, hlip⟩ := exists_lip_bound_hillTheta_hillPhi hq lam
  obtain ⟨Mθ, hMθ⟩ := isCompact_Icc.exists_bound_of_continuousOn hθ_c
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_c
  let M : ℝ := max (max Mθ Mφ) 0
  have hM : 0 ≤ M := le_max_right _ _
  have hMθ_le : ∀ t ∈ Icc (0 : ℝ) 1, |hillTheta q lam t| ≤ M := fun t ht ↦
    (hMθ t ht).trans ((le_max_left Mθ Mφ).trans (le_max_left _ 0))
  have hMφ_le : ∀ t ∈ Icc (0 : ℝ) 1, |hillPhi q lam t| ≤ M := fun t ht ↦
    (hMφ t ht).trans ((le_max_right Mθ Mφ).trans (le_max_left _ 0))
  let K : ℝ := 4 * C * M ^ 3 + 1
  have hK : 0 < K := by positivity
  refine ⟨min 1 ((-G lam) / (2 * K)), by positivity, fun μ hpos hlt ↦ ?_⟩
  have h1 : |μ - lam| ≤ 1 := hlt.le.trans (min_le_left _ _)
  have hmem : μ ∈ Icc (lam - 1) (lam + 1) := by
    have := abs_le.mp h1; exact ⟨by linarith, by linarith⟩
  have hG_diff : |G μ - G lam| ≤ 4 * C * M ^ 3 * |μ - lam| := by
    have hθμ_c := (isRealHillSolOn_hillTheta hq μ).continuousOn
    have hφμ_c := (isRealHillSolOn_hillPhi hq μ).continuousOn
    have hI_diff : ∀ t ∈ Icc (0 : ℝ) 1,
        |I (hillTheta q μ) (hillPhi q lam) t - I (hillTheta q lam) (hillPhi q lam) t| ≤
          C * M * |μ - lam| ∧
        |I (hillTheta q μ) (hillTheta q lam) t - I (hillTheta q lam) (hillTheta q lam) t| ≤
          C * M * |μ - lam| ∧
        |I (hillPhi q μ) (hillPhi q lam) t - I (hillPhi q lam) (hillPhi q lam) t| ≤
          C * M * |μ - lam| ∧
        |I (hillPhi q μ) (hillTheta q lam) t - I (hillPhi q lam) (hillTheta q lam) t| ≤
          C * M * |μ - lam| := by
      intro t ht
      have bd : ∀ f₁ f₂ g : ℝ → ℝ, ContinuousOn f₁ (Icc 0 1) → ContinuousOn f₂ (Icc 0 1) →
          ContinuousOn g (Icc 0 1) →
          (∀ u ∈ Icc (0 : ℝ) 1, |f₁ u - f₂ u| ≤ C * |μ - lam|) →
          (∀ u ∈ Icc (0 : ℝ) 1, |g u| ≤ M) →
          |I f₁ g t - I f₂ g t| ≤ C * M * |μ - lam| := fun f₁ f₂ g hf₁ hf₂ hg hf hgM ↦ by
        have hi1 := intervalIntegrable_real_prod hf₁ hg ht
        have hi2 := intervalIntegrable_real_prod hf₂ hg ht
        dsimp only [I]
        rw [← intervalIntegral.integral_sub hi1 hi2]
        calc |∫ u in (0 : ℝ)..t, (f₁ u * g u - f₂ u * g u)|
            ≤ ∫ u in (0 : ℝ)..t, |f₁ u * g u - f₂ u * g u| :=
              intervalIntegral.abs_integral_le_integral_abs ht.1
          _ ≤ ∫ u in (0 : ℝ)..t, C * |μ - lam| * M := by
              refine intervalIntegral.integral_mono_on ht.1 (hi1.sub hi2).abs
                intervalIntegrable_const fun u hu ↦ ?_
              have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans ht.2⟩
              rw [← sub_mul, abs_mul]
              exact mul_le_mul (hf u hu1) (hgM u hu1) (abs_nonneg _) (by positivity)
          _ = t * (C * |μ - lam| * M) := by simp; ring
          _ ≤ 1 * (C * |μ - lam| * M) := mul_le_mul_of_nonneg_right ht.2 (by positivity)
          _ = C * M * |μ - lam| := by ring
      exact ⟨bd _ _ _ hθμ_c hθ_c hφ_c (fun u hu ↦ (hlip μ hmem u hu).1) hMφ_le,
             bd _ _ _ hθμ_c hθ_c hθ_c (fun u hu ↦ (hlip μ hmem u hu).1) hMθ_le,
             bd _ _ _ hφμ_c hφ_c hφ_c (fun u hu ↦ (hlip μ hmem u hu).2.1) hMφ_le,
             bd _ _ _ hφμ_c hφ_c hθ_c (fun u hu ↦ (hlip μ hmem u hu).2.1) hMθ_le⟩
    have hc_μ : ContinuousOn (fun t ↦
        (hillTheta q lam t * I (hillTheta q μ) (hillPhi q lam) t -
            hillPhi q lam t * I (hillTheta q μ) (hillTheta q lam) t) * hillPhi q lam t -
          (hillTheta q lam t * I (hillPhi q μ) (hillPhi q lam) t -
            hillPhi q lam t * I (hillPhi q μ) (hillTheta q lam) t) * hillTheta q lam t)
        (Icc 0 1) :=
      (((hθ_c.mul (hI_cont _ _ hθμ_c hφ_c)).sub
          (hφ_c.mul (hI_cont _ _ hθμ_c hθ_c))).mul hφ_c).sub
        (((hθ_c.mul (hI_cont _ _ hφμ_c hφ_c)).sub
          (hφ_c.mul (hI_cont _ _ hφμ_c hθ_c))).mul hθ_c)
    have hc_lam : ContinuousOn (fun t ↦
        (hillTheta q lam t * I (hillTheta q lam) (hillPhi q lam) t -
            hillPhi q lam t * I (hillTheta q lam) (hillTheta q lam) t) * hillPhi q lam t -
          (hillTheta q lam t * I (hillPhi q lam) (hillPhi q lam) t -
            hillPhi q lam t * I (hillPhi q lam) (hillTheta q lam) t) * hillTheta q lam t)
        (Icc 0 1) :=
      (((hθ_c.mul (hI_cont _ _ hθ_c hφ_c)).sub
          (hφ_c.mul (hI_cont _ _ hθ_c hθ_c))).mul hφ_c).sub
        (((hθ_c.mul (hI_cont _ _ hφ_c hφ_c)).sub
          (hφ_c.mul (hI_cont _ _ hφ_c hθ_c))).mul hθ_c)
    have hi_μ := hc_μ.intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hi_lam := hc_lam.intervalIntegrable_of_Icc (μ := volume) zero_le_one
    dsimp only [G]
    rw [← intervalIntegral.integral_sub hi_μ hi_lam]
    calc |∫ t in (0 : ℝ)..1, _|
        ≤ ∫ t in (0 : ℝ)..1, 4 * C * M ^ 3 * |μ - lam| := by
          refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
            (intervalIntegral.integral_mono_on zero_le_one (hi_μ.sub hi_lam).abs
              intervalIntegrable_const fun t ht ↦ ?_)
          obtain ⟨d1, d2, d3, d4⟩ := hI_diff t ht
          have htM := hMθ_le t ht
          have hpM := hMφ_le t ht
          have hexpr :
              ((hillTheta q lam t * I (hillTheta q μ) (hillPhi q lam) t -
                  hillPhi q lam t * I (hillTheta q μ) (hillTheta q lam) t) * hillPhi q lam t -
                (hillTheta q lam t * I (hillPhi q μ) (hillPhi q lam) t -
                  hillPhi q lam t * I (hillPhi q μ) (hillTheta q lam) t) * hillTheta q lam t) -
              ((hillTheta q lam t * I (hillTheta q lam) (hillPhi q lam) t -
                  hillPhi q lam t * I (hillTheta q lam) (hillTheta q lam) t) * hillPhi q lam t -
                (hillTheta q lam t * I (hillPhi q lam) (hillPhi q lam) t -
                  hillPhi q lam t * I (hillPhi q lam) (hillTheta q lam) t) * hillTheta q lam t) =
              hillTheta q lam t * hillPhi q lam t *
                (I (hillTheta q μ) (hillPhi q lam) t - I (hillTheta q lam) (hillPhi q lam) t) -
              hillPhi q lam t ^ 2 *
                (I (hillTheta q μ) (hillTheta q lam) t - I (hillTheta q lam) (hillTheta q lam) t) -
              hillTheta q lam t ^ 2 *
                (I (hillPhi q μ) (hillPhi q lam) t - I (hillPhi q lam) (hillPhi q lam) t) +
              hillPhi q lam t * hillTheta q lam t *
                (I (hillPhi q μ) (hillTheta q lam) t - I (hillPhi q lam) (hillTheta q lam) t) := by
            ring
          rw [hexpr]
          have htri : ∀ a b c d : ℝ, |a - b - c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦
            (abs_add_le _ _).trans
              (add_le_add ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
          refine (htri _ _ _ _).trans ?_
          simp only [abs_mul, abs_pow]
          calc |hillTheta q lam t| * |hillPhi q lam t| *
                  |I (hillTheta q μ) (hillPhi q lam) t - I (hillTheta q lam) (hillPhi q lam) t| +
                |hillPhi q lam t| ^ 2 *
                  |I (hillTheta q μ) (hillTheta q lam) t -
                    I (hillTheta q lam) (hillTheta q lam) t| +
                |hillTheta q lam t| ^ 2 *
                  |I (hillPhi q μ) (hillPhi q lam) t - I (hillPhi q lam) (hillPhi q lam) t| +
                |hillPhi q lam t| * |hillTheta q lam t| *
                  |I (hillPhi q μ) (hillTheta q lam) t - I (hillPhi q lam) (hillTheta q lam) t|
              ≤ M * M * (C * M * |μ - lam|) + M ^ 2 * (C * M * |μ - lam|) +
                  M ^ 2 * (C * M * |μ - lam|) + M * M * (C * M * |μ - lam|) := by
                gcongr
            _ = 4 * C * M ^ 3 * |μ - lam| := by ring
      _ = 4 * C * M ^ 3 * |μ - lam| := by simp
  have hG_lt : G μ < 0 := by
    have h1' : |G μ - G lam| < (-G lam) / 2 := by
      calc |G μ - G lam| ≤ K * |μ - lam| := hG_diff.trans (by nlinarith [abs_nonneg (μ - lam)])
        _ < K * ((-G lam) / (2 * K)) := mul_lt_mul_of_pos_left (hlt.trans_le (min_le_right _ _)) hK
        _ = (-G lam) / 2 := by field_simp
    linarith [(abs_lt.mp h1').2]
  rw [hG_eq μ]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (abs_pos.mp hpos)) hG_lt

end GreenAndRegularity

section HyperbolicLimit

private lemma sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  linarith [Real.exp_le_exp.mpr (by linarith : -x ≤ x)]

private lemma exp_neg_mul_cosh_le_one {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Real.exp (-s * t) * Real.cosh (s * t) ≤ 1 := by
  rw [Real.cosh_eq, show -s * t = -(s * t) by ring]
  have h1 : Real.exp (-(s * t)) * Real.exp (s * t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h2 : Real.exp (-(s * t)) ≤ Real.exp (s * t) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hs ht])
  nlinarith [Real.exp_pos (-(s * t))]

private lemma exp_neg_mul_sinh_le {s t τ : ℝ} (hs : 0 ≤ s) (hτt : τ ≤ t) :
    Real.exp (-s * t) * Real.sinh (s * (t - τ)) ≤ Real.exp (-s * τ) := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-(s * (t - τ))) ≤ Real.exp (s * (t - τ)) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hs (sub_nonneg.mpr hτt)])
  have hex : Real.exp (-s * t) * Real.exp (s * (t - τ)) = Real.exp (-s * τ) := by
    rw [← Real.exp_add]; congr 1; ring
  nlinarith [Real.exp_pos (-s * t), Real.exp_pos (-(s * (t - τ)))]

private lemma hyp_sol_growth_bound {q y y' : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    {s : ℝ} (hs : 0 < s) (h : IsRealHillSolOn q (-(s ^ 2)) y y' 0 1) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      |y t| ≤ (|y 0| + |y' 0| / s) *
        Real.exp ((∫ τ in (0 : ℝ)..1, |q τ|) / s) * Real.exp (s * t) := by
  have hq_abs : IntegrableOn (fun τ ↦ |q τ| / s) (Icc 0 1) :=
    (((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hq).abs).div_const s
  let u : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * |y t|
  let M₀ : ℝ := |y 0| + |y' 0| / s
  have hu_c : ContinuousOn u (Icc 0 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      h.continuousOn.abs
  have hgr : ∀ t ∈ Icc (0 : ℝ) 1, u t ≤ M₀ + ∫ τ in (0 : ℝ)..t, (|q τ| / s) * u τ := by
    intro t ht
    have hvoc := h.eq_voc_hyp hs.ne' hq ht
    simp only [sub_zero] at hvoc
    have hsinh_nn : ∀ τ ∈ Icc (0 : ℝ) t, 0 ≤ Real.sinh (s * (t - τ)) := fun τ hτ ↦
      sinh_nonneg_of_nonneg (mul_nonneg hs.le (sub_nonneg.mpr hτ.2))
    have hinit_le :
        Real.exp (-s * t) * (|y 0| * Real.cosh (s * t) + |y' 0| / s * Real.sinh (s * t)) ≤
        M₀ := by
      have hc0 := mul_le_mul_of_nonneg_left (exp_neg_mul_cosh_le_one hs.le ht.1) (abs_nonneg (y 0))
      have hs_exp : Real.exp (-s * t) * Real.sinh (s * t) ≤ 1 := by
        simpa [sub_zero, mul_zero, Real.exp_zero] using
          exp_neg_mul_sinh_le hs.le (t := t) (τ := 0) ht.1
      have hs0 := mul_le_mul_of_nonneg_left hs_exp (div_nonneg (abs_nonneg (y' 0)) hs.le)
      dsimp only [M₀]
      linarith
    have hi_int : IntervalIntegrable (fun τ ↦ Real.sinh (s * (t - τ)) * q τ * y τ) volume 0 t := by
      have hc : ContinuousOn (fun τ ↦ Real.sinh (s * (t - τ))) (Icc 0 1) :=
        (Real.continuous_sinh.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
      have hi1 := intervalIntegrable_real_pot_mul zero_le_one hq 0 h.continuousOn ht
      have hq_sub : IntervalIntegrable (fun τ ↦ q τ * y τ) volume 0 t := by simpa using hi1
      exact (hq_sub.continuousOn_mul (hc.mono (by
        rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2))).congr
        fun τ _ ↦ by simp [mul_assoc]
    have hi_abs : IntervalIntegrable (fun τ ↦ (|q τ| / s) * u τ) volume 0 t := by
      have hu_sub : ContinuousOn u (Icc 0 t) := hu_c.mono (Icc_subset_Icc_right ht.2)
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (by
          have hqI := hq_abs.mono_set (Icc_subset_Icc_right ht.2)
          obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_sub
          refine (hqI.norm.mul_const (max M 0)).mono'
            (hqI.aestronglyMeasurable.mul (hu_sub.aestronglyMeasurable measurableSet_Icc)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left ((hM τ hτ).trans (le_max_left M 0)) (norm_nonneg _))
    have hint_le : Real.exp (-s * t) *
        (|∫ τ in (0 : ℝ)..t, Real.sinh (s * (t - τ)) * q τ * y τ| / s) ≤
        ∫ τ in (0 : ℝ)..t, (|q τ| / s) * u τ := by
      calc Real.exp (-s * t) *
              (|∫ τ in (0 : ℝ)..t, Real.sinh (s * (t - τ)) * q τ * y τ| / s)
          ≤ Real.exp (-s * t) *
              ((∫ τ in (0 : ℝ)..t, |Real.sinh (s * (t - τ)) * q τ * y τ|) / s) := by
            gcongr; exact intervalIntegral.abs_integral_le_integral_abs ht.1
        _ = (Real.exp (-s * t) / s) *
              ∫ τ in (0 : ℝ)..t, |Real.sinh (s * (t - τ)) * q τ * y τ| := by ring
        _ = ∫ τ in (0 : ℝ)..t,
              (Real.exp (-s * t) / s) * |Real.sinh (s * (t - τ)) * q τ * y τ| :=
            (intervalIntegral.integral_const_mul _ _).symm
        _ ≤ ∫ τ in (0 : ℝ)..t, (|q τ| / s) * u τ := by
            refine intervalIntegral.integral_mono_on ht.1
              (hi_int.abs.const_mul _) hi_abs fun τ hτ ↦ ?_
            have hsh := exp_neg_mul_sinh_le hs.le hτ.2
            have hsh_nn := hsinh_nn τ hτ
            rw [abs_mul, abs_mul, abs_of_nonneg hsh_nn]
            calc (Real.exp (-s * t) / s) * (Real.sinh (s * (t - τ)) * |q τ| * |y τ|)
                = ((Real.exp (-s * t) * Real.sinh (s * (t - τ))) * |q τ| * |y τ|) / s := by ring
              _ ≤ (Real.exp (-s * τ) * |q τ| * |y τ|) / s := by gcongr
              _ = (|q τ| / s) * u τ := by dsimp only [u]; ring
    have htri : |y t| ≤ |y 0| * Real.cosh (s * t) + |y' 0| / s * Real.sinh (s * t) +
        |∫ τ in (0 : ℝ)..t, Real.sinh (s * (t - τ)) * q τ * y τ| / s := by
      rw [hvoc]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [abs_mul, abs_of_pos (Real.cosh_pos _)]
      · rw [abs_mul, abs_div, abs_of_pos hs,
          abs_of_nonneg (sinh_nonneg_of_nonneg (mul_nonneg hs.le ht.1))]
      · rw [abs_div, abs_of_pos hs]
    calc u t = Real.exp (-s * t) * |y t| := rfl
      _ ≤ Real.exp (-s * t) * (|y 0| * Real.cosh (s * t) + |y' 0| / s * Real.sinh (s * t) +
            |∫ τ in (0 : ℝ)..t, Real.sinh (s * (t - τ)) * q τ * y τ| / s) :=
          mul_le_mul_of_nonneg_left htri (Real.exp_nonneg _)
      _ = Real.exp (-s * t) * (|y 0| * Real.cosh (s * t) + |y' 0| / s * Real.sinh (s * t)) +
            Real.exp (-s * t) *
              (|∫ τ in (0 : ℝ)..t, Real.sinh (s * (t - τ)) * q τ * y τ| / s) := by ring
      _ ≤ M₀ + ∫ τ in (0 : ℝ)..t, (|q τ| / s) * u τ := add_le_add hinit_le hint_le
  have hle := le_mul_exp_integral_of_le_add_integral_mul_l1 hu_c hq_abs
    (Eventually.of_forall fun _ ↦ by positivity) hgr
  intro t ht
  have hk_int : IntervalIntegrable (fun τ ↦ |q τ| / s) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hq_abs
  have hk_le : (∫ τ in (0 : ℝ)..t, |q τ| / s) ≤ (∫ τ in (0 : ℝ)..1, |q τ|) / s := by
    rw [← intervalIntegral.integral_div]
    exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall fun _ ↦ by positivity) hk_int
  have hu_le : u t ≤ M₀ * Real.exp ((∫ τ in (0 : ℝ)..1, |q τ|) / s) :=
    (hle t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hk_le) (by positivity))
  have hex_mul : Real.exp (s * t) * u t = |y t| := by
    dsimp only [u]
    rw [← mul_assoc, ← Real.exp_add, show s * t + -s * t = 0 by ring, Real.exp_zero, one_mul]
  calc |y t| = Real.exp (s * t) * u t := hex_mul.symm
    _ ≤ Real.exp (s * t) * (M₀ * Real.exp ((∫ τ in (0 : ℝ)..1, |q τ|) / s)) :=
        mul_le_mul_of_nonneg_left hu_le (Real.exp_nonneg _)
    _ = M₀ * Real.exp ((∫ τ in (0 : ℝ)..1, |q τ|) / s) * Real.exp (s * t) := by ring

/-- **Hyperbolic divergence as `λ → -∞`**: `hillDiscriminant q lam → +∞` as `lam → -∞`. -/
theorem tendsto_hillDiscriminant_atBot {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    Tendsto (hillDiscriminant q) atBot atTop := by
  let Q₁ : ℝ := ∫ τ in (0 : ℝ)..1, |q τ|
  have hQ₁ : 0 ≤ Q₁ := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  rw [tendsto_atBot_atTop]
  intro B
  let s₀ : ℝ := max 1 (max (8 * (Q₁ + 1) * Real.exp 1) (Real.log (2 * max B 1)))
  have hs₀_ge1 : 1 ≤ s₀ := le_max_left _ _
  have hs₀_pos : 0 < s₀ := by linarith
  refine ⟨-(s₀ ^ 2), fun lam hlam ↦ ?_⟩
  let s : ℝ := Real.sqrt (-lam)
  have hs_ge : s₀ ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  have hs_pos : 0 < s := lt_of_lt_of_le hs₀_pos hs_ge
  have hlam_eq : lam = -(s ^ 2) := by
    have : 0 ≤ -lam := by nlinarith
    simp only [s, Real.sq_sqrt this, neg_neg]
  rw [hlam_eq]
  have hθ_sol := isRealHillSolOn_hillTheta hq (-(s ^ 2))
  have hφ_sol := isRealHillSolOn_hillPhi hq (-(s ^ 2))
  have hθ_bd := hyp_sol_growth_bound hq hs_pos hθ_sol
  have hφ_bd := hyp_sol_growth_bound hq hs_pos hφ_sol
  have hθ_voc := hθ_sol.eq_voc_hyp hs_pos.ne' hq (right_mem_Icc.mpr zero_le_one)
  have hφ_voc := hφ_sol.deriv_eq_voc_hyp s hq (right_mem_Icc.mpr zero_le_one)
  simp only [hillTheta_zero, hillThetaDeriv_zero, hillPhi_zero, hillPhiDeriv_zero,
    sub_zero, one_mul, zero_div, mul_one, zero_mul, add_zero] at hθ_voc hφ_voc
  have hq_s_le : Q₁ / s ≤ 1 := by
    have : 8 * (Q₁ + 1) * Real.exp 1 ≤ s :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs_ge
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    rw [div_le_one hs_pos]; nlinarith
  have hexp_qs : Real.exp (Q₁ / s) ≤ Real.exp 1 := Real.exp_le_exp.mpr hq_s_le
  have hrem_small : 2 * (Q₁ / s) * Real.exp (Q₁ / s) ≤ 1 / 2 := by
    have h8 : 8 * (Q₁ + 1) * Real.exp 1 ≤ s :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs_ge
    have hqs : Q₁ / s ≤ 1 / (8 * Real.exp 1) := by
      rw [div_le_div_iff₀ hs_pos (by positivity)]
      nlinarith [Real.exp_pos 1]
    calc 2 * (Q₁ / s) * Real.exp (Q₁ / s)
        ≤ 2 * (1 / (8 * Real.exp 1)) * Real.exp 1 := by gcongr
      _ = 1 / 4 := by field_simp; norm_num
      _ ≤ 1 / 2 := by norm_num
  have hrem1 : |∫ τ in (0 : ℝ)..1, Real.sinh (s * (1 - τ)) * q τ * hillTheta q (-(s ^ 2)) τ| / s ≤
      (Q₁ / s) * Real.exp (Q₁ / s) * Real.exp s := by
    have hi : IntervalIntegrable (fun τ ↦ Real.sinh (s * (1 - τ)) * q τ * hillTheta q (-(s ^ 2)) τ)
        volume 0 1 := by
      have hc : ContinuousOn (fun τ ↦ Real.sinh (s * (1 - τ))) (uIcc 0 1) :=
        (Real.continuous_sinh.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
      simpa [mul_assoc] using (intervalIntegrable_real_pot_mul zero_le_one hq 0 hθ_sol.continuousOn
        (right_mem_Icc.mpr zero_le_one)).continuousOn_mul hc
    have hbd : ∫ τ in (0 : ℝ)..1, |Real.sinh (s * (1 - τ)) * q τ * hillTheta q (-(s ^ 2)) τ| ≤
        Q₁ * Real.exp (Q₁ / s) * Real.exp s := by
      have hconst_i : IntervalIntegrable
          (fun τ ↦ |q τ| * (Real.exp (Q₁ / s) * Real.exp s)) volume 0 1 := hq.abs.mul_const _
      calc ∫ τ in (0 : ℝ)..1, |Real.sinh (s * (1 - τ)) * q τ * hillTheta q (-(s ^ 2)) τ|
          ≤ ∫ τ in (0 : ℝ)..1, |q τ| * (Real.exp (Q₁ / s) * Real.exp s) := by
            refine intervalIntegral.integral_mono_on zero_le_one hi.abs hconst_i fun τ hτ ↦ ?_
            have hsh_nn : 0 ≤ Real.sinh (s * (1 - τ)) :=
              sinh_nonneg_of_nonneg (mul_nonneg hs_pos.le (sub_nonneg.mpr hτ.2))
            have hsh_exp : Real.sinh (s * (1 - τ)) * Real.exp (s * τ) ≤ Real.exp s := by
              have h3 : Real.sinh (s * (1 - τ)) ≤ Real.exp (s * (1 - τ)) := by
                rw [Real.sinh_eq]
                have hle :=
                  Real.exp_le_exp.mpr (by nlinarith [hτ.2] : -(s * (1 - τ)) ≤ s * (1 - τ))
                linarith [Real.exp_pos (-(s * (1 - τ))), Real.exp_pos (s * (1 - τ))]
              calc Real.sinh (s * (1 - τ)) * Real.exp (s * τ)
                  ≤ Real.exp (s * (1 - τ)) * Real.exp (s * τ) :=
                    mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)
                _ = Real.exp s := by rw [← Real.exp_add]; congr 1; ring
            have hθτ := hθ_bd τ hτ
            simp only [hillTheta_zero, hillThetaDeriv_zero, abs_one, abs_zero, zero_div,
              add_zero, one_mul] at hθτ
            rw [abs_mul, abs_mul, abs_of_nonneg hsh_nn]
            calc Real.sinh (s * (1 - τ)) * |q τ| * |hillTheta q (-(s ^ 2)) τ|
                ≤ Real.sinh (s * (1 - τ)) * |q τ| *
                    (Real.exp (Q₁ / s) * Real.exp (s * τ)) := by gcongr
              _ = |q τ| * (Real.exp (Q₁ / s) * (Real.sinh (s * (1 - τ)) * Real.exp (s * τ))) := by
                  ring
              _ ≤ |q τ| * (Real.exp (Q₁ / s) * Real.exp s) := by gcongr
        _ = Q₁ * Real.exp (Q₁ / s) * Real.exp s := by
            rw [intervalIntegral.integral_mul_const]; dsimp only [Q₁]; ring
    calc |∫ τ in (0 : ℝ)..1, Real.sinh (s * (1 - τ)) * q τ * hillTheta q (-(s ^ 2)) τ| / s
        ≤ (∫ τ in (0 : ℝ)..1, |Real.sinh (s * (1 - τ)) * q τ * hillTheta q (-(s ^ 2)) τ|) / s :=
          div_le_div_of_nonneg_right
            (intervalIntegral.abs_integral_le_integral_abs zero_le_one) hs_pos.le
      _ ≤ (Q₁ * Real.exp (Q₁ / s) * Real.exp s) / s := div_le_div_of_nonneg_right hbd hs_pos.le
      _ = (Q₁ / s) * Real.exp (Q₁ / s) * Real.exp s := by ring
  have hrem2 : |∫ τ in (0 : ℝ)..1, Real.cosh (s * (1 - τ)) * q τ * hillPhi q (-(s ^ 2)) τ| ≤
      (Q₁ / s) * Real.exp (Q₁ / s) * Real.exp s := by
    have hi : IntervalIntegrable (fun τ ↦ Real.cosh (s * (1 - τ)) * q τ * hillPhi q (-(s ^ 2)) τ)
        volume 0 1 := by
      have hc : ContinuousOn (fun τ ↦ Real.cosh (s * (1 - τ))) (uIcc 0 1) :=
        (Real.continuous_cosh.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
      simpa [mul_assoc] using (intervalIntegrable_real_pot_mul zero_le_one hq 0 hφ_sol.continuousOn
        (right_mem_Icc.mpr zero_le_one)).continuousOn_mul hc
    have hconst_i : IntervalIntegrable (fun τ ↦ |q τ| * ((1 / s) * Real.exp (Q₁ / s) * Real.exp s))
        volume 0 1 := hq.abs.mul_const _
    calc |∫ τ in (0 : ℝ)..1, Real.cosh (s * (1 - τ)) * q τ * hillPhi q (-(s ^ 2)) τ|
        ≤ ∫ τ in (0 : ℝ)..1, |Real.cosh (s * (1 - τ)) * q τ * hillPhi q (-(s ^ 2)) τ| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ τ in (0 : ℝ)..1, |q τ| * ((1 / s) * Real.exp (Q₁ / s) * Real.exp s) := by
          refine intervalIntegral.integral_mono_on zero_le_one hi.abs hconst_i fun τ hτ ↦ ?_
          have hch_pos := (Real.cosh_pos (s * (1 - τ))).le
          have hch_exp : Real.cosh (s * (1 - τ)) * Real.exp (s * τ) ≤ Real.exp s := by
            rw [Real.cosh_eq]
            have hle := Real.exp_le_exp.mpr (by nlinarith [hτ.2] : -(s * (1 - τ)) ≤ s * (1 - τ))
            calc (Real.exp (s * (1 - τ)) + Real.exp (-(s * (1 - τ)))) / 2 * Real.exp (s * τ)
                ≤ Real.exp (s * (1 - τ)) * Real.exp (s * τ) := by
                  nlinarith [Real.exp_pos (s * τ)]
              _ = Real.exp s := by rw [← Real.exp_add]; congr 1; ring
          have hφτ := hφ_bd τ hτ
          simp only [hillPhi_zero, hillPhiDeriv_zero, abs_zero, abs_one, zero_add] at hφτ
          rw [abs_mul, abs_mul, abs_of_nonneg hch_pos]
          calc Real.cosh (s * (1 - τ)) * |q τ| * |hillPhi q (-(s ^ 2)) τ|
              ≤ Real.cosh (s * (1 - τ)) * |q τ| *
                  ((1 / s) * Real.exp (Q₁ / s) * Real.exp (s * τ)) := by gcongr
            _ = |q τ| * ((1 / s) * Real.exp (Q₁ / s) *
                  (Real.cosh (s * (1 - τ)) * Real.exp (s * τ))) := by ring
            _ ≤ |q τ| * ((1 / s) * Real.exp (Q₁ / s) * Real.exp s) := by gcongr
      _ = (Q₁ / s) * Real.exp (Q₁ / s) * Real.exp s := by
          rw [intervalIntegral.integral_mul_const]; dsimp only [Q₁]; ring
  have h2cosh : Real.exp s ≤ 2 * Real.cosh s := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-s)]
  have hΔ_ge : (1 / 2 : ℝ) * Real.exp s ≤ hillDiscriminant q (-(s ^ 2)) := by
    rw [hillDiscriminant_def, hθ_voc, hφ_voc]
    have hrem1_abs :
        |(∫ τ in (0 : ℝ)..1, Real.sinh (s * (1 - τ)) * q τ * hillTheta q (-(s ^ 2)) τ) / s| ≤
          (Q₁ / s) * Real.exp (Q₁ / s) * Real.exp s := by
      rwa [abs_div, abs_of_pos hs_pos]
    have hb1 := (abs_le.mp hrem1_abs).1
    have hb2 := (abs_le.mp hrem2).1
    nlinarith [Real.exp_pos s]
  have hexp_s : 2 * max B 1 ≤ Real.exp s := by
    have hlog : Real.log (2 * max B 1) ≤ s :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs_ge
    exact (Real.log_le_iff_le_exp (by positivity)).mp hlog
  nlinarith [le_max_left B 1]

end HyperbolicLimit

end ODE
