/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Two-Sided $L^1$ Carathéodory Bounds and Global Carathéodory Flows

This module bridges `PaperLib.Analysis.ODE.Caratheodory` and
`PaperLib.Analysis.ODE.NonautonomousFlow` to provide two-sided trajectory bounds and global flow
existence for globally bounded $L^1$-Lipschitz Carathéodory vector fields on real Banach spaces:

1. **Two-sided trajectory bounds**: AC-to-integral equivalence anchored at any base time
   `t₀ ∈ [a, b]` (`ODE.ac_ae_hasDerivAt_iff_eq_add_integral_mem`), and two-sided quantitative $L^1$
   perturbation and uniqueness estimates (`ODE.norm_sub_le_exp_integral_of_integral_add`,
   `ODE.norm_sub_le_exp_integral_of_integral`, `ODE.eqOn_of_integral_of_ae_lipschitz`,
   `ODE.eqOn_of_ac_ae_hasDerivAt_of_ae_lipschitz`) proved from the forward/backward $L^1$
   Bellman–Grönwall inequalities in `PaperLib.Analysis.ODE.Caratheodory`.
2. **Global Carathéodory fields and canonical `ODE.nonautFlow` API**: the global
   $L^1$-Carathéodory-Lipschitz predicate `ODE.IsGlobalCaratheodoryField`, composition
   integrability via `ODE.IsCaratheodoryLipschitzOn.integrableOn_comp`, and global existence,
   regularity, uniqueness, semigroup composition, joint continuity in `(t, x₀)`, and exponential
   $L^1$ Lipschitz dependence for `ODE.nonautFlow` via forward/backward Carathéodory solutions.

## Main declarations

* `ODE.ac_ae_hasDerivAt_iff_eq_add_integral_mem`,
  `ODE.norm_sub_le_exp_integral_of_integral_add`, `ODE.norm_sub_le_exp_integral_of_integral`,
  `ODE.eqOn_of_integral_of_ae_lipschitz`, `ODE.eqOn_of_ac_ae_hasDerivAt_of_ae_lipschitz`.
* `ODE.IsGlobalCaratheodoryField`, `ODE.isGlobalCaratheodoryField_def`,
  `ODE.isGlobalCaratheodoryField_iff`, `ODE.IsGlobalCaratheodoryField.of_ae`,
  `ODE.IsGlobalCaratheodoryField.aestronglyMeasurable`,
  `ODE.IsGlobalCaratheodoryField.exists_bounds`,
  `ODE.IsGlobalCaratheodoryField.ae_continuous`, `ODE.IsGlobalCaratheodoryField.mono`,
  `ODE.IsGlobalCaratheodoryField.exists_isCaratheodoryLipschitzOn`,
  `ODE.IsGlobalCaratheodoryField.integrableOn_comp`.
* `ODE.IsGlobalCaratheodoryField.continuousOn_nonautFlow`,
  `ODE.IsGlobalCaratheodoryField.nonautFlow_eq_integral`,
  `ODE.IsGlobalCaratheodoryField.absolutelyContinuousOnInterval_nonautFlow`,
  `ODE.IsGlobalCaratheodoryField.ae_hasDerivAt_nonautFlow`,
  `ODE.IsGlobalCaratheodoryField.eqOn_nonautFlow_of_integral`,
  `ODE.IsGlobalCaratheodoryField.nonautFlow_comp`,
  `ODE.IsGlobalCaratheodoryField.norm_nonautFlow_sub_le`,
  `ODE.IsGlobalCaratheodoryField.continuous_nonautFlow_state`,
  `ODE.IsGlobalCaratheodoryField.continuousOn_nonautFlow_prod`.

## References

* Nicholas Karris, Evangelos A. Nikitopoulos, Ioannis G. Kevrekidis, Seungjoon Lee, Alexander
  Cloninger, *Using Linearized Optimal Transport to Predict the Evolution of Stochastic Particle
  Systems*, arXiv:2408.01857 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace ODE

/-! ### Common measure and interval helpers -/

section Helpers

private lemma integrableOn_mul_continuousOn {k u : ℝ → ℝ} {a b : ℝ}
    (hk : IntegrableOn k (Icc a b)) (hu : ContinuousOn u (Icc a b)) :
    IntegrableOn (fun s ↦ k s * u s) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine (hk.norm.mul_const (max M 0)).mono'
    (hk.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

private lemma integrableOn_max_zero {f : ℝ → ℝ} {s : Set ℝ} (hf : IntegrableOn f s) :
    IntegrableOn (fun t ↦ max (f t) 0) s := by
  refine hf.norm.mono' (hf.aestronglyMeasurable.sup aestronglyMeasurable_const) ?_
  filter_upwards with t
  change ‖max (f t) 0‖ ≤ ‖f t‖
  rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
  exact max_le (le_abs_self _) (abs_nonneg _)

private lemma intervalIntegrable_of_integrableOn_Icc {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a b c d : ℝ} (hg : IntegrableOn g (Icc a b))
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) :
    IntervalIntegrable g volume c d := by
  rw [intervalIntegrable_iff]
  exact (hg.mono_set (uIcc_subset_Icc hc hd)).mono_set uIoc_subset_uIcc

private lemma ae_restrict_Icc_of_Ioo {a b : ℝ} {α : ℝ → Prop}
    (h : ∀ᵐ t ∂volume.restrict (Ioo a b), α t) :
    ∀ᵐ t ∂volume.restrict (Icc a b), α t := by
  rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]

private lemma abs_integral_le_integral_of_nonneg {L : ℝ → ℝ} {a b t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) (hL : IntegrableOn L (Icc a b))
    (hL₀ : ∀ s, 0 ≤ L s) :
    |∫ s in t₀..t, L s| ≤ ∫ s in a..b, L s := by
  have hLi := (intervalIntegrable_iff_integrableOn_Icc_of_le (ht₀.1.trans ht₀.2)).mpr hL
  rcases le_total t₀ t with hle | hle
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hle fun _ _ ↦ hL₀ _)]
    exact intervalIntegral.integral_mono_interval ht₀.1 hle ht.2 (Eventually.of_forall hL₀) hLi
  · rw [intervalIntegral.integral_symm, abs_neg,
      abs_of_nonneg (intervalIntegral.integral_nonneg hle fun _ _ ↦ hL₀ _)]
    exact intervalIntegral.integral_mono_interval ht.1 hle ht₀.2 (Eventually.of_forall hL₀) hLi

end Helpers

/-! ### 1. Two-Sided Trajectory Bounds via `Caratheodory` -/

section L1Gronwall

/-- **Banach-space AC-to-integral characterization anchored at any `t₀ ∈ [a, b]`.**
For `g ∈ L¹([a, b], E)` and `t₀ ∈ [a, b]`, `x` is absolutely continuous on `[a, b]` with
`HasDerivAt x (g t) t` for a.e. `t ∈ (a, b)` iff `x t = x t₀ + ∫ s in t₀..t, g s` on `[a, b]`. -/
theorem ac_ae_hasDerivAt_iff_eq_add_integral_mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {x g : ℝ → E} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hg : IntegrableOn g (Icc a b)) :
    (AbsolutelyContinuousOnInterval x a b ∧
      ∀ᵐ t, t ∈ Ioo a b → HasDerivAt x (g t) t) ↔
    ∀ t ∈ Icc a b, x t = x t₀ + ∫ s in t₀..t, g s := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  have hae_iff : (∀ᵐ t, t ∈ Ioo a b → HasDerivAt x (g t) t) ↔
      ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (g t) t := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, ae_restrict_iff' measurableSet_Ioo]
  have hsplit : ∀ t ∈ Icc a b, (∫ s in a..t₀, g s) + (∫ s in t₀..t, g s) = ∫ s in a..t, g s :=
    fun t ht ↦ intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_integrableOn_Icc hg (left_mem_Icc.mpr hab) ht₀)
      (intervalIntegrable_of_integrableOn_Icc hg ht₀ ht)
  rw [hae_iff, absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab hg]
  constructor
  · intro h t ht
    rw [h t ht, h t₀ ht₀, ← hsplit t ht, add_assoc]
  · intro h t ht
    rw [h t ht, h a (left_mem_Icc.mpr hab), ← hsplit t ht, intervalIntegral.integral_symm a t₀]
    abel

private lemma norm_sub_le_exp_integral_of_integral_add_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ₁ γ₂ f₁ f₂ : ℝ → E} {L η : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hγ₁ : ContinuousOn γ₁ (Icc a b)) (hγ₂ : ContinuousOn γ₂ (Icc a b))
    (hf₁ : IntegrableOn f₁ (Icc a b)) (hf₂ : IntegrableOn f₂ (Icc a b))
    (hL : IntegrableOn L (Icc a b)) (hL₀ : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ L s)
    (hη : IntegrableOn η (Icc a b)) (hη₀ : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ η s)
    (hbound : ∀ᵐ s ∂volume.restrict (Icc a b), ‖f₁ s - f₂ s‖ ≤ L s * ‖γ₁ s - γ₂ s‖ + η s)
    (h₁ : ∀ t ∈ Icc a b, γ₁ t = γ₁ a + ∫ s in a..t, f₁ s)
    (h₂ : ∀ t ∈ Icc a b, γ₂ t = γ₂ a + ∫ s in a..t, f₂ s) :
    ∀ t ∈ Icc a b,
      ‖γ₁ t - γ₂ t‖ ≤ (‖γ₁ a - γ₂ a‖ + ∫ s in a..t, η s) * Real.exp (∫ s in a..t, L s) := by
  have hu_all : ContinuousOn (fun r ↦ ‖γ₁ r - γ₂ r‖) (Icc a b) := (hγ₁.sub hγ₂).norm
  have hLu_all := integrableOn_mul_continuousOn hL hu_all
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  intro t ht
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  let C : ℝ := ‖γ₁ a - γ₂ a‖ + ∫ s in a..t, η s
  have hgr : ∀ r ∈ Icc a t, ‖γ₁ r - γ₂ r‖ ≤ C + ∫ s in a..r, L s * ‖γ₁ s - γ₂ s‖ := by
    intro r hr
    have hrb := hsub hr
    have hf1i := intervalIntegrable_of_integrableOn_Icc hf₁ ha hrb
    have hf2i := intervalIntegrable_of_integrableOn_Icc hf₂ ha hrb
    have hLui := intervalIntegrable_of_integrableOn_Icc hLu_all ha hrb
    have hηi := intervalIntegrable_of_integrableOn_Icc hη ha hrb
    have hpt : ∀ᵐ s, s ∈ Ioc a r → ‖f₁ s - f₂ s‖ ≤ L s * ‖γ₁ s - γ₂ s‖ + η s := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hbound] with s hs hsr
      exact hs (hsub ⟨hsr.1.le, hsr.2.trans hr.2⟩)
    have hη_le : (∫ s in a..r, η s) ≤ ∫ s in a..t, η s :=
      intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
        (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans hsub) hη₀)
        (intervalIntegrable_of_integrableOn_Icc hη ha ht)
    have hdiff_eq : γ₁ r - γ₂ r = (γ₁ a - γ₂ a) + ∫ s in a..r, (f₁ s - f₂ s) := by
      rw [h₁ r hrb, h₂ r hrb, intervalIntegral.integral_sub hf1i hf2i]; abel
    calc ‖γ₁ r - γ₂ r‖
      _ ≤ ‖γ₁ a - γ₂ a‖ + ‖∫ s in a..r, (f₁ s - f₂ s)‖ := by
          rw [hdiff_eq]; exact norm_add_le _ _
      _ ≤ ‖γ₁ a - γ₂ a‖ + ∫ s in a..r, (L s * ‖γ₁ s - γ₂ s‖ + η s) := by
          gcongr; exact intervalIntegral.norm_integral_le_of_norm_le hr.1 hpt (hLui.add hηi)
      _ = ‖γ₁ a - γ₂ a‖ + (∫ s in a..r, η s) + ∫ s in a..r, L s * ‖γ₁ s - γ₂ s‖ := by
          rw [intervalIntegral.integral_add hLui hηi]; ring
      _ ≤ C + ∫ s in a..r, L s * ‖γ₁ s - γ₂ s‖ := by linarith
  exact le_mul_exp_integral_of_le_add_integral_mul_l1 (hu_all.mono hsub)
    (hL.mono_set hsub) (ae_restrict_of_ae_restrict_of_subset hsub hL₀) hgr t ⟨ht.1, le_rfl⟩

/-- **Two-sided inhomogeneous $L^1$ Grönwall distance bound.**
If `γ₁, γ₂` are continuous on `[a, b]` solving `γᵢ t = γᵢ t₀ + ∫ s in t₀..t, fᵢ s` with
`‖f₁ s - f₂ s‖ ≤ L s * ‖γ₁ s - γ₂ s‖ + η s` a.e. on `[a, b]` for nonnegative `L, η ∈ L¹([a, b])`,
then `‖γ₁ t - γ₂ t‖ ≤ (‖γ₁ t₀ - γ₂ t₀‖ + |∫ s in t₀..t, η s|) * Real.exp |∫ s in t₀..t, L s|`
for every `t ∈ [a, b]`. -/
theorem norm_sub_le_exp_integral_of_integral_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ₁ γ₂ f₁ f₂ : ℝ → E} {L η : ℝ → ℝ} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hγ₁ : ContinuousOn γ₁ (Icc a b)) (hγ₂ : ContinuousOn γ₂ (Icc a b))
    (hf₁ : IntegrableOn f₁ (Icc a b)) (hf₂ : IntegrableOn f₂ (Icc a b))
    (hL : IntegrableOn L (Icc a b)) (hL₀ : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ L s)
    (hη : IntegrableOn η (Icc a b)) (hη₀ : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ η s)
    (hbound : ∀ᵐ s ∂volume.restrict (Icc a b), ‖f₁ s - f₂ s‖ ≤ L s * ‖γ₁ s - γ₂ s‖ + η s)
    (h₁ : ∀ t ∈ Icc a b, γ₁ t = γ₁ t₀ + ∫ s in t₀..t, f₁ s)
    (h₂ : ∀ t ∈ Icc a b, γ₂ t = γ₂ t₀ + ∫ s in t₀..t, f₂ s) :
    ∀ t ∈ Icc a b,
      ‖γ₁ t - γ₂ t‖ ≤
        (‖γ₁ t₀ - γ₂ t₀‖ + |∫ s in t₀..t, η s|) * Real.exp |∫ s in t₀..t, L s| := by
  intro t ht
  rcases le_total t₀ t with ht₀t | htt₀
  · have hsub : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left ht₀.1
    have hres := norm_sub_le_exp_integral_of_integral_add_left ht₀.2
      (hγ₁.mono hsub) (hγ₂.mono hsub) (hf₁.mono_set hsub) (hf₂.mono_set hsub)
      (hL.mono_set hsub) (ae_restrict_of_ae_restrict_of_subset hsub hL₀)
      (hη.mono_set hsub) (ae_restrict_of_ae_restrict_of_subset hsub hη₀)
      (ae_restrict_of_ae_restrict_of_subset hsub hbound)
      (fun r hr ↦ h₁ r (hsub hr)) (fun r hr ↦ h₂ r (hsub hr)) t ⟨ht₀t, ht.2⟩
    have hη_nn : 0 ≤ ∫ s in t₀..t, η s := by
      rw [intervalIntegral.integral_of_le ht₀t]
      exact setIntegral_nonneg_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp
        (ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht₀.1 ht.2)) hη₀))
    have hL_nn : 0 ≤ ∫ s in t₀..t, L s := by
      rw [intervalIntegral.integral_of_le ht₀t]
      exact setIntegral_nonneg_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp
        (ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht₀.1 ht.2)) hL₀))
    rwa [abs_of_nonneg hη_nn, abs_of_nonneg hL_nn]
  · have hsub : Icc t t₀ ⊆ Icc a b := Icc_subset_Icc ht.1 ht₀.2
    have hu_all : ContinuousOn (fun r ↦ ‖γ₁ r - γ₂ r‖) (Icc t t₀) :=
      ((hγ₁.sub hγ₂).norm).mono hsub
    have hLu_all := integrableOn_mul_continuousOn (hL.mono_set hsub) hu_all
    let C : ℝ := ‖γ₁ t₀ - γ₂ t₀‖ + ∫ s in t..t₀, η s
    have hgr : ∀ r ∈ Icc t t₀, ‖γ₁ r - γ₂ r‖ ≤ C + ∫ s in r..t₀, L s * ‖γ₁ s - γ₂ s‖ := by
      intro r hr
      have hrb := hsub hr
      have hf1i := intervalIntegrable_of_integrableOn_Icc hf₁ hrb ht₀
      have hf2i := intervalIntegrable_of_integrableOn_Icc hf₂ hrb ht₀
      have hLui := intervalIntegrable_of_integrableOn_Icc hLu_all ⟨hr.1, hr.2⟩ ⟨htt₀, le_rfl⟩
      have hηi := intervalIntegrable_of_integrableOn_Icc hη hrb ht₀
      have hpt : ∀ᵐ s, s ∈ Ioc r t₀ → ‖f₁ s - f₂ s‖ ≤ L s * ‖γ₁ s - γ₂ s‖ + η s := by
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hbound] with s hs hsr
        exact hs (hsub ⟨hr.1.trans hsr.1.le, hsr.2⟩)
      have hη_le : (∫ s in r..t₀, η s) ≤ ∫ s in t..t₀, η s :=
        intervalIntegral.integral_mono_interval hr.1 hr.2 le_rfl
          (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans hsub) hη₀)
          (intervalIntegrable_of_integrableOn_Icc hη ht ht₀)
      have hdiff_eq : γ₁ r - γ₂ r = (γ₁ t₀ - γ₂ t₀) - ∫ s in r..t₀, (f₁ s - f₂ s) := by
        rw [h₁ r hrb, h₂ r hrb, intervalIntegral.integral_symm r t₀,
          intervalIntegral.integral_symm r t₀, intervalIntegral.integral_sub hf1i hf2i]
        abel
      calc ‖γ₁ r - γ₂ r‖
        _ ≤ ‖γ₁ t₀ - γ₂ t₀‖ + ‖∫ s in r..t₀, (f₁ s - f₂ s)‖ := by
            rw [hdiff_eq]; exact norm_sub_le _ _
        _ ≤ ‖γ₁ t₀ - γ₂ t₀‖ + ∫ s in r..t₀, (L s * ‖γ₁ s - γ₂ s‖ + η s) := by
            gcongr; exact intervalIntegral.norm_integral_le_of_norm_le hr.2 hpt (hLui.add hηi)
        _ = ‖γ₁ t₀ - γ₂ t₀‖ + (∫ s in r..t₀, η s) + ∫ s in r..t₀, L s * ‖γ₁ s - γ₂ s‖ := by
            rw [intervalIntegral.integral_add hLui hηi]; ring
        _ ≤ C + ∫ s in r..t₀, L s * ‖γ₁ s - γ₂ s‖ := by linarith
    have hres := le_mul_exp_integral_of_le_add_integral_mul_l1_right hu_all (hL.mono_set hsub)
      (ae_restrict_of_ae_restrict_of_subset hsub hL₀) hgr t ⟨le_rfl, htt₀⟩
    have hη_nn : 0 ≤ ∫ s in t..t₀, η s := by
      rw [intervalIntegral.integral_of_le htt₀]
      exact setIntegral_nonneg_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp
        (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans hsub) hη₀))
    have hL_nn : 0 ≤ ∫ s in t..t₀, L s := by
      rw [intervalIntegral.integral_of_le htt₀]
      exact setIntegral_nonneg_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp
        (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans hsub) hL₀))
    rwa [intervalIntegral.integral_symm t t₀, abs_neg, abs_of_nonneg hη_nn,
      intervalIntegral.integral_symm t t₀, abs_neg, abs_of_nonneg hL_nn]

/-- **Two-sided $L^1$ Grönwall distance bound for Carathéodory ODE trajectories.** -/
theorem norm_sub_le_exp_integral_of_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : ℝ → E → E} {γ₁ γ₂ : ℝ → E} {L : ℝ → ℝ} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hγ₁ : ContinuousOn γ₁ (Icc a b)) (hγ₂ : ContinuousOn γ₂ (Icc a b))
    (hv₁ : IntegrableOn (fun s ↦ v s (γ₁ s)) (Icc a b))
    (hv₂ : IntegrableOn (fun s ↦ v s (γ₂ s)) (Icc a b))
    (hL : IntegrableOn L (Icc a b)) (hL₀ : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ L s)
    (hLip : ∀ᵐ s ∂volume.restrict (Icc a b), ‖v s (γ₁ s) - v s (γ₂ s)‖ ≤ L s * ‖γ₁ s - γ₂ s‖)
    (h₁ : ∀ t ∈ Icc a b, γ₁ t = γ₁ t₀ + ∫ s in t₀..t, v s (γ₁ s))
    (h₂ : ∀ t ∈ Icc a b, γ₂ t = γ₂ t₀ + ∫ s in t₀..t, v s (γ₂ s)) :
    ∀ t ∈ Icc a b, ‖γ₁ t - γ₂ t‖ ≤ ‖γ₁ t₀ - γ₂ t₀‖ * Real.exp |∫ s in t₀..t, L s| := by
  intro t ht
  have h := norm_sub_le_exp_integral_of_integral_add (η := 0) ht₀ hγ₁ hγ₂ hv₁ hv₂ hL hL₀
    integrableOn_zero (Eventually.of_forall fun _ ↦ le_rfl)
    (hLip.mono fun s hs ↦ by simpa only [Pi.zero_apply, add_zero] using hs) h₁ h₂ t ht
  simpa only [Pi.zero_apply, intervalIntegral.integral_zero, abs_zero, add_zero] using h

/-- **Two-sided $L^1$ trajectory uniqueness** on `[a, b]` for Carathéodory integral solutions
agreeing at `t₀ ∈ [a, b]`. -/
theorem eqOn_of_integral_of_ae_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E → E} {γ₁ γ₂ : ℝ → E} {L : ℝ → ℝ} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hγ₁ : ContinuousOn γ₁ (Icc a b)) (hγ₂ : ContinuousOn γ₂ (Icc a b))
    (hv₁ : IntegrableOn (fun s ↦ v s (γ₁ s)) (Icc a b))
    (hv₂ : IntegrableOn (fun s ↦ v s (γ₂ s)) (Icc a b))
    (hL : IntegrableOn L (Icc a b)) (hL₀ : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ L s)
    (hLip : ∀ᵐ s ∂volume.restrict (Icc a b), ‖v s (γ₁ s) - v s (γ₂ s)‖ ≤ L s * ‖γ₁ s - γ₂ s‖)
    (h₁ : ∀ t ∈ Icc a b, γ₁ t = γ₁ t₀ + ∫ s in t₀..t, v s (γ₁ s))
    (h₂ : ∀ t ∈ Icc a b, γ₂ t = γ₂ t₀ + ∫ s in t₀..t, v s (γ₂ s))
    (hinit : γ₁ t₀ = γ₂ t₀) :
    EqOn γ₁ γ₂ (Icc a b) := by
  intro t ht
  have h := norm_sub_le_exp_integral_of_integral ht₀ hγ₁ hγ₂ hv₁ hv₂ hL hL₀ hLip h₁ h₂ t ht
  simp only [hinit, sub_self, norm_zero, zero_mul] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- **Two-sided $L^1$ trajectory uniqueness** on `[a, b]` for absolutely continuous curves solving
`HasDerivAt γᵢ (v s (γᵢ s)) s` a.e. on `(a, b)` and agreeing at `t₀ ∈ [a, b]`. -/
theorem eqOn_of_ac_ae_hasDerivAt_of_ae_lipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {v : ℝ → E → E} {γ₁ γ₂ : ℝ → E} {L : ℝ → ℝ}
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hγ₁_ac : AbsolutelyContinuousOnInterval γ₁ a b)
    (hγ₂_ac : AbsolutelyContinuousOnInterval γ₂ a b)
    (hv₁ : IntegrableOn (fun s ↦ v s (γ₁ s)) (Icc a b))
    (hv₂ : IntegrableOn (fun s ↦ v s (γ₂ s)) (Icc a b))
    (hγ₁_d : ∀ᵐ t, t ∈ Ioo a b → HasDerivAt γ₁ (v t (γ₁ t)) t)
    (hγ₂_d : ∀ᵐ t, t ∈ Ioo a b → HasDerivAt γ₂ (v t (γ₂ t)) t)
    (hL : IntegrableOn L (Icc a b)) (hL₀ : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ L s)
    (hLip : ∀ᵐ s ∂volume.restrict (Icc a b), ‖v s (γ₁ s) - v s (γ₂ s)‖ ≤ L s * ‖γ₁ s - γ₂ s‖)
    (hinit : γ₁ t₀ = γ₂ t₀) :
    EqOn γ₁ γ₂ (Icc a b) := by
  have h₁ := (ac_ae_hasDerivAt_iff_eq_add_integral_mem ht₀ hv₁).mp ⟨hγ₁_ac, hγ₁_d⟩
  have h₂ := (ac_ae_hasDerivAt_iff_eq_add_integral_mem ht₀ hv₂).mp ⟨hγ₂_ac, hγ₂_d⟩
  exact eqOn_of_integral_of_ae_lipschitz ht₀
    (uIcc_of_le (ht₀.1.trans ht₀.2) ▸ hγ₁_ac.continuousOn)
    (uIcc_of_le (ht₀.1.trans ht₀.2) ▸ hγ₂_ac.continuousOn)
    hv₁ hv₂ hL hL₀ hLip h₁ h₂ hinit

end L1Gronwall

/-! ### 2. Global Carathéodory Fields & `ODE.nonautFlow` API -/

section GlobalCaratheodory

/-- A vector field `v : ℝ → E → E` is a **global Carathéodory field** on `[a, b]` if
`t ↦ v t x` is a.e. strongly measurable on `[a, b]` for each `x : E` and there exist integrable
nonnegative `M, L : ℝ → ℝ` on `[a, b]` such that for a.e. `t ∈ (a, b)`, `‖v t x‖ ≤ M t` and
`‖v t x - v t y‖ ≤ L t * ‖x - y‖` for all `x, y : E`. -/
def IsGlobalCaratheodoryField {E : Type*} [NormedAddCommGroup E] (v : ℝ → E → E) (a b : ℝ) : Prop :=
  (∀ x : E, AEStronglyMeasurable (fun t ↦ v t x) (volume.restrict (Icc a b))) ∧
  ∃ M L : ℝ → ℝ, IntegrableOn M (Icc a b) ∧ IntegrableOn L (Icc a b) ∧
    (∀ t, 0 ≤ M t) ∧ (∀ t, 0 ≤ L t) ∧
    (∀ᵐ t ∂volume.restrict (Ioo a b), ∀ x : E, ‖v t x‖ ≤ M t) ∧
    (∀ᵐ t ∂volume.restrict (Ioo a b), ∀ x y : E, ‖v t x - v t y‖ ≤ L t * ‖x - y‖)

/-- Definitional unfolding of `ODE.IsGlobalCaratheodoryField`. -/
theorem isGlobalCaratheodoryField_def {E : Type*} [NormedAddCommGroup E]
    (v : ℝ → E → E) (a b : ℝ) :
    IsGlobalCaratheodoryField v a b =
      ((∀ x : E, AEStronglyMeasurable (fun t ↦ v t x) (volume.restrict (Icc a b))) ∧
      ∃ M L : ℝ → ℝ, IntegrableOn M (Icc a b) ∧ IntegrableOn L (Icc a b) ∧
        (∀ t, 0 ≤ M t) ∧ (∀ t, 0 ≤ L t) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b), ∀ x : E, ‖v t x‖ ≤ M t) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b), ∀ x y : E, ‖v t x - v t y‖ ≤ L t * ‖x - y‖)) := by
  unfold IsGlobalCaratheodoryField; rfl

/-- Characterization of `ODE.IsGlobalCaratheodoryField`. -/
@[simp, grind =]
theorem isGlobalCaratheodoryField_iff {E : Type*} [NormedAddCommGroup E]
    (v : ℝ → E → E) (a b : ℝ) :
    IsGlobalCaratheodoryField v a b ↔
      (∀ x : E, AEStronglyMeasurable (fun t ↦ v t x) (volume.restrict (Icc a b))) ∧
      ∃ M L : ℝ → ℝ, IntegrableOn M (Icc a b) ∧ IntegrableOn L (Icc a b) ∧
        (∀ t, 0 ≤ M t) ∧ (∀ t, 0 ≤ L t) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b), ∀ x : E, ‖v t x‖ ≤ M t) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b), ∀ x y : E, ‖v t x - v t y‖ ≤ L t * ‖x - y‖) :=
  Iff.rfl

namespace IsGlobalCaratheodoryField

/-- Constructor for `ODE.IsGlobalCaratheodoryField` from bounds without pointwise sign
hypotheses. -/
theorem of_ae {E : Type*} [NormedAddCommGroup E] {v : ℝ → E → E} {a b : ℝ}
    (hmeas : ∀ x : E, AEStronglyMeasurable (fun t ↦ v t x) (volume.restrict (Icc a b)))
    {M L : ℝ → ℝ} (hM : IntegrableOn M (Icc a b)) (hL : IntegrableOn L (Icc a b))
    (hM_bd : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ x : E, ‖v t x‖ ≤ M t)
    (hL_bd : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ x y : E, ‖v t x - v t y‖ ≤ L t * ‖x - y‖) :
    IsGlobalCaratheodoryField v a b :=
  ⟨hmeas, fun t ↦ max (M t) 0, fun t ↦ max (L t) 0,
    integrableOn_max_zero hM, integrableOn_max_zero hL,
    fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _,
    hM_bd.mono fun _ ht x ↦ (ht x).trans (le_max_left _ _),
    hL_bd.mono fun _ ht x y ↦ (ht x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (norm_nonneg _))⟩

variable {E : Type*} [NormedAddCommGroup E] {v : ℝ → E → E} {a b : ℝ}

theorem aestronglyMeasurable (hv : IsGlobalCaratheodoryField v a b) (x : E) :
    AEStronglyMeasurable (fun t ↦ v t x) (volume.restrict (Icc a b)) := hv.1 x

theorem exists_bounds (hv : IsGlobalCaratheodoryField v a b) :
    ∃ M L : ℝ → ℝ, IntegrableOn M (Icc a b) ∧ IntegrableOn L (Icc a b) ∧
      (∀ t, 0 ≤ M t) ∧ (∀ t, 0 ≤ L t) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b), ∀ x : E, ‖v t x‖ ≤ M t) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b), ∀ x y : E, ‖v t x - v t y‖ ≤ L t * ‖x - y‖) := hv.2

theorem ae_continuous (hv : IsGlobalCaratheodoryField v a b) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), Continuous (v t) := by
  obtain ⟨_, L, _, _, _, hL₀, _, hLip⟩ := hv.exists_bounds
  filter_upwards [hLip] with t hLip_t
  exact (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (L t)) fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (hL₀ t)]
    exact hLip_t x y).continuous

/-- Restriction of a global Carathéodory field to a subinterval `[c, d] ⊆ [a, b]`. -/
theorem mono (hv : IsGlobalCaratheodoryField v a b) {c d : ℝ} (hsub : Icc c d ⊆ Icc a b) :
    IsGlobalCaratheodoryField v c d := by
  obtain ⟨M, L, hM, hL, hM₀, hL₀, hM_bd, hL_bd⟩ := hv.exists_bounds
  refine ⟨fun x ↦ (hv.aestronglyMeasurable x).mono_measure (Measure.restrict_mono hsub le_rfl),
    M, L, hM.mono_set hsub, hL.mono_set hsub, hM₀, hL₀, ?_, ?_⟩
  · exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Icc_self.trans hsub)
      (ae_restrict_Icc_of_Ioo hM_bd)
  · exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Icc_self.trans hsub)
      (ae_restrict_Icc_of_Ioo hL_bd)

/-- Bridge from `ODE.IsGlobalCaratheodoryField` on `[a, b]` (`a ≤ b`) to
`ODE.IsCaratheodoryLipschitzOn` (`PaperLib.Analysis.ODE.Caratheodory`). -/
theorem exists_isCaratheodoryLipschitzOn (hv : IsGlobalCaratheodoryField v a b) (hab : a ≤ b) :
    ∃ L : ℝ → ℝ, IsCaratheodoryLipschitzOn v a b L := by
  obtain ⟨M, L, hM, hL, _, hL₀, hM_bd, hL_bd⟩ := hv.exists_bounds
  have hv0 : IntegrableOn (fun t ↦ v t 0) (Icc a b) :=
    hM.mono' (hv.aestronglyMeasurable 0) ((ae_restrict_Icc_of_Ioo hM_bd).mono fun t ht ↦ ht 0)
  exact ⟨L, (isCaratheodoryLipschitzOn_iff v a b L).mpr ⟨hab, hL, Eventually.of_forall hL₀,
    hv.aestronglyMeasurable, hv0, ae_restrict_Icc_of_Ioo hL_bd⟩⟩

/-- **Composition integrability for global Carathéodory fields**: if `v` is a global Carathéodory
field on `[a, b]` and `γ` is continuous on `[a, b]`, then `t ↦ v t (γ t)` is integrable on
`[a, b]`. -/
theorem integrableOn_comp (hv : IsGlobalCaratheodoryField v a b) (hab : a ≤ b)
    {γ : ℝ → E} (hγ : ContinuousOn γ (Icc a b)) :
    IntegrableOn (fun t ↦ v t (γ t)) (Icc a b) := by
  obtain ⟨_, hLip⟩ := hv.exists_isCaratheodoryLipschitzOn hab
  exact hLip.integrableOn_comp hγ

section GlobalFlow

variable [NormedSpace ℝ E] {t₀ : ℝ}

omit [NormedSpace ℝ E] in
private lemma isCaratheodoryLipschitzOn_mono {f : ℝ → E → E} {k : ℝ → ℝ}
    (hf : IsCaratheodoryLipschitzOn f a b k) {c d : ℝ} (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b) :
    IsCaratheodoryLipschitzOn f c d k :=
  (isCaratheodoryLipschitzOn_iff f c d k).mpr ⟨hcd, hf.integrableOn_bound.mono_set hsub,
    ae_restrict_of_ae_restrict_of_subset hsub hf.ae_nonneg,
    fun x ↦ (hf.aestronglyMeasurable x).mono_measure (Measure.restrict_mono hsub le_rfl),
    hf.integrableOn_zero.mono_set hsub,
    ae_restrict_of_ae_restrict_of_subset hsub hf.ae_lipschitz⟩

private lemma exists_caraGlobal_sol [CompleteSpace E]
    (hv : IsGlobalCaratheodoryField v a b) (ht₀ : t₀ ∈ Icc a b) (x₀ : E) :
    ∃ γ : ℝ → E, ContinuousOn γ (Icc a b) ∧
      ∀ t ∈ Icc a b, γ t = x₀ + ∫ s in t₀..t, v s (γ s) := by
  obtain ⟨L, hLip⟩ := hv.exists_isCaratheodoryLipschitzOn (ht₀.1.trans ht₀.2)
  have hLipR := isCaratheodoryLipschitzOn_mono hLip ht₀.2 (Icc_subset_Icc_left ht₀.1)
  have hLipL := isCaratheodoryLipschitzOn_mono hLip ht₀.1 (Icc_subset_Icc_right ht₀.2)
  let γR := hLipR.forwardSol x₀
  let γL := hLipL.backwardSol x₀
  have hγL_int : ∀ t ∈ Icc a t₀, γL t = x₀ + ∫ s in t₀..t, v s (γL s) := fun t ht ↦ by
    dsimp only [γL]
    rw [hLipL.backwardSol_eq_sub_intervalIntegral x₀ t ht, sub_eq_add_neg,
      ← intervalIntegral.integral_symm]
  let γ : ℝ → E := fun t ↦ if t ≤ t₀ then γL t else γR t
  have hγ_junc : γL t₀ = γR t₀ := by
    dsimp only [γL, γR]
    rw [hLipL.backwardSol_terminal, hLipR.forwardSol_initial]
  have hγ_eq_l : EqOn γ γL (Icc a t₀) := fun t ht ↦ by
    dsimp only [γ]; split_ifs with h
    · rfl
    · exact absurd ht.2 h
  have hγ_eq_r : EqOn γ γR (Icc t₀ b) := fun t ht ↦ by
    dsimp only [γ]; split_ifs with h
    · rw [le_antisymm h ht.1, hγ_junc]
    · rfl
  have hγ_cont : ContinuousOn γ (Icc a b) := by
    have hu := ((hLipL.continuousOn_backwardSol x₀).congr fun t ht ↦ hγ_eq_l ht).union_of_isClosed
      ((hLipR.continuousOn_forwardSol x₀).congr fun t ht ↦ hγ_eq_r ht) isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc ht₀.1 ht₀.2] at hu
  refine ⟨γ, hγ_cont, fun t ht ↦ ?_⟩
  rcases le_total t t₀ with htt₀ | ht₀t
  · rw [hγ_eq_l ⟨ht.1, htt₀⟩, hγL_int t ⟨ht.1, htt₀⟩]
    congr 1
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_ge htt₀] at hs; rw [hγ_eq_l ⟨ht.1.trans hs.1, hs.2⟩]
  · rw [hγ_eq_r ⟨ht₀t, ht.2⟩]
    dsimp only [γR]
    rw [hLipR.forwardSol_eq_add_intervalIntegral x₀ t ⟨ht₀t, ht.2⟩]
    congr 1
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht₀t] at hs; rw [hγ_eq_r ⟨hs.1, hs.2.trans ht.2⟩]

/-- Continuity of `ODE.nonautFlow v a b t₀ x₀` on `[a, b]` for global Carathéodory fields. -/
theorem continuousOn_nonautFlow [CompleteSpace E] (hv : IsGlobalCaratheodoryField v a b)
    (ht₀ : t₀ ∈ Icc a b) (x₀ : E) :
    ContinuousOn (nonautFlow v a b t₀ x₀) (Icc a b) := by
  have hex := exists_caraGlobal_sol hv ht₀ x₀
  rw [nonautFlow_def, dite_eq_left hex]
  exact (Classical.choose_spec hex).1

/-- Integral equation satisfied by `ODE.nonautFlow v a b t₀ x₀` on `[a, b]` for global
Carathéodory fields. -/
theorem nonautFlow_eq_integral [CompleteSpace E] (hv : IsGlobalCaratheodoryField v a b)
    (ht₀ : t₀ ∈ Icc a b) (x₀ : E) :
    ∀ t ∈ Icc a b, nonautFlow v a b t₀ x₀ t =
      x₀ + ∫ s in t₀..t, v s (nonautFlow v a b t₀ x₀ s) := by
  have hex := exists_caraGlobal_sol hv ht₀ x₀
  rw [nonautFlow_def, dite_eq_left hex]
  exact (Classical.choose_spec hex).2

/-- Absolute continuity of `ODE.nonautFlow v a b t₀ x₀` on `[a, b]` for global Carathéodory
fields. -/
theorem absolutelyContinuousOnInterval_nonautFlow [CompleteSpace E]
    (hv : IsGlobalCaratheodoryField v a b) (ht₀ : t₀ ∈ Icc a b) (x₀ : E) :
    AbsolutelyContinuousOnInterval (nonautFlow v a b t₀ x₀) a b :=
  ((ac_ae_hasDerivAt_iff_eq_add_integral_mem ht₀
    (hv.integrableOn_comp (ht₀.1.trans ht₀.2) (hv.continuousOn_nonautFlow ht₀ x₀))).mpr
    fun t ht ↦ by
      rw [nonautFlow_init v ht₀ x₀]
      exact hv.nonautFlow_eq_integral ht₀ x₀ t ht).1

/-- Almost-everywhere differential equation satisfied by `ODE.nonautFlow v a b t₀ x₀` on `(a, b)`
for global Carathéodory fields. -/
theorem ae_hasDerivAt_nonautFlow [CompleteSpace E] (hv : IsGlobalCaratheodoryField v a b)
    (ht₀ : t₀ ∈ Icc a b) (x₀ : E) :
    ∀ᵐ t, t ∈ Ioo a b →
      HasDerivAt (nonautFlow v a b t₀ x₀) (v t (nonautFlow v a b t₀ x₀ t)) t :=
  ((ac_ae_hasDerivAt_iff_eq_add_integral_mem ht₀
    (hv.integrableOn_comp (ht₀.1.trans ht₀.2) (hv.continuousOn_nonautFlow ht₀ x₀))).mpr
    fun t ht ↦ by
      rw [nonautFlow_init v ht₀ x₀]
      exact hv.nonautFlow_eq_integral ht₀ x₀ t ht).2

/-- Uniqueness for `ODE.nonautFlow` on `[a, b]` for global Carathéodory fields. -/
theorem eqOn_nonautFlow_of_integral (hv : IsGlobalCaratheodoryField v a b)
    (ht₀ : t₀ ∈ Icc a b) {x₀ : E} {γ : ℝ → E}
    (hγ_cont : ContinuousOn γ (Icc a b))
    (hγ_int : ∀ t ∈ Icc a b, γ t = x₀ + ∫ s in t₀..t, v s (γ s)) :
    EqOn γ (nonautFlow v a b t₀ x₀) (Icc a b) := by
  have hex : ∃ φ : ℝ → E, ContinuousOn φ (Icc a b) ∧
      ∀ t ∈ Icc a b, φ t = x₀ + ∫ s in t₀..t, v s (φ s) := ⟨γ, hγ_cont, hγ_int⟩
  have hflow_cont : ContinuousOn (nonautFlow v a b t₀ x₀) (Icc a b) := by
    rw [nonautFlow_def, dite_eq_left hex]; exact (Classical.choose_spec hex).1
  have hflow_int : ∀ t ∈ Icc a b, nonautFlow v a b t₀ x₀ t =
      x₀ + ∫ s in t₀..t, v s (nonautFlow v a b t₀ x₀ s) := by
    rw [nonautFlow_def, dite_eq_left hex]; exact (Classical.choose_spec hex).2
  obtain ⟨_, L, _, hL, _, hL₀, _, hL_bd⟩ := hv.exists_bounds
  have hab := ht₀.1.trans ht₀.2
  have hγ₀ : γ t₀ = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hγ_int t₀ ht₀
  refine eqOn_of_integral_of_ae_lipschitz ht₀ hγ_cont hflow_cont
    (hv.integrableOn_comp hab hγ_cont) (hv.integrableOn_comp hab hflow_cont) hL
    (Eventually.of_forall hL₀) ((ae_restrict_Icc_of_Ioo hL_bd).mono fun s hs ↦ hs _ _)
    (fun t ht ↦ by rw [hγ₀]; exact hγ_int t ht)
    (fun t ht ↦ by rw [nonautFlow_init v ht₀ x₀]; exact hflow_int t ht)
    (by rw [hγ₀, nonautFlow_init v ht₀ x₀])

/-- **Flow semigroup (groupoid) law** for `ODE.nonautFlow` on `[a, b]` for global Carathéodory
fields. -/
theorem nonautFlow_comp [CompleteSpace E] (hv : IsGlobalCaratheodoryField v a b)
    (ht₀ : t₀ ∈ Icc a b) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) (x₀ : E) :
    nonautFlow v a b t₁ (nonautFlow v a b t₀ x₀ t₁) t₂ = nonautFlow v a b t₀ x₀ t₂ := by
  let γ := nonautFlow v a b t₀ x₀
  have hγ_cont := hv.continuousOn_nonautFlow ht₀ x₀
  have hγ_int := hv.nonautFlow_eq_integral ht₀ x₀
  have hint : IntegrableOn (fun s ↦ v s (γ s)) (Icc a b) :=
    hv.integrableOn_comp (ht₀.1.trans ht₀.2) hγ_cont
  refine (hv.eqOn_nonautFlow_of_integral ht₁ hγ_cont (fun t ht ↦ ?_) ht₂).symm
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_integrableOn_Icc hint ht₀ ht₁)
    (intervalIntegrable_of_integrableOn_Icc hint ht₁ ht)
  dsimp only [γ] at hadj
  rw [hγ_int t ht, hγ_int t₁ ht₁, ← hadj, add_assoc]

/-- **Quantitative $L^1$ spatial Lipschitz estimate** for `ODE.nonautFlow` under global
Carathéodory fields. -/
theorem norm_nonautFlow_sub_le [CompleteSpace E] {L : ℝ → ℝ}
    (hv : IsGlobalCaratheodoryField v a b) (ht₀ : t₀ ∈ Icc a b) {t : ℝ} (ht : t ∈ Icc a b)
    (hL : IntegrableOn L (Icc a b)) (hL₀ : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ L s)
    (hLip : ∀ᵐ s ∂volume.restrict (Ioo a b), ∀ x y : E, ‖v s x - v s y‖ ≤ L s * ‖x - y‖)
    (x₀ y₀ : E) :
    ‖nonautFlow v a b t₀ x₀ t - nonautFlow v a b t₀ y₀ t‖ ≤
      ‖x₀ - y₀‖ * Real.exp |∫ s in t₀..t, L s| := by
  have hab := ht₀.1.trans ht₀.2
  have h := norm_sub_le_exp_integral_of_integral ht₀
    (hv.continuousOn_nonautFlow ht₀ x₀) (hv.continuousOn_nonautFlow ht₀ y₀)
    (hv.integrableOn_comp hab (hv.continuousOn_nonautFlow ht₀ x₀))
    (hv.integrableOn_comp hab (hv.continuousOn_nonautFlow ht₀ y₀))
    hL hL₀ ((ae_restrict_Icc_of_Ioo hLip).mono fun s hs ↦ hs _ _)
    (fun r hr ↦ by
      rw [nonautFlow_init v ht₀ x₀]
      exact hv.nonautFlow_eq_integral ht₀ x₀ r hr)
    (fun r hr ↦ by
      rw [nonautFlow_init v ht₀ y₀]
      exact hv.nonautFlow_eq_integral ht₀ y₀ r hr)
    t ht
  simpa only [nonautFlow_init v ht₀] using h

/-- Spatial continuity of `x₀ ↦ ODE.nonautFlow v a b t₀ x₀ t` for fixed `t ∈ [a, b]` under global
Carathéodory fields. -/
theorem continuous_nonautFlow_state [CompleteSpace E] (hv : IsGlobalCaratheodoryField v a b)
    (ht₀ : t₀ ∈ Icc a b) {t : ℝ} (ht : t ∈ Icc a b) :
    Continuous fun x₀ : E ↦ nonautFlow v a b t₀ x₀ t := by
  obtain ⟨_, L, _, hL, _, hL₀, _, hLip⟩ := hv.exists_bounds
  let C : ℝ := Real.exp |∫ s in t₀..t, L s|
  refine (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun x y ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_nonneg _), mul_comm]
  exact hv.norm_nonautFlow_sub_le ht₀ ht hL (Eventually.of_forall hL₀) hLip x y

/-- Joint continuity of `(t, x₀) ↦ ODE.nonautFlow v a b t₀ x₀ t` on `[a, b] × E` for global
Carathéodory fields. -/
theorem continuousOn_nonautFlow_prod [CompleteSpace E] (hv : IsGlobalCaratheodoryField v a b)
    (ht₀ : t₀ ∈ Icc a b) :
    ContinuousOn (fun p : ℝ × E ↦ nonautFlow v a b t₀ p.2 p.1) (Icc a b ×ˢ univ) := by
  obtain ⟨_, L, _, hL, _, hL₀, _, hLip⟩ := hv.exists_bounds
  let K : ℝ := Real.exp (∫ s in a..b, L s)
  have hK_pos : 0 < K := Real.exp_pos _
  rw [continuousOn_iff_continuous_domRestrict]
  refine Metric.continuous_iff.mpr fun ⟨⟨t₁, x₁⟩, ht₁, _⟩ ε hε ↦ ?_
  obtain ⟨δ₁, hδ₁, hball_t⟩ := Metric.continuousOn_iff.mp
    (hv.continuousOn_nonautFlow ht₀ x₁) t₁ ht₁ (ε / 2) (half_pos hε)
  refine ⟨min δ₁ (ε / (2 * K)), lt_min hδ₁ (by positivity), fun ⟨⟨t, x⟩, ht, _⟩ hdist ↦ ?_⟩
  have hdt : dist t t₁ < δ₁ := (le_max_left _ _ |>.trans_lt hdist).trans_le (min_le_left _ _)
  have hdx : ‖x - x₁‖ < ε / (2 * K) := by
    rw [← dist_eq_norm]
    exact (le_max_right _ _ |>.trans_lt hdist).trans_le (min_le_right _ _)
  have h_time : dist (nonautFlow v a b t₀ x₁ t) (nonautFlow v a b t₀ x₁ t₁) < ε / 2 :=
    hball_t t ht hdt
  have h_exp : Real.exp |∫ s in t₀..t, L s| ≤ K :=
    Real.exp_le_exp.mpr (abs_integral_le_integral_of_nonneg ht₀ ht hL hL₀)
  have h_space : dist (nonautFlow v a b t₀ x t) (nonautFlow v a b t₀ x₁ t) < ε / 2 := by
    rw [dist_eq_norm]
    calc ‖nonautFlow v a b t₀ x t - nonautFlow v a b t₀ x₁ t‖
      _ ≤ ‖x - x₁‖ * Real.exp |∫ s in t₀..t, L s| :=
          hv.norm_nonautFlow_sub_le ht₀ ht hL (Eventually.of_forall hL₀) hLip x x₁
      _ ≤ ‖x - x₁‖ * K := mul_le_mul_of_nonneg_left h_exp (norm_nonneg _)
      _ < (ε / (2 * K)) * K := mul_lt_mul_of_pos_right hdx hK_pos
      _ = ε / 2 := by field_simp [hK_pos.ne']
  have hsum : dist (nonautFlow v a b t₀ x t) (nonautFlow v a b t₀ x₁ t₁) < ε :=
    (dist_triangle _ (nonautFlow v a b t₀ x₁ t) _).trans_lt (by linarith)
  simpa only [domRestrict_apply] using hsum

end GlobalFlow

end IsGlobalCaratheodoryField

end GlobalCaratheodory

end ODE
