module

public import PaperLib.Analysis.ODE.Riccati
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Non-Autonomous Riccati Comparison and Constant-Coefficient Riccati Analysis

This module develops scalar Riccati differential comparison theorems and the complete closed-form
analysis of the constant-coefficient scalar Riccati equation
`y'(t) = (σ² / 2) * y(t)² - κ * y(t) + c`:

1. **Non-autonomous scalar Riccati differential comparison**:
   - Integrating-factor exact representation for the difference `d = y - b` solving
     `d'(t) = A(t) * d(t) + (C(t) - c(t))` on `[0, T]` with
     `A(t) = (σ² / 2) * (y(t) + b(t)) - κ`.
   - Non-strict and strict comparison (`b ≤ y`, `b < y`) when `b(0) ≤ y(0)` and `c(t) ≤ C(t)` on
     `[0, T]` (plus constant-forcing specialization).
2. **Constant-coefficient Riccati equation (`0 < Δ` with `Δ = κ² - 2 * σ² * c`)**:
   - Characteristic roots `ν₋ = (-κ - √Δ) / 2`, `ν₊ = (-κ + √Δ) / 2`, denominator
     `ODE.constRiccatiDenom`, closed-form solution `ODE.constRiccatiSol`, and blow-up time
     `ODE.constRiccatiBlowUpTime`.
   - Verification that `ODE.constRiccatiSol` solves `y' = (σ² / 2) * y² - κ * y + c` with
     `y(0) = u` wherever `ODE.constRiccatiDenom` does not vanish.
   - Global non-explosion criterion when `u < (κ + √Δ) / σ²`.
   - Finite-time blow-up at `t* = ODE.constRiccatiBlowUpTime σ κ c u > 0` when
     `(κ + √Δ) / σ² < u`, with `constRiccatiSol t → +∞` as `t → t*⁻`.
   - Exponential asymptotic decay and `[0, ∞)` integrability in the homogeneous case `c = 0`,
     `κ > 0`, `u < 2 * κ / σ²`.
   - Critical discriminant boundary `Δ = 0` (`c = κ² / (2 * σ²)`): explicit rational/linear
     solution `ODE.constRiccatiZeroDiscSol` alongside the degeneracy witness proving
     `ODE.constRiccatiDenom = 0` and `Real.sqrt Δ = 0`.
3. **Sharpness witnesses**: active global/blow-up witnesses and counterexamples demonstrating
   necessity of `u < (κ + √Δ) / σ²` and `c ≤ C`.

## Main declarations

* `ODE.hasDerivWithinAt_sub_of_isRiccatiSolOn_forcing`, `ODE.riccati_diff_integratingFactor`,
  `ODE.riccati_comparison_le`, `ODE.riccati_comparison_lt_of_init_lt`,
  `ODE.riccati_comparison_lt_of_forcing_lt`, `ODE.riccati_comparison_le_const`
* `ODE.constRiccatiDisc`, `ODE.constRiccatiNuNeg`, `ODE.constRiccatiNuPos`,
  `ODE.constRiccatiDenom`, `ODE.constRiccatiSol`, `ODE.constRiccatiBlowUpTime`,
  `ODE.constRiccatiZeroDiscSol`
* `ODE.isRiccatiSolOn_constRiccatiSol`, `ODE.constRiccatiDenom_neg_of_lt`,
  `ODE.isRiccatiSolOn_constRiccatiSol_Ici`, `ODE.constRiccatiBlowUpTime_pos`,
  `ODE.tendsto_constRiccatiSol_atTop_nhdsLT`,
  `ODE.constRiccatiSol_eq_zero_forcing`, `ODE.tendsto_constRiccatiSol_zero_forcing`,
  `ODE.integrableOn_constRiccatiSol_zero_forcing`,
  `ODE.isRiccatiSolOn_constRiccatiZeroDiscSol`,
  `ODE.isRiccatiSolOn_constRiccatiZeroDiscSol_Ici`,
  `ODE.constRiccatiDenom_eq_zero_of_disc_eq_zero`
* `ODE.exists_constRiccatiSol_global_and_blowUp_witness`,
  `ODE.not_exists_riccatiSolOn_blowUpTime_of_gt`,
  `ODE.not_exists_global_riccatiSol_above_threshold`,
  `ODE.not_riccati_comparison_le_without_forcing_le`

## References

* José Da Fonseca, Yajun Shi, Wenjun Zhang, *Risk measures for infinite-server queues driven by
  a Cox-BESQ process*, arXiv:2610.36473 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace ODE

/-! ### 1. Non-autonomous scalar Riccati differential comparison -/

section Comparison

private lemma hasDerivWithinAt_integral_Icc {a b : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) {t₀ t : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, g s) (g t) (Icc a b) t := by
  have hint : IntervalIntegrable g volume t₀ t :=
    (hg.mono (ordConnected_Icc.uIcc_subset ht₀ ht)).intervalIntegrable
  have hftc : Fact (t ∈ Icc a b) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right hint
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg t ht)

/-- **Difference ODE for two scalar Riccati solutions with distinct forcing terms**:
if `b` solves `b' = (σ² / 2) * b² - κ * b + c` and `y` solves `y' = (σ² / 2) * y² - κ * y + C`
within `S`, then `y - b` has derivative
`((σ² / 2) * (y t + b t) - κ) * (y t - b t) + (C t - c t)` within `S` at every `t ∈ S`. -/
theorem hasDerivWithinAt_sub_of_isRiccatiSolOn_forcing {σ κ : ℝ} {b y c C : ℝ → ℝ} {S : Set ℝ}
    (hb : IsRiccatiSolOn c (fun _ ↦ -κ) (fun _ ↦ σ ^ 2 / 2) b S)
    (hy : IsRiccatiSolOn C (fun _ ↦ -κ) (fun _ ↦ σ ^ 2 / 2) y S)
    {t : ℝ} (ht : t ∈ S) :
    HasDerivWithinAt (fun s ↦ y s - b s)
      (((σ ^ 2 / 2) * (y t + b t) - κ) * (y t - b t) + (C t - c t)) S t := by
  rw [isRiccatiSolOn_iff] at hb hy
  refine ((hy t ht).sub (hb t ht)).congr_deriv ?_
  ring

/-- **Integrating-factor representation for the difference of two scalar Riccati solutions**:
if `b` solves `b' = (σ² / 2) * b² - κ * b + c` and `y` solves `y' = (σ² / 2) * y² - κ * y + C`
on `[0, T]` (`0 ≤ T`) with `c, C` continuous on `[0, T]`, then for every `t ∈ [0, T]`,
`y t - b t = exp (∫ s in 0..t, A s) * (y 0 - b 0) +`
`∫ s in 0..t, exp (∫ u in s..t, A u) * (C s - c s)`,
where `A s = (σ² / 2) * (y s + b s) - κ`. -/
theorem riccati_diff_integratingFactor {σ κ T : ℝ} {b y c C : ℝ → ℝ} (hT : 0 ≤ T)
    (hb : IsRiccatiSolOn c (fun _ ↦ -κ) (fun _ ↦ σ ^ 2 / 2) b (Icc 0 T))
    (hy : IsRiccatiSolOn C (fun _ ↦ -κ) (fun _ ↦ σ ^ 2 / 2) y (Icc 0 T))
    (hc : ContinuousOn c (Icc 0 T)) (hC : ContinuousOn C (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let A : ℝ → ℝ := fun s ↦ (σ ^ 2 / 2) * (y s + b s) - κ
    y t - b t = Real.exp (∫ s in (0 : ℝ)..t, A s) * (y 0 - b 0) +
      ∫ s in (0 : ℝ)..t, Real.exp (∫ u in s..t, A u) * (C s - c s) := by
  intro A
  have hA_cont : ContinuousOn A (Icc 0 T) :=
    (continuousOn_const.mul (hy.continuousOn.add hb.continuousOn)).sub continuousOn_const
  let I : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, A s
  let z : ℝ → ℝ := fun u ↦ Real.exp (-I u) * (y u - b u)
  let g : ℝ → ℝ := fun s ↦ Real.exp (-I s) * (C s - c s)
  have hI_cont : ContinuousOn I (Icc 0 T) := by
    have hsub : uIcc (0 : ℝ) T = Icc 0 T := uIcc_of_le hT
    have hint : IntervalIntegrable A volume 0 T := (hA_cont.mono hsub.le).intervalIntegrable
    simpa only [I, hsub] using intervalIntegral.continuousOn_primitive_interval' hint
      (left_mem_uIcc (a := (0 : ℝ)) (b := T))
  have hz_cont : ContinuousOn z (Icc 0 T) :=
    (Real.continuous_exp.comp_continuousOn hI_cont.neg).mul (hy.continuousOn.sub hb.continuousOn)
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (Real.continuous_exp.comp_continuousOn hI_cont.neg).mul (hC.sub hc)
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT
  have hz_deriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt z (g s) (Icc 0 T) s := by
    intro s hs
    have hId := hasDerivWithinAt_integral_Icc hA_cont h0_mem hs
    have hd := hasDerivWithinAt_sub_of_isRiccatiSolOn_forcing hb hy hs
    refine ((hId.neg.exp).mul hd).congr_deriv ?_
    dsimp only [A, I, g, Pi.neg_apply]
    ring
  have hftc : ∫ s in (0 : ℝ)..t, g s = z t - z 0 := by
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 (hz_cont.mono hsub)
      (fun s hs ↦ ?_) ((hg_cont.mono hsub).intervalIntegrable_of_Icc ht.1)
    have hmem_nhds : Icc 0 t ∈ 𝓝[>] s :=
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
    have hd_sub := (hz_deriv s (hsub (Ioo_subset_Icc_self hs))).mono hsub
    exact hd_sub.mono_of_mem_nhdsWithin hmem_nhds
  have hz0 : z 0 = y 0 - b 0 := by simp [z, I]
  have hzt : Real.exp (I t) * z t = y t - b t := by
    dsimp only [z]
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hI_split : ∀ s ∈ Icc 0 t, Real.exp (I t) * g s =
      Real.exp (∫ u in s..t, A u) * (C s - c s) := by
    intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have h0s : IntervalIntegrable A volume 0 s :=
      (hA_cont.mono (uIcc_subset_Icc h0_mem hsT)).intervalIntegrable
    have hst : IntervalIntegrable A volume s t :=
      (hA_cont.mono (uIcc_subset_Icc hsT ht)).intervalIntegrable
    have hadd : I s + ∫ u in s..t, A u = I t :=
      intervalIntegral.integral_add_adjacent_intervals h0s hst
    have hsub : I t - I s = ∫ u in s..t, A u := by linarith
    dsimp only [g]
    rw [← mul_assoc, ← Real.exp_add, ← sub_eq_add_neg, hsub]
  have hmul_int : Real.exp (I t) * ∫ s in (0 : ℝ)..t, g s =
      ∫ s in (0 : ℝ)..t, Real.exp (∫ u in s..t, A u) * (C s - c s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    exact hI_split s hs
  calc
    y t - b t = Real.exp (I t) * z t := hzt.symm
    _ = Real.exp (I t) * (z 0 + ∫ s in (0 : ℝ)..t, g s) := by rw [hftc]; ring
    _ = Real.exp (I t) * (y 0 - b 0) + Real.exp (I t) * ∫ s in (0 : ℝ)..t, g s := by
        rw [hz0]; ring
    _ = Real.exp (∫ s in (0 : ℝ)..t, A s) * (y 0 - b 0) +
        ∫ s in (0 : ℝ)..t, Real.exp (∫ u in s..t, A u) * (C s - c s) := by rw [hmul_int]

/-- **Non-autonomous scalar Riccati comparison (`b ≤ y`)**:
if `b` solves `b' = (σ² / 2) * b² - κ * b + c` and `y` solves `y' = (σ² / 2) * y² - κ * y + C`
on `[0, T]` (`0 ≤ T`) with `c, C` continuous on `[0, T]`, `b 0 ≤ y 0`, and `c s ≤ C s` for all
`s ∈ [0, T]`, then `b t ≤ y t` for all `t ∈ [0, T]`. -/
theorem riccati_comparison_le {σ κ T : ℝ} {b y c C : ℝ → ℝ} (hT : 0 ≤ T)
    (hb : IsRiccatiSolOn c (fun _ ↦ -κ) (fun _ ↦ σ ^ 2 / 2) b (Icc 0 T))
    (hy : IsRiccatiSolOn C (fun _ ↦ -κ) (fun _ ↦ σ ^ 2 / 2) y (Icc 0 T))
    (hc : ContinuousOn c (Icc 0 T)) (hC : ContinuousOn C (Icc 0 T))
    (hinit : b 0 ≤ y 0) (hforc : ∀ s ∈ Icc 0 T, c s ≤ C s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    b t ≤ y t := by
  have hid := riccati_diff_integratingFactor hT hb hy hc hC ht
  dsimp only at hid
  have hterm1 : 0 ≤ Real.exp (∫ s in (0 : ℝ)..t, (σ ^ 2 / 2 * (y s + b s) - κ)) * (y 0 - b 0) :=
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hinit)
  have hterm2 : 0 ≤ ∫ s in (0 : ℝ)..t,
      Real.exp (∫ u in s..t, (σ ^ 2 / 2 * (y u + b u) - κ)) * (C s - c s) :=
    intervalIntegral.integral_nonneg ht.1 fun s hs ↦
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hforc s ⟨hs.1, hs.2.trans ht.2⟩))
  linarith

/-- **Strict Riccati comparison from strict initial separation (`b < y`)**:
under the hypotheses of `ODE.riccati_comparison_le` together with `b 0 < y 0`, one has
`b t < y t` for every `t ∈ [0, T]`. -/
theorem riccati_comparison_lt_of_init_lt {σ κ T : ℝ} {b y c C : ℝ → ℝ} (hT : 0 ≤ T)
    (hb : IsRiccatiSolOn c (fun _ ↦ -κ) (fun _ ↦ σ ^ 2 / 2) b (Icc 0 T))
    (hy : IsRiccatiSolOn C (fun _ ↦ -κ) (fun _ ↦ σ ^ 2 / 2) y (Icc 0 T))
    (hc : ContinuousOn c (Icc 0 T)) (hC : ContinuousOn C (Icc 0 T))
    (hinit : b 0 < y 0) (hforc : ∀ s ∈ Icc 0 T, c s ≤ C s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    b t < y t := by
  have hid := riccati_diff_integratingFactor hT hb hy hc hC ht
  dsimp only at hid
  have hterm1 : 0 < Real.exp (∫ s in (0 : ℝ)..t, (σ ^ 2 / 2 * (y s + b s) - κ)) * (y 0 - b 0) :=
    mul_pos (Real.exp_pos _) (sub_pos.mpr hinit)
  have hterm2 : 0 ≤ ∫ s in (0 : ℝ)..t,
      Real.exp (∫ u in s..t, (σ ^ 2 / 2 * (y u + b u) - κ)) * (C s - c s) :=
    intervalIntegral.integral_nonneg ht.1 fun s hs ↦
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hforc s ⟨hs.1, hs.2.trans ht.2⟩))
  linarith

/-- **Strict Riccati comparison from strict forcing separation at an earlier time**:
under the hypotheses of `ODE.riccati_comparison_le`, if there exists `s₀ ∈ [0, t)` with
`c s₀ < C s₀`, then `b t < y t`. -/
theorem riccati_comparison_lt_of_forcing_lt {σ κ T : ℝ} {b y c C : ℝ → ℝ} (hT : 0 ≤ T)
    (hb : IsRiccatiSolOn c (fun _ ↦ -κ) (fun _ ↦ σ ^ 2 / 2) b (Icc 0 T))
    (hy : IsRiccatiSolOn C (fun _ ↦ -κ) (fun _ ↦ σ ^ 2 / 2) y (Icc 0 T))
    (hc : ContinuousOn c (Icc 0 T)) (hC : ContinuousOn C (Icc 0 T))
    (hinit : b 0 ≤ y 0) (hforc : ∀ s ∈ Icc 0 T, c s ≤ C s)
    {t s₀ : ℝ} (ht : t ∈ Icc 0 T) (hs₀ : s₀ ∈ Ico 0 t) (hstrict : c s₀ < C s₀) :
    b t < y t := by
  have hid := riccati_diff_integratingFactor hT hb hy hc hC ht
  dsimp only at hid
  have hterm1 : 0 ≤ Real.exp (∫ s in (0 : ℝ)..t, (σ ^ 2 / 2 * (y s + b s) - κ)) * (y 0 - b 0) :=
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hinit)
  let A : ℝ → ℝ := fun s ↦ (σ ^ 2 / 2) * (y s + b s) - κ
  let f : ℝ → ℝ := fun s ↦ Real.exp (∫ u in s..t, A u) * (C s - c s)
  have hA_cont : ContinuousOn A (Icc 0 T) :=
    (continuousOn_const.mul (hy.continuousOn.add hb.continuousOn)).sub continuousOn_const
  have hf_cont : ContinuousOn f (Icc 0 t) := by
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hint : IntervalIntegrable A volume 0 t :=
      (hA_cont.mono (by rw [uIcc_of_le ht.1]; exact hsub)).intervalIntegrable
    have hprim : ContinuousOn (fun s ↦ ∫ u in s..t, A u) (Icc 0 t) := by
      have hprim0 : ContinuousOn (fun s ↦ ∫ u in (0 : ℝ)..s, A u) (Icc 0 t) := by
        simpa only [uIcc_of_le ht.1] using intervalIntegral.continuousOn_primitive_interval' hint
          (left_mem_uIcc (a := (0 : ℝ)) (b := t))
      have heq : EqOn (fun s ↦ ∫ u in s..t, A u)
          (fun s ↦ (∫ u in (0 : ℝ)..t, A u) - ∫ u in (0 : ℝ)..s, A u) (Icc 0 t) := by
        intro s hs
        have h0s : IntervalIntegrable A volume 0 s :=
          hint.mono_set (uIcc_subset_uIcc_left (by simpa [uIcc_of_le ht.1] using hs))
        have hst : IntervalIntegrable A volume s t :=
          hint.mono_set (uIcc_subset_uIcc_right (by simpa [uIcc_of_le ht.1] using hs))
        linarith [intervalIntegral.integral_add_adjacent_intervals h0s hst]
      exact (continuousOn_const.sub hprim0).congr heq
    exact (Real.continuous_exp.comp_continuousOn hprim).mul ((hC.sub hc).mono hsub)
  have hf_nonneg : ∀ s ∈ Ioc 0 t, 0 ≤ f s := fun s hs ↦
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hforc s ⟨hs.1.le, hs.2.trans ht.2⟩))
  have hs₀_mem : s₀ ∈ Icc 0 t := Ico_subset_Icc_self hs₀
  have hfs₀ : 0 < f s₀ := mul_pos (Real.exp_pos _) (sub_pos.mpr hstrict)
  have hterm2 : 0 < ∫ s in (0 : ℝ)..t, f s :=
    intervalIntegral.integral_pos (hs₀.1.trans_lt hs₀.2) hf_cont hf_nonneg ⟨s₀, hs₀_mem, hfs₀⟩
  linarith

/-- **Constant-forcing specialization of scalar Riccati comparison**:
if `b` solves `b' = (σ² / 2) * b² - κ * b + c` and `y` solves `y' = (σ² / 2) * y² - κ * y + C₀`
on `[0, T]` (`0 ≤ T`) with `c` continuous on `[0, T]`, `b 0 ≤ y 0`, and `c s ≤ C₀` on `[0, T]`,
then `b t ≤ y t` for all `t ∈ [0, T]`. -/
theorem riccati_comparison_le_const {σ κ C₀ T : ℝ} {b y c : ℝ → ℝ} (hT : 0 ≤ T)
    (hb : IsRiccatiSolOn c (fun _ ↦ -κ) (fun _ ↦ σ ^ 2 / 2) b (Icc 0 T))
    (hy : IsRiccatiSolOn (fun _ ↦ C₀) (fun _ ↦ -κ) (fun _ ↦ σ ^ 2 / 2) y (Icc 0 T))
    (hc : ContinuousOn c (Icc 0 T))
    (hinit : b 0 ≤ y 0) (hforc : ∀ s ∈ Icc 0 T, c s ≤ C₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    b t ≤ y t :=
  riccati_comparison_le hT hb hy hc continuousOn_const hinit hforc ht

end Comparison

/-! ### 2. Constant-coefficient Riccati equation -/

section ConstantCoeff

/-- Discriminant `Δ = κ² - 2 * σ² * c` of the constant-coefficient scalar Riccati equation
`y' = (σ² / 2) * y² - κ * y + c`. -/
def constRiccatiDisc (σ κ c : ℝ) : ℝ := κ ^ 2 - 2 * σ ^ 2 * c

/-- Explicit defining formula for `ODE.constRiccatiDisc`. -/
theorem constRiccatiDisc_def (σ κ c : ℝ) :
    constRiccatiDisc σ κ c = κ ^ 2 - 2 * σ ^ 2 * c := rfl

/-- Smaller characteristic root `ν₋ = (-κ - √Δ) / 2` of `y' = (σ² / 2) * y² - κ * y + c`. -/
def constRiccatiNuNeg (σ κ c : ℝ) : ℝ := (-κ - Real.sqrt (constRiccatiDisc σ κ c)) / 2

/-- Explicit defining formula for `ODE.constRiccatiNuNeg`. -/
theorem constRiccatiNuNeg_def (σ κ c : ℝ) :
    constRiccatiNuNeg σ κ c = (-κ - Real.sqrt (constRiccatiDisc σ κ c)) / 2 := rfl

/-- Larger characteristic root `ν₊ = (-κ + √Δ) / 2` of `y' = (σ² / 2) * y² - κ * y + c`. -/
def constRiccatiNuPos (σ κ c : ℝ) : ℝ := (-κ + Real.sqrt (constRiccatiDisc σ κ c)) / 2

/-- Explicit defining formula for `ODE.constRiccatiNuPos`. -/
theorem constRiccatiNuPos_def (σ κ c : ℝ) :
    constRiccatiNuPos σ κ c = (-κ + Real.sqrt (constRiccatiDisc σ κ c)) / 2 := rfl

/-- Denominator `(ν₋ + u * σ² / 2) - (ν₊ + u * σ² / 2) * exp(-√Δ * t)` of the closed-form
constant-coefficient Riccati solution starting at `u`. -/
def constRiccatiDenom (σ κ c u t : ℝ) : ℝ :=
  (constRiccatiNuNeg σ κ c + u * σ ^ 2 / 2) -
    (constRiccatiNuPos σ κ c + u * σ ^ 2 / 2) *
      Real.exp (-Real.sqrt (constRiccatiDisc σ κ c) * t)

/-- Explicit defining formula for `ODE.constRiccatiDenom`. -/
theorem constRiccatiDenom_def (σ κ c u t : ℝ) :
    constRiccatiDenom σ κ c u t =
      (constRiccatiNuNeg σ κ c + u * σ ^ 2 / 2) -
        (constRiccatiNuPos σ κ c + u * σ ^ 2 / 2) *
          Real.exp (-Real.sqrt (constRiccatiDisc σ κ c) * t) := rfl

/-- Closed-form solution of `y'(t) = (σ² / 2) * y(t)² - κ * y(t) + c` with `y(0) = u` in the
positive-discriminant regime `0 < Δ`. -/
def constRiccatiSol (σ κ c u t : ℝ) : ℝ :=
  (2 / σ ^ 2) *
    ((constRiccatiNuNeg σ κ c * (constRiccatiNuPos σ κ c + u * σ ^ 2 / 2) *
          Real.exp (-Real.sqrt (constRiccatiDisc σ κ c) * t) -
        constRiccatiNuPos σ κ c * (constRiccatiNuNeg σ κ c + u * σ ^ 2 / 2)) /
      constRiccatiDenom σ κ c u t)

/-- Explicit defining formula for `ODE.constRiccatiSol`. -/
theorem constRiccatiSol_def (σ κ c u t : ℝ) :
    constRiccatiSol σ κ c u t =
      (2 / σ ^ 2) *
        ((constRiccatiNuNeg σ κ c * (constRiccatiNuPos σ κ c + u * σ ^ 2 / 2) *
              Real.exp (-Real.sqrt (constRiccatiDisc σ κ c) * t) -
            constRiccatiNuPos σ κ c * (constRiccatiNuNeg σ κ c + u * σ ^ 2 / 2)) /
          constRiccatiDenom σ κ c u t) := rfl

/-- Finite blow-up time `(1 / √Δ) * log ((ν₊ + u * σ² / 2) / (ν₋ + u * σ² / 2))` of
`ODE.constRiccatiSol` when `(κ + √Δ) / σ² < u`. -/
def constRiccatiBlowUpTime (σ κ c u : ℝ) : ℝ :=
  (1 / Real.sqrt (constRiccatiDisc σ κ c)) *
    Real.log ((constRiccatiNuPos σ κ c + u * σ ^ 2 / 2) /
      (constRiccatiNuNeg σ κ c + u * σ ^ 2 / 2))

/-- Explicit defining formula for `ODE.constRiccatiBlowUpTime`. -/
theorem constRiccatiBlowUpTime_def (σ κ c u : ℝ) :
    constRiccatiBlowUpTime σ κ c u =
      (1 / Real.sqrt (constRiccatiDisc σ κ c)) *
        Real.log ((constRiccatiNuPos σ κ c + u * σ ^ 2 / 2) /
          (constRiccatiNuNeg σ κ c + u * σ ^ 2 / 2)) := rfl

/-- Closed-form solution of `y'(t) = (σ² / 2) * y(t)² - κ * y(t) + c` with `y(0) = u` in the
critical zero-discriminant case `Δ = 0` (`c = κ² / (2 * σ²)`). -/
def constRiccatiZeroDiscSol (σ κ u t : ℝ) : ℝ :=
  κ / σ ^ 2 + (u - κ / σ ^ 2) / (1 - (σ ^ 2 / 2) * (u - κ / σ ^ 2) * t)

/-- Explicit defining formula for `ODE.constRiccatiZeroDiscSol`. -/
theorem constRiccatiZeroDiscSol_def (σ κ u t : ℝ) :
    constRiccatiZeroDiscSol σ κ u t =
      κ / σ ^ 2 + (u - κ / σ ^ 2) / (1 - (σ ^ 2 / 2) * (u - κ / σ ^ 2) * t) := rfl

private lemma nu_sub_nu (σ κ c : ℝ) :
    constRiccatiNuPos σ κ c - constRiccatiNuNeg σ κ c = Real.sqrt (constRiccatiDisc σ κ c) := by
  rw [constRiccatiNuPos_def, constRiccatiNuNeg_def]; ring

private lemma nu_add_nu (σ κ c : ℝ) :
    constRiccatiNuPos σ κ c + constRiccatiNuNeg σ κ c = -κ := by
  rw [constRiccatiNuPos_def, constRiccatiNuNeg_def]; ring

private lemma nu_mul_nu {σ κ c : ℝ} (hΔ : 0 ≤ constRiccatiDisc σ κ c) :
    constRiccatiNuPos σ κ c * constRiccatiNuNeg σ κ c = σ ^ 2 * c / 2 := by
  rw [constRiccatiNuPos_def, constRiccatiNuNeg_def]
  have hsq : Real.sqrt (constRiccatiDisc σ κ c) ^ 2 = κ ^ 2 - 2 * σ ^ 2 * c := Real.sq_sqrt hΔ
  nlinarith

private lemma nu_sq {σ κ c : ℝ} (hΔ : 0 ≤ constRiccatiDisc σ κ c) :
    constRiccatiNuPos σ κ c ^ 2 + κ * constRiccatiNuPos σ κ c + σ ^ 2 * c / 2 = 0 ∧
      constRiccatiNuNeg σ κ c ^ 2 + κ * constRiccatiNuNeg σ κ c + σ ^ 2 * c / 2 = 0 := by
  have hadd := nu_add_nu σ κ c
  have hmul := nu_mul_nu hΔ
  have hquad : ∀ x : ℝ, x ^ 2 + κ * x + σ ^ 2 * c / 2 =
      (x - constRiccatiNuPos σ κ c) * (x - constRiccatiNuNeg σ κ c) := fun x ↦ by
    linear_combination x * hadd - hmul
  exact ⟨by rw [hquad, sub_self, zero_mul], by rw [hquad, sub_self, mul_zero]⟩

@[simp, grind =]
theorem constRiccatiDenom_zero (σ κ c u : ℝ) :
    constRiccatiDenom σ κ c u 0 = -Real.sqrt (constRiccatiDisc σ κ c) := by
  rw [constRiccatiDenom_def, mul_zero, Real.exp_zero, mul_one, constRiccatiNuNeg_def,
    constRiccatiNuPos_def]
  ring

theorem constRiccatiDenom_zero_ne_zero {σ κ c u : ℝ} (hΔ : 0 < constRiccatiDisc σ κ c) :
    constRiccatiDenom σ κ c u 0 ≠ 0 := by
  rw [constRiccatiDenom_zero]
  exact neg_ne_zero.mpr (Real.sqrt_pos.mpr hΔ).ne'

/-- Initial value `ODE.constRiccatiSol σ κ c u 0 = u` whenever `σ ≠ 0` and `0 < Δ`. -/
@[simp, grind =]
theorem constRiccatiSol_zero {σ κ c u : ℝ} (hσ : σ ≠ 0) (hΔ : 0 < constRiccatiDisc σ κ c) :
    constRiccatiSol σ κ c u 0 = u := by
  have hsq_pos : Real.sqrt (constRiccatiDisc σ κ c) ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  rw [constRiccatiSol_def, constRiccatiDenom_zero]
  simp only [mul_zero, Real.exp_zero, mul_one]
  rw [constRiccatiNuPos_def, constRiccatiNuNeg_def]
  field_simp [hσ2, hsq_pos]
  ring

/-- Initial value `ODE.constRiccatiZeroDiscSol σ κ u 0 = u`. -/
@[simp, grind =]
theorem constRiccatiZeroDiscSol_zero (σ κ u : ℝ) :
    constRiccatiZeroDiscSol σ κ u 0 = u := by
  rw [constRiccatiZeroDiscSol_def]
  simp

/-- Derivative of `ODE.constRiccatiSol σ κ c u` at any point where `constRiccatiDenom` is
nonzero, provided `σ ≠ 0` and `0 ≤ Δ`. -/
theorem hasDerivAt_constRiccatiSol {σ κ c u t : ℝ} (hσ : σ ≠ 0)
    (hΔ : 0 ≤ constRiccatiDisc σ κ c) (hden : constRiccatiDenom σ κ c u t ≠ 0) :
    HasDerivAt (constRiccatiSol σ κ c u)
      (c + -κ * constRiccatiSol σ κ c u t +
        (σ ^ 2 / 2) * (constRiccatiSol σ κ c u t) ^ 2) t := by
  set d := Real.sqrt (constRiccatiDisc σ κ c)
  set νm := constRiccatiNuNeg σ κ c
  set νp := constRiccatiNuPos σ κ c
  set A := νm + u * σ ^ 2 / 2
  set B := νp + u * σ ^ 2 / 2
  have hexp : HasDerivAt (fun s ↦ Real.exp (-d * s)) (-d * Real.exp (-d * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-d)).exp
  have hnum : HasDerivAt (fun s ↦ νm * B * Real.exp (-d * s) - νp * A)
      (νm * B * (-d * Real.exp (-d * t))) t :=
    (hexp.const_mul (νm * B)).sub_const (νp * A)
  have hden_d : HasDerivAt (fun s ↦ A - B * Real.exp (-d * s))
      (-(B * (-d * Real.exp (-d * t)))) t :=
    (hexp.const_mul B).const_sub A
  have hden' : A - B * Real.exp (-d * t) ≠ 0 := by simpa [constRiccatiDenom_def] using hden
  have hquot := (hnum.div hden_d hden').const_mul (2 / σ ^ 2)
  have hfn : (fun s ↦ (2 / σ ^ 2) *
      (((fun r ↦ νm * B * Real.exp (-d * r) - νp * A) s) /
        ((fun r ↦ A - B * Real.exp (-d * r)) s))) =
      constRiccatiSol σ κ c u := by
    ext s; rfl
  change HasDerivAt (fun s ↦ (2 / σ ^ 2) *
      (((fun r ↦ νm * B * Real.exp (-d * r) - νp * A) s) /
        ((fun r ↦ A - B * Real.exp (-d * r)) s))) _ t at hquot
  rw [hfn] at hquot
  refine hquot.congr_deriv ?_
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hdiff_nu : νp - νm = d := nu_sub_nu σ κ c
  have hsum_nu : νp + νm = -κ := nu_add_nu σ κ c
  have hprod_nu : νp * νm = σ ^ 2 * c / 2 := nu_mul_nu hΔ
  have hν_sq := nu_sq hΔ
  rw [constRiccatiSol_def]
  change (2 / σ ^ 2) *
      ((νm * B * (-d * Real.exp (-d * t)) * (A - B * Real.exp (-d * t)) -
        (νm * B * Real.exp (-d * t) - νp * A) * -(B * (-d * Real.exp (-d * t)))) /
        (A - B * Real.exp (-d * t)) ^ 2) =
    c + -κ * ((2 / σ ^ 2) * ((νm * B * Real.exp (-d * t) - νp * A) / (A - B * Real.exp (-d * t)))) +
      σ ^ 2 / 2 * ((2 / σ ^ 2) *
        ((νm * B * Real.exp (-d * t) - νp * A) / (A - B * Real.exp (-d * t)))) ^ 2
  field_simp [hσ2, hden']
  have hquad_p : σ ^ 2 * c + 2 * κ * νp + 2 * νp ^ 2 = 0 := by linarith [hν_sq.1]
  have hquad_m : σ ^ 2 * c + 2 * κ * νm + 2 * νm ^ 2 = 0 := by linarith [hν_sq.2]
  have hmid : σ ^ 2 * c + κ * (νp + νm) + 2 * νp * νm = -(νp - νm) ^ 2 := by
    have h1 : σ ^ 2 * c = 2 * νp * νm := by linarith [hprod_nu]
    have h2 : κ = -(νp + νm) := by linarith [hsum_nu]
    rw [h1, h2]; ring
  let E := Real.exp (-(d * t))
  have hdenE : A - B * E ≠ 0 := by simpa [E, neg_mul] using hden'
  have hnum_eq : σ ^ 2 * c * (A - B * E) ^ 2 - 2 * (νm * B * E - A * νp) * κ * (A - B * E) +
      2 * (νm * B * E - A * νp) ^ 2 =
      2 * B * d * E * (-(νm * (A - B * E)) - (νm * B * E - A * νp)) := by
    have h_lhs_simp : 2 * B * d * E * (-(νm * (A - B * E)) - (νm * B * E - A * νp)) =
        2 * A * B * E * d ^ 2 := by
      rw [← hdiff_nu]; ring
    have hid : σ ^ 2 * c * (A - B * E) ^ 2 - 2 * (νm * B * E - A * νp) * κ * (A - B * E) +
        2 * (νm * B * E - A * νp) ^ 2 =
        A ^ 2 * (σ ^ 2 * c + 2 * κ * νp + 2 * νp ^ 2) +
          B ^ 2 * E ^ 2 * (σ ^ 2 * c + 2 * κ * νm + 2 * νm ^ 2) -
          2 * A * B * E * (σ ^ 2 * c + κ * (νp + νm) + 2 * νp * νm) := by ring
    rw [hquad_p, hquad_m, hmid, hdiff_nu] at hid
    rw [h_lhs_simp]
    linear_combination hid
  change 2 * B * d * E * (-(νm * (A - B * E)) - (νm * B * E - A * νp)) / (A - B * E) ^ 2 =
    σ ^ 2 * c + -(2 * (νm * B * E - A * νp) * κ / (A - B * E)) +
      2 * (νm * B * E - A * νp) ^ 2 / (A - B * E) ^ 2
  rw [← hnum_eq]
  field_simp [hdenE]
  ring

/-- Whenever `σ ≠ 0`, `0 < Δ`, and `ODE.constRiccatiDenom σ κ c u` does not vanish on `S`,
`ODE.constRiccatiSol σ κ c u` solves `y' = (σ² / 2) * y² - κ * y + c` on `S`. -/
theorem isRiccatiSolOn_constRiccatiSol {σ κ c u : ℝ} {S : Set ℝ} (hσ : σ ≠ 0)
    (hΔ : 0 < constRiccatiDisc σ κ c) (hden : ∀ t ∈ S, constRiccatiDenom σ κ c u t ≠ 0) :
    IsRiccatiSolOn (fun _ ↦ c) (fun _ ↦ -κ) (fun _ ↦ σ ^ 2 / 2) (constRiccatiSol σ κ c u) S := by
  rw [isRiccatiSolOn_iff]
  exact fun t ht ↦ (hasDerivAt_constRiccatiSol hσ hΔ.le (hden t ht)).hasDerivWithinAt

/-- **Non-explosion denominator sign**: when `0 < Δ` and `u < (κ + √Δ) / σ²` (`σ ≠ 0`),
`ODE.constRiccatiDenom σ κ c u t < 0` for every `t ≥ 0`. -/
theorem constRiccatiDenom_neg_of_lt {σ κ c u t : ℝ} (hσ : σ ≠ 0)
    (hΔ : 0 < constRiccatiDisc σ κ c)
    (hu : u < (κ + Real.sqrt (constRiccatiDisc σ κ c)) / σ ^ 2) (ht : 0 ≤ t) :
    constRiccatiDenom σ κ c u t < 0 := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hd_pos : 0 < Real.sqrt (constRiccatiDisc σ κ c) := Real.sqrt_pos.mpr hΔ
  have hexp_le : Real.exp (-Real.sqrt (constRiccatiDisc σ κ c) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd_pos.le) ht)
  have hexp_pos : 0 < Real.exp (-Real.sqrt (constRiccatiDisc σ κ c) * t) := Real.exp_pos _
  have hu' : u * σ ^ 2 < κ + Real.sqrt (constRiccatiDisc σ κ c) := (lt_div_iff₀ hσ2).mp hu
  have hA_lt : constRiccatiNuNeg σ κ c + u * σ ^ 2 / 2 < 0 := by
    rw [constRiccatiNuNeg_def]; linarith
  rw [constRiccatiDenom_def]
  set A := constRiccatiNuNeg σ κ c + u * σ ^ 2 / 2
  set B := constRiccatiNuPos σ κ c + u * σ ^ 2 / 2
  set E := Real.exp (-Real.sqrt (constRiccatiDisc σ κ c) * t)
  have hB_eq : B = A + Real.sqrt (constRiccatiDisc σ κ c) := by
    dsimp only [A, B]; rw [constRiccatiNuPos_def, constRiccatiNuNeg_def]; ring
  rcases le_or_gt 0 B with hB0 | hB0
  · have hBE : 0 ≤ B * E := mul_nonneg hB0 hexp_pos.le
    linarith
  · have hBE : B * E ≥ B := by
      have : B * (1 - E) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB0.le (sub_nonneg.mpr hexp_le)
      linarith
    have hAB : A - B = -Real.sqrt (constRiccatiDisc σ κ c) := by rw [hB_eq]; ring
    linarith

/-- **Global constant-coefficient Riccati solution on `[0, ∞)`**: when `σ ≠ 0`, `0 < Δ`, and
`u < (κ + √Δ) / σ²`, `ODE.constRiccatiSol σ κ c u` solves `y' = (σ² / 2) * y² - κ * y + c` on
`Ici 0` with `y 0 = u`. -/
theorem isRiccatiSolOn_constRiccatiSol_Ici {σ κ c u : ℝ} (hσ : σ ≠ 0)
    (hΔ : 0 < constRiccatiDisc σ κ c)
    (hu : u < (κ + Real.sqrt (constRiccatiDisc σ κ c)) / σ ^ 2) :
    IsRiccatiSolOn (fun _ ↦ c) (fun _ ↦ -κ) (fun _ ↦ σ ^ 2 / 2)
      (constRiccatiSol σ κ c u) (Ici 0) ∧
      constRiccatiSol σ κ c u 0 = u :=
  ⟨isRiccatiSolOn_constRiccatiSol hσ hΔ
      fun _ ht ↦ (constRiccatiDenom_neg_of_lt hσ hΔ hu ht).ne,
    constRiccatiSol_zero hσ hΔ⟩

/-- In the supercritical regime `(κ + √Δ) / σ² < u` (`σ ≠ 0`, `0 < Δ`), both shifted roots
`ν₋ + u * σ² / 2` and `ν₊ + u * σ² / 2` are strictly positive and `constRiccatiBlowUpTime`
is strictly positive. -/
theorem constRiccatiBlowUpTime_pos {σ κ c u : ℝ} (hσ : σ ≠ 0)
    (hΔ : 0 < constRiccatiDisc σ κ c)
    (hu : (κ + Real.sqrt (constRiccatiDisc σ κ c)) / σ ^ 2 < u) :
    0 < constRiccatiBlowUpTime σ κ c u := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hd_pos : 0 < Real.sqrt (constRiccatiDisc σ κ c) := Real.sqrt_pos.mpr hΔ
  have hu' : κ + Real.sqrt (constRiccatiDisc σ κ c) < u * σ ^ 2 := (div_lt_iff₀ hσ2).mp hu
  have hA_pos : 0 < constRiccatiNuNeg σ κ c + u * σ ^ 2 / 2 := by
    rw [constRiccatiNuNeg_def]; linarith
  have hB_gt : constRiccatiNuNeg σ κ c + u * σ ^ 2 / 2 <
      constRiccatiNuPos σ κ c + u * σ ^ 2 / 2 := by
    rw [constRiccatiNuNeg_def, constRiccatiNuPos_def]; linarith
  have hratio : 1 < (constRiccatiNuPos σ κ c + u * σ ^ 2 / 2) /
      (constRiccatiNuNeg σ κ c + u * σ ^ 2 / 2) := (one_lt_div hA_pos).mpr hB_gt
  rw [constRiccatiBlowUpTime_def]
  exact mul_pos (one_div_pos.mpr hd_pos) (Real.log_pos hratio)

/-- Exact exponential identity at `t* = ODE.constRiccatiBlowUpTime σ κ c u` when
`(κ + √Δ) / σ² < u`. -/
theorem exp_neg_sqrt_disc_mul_blowUpTime {σ κ c u : ℝ} (hσ : σ ≠ 0)
    (hΔ : 0 < constRiccatiDisc σ κ c)
    (hu : (κ + Real.sqrt (constRiccatiDisc σ κ c)) / σ ^ 2 < u) :
    Real.exp (-Real.sqrt (constRiccatiDisc σ κ c) * constRiccatiBlowUpTime σ κ c u) =
      (constRiccatiNuNeg σ κ c + u * σ ^ 2 / 2) /
        (constRiccatiNuPos σ κ c + u * σ ^ 2 / 2) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hd_pos : 0 < Real.sqrt (constRiccatiDisc σ κ c) := Real.sqrt_pos.mpr hΔ
  have hu' : κ + Real.sqrt (constRiccatiDisc σ κ c) < u * σ ^ 2 := (div_lt_iff₀ hσ2).mp hu
  have hA_pos : 0 < constRiccatiNuNeg σ κ c + u * σ ^ 2 / 2 := by
    rw [constRiccatiNuNeg_def]; linarith
  have hB_pos : 0 < constRiccatiNuPos σ κ c + u * σ ^ 2 / 2 := by
    rw [constRiccatiNuPos_def]; linarith
  rw [constRiccatiBlowUpTime_def]
  have hexp : -Real.sqrt (constRiccatiDisc σ κ c) *
      ((1 / Real.sqrt (constRiccatiDisc σ κ c)) *
        Real.log ((constRiccatiNuPos σ κ c + u * σ ^ 2 / 2) /
          (constRiccatiNuNeg σ κ c + u * σ ^ 2 / 2))) =
      -Real.log ((constRiccatiNuPos σ κ c + u * σ ^ 2 / 2) /
        (constRiccatiNuNeg σ κ c + u * σ ^ 2 / 2)) := by
    field_simp [hd_pos.ne']
  rw [hexp, Real.exp_neg, Real.exp_log (div_pos hB_pos hA_pos), inv_div]

/-- At `t* = ODE.constRiccatiBlowUpTime σ κ c u`, the denominator vanishes; on `[0, t*)`, it is
strictly negative. -/
theorem constRiccatiDenom_blowUp {σ κ c u : ℝ} (hσ : σ ≠ 0)
    (hΔ : 0 < constRiccatiDisc σ κ c)
    (hu : (κ + Real.sqrt (constRiccatiDisc σ κ c)) / σ ^ 2 < u) :
    constRiccatiDenom σ κ c u (constRiccatiBlowUpTime σ κ c u) = 0 ∧
      ∀ t ∈ Ico 0 (constRiccatiBlowUpTime σ κ c u), constRiccatiDenom σ κ c u t < 0 := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hd_pos : 0 < Real.sqrt (constRiccatiDisc σ κ c) := Real.sqrt_pos.mpr hΔ
  have hu' : κ + Real.sqrt (constRiccatiDisc σ κ c) < u * σ ^ 2 := (div_lt_iff₀ hσ2).mp hu
  have hB_pos : 0 < constRiccatiNuPos σ κ c + u * σ ^ 2 / 2 := by
    rw [constRiccatiNuPos_def]; linarith
  have hexp_eq := exp_neg_sqrt_disc_mul_blowUpTime hσ hΔ hu
  refine ⟨?_, ?_⟩
  · rw [constRiccatiDenom_def, hexp_eq, mul_div_cancel₀ _ hB_pos.ne', sub_self]
  · intro t ht
    have hlt_exp : Real.exp (-Real.sqrt (constRiccatiDisc σ κ c) *
        constRiccatiBlowUpTime σ κ c u) <
        Real.exp (-Real.sqrt (constRiccatiDisc σ κ c) * t) := by
      rw [Real.exp_lt_exp]
      nlinarith [ht.2]
    rw [constRiccatiDenom_def]
    have hmul : (constRiccatiNuPos σ κ c + u * σ ^ 2 / 2) *
        Real.exp (-Real.sqrt (constRiccatiDisc σ κ c) * constRiccatiBlowUpTime σ κ c u) <
        (constRiccatiNuPos σ κ c + u * σ ^ 2 / 2) *
          Real.exp (-Real.sqrt (constRiccatiDisc σ κ c) * t) :=
      mul_lt_mul_of_pos_left hlt_exp hB_pos
    rw [hexp_eq, mul_div_cancel₀ _ hB_pos.ne'] at hmul
    linarith

/-- **Finite-time Riccati blow-up**: when `(κ + √Δ) / σ² < u` (`σ ≠ 0`, `0 < Δ`),
`ODE.constRiccatiSol σ κ c u` solves `y' = (σ² / 2) * y² - κ * y + c` on `[0, t*)` and satisfies
`constRiccatiSol σ κ c u t → +∞` as `t → t*⁻`, where `t* = ODE.constRiccatiBlowUpTime σ κ c u`. -/
theorem tendsto_constRiccatiSol_atTop_nhdsLT {σ κ c u : ℝ} (hσ : σ ≠ 0)
    (hΔ : 0 < constRiccatiDisc σ κ c)
    (hu : (κ + Real.sqrt (constRiccatiDisc σ κ c)) / σ ^ 2 < u) :
    IsRiccatiSolOn (fun _ ↦ c) (fun _ ↦ -κ) (fun _ ↦ σ ^ 2 / 2)
        (constRiccatiSol σ κ c u) (Ico 0 (constRiccatiBlowUpTime σ κ c u)) ∧
      Tendsto (constRiccatiSol σ κ c u) (𝓝[<] (constRiccatiBlowUpTime σ κ c u)) atTop := by
  set tStar := constRiccatiBlowUpTime σ κ c u
  have hden_bu := constRiccatiDenom_blowUp hσ hΔ hu
  refine ⟨isRiccatiSolOn_constRiccatiSol hσ hΔ fun t ht ↦ (hden_bu.2 t ht).ne, ?_⟩
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hd_pos : 0 < Real.sqrt (constRiccatiDisc σ κ c) := Real.sqrt_pos.mpr hΔ
  have hu' : κ + Real.sqrt (constRiccatiDisc σ κ c) < u * σ ^ 2 := (div_lt_iff₀ hσ2).mp hu
  have hexp_eq := exp_neg_sqrt_disc_mul_blowUpTime hσ hΔ hu
  set d := Real.sqrt (constRiccatiDisc σ κ c)
  set νm := constRiccatiNuNeg σ κ c
  set νp := constRiccatiNuPos σ κ c
  set A := νm + u * σ ^ 2 / 2
  set B := νp + u * σ ^ 2 / 2
  have hA_pos : 0 < A := by
    change 0 < constRiccatiNuNeg σ κ c + u * σ ^ 2 / 2
    rw [constRiccatiNuNeg_def]; linarith
  have hB_pos : 0 < B := by
    change 0 < constRiccatiNuPos σ κ c + u * σ ^ 2 / 2
    rw [constRiccatiNuPos_def]; linarith
  have htStar_pos : 0 < tStar := constRiccatiBlowUpTime_pos hσ hΔ hu
  let num : ℝ → ℝ := fun t ↦ (2 / σ ^ 2) * (νm * B * Real.exp (-d * t) - νp * A)
  have hnum_lim : num tStar = -(2 / σ ^ 2) * (d * A) := by
    have hdiff : νp - νm = d := nu_sub_nu σ κ c
    dsimp only [num]
    rw [hexp_eq]
    field_simp [hB_pos.ne']
    nlinarith
  have hnum_neg : num tStar < 0 := by
    rw [hnum_lim]
    have : 0 < (2 / σ ^ 2) * (d * A) := by positivity
    linarith
  have hnum_tend : Tendsto num (𝓝[<] tStar) (𝓝 (num tStar)) := by
    have hcont : Continuous num := by
      dsimp only [num]
      fun_prop
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hden_tend : Tendsto (constRiccatiDenom σ κ c u) (𝓝[<] tStar) (𝓝[<] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (constRiccatiDenom σ κ c u) := by
        change Continuous fun t ↦ A - B * Real.exp (-d * t)
        fun_prop
      have htend0 := (hcont.continuousAt (x := tStar)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio tStar))
      rwa [hden_bu.1] at htend0
    · filter_upwards [Ioo_mem_nhdsLT htStar_pos] with t ht
      exact hden_bu.2 t ⟨ht.1.le, ht.2⟩
  have hinv_tend : Tendsto (fun t ↦ -(constRiccatiDenom σ κ c u t)⁻¹) (𝓝[<] tStar) atTop :=
    tendsto_neg_atBot_atTop.comp (tendsto_inv_nhdsLT_zero.comp hden_tend)
  have hneg_tend : Tendsto (fun t ↦ -num t) (𝓝[<] tStar) (𝓝 (-num tStar)) := hnum_tend.neg
  have hsol_eq : constRiccatiSol σ κ c u =
      fun t ↦ (-num t) * (-(constRiccatiDenom σ κ c u t)⁻¹) := by
    ext t
    rw [constRiccatiSol_def, div_eq_mul_inv]
    dsimp only [num]
    ring
  rw [hsol_eq]
  exact Filter.Tendsto.pos_mul_atTop (neg_pos.mpr hnum_neg) hneg_tend hinv_tend

/-- **Homogeneous zero-forcing simplification (`c = 0`, `κ > 0`)**:
when `c = 0` and `0 < κ`, `ODE.constRiccatiSol σ κ 0 u t` simplifies to
`u * exp (-κ * t) / (1 - (u * σ² / (2 * κ)) * (1 - exp (-κ * t)))`. -/
theorem constRiccatiSol_eq_zero_forcing {σ κ u t : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ) :
    constRiccatiSol σ κ 0 u t =
      (u * Real.exp (-κ * t)) / (1 - (u * σ ^ 2 / (2 * κ)) * (1 - Real.exp (-κ * t))) := by
  have hΔ : constRiccatiDisc σ κ 0 = κ ^ 2 := by rw [constRiccatiDisc_def]; ring
  have hsq : Real.sqrt (constRiccatiDisc σ κ 0) = κ := by
    rw [hΔ, Real.sqrt_sq hκ.le]
  have hνm : constRiccatiNuNeg σ κ 0 = -κ := by rw [constRiccatiNuNeg_def, hsq]; ring
  have hνp : constRiccatiNuPos σ κ 0 = 0 := by rw [constRiccatiNuPos_def, hsq]; ring
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  rw [constRiccatiSol_def, constRiccatiDenom_def, hsq, hνm, hνp]
  have hden_eq : (-κ + u * σ ^ 2 / 2) - (0 + u * σ ^ 2 / 2) * Real.exp (-κ * t) =
      -κ * (1 - (u * σ ^ 2 / (2 * κ)) * (1 - Real.exp (-κ * t))) := by
    field_simp [hκ.ne']
    ring
  rw [hden_eq]
  by_cases hden : 1 - (u * σ ^ 2 / (2 * κ)) * (1 - Real.exp (-κ * t)) = 0
  · rw [hden]
    simp
  · field_simp [hσ2, hκ.ne', hden]
    ring

/-- **Exponential asymptotic decay in the homogeneous subcritical regime (`c = 0`, `κ > 0`,
`u < 2 * κ / σ²`)**:
`ODE.constRiccatiSol σ κ 0 u` has denominator bounded away from zero by
`min 1 (1 - u * σ² / (2 * κ))` on `[0, ∞)` and decays exponentially to `0` as `t → +∞`. -/
theorem tendsto_constRiccatiSol_zero_forcing {σ κ u : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ)
    (hu : u < 2 * κ / σ ^ 2) :
    Tendsto (constRiccatiSol σ κ 0 u) atTop (𝓝 0) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hα_lt : u * σ ^ 2 / (2 * κ) < 1 := by
    rw [div_lt_one (by positivity)]
    exact (lt_div_iff₀ hσ2).mp hu
  have hexp_tend : Tendsto (fun t : ℝ ↦ Real.exp (-κ * t)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ -κ * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ) tendsto_id
    exact Real.tendsto_exp_atBot.comp hmul
  have hden_tend : Tendsto (fun t : ℝ ↦ 1 - (u * σ ^ 2 / (2 * κ)) * (1 - Real.exp (-κ * t)))
      atTop (𝓝 (1 - u * σ ^ 2 / (2 * κ))) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-κ * t)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hexp_tend
    have h2 : Tendsto (fun t : ℝ ↦ (u * σ ^ 2 / (2 * κ)) * (1 - Real.exp (-κ * t)))
        atTop (𝓝 ((u * σ ^ 2 / (2 * κ)) * (1 - 0))) :=
      tendsto_const_nhds.mul h1
    simpa only [sub_zero, mul_one] using tendsto_const_nhds.sub h2
  have hnum_tend : Tendsto (fun t : ℝ ↦ u * Real.exp (-κ * t)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hexp_tend
  have hfn : constRiccatiSol σ κ 0 u =
      fun t ↦ (u * Real.exp (-κ * t)) / (1 - (u * σ ^ 2 / (2 * κ)) * (1 - Real.exp (-κ * t))) :=
    funext fun t ↦ constRiccatiSol_eq_zero_forcing hσ hκ
  rw [hfn]
  have hdiv : Tendsto (fun t ↦ (u * Real.exp (-κ * t)) /
      (1 - (u * σ ^ 2 / (2 * κ)) * (1 - Real.exp (-κ * t))))
      atTop (𝓝 (0 / (1 - u * σ ^ 2 / (2 * κ)))) :=
    hnum_tend.div hden_tend (sub_ne_zero.mpr hα_lt.ne')
  simpa only [zero_div] using hdiv

/-- **Global `[0, ∞)` integrability in the homogeneous subcritical regime (`c = 0`, `κ > 0`,
`u < 2 * κ / σ²`)**: `ODE.constRiccatiSol σ κ 0 u` is integrable on `Ici 0`. -/
theorem integrableOn_constRiccatiSol_zero_forcing {σ κ u : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ)
    (hu : u < 2 * κ / σ ^ 2) :
    IntegrableOn (constRiccatiSol σ κ 0 u) (Ici 0) volume := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  set α := u * σ ^ 2 / (2 * κ)
  have hα_lt : α < 1 := by
    dsimp [α]
    rw [div_lt_one (by positivity)]
    exact (lt_div_iff₀ hσ2).mp hu
  set m := min (1 : ℝ) (1 - α)
  have hm_pos : 0 < m := lt_min zero_lt_one (sub_pos.mpr hα_lt)
  have hden_ge : ∀ t ∈ Ici (0 : ℝ), m ≤ 1 - α * (1 - Real.exp (-κ * t)) := by
    intro t (ht : 0 ≤ t)
    have hexp_le : Real.exp (-κ * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) ht)
    have hexp_pos : 0 < Real.exp (-κ * t) := Real.exp_pos _
    have h01 : 0 ≤ 1 - Real.exp (-κ * t) := sub_nonneg.mpr hexp_le
    have h1 : 1 - Real.exp (-κ * t) ≤ 1 := by linarith
    rcases le_or_gt 0 α with hα0 | hα0
    · calc
        m ≤ 1 - α := min_le_right _ _
        _ ≤ 1 - α * (1 - Real.exp (-κ * t)) := by nlinarith
    · calc
        m ≤ 1 := min_le_left _ _
        _ ≤ 1 - α * (1 - Real.exp (-κ * t)) := by nlinarith
  have hcont : ContinuousOn (constRiccatiSol σ κ 0 u) (Ici 0) := by
    have hΔ : 0 < constRiccatiDisc σ κ 0 := by rw [constRiccatiDisc_def]; nlinarith
    have hsq : Real.sqrt (constRiccatiDisc σ κ 0) = κ := by
      rw [constRiccatiDisc_def]; simp [hκ.le]
    have hu' : u < (κ + Real.sqrt (constRiccatiDisc σ κ 0)) / σ ^ 2 := by
      rw [hsq]
      linarith [show (κ + κ) / σ ^ 2 = 2 * κ / σ ^ 2 by ring]
    exact (isRiccatiSolOn_constRiccatiSol_Ici hσ hΔ hu').1.continuousOn
  have hexp_int : IntegrableOn (fun t ↦ (|u| / m) * Real.exp (-κ * t)) (Ici 0) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hκ) 0).const_mul (|u| / m))
  refine hexp_int.mono' (hcont.aestronglyMeasurable measurableSet_Ici) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  rw [constRiccatiSol_eq_zero_forcing hσ hκ, Real.norm_eq_abs, abs_div]
  have hm_t : m ≤ 1 - α * (1 - Real.exp (-κ * t)) := hden_ge t ht
  have hden_pos : 0 < 1 - α * (1 - Real.exp (-κ * t)) := hm_pos.trans_le hm_t
  rw [abs_of_pos hden_pos, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    |u| * Real.exp (-κ * t) / (1 - α * (1 - Real.exp (-κ * t)))
      ≤ |u| * Real.exp (-κ * t) / m := by gcongr
    _ = (|u| / m) * Real.exp (-κ * t) := by ring

/-- **Zero-discriminant explicit solution (`Δ = 0`, `c = κ² / (2 * σ²)`)**:
when `σ ≠ 0` and `constRiccatiDisc σ κ c = 0`, `ODE.constRiccatiZeroDiscSol σ κ u` solves
`y' = (σ² / 2) * y² - κ * y + c` on `{t : ℝ | 1 - (σ² / 2) * (u - κ / σ²) * t ≠ 0}` with
`y 0 = u`; in particular, when `u ≤ κ / σ²`, it is a global solution on `[0, ∞)`. -/
theorem isRiccatiSolOn_constRiccatiZeroDiscSol {σ κ c u : ℝ} (hσ : σ ≠ 0)
    (hΔ : constRiccatiDisc σ κ c = 0) :
    IsRiccatiSolOn (fun _ ↦ c) (fun _ ↦ -κ) (fun _ ↦ σ ^ 2 / 2)
      (constRiccatiZeroDiscSol σ κ u)
      {t : ℝ | 1 - (σ ^ 2 / 2) * (u - κ / σ ^ 2) * t ≠ 0} := by
  rw [isRiccatiSolOn_iff]
  intro t (ht : 1 - (σ ^ 2 / 2) * (u - κ / σ ^ 2) * t ≠ 0)
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hc : c = κ ^ 2 / (2 * σ ^ 2) := by
    rw [constRiccatiDisc_def] at hΔ
    field_simp [hσ2]
    linarith
  set w := u - κ / σ ^ 2
  set D := 1 - (σ ^ 2 / 2) * w * t
  have hD : D ≠ 0 := ht
  have hlin : HasDerivAt (fun s ↦ 1 - (σ ^ 2 / 2) * w * s) (-((σ ^ 2 / 2) * w)) t := by
    simpa [mul_one] using ((hasDerivAt_id' t).const_mul ((σ ^ 2 / 2) * w)).const_sub 1
  have hquot : HasDerivAt (constRiccatiZeroDiscSol σ κ u)
      ((σ ^ 2 / 2) * w ^ 2 / D ^ 2) t := by
    have hq := (hasDerivAt_const t (κ / σ ^ 2)).add
      ((hasDerivAt_const t w).div hlin hD)
    have hfn : (fun s ↦ κ / σ ^ 2 + w / (1 - (σ ^ 2 / 2) * w * s)) =
        constRiccatiZeroDiscSol σ κ u := by
      ext s; rfl
    change HasDerivAt (fun s ↦ κ / σ ^ 2 + w / (1 - (σ ^ 2 / 2) * w * s)) _ t at hq
    rw [hfn] at hq
    refine hq.congr_deriv ?_
    dsimp only [D]
    simp only [zero_add, zero_mul, zero_sub]
    ring
  refine hquot.hasDerivWithinAt.congr_deriv ?_
  have hsol : constRiccatiZeroDiscSol σ κ u t = κ / σ ^ 2 + w / D := rfl
  rw [hsol, hc]
  field_simp [hσ2, hD]
  ring

/-- Global `[0, ∞)` specialization of `ODE.isRiccatiSolOn_constRiccatiZeroDiscSol` when
`u ≤ κ / σ²`. -/
theorem isRiccatiSolOn_constRiccatiZeroDiscSol_Ici {σ κ c u : ℝ} (hσ : σ ≠ 0)
    (hΔ : constRiccatiDisc σ κ c = 0) (hu : u ≤ κ / σ ^ 2) :
    IsRiccatiSolOn (fun _ ↦ c) (fun _ ↦ -κ) (fun _ ↦ σ ^ 2 / 2)
        (constRiccatiZeroDiscSol σ κ u) (Ici 0) ∧
      constRiccatiZeroDiscSol σ κ u 0 = u := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  refine ⟨(isRiccatiSolOn_constRiccatiZeroDiscSol hσ hΔ).mono fun t (ht : 0 ≤ t) ↦ ?_,
    constRiccatiZeroDiscSol_zero σ κ u⟩
  have hsub : u - κ / σ ^ 2 ≤ 0 := sub_nonpos.mpr hu
  have hprod : (σ ^ 2 / 2) * (u - κ / σ ^ 2) * t ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hsub) ht
  exact (show (0 : ℝ) < 1 - (σ ^ 2 / 2) * (u - κ / σ ^ 2) * t by linarith).ne'

/-- **Zero-discriminant degeneracy witness**: when `constRiccatiDisc σ κ c = 0`, we have
`Real.sqrt (constRiccatiDisc σ κ c) = 0`, `ν₊ = ν₋ = -κ / 2`, and `constRiccatiDenom σ κ c u t = 0`
identically for all `u, t : ℝ`, demonstrating why `ODE.constRiccatiSol` degenerates to `0 / 0`
on `Δ = 0` and requires `ODE.constRiccatiZeroDiscSol`. -/
theorem constRiccatiDenom_eq_zero_of_disc_eq_zero {σ κ c : ℝ}
    (hΔ : constRiccatiDisc σ κ c = 0) (u t : ℝ) :
    Real.sqrt (constRiccatiDisc σ κ c) = 0 ∧
      constRiccatiNuPos σ κ c = constRiccatiNuNeg σ κ c ∧
      constRiccatiDenom σ κ c u t = 0 := by
  have hsq : Real.sqrt (constRiccatiDisc σ κ c) = 0 := by rw [hΔ, Real.sqrt_zero]
  refine ⟨hsq, ?_, ?_⟩
  · rw [constRiccatiNuPos_def, constRiccatiNuNeg_def, hsq]; ring
  · rw [constRiccatiDenom_def, constRiccatiNuPos_def, constRiccatiNuNeg_def, hsq]
    simp

end ConstantCoeff

/-! ### 3. Active and sharpness witnesses -/

section Witnesses

/-- **Active global and finite-time blow-up witnesses for `ODE.constRiccatiSol`**:
1. For `σ = 1`, `κ = 1`, `c = 0`, `u = 1 < 2`, `constRiccatiSol 1 1 0 1` solves
   `y' = (1/2) y² - y` globally on `[0, ∞)` with `y(0) = 1`, decays to `0`, and is integrable on
   `[0, ∞)`.
2. For `σ = 1`, `κ = 1`, `c = 0`, `u = 3 > 2`, `constRiccatiBlowUpTime 1 1 0 3 = log (3 / 2) > 0`,
   `constRiccatiSol 1 1 0 3` solves `y' = (1/2) y² - y` on `[0, log (3 / 2))`, and blows up to
   `+∞` as `t → log (3 / 2)⁻`. -/
theorem exists_constRiccatiSol_global_and_blowUp_witness :
    (IsRiccatiSolOn (fun _ ↦ (0 : ℝ)) (fun _ ↦ -1) (fun _ ↦ (1 : ℝ) ^ 2 / 2)
        (constRiccatiSol 1 1 0 1) (Ici 0) ∧
      constRiccatiSol 1 1 0 1 0 = 1 ∧
      Tendsto (constRiccatiSol 1 1 0 1) atTop (𝓝 0) ∧
      IntegrableOn (constRiccatiSol 1 1 0 1) (Ici 0) volume) ∧
    (0 < constRiccatiBlowUpTime 1 1 0 3 ∧
      IsRiccatiSolOn (fun _ ↦ (0 : ℝ)) (fun _ ↦ -1) (fun _ ↦ (1 : ℝ) ^ 2 / 2)
        (constRiccatiSol 1 1 0 3) (Ico 0 (constRiccatiBlowUpTime 1 1 0 3)) ∧
      Tendsto (constRiccatiSol 1 1 0 3) (𝓝[<] (constRiccatiBlowUpTime 1 1 0 3)) atTop) := by
  have hΔ : 0 < constRiccatiDisc (1 : ℝ) 1 0 := by rw [constRiccatiDisc_def]; norm_num
  have hsq : Real.sqrt (constRiccatiDisc (1 : ℝ) 1 0) = 1 := by
    rw [constRiccatiDisc_def]; norm_num
  have hglob := isRiccatiSolOn_constRiccatiSol_Ici (σ := 1) (κ := 1) (c := 0) (u := 1)
    one_ne_zero hΔ (by rw [hsq]; norm_num)
  have hlim := tendsto_constRiccatiSol_zero_forcing (σ := 1) (κ := 1) (u := 1)
    one_ne_zero zero_lt_one (by norm_num)
  have hint := integrableOn_constRiccatiSol_zero_forcing (σ := 1) (κ := 1) (u := 1)
    one_ne_zero zero_lt_one (by norm_num)
  have hbu_pos := constRiccatiBlowUpTime_pos (σ := 1) (κ := 1) (c := 0) (u := 3)
    one_ne_zero hΔ (by rw [hsq]; norm_num)
  have hbu := tendsto_constRiccatiSol_atTop_nhdsLT (σ := 1) (κ := 1) (c := 0) (u := 3)
    one_ne_zero hΔ (by rw [hsq]; norm_num)
  exact ⟨⟨hglob.1, hglob.2, hlim, hint⟩, ⟨hbu_pos, hbu.1, hbu.2⟩⟩

/-- **Sharpness of the non-explosion threshold**: for any `σ ≠ 0`, `0 < Δ`, and supercritical
initial datum `(κ + √Δ) / σ² < u`, no solution `y` of `y' = (σ² / 2) * y² - κ * y + c` with
`y 0 ≥ u` can exist on `[0, t*]` (where `t* = ODE.constRiccatiBlowUpTime σ κ c u`), nor globally
on `[0, ∞)`. -/
theorem not_exists_riccatiSolOn_blowUpTime_of_gt {σ κ c u : ℝ} (hσ : σ ≠ 0)
    (hΔ : 0 < constRiccatiDisc σ κ c)
    (hu : (κ + Real.sqrt (constRiccatiDisc σ κ c)) / σ ^ 2 < u) :
    ¬ ∃ y : ℝ → ℝ,
      IsRiccatiSolOn (fun _ ↦ c) (fun _ ↦ -κ) (fun _ ↦ σ ^ 2 / 2) y
        (Icc 0 (constRiccatiBlowUpTime σ κ c u)) ∧
      u ≤ y 0 := by
  rintro ⟨y, hy, hy0⟩
  set tStar := constRiccatiBlowUpTime σ κ c u
  have htStar_pos : 0 < tStar := constRiccatiBlowUpTime_pos hσ hΔ hu
  have hbu := tendsto_constRiccatiSol_atTop_nhdsLT hσ hΔ hu
  have hy_cont : ContinuousOn y (Icc 0 tStar) := hy.continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hy_cont
  have hev_ge : ∀ᶠ t in 𝓝[<] tStar, M + 1 ≤ constRiccatiSol σ κ c u t :=
    hbu.2.eventually (eventually_ge_atTop (M + 1))
  have hev_mem : ∀ᶠ t in 𝓝[<] tStar, t ∈ Ioo 0 tStar := Ioo_mem_nhdsLT htStar_pos
  obtain ⟨a, ha_ge, ha_Ioo⟩ := (hev_ge.and hev_mem).exists
  have hle : constRiccatiSol σ κ c u a ≤ y a :=
    riccati_comparison_le ha_Ioo.1.le
      (hbu.1.mono (Icc_subset_Ico_right ha_Ioo.2))
      (hy.mono (Icc_subset_Icc_right ha_Ioo.2.le))
      continuousOn_const continuousOn_const
      (by rw [constRiccatiSol_zero hσ hΔ]; exact hy0)
      (fun _ _ ↦ le_rfl) (right_mem_Icc.mpr ha_Ioo.1.le)
  have hy_le : y a ≤ M := hM ⟨a, ⟨ha_Ioo.1.le, ha_Ioo.2.le⟩, rfl⟩
  linarith

/-- **Concrete sharpness witness for the non-explosion threshold**: for `σ = 1`, `κ = 1`, `c = 0`,
and `u = 3 > 2 = (κ + √Δ) / σ²`, no global Riccati solution `y` on `[0, ∞)` can satisfy
`3 ≤ y 0`. -/
theorem not_exists_global_riccatiSol_above_threshold :
    ¬ ∃ y : ℝ → ℝ,
      IsRiccatiSolOn (fun _ ↦ (0 : ℝ)) (fun _ ↦ -1) (fun _ ↦ (1 : ℝ) ^ 2 / 2) y (Ici 0) ∧
      3 ≤ y 0 := by
  rintro ⟨y, hy, hy0⟩
  have hΔ : 0 < constRiccatiDisc (1 : ℝ) 1 0 := by rw [constRiccatiDisc_def]; norm_num
  have hsq : Real.sqrt (constRiccatiDisc (1 : ℝ) 1 0) = 1 := by rw [constRiccatiDisc_def]; norm_num
  exact not_exists_riccatiSolOn_blowUpTime_of_gt one_ne_zero hΔ (by rw [hsq]; norm_num)
    ⟨y, hy.mono fun _ ht ↦ ht.1, hy0⟩

/-- **Sharpness counterexample for forcing comparison (`ODE.riccati_comparison_le`)**:
when the forcing condition `c ≤ C` is dropped (`σ = 0`, `κ = 0`, `c ≡ 1`, `C ≡ 0`,
`b(t) = t`, `y(t) = 0` on `[0, 1]`), all remaining hypotheses (`b(0) = y(0) = 0`, continuity)
hold, yet `y 1 < b 1`. -/
theorem not_riccati_comparison_le_without_forcing_le :
    ∃ (b y c C : ℝ → ℝ),
      IsRiccatiSolOn c (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ) ^ 2 / 2) b (Icc 0 1) ∧
      IsRiccatiSolOn C (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ) ^ 2 / 2) y (Icc 0 1) ∧
      ContinuousOn c (Icc 0 1) ∧ ContinuousOn C (Icc 0 1) ∧
      b 0 ≤ y 0 ∧ y 1 < b 1 := by
  refine ⟨id, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0, ?_, ?_,
    continuousOn_const, continuousOn_const, le_rfl, zero_lt_one⟩
  · rw [isRiccatiSolOn_iff]
    intro t _
    exact (hasDerivAt_id t).hasDerivWithinAt.congr_deriv (by ring)
  · rw [isRiccatiSolOn_iff]
    intro t _
    exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr_deriv (by ring)

end Witnesses

end ODE

end
