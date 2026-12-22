module

public import PaperLib.Probability.AffineTermStructure.Riccati

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.TimeAverage

/-!
# Exponential-Hull Core Extension for CBI Martingale Problems

This module formalizes,
proving `isMartingaleProblemSolution_atsTestDomain_of_expNegTest`: for any nonnegative càdlàg Markov
family, solving the Stroock–Varadhan martingale problem for `cbiGenerator params` on decaying
exponentials `{expNegTest lam : lam > 0}` extends to the full Filipović test domain
`atsTestDomain = atsExpHull ∪ atsCompactC2`.

## Main declarations

* `ProbabilityTheory.isMartingaleProblemSolution_atsTestDomain_of_expNegTest`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Polynomial Topology

namespace ProbabilityTheory

private def HasCBIIntegrableJumps (P : CBIParams) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧
    (∀ x : ℝ, IntegrableOn (fun y : ℝ ↦ f (x + y) - f x) (Ioi 0) P.immMeasure) ∧
    (∀ x : ℝ, IntegrableOn (fun y : ℝ ↦ f (x + y) - f x - deriv f x * min 1 y)
      (Ioi 0) P.branchMeasure)

private lemma hasCBIIntegrableJumps_zero (P : CBIParams) :
    HasCBIIntegrableJumps P 0 := by
  refine ⟨contDiff_const, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp [IntegrableOn]
  · simp [IntegrableOn]

private lemma hasCBIIntegrableJumps_add {P : CBIParams} {f g : ℝ → ℝ}
    (hf : HasCBIIntegrableJumps P f) (hg : HasCBIIntegrableJumps P g) :
    HasCBIIntegrableJumps P (f + g) := by
  have hdf : Differentiable ℝ f := (hf.1.of_le one_le_two).differentiable one_ne_zero
  have hdg : Differentiable ℝ g := (hg.1.of_le one_le_two).differentiable one_ne_zero
  refine ⟨hf.1.add hg.1, fun x ↦ ?_, fun x ↦ ?_⟩
  · refine ((hf.2.1 x).add (hg.2.1 x)).congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.add_apply]
    ring
  · refine ((hf.2.2 x).add (hg.2.2 x)).congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.add_apply, deriv_add (hdf x) (hdg x)]
    ring

private lemma hasCBIIntegrableJumps_smul {P : CBIParams} (c : ℝ) {f : ℝ → ℝ}
    (hf : HasCBIIntegrableJumps P f) :
    HasCBIIntegrableJumps P (c • f) := by
  have hdf : Differentiable ℝ f := (hf.1.of_le one_le_two).differentiable one_ne_zero
  refine ⟨hf.1.const_smul c, fun x ↦ ?_, fun x ↦ ?_⟩
  · refine IntegrableOn.congr_fun ((hf.2.1 x).const_mul c) (fun y _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · refine IntegrableOn.congr_fun ((hf.2.2 x).const_mul c) (fun y _ ↦ ?_) measurableSet_Ioi
    have hd : deriv (c • f) x = c * deriv f x := by
      simpa [smul_eq_mul] using deriv_const_smul c (hdf x)
    simp only [Pi.smul_apply, smul_eq_mul, hd]
    ring

private lemma hasCBIIntegrableJumps_expNegTest (P : CBIParams) {lam : ℝ} (hlam : 0 ≤ lam) :
    HasCBIIntegrableJumps P (expNegTest lam) := by
  refine ⟨contDiff_expNegTest lam, fun x ↦ ?_, fun x ↦ ?_⟩
  · refine IntegrableOn.congr_fun
      ((P.integrableOn_one_sub_exp hlam).const_mul (-expNegTest lam x))
      (fun y _ ↦ ?_) measurableSet_Ioi
    simp only [expNegTest_apply, mul_add, Real.exp_add]
    ring
  · refine IntegrableOn.congr_fun
      ((P.integrableOn_branchingKernel hlam).const_mul (-expNegTest lam x))
      (fun y _ ↦ ?_) measurableSet_Ioi
    simp only [deriv_expNegTest, expNegTest_apply, mul_add, Real.exp_add]
    ring

private lemma cbiGenerator_zero_fn (P : CBIParams) (x : ℝ) :
    cbiGenerator P 0 x = 0 := by
  simp [cbiGenerator_def]

private lemma cbiGenerator_add_fn {P : CBIParams} {f g : ℝ → ℝ}
    (hf : HasCBIIntegrableJumps P f) (hg : HasCBIIntegrableJumps P g) (x : ℝ) :
    cbiGenerator P (f + g) x = cbiGenerator P f x + cbiGenerator P g x := by
  have hdf : Differentiable ℝ f := (hf.1.of_le one_le_two).differentiable one_ne_zero
  have hdg : Differentiable ℝ g := (hg.1.of_le one_le_two).differentiable one_ne_zero
  have hdf1 : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf.1)).2.2
  have hdg1 : ContDiff ℝ 1 (deriv g) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) g from hg.1)).2.2
  have hddf : Differentiable ℝ (deriv f) := hdf1.differentiable one_ne_zero
  have hddg : Differentiable ℝ (deriv g) := hdg1.differentiable one_ne_zero
  have hd1 : deriv (f + g) = deriv f + deriv g := funext fun z ↦ deriv_add (hdf z) (hdg z)
  have hd2 : deriv (deriv (f + g)) x = deriv (deriv f) x + deriv (deriv g) x := by
    rw [hd1]
    exact deriv_add (hddf x) (hddg x)
  have himm : ∫ y in Ioi 0, ((f + g) (x + y) - (f + g) x) ∂P.immMeasure =
      (∫ y in Ioi 0, (f (x + y) - f x) ∂P.immMeasure) +
        ∫ y in Ioi 0, (g (x + y) - g x) ∂P.immMeasure := by
    have heq : (fun y : ℝ ↦ (f + g) (x + y) - (f + g) x) =
        fun y ↦ (f (x + y) - f x) + (g (x + y) - g x) := funext fun _ ↦ by
      simp only [Pi.add_apply]
      ring
    rw [heq, integral_add (hf.2.1 x) (hg.2.1 x)]
  have hbr : ∫ y in Ioi 0, ((f + g) (x + y) - (f + g) x - deriv (f + g) x * min 1 y)
        ∂P.branchMeasure =
      (∫ y in Ioi 0, (f (x + y) - f x - deriv f x * min 1 y) ∂P.branchMeasure) +
        ∫ y in Ioi 0, (g (x + y) - g x - deriv g x * min 1 y) ∂P.branchMeasure := by
    have heq : (fun y : ℝ ↦ (f + g) (x + y) - (f + g) x - deriv (f + g) x * min 1 y) =
        fun y ↦ (f (x + y) - f x - deriv f x * min 1 y) +
          (g (x + y) - g x - deriv g x * min 1 y) := funext fun _ ↦ by
      rw [hd1]
      simp only [Pi.add_apply]
      ring
    rw [heq, integral_add (hf.2.2 x) (hg.2.2 x)]
  rw [cbiGenerator_def, cbiGenerator_def, cbiGenerator_def, hd2, himm, hbr, hd1]
  simp only [Pi.add_apply]
  ring

private lemma cbiGenerator_smul_fn {P : CBIParams} (c : ℝ) {f : ℝ → ℝ}
    (hf : HasCBIIntegrableJumps P f) (x : ℝ) :
    cbiGenerator P (c • f) x = c * cbiGenerator P f x := by
  have hdf : Differentiable ℝ f := (hf.1.of_le one_le_two).differentiable one_ne_zero
  have hdf1 : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf.1)).2.2
  have hddf : Differentiable ℝ (deriv f) := hdf1.differentiable one_ne_zero
  have hd1 : deriv (c • f) = c • deriv f := funext fun z ↦ deriv_const_smul c (hdf z)
  have hd2 : deriv (deriv (c • f)) x = c * deriv (deriv f) x := by
    rw [hd1]
    simpa [smul_eq_mul] using deriv_const_smul c (hddf x)
  have himm : ∫ y in Ioi 0, ((c • f) (x + y) - (c • f) x) ∂P.immMeasure =
      c * ∫ y in Ioi 0, (f (x + y) - f x) ∂P.immMeasure := by
    have heq : (fun y : ℝ ↦ (c • f) (x + y) - (c • f) x) =
        fun y ↦ c * (f (x + y) - f x) := funext fun _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq, integral_const_mul]
  have hbr : ∫ y in Ioi 0, ((c • f) (x + y) - (c • f) x - deriv (c • f) x * min 1 y)
        ∂P.branchMeasure =
      c * ∫ y in Ioi 0, (f (x + y) - f x - deriv f x * min 1 y) ∂P.branchMeasure := by
    have heq : (fun y : ℝ ↦ (c • f) (x + y) - (c • f) x - deriv (c • f) x * min 1 y) =
        fun y ↦ c * (f (x + y) - f x - deriv f x * min 1 y) := funext fun _ ↦ by
      rw [hd1]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq, integral_const_mul]
  rw [cbiGenerator_def, cbiGenerator_def, hd2, himm, hbr, hd1]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma continuous_cbiGenerator_of_c2b (P : CBIParams) {f : ℝ → ℝ}
    (hf : IsContDiffTwoBounded f) :
    Continuous (cbiGenerator P f) := by
  obtain ⟨hf2, ⟨C₀, h₀⟩, ⟨C₁, h₁⟩, ⟨C₂, h₂⟩⟩ := hf
  have hC₂ : 0 ≤ C₂ := (abs_nonneg _).trans (h₂ 0)
  have hdf : Differentiable ℝ f := (hf2.of_le one_le_two).differentiable one_ne_zero
  have hdf1 : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf2)).2.2
  have hddf : Differentiable ℝ (deriv f) := hdf1.differentiable one_ne_zero
  have hc_df : Continuous (deriv f) := hdf1.continuous
  have hc_ddf : Continuous (deriv (deriv f)) := hdf1.continuous_deriv le_rfl
  have himm_cont : Continuous (fun x : ℝ ↦ ∫ y in Ioi 0, (f (x + y) - f x) ∂P.immMeasure) := by
    refine MeasureTheory.continuous_of_dominated
      (fun x ↦ (((hf2.continuous.comp (continuous_const.add continuous_id)).sub
        continuous_const).aestronglyMeasurable))
      (bound := fun y ↦ max C₁ (2 * C₀) * min 1 y)
      (fun x ↦ ?_) (P.integrableOn_imm_min.const_mul _)
      (ae_of_all _ fun y ↦ by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := hy
    rw [Real.norm_eq_abs]
    rcases le_total y 1 with hy1 | hy1
    · rw [min_eq_right hy1]
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc x (x + y))
        (fun z _ ↦ hdf z) (fun z _ ↦ by simpa [Real.norm_eq_abs] using h₁ z) (convex_Icc _ _)
        (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
      simp only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hy0] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hy0.le)
    · rw [min_eq_left hy1, mul_one]
      have hbd : |f (x + y) - f x| ≤ 2 * C₀ := by
        have ht := norm_sub_le (f (x + y)) (f x)
        simp only [Real.norm_eq_abs] at ht
        linarith [h₀ (x + y), h₀ x]
      exact hbd.trans (le_max_right _ _)
  have hbr_cont : Continuous (fun x : ℝ ↦
      ∫ y in Ioi 0, (f (x + y) - f x - deriv f x * min 1 y) ∂P.branchMeasure) := by
    refine MeasureTheory.continuous_of_dominated
      (fun x ↦ ((((hf2.continuous.comp (continuous_const.add continuous_id)).sub
        continuous_const).sub (continuous_const.mul
          (continuous_const.min continuous_id))).aestronglyMeasurable))
      (bound := fun y ↦ (C₂ + C₁ + 2 * C₀) * min 1 (y ^ 2))
      (fun x ↦ ?_) (P.integrableOn_branch_min.const_mul _)
      (ae_of_all _ fun y ↦ by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := hy
    rw [Real.norm_eq_abs]
    rcases le_total y 1 with hy1 | hy1
    · have hy2 : y ^ 2 ≤ 1 := by nlinarith
      rw [min_eq_right hy1, min_eq_right hy2]
      let g : ℝ → ℝ := fun u ↦ f (x + u) - f x - deriv f x * u
      have hg_diff : ∀ u, HasDerivAt g (deriv f (x + u) - deriv f x) u := fun u ↦ by
        have h1 : HasDerivAt (fun r : ℝ ↦ f (x + r)) (deriv f (x + u)) u :=
          ((hdf (x + u)).hasDerivAt.comp u ((hasDerivAt_id' u).const_add x)).congr_deriv (by ring)
        have h2 : HasDerivAt (fun r : ℝ ↦ deriv f x * r) (deriv f x) u :=
          ((hasDerivAt_id' u).const_mul (deriv f x)).congr_deriv (by ring)
        exact (h1.sub_const (f x)).sub h2
      have hg_lip : ∀ u ∈ Icc 0 y, ‖deriv g u‖ ≤ C₂ * y := fun u hu ↦ by
        rw [(hg_diff u).deriv, Real.norm_eq_abs]
        have hm := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc x (x + u))
          (fun z _ ↦ hddf z) (fun z _ ↦ by simpa [Real.norm_eq_abs] using h₂ z) (convex_Icc _ _)
          (left_mem_Icc.mpr (by linarith [hu.1])) (right_mem_Icc.mpr (by linarith [hu.1]))
        simp only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hu.1] at hm
        exact hm.trans (mul_le_mul_of_nonneg_left hu.2 hC₂)
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc 0 y)
        (fun u _ ↦ (hg_diff u).differentiableAt) hg_lip (convex_Icc _ _)
        (left_mem_Icc.mpr hy0.le) (right_mem_Icc.mpr hy0.le)
      have hg0 : g 0 = 0 := by simp [g]
      rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hy0] at hmvt
      dsimp only [g] at hmvt
      have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans (h₀ 0)
      have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans (h₁ 0)
      nlinarith [sq_nonneg y]
    · have hy2 : 1 ≤ y ^ 2 := by nlinarith
      rw [min_eq_left hy1, min_eq_left hy2, mul_one, mul_one]
      have hbd1 : |f (x + y) - f x| ≤ 2 * C₀ := by
        have ht := norm_sub_le (f (x + y)) (f x)
        simp only [Real.norm_eq_abs] at ht
        linarith [h₀ (x + y), h₀ x]
      have hbd2 : |f (x + y) - f x - deriv f x| ≤ 2 * C₀ + C₁ := by
        have ht := norm_sub_le (f (x + y) - f x) (deriv f x)
        simp only [Real.norm_eq_abs] at ht
        linarith [h₁ x]
      linarith
  have heq : cbiGenerator P f = fun x ↦
      P.diffCoeff * x * deriv (deriv f) x + (P.linDrift * x + P.immDrift) * deriv f x +
        (∫ y in Ioi 0, (f (x + y) - f x) ∂P.immMeasure) +
        x * ∫ y in Ioi 0, (f (x + y) - f x - deriv f x * min 1 y) ∂P.branchMeasure :=
    funext (cbiGenerator_def P f)
  rw [heq]
  exact ((((continuous_const.mul continuous_id).mul hc_ddf).add
    (((continuous_const.mul continuous_id).add continuous_const).mul hc_df)).add himm_cont).add
    (continuous_id.mul hbr_cont)

private lemma intervalIntegrable_comp_cadlag {f : ℝ → ℝ} (hf : Continuous f)
    {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ f (x s.toNNReal)) volume a b := by
  let yPath : SkorokhodSpace ℝ := ⟨fun u ↦ f (x u),
    ⟨fun u ↦ hf.continuousAt.comp_continuousWithinAt (hx.isRightContinuous u),
      fun u ↦ by
        obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT u
        exact ⟨f l, hf.continuousAt.tendsto.comp hl⟩⟩⟩
  exact yPath.intervalIntegrable a b

private lemma mul_exp_neg_two_le (x : ℝ) (hx : 0 ≤ x) : x * Real.exp (-2 * x) ≤ 1 := by
  have h1 : 2 * x + 1 ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have h2 : x ≤ Real.exp (2 * x) := by linarith
  have hm := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-2 * x)).le
  rwa [← Real.exp_add, show 2 * x + -2 * x = 0 by ring, Real.exp_zero] at hm

private def cbiGenDecayConst (P : CBIParams) : ℝ :=
  2 * P.diffCoeff + |P.linDrift| + P.immDrift +
    2 * (∫ y in Ioi 0, min 1 y ∂P.immMeasure) +
    3 * ∫ y in Ioi 0, min 1 (y ^ 2) ∂P.branchMeasure

private lemma cbiGenDecayConst_nonneg (P : CBIParams) : 0 ≤ cbiGenDecayConst P := by
  have hI_imm : 0 ≤ ∫ y in Ioi 0, min 1 y ∂P.immMeasure :=
    setIntegral_nonneg measurableSet_Ioi fun _ (hy : 0 < _) ↦ le_min zero_le_one hy.le
  have hI_br : 0 ≤ ∫ y in Ioi 0, min 1 (y ^ 2) ∂P.branchMeasure :=
    setIntegral_nonneg measurableSet_Ioi fun y _ ↦ le_min zero_le_one (sq_nonneg y)
  dsimp only [cbiGenDecayConst]
  linarith [P.diffCoeff_nonneg, abs_nonneg P.linDrift, P.immDrift_nonneg]

private lemma cbiGenerator_bound_of_exp_decay (P : CBIParams) {h : ℝ → ℝ}
    (hh : HasCBIIntegrableJumps P h) {ε : ℝ} (hε : 0 ≤ ε)
    (h0 : ∀ x ≥ 0, |h x| ≤ ε * Real.exp (-2 * x))
    (h1 : ∀ x ≥ 0, |deriv h x| ≤ ε * Real.exp (-2 * x))
    (h2 : ∀ x ≥ 0, |deriv (deriv h) x| ≤ 2 * ε * Real.exp (-2 * x)) :
    ∀ x ≥ 0, |cbiGenerator P h x| ≤ cbiGenDecayConst P * ε := by
  let I_imm : ℝ := ∫ y in Ioi 0, min 1 y ∂P.immMeasure
  let I_br : ℝ := ∫ y in Ioi 0, min 1 (y ^ 2) ∂P.branchMeasure
  have hI_br_nn : 0 ≤ I_br :=
    setIntegral_nonneg measurableSet_Ioi fun y _ ↦ le_min zero_le_one (sq_nonneg y)
  intro x hx
  have hdf : Differentiable ℝ h := (hh.1.of_le one_le_two).differentiable one_ne_zero
  have hdf1 : ContDiff ℝ 1 (deriv h) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) h from hh.1)).2.2
  have hddf : Differentiable ℝ (deriv h) := hdf1.differentiable one_ne_zero
  have hx_exp : x * Real.exp (-2 * x) ≤ 1 := mul_exp_neg_two_le x hx
  have hexp_le1 : Real.exp (-2 * x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hterm1 : |P.diffCoeff * x * deriv (deriv h) x| ≤ 2 * P.diffCoeff * ε := by
    rw [abs_mul, abs_mul, abs_of_nonneg P.diffCoeff_nonneg, abs_of_nonneg hx]
    calc P.diffCoeff * x * |deriv (deriv h) x|
        ≤ P.diffCoeff * x * (2 * ε * Real.exp (-2 * x)) :=
          mul_le_mul_of_nonneg_left (h2 x hx) (mul_nonneg P.diffCoeff_nonneg hx)
      _ = 2 * P.diffCoeff * ε * (x * Real.exp (-2 * x)) := by ring
      _ ≤ 2 * P.diffCoeff * ε * 1 :=
          mul_le_mul_of_nonneg_left hx_exp (by positivity [P.diffCoeff_nonneg])
      _ = 2 * P.diffCoeff * ε := mul_one _
  have hterm2 : |(P.linDrift * x + P.immDrift) * deriv h x| ≤
      (|P.linDrift| + P.immDrift) * ε := by
    rw [abs_mul]
    have habs_lin : |P.linDrift * x + P.immDrift| ≤ |P.linDrift| * x + P.immDrift := by
      refine (abs_add_le _ _).trans (add_le_add ?_ (abs_of_nonneg P.immDrift_nonneg).le)
      rw [abs_mul, abs_of_nonneg hx]
    calc |P.linDrift * x + P.immDrift| * |deriv h x|
        ≤ (|P.linDrift| * x + P.immDrift) * (ε * Real.exp (-2 * x)) :=
          mul_le_mul habs_lin (h1 x hx) (abs_nonneg _) (by positivity [P.immDrift_nonneg])
      _ = |P.linDrift| * ε * (x * Real.exp (-2 * x)) + P.immDrift * ε * Real.exp (-2 * x) := by
          ring
      _ ≤ |P.linDrift| * ε * 1 + P.immDrift * ε * 1 := add_le_add
          (mul_le_mul_of_nonneg_left hx_exp (by positivity))
          (mul_le_mul_of_nonneg_left hexp_le1 (by positivity [P.immDrift_nonneg]))
      _ = (|P.linDrift| + P.immDrift) * ε := by ring
  have hterm3 : |∫ y in Ioi 0, (h (x + y) - h x) ∂P.immMeasure| ≤ 2 * I_imm * ε := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (P.integrableOn_imm_min.const_mul (2 * ε)) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := hy
      rw [Real.norm_eq_abs]
      rcases le_total y 1 with hy1 | hy1
      · rw [min_eq_right hy1]
        have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc x (x + y))
          (fun z _ ↦ hdf z)
          (fun z hz ↦ by
            rw [Real.norm_eq_abs]
            exact (h1 z (hx.trans hz.1)).trans
              (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith [hz.1])) hε))
          (convex_Icc _ _) (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
        simp only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hy0, mul_one] at hmvt
        nlinarith
      · rw [min_eq_left hy1, mul_one]
        have hexp_xy : Real.exp (-2 * (x + y)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith)
        have hb1 : |h (x + y)| ≤ ε := (h0 (x + y) (add_nonneg hx hy0.le)).trans
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp_xy hε)
        have hb2 : |h x| ≤ ε := (h0 x hx).trans
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp_le1 hε)
        have htri := norm_sub_le (h (x + y)) (h x)
        simp only [Real.norm_eq_abs] at htri
        linarith
    · rw [integral_const_mul]
      dsimp only [I_imm]
      ring
  have hterm4 : |x * ∫ y in Ioi 0, (h (x + y) - h x - deriv h x * min 1 y) ∂P.branchMeasure| ≤
      3 * I_br * ε := by
    rw [abs_mul, abs_of_nonneg hx, ← Real.norm_eq_abs]
    have hbr_bd : ‖∫ y in Ioi 0, (h (x + y) - h x - deriv h x * min 1 y) ∂P.branchMeasure‖ ≤
        3 * ε * Real.exp (-2 * x) * I_br := by
      refine (norm_integral_le_of_norm_le
        (P.integrableOn_branch_min.const_mul (3 * ε * Real.exp (-2 * x))) ?_).trans_eq ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have hy0 : 0 < y := hy
        rw [Real.norm_eq_abs]
        rcases le_total y 1 with hy1 | hy1
        · have hy2 : y ^ 2 ≤ 1 := by nlinarith
          rw [min_eq_right hy1, min_eq_right hy2]
          let g : ℝ → ℝ := fun u ↦ h (x + u) - h x - deriv h x * u
          have hg_diff : ∀ u, HasDerivAt g (deriv h (x + u) - deriv h x) u := fun u ↦ by
            have hd_a : HasDerivAt (fun r : ℝ ↦ h (x + r)) (deriv h (x + u)) u :=
              ((hdf (x + u)).hasDerivAt.comp u
                ((hasDerivAt_id' u).const_add x)).congr_deriv (by ring)
            have hd_b : HasDerivAt (fun r : ℝ ↦ deriv h x * r) (deriv h x) u :=
              ((hasDerivAt_id' u).const_mul (deriv h x)).congr_deriv (by ring)
            exact (hd_a.sub_const (h x)).sub hd_b
          have hg_lip : ∀ u ∈ Icc 0 y, ‖deriv g u‖ ≤ 2 * ε * Real.exp (-2 * x) * y :=
            fun u hu ↦ by
              rw [(hg_diff u).deriv, Real.norm_eq_abs]
              have hm := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc x (x + u))
                (fun z _ ↦ hddf z)
                (fun z hz ↦ by
                  rw [Real.norm_eq_abs]
                  have hexp_z : Real.exp (-2 * z) ≤ Real.exp (-2 * x) :=
                    Real.exp_le_exp.mpr (by linarith [hz.1])
                  exact (h2 z (hx.trans hz.1)).trans
                    (mul_le_mul_of_nonneg_left hexp_z (by positivity)))
                (convex_Icc _ _)
                (left_mem_Icc.mpr (by linarith [hu.1])) (right_mem_Icc.mpr (by linarith [hu.1]))
              simp only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hu.1] at hm
              nlinarith [hm, hu.2, mul_nonneg hε (Real.exp_pos (-2 * x)).le]
          have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc 0 y)
            (fun u _ ↦ (hg_diff u).differentiableAt) hg_lip (convex_Icc _ _)
            (left_mem_Icc.mpr hy0.le) (right_mem_Icc.mpr hy0.le)
          have hg0 : g 0 = 0 := by simp [g]
          rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hy0] at hmvt
          dsimp only [g] at hmvt
          nlinarith [sq_nonneg y, mul_nonneg hε (Real.exp_pos (-2 * x)).le]
        · have hy2 : 1 ≤ y ^ 2 := by nlinarith
          rw [min_eq_left hy1, min_eq_left hy2, mul_one, mul_one]
          have hb1 : |h (x + y)| ≤ ε * Real.exp (-2 * x) :=
            (h0 (x + y) (add_nonneg hx hy0.le)).trans
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hε)
          have hb2 := h0 x hx
          have hb3 := h1 x hx
          have ht1 := norm_sub_le (h (x + y) - h x) (deriv h x)
          have ht2 := norm_sub_le (h (x + y)) (h x)
          simp only [Real.norm_eq_abs] at ht1 ht2
          linarith
      · rw [integral_const_mul]
    calc x * ‖∫ y in Ioi 0, (h (x + y) - h x - deriv h x * min 1 y) ∂P.branchMeasure‖
        ≤ x * (3 * ε * Real.exp (-2 * x) * I_br) := mul_le_mul_of_nonneg_left hbr_bd hx
      _ = 3 * I_br * ε * (x * Real.exp (-2 * x)) := by ring
      _ ≤ 3 * I_br * ε * 1 := mul_le_mul_of_nonneg_left hx_exp (by positivity)
      _ = 3 * I_br * ε := mul_one _
  rw [cbiGenerator_def]
  have htri : |P.diffCoeff * x * deriv (deriv h) x + (P.linDrift * x + P.immDrift) * deriv h x +
      (∫ y in Ioi 0, (h (x + y) - h x) ∂P.immMeasure) +
      x * ∫ y in Ioi 0, (h (x + y) - h x - deriv h x * min 1 y) ∂P.branchMeasure| ≤
      |P.diffCoeff * x * deriv (deriv h) x| + |(P.linDrift * x + P.immDrift) * deriv h x| +
      |∫ y in Ioi 0, (h (x + y) - h x) ∂P.immMeasure| +
      |x * ∫ y in Ioi 0, (h (x + y) - h x - deriv h x * min 1 y) ∂P.branchMeasure| := by
    linarith [abs_add_le
      (P.diffCoeff * x * deriv (deriv h) x + (P.linDrift * x + P.immDrift) * deriv h x +
        ∫ y in Ioi 0, (h (x + y) - h x) ∂P.immMeasure)
      (x * ∫ y in Ioi 0, (h (x + y) - h x - deriv h x * min 1 y) ∂P.branchMeasure),
      abs_add_le
        (P.diffCoeff * x * deriv (deriv h) x + (P.linDrift * x + P.immDrift) * deriv h x)
        (∫ y in Ioi 0, (h (x + y) - h x) ∂P.immMeasure),
      abs_add_le (P.diffCoeff * x * deriv (deriv h) x) ((P.linDrift * x + P.immDrift) * deriv h x)]
  change _ ≤ (2 * P.diffCoeff + |P.linDrift| + P.immDrift + 2 * I_imm + 3 * I_br) * ε
  linarith

private lemma exists_atsExpHull_approx_of_atsCompactC2 {f : ℝ → ℝ} (hf : f ∈ atsCompactC2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ fn ∈ atsExpHull,
      (∀ x ≥ 0, |fn x - f x| ≤ ε * Real.exp (-2 * x)) ∧
      (∀ x ≥ 0, |deriv fn x - deriv f x| ≤ ε * Real.exp (-2 * x)) ∧
      (∀ x ≥ 0, |deriv (deriv fn) x - deriv (deriv f) x| ≤ 2 * ε * Real.exp (-2 * x)) := by
  obtain ⟨hf2, hsupp⟩ := hf
  obtain ⟨M, _, hM_supp⟩ := hsupp.isBounded.exists_pos_norm_le
  have hf_zero_gt : ∀ y : ℝ, M < y → f y = 0 := fun y hy ↦ by
    by_contra hne
    have hmem : y ∈ tsupport f := subset_tsupport f hne
    have hle : |y| ≤ M := by simpa [Real.norm_eq_abs] using hM_supp y hmem
    linarith [le_abs_self y]
  let g : ℝ → ℝ := fun z ↦ if 0 < z then f (-Real.log z) else 0
  let r₀ : ℝ := Real.exp (-(M + 1))
  have hr₀_pos : 0 < r₀ := Real.exp_pos _
  have hg_zero_on : ∀ z < r₀, g z = 0 := fun z hz ↦ by
    dsimp only [g]
    split_ifs with hz0
    · have hlog : Real.log z < -(M + 1) := (Real.log_lt_iff_lt_exp hz0).mpr hz
      exact hf_zero_gt (-Real.log z) (by linarith)
    · rfl
  have hg_c2 : ContDiff ℝ 2 g := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : 0 < z
    · have hc_pos : ContDiffAt ℝ 2 (fun w : ℝ ↦ f (-Real.log w)) z :=
        hf2.contDiffAt.comp z ((Real.contDiffAt_log.mpr (ne_of_gt hz)).neg)
      refine hc_pos.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hz] with w hw
      have hw0 : 0 < w := hw
      simp [g, hw0]
    · have hlt : z < r₀ := (le_of_not_gt hz).trans_lt hr₀_pos
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with w hw
      exact hg_zero_on w hw
  have hg0 : g 0 = 0 := hg_zero_on 0 hr₀_pos
  have hdg0 : deriv g 0 = 0 := by
    have hev : g =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hr₀_pos] with w hw
      exact hg_zero_on w hw
    simpa using hev.deriv_eq
  have hdf_g : Differentiable ℝ g := (hg_c2.of_le one_le_two).differentiable one_ne_zero
  have hdg_c1 : ContDiff ℝ 1 (deriv g) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) g from hg_c2)).2.2
  have hddg_cont : Continuous (deriv (deriv g)) := hdg_c1.continuous_deriv le_rfl
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 1 (deriv (deriv g))
    hddg_cont.continuousOn ε hε
  let d : ℕ := q.natDegree + 1
  let c_coeff (k : ℕ) : ℝ := q.coeff k / (((k : ℝ) + 1) * ((k : ℝ) + 2))
  let p_fn : ℝ → ℝ := fun z ↦ ∑ k ∈ Finset.range d, c_coeff k * z ^ (k + 2)
  let p1_fn : ℝ → ℝ := fun z ↦ ∑ k ∈ Finset.range d, (q.coeff k / ((k : ℝ) + 1)) * z ^ (k + 1)
  let p2_fn : ℝ → ℝ := fun z ↦ ∑ k ∈ Finset.range d, q.coeff k * z ^ k
  have hp2_eq_q : ∀ z : ℝ, p2_fn z = q.eval z := fun z ↦ by
    dsimp only [p2_fn, d]
    rw [Polynomial.eval_eq_sum_range]
  have hp1_deriv : ∀ z : ℝ, HasDerivAt p1_fn (p2_fn z) z := fun z ↦ by
    dsimp only [p1_fn, p2_fn]
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hd_pow : HasDerivAt (fun w : ℝ ↦ w ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * z ^ k) z := by
      simpa using hasDerivAt_pow (k + 1) z
    refine (hd_pow.const_mul (q.coeff k / ((k : ℝ) + 1))).congr_deriv ?_
    push_cast
    field_simp [hk1]
  have hp_deriv : ∀ z : ℝ, HasDerivAt p_fn (p1_fn z) z := fun z ↦ by
    dsimp only [p_fn, p1_fn, c_coeff]
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
    have hd_pow : HasDerivAt (fun w : ℝ ↦ w ^ (k + 2)) (((k + 2 : ℕ) : ℝ) * z ^ (k + 1)) z := by
      simpa using hasDerivAt_pow (k + 2) z
    refine (hd_pow.const_mul (q.coeff k / (((k : ℝ) + 1) * ((k : ℝ) + 2)))).congr_deriv ?_
    push_cast
    field_simp [hk2]
  have hp2_bound : ∀ z ∈ Icc (0 : ℝ) 1, |p2_fn z - deriv (deriv g) z| ≤ ε := fun z hz ↦ by
    rw [hp2_eq_q z]
    exact (hq z hz).le
  have hp1_bound : ∀ z ∈ Icc (0 : ℝ) 1, |p1_fn z - deriv g z| ≤ ε * z := fun z hz ↦ by
    have hdiff_d1 : ∀ w : ℝ,
        HasDerivAt (fun u ↦ p1_fn u - deriv g u) (p2_fn w - deriv (deriv g) w) w := fun w ↦
      (hp1_deriv w).sub (hdg_c1.differentiable one_ne_zero w).hasDerivAt
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc 0 z)
      (fun w _ ↦ (hdiff_d1 w).differentiableAt)
      (fun w hw ↦ by
        rw [(hdiff_d1 w).deriv, Real.norm_eq_abs]
        exact hp2_bound w ⟨hw.1, hw.2.trans hz.2⟩)
      (convex_Icc 0 z) (left_mem_Icc.mpr hz.1) (right_mem_Icc.mpr hz.1)
    have hp1_0 : p1_fn 0 = 0 := by simp [p1_fn]
    simp only [hp1_0, hdg0, sub_zero, Real.norm_eq_abs, abs_of_nonneg hz.1] at hmvt
    exact hmvt
  have hp0_bound : ∀ z ∈ Icc (0 : ℝ) 1, |p_fn z - g z| ≤ ε * z ^ 2 := fun z hz ↦ by
    let φ : ℝ → ℝ := fun w ↦ p_fn w - g w
    have hφ0 : φ 0 = 0 := by simp [φ, p_fn, hg0]
    have hφ_deriv : ∀ w : ℝ, HasDerivAt φ (p1_fn w - deriv g w) w := fun w ↦
      (hp_deriv w).sub (hdf_g w).hasDerivAt
    have hφ_int : IntervalIntegrable (fun w ↦ p1_fn w - deriv g w) volume 0 z :=
      ((Continuous.sub (Differentiable.continuous fun w ↦ (hp1_deriv w).differentiableAt)
        hdg_c1.continuous)).intervalIntegrable 0 z
    have hftc : ∫ w in (0 : ℝ)..z, (p1_fn w - deriv g w) = φ z - φ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ ↦ hφ_deriv w) hφ_int
    rw [hφ0, sub_zero] at hftc
    dsimp only [φ] at hftc
    rw [← hftc]
    calc |∫ w in (0 : ℝ)..z, (p1_fn w - deriv g w)|
        ≤ ∫ w in (0 : ℝ)..z, ε * w := by
          refine intervalIntegral.abs_integral_le_integral_abs hz.1 |>.trans ?_
          refine intervalIntegral.integral_mono_on hz.1
            ((Continuous.abs (Continuous.sub
              (Differentiable.continuous fun w ↦ (hp1_deriv w).differentiableAt)
              hdg_c1.continuous)).intervalIntegrable 0 z)
            ((continuous_const.mul continuous_id).intervalIntegrable 0 z)
            fun w hw ↦ hp1_bound w ⟨hw.1, hw.2.trans hz.2⟩
      _ = ε * (z ^ 2 / 2) := by
          rw [intervalIntegral.integral_const_mul, integral_id, zero_pow two_ne_zero, sub_zero]
      _ ≤ ε * z ^ 2 := by nlinarith [sq_nonneg z]
  let fn : ℝ → ℝ := ∑ k ∈ Finset.range d, c_coeff k • expNegTest ((k : ℝ) + 2)
  have hfn_mem : fn ∈ atsExpHull := by
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ (c_coeff k) ?_
    exact expNegTest_mem_atsExpHull (by positivity)
  have hfn_eq_p : ∀ x : ℝ, fn x = p_fn (Real.exp (-x)) := fun x ↦ by
    simp only [fn, p_fn, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, expNegTest_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    have hpow : (Real.exp (-x)) ^ (k + 2) = Real.exp (-((k + 2 : ℕ) : ℝ) * x) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    rw [hpow]
    push_cast
    rfl
  have hf_eq_g : ∀ x : ℝ, f x = g (Real.exp (-x)) := fun x ↦ by
    simp [g, Real.exp_pos (-x)]
  have hchain : ∀ (h h1 h2 : ℝ → ℝ),
      (∀ z, HasDerivAt h (h1 z) z) → (∀ z, HasDerivAt h1 (h2 z) z) →
      ∀ x : ℝ, deriv (fun y ↦ h (Real.exp (-y))) x = -Real.exp (-x) * h1 (Real.exp (-x)) ∧
        deriv (deriv fun y ↦ h (Real.exp (-y))) x =
          Real.exp (-2 * x) * h2 (Real.exp (-x)) + Real.exp (-x) * h1 (Real.exp (-x)) := by
    intro h h1 h2 hh1 hh2 x
    have hexp_d : ∀ y : ℝ, HasDerivAt (fun w : ℝ ↦ Real.exp (-w)) (-Real.exp (-y)) y :=
      fun y ↦ (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_id' y).neg
        |>.congr_deriv (by ring)
    have hd1 : ∀ y : ℝ, HasDerivAt (fun w ↦ h (Real.exp (-w)))
        (-Real.exp (-y) * h1 (Real.exp (-y))) y := fun y ↦
      ((hh1 (Real.exp (-y))).comp y (hexp_d y)).congr_deriv (by ring)
    have hd1_eq : deriv (fun w ↦ h (Real.exp (-w))) =
        fun y ↦ -Real.exp (-y) * h1 (Real.exp (-y)) := funext fun y ↦ (hd1 y).deriv
    refine ⟨(hd1 x).deriv, ?_⟩
    rw [hd1_eq]
    have hd_neg_exp : HasDerivAt (fun y : ℝ ↦ -Real.exp (-y)) (Real.exp (-x)) x :=
      ((hexp_d x).neg).congr_deriv (by ring)
    have hd_h1 : HasDerivAt (fun y : ℝ ↦ h1 (Real.exp (-y)))
        (-Real.exp (-x) * h2 (Real.exp (-x))) x :=
      ((hh2 (Real.exp (-x))).comp x (hexp_d x)).congr_deriv (by ring)
    have hd2 := (hd_neg_exp.mul hd_h1).deriv
    refine hd2.trans ?_
    have hexp2 : Real.exp (-x) * Real.exp (-x) = Real.exp (-2 * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.exp (-x) * h1 (Real.exp (-x)) +
          -Real.exp (-x) * (-Real.exp (-x) * h2 (Real.exp (-x)))
        = (Real.exp (-x) * Real.exp (-x)) * h2 (Real.exp (-x)) +
            Real.exp (-x) * h1 (Real.exp (-x)) := by ring
      _ = Real.exp (-2 * x) * h2 (Real.exp (-x)) + Real.exp (-x) * h1 (Real.exp (-x)) := by
          rw [hexp2]
  have hchain_p := hchain p_fn p1_fn p2_fn hp_deriv hp1_deriv
  have hchain_g := hchain g (deriv g) (deriv (deriv g)) (fun z ↦ (hdf_g z).hasDerivAt)
    (fun z ↦ (hdg_c1.differentiable one_ne_zero z).hasDerivAt)
  refine ⟨fn, hfn_mem, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hfn_eq_p x, hf_eq_g x]
    have hz_mem : Real.exp (-x) ∈ Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
    have hsq : (Real.exp (-x)) ^ 2 = Real.exp (-2 * x) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    exact (hp0_bound _ hz_mem).trans_eq (by rw [hsq])
  · have hfn_fun : fn = fun y ↦ p_fn (Real.exp (-y)) := funext hfn_eq_p
    have hf_fun : f = fun y ↦ g (Real.exp (-y)) := funext hf_eq_g
    rw [hfn_fun, hf_fun, (hchain_p x).1, (hchain_g x).1]
    have hz_mem : Real.exp (-x) ∈ Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
    have hrew : -Real.exp (-x) * p1_fn (Real.exp (-x)) -
        -Real.exp (-x) * deriv g (Real.exp (-x)) =
        -Real.exp (-x) * (p1_fn (Real.exp (-x)) - deriv g (Real.exp (-x))) := by ring
    rw [hrew, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-x) * |p1_fn (Real.exp (-x)) - deriv g (Real.exp (-x))|
        ≤ Real.exp (-x) * (ε * Real.exp (-x)) :=
          mul_le_mul_of_nonneg_left (hp1_bound _ hz_mem) (Real.exp_pos _).le
      _ = ε * (Real.exp (-x) * Real.exp (-x)) := by ring
      _ = ε * Real.exp (-2 * x) := by
          rw [← Real.exp_add]
          congr 2
          ring
  · have hfn_fun : fn = fun y ↦ p_fn (Real.exp (-y)) := funext hfn_eq_p
    have hf_fun : f = fun y ↦ g (Real.exp (-y)) := funext hf_eq_g
    rw [hfn_fun, hf_fun, (hchain_p x).2, (hchain_g x).2]
    have hz_mem : Real.exp (-x) ∈ Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
    have hrew :
        (Real.exp (-2 * x) * p2_fn (Real.exp (-x)) + Real.exp (-x) * p1_fn (Real.exp (-x))) -
        (Real.exp (-2 * x) * deriv (deriv g) (Real.exp (-x)) +
          Real.exp (-x) * deriv g (Real.exp (-x))) =
        Real.exp (-2 * x) * (p2_fn (Real.exp (-x)) - deriv (deriv g) (Real.exp (-x))) +
          Real.exp (-x) * (p1_fn (Real.exp (-x)) - deriv g (Real.exp (-x))) := by ring
    rw [hrew]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (Real.exp_pos _)]
    have hb2 : Real.exp (-2 * x) * |p2_fn (Real.exp (-x)) - deriv (deriv g) (Real.exp (-x))| ≤
        ε * Real.exp (-2 * x) := by
      calc Real.exp (-2 * x) * |p2_fn (Real.exp (-x)) - deriv (deriv g) (Real.exp (-x))|
          ≤ Real.exp (-2 * x) * ε :=
            mul_le_mul_of_nonneg_left (hp2_bound _ hz_mem) (Real.exp_pos _).le
        _ = ε * Real.exp (-2 * x) := mul_comm _ _
    have hb1 : Real.exp (-x) * |p1_fn (Real.exp (-x)) - deriv g (Real.exp (-x))| ≤
        ε * Real.exp (-2 * x) := by
      calc Real.exp (-x) * |p1_fn (Real.exp (-x)) - deriv g (Real.exp (-x))|
          ≤ Real.exp (-x) * (ε * Real.exp (-x)) :=
            mul_le_mul_of_nonneg_left (hp1_bound _ hz_mem) (Real.exp_pos _).le
        _ = ε * (Real.exp (-x) * Real.exp (-x)) := by ring
        _ = ε * Real.exp (-2 * x) := by
            rw [← Real.exp_add]
            congr 2
            ring
    linarith

private lemma stronglyAdapted_dynkinProcess_of_continuous
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {R : ℝ≥0 → Ω → ℝ}
    (hadp : StronglyAdapted ℱ R) (hcad : ∀ ω, IsCadlag (fun t : ℝ≥0 ↦ R t ω))
    {L : (ℝ → ℝ) → ℝ → ℝ} {f : ℝ → ℝ} (hf : Continuous f) (hLf : Continuous (L f)) :
    StronglyAdapted ℱ (dynkinProcess L R f) := by
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ L f (R t ω)
  have hadp_Y : StronglyAdapted ℱ Y := fun t ↦ hLf.comp_stronglyMeasurable (hadp t)
  have hrc_Y : ∀ ω, IsRightContinuous (fun t : ℝ≥0 ↦ Y t ω) := fun ω t ↦
    hLf.continuousAt.comp_continuousWithinAt ((hcad ω).isRightContinuous t)
  have hadp_I :=
    (hadp_Y.isStronglyProgressive_of_isRightContinuous hrc_Y).stronglyAdapted_timeIntegral
  intro t
  exact ((hf.comp_stronglyMeasurable (hadp t)).sub
    ((hf.comp_stronglyMeasurable (hadp 0)).mono (ℱ.mono bot_le))).sub (hadp_I t)

/-- Extending the Stroock–Varadhan martingale problem from decaying exponentials $\{e_\lambda :
\lambda > 0\}$ to the full Filipović test domain `atsTestDomain = atsExpHull ∪ atsCompactC2`. -/
theorem isMartingaleProblemSolution_atsTestDomain_of_expNegTest
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {params : CBIParams}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hmarkov : IsNonnegCadlagMarkovFamily ℱ P R)
    (hexp : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃lam : ℝ⦄, 0 < lam →
      Martingale (dynkinProcess (cbiGenerator params) R (expNegTest lam)) ℱ (P x)) :
    ∀ ⦃x : ℝ⦄, 0 ≤ x →
      IsMartingaleProblemSolution (cbiGenerator params) atsTestDomain ℱ R (P x) := by
  have hhull : ∀ g ∈ atsExpHull, HasCBIIntegrableJumps params g ∧
      Continuous g ∧ Continuous (cbiGenerator params g) ∧
      (∃ C : ℝ, ∀ y ≥ 0, |g y| ≤ C ∧ |cbiGenerator params g y| ≤ C) ∧
      (∀ ⦃x : ℝ⦄, 0 ≤ x → Martingale (dynkinProcess (cbiGenerator params) R g) ℱ (P x)) := by
    intro g hg
    refine Submodule.span_induction
      (p := fun g _ ↦ HasCBIIntegrableJumps params g ∧
        Continuous g ∧ Continuous (cbiGenerator params g) ∧
        (∃ C : ℝ, ∀ y ≥ 0, |g y| ≤ C ∧ |cbiGenerator params g y| ≤ C) ∧
        (∀ ⦃x : ℝ⦄, 0 ≤ x → Martingale (dynkinProcess (cbiGenerator params) R g) ℱ (P x)))
      ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨lam, hlam, rfl⟩
      have hlam_pos : 0 < lam := hlam
      have hLf_eq : cbiGenerator params (expNegTest lam) = fun y ↦
          -(params.branchingMechanism lam * y + params.immigrationMechanism lam) *
            expNegTest lam y := funext (cbiGenerator_expNegTest params lam)
      have hLf_cont : Continuous (cbiGenerator params (expNegTest lam)) := by
        rw [hLf_eq, expNegTest_def]
        fun_prop
      let K_lam : ℝ := 1 + |params.branchingMechanism lam| * (2 / lam) +
        |params.immigrationMechanism lam|
      refine ⟨hasCBIIntegrableJumps_expNegTest params hlam_pos.le,
        (contDiff_expNegTest lam (n := 2)).continuous, hLf_cont, ⟨K_lam, fun y hy ↦ ?_⟩,
        fun x hx ↦ hexp hx hlam_pos⟩
      have hexp1 : expNegTest lam y ≤ 1 := by
        rw [expNegTest_apply]
        exact Real.exp_le_one_iff.mpr (by nlinarith)
      have hy_exp : y * expNegTest lam y ≤ 2 / lam := by
        rw [expNegTest_apply]
        have h1 : lam * y ≤ Real.exp (lam * y) := by
          linarith [Real.add_one_le_exp (lam * y)]
        have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-lam * y)).le
        rw [mul_assoc, ← Real.exp_add, show lam * y + -lam * y = 0 by ring, Real.exp_zero] at hm
        have hdiv : y * Real.exp (-lam * y) ≤ 1 / lam := (le_div_iff₀' hlam_pos).mpr hm
        have h12 : 1 / lam ≤ 2 / lam := div_le_div_of_nonneg_right one_le_two hlam_pos.le
        exact hdiv.trans h12
      have hexp_pos : 0 < expNegTest lam y := by
        rw [expNegTest_apply]
        exact Real.exp_pos _
      refine ⟨?_, ?_⟩
      · rw [abs_of_pos hexp_pos]
        dsimp only [K_lam]
        linarith [hexp1, mul_nonneg (abs_nonneg (params.branchingMechanism lam))
          (div_nonneg zero_le_two hlam_pos.le), abs_nonneg (params.immigrationMechanism lam)]
      · rw [cbiGenerator_expNegTest, abs_mul, abs_neg, abs_of_pos hexp_pos]
        have hsum_le : |params.branchingMechanism lam * y + params.immigrationMechanism lam| ≤
            |params.branchingMechanism lam| * y + |params.immigrationMechanism lam| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
          rw [abs_mul, abs_of_nonneg hy]
        calc |params.branchingMechanism lam * y + params.immigrationMechanism lam| *
              expNegTest lam y
            ≤ (|params.branchingMechanism lam| * y + |params.immigrationMechanism lam|) *
                expNegTest lam y :=
              mul_le_mul_of_nonneg_right hsum_le hexp_pos.le
          _ = |params.branchingMechanism lam| * (y * expNegTest lam y) +
                |params.immigrationMechanism lam| * expNegTest lam y := by ring
          _ ≤ |params.branchingMechanism lam| * (2 / lam) +
                |params.immigrationMechanism lam| * 1 := add_le_add
              (mul_le_mul_of_nonneg_left hy_exp (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hexp1 (abs_nonneg _))
          _ ≤ K_lam := by
              dsimp only [K_lam]
              linarith
    · have hL0 : cbiGenerator params 0 = 0 := funext (cbiGenerator_zero_fn params)
      have hL0_cont : Continuous (cbiGenerator params 0) := by
        rw [hL0]
        exact continuous_const
      refine ⟨hasCBIIntegrableJumps_zero params, continuous_const,
        hL0_cont, ⟨0, fun _ _ ↦ by simp [hL0]⟩, fun x _ ↦ ?_⟩
      have hd0 : dynkinProcess (cbiGenerator params) R 0 = 0 := by
        ext t ω
        simp [dynkinProcess_apply, hL0]
      rw [hd0]
      exact MeasureTheory.martingale_zero (E := ℝ) ℱ (P x)
    · rintro g₁ g₂ _ _ ⟨hj₁, hc₁, hLc₁, ⟨C₁, hC₁⟩, hm₁⟩ ⟨hj₂, hc₂, hLc₂, ⟨C₂, hC₂⟩, hm₂⟩
      have hL_add : cbiGenerator params (g₁ + g₂) =
          cbiGenerator params g₁ + cbiGenerator params g₂ :=
        funext (cbiGenerator_add_fn hj₁ hj₂)
      refine ⟨hasCBIIntegrableJumps_add hj₁ hj₂, hc₁.add hc₂,
        hL_add ▸ hLc₁.add hLc₂, ⟨C₁ + C₂, fun y hy ↦ ⟨?_, ?_⟩⟩, fun x hx ↦ ?_⟩
      · exact (abs_add_le _ _).trans (add_le_add (hC₁ y hy).1 (hC₂ y hy).1)
      · rw [hL_add, Pi.add_apply]
        exact (abs_add_le _ _).trans (add_le_add (hC₁ y hy).2 (hC₂ y hy).2)
      · have hd_add : dynkinProcess (cbiGenerator params) R (g₁ + g₂) =
            dynkinProcess (cbiGenerator params) R g₁ +
              dynkinProcess (cbiGenerator params) R g₂ := by
          ext t ω
          have hi₁ := intervalIntegrable_comp_cadlag hLc₁ (hmarkov.isCadlag ω) 0 (t : ℝ)
          have hi₂ := intervalIntegrable_comp_cadlag hLc₂ (hmarkov.isCadlag ω) 0 (t : ℝ)
          simp only [dynkinProcess_apply, hL_add, Pi.add_apply]
          rw [intervalIntegral.integral_add hi₁ hi₂]
          ring
        rw [hd_add]
        exact (hm₁ hx).add (hm₂ hx)
    · rintro c g _ ⟨hj, hc, hLc, ⟨C, hC⟩, hm⟩
      have hL_smul : cbiGenerator params (c • g) = c • cbiGenerator params g :=
        funext (cbiGenerator_smul_fn c hj)
      refine ⟨hasCBIIntegrableJumps_smul c hj, hc.const_smul c,
        hL_smul ▸ hLc.const_smul c, ⟨|c| * C, fun y hy ↦ ⟨?_, ?_⟩⟩, fun x hx ↦ ?_⟩
      · rw [Pi.smul_apply, smul_eq_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hC y hy).1 (abs_nonneg c)
      · rw [hL_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hC y hy).2 (abs_nonneg c)
      · have hd_smul : dynkinProcess (cbiGenerator params) R (c • g) =
            c • dynkinProcess (cbiGenerator params) R g := by
          ext t ω
          simp only [dynkinProcess_apply, hL_smul, Pi.smul_apply, smul_eq_mul,
            intervalIntegral.integral_const_mul]
          ring
        rw [hd_smul]
        exact (hm hx).smul c
  intro x hx f hf
  let _ : IsProbabilityMeasure (P x) := hmarkov.isProbabilityMeasure hx
  rcases hf with hf_hull | hf_c2
  · obtain ⟨_, _, hLf_cont, _, hmart⟩ := hhull f hf_hull
    refine ⟨fun t ↦ ae_of_all _ fun ω ↦
      intervalIntegrable_comp_cadlag hLf_cont (hmarkov.isCadlag ω) 0 (t : ℝ), hmart hx⟩
  · have hfc2b : IsContDiffTwoBounded f := isContDiffTwoBounded_of_mem_atsCompactC2 hf_c2
    have hLf_cont : Continuous (cbiGenerator params f) :=
      continuous_cbiGenerator_of_c2b params hfc2b
    refine ⟨fun t ↦ ae_of_all _ fun ω ↦
      intervalIntegrable_comp_cadlag hLf_cont (hmarkov.isCadlag ω) 0 (t : ℝ), ?_⟩
    set M := dynkinProcess (cbiGenerator params) R f
    have hadp_M : StronglyAdapted ℱ M :=
      stronglyAdapted_dynkinProcess_of_continuous hmarkov.stronglyAdapted hmarkov.isCadlag
        hfc2b.continuous hLf_cont
    obtain ⟨C₀, h₀⟩ := hfc2b.2.1
    have hj_f : HasCBIIntegrableJumps params f :=
      ⟨hfc2b.1, params.integrableOn_imm_diff_of_c2b hfc2b,
        params.integrableOn_branch_diff_of_c2b hfc2b⟩
    have hex_approx : ∀ {η : ℝ}, 0 < η → ∃ fn ∈ atsExpHull,
        (∀ y ≥ 0, |fn y - f y| ≤ η) ∧
        (∀ y ≥ 0, |cbiGenerator params fn y - cbiGenerator params f y| ≤
          cbiGenDecayConst params * η) := fun {η} hη ↦ by
      obtain ⟨fn, hfn_mem, hb0, hb1, hb2⟩ := exists_atsExpHull_approx_of_atsCompactC2 hf_c2 hη
      have hj_fn := (hhull fn hfn_mem).1
      have hsub_eq : fn + (-1 : ℝ) • f = fn - f := by
        ext y
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
        ring
      have hj_sub : HasCBIIntegrableJumps params (fn - f) := by
        rw [← hsub_eq]
        exact hasCBIIntegrableJumps_add hj_fn (hasCBIIntegrableJumps_smul (-1) hj_f)
      have hdf_fn : Differentiable ℝ fn := (hj_fn.1.of_le one_le_two).differentiable one_ne_zero
      have hdf_f : Differentiable ℝ f := (hj_f.1.of_le one_le_two).differentiable one_ne_zero
      have hdf1_fn : ContDiff ℝ 1 (deriv fn) :=
        (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) fn from hj_fn.1)).2.2
      have hdf1_f : ContDiff ℝ 1 (deriv f) :=
        (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hj_f.1)).2.2
      have hd1_sub : deriv (fn - f) = deriv fn - deriv f :=
        funext fun z ↦ deriv_sub (hdf_fn z) (hdf_f z)
      have hd2_sub : deriv (deriv (fn - f)) = deriv (deriv fn) - deriv (deriv f) := by
        rw [hd1_sub]
        exact funext fun z ↦ deriv_sub (hdf1_fn.differentiable one_ne_zero z)
          (hdf1_f.differentiable one_ne_zero z)
      have hK_bd := cbiGenerator_bound_of_exp_decay params hj_sub hη.le
        hb0 (fun y hy ↦ (hd1_sub ▸ hb1 y hy)) (fun y hy ↦ (hd2_sub ▸ hb2 y hy))
      refine ⟨fn, hfn_mem, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · exact (hb0 y hy).trans
          (mul_le_of_le_one_right hη.le (Real.exp_le_one_iff.mpr (by linarith)))
      · have hL_sub : cbiGenerator params (fn - f) y =
            cbiGenerator params fn y - cbiGenerator params f y := by
          rw [← hsub_eq, cbiGenerator_add_fn hj_fn (hasCBIIntegrableJumps_smul (-1) hj_f),
            cbiGenerator_smul_fn (-1) hj_f]
          ring
        rw [← hL_sub]
        exact hK_bd y hy
    obtain ⟨f0, hf0_mem, _, hK0_bd⟩ := hex_approx zero_lt_one
    obtain ⟨_, _, _, ⟨Cf0, hCf0⟩, _⟩ := hhull f0 hf0_mem
    have hLf_bdd_nn : ∀ y ≥ 0, |cbiGenerator params f y| ≤ Cf0 + cbiGenDecayConst params :=
      fun y hy ↦ by
        have h1 := (hCf0 y hy).2
        have h2 := hK0_bd y hy
        rw [mul_one] at h2
        linarith [abs_sub_abs_le_abs_sub (cbiGenerator params f y) (cbiGenerator params f0 y),
          abs_sub_comm (cbiGenerator params f0 y) (cbiGenerator params f y)]
    have hM_int : ∀ u : ℝ≥0, Integrable (M u) (P x) := fun u ↦ by
      refine Integrable.of_bound ((hadp_M u).mono (ℱ.le u)).aestronglyMeasurable
        (2 * C₀ + (u : ℝ) * (Cf0 + cbiGenDecayConst params)) ?_
      filter_upwards [hmarkov.ae_nonneg hx] with ω hω
      dsimp only [M, dynkinProcess_apply]
      rw [Real.norm_eq_abs]
      have hI_bd : |∫ s in (0 : ℝ)..(u : ℝ), cbiGenerator params f (R s.toNNReal ω)| ≤
          (u : ℝ) * (Cf0 + cbiGenDecayConst params) := by
        refine (intervalIntegral.abs_integral_le_integral_abs u.coe_nonneg).trans ?_
        calc ∫ s in (0 : ℝ)..(u : ℝ), |cbiGenerator params f (R s.toNNReal ω)|
            ≤ ∫ _ in (0 : ℝ)..(u : ℝ), (Cf0 + cbiGenDecayConst params) :=
              intervalIntegral.integral_mono_on u.coe_nonneg
                ((intervalIntegrable_comp_cadlag hLf_cont (hmarkov.isCadlag ω) 0 (u : ℝ)).abs)
                (continuous_const.intervalIntegrable 0 (u : ℝ))
                (fun s _ ↦ hLf_bdd_nn _ (hω s.toNNReal))
          _ = (u : ℝ) * (Cf0 + cbiGenDecayConst params) := by
              rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have ht1 := norm_sub_le (f (R u ω) - f (R 0 ω))
        (∫ s in (0 : ℝ)..(u : ℝ), cbiGenerator params f (R s.toNNReal ω))
      have ht2 := norm_sub_le (f (R u ω)) (f (R 0 ω))
      simp only [Real.norm_eq_abs] at ht1 ht2
      linarith [h₀ (R u ω), h₀ (R 0 ω)]
    refine ⟨hadp_M, fun {s t} hst ↦ ?_⟩
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' (ℱ.le s)
      (fun _ _ _ ↦ integrable_condExp.integrableOn)
      (fun _ _ _ ↦ (hM_int s).integrableOn)
      (fun A hA _ ↦ ?_)
      stronglyMeasurable_condExp.aestronglyMeasurable
      (hadp_M s).aestronglyMeasurable
    rw [setIntegral_condExp (ℱ.le s) (hM_int t) hA]
    apply eq_of_forall_dist_le
    intro δ hδ
    let D : ℝ := 2 * (2 + (t : ℝ) * cbiGenDecayConst params) + 1
    have hD_pos : 0 < D := by
      dsimp only [D]
      positivity [t.coe_nonneg, cbiGenDecayConst_nonneg params]
    let η : ℝ := δ / D
    have hη_pos : 0 < η := div_pos hδ hD_pos
    obtain ⟨fn, hfn_mem, hfn0, hfnL⟩ := hex_approx hη_pos
    obtain ⟨_, _, hLfn_cont, _, hfn_mart⟩ := hhull fn hfn_mem
    let Mn := dynkinProcess (cbiGenerator params) R fn
    have hMn_eq := (hfn_mart hx).setIntegral_eq hst hA
    have hdiff_bd : ∀ u : ℝ≥0, u ≤ t →
        |∫ ω in A, M u ω ∂(P x) - ∫ ω in A, Mn u ω ∂(P x)| ≤ δ / 2 := fun u hut ↦ by
      rw [← integral_sub (hM_int u).integrableOn ((hfn_mart hx).integrable u).integrableOn,
        ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (integrable_const (δ / 2)) ?_).trans ?_
      · filter_upwards [ae_restrict_of_ae (hmarkov.ae_nonneg hx)] with ω hω
        dsimp only [M, Mn, dynkinProcess_apply]
        rw [Real.norm_eq_abs]
        have hi_f := intervalIntegrable_comp_cadlag hLf_cont (hmarkov.isCadlag ω) 0 (u : ℝ)
        have hi_fn := intervalIntegrable_comp_cadlag hLfn_cont (hmarkov.isCadlag ω) 0 (u : ℝ)
        have hrew : (f (R u ω) - f (R 0 ω) -
              ∫ r in (0 : ℝ)..(u : ℝ), cbiGenerator params f (R r.toNNReal ω)) -
            (fn (R u ω) - fn (R 0 ω) -
              ∫ r in (0 : ℝ)..(u : ℝ), cbiGenerator params fn (R r.toNNReal ω)) =
            (f (R u ω) - fn (R u ω)) - (f (R 0 ω) - fn (R 0 ω)) +
              ∫ r in (0 : ℝ)..(u : ℝ), (cbiGenerator params fn (R r.toNNReal ω) -
                cbiGenerator params f (R r.toNNReal ω)) := by
          rw [intervalIntegral.integral_sub hi_fn hi_f]
          ring
        rw [hrew]
        have hI_le : |∫ r in (0 : ℝ)..(u : ℝ), (cbiGenerator params fn (R r.toNNReal ω) -
              cbiGenerator params f (R r.toNNReal ω))| ≤
            (t : ℝ) * (cbiGenDecayConst params * η) := by
          refine (intervalIntegral.abs_integral_le_integral_abs u.coe_nonneg).trans ?_
          calc ∫ r in (0 : ℝ)..(u : ℝ), |cbiGenerator params fn (R r.toNNReal ω) -
                cbiGenerator params f (R r.toNNReal ω)|
              ≤ ∫ _ in (0 : ℝ)..(u : ℝ), (cbiGenDecayConst params * η) :=
                intervalIntegral.integral_mono_on u.coe_nonneg
                  ((hi_fn.sub hi_f).abs) (continuous_const.intervalIntegrable 0 (u : ℝ))
                  (fun r _ ↦ hfnL _ (hω r.toNNReal))
            _ = (u : ℝ) * (cbiGenDecayConst params * η) := by
                rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
            _ ≤ (t : ℝ) * (cbiGenDecayConst params * η) :=
                mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hut)
                  (mul_nonneg (cbiGenDecayConst_nonneg params) hη_pos.le)
        have h1 : |f (R u ω) - fn (R u ω)| ≤ η := by
          rw [abs_sub_comm]
          exact hfn0 _ (hω u)
        have h2 : |f (R 0 ω) - fn (R 0 ω)| ≤ η := by
          rw [abs_sub_comm]
          exact hfn0 _ (hω 0)
        have hsum_η : (2 + (t : ℝ) * cbiGenDecayConst params) * η ≤ δ / 2 := by
          dsimp only [η]
          rw [mul_div_assoc', div_le_div_iff₀ hD_pos zero_lt_two]
          dsimp only [D]
          linarith
        have htri_sub := norm_sub_le (f (R u ω) - fn (R u ω)) (f (R 0 ω) - fn (R 0 ω))
        simp only [Real.norm_eq_abs] at htri_sub
        linarith [abs_add_le ((f (R u ω) - fn (R u ω)) - (f (R 0 ω) - fn (R 0 ω)))
          (∫ r in (0 : ℝ)..(u : ℝ), (cbiGenerator params fn (R r.toNNReal ω) -
            cbiGenerator params f (R r.toNNReal ω)))]
      · rw [setIntegral_const, smul_eq_mul]
        have hp_le : (P x).real A ≤ 1 := by
          calc (P x).real A ≤ (P x).real univ := measureReal_mono (subset_univ A)
            _ = 1 := probReal_univ
        nlinarith [measureReal_nonneg (μ := P x) (s := A)]
    have hbt := hdiff_bd t le_rfl
    have hbs := hdiff_bd s hst
    rw [Real.dist_eq]
    change |∫ ω in A, M t ω ∂(P x) - ∫ ω in A, M s ω ∂(P x)| ≤ δ
    change ∫ ω in A, Mn s ω ∂(P x) = ∫ ω in A, Mn t ω ∂(P x) at hMn_eq
    rw [hMn_eq] at hbs
    have htri := abs_sub_le (∫ ω in A, M t ω ∂(P x)) (∫ ω in A, Mn t ω ∂(P x))
      (∫ ω in A, M s ω ∂(P x))
    rw [abs_sub_comm (∫ ω in A, Mn t ω ∂(P x)) (∫ ω in A, M s ω ∂(P x))] at htri
    linarith

lemma uniformGrid_Ico_props {T : ℝ} (hT : 0 < T) :
    let δ (n : ℕ) : ℝ := T / ((n : ℝ) + 1)
    let k_fn (n : ℕ) (r : ℝ) : ℕ := min n ⌊r / δ n⌋₊
    let p_fn (n : ℕ) (k : ℕ) : ℝ := (k : ℝ) * δ n
    (∀ n : ℕ, ∀ k ≤ n, p_fn n k ≤ p_fn n (k + 1) ∧ p_fn n (k + 1) ≤ T) ∧
    (∀ (n : ℕ) (g : ℕ → ℝ → ℝ),
      (∀ k ∈ Finset.range (n + 1), IntervalIntegrable (g k) volume (p_fn n k) (p_fn n (k + 1))) →
      ∑ k ∈ Finset.range (n + 1), ∫ r in (p_fn n k)..(p_fn n (k + 1)), g k r =
        ∫ r in Ico 0 T, g (k_fn n r) r) ∧
    (∀ r ∈ Ico 0 T,
      Tendsto (fun n ↦ p_fn n (k_fn n r)) atTop (𝓝 r) ∧
      Tendsto (fun n ↦ p_fn n (k_fn n r + 1)) atTop (𝓝 r) ∧
      Tendsto (fun n ↦ (p_fn n (k_fn n r + 1)).toNNReal) atTop (𝓝[≥] r.toNNReal)) := by
  intro δ k_fn p_fn
  have hδ_pos (n : ℕ) : 0 < δ n := div_pos hT (by positivity)
  have hmul (n : ℕ) : ((n + 1 : ℕ) : ℝ) * δ n = T := by
    dsimp only [δ]
    push_cast
    field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
  have hk_le (n : ℕ) {r : ℝ} (hr : r ∈ Ico 0 T) : ⌊r / δ n⌋₊ ≤ n := by
    rw [← Nat.lt_succ_iff, Nat.floor_lt (div_nonneg hr.1 (hδ_pos n).le),
      div_lt_iff₀ (hδ_pos n), hmul n]
    exact hr.2
  have hp_props : ∀ n : ℕ, ∀ k ≤ n, p_fn n k ≤ p_fn n (k + 1) ∧ p_fn n (k + 1) ≤ T :=
    fun n k hk ↦ by
      refine ⟨?_, ?_⟩
      · dsimp only [p_fn]
        push_cast
        linarith [hδ_pos n]
      · dsimp only [p_fn]
        calc ((k + 1 : ℕ) : ℝ) * δ n
            ≤ ((n + 1 : ℕ) : ℝ) * δ n :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_succ hk)) (hδ_pos n).le
          _ = T := hmul n
  refine ⟨hp_props, fun n g hg_int ↦ ?_, fun r hr ↦ ?_⟩
  · have hIco_eq : Ico 0 T = ⋃ k ∈ Finset.range (n + 1), Ico (p_fn n k) (p_fn n (k + 1)) := by
      ext r
      simp only [mem_Ico, Finset.mem_range, mem_iUnion, exists_prop]
      refine ⟨fun hr ↦ ⟨_, Nat.lt_succ_of_le (hk_le n hr), ?_, ?_⟩, fun ⟨k, hk, h1, h2⟩ ↦ ?_⟩
      · have hfl := Nat.floor_le (div_nonneg hr.1 (hδ_pos n).le)
        dsimp only [p_fn]
        linarith [(le_div_iff₀ (hδ_pos n)).mp hfl]
      · have hfl := Nat.lt_floor_add_one (r / δ n)
        dsimp only [p_fn]
        push_cast
        linarith [(div_lt_iff₀ (hδ_pos n)).mp hfl]
      · have hp0 : 0 ≤ p_fn n k := mul_nonneg k.cast_nonneg (hδ_pos n).le
        exact ⟨hp0.trans h1, h2.trans_le (hp_props n k (Nat.lt_succ_iff.mp hk)).2⟩
    have hdisj : PairwiseDisjoint (Finset.range (n + 1) : Set ℕ)
        fun k ↦ Ico (p_fn n k) (p_fn n (k + 1)) := fun i _ j _ hij ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · refine disjoint_left.mpr fun r h1 h2 ↦ ?_
        have hle : p_fn n (i + 1) ≤ p_fn n j :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt) (hδ_pos n).le
        linarith [h1.2, h2.1]
      · refine disjoint_left.mpr fun r h1 h2 ↦ ?_
        have hle : p_fn n (j + 1) ≤ p_fn n i :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hgt) (hδ_pos n).le
        linarith [h1.1, h2.2]
    have hconst : ∀ k ∈ Finset.range (n + 1),
        EqOn (fun r ↦ g (k_fn n r) r) (g k) (Ico (p_fn n k) (p_fn n (k + 1))) :=
      fun k hk r hr ↦ by
        have h1 : (k : ℝ) ≤ r / δ n := (le_div_iff₀ (hδ_pos n)).mpr hr.1
        have h2 : r / δ n < (k : ℝ) + 1 := (div_lt_iff₀ (hδ_pos n)).mpr (by
          dsimp only [p_fn] at hr
          push_cast at hr
          exact hr.2)
        dsimp only [k_fn]
        rw [(Nat.floor_eq_iff (k.cast_nonneg.trans h1)).mpr ⟨h1, by exact_mod_cast h2⟩,
          min_eq_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    have hg_Ico : ∀ k ∈ Finset.range (n + 1),
        IntegrableOn (fun r ↦ g (k_fn n r) r) (Ico (p_fn n k) (p_fn n (k + 1))) volume :=
      fun k hk ↦ by
        have hstep := (hp_props n k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).1
        have hi_ioc := (intervalIntegrable_iff_integrableOn_Ioc_of_le hstep).mp (hg_int k hk)
        have hi_ico : IntegrableOn (g k) (Ico (p_fn n k) (p_fn n (k + 1))) volume :=
          (integrableOn_congr_set_ae Ico_ae_eq_Ioc).mpr hi_ioc
        exact hi_ico.congr_fun (hconst k hk).symm measurableSet_Ico
    rw [hIco_eq, integral_biUnion_finset (Finset.range (n + 1))
      (fun _ _ ↦ measurableSet_Ico) hdisj hg_Ico]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hstep := (hp_props n k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).1
    rw [intervalIntegral.integral_of_le hstep, ← MeasureTheory.integral_Ico_eq_integral_Ioc,
      setIntegral_congr_fun measurableSet_Ico (hconst k hk)]
  · have hδ_tend : Tendsto δ atTop (𝓝 0) := by
      have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul T
      rw [mul_zero] at h0
      exact h0.congr fun n ↦ by
        dsimp only [δ]
        ring
    have hp_bounds : ∀ n : ℕ, p_fn n (k_fn n r) ≤ r ∧ r < p_fn n (k_fn n r + 1) ∧
        p_fn n (k_fn n r + 1) - p_fn n (k_fn n r) = δ n := fun n ↦ by
      dsimp only [p_fn, k_fn]
      rw [min_eq_right (hk_le n hr)]
      have h1 := (le_div_iff₀ (hδ_pos n)).mp (Nat.floor_le (div_nonneg hr.1 (hδ_pos n).le))
      have h2 := (div_lt_iff₀ (hδ_pos n)).mp (by
        have hfl := Nat.lt_floor_add_one (r / δ n)
        exact_mod_cast hfl)
      push_cast at h2 ⊢
      exact ⟨h1, h2, by ring⟩
    have hp_tend : Tendsto (fun n ↦ p_fn n (k_fn n r)) atTop (𝓝 r) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hδ_tend) ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have hb := hp_bounds n
      have hδn : δ n < ε := by
        have hd := hN n hn
        rwa [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos n)] at hd
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hb.1, hb.2.1, hb.2.2], by linarith [hb.1, hδ_pos n]⟩
    have hq_tend : Tendsto (fun n ↦ p_fn n (k_fn n r + 1)) atTop (𝓝 r) := by
      have hadd := hp_tend.add hδ_tend
      rw [add_zero] at hadd
      exact hadd.congr fun n ↦ by linarith [(hp_bounds n).2.2]
    refine ⟨hp_tend, hq_tend, tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_real_toNNReal.continuousAt.tendsto.comp hq_tend)
      (Eventually.of_forall fun n ↦ Real.toNNReal_mono (hp_bounds n).2.1.le)⟩

end ProbabilityTheory
