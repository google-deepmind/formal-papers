module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback.Quasiconformal
public import TauCeti.Analysis.Complex.Wirtinger.Beurling.Basic
public import TauCeti.Analysis.Complex.Pompeiu.Basic

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Complex.Pompeiu.Pointwise
import TauCeti.Analysis.Complex.Wirtinger.Beurling.Cauchy
import TauCeti.Analysis.Sobolev.Morrey.Basic
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Regularity of the Planar Cauchy Transform on Supercritical `L^p` Data (`p > 2`)

This module establishes the global analytic regularity of the Cauchy transform
`TauCeti.cauchyTransform h` for compactly supported `h ∈ L^p(ℂ)` with `p > 2`:

- Global sup-norm bound `Complex.exists_global_cauchyTransform_bound` depending only on `(R, p)`.
- Smooth approximation `Complex.exists_smooth_approx_cauchyTransform`: shrinking mollifications
  approximate `T h` uniformly on `ℂ` and approximate `cauchyDeriv hp2 hh` in `L^p(ℂ)`.
- Continuity `Complex.continuous_cauchyTransform_of_memLp` and Morrey–Hölder bounds
  `Complex.eNorm_sub_sub_linear_cauchyTransform_le`, `Complex.eNorm_sub_cauchyTransform_le`.
- Almost everywhere Fréchet differentiability `Complex.ae_hasFDerivAt_cauchyTransform_of_memLp`
  via `L^p`-Lebesgue points and Morrey's inequality on shrinking balls.
- Absolute continuity on lines `Complex.isACLOn_cauchyTransform_of_memLp`.
- Holomorphy off `tsupport h` (`Complex.differentiableOn_cauchyTransform_compl_tsupport`).
-/

@[expose] public section

namespace Complex

open Set Metric Filter MeasureTheory TopologicalSpace
open scoped ComplexConjugate Topology ContDiff ENNReal NNReal Convolution

/-- Helper: `1 < (p : ℝ≥0∞)` whenever `2 < (p : ℝ≥0)`. -/
lemma one_lt_coe_of_two_lt {p : ℝ≥0} (hp2 : 2 < p) : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by
  exact_mod_cast lt_trans (one_lt_two : (1 : ℝ≥0) < 2) hp2

/-- Helper: `1 ≤ (p : ℝ≥0∞)` whenever `2 < (p : ℝ≥0)`. -/
lemma one_le_coe_of_two_lt {p : ℝ≥0} (hp2 : 2 < p) : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) :=
  (one_lt_coe_of_two_lt hp2).le

/-- Helper: the conjugate exponent of `(p : ℝ≥0∞)` is strictly less than `2` when `2 < p`. -/
lemma conjExponent_lt_two_of_two_lt {p : ℝ≥0} (hp2 : 2 < p) :
    (p : ℝ≥0∞).conjExponent < 2 := by
  have hp1 : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := one_le_coe_of_two_lt hp2
  have : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨hp1⟩
  have hsum : (p : ℝ≥0∞)⁻¹ + (p : ℝ≥0∞).conjExponent⁻¹ = 1 :=
    ENNReal.HolderConjugate.inv_add_inv_eq_one (p : ℝ≥0∞) (p : ℝ≥0∞).conjExponent
  have hpinv : (p : ℝ≥0∞)⁻¹ < (2 : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_lt_inv.mpr (by exact_mod_cast hp2)
  have h2sum : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
    rw [← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have hqinv : (2 : ℝ≥0∞)⁻¹ < (p : ℝ≥0∞).conjExponent⁻¹ := by
    by_contra hle
    push Not at hle
    have hq_top : (p : ℝ≥0∞).conjExponent⁻¹ ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) hle
    have hlt : (p : ℝ≥0∞)⁻¹ + (p : ℝ≥0∞).conjExponent⁻¹ < (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ :=
      ENNReal.add_lt_add_of_lt_of_le hq_top hpinv hle
    rw [hsum, h2sum] at hlt
    exact lt_irrefl _ hlt
  exact ENNReal.inv_lt_inv.mp hqinv

/-- Real-linear reconstruction of any `A : ℂ →L[ℝ] ℂ` from its Wirtinger components. -/
lemma clm_eq_wirtinger_add_conjWirtinger (A : ℂ →L[ℝ] ℂ) (v : ℂ) :
    A v = (2 : ℂ)⁻¹ * (A 1 - I * A I) * v + (2 : ℂ)⁻¹ * (A 1 + I * A I) * conj v := by
  have hv : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • I := by
    apply Complex.ext <;> simp
  have hAv : A v = (v.re : ℂ) * A 1 + (v.im : ℂ) * A I := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have hre : (2 : ℂ)⁻¹ * (v + conj v) = (v.re : ℂ) := by
    rw [Complex.add_conj]; push_cast; ring
  have him : (2 : ℂ)⁻¹ * I * (conj v - v) = (v.im : ℂ) := by
    have hsub : conj v - v = -(v - conj v) := by ring
    rw [hsub, Complex.sub_conj]
    push_cast
    calc (2 : ℂ)⁻¹ * I * -(2 * (v.im : ℂ) * I) = -(I ^ 2) * (v.im : ℂ) := by ring
      _ = (v.im : ℂ) := by rw [Complex.I_sq]; ring
  rw [hAv]
  calc (v.re : ℂ) * A 1 + (v.im : ℂ) * A I
      = (2 : ℂ)⁻¹ * (v + conj v) * A 1 + (2 : ℂ)⁻¹ * I * (conj v - v) * A I := by rw [hre, him]
    _ = (2 : ℂ)⁻¹ * (A 1 - I * A I) * v + (2 : ℂ)⁻¹ * (A 1 + I * A I) * conj v := by ring

/-- The candidate a.e. Fréchet derivative of `cauchyTransform h`:
`D_h(z)(v) = (B_p h)(z) * v + h(z) * conj v`. -/
noncomputable def cauchyDeriv {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p)
    {h : ℂ → ℂ} (hh : MemLp h (p : ℝ≥0∞) volume) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
    (hh.toLp h) : ℂ → ℂ) z • (1 : ℂ →L[ℝ] ℂ) +
    h z • Complex.conjCLE.toContinuousLinearMap

lemma cauchyDeriv_apply {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p)
    {h : ℂ → ℂ} (hh : MemLp h (p : ℝ≥0∞) volume) (z v : ℂ) :
    cauchyDeriv hp2 hh z v =
      (TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
        (hh.toLp h) : ℂ → ℂ) z * v + h z * conj v := by
  simp [cauchyDeriv, smul_eq_mul]

lemma norm_cauchyDeriv_le {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p)
    {h : ℂ → ℂ} (hh : MemLp h (p : ℝ≥0∞) volume) (z : ℂ) :
    ‖cauchyDeriv hp2 hh z‖ ≤
      ‖(TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
        (hh.toLp h) : ℂ → ℂ) z‖ + ‖h z‖ := by
  let b : ℂ := (TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) (one_lt_coe_of_two_lt hp2)
    ENNReal.coe_ne_top (hh.toLp h) : ℂ → ℂ) z
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [cauchyDeriv_apply]
  calc ‖b * v + h z * conj v‖
      ≤ ‖b * v‖ + ‖h z * conj v‖ := norm_add_le _ _
    _ = ‖b‖ * ‖v‖ + ‖h z‖ * ‖v‖ := by rw [norm_mul, norm_mul, Complex.norm_conj]
    _ = (‖b‖ + ‖h z‖) * ‖v‖ := by ring

theorem memLp_cauchyDeriv {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p)
    {h : ℂ → ℂ} (hh : MemLp h (p : ℝ≥0∞) volume) :
    MemLp (cauchyDeriv hp2 hh) (p : ℝ≥0∞) volume := by
  let B := TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
    (hh.toLp h)
  have h1 : MemLp (fun z ↦ B z • (1 : ℂ →L[ℝ] ℂ)) (p : ℝ≥0∞) volume := by
    have hm : AEStronglyMeasurable (fun z ↦ B z • (1 : ℂ →L[ℝ] ℂ)) volume :=
      (Lp.aestronglyMeasurable B).smul aestronglyMeasurable_const
    refine (Lp.memLp B).of_le hm (Eventually.of_forall fun z ↦ ?_)
    rw [norm_smul]
    have h1n : ‖(1 : ℂ →L[ℝ] ℂ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
    exact mul_le_of_le_one_right (norm_nonneg _) h1n
  have h2 : MemLp (fun z ↦ h z • Complex.conjCLE.toContinuousLinearMap) (p : ℝ≥0∞) volume := by
    have hm : AEStronglyMeasurable
        (fun z ↦ h z • Complex.conjCLE.toContinuousLinearMap) volume :=
      hh.aestronglyMeasurable.smul aestronglyMeasurable_const
    refine hh.of_le hm (Eventually.of_forall fun z ↦ ?_)
    rw [norm_smul]
    have hc : ‖Complex.conjCLE.toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
    exact mul_le_of_le_one_right (norm_nonneg _) hc
  exact h1.add h2

/-- Global `L^p` bound on `cauchyDeriv hp2 hh` in terms of `eLpNorm h p`. -/
theorem eLpNorm_cauchyDeriv_le {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p)
    {h : ℂ → ℂ} (hh : MemLp h (p : ℝ≥0∞) volume) :
    eLpNorm (cauchyDeriv hp2 hh) (p : ℝ≥0∞) volume ≤
      (ENNReal.ofReal ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) (one_lt_coe_of_two_lt hp2)
        ENNReal.coe_ne_top‖ + 1) * eLpNorm h (p : ℝ≥0∞) volume := by
  let Bop := TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
  let B := Bop (hh.toLp h)
  have hmeas := (memLp_cauchyDeriv hp2 hh).aestronglyMeasurable
  have hB_le : eLpNorm B (p : ℝ≥0∞) volume ≤
      ENNReal.ofReal ‖Bop‖ * eLpNorm h (p : ℝ≥0∞) volume := by
    rw [← Lp.eNorm_def, ← eLpNorm_congr_ae hh.coeFn_toLp, ← Lp.eNorm_def]
    simpa only [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)] using
      ENNReal.ofReal_le_ofReal (Bop.le_opNorm (hh.toLp h))
  calc eLpNorm (cauchyDeriv hp2 hh) (p : ℝ≥0∞) volume
      ≤ eLpNorm (fun z ↦ ‖B z‖ + ‖h z‖) (p : ℝ≥0∞) volume :=
        eLpNorm_mono_real hmeas (norm_cauchyDeriv_le hp2 hh)
    _ ≤ eLpNorm (fun z ↦ ‖B z‖) (p : ℝ≥0∞) volume +
        eLpNorm (fun z ↦ ‖h z‖) (p : ℝ≥0∞) volume :=
        eLpNorm_add_le (one_le_coe_of_two_lt hp2)
    _ = eLpNorm B (p : ℝ≥0∞) volume + eLpNorm h (p : ℝ≥0∞) volume := by
        rw [eLpNorm_norm _ (Lp.aestronglyMeasurable B), eLpNorm_norm _ hh.aestronglyMeasurable]
    _ ≤ ENNReal.ofReal ‖Bop‖ * eLpNorm h (p : ℝ≥0∞) volume + eLpNorm h (p : ℝ≥0∞) volume :=
        add_le_add_left hB_le _
    _ = (ENNReal.ofReal ‖Bop‖ + 1) * eLpNorm h (p : ℝ≥0∞) volume := by
        rw [add_mul, one_mul]

/-- Compactly supported `L^p` functions (`p > 2`) are integrable on `ℂ`. -/
theorem integrable_of_memLp_support_closedBall {p : ℝ≥0} {R : ℝ} {h : ℂ → ℂ}
    (hp2 : 2 < p) (hh : MemLp h (p : ℝ≥0∞) volume) (hsupp : Function.support h ⊆ closedBall 0 R) :
    Integrable h volume := by
  have hind : (closedBall (0 : ℂ) R).indicator h = h := indicator_eq_self.mpr hsupp
  rw [← hind, integrable_indicator_iff measurableSet_closedBall]
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R)) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  exact (hh.restrict _).integrable (one_le_coe_of_two_lt hp2)

/-- Additivity of the Cauchy transform on compactly supported `L^p` data (`p > 2`). -/
theorem cauchyTransform_add_of_memLp {p : ℝ≥0} {R : ℝ} {h₁ h₂ : ℂ → ℂ}
    (hp2 : 2 < p) (h1 : MemLp h₁ (p : ℝ≥0∞) volume) (h2 : MemLp h₂ (p : ℝ≥0∞) volume)
    (hs1 : Function.support h₁ ⊆ closedBall 0 R) (hs2 : Function.support h₂ ⊆ closedBall 0 R)
    (w : ℂ) :
    TauCeti.cauchyTransform (h₁ + h₂) w =
      TauCeti.cauchyTransform h₁ w + TauCeti.cauchyTransform h₂ w := by
  have : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨one_le_coe_of_two_lt hp2⟩
  have hq2 := conjExponent_lt_two_of_two_lt hp2
  have hi1 := TauCeti.integrable_sub_inv_smul_of_memLp (p := (p : ℝ≥0∞)) hq2 h1 hs1 w
  have hi2 := TauCeti.integrable_sub_inv_smul_of_memLp (p := (p : ℝ≥0∞)) hq2 h2 hs2 w
  simp only [TauCeti.cauchyTransform_apply, Pi.add_apply, smul_add]
  rw [integral_add hi1 hi2, smul_add]

/-- Subtractivity of the Cauchy transform on compactly supported `L^p` data (`p > 2`). -/
theorem cauchyTransform_sub_of_memLp {p : ℝ≥0} {R : ℝ} {h₁ h₂ : ℂ → ℂ}
    (hp2 : 2 < p) (h1 : MemLp h₁ (p : ℝ≥0∞) volume) (h2 : MemLp h₂ (p : ℝ≥0∞) volume)
    (hs1 : Function.support h₁ ⊆ closedBall 0 R) (hs2 : Function.support h₂ ⊆ closedBall 0 R)
    (w : ℂ) :
    TauCeti.cauchyTransform (h₁ - h₂) w =
      TauCeti.cauchyTransform h₁ w - TauCeti.cauchyTransform h₂ w := by
  have : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨one_le_coe_of_two_lt hp2⟩
  exact congrFun
    (TauCeti.cauchyTransform_sub_of_memLp (conjExponent_lt_two_of_two_lt hp2) h1 hs1 h2 hs2) w

/-- **Global sup-norm bound for the Cauchy transform** of `h ∈ L^p(ℂ)` (`p > 2`) supported in
`closedBall 0 R`, with a constant depending only on `(R, p)`. -/
theorem exists_global_cauchyTransform_bound (p : ℝ≥0) (hp2 : 2 < p) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℂ → ℂ), MemLp h (p : ℝ≥0∞) volume →
      Function.support h ⊆ closedBall 0 R → ∀ w : ℂ,
      ‖TauCeti.cauchyTransform h w‖ ≤ C * (eLpNorm h (p : ℝ≥0∞) volume).toReal := by
  have : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨one_le_coe_of_two_lt hp2⟩
  let R' : ℝ := max R 1
  have hR' : 0 < R' := lt_max_of_lt_right one_pos
  let q : ℝ≥0∞ := (p : ℝ≥0∞).conjExponent
  have hq2 : q < 2 := conjExponent_lt_two_of_two_lt hp2
  let C₁ : ℝ := Real.pi⁻¹ * (eLpNorm (TauCeti.truncatedCauchyKernel (R' + 2 * R')) q volume).toReal
  let C₂ : ℝ := (R' * Real.pi)⁻¹ *
    ((volume (closedBall (0 : ℂ) R')) ^ (1 - 1 / (p : ℝ))).toReal
  refine ⟨max C₁ C₂, le_trans (by positivity : 0 ≤ C₁) (le_max_left _ _), fun h hh hs w ↦ ?_⟩
  have hs' : Function.support h ⊆ closedBall (0 : ℂ) R' :=
    hs.trans (closedBall_subset_closedBall (le_max_left R 1))
  by_cases hw : ‖w‖ ≤ 2 * R'
  · have hmem : w ∈ closedBall (0 : ℂ) (2 * R') := by simpa [mem_closedBall] using hw
    have hb := TauCeti.norm_cauchyTransform_le (p := (p : ℝ≥0∞)) (q := q) hq2 hh hs' hmem
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) ENNReal.toReal_nonneg)
  · push Not at hw
    have hint : Integrable h volume := integrable_of_memLp_support_closedBall hp2 hh hs'
    have hdec := TauCeti.norm_mul_norm_cauchyTransform_le hs' hint hw.le
    have hw_pos : 0 < ‖w‖ := (by positivity : (0 : ℝ) < 2 * R').trans hw
    have hnorm_le : ‖TauCeti.cauchyTransform h w‖ ≤ (R' * Real.pi)⁻¹ * ∫ z, ‖h z‖ := by
      have h1 : ‖TauCeti.cauchyTransform h w‖ ≤ (2 * Real.pi⁻¹ * ∫ z, ‖h z‖) / ‖w‖ :=
        (le_div_iff₀' hw_pos).mpr hdec
      have hint_nn : 0 ≤ ∫ z, ‖h z‖ := integral_nonneg fun _ ↦ norm_nonneg _
      have hdiv : (2 * Real.pi⁻¹ * ∫ z, ‖h z‖) / ‖w‖ ≤
          (2 * Real.pi⁻¹ * ∫ z, ‖h z‖) / (2 * R') :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hw.le
      refine h1.trans (hdiv.trans_eq ?_)
      field_simp [hR'.ne', Real.pi_ne_zero]
    have hL1 : ∫ z, ‖h z‖ ≤ ((volume (closedBall (0 : ℂ) R')) ^ (1 - 1 / (p : ℝ))).toReal *
        (eLpNorm h (p : ℝ≥0∞) volume).toReal := by
      have hind : (closedBall (0 : ℂ) R').indicator h = h := indicator_eq_self.mpr hs'
      have h1 : ENNReal.ofReal (∫ z, ‖h z‖) = eLpNorm h 1 volume := by
        rw [eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_eNorm hint]
      have h2 : eLpNorm h 1 volume ≤ eLpNorm h (p : ℝ≥0∞) volume *
          (volume (closedBall (0 : ℂ) R')) ^ (1 - 1 / (p : ℝ)) := by
        have hmcb : NullMeasurableSet (closedBall (0 : ℂ) R') volume :=
          measurableSet_closedBall.nullMeasurableSet
        rw [← hind, eLpNorm_indicator_eq_eLpNorm_restrict hmcb,
          eLpNorm_indicator_eq_eLpNorm_restrict hmcb]
        have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
          (f := h) (μ := volume.restrict (closedBall (0 : ℂ) R'))
          (one_le_coe_of_two_lt hp2) (hh.aestronglyMeasurable.restrict)
        simpa [Measure.restrict_apply_univ, ENNReal.coe_toReal] using hcomp
      have hfin : eLpNorm h (p : ℝ≥0∞) volume *
          (volume (closedBall (0 : ℂ) R')) ^ (1 - 1 / (p : ℝ)) ≠ ⊤ := by
        refine ENNReal.mul_ne_top hh.eLpNorm_ne_top ?_
        have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
        have hdiv1 : (1 : ℝ) / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        exact ENNReal.rpow_ne_top_of_nonneg (by linarith) measure_closedBall_lt_top.ne
      have hreal := ENNReal.toReal_mono hfin (h1.le.trans h2)
      rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), ENNReal.toReal_mul,
        mul_comm] at hreal
      exact hreal
    calc ‖TauCeti.cauchyTransform h w‖
        ≤ (R' * Real.pi)⁻¹ * ∫ z, ‖h z‖ := hnorm_le
      _ ≤ (R' * Real.pi)⁻¹ * (((volume (closedBall (0 : ℂ) R')) ^ (1 - 1 / (p : ℝ))).toReal *
            (eLpNorm h (p : ℝ≥0∞) volume).toReal) :=
          mul_le_mul_of_nonneg_left hL1 (by positivity)
      _ = C₂ * (eLpNorm h (p : ℝ≥0∞) volume).toReal := by dsimp [C₂]; ring
      _ ≤ max C₁ C₂ * (eLpNorm h (p : ℝ≥0∞) volume).toReal :=
          mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) ENNReal.toReal_nonneg

/-- Smooth mollification sequence of `h ∈ L^p(ℂ)` (`support h ⊆ closedBall 0 R`) approximates
`cauchyTransform h` uniformly on `ℂ` and approximates `cauchyDeriv hp2 hh` in `L^p(ℂ)`. -/
theorem exists_smooth_approx_cauchyTransform {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] {R : ℝ}
    {h : ℂ → ℂ} (hp2 : 2 < p) (hh : MemLp h (p : ℝ≥0∞) volume)
    (hsupp : Function.support h ⊆ closedBall 0 R) :
    ∃ hn : ℕ → ℂ → ℂ,
      (∀ n, ContDiff ℝ ∞ (hn n)) ∧
      (∀ n, Function.support (hn n) ⊆ closedBall 0 (max R 0 + 1)) ∧
      TendstoUniformly (fun n ↦ TauCeti.cauchyTransform (hn n))
        (TauCeti.cauchyTransform h) atTop ∧
      Tendsto (fun n ↦ eLpNorm (fderiv ℝ (TauCeti.cauchyTransform (hn n)) -
        cauchyDeriv hp2 hh) (p : ℝ≥0∞) volume) atTop (𝓝 0) := by
  let ρ : ℕ → ContDiffBump (0 : ℂ) := ContDiffBump.shrinking one_pos
  have hρ_tend : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking one_pos
  let hn (n : ℕ) : ℂ → ℂ := (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h
  have hh_loc : LocallyIntegrable h volume := hh.locallyIntegrable (one_le_coe_of_two_lt hp2)
  have hn_smooth (n : ℕ) : ContDiff ℝ ∞ (hn n) :=
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left _ (ρ n).contDiff_normed hh_loc
  have hn_supp (n : ℕ) : Function.support (hn n) ⊆ closedBall (0 : ℂ) (max R 0 + 1) := by
    intro z hz
    have hmem : z ∈ tsupport (hn n) := subset_tsupport _ hz
    have hsub := ContDiffBump.tsupport_normed_convolution_subset (ρ n) (μ := volume) (g := h) hmem
    rcases Set.mem_add.mp hsub with ⟨x, hx, y, hy, rfl⟩
    have hx_le : ‖x‖ ≤ 1 := by
      have hx' : ‖x‖ ≤ (ρ n).rOut := by simpa [mem_closedBall, dist_zero_right] using hx
      have hr : (ρ n).rOut ≤ 1 := by
        simp only [ρ, ContDiffBump.rOut_shrinking]
        exact div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact hx'.trans hr
    have hy_le : ‖y‖ ≤ max R 0 := by
      have hts : tsupport h ⊆ closedBall (0 : ℂ) (max R 0) :=
        closure_minimal (hsupp.trans (closedBall_subset_closedBall (le_max_left R 0)))
          isClosed_closedBall
      simpa [mem_closedBall, dist_zero_right] using hts hy
    rw [mem_closedBall, dist_zero_right]
    exact (norm_add_le x y).trans (by linarith)
  have hn_cpt (n : ℕ) : HasCompactSupport (hn n) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (max R 0 + 1)) fun z hz ↦
      Function.notMem_support.mp fun hmem ↦ hz (hn_supp n hmem)
  have hn_mem (n : ℕ) : MemLp (hn n) (p : ℝ≥0∞) volume :=
    ((hn_smooth n).continuous).memLp_of_hasCompactSupport (hn_cpt n)
  have hh_conv : Tendsto (fun n ↦ eLpNorm (hn n - h) (p : ℝ≥0∞) volume) atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.coe_ne_top hρ_tend hh
  have hunif : TendstoUniformly (fun n ↦ TauCeti.cauchyTransform (hn n))
      (TauCeti.cauchyTransform h) atTop := by
    obtain ⟨C, _, hglob⟩ := exists_global_cauchyTransform_bound p hp2 (max R 0 + 1)
    have hs_h : Function.support h ⊆ closedBall (0 : ℂ) (max R 0 + 1) :=
      hsupp.trans (closedBall_subset_closedBall (by linarith [le_max_left R 0]))
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have htoReal : Tendsto (fun n ↦ C * (eLpNorm (hn n - h) (p : ℝ≥0∞) volume).toReal)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n ↦ (eLpNorm (hn n - h) (p : ℝ≥0∞) volume).toReal) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hh_conv
      simpa using h0.const_mul C
    filter_upwards [htoReal.eventually (gt_mem_nhds hε)] with n hn_lt w
    rw [dist_comm, dist_eq_norm, ← cauchyTransform_sub_of_memLp hp2 (hn_mem n) hh (hn_supp n) hs_h]
    have hsub_supp : Function.support (hn n - h) ⊆ closedBall (0 : ℂ) (max R 0 + 1) := by
      intro z hz
      rw [Function.mem_support, Pi.sub_apply] at hz
      by_contra hnot
      have h1 : hn n z = 0 := Function.notMem_support.mp fun hm ↦ hnot (hn_supp n hm)
      have h2 : h z = 0 := Function.notMem_support.mp fun hm ↦ hnot (hs_h hm)
      exact hz (by simp [h1, h2])
    exact (hglob (hn n - h) ((hn_mem n).sub hh) hsub_supp w).trans_lt hn_lt
  let B := TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
  have hn_Lp_tend : Tendsto (fun n ↦ (hn_mem n).toLp (hn n)) atTop (𝓝 (hh.toLp h)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine hh_conv.congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [(hn_mem n).coeFn_toLp, hh.coeFn_toLp] with z h1 h2
    simp [h1, h2]
  have hB_tend : Tendsto (fun n ↦ eLpNorm
      (fun z ↦ (B ((hn_mem n).toLp (hn n)) : ℂ → ℂ) z - (B (hh.toLp h) : ℂ → ℂ) z)
      (p : ℝ≥0∞) volume) atTop (𝓝 0) := by
    have hBt := (B.continuous.tendsto _).comp hn_Lp_tend
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hBt
    exact hBt
  have hfd_eq (n : ℕ) : fderiv ℝ (TauCeti.cauchyTransform (hn n)) =ᵐ[volume]
      cauchyDeriv hp2 (hn_mem n) := by
    have hW := (hn_cpt n).wirtingerDeriv_cauchyTransform_ae_eq_beurlingLp (hn_smooth n)
      (p := (p : ℝ≥0∞)) (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
    have hWbar := (hn_cpt n).conjWirtingerDeriv_cauchyTransform ((hn_smooth n).of_le (by simp))
    filter_upwards [hW] with z hz
    ext v
    rw [clm_eq_wirtinger_add_conjWirtinger, cauchyDeriv_apply]
    have h1 : (2 : ℂ)⁻¹ * (fderiv ℝ (TauCeti.cauchyTransform (hn n)) z 1 -
        I * fderiv ℝ (TauCeti.cauchyTransform (hn n)) z I) =
        TauCeti.wirtingerDeriv (TauCeti.cauchyTransform (hn n)) z 1 := by
      simp [TauCeti.wirtingerDeriv_apply, smul_eq_mul]
    have h2 : (2 : ℂ)⁻¹ * (fderiv ℝ (TauCeti.cauchyTransform (hn n)) z 1 +
        I * fderiv ℝ (TauCeti.cauchyTransform (hn n)) z I) =
        TauCeti.conjWirtingerDeriv (TauCeti.cauchyTransform (hn n)) z 1 := by
      simp [TauCeti.conjWirtingerDeriv_apply, smul_eq_mul]
    rw [h1, h2, hz, hWbar z]
  have hD_conv : Tendsto (fun n ↦ eLpNorm (fderiv ℝ (TauCeti.cauchyTransform (hn n)) -
      cauchyDeriv hp2 hh) (p : ℝ≥0∞) volume) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n ↦ eLpNorm
        (fun z ↦ (B ((hn_mem n).toLp (hn n)) : ℂ → ℂ) z - (B (hh.toLp h) : ℂ → ℂ) z)
        (p : ℝ≥0∞) volume + eLpNorm (hn n - h) (p : ℝ≥0∞) volume) atTop (𝓝 0) := by
      simpa using hB_tend.add hh_conv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ bot_le)
      fun n ↦ ?_
    have hae : (fderiv ℝ (TauCeti.cauchyTransform (hn n)) - cauchyDeriv hp2 hh) =ᵐ[volume]
        fun z ↦ cauchyDeriv hp2 (hn_mem n) z - cauchyDeriv hp2 hh z := by
      filter_upwards [hfd_eq n] with z hz
      simp [hz]
    rw [eLpNorm_congr_ae hae]
    have hmeas : AEStronglyMeasurable
        (fun z ↦ cauchyDeriv hp2 (hn_mem n) z - cauchyDeriv hp2 hh z) volume :=
      ((memLp_cauchyDeriv hp2 (hn_mem n)).sub (memLp_cauchyDeriv hp2 hh)).aestronglyMeasurable
    have hpt : ∀ z, ‖cauchyDeriv hp2 (hn_mem n) z - cauchyDeriv hp2 hh z‖ ≤
        ‖(B ((hn_mem n).toLp (hn n)) : ℂ → ℂ) z - (B (hh.toLp h) : ℂ → ℂ) z‖ +
          ‖(hn n - h) z‖ := by
      intro z
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp only [sub_apply, cauchyDeriv_apply, Pi.sub_apply]
      have hre : ((B ((hn_mem n).toLp (hn n)) : ℂ → ℂ) z * v + hn n z * conj v) -
          ((B (hh.toLp h) : ℂ → ℂ) z * v + h z * conj v) =
          ((B ((hn_mem n).toLp (hn n)) : ℂ → ℂ) z - (B (hh.toLp h) : ℂ → ℂ) z) * v +
            (hn n z - h z) * conj v := by ring
      rw [hre]
      calc ‖_ + _‖ ≤ ‖((B ((hn_mem n).toLp (hn n)) : ℂ → ℂ) z - (B (hh.toLp h) : ℂ → ℂ) z) * v‖ +
            ‖(hn n z - h z) * conj v‖ := norm_add_le _ _
        _ = (‖(B ((hn_mem n).toLp (hn n)) : ℂ → ℂ) z - (B (hh.toLp h) : ℂ → ℂ) z‖ +
            ‖hn n z - h z‖) * ‖v‖ := by
          rw [norm_mul, norm_mul, Complex.norm_conj]; ring
    calc eLpNorm (fun z ↦ cauchyDeriv hp2 (hn_mem n) z - cauchyDeriv hp2 hh z) (p : ℝ≥0∞) volume
        ≤ eLpNorm (fun z ↦ ‖(B ((hn_mem n).toLp (hn n)) : ℂ → ℂ) z - (B (hh.toLp h) : ℂ → ℂ) z‖ +
            ‖(hn n - h) z‖) (p : ℝ≥0∞) volume := eLpNorm_mono_real hmeas hpt
      _ ≤ eLpNorm (fun z ↦ ‖(B ((hn_mem n).toLp (hn n)) : ℂ → ℂ) z -
            (B (hh.toLp h) : ℂ → ℂ) z‖) (p : ℝ≥0∞) volume +
            eLpNorm (fun z ↦ ‖(hn n - h) z‖) (p : ℝ≥0∞) volume :=
          eLpNorm_add_le (one_le_coe_of_two_lt hp2)
      _ = _ := by
          rw [eLpNorm_norm (f := fun z ↦ (B ((hn_mem n).toLp (hn n)) : ℂ → ℂ) z -
                (B (hh.toLp h) : ℂ → ℂ) z)
              ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)),
            eLpNorm_norm (f := hn n - h) ((hn_mem n).sub hh).aestronglyMeasurable]
  exact ⟨hn, hn_smooth, hn_supp, hunif, hD_conv⟩

/-- The Cauchy transform of compactly supported `L^p` data (`p > 2`) is continuous everywhere. -/
theorem continuous_cauchyTransform_of_memLp {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] {R : ℝ}
    {h : ℂ → ℂ} (hp2 : 2 < p) (hh : MemLp h (p : ℝ≥0∞) volume)
    (hsupp : Function.support h ⊆ closedBall 0 R) :
    Continuous (TauCeti.cauchyTransform h) :=
  TauCeti.continuous_cauchyTransform_of_memLp (conjExponent_lt_two_of_two_lt hp2) hh hsupp

/-- **Morrey's inequality on balls** for `cauchyTransform h - L` (with any linear map `L`). -/
theorem enorm_sub_sub_linear_cauchyTransform_le {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] {R : ℝ}
    {h : ℂ → ℂ} (hp2 : 2 < p) (hh : MemLp h (p : ℝ≥0∞) volume)
    (hsupp : Function.support h ⊆ closedBall 0 R)
    (L : ℂ →L[ℝ] ℂ) {z x y : ℂ} {r : ℝ} (hx : x ∈ ball z r) (hy : y ∈ ball z r) :
    ‖(TauCeti.cauchyTransform h x - TauCeti.cauchyTransform h y) - L (x - y)‖ₑ ≤
      ENNReal.ofReal (2 ^ (Module.finrank ℝ ℂ + 1) /
        (Module.finrank ℝ ℂ * volume.real (ball (0 : ℂ) 1)) *
        (Module.finrank ℝ ℂ * volume.real (ball (0 : ℂ) 1) * (p - 1) /
          (p - Module.finrank ℝ ℂ)) ^ (1 - 1 / (p : ℝ)) *
          (2 * r) ^ (1 - Module.finrank ℝ ℂ / (p : ℝ))) *
        eLpNorm (fun w ↦ cauchyDeriv hp2 hh w - L) (p : ℝ≥0∞) (volume.restrict (ball z r)) := by
  obtain ⟨hn, hn_smooth, hn_supp, hunif, hD_conv⟩ :=
    exists_smooth_approx_cauchyTransform hp2 hh hsupp
  have hfin : (Module.finrank ℝ ℂ : ℝ≥0) < p := by
    simpa [Complex.finrank_real_complex] using hp2
  let C : ℝ≥0∞ := ENNReal.ofReal (2 ^ (Module.finrank ℝ ℂ + 1) /
    (Module.finrank ℝ ℂ * volume.real (ball (0 : ℂ) 1)) *
    (Module.finrank ℝ ℂ * volume.real (ball (0 : ℂ) 1) * (p - 1) /
      (p - Module.finrank ℝ ℂ)) ^ (1 - 1 / (p : ℝ)) *
      (2 * r) ^ (1 - Module.finrank ℝ ℂ / (p : ℝ)))
  have hstep (n : ℕ) :
      ‖(TauCeti.cauchyTransform (hn n) x - TauCeti.cauchyTransform (hn n) y) - L (x - y)‖ₑ ≤
        C * (eLpNorm (fun w ↦ cauchyDeriv hp2 hh w - L) (p : ℝ≥0∞) (volume.restrict (ball z r)) +
          eLpNorm (fderiv ℝ (TauCeti.cauchyTransform (hn n)) - cauchyDeriv hp2 hh)
            (p : ℝ≥0∞) volume) := by
    have hc : HasCompactSupport (hn n) :=
      HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (max R 0 + 1)) fun w hw ↦
        Function.notMem_support.mp fun hm ↦ hw (hn_supp n hm)
    let vn : ℂ → ℂ := fun w ↦ TauCeti.cauchyTransform (hn n) w - L w
    have hvn_sm : ContDiff ℝ 1 vn :=
      ((hc.contDiff_cauchyTransform (hn_smooth n)).of_le (by simp)).sub L.contDiff
    have hvn_fd : fderiv ℝ vn = fun w ↦ fderiv ℝ (TauCeti.cauchyTransform (hn n)) w - L := by
      ext w v
      have h1 := ((hc.contDiff_cauchyTransform (hn_smooth n)).differentiable
        (by simp) w).hasFDerivAt
      have h2 := L.hasFDerivAt (x := w)
      change (fderiv ℝ (TauCeti.cauchyTransform (hn n) - ⇑L) w) v = _
      rw [(h1.sub h2).fderiv]
    have hm := TauCeti.enorm_sub_le_of_mem_ball_of_finrank_lt (μ := volume)
      hvn_sm.contDiffOn hx hy hfin
    have hrew : vn x - vn y =
        (TauCeti.cauchyTransform (hn n) x - TauCeti.cauchyTransform (hn n) y) - L (x - y) := by
      dsimp [vn]; rw [map_sub]; abel
    rw [hrew, hvn_fd] at hm
    refine hm.trans (mul_le_mul_right ?_ C)
    have hsplit : (fun w ↦ fderiv ℝ (TauCeti.cauchyTransform (hn n)) w - L) =
        (fun w ↦ cauchyDeriv hp2 hh w - L) +
          (fderiv ℝ (TauCeti.cauchyTransform (hn n)) - cauchyDeriv hp2 hh) := by
      ext w v; simp
    rw [hsplit]
    calc eLpNorm _ (p : ℝ≥0∞) (volume.restrict (ball z r))
        ≤ eLpNorm (fun w ↦ cauchyDeriv hp2 hh w - L) (p : ℝ≥0∞) (volume.restrict (ball z r)) +
            eLpNorm (fderiv ℝ (TauCeti.cauchyTransform (hn n)) - cauchyDeriv hp2 hh)
              (p : ℝ≥0∞) (volume.restrict (ball z r)) :=
          eLpNorm_add_le (one_le_coe_of_two_lt hp2)
      _ ≤ _ := add_le_add_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _
  have hLHS : Tendsto
      (fun n ↦ ‖(TauCeti.cauchyTransform (hn n) x - TauCeti.cauchyTransform (hn n) y) -
        L (x - y)‖ₑ)
      atTop (𝓝 ‖(TauCeti.cauchyTransform h x - TauCeti.cauchyTransform h y) - L (x - y)‖ₑ) :=
    (((hunif.tendsto_at x).sub (hunif.tendsto_at y)).sub tendsto_const_nhds).eNorm
  have hRHS : Tendsto
      (fun n ↦ C * (eLpNorm (fun w ↦ cauchyDeriv hp2 hh w - L) (p : ℝ≥0∞)
          (volume.restrict (ball z r)) +
        eLpNorm (fderiv ℝ (TauCeti.cauchyTransform (hn n)) - cauchyDeriv hp2 hh)
          (p : ℝ≥0∞) volume))
      atTop (𝓝 (C * eLpNorm (fun w ↦ cauchyDeriv hp2 hh w - L) (p : ℝ≥0∞)
        (volume.restrict (ball z r)))) := by
    have hadd := (tendsto_const_nhds (x := eLpNorm (fun w ↦ cauchyDeriv hp2 hh w - L) (p : ℝ≥0∞)
      (volume.restrict (ball z r)))).add hD_conv
    simpa only [add_zero] using ENNReal.Tendsto.const_mul hadd (Or.inr ENNReal.ofReal_ne_top)
  exact le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall hstep)

/-- **Global Morrey–Hölder bound** for `cauchyTransform h` with `h ∈ L^p(ℂ)` (`p > 2`). -/
theorem enorm_sub_cauchyTransform_le {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] {R : ℝ}
    {h : ℂ → ℂ} (hp2 : 2 < p) (hh : MemLp h (p : ℝ≥0∞) volume)
    (hsupp : Function.support h ⊆ closedBall 0 R) (x y : ℂ) :
    ‖TauCeti.cauchyTransform h x - TauCeti.cauchyTransform h y‖ₑ ≤
      ENNReal.ofReal (2 ^ (Module.finrank ℝ ℂ + 1) /
        (Module.finrank ℝ ℂ * volume.real (ball (0 : ℂ) 1)) *
        (Module.finrank ℝ ℂ * volume.real (ball (0 : ℂ) 1) * (p - 1) /
          (p - Module.finrank ℝ ℂ)) ^ (1 - 1 / (p : ℝ)) *
          (2 * ‖x - y‖) ^ (1 - Module.finrank ℝ ℂ / (p : ℝ))) *
        eLpNorm (cauchyDeriv hp2 hh) (p : ℝ≥0∞) volume := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hpos : 0 < dist x y := dist_pos.2 hxy
  have hx : x ∈ ball (midpoint ℝ x y) ‖x - y‖ := by
    rw [mem_ball, dist_left_midpoint, ← dist_eq_norm]; norm_num; linarith
  have hy : y ∈ ball (midpoint ℝ x y) ‖x - y‖ := by
    rw [mem_ball, dist_right_midpoint, ← dist_eq_norm]; norm_num; linarith
  have hm := enorm_sub_sub_linear_cauchyTransform_le hp2 hh hsupp 0 hx hy
  simp only [zero_apply, sub_zero] at hm
  exact hm.trans (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _)

/-- **`L^p`-Lebesgue differentiation** for `D ∈ L^p(ℂ, ℂ →L[ℝ] ℂ)` (`p > 2`): at a.e. `z`,
`⨍⁻ y in ball z r, ‖D y - D z‖ₑ ^ p → 0` as `r → 0⁺`. -/
private theorem ae_tendsto_setLAverage_enorm_sub_rpow {p : ℝ≥0} {D : ℂ → ℂ →L[ℝ] ℂ}
    (hp2 : 2 < p) (hD : MemLp D (p : ℝ≥0∞) volume) :
    ∀ᵐ z : ℂ ∂volume, Tendsto
      (fun r ↦ ⨍⁻ y in ball z r, ‖D y - D z‖ₑ ^ (p : ℝ) ∂volume) (𝓝[>] 0) (𝓝 0) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (zero_lt_two.trans hp2)
  obtain ⟨L, hL_dense⟩ := TopologicalSpace.exists_dense_seq (ℂ →L[ℝ] ℂ)
  have hNm : ∀ N m : ℕ, ∀ᵐ z : ℂ ∂volume,
      Tendsto (fun r ↦ ⨍⁻ y in ball z r,
          (ball (0 : ℂ) ((N : ℝ) + 1)).indicator (fun y ↦ ‖D y - L m‖ₑ ^ (p : ℝ)) y ∂volume)
        (𝓝[>] 0)
        (𝓝 ((ball (0 : ℂ) ((N : ℝ) + 1)).indicator (fun y ↦ ‖D y - L m‖ₑ ^ (p : ℝ)) z)) := by
    intro N m
    have hmem_loc : MemLp (fun y ↦ D y - L m) (p : ℝ≥0∞)
        (volume.restrict (ball (0 : ℂ) ((N : ℝ) + 1))) := by
      have : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) ((N : ℝ) + 1))) :=
        isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
      exact (hD.restrict _).sub (memLp_const (L m))
    have hmeas : AEMeasurable
        ((ball (0 : ℂ) ((N : ℝ) + 1)).indicator (fun y ↦ ‖D y - L m‖ₑ ^ (p : ℝ))) volume :=
      ((hD.aestronglyMeasurable.sub aestronglyMeasurable_const).eNorm.pow_const
        (p : ℝ)).indicator measurableSet_ball
    have hfin : ∫⁻ y, (ball (0 : ℂ) ((N : ℝ) + 1)).indicator
        (fun y ↦ ‖D y - L m‖ₑ ^ (p : ℝ)) y ∂volume ≠ ⊤ := by
      rw [lintegral_indicator measurableSet_ball]
      have hl := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
        (by exact_mod_cast (zero_lt_two.trans hp2).ne') ENNReal.coe_ne_top hmem_loc.eLpNorm_lt_top
      simpa [ENNReal.coe_toReal] using hl.ne
    have : IsFiniteMeasure (volume.withDensity
        ((ball (0 : ℂ) ((N : ℝ) + 1)).indicator (fun y ↦ ‖D y - L m‖ₑ ^ (p : ℝ)))) :=
      isFiniteMeasure_withDensity hfin
    exact IsUnifLocDoublingMeasure.ae_tendsto_setLAverage_ball volume hmeas
  have hall : ∀ᵐ z : ℂ ∂volume, ∀ N m : ℕ,
      Tendsto (fun r ↦ ⨍⁻ y in ball z r,
          (ball (0 : ℂ) ((N : ℝ) + 1)).indicator (fun y ↦ ‖D y - L m‖ₑ ^ (p : ℝ)) y ∂volume)
        (𝓝[>] 0)
        (𝓝 ((ball (0 : ℂ) ((N : ℝ) + 1)).indicator (fun y ↦ ‖D y - L m‖ₑ ^ (p : ℝ)) z)) := by
    rw [ae_all_iff]
    intro N
    rw [ae_all_iff]
    exact hNm N
  filter_upwards [hall] with z hz
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact Eventually.of_forall fun _ ↦ le_top
  have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  let δ : ℝ := (ε.toReal / (2 * 2 ^ (p : ℝ))) ^ ((p : ℝ)⁻¹)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp hL_dense (D z) δ hδ_pos
  have hDz_Lm : ‖D z - L m‖ < δ := by rwa [dist_eq_norm] at hm
  let N : ℕ := ⌈‖z‖⌉₊ + 1
  have hz_in : z ∈ ball (0 : ℂ) (N : ℝ) := by
    rw [mem_ball, dist_zero_right]
    have := Nat.le_ceil ‖z‖
    dsimp [N]; push_cast; linarith
  have hlim_m : Tendsto (fun r ↦ ⨍⁻ y in ball z r, ‖D y - L m‖ₑ ^ (p : ℝ) ∂volume)
      (𝓝[>] 0) (𝓝 (‖D z - L m‖ₑ ^ (p : ℝ))) := by
    have h1 := hz N m
    have hz_in' : z ∈ ball (0 : ℂ) ((N : ℝ) + 1) := ball_subset_ball (by linarith) hz_in
    rw [indicator_of_mem hz_in'] at h1
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    refine setLAverage_congr_fun measurableSet_ball fun y hy ↦ ?_
    have hy_in : y ∈ ball (0 : ℂ) ((N : ℝ) + 1) := by
      rw [mem_ball, dist_zero_right]
      have hdist : ‖y - z‖ < r := by simpa [mem_ball, dist_eq_norm] using hy
      have hz_lt : ‖z‖ < (N : ℝ) := by simpa [mem_ball, dist_zero_right] using hz_in
      calc ‖y‖ = ‖(y - z) + z‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
        _ < (N : ℝ) + 1 := by linarith [hr.2]
    exact indicator_of_mem hy_in _
  have hbound_val : ‖D z - L m‖ₑ ^ (p : ℝ) < ENNReal.ofReal (δ ^ (p : ℝ)) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (Real.rpow_lt_rpow (norm_nonneg _) hDz_Lm hp_pos)
  filter_upwards [hlim_m.eventually (gt_mem_nhds hbound_val), self_mem_nhdsWithin] with r hr hr_pos
  have hpt (y : ℂ) : ‖D y - D z‖ₑ ^ (p : ℝ) ≤
      ENNReal.ofReal (2 ^ (p : ℝ)) * (‖D y - L m‖ₑ ^ (p : ℝ) + ‖D z - L m‖ₑ ^ (p : ℝ)) := by
    have htri : ‖D y - D z‖ ≤ 2 * max ‖D y - L m‖ ‖D z - L m‖ := by
      have h1 : ‖D y - D z‖ ≤ ‖D y - L m‖ + ‖D z - L m‖ := by
        calc ‖D y - D z‖ = ‖(D y - L m) - (D z - L m)‖ := by rw [sub_sub_sub_cancel_right]
          _ ≤ ‖D y - L m‖ + ‖D z - L m‖ := norm_sub_le _ _
      linarith [le_max_left ‖D y - L m‖ ‖D z - L m‖, le_max_right ‖D y - L m‖ ‖D z - L m‖]
    have hpow : ‖D y - D z‖ ^ (p : ℝ) ≤
        2 ^ (p : ℝ) * (‖D y - L m‖ ^ (p : ℝ) + ‖D z - L m‖ ^ (p : ℝ)) := by
      calc ‖D y - D z‖ ^ (p : ℝ)
          ≤ (2 * max ‖D y - L m‖ ‖D z - L m‖) ^ (p : ℝ) :=
            Real.rpow_le_rpow (norm_nonneg _) htri hp_pos.le
        _ = 2 ^ (p : ℝ) * (max ‖D y - L m‖ ‖D z - L m‖) ^ (p : ℝ) :=
            Real.mul_rpow zero_le_two (le_max_of_le_left (norm_nonneg _))
        _ ≤ 2 ^ (p : ℝ) * (‖D y - L m‖ ^ (p : ℝ) + ‖D z - L m‖ ^ (p : ℝ)) := by
            gcongr
            rcases le_total ‖D y - L m‖ ‖D z - L m‖ with hle | hle
            · rw [max_eq_right hle]; linarith [Real.rpow_nonneg (norm_nonneg (D y - L m)) (p : ℝ)]
            · rw [max_eq_left hle]; linarith [Real.rpow_nonneg (norm_nonneg (D z - L m)) (p : ℝ)]
    have hE := ENNReal.ofReal_le_ofReal hpow
    rwa [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, ofReal_norm,
      ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, ofReal_norm,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, ofReal_norm] at hE
  have hmeas_ball : volume (ball z r) ≠ 0 := (measure_ball_pos volume z hr_pos).ne'
  have hfin_ball : volume (ball z r) ≠ ⊤ := measure_ball_lt_top.ne
  have havg : ⨍⁻ y in ball z r, ‖D y - D z‖ₑ ^ (p : ℝ) ∂volume ≤
      ENNReal.ofReal (2 ^ (p : ℝ)) *
        ((⨍⁻ y in ball z r, ‖D y - L m‖ₑ ^ (p : ℝ) ∂volume) + ‖D z - L m‖ₑ ^ (p : ℝ)) := by
    simp only [setLAverage_eq]
    have hmul : ENNReal.ofReal (2 ^ (p : ℝ)) *
        ((∫⁻ y in ball z r, ‖D y - L m‖ₑ ^ (p : ℝ) ∂volume) / volume (ball z r)) =
        (∫⁻ y in ball z r, ENNReal.ofReal (2 ^ (p : ℝ)) * ‖D y - L m‖ₑ ^ (p : ℝ) ∂volume) /
          volume (ball z r) := by
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_left_comm,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [mul_add, hmul]
    have hconst : ENNReal.ofReal (2 ^ (p : ℝ)) * ‖D z - L m‖ₑ ^ (p : ℝ) =
        (∫⁻ _ in ball z r, ENNReal.ofReal (2 ^ (p : ℝ)) * ‖D z - L m‖ₑ ^ (p : ℝ) ∂volume) /
          volume (ball z r) := by
      rw [setLIntegral_const, ENNReal.mul_div_cancel_right hmeas_ball hfin_ball]
    rw [hconst, ← ENNReal.add_div, ← lintegral_add_right _ measurable_const]
    gcongr with y
    simpa only [mul_add] using hpt y
  refine havg.trans ?_
  calc ENNReal.ofReal (2 ^ (p : ℝ)) *
        ((⨍⁻ y in ball z r, ‖D y - L m‖ₑ ^ (p : ℝ) ∂volume) + ‖D z - L m‖ₑ ^ (p : ℝ))
      ≤ ENNReal.ofReal (2 ^ (p : ℝ)) *
          (ENNReal.ofReal (δ ^ (p : ℝ)) + ENNReal.ofReal (δ ^ (p : ℝ))) := by
        gcongr
    _ = ENNReal.ofReal (2 ^ (p : ℝ) * (2 * δ ^ (p : ℝ))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← two_mul,
          ← ENNReal.ofReal_mul (by positivity)]
    _ = ε := by
        have hδp : δ ^ (p : ℝ) = ε.toReal / (2 * 2 ^ (p : ℝ)) := by
          dsimp [δ]
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
        rw [hδp]
        have hcalc : (2 : ℝ) ^ (p : ℝ) * (2 * (ε.toReal / (2 * 2 ^ (p : ℝ)))) = ε.toReal := by
          have h2p : (2 : ℝ) ^ (p : ℝ) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
          field_simp [h2p]
        rw [hcalc, ENNReal.ofReal_toReal hε_top]

/-- **Almost everywhere Fréchet differentiability** of `cauchyTransform h` for compactly supported
`h ∈ L^p(ℂ)` (`p > 2`): `HasFDerivAt (cauchyTransform h) (cauchyDeriv hp2 hh z) z` a.e. -/
theorem ae_hasFDerivAt_cauchyTransform_of_memLp {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] {R : ℝ}
    {h : ℂ → ℂ} (hp2 : 2 < p) (hh : MemLp h (p : ℝ≥0∞) volume)
    (hsupp : Function.support h ⊆ closedBall 0 R) :
    ∀ᵐ z : ℂ ∂volume, HasFDerivAt (TauCeti.cauchyTransform h) (cauchyDeriv hp2 hh z) z := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (zero_lt_two.trans hp2)
  have hD_mem := memLp_cauchyDeriv hp2 hh
  filter_upwards [ae_tendsto_setLAverage_enorm_sub_rpow hp2 hD_mem] with z hz
  rw [hasFDerivAt_iff_tendsto]
  let volBall1 : ℝ := volume.real (ball (0 : ℂ) 1)
  have hvol_pos : 0 < volBall1 :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : ℂ) one_pos).ne' measure_ball_lt_top.ne
  let C₀ : ℝ := 2 ^ (Module.finrank ℝ ℂ + 1) / (Module.finrank ℝ ℂ * volBall1) *
    (Module.finrank ℝ ℂ * volBall1 * (p - 1) / (p - Module.finrank ℝ ℂ)) ^ (1 - 1 / (p : ℝ)) *
    4 ^ (1 - 2 / (p : ℝ)) * (4 * volBall1) ^ (1 / (p : ℝ))
  have hC₀_nn : 0 ≤ C₀ := by
    have hpn : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    have hfin : (Module.finrank ℝ ℂ : ℝ) = 2 := by exact_mod_cast Complex.finrank_real_complex
    dsimp [C₀]; rw [hfin]
    have hK : 0 ≤ 2 * volBall1 * (p - 1) / (p - 2) :=
      div_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    positivity
  have hlim : Tendsto (fun y : ℂ ↦ C₀ *
      ((⨍⁻ w in ball z (2 * ‖y - z‖), ‖cauchyDeriv hp2 hh w - cauchyDeriv hp2 hh z‖ₑ ^ (p : ℝ)
        ∂volume) ^ (1 / (p : ℝ))).toReal) (𝓝[≠] z) (𝓝 0) := by
    have hr : Tendsto (fun y : ℂ ↦ 2 * ‖y - z‖) (𝓝[≠] z) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have : Tendsto (fun y : ℂ ↦ 2 * ‖y - z‖) (𝓝 z) (𝓝 (2 * ‖z - z‖)) :=
          ((continuous_id.sub continuous_const).norm.const_mul 2).tendsto z
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact mul_pos two_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy))
    have h1 := (hz.comp hr).ennrpow_const (1 / (p : ℝ))
    rw [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp_pos)] at h1
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    simpa [Function.comp_def] using h2.const_mul C₀
  have hlim' : Tendsto (fun y : ℂ ↦
      ‖y - z‖⁻¹ * ‖TauCeti.cauchyTransform h y - TauCeti.cauchyTransform h z -
        cauchyDeriv hp2 hh z (y - z)‖) (𝓝[≠] z) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hdist_pos : 0 < ‖y - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
    let r : ℝ := 2 * ‖y - z‖
    have hr_pos : 0 < r := mul_pos two_pos hdist_pos
    have hy_mem : y ∈ ball z r := by rw [mem_ball, dist_eq_norm]; dsimp [r]; linarith
    have hz_mem : z ∈ ball z r := mem_ball_self hr_pos
    have hm := enorm_sub_sub_linear_cauchyTransform_le hp2 hh hsupp (cauchyDeriv hp2 hh z)
      hy_mem hz_mem
    have hvol : volume (ball z r) = ENNReal.ofReal (r ^ 2 * volBall1) := by
      rw [Measure.addHaar_ball_of_pos volume z hr_pos, Complex.finrank_real_complex,
        ← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (sq_nonneg r)]
    have hvol0 : volume (ball z r) ≠ 0 := (measure_ball_pos volume z hr_pos).ne'
    have hvol_top : volume (ball z r) ≠ ⊤ := measure_ball_lt_top.ne
    have hlp_eq : eLpNorm (fun w ↦ cauchyDeriv hp2 hh w - cauchyDeriv hp2 hh z) (p : ℝ≥0∞)
        (volume.restrict (ball z r)) =
        (volume (ball z r)) ^ (1 / (p : ℝ)) *
          (⨍⁻ w in ball z r, ‖cauchyDeriv hp2 hh w - cauchyDeriv hp2 hh z‖ₑ ^ (p : ℝ) ∂volume) ^
            (1 / (p : ℝ)) := by
      rw [eLpNorm_nnreal_eq_lintegral (f := fun w ↦ cauchyDeriv hp2 hh w - cauchyDeriv hp2 hh z)
          (zero_lt_two.trans hp2).ne'
          ((hD_mem.aestronglyMeasurable.sub aestronglyMeasurable_const).restrict),
        ← ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
        setLAverage_eq, ENNReal.mul_div_cancel hvol0 hvol_top]
    rw [hlp_eq, ← mul_assoc, hvol,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (sq_nonneg r) hvol_pos.le)
        (one_div_nonneg.mpr hp_pos.le),
      ← ENNReal.ofReal_mul (by
        have hpn : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
        have hfin : (Module.finrank ℝ ℂ : ℝ) = 2 := by exact_mod_cast Complex.finrank_real_complex
        rw [hfin]
        have hK : 0 ≤ 2 * volBall1 * (p - 1) / (p - 2) :=
          div_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
        positivity)] at hm
    have hpow_cancel : (2 * r) ^ (1 - (Module.finrank ℝ ℂ : ℝ) / (p : ℝ)) *
        (r ^ 2 * volBall1) ^ (1 / (p : ℝ)) =
        4 ^ (1 - 2 / (p : ℝ)) * (4 * volBall1) ^ (1 / (p : ℝ)) * ‖y - z‖ := by
      have hfin : (Module.finrank ℝ ℂ : ℝ) = 2 := by exact_mod_cast Complex.finrank_real_complex
      rw [hfin]
      have h1 : 2 * r = 4 * ‖y - z‖ := by dsimp [r]; ring
      have h2 : r ^ 2 * volBall1 = (4 * volBall1) * ‖y - z‖ ^ 2 := by dsimp [r]; ring
      rw [h1, h2, Real.mul_rpow (by norm_num) hdist_pos.le,
        Real.mul_rpow (by positivity) (sq_nonneg _),
        ← Real.rpow_natCast ‖y - z‖ 2, ← Real.rpow_mul hdist_pos.le]
      have hexp : (1 - 2 / (p : ℝ)) + (2 : ℝ) * (1 / (p : ℝ)) = 1 := by ring
      calc (4 : ℝ) ^ (1 - 2 / (p : ℝ)) * ‖y - z‖ ^ (1 - 2 / (p : ℝ)) *
            ((4 * volBall1) ^ (1 / (p : ℝ)) * ‖y - z‖ ^ ((2 : ℕ) * (1 / (p : ℝ))))
          = 4 ^ (1 - 2 / (p : ℝ)) * (4 * volBall1) ^ (1 / (p : ℝ)) *
              (‖y - z‖ ^ (1 - 2 / (p : ℝ)) * ‖y - z‖ ^ ((2 : ℝ) * (1 / (p : ℝ)))) := by
            push_cast; ring
        _ = 4 ^ (1 - 2 / (p : ℝ)) * (4 * volBall1) ^ (1 / (p : ℝ)) * ‖y - z‖ := by
            rw [← Real.rpow_add hdist_pos, hexp, Real.rpow_one]
    have hmul_eq : 2 ^ (Module.finrank ℝ ℂ + 1) / (Module.finrank ℝ ℂ * volBall1) *
        (Module.finrank ℝ ℂ * volBall1 * (p - 1) / (p - Module.finrank ℝ ℂ)) ^ (1 - 1 / (p : ℝ)) *
        (2 * r) ^ (1 - Module.finrank ℝ ℂ / (p : ℝ)) * (r ^ 2 * volBall1) ^ (1 / (p : ℝ)) =
        C₀ * ‖y - z‖ := by
      rw [mul_assoc _ ((2 * r) ^ _), hpow_cancel]; dsimp [C₀]; ring
    rw [hmul_eq] at hm
    have havg_ne_top : (⨍⁻ w in ball z r,
        ‖cauchyDeriv hp2 hh w - cauchyDeriv hp2 hh z‖ₑ ^ (p : ℝ) ∂volume) ^ (1 / (p : ℝ)) ≠ ⊤ := by
      have hloc : MemLp (fun w ↦ cauchyDeriv hp2 hh w - cauchyDeriv hp2 hh z) (p : ℝ≥0∞)
          (volume.restrict (ball z r)) := by
        have : IsFiniteMeasure (volume.restrict (ball z r)) :=
          isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
        exact (hD_mem.restrict _).sub (memLp_const _)
      have hl := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
        (by exact_mod_cast (zero_lt_two.trans hp2).ne') ENNReal.coe_ne_top hloc.eLpNorm_lt_top
      rw [setLAverage_eq]
      exact ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hp_pos.le)
        (ENNReal.div_ne_top (by simpa [ENNReal.coe_toReal] using hl.ne) hvol0)
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top havg_ne_top) hm
    rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hC₀_nn hdist_pos.le)]
      at hreal
    rw [inv_mul_le_iff₀ hdist_pos]
    calc ‖TauCeti.cauchyTransform h y - TauCeti.cauchyTransform h z -
          cauchyDeriv hp2 hh z (y - z)‖
        ≤ C₀ * ‖y - z‖ * _ := hreal
      _ = ‖y - z‖ * (C₀ * _) := by ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := Metric.tendsto_nhds.mp hlim' ε hε
  rw [eventually_nhdsWithin_iff] at h1
  filter_upwards [h1] with y hy
  rcases eq_or_ne y z with rfl | hne
  · simpa using hε
  · exact hy hne

/-- Helper: if smooth functions `un` converge pointwise to `u` along an affine line
`γ(t) = z₀ + t v` (`‖v‖ = 1`) and `∫_{Icc a b} ‖fderiv ℝ (un k) (γ t) - D (γ t)‖ → 0` with
`t ↦ D (γ t) v` integrable on `[a, b]`, then `u ∘ γ` is absolutely continuous on `[a, b]`. -/
private lemma ac_line_of_smooth_approx {u : ℂ → ℂ} {un : ℕ → ℂ → ℂ} {D : ℂ → ℂ →L[ℝ] ℂ}
    {a b : ℝ} (hab : a ≤ b) {z₀ v : ℂ} (hv : ‖v‖ = 1)
    (hun_sm : ∀ k, ContDiff ℝ ∞ (un k))
    (hun_pt : ∀ t ∈ Icc a b, Tendsto (fun k ↦ un k (z₀ + (t : ℂ) * v)) atTop
      (𝓝 (u (z₀ + (t : ℂ) * v))))
    (hDv_int : IntegrableOn (fun t : ℝ ↦ D (z₀ + (t : ℂ) * v) v) (Icc a b) volume)
    (hdiff_Icc : ∀ k, IntegrableOn
      (fun t : ℝ ↦ ‖fderiv ℝ (un k) (z₀ + (t : ℂ) * v) - D (z₀ + (t : ℂ) * v)‖) (Icc a b) volume)
    (hderiv_lim : Tendsto (fun k ↦
      ∫ t in Icc a b, ‖fderiv ℝ (un k) (z₀ + (t : ℂ) * v) - D (z₀ + (t : ℂ) * v)‖)
      atTop (𝓝 0)) :
    AbsolutelyContinuousOnInterval (fun t : ℝ ↦ u (z₀ + (t : ℂ) * v)) a b := by
  let γ : ℝ → ℂ := fun t ↦ z₀ + (t : ℂ) * v
  have hγ_cont : Continuous γ :=
    continuous_const.add (continuous_ofReal.mul continuous_const)
  have hγ_d (t : ℝ) : HasDerivAt γ v t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have h2 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * v) v t := by
      simpa using h1.mul_const v
    exact h2.const_add z₀
  have hint_iv : IntervalIntegrable (fun t : ℝ ↦ D (γ t) v) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hDv_int
  have hconst := (LipschitzWith.const (u (γ a))).lipschitzOnWith.absolutelyContinuousOnInterval
    (a := a) (b := b)
  refine (hconst.add (hint_iv.absolutelyContinuousOnInterval_intervalIntegral'
    left_mem_uIcc)).congr fun x hx ↦ ?_
  rw [uIcc_of_le hab] at hx
  simp only [Pi.add_apply]
  have hftc (k : ℕ) : un k (γ x) - un k (γ a) = ∫ t in a..x, fderiv ℝ (un k) (γ t) v := by
    have hd (t : ℝ) (_ : t ∈ uIcc a x) :
        HasDerivAt (fun s ↦ un k (γ s)) (fderiv ℝ (un k) (γ t) v) t :=
      ((hun_sm k).differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_d t)
    have hcont : Continuous (fun t : ℝ ↦ fderiv ℝ (un k) (γ t) v) :=
      (((hun_sm k).continuous_fderiv (by simp)).comp hγ_cont).clm_apply continuous_const
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable a x)).symm
  have hLHS : Tendsto (fun k ↦ un k (γ x) - un k (γ a)) atTop (𝓝 (u (γ x) - u (γ a))) :=
    (hun_pt x hx).sub (hun_pt a (left_mem_Icc.mpr hab))
  have hRHS : Tendsto (fun k ↦ ∫ t in a..x, fderiv ℝ (un k) (γ t) v) atTop
      (𝓝 (∫ t in a..x, D (γ t) v)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hderiv_lim
    have hint_k : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ (un k) (γ t) v) volume a x :=
      ((((hun_sm k).continuous_fderiv (by simp)).comp hγ_cont).clm_apply
        continuous_const).intervalIntegrable a x
    have hint_Dx : IntervalIntegrable (fun t : ℝ ↦ D (γ t) v) volume a x :=
      hint_iv.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab ▸ hx))
    have hIoc_sub : Ioc a x ⊆ Icc a b := fun t ht ↦ ⟨ht.1.le, ht.2.trans hx.2⟩
    rw [← intervalIntegral.integral_sub hint_k hint_Dx, intervalIntegral.integral_of_le hx.1]
    calc ‖∫ t in Ioc a x, (fderiv ℝ (un k) (γ t) v - D (γ t) v)‖
        ≤ ∫ t in Ioc a x, ‖fderiv ℝ (un k) (γ t) v - D (γ t) v‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioc a x, ‖fderiv ℝ (un k) (γ t) - D (γ t)‖ := by
          refine setIntegral_mono_on
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mp (hint_k.sub hint_Dx)).norm
            ((hdiff_Icc k).mono_set hIoc_sub) measurableSet_Ioc fun t _ ↦ ?_
          have hle := (fderiv ℝ (un k) (γ t) - D (γ t)).le_opNorm v
          simpa [hv] using hle
      _ ≤ ∫ t in Icc a b, ‖fderiv ℝ (un k) (γ t) - D (γ t)‖ :=
          setIntegral_mono_set (hdiff_Icc k) (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Eventually.of_forall hIoc_sub)
  have heq : u (γ x) - u (γ a) = ∫ t in a..x, D (γ t) v :=
    tendsto_nhds_unique (hLHS.congr fun k ↦ hftc k) hRHS
  exact (eq_add_of_sub_eq' heq).symm

/-- **Absolute continuity on lines** for `cauchyTransform h` (`h ∈ L^p(ℂ)`, `p > 2`, compactly
supported). -/
theorem isACLOn_cauchyTransform_of_memLp {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] {R : ℝ}
    {h : ℂ → ℂ} (hp2 : 2 < p) (hh : MemLp h (p : ℝ≥0∞) volume)
    (hsupp : Function.support h ⊆ closedBall 0 R) :
    IsACLOn Set.univ (TauCeti.cauchyTransform h) := by
  obtain ⟨hn, hn_smooth, hn_supp, hunif, hD_conv⟩ :=
    exists_smooth_approx_cauchyTransform hp2 hh hsupp
  have hn_cpt (n : ℕ) : HasCompactSupport (hn n) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (max R 0 + 1)) fun z hz ↦
      Function.notMem_support.mp fun hm ↦ hz (hn_supp n hm)
  have hn_T_sm (n : ℕ) : ContDiff ℝ ∞ (TauCeti.cauchyTransform (hn n)) :=
    (hn_cpt n).contDiff_cauchyTransform (hn_smooth n)
  let D := cauchyDeriv hp2 hh
  have hD_mem := memLp_cauchyDeriv hp2 hh
  let e : ℝ × ℝ → ℂ := Complex.measurableEquivRealProd.symm
  have he_mp : MeasurePreserving e volume volume :=
    Complex.volume_preserving_equiv_real_prod.symm
  have he_pair (x y : ℝ) : e (x, y) = (x : ℂ) + (y : ℂ) * I := by
    apply Complex.ext <;> simp [e]
  intro a₁ b₁ a₂ b₂ ha₁ ha₂ _
  let rect : Set ℂ := closedComplexRect a₁ b₁ a₂ b₂
  have hrect_meas : MeasurableSet rect :=
    (isCompact_closedComplexRect a₁ b₁ a₂ b₂).measurableSet
  have hrect_fin : volume rect ≠ ⊤ := (isCompact_closedComplexRect a₁ b₁ a₂ b₂).measure_lt_top.ne
  have hrect_pre : e ⁻¹' rect = Icc a₁ b₁ ×ˢ Icc a₂ b₂ := by
    ext ⟨x, y⟩; simp [rect, mem_closedComplexRect_iff, he_pair]; tauto
  have hL1_rect : Tendsto (fun n ↦ eLpNorm
      (fderiv ℝ (TauCeti.cauchyTransform (hn n)) - D) 1 (volume.restrict rect)) atTop (𝓝 0) := by
    have hbound : ∀ n, eLpNorm (fderiv ℝ (TauCeti.cauchyTransform (hn n)) - D) 1
        (volume.restrict rect) ≤
        eLpNorm (fderiv ℝ (TauCeti.cauchyTransform (hn n)) - D) (p : ℝ≥0∞) volume *
          (volume rect) ^ (1 - 1 / (p : ℝ)) := by
      intro n
      have hm : AEStronglyMeasurable
          (fderiv ℝ (TauCeti.cauchyTransform (hn n)) - D) (volume.restrict rect) :=
        (((hn_T_sm n).continuous_fderiv (by simp)).aestronglyMeasurable.sub
          hD_mem.aestronglyMeasurable).restrict
      have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (one_le_coe_of_two_lt hp2) hm
      simp only [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one,
        ENNReal.coe_toReal] at h1
      exact h1.trans (mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ bot_le) hbound
    have hfin : (volume rect) ^ (1 - 1 / (p : ℝ)) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by
        have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
        have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith) hrect_fin
    simpa using ENNReal.Tendsto.mul_const hD_conv (Or.inr hfin)
  have hD_int_rect : IntegrableOn D rect volume :=
    (hD_mem.locallyIntegrable (one_le_coe_of_two_lt hp2)).integrableOn_isCompact
      (isCompact_closedComplexRect a₁ b₁ a₂ b₂)
  have hdiff_sub_int (n : ℕ) :
      IntegrableOn (fderiv ℝ (TauCeti.cauchyTransform (hn n)) - D) rect volume :=
    (((hn_T_sm n).continuous_fderiv (by simp)).continuousOn.integrableOn_compact
      (isCompact_closedComplexRect a₁ b₁ a₂ b₂)).sub hD_int_rect
  have hdiff_int (n : ℕ) : IntegrableOn
      (fun z ↦ ‖fderiv ℝ (TauCeti.cauchyTransform (hn n)) z - D z‖) rect volume :=
    (hdiff_sub_int n).norm
  have hprod_mp : MeasurePreserving e
      ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂)))
      (volume.restrict rect) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← hrect_pre]
    exact he_mp.restrict_preimage hrect_meas
  have hD_prod : Integrable (fun q : ℝ × ℝ ↦ D (e q))
      ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) :=
    hprod_mp.integrable_comp_of_integrable hD_int_rect
  have hdiff_prod (n : ℕ) : Integrable
      (fun q : ℝ × ℝ ↦ ‖fderiv ℝ (TauCeti.cauchyTransform (hn n)) (e q) - D (e q)‖)
      ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) :=
    hprod_mp.integrable_comp_of_integrable (hdiff_int n)
  refine ⟨?_, ?_⟩
  · -- Horizontal slices.
    let Fn (n : ℕ) (y : ℝ) : ℝ :=
      ∫ x in Icc a₁ b₁, ‖fderiv ℝ (TauCeti.cauchyTransform (hn n)) ((x : ℂ) + (y : ℂ) * I) -
        D ((x : ℂ) + (y : ℂ) * I)‖
    have hFn_int (n : ℕ) : Integrable (Fn n) (volume.restrict (Icc a₂ b₂)) := by
      refine (hdiff_prod n).integral_prod_right.congr (Eventually.of_forall fun y ↦ ?_)
      dsimp only [Fn]; simp_rw [he_pair]
    have hFn_eLp (n : ℕ) : eLpNorm (Fn n) 1 (volume.restrict (Icc a₂ b₂)) =
        eLpNorm (fderiv ℝ (TauCeti.cauchyTransform (hn n)) - D) 1 (volume.restrict rect) := by
      rw [eLpNorm_one_eq_lintegral_eNorm (hFn_int n).aestronglyMeasurable,
        eLpNorm_one_eq_lintegral_eNorm (hdiff_sub_int n).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm (hFn_int n),
        ← ofReal_integral_norm_eq_lintegral_eNorm (hdiff_sub_int n)]
      congr 1
      have h1 : ∫ y in Icc a₂ b₂, ‖Fn n y‖ = ∫ y in Icc a₂ b₂, Fn n y :=
        integral_congr_ae (Eventually.of_forall fun y ↦
          Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _))
      rw [h1, ← hprod_mp.integral_comp'
          (g := fun z ↦ ‖(fderiv ℝ (TauCeti.cauchyTransform (hn n)) - D) z‖)]
      have hsub_eq : (fun x : ℝ × ℝ ↦
          ‖(fderiv ℝ (TauCeti.cauchyTransform (hn n)) - D) (e x)‖) =
          fun q : ℝ × ℝ ↦ ‖fderiv ℝ (TauCeti.cauchyTransform (hn n)) (e q) - D (e q)‖ := rfl
      change ∫ y in Icc a₂ b₂, Fn n y =
        ∫ x : ℝ × ℝ, ‖(fderiv ℝ (TauCeti.cauchyTransform (hn n)) - D) (e x)‖
          ∂((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂)))
      rw [hsub_eq, integral_prod_symm _ (hdiff_prod n)]
      simp_rw [he_pair]; rfl
    have hmeas_tend : TendstoInMeasure (volume.restrict (Icc a₂ b₂)) Fn atTop 0 :=
      tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
        (by simpa only [sub_zero, hFn_eLp] using hL1_rect)
    obtain ⟨ns, hns_mono, hns_ae⟩ := hmeas_tend.exists_seq_tendsto_ae
    have hD1_prod : Integrable (fun q : ℝ × ℝ ↦ D (e q) 1)
        ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) :=
      (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).integrable_comp hD_prod
    have hdiff_all : ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂), ∀ k : ℕ,
        Integrable (fun x : ℝ ↦ ‖fderiv ℝ (TauCeti.cauchyTransform (hn (ns k))) (e (x, y)) -
          D (e (x, y))‖) (volume.restrict (Icc a₁ b₁)) :=
      ae_all_iff.mpr fun k ↦ (hdiff_prod (ns k)).prod_left_ae
    filter_upwards [hns_ae, hD1_prod.prod_left_ae, hdiff_all] with y hy_lim hy_D hy_diff
    have hrew (x : ℝ) : (y : ℂ) * I + (x : ℂ) * 1 = (x : ℂ) + (y : ℂ) * I := by ring
    have hac := ac_line_of_smooth_approx ha₁ (z₀ := (y : ℂ) * I) (v := (1 : ℂ)) norm_one
      (fun k ↦ hn_T_sm (ns k))
      (fun t _ ↦ (hunif.tendsto_at _).comp hns_mono.tendsto_atTop)
      (by simpa only [IntegrableOn, hrew, ← he_pair] using hy_D)
      (fun k ↦ by simpa only [IntegrableOn, hrew, ← he_pair] using hy_diff k)
      (by simpa only [Fn, hrew, Pi.zero_apply] using hy_lim)
    simpa only [hrew] using hac
  · -- Vertical slices.
    let Gn (n : ℕ) (x : ℝ) : ℝ :=
      ∫ y in Icc a₂ b₂, ‖fderiv ℝ (TauCeti.cauchyTransform (hn n)) ((x : ℂ) + (y : ℂ) * I) -
        D ((x : ℂ) + (y : ℂ) * I)‖
    have hGn_int (n : ℕ) : Integrable (Gn n) (volume.restrict (Icc a₁ b₁)) := by
      refine (hdiff_prod n).integral_prod_left.congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Gn]; simp_rw [he_pair]
    have hGn_eLp (n : ℕ) : eLpNorm (Gn n) 1 (volume.restrict (Icc a₁ b₁)) =
        eLpNorm (fderiv ℝ (TauCeti.cauchyTransform (hn n)) - D) 1 (volume.restrict rect) := by
      rw [eLpNorm_one_eq_lintegral_eNorm (hGn_int n).aestronglyMeasurable,
        eLpNorm_one_eq_lintegral_eNorm (hdiff_sub_int n).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm (hGn_int n),
        ← ofReal_integral_norm_eq_lintegral_eNorm (hdiff_sub_int n)]
      congr 1
      have h1 : ∫ x in Icc a₁ b₁, ‖Gn n x‖ = ∫ x in Icc a₁ b₁, Gn n x :=
        integral_congr_ae (Eventually.of_forall fun x ↦
          Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _))
      rw [h1, ← hprod_mp.integral_comp'
          (g := fun z ↦ ‖(fderiv ℝ (TauCeti.cauchyTransform (hn n)) - D) z‖)]
      have hsub_eq : (fun x : ℝ × ℝ ↦
          ‖(fderiv ℝ (TauCeti.cauchyTransform (hn n)) - D) (e x)‖) =
          fun q : ℝ × ℝ ↦ ‖fderiv ℝ (TauCeti.cauchyTransform (hn n)) (e q) - D (e q)‖ := rfl
      change ∫ x in Icc a₁ b₁, Gn n x =
        ∫ x : ℝ × ℝ, ‖(fderiv ℝ (TauCeti.cauchyTransform (hn n)) - D) (e x)‖
          ∂((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂)))
      rw [hsub_eq, integral_prod _ (hdiff_prod n)]
      simp_rw [he_pair]; rfl
    have hmeas_tend : TendstoInMeasure (volume.restrict (Icc a₁ b₁)) Gn atTop 0 :=
      tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
        (by simpa only [sub_zero, hGn_eLp] using hL1_rect)
    obtain ⟨ns, hns_mono, hns_ae⟩ := hmeas_tend.exists_seq_tendsto_ae
    have hDI_prod : Integrable (fun q : ℝ × ℝ ↦ D (e q) I)
        ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) :=
      (ContinuousLinearMap.apply ℝ ℂ I).integrable_comp hD_prod
    have hdiff_all : ∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁), ∀ k : ℕ,
        Integrable (fun y : ℝ ↦ ‖fderiv ℝ (TauCeti.cauchyTransform (hn (ns k))) (e (x, y)) -
          D (e (x, y))‖) (volume.restrict (Icc a₂ b₂)) :=
      ae_all_iff.mpr fun k ↦ (hdiff_prod (ns k)).prod_right_ae
    filter_upwards [hns_ae, hDI_prod.prod_right_ae, hdiff_all] with x hx_lim hx_D hx_diff
    exact ac_line_of_smooth_approx ha₂ (z₀ := (x : ℂ)) (v := I) Complex.norm_I
      (fun k ↦ hn_T_sm (ns k))
      (fun t _ ↦ (hunif.tendsto_at _).comp hns_mono.tendsto_atTop)
      (by simpa only [IntegrableOn, ← he_pair] using hx_D)
      (fun k ↦ by simpa only [IntegrableOn, ← he_pair] using hx_diff k)
      (by simpa only [Gn, Pi.zero_apply] using hx_lim)

/-- Holomorphy of `cauchyTransform h` outside `tsupport h` for compactly supported `h ∈ L^p(ℂ)`
(`p > 2`). -/
theorem differentiableOn_cauchyTransform_compl_tsupport {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] {R : ℝ}
    {h : ℂ → ℂ} (hp2 : 2 < p) (hh : MemLp h (p : ℝ≥0∞) volume)
    (hsupp : Function.support h ⊆ closedBall 0 R) :
    DifferentiableOn ℂ (TauCeti.cauchyTransform h) (tsupport h)ᶜ :=
  TauCeti.differentiableOn_cauchyTransform_compl_tsupport
    (integrable_of_memLp_support_closedBall hp2 hh hsupp)

end Complex
