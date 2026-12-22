/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.RealLine
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import TauCeti.Analysis.Convolution.Young
public import TauCeti.Analysis.Sobolev.Leibniz
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.SupercriticalMultiplication

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Distribution.TestFunction.Translation
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Whole-Line One-Dimensional Sobolev Algebra and Young--Sobolev Convolution

Extends `TauCeti.W1p` on the whole real line `ℝ` with:
1. Pointwise evaluation `realLineEval_mul`, sharper Banach-algebra bound
   `‖W1p.mul (by simp) u v‖ ≤ √2 * ‖u‖ * ‖v‖`, and strict positivity
   `0 < ‖W1p.mulL (by simp)‖ ≤ √2` of the multiplication operator norm on `H¹(ℝ)`.
2. The `W^{1,1}(ℝ)` sum norm `w1SumNorm K = ‖W1p.value K‖ + ‖W1p.gradient K‖`, continuous bounded
   representative `exists_continuous_ae_eq_of_w11`, and the bounded bilinear Young--Sobolev
   convolution operator `w11ConvH1L: W1p volume ⊤ 1 →L[ℝ] Lp ℝ 2 volume →L[ℝ] W1p volume ⊤ 2`
   with `‖w11ConvH1L K f‖ ≤ w1SumNorm K * ‖f‖` and pointwise convolution representation.

## Main declarations

* `TauCeti.W1p.realLineEval_mul`, `TauCeti.W1p.norm_mul_le_sqrt_two`,
  `TauCeti.W1p.mulL_real_ne_zero`, `TauCeti.W1p.opNorm_mulL_real_pos`,
  `TauCeti.W1p.opNorm_mulL_real_le_sqrt_two`
* `TauCeti.W1p.w1SumNorm`, `TauCeti.W1p.w1SumNorm_def`, `TauCeti.W1p.w1SumNorm_nonneg`,
  `TauCeti.W1p.w1SumNorm_pos_iff`, `TauCeti.W1p.exists_continuous_ae_eq_of_w11`,
  `TauCeti.W1p.integrable_w11_sub_mul_lp2`, `TauCeti.W1p.w11ConvH1L`,
  `TauCeti.W1p.h1ValueL_w11ConvH1L_ae`, `TauCeti.W1p.h1DerivL_w11ConvH1L_ae`,
  `TauCeti.W1p.norm_w11ConvH1L_le`, `TauCeti.W1p.realLineEval_w11ConvH1L`

also E. H. Lieb and
M. Loss, *Analysis*, 2nd ed., AMS, 2001, §§4.2 and 8.5:
* module overview.
* `TauCeti.W1p.realLineEval_mul`,
  `TauCeti.W1p.norm_mul_le_sqrt_two`, `TauCeti.W1p.mulL_real_ne_zero`,
  `TauCeti.W1p.opNorm_mulL_real_pos`, `TauCeti.W1p.opNorm_mulL_real_le_sqrt_two`.
* `TauCeti.W1p.w1SumNorm`, `TauCeti.W1p.w1SumNorm_def`,
  `TauCeti.W1p.w1SumNorm_nonneg`, `TauCeti.W1p.w1SumNorm_pos_iff`, `TauCeti.W1p.w11ConvH1L`.
* `TauCeti.W1p.exists_continuous_ae_eq_of_w11`,
  `TauCeti.W1p.integrable_w11_sub_mul_lp2`, `TauCeti.W1p.h1ValueL_w11ConvH1L_ae`,
  `TauCeti.W1p.h1DerivL_w11ConvH1L_ae`, `TauCeti.W1p.norm_w11ConvH1L_le`,
  `TauCeti.W1p.realLineEval_w11ConvH1L`.

## References

* Yuming Chen, Vitali Vougalter, *Solvability of a class of systems of quadratic integral
  equations*, arXiv:2403.07119 (2024) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff Convolution Distributions ENNReal InnerProductSpace Interval NNReal
  Pointwise Topology

namespace TauCeti.W1p

local instance instFactOneLeNNRealTwoRealLineAlgebra : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) :=
  ⟨by norm_num⟩

private lemma restrict_top_volume_eq :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
  rw [Opens.coe_top, Measure.restrict_univ]

/-! ### Section 1: Banach Algebra Structure on $H^1(\mathbb{R})$ -/

private lemma finrank_real_lt_two : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0) := by
  simp

private lemma morreyRepresentative_eq_realLineEval (u : W1p (volume : Measure ℝ) ⊤ 2) :
    let u' : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) := u
    W1p.morreyRepresentative (p := (2 : ℝ≥0)) u' finrank_real_lt_two = realLineEval u := by
  intro u'
  ext x
  rw [realLineEval_def]
  exact (W1p.morreyEmbedding_apply_apply (mu := volume) (p := (2 : ℝ≥0)) (by simp) u' x).symm

/-- Pointwise evaluation of the product of two functions in $H^1(\mathbb{R})$ equals the product of
their canonical continuous representatives. -/
@[simp, grind =]
theorem realLineEval_mul (u v : W1p (volume : Measure ℝ) ⊤ 2) (x : ℝ) :
    realLineEval (W1p.mul (p := (2 : ℝ≥0)) (by simp) u v) x =
      realLineEval u x * realLineEval v x := by
  let u' : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) := u
  let v' : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) := v
  have hu : W1p.morreyRepresentative (p := (2 : ℝ≥0)) u' finrank_real_lt_two = realLineEval u :=
    morreyRepresentative_eq_realLineEval u
  have hv : W1p.morreyRepresentative (p := (2 : ℝ≥0)) v' finrank_real_lt_two = realLineEval v :=
    morreyRepresentative_eq_realLineEval v
  have huv : W1p.morreyRepresentative (p := (2 : ℝ≥0))
      (W1p.mul (p := (2 : ℝ≥0)) finrank_real_lt_two u' v') finrank_real_lt_two =
      realLineEval (W1p.mul (p := (2 : ℝ≥0)) finrank_real_lt_two u v) :=
    morreyRepresentative_eq_realLineEval (W1p.mul (p := (2 : ℝ≥0)) finrank_real_lt_two u v)
  rw [← huv, W1p.morreyRepresentative_mul, Pi.mul_apply, hu, hv]

/-- Sharp Banach-algebra product bound
$\|u v\|_{H^1(\mathbb{R})} \le \sqrt{2} \|u\|_{H^1(\mathbb{R})} \|v\|_{H^1(\mathbb{R})}$ on
$H^1(\mathbb{R})$. -/
theorem norm_mul_le_sqrt_two (u v : W1p (volume : Measure ℝ) ⊤ 2) :
    ‖W1p.mul (p := (2 : ℝ≥0)) (by simp) u v‖ ≤ Real.sqrt 2 * ‖u‖ * ‖v‖ := by
  let u' : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) := u
  let v' : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) := v
  have hu : W1p.morreyRepresentative (p := (2 : ℝ≥0)) u' finrank_real_lt_two = realLineEval u :=
    morreyRepresentative_eq_realLineEval u
  have hv_rep : W1p.morreyRepresentative (p := (2 : ℝ≥0)) v' finrank_real_lt_two = realLineEval v :=
    morreyRepresentative_eq_realLineEval v
  have hval : ‖W1p.value (W1p.mul (p := (2 : ℝ≥0)) finrank_real_lt_two u' v')‖ ≤
      (Real.sqrt 2)⁻¹ * ‖u‖ * ‖W1p.value v‖ := by
    have hae : (W1p.value (W1p.mul (p := (2 : ℝ≥0)) finrank_real_lt_two u' v') : ℝ → ℝ) =ᵐ[
          volume.restrict (⊤ : Opens ℝ)]
        fun x ↦ realLineEval u x * W1p.value v x := by
      filter_upwards [(W1p.value_mul_ae (p := (2 : ℝ≥0)) finrank_real_lt_two u' v').filter_mono
          (ae_mono restrict_top_volume_eq.le),
        (value_ae_eq_realLineEval v).filter_mono (ae_mono restrict_top_volume_eq.le)] with x hmul hv
      rw [hmul, hu, hv_rep, hv]
    have hpt : ∀ᵐ x ∂volume.restrict (⊤ : Opens ℝ),
        ‖W1p.value (W1p.mul (p := (2 : ℝ≥0)) finrank_real_lt_two u' v') x‖ ≤
          ‖(((Real.sqrt 2)⁻¹ * ‖u‖) • (W1p.value v : ℝ → ℝ)) x‖ := by
      filter_upwards [hae] with x hx
      simp only [Pi.smul_apply, smul_eq_mul, hx, norm_mul, Real.norm_eq_abs, abs_norm,
        abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg 2))]
      exact mul_le_mul_of_nonneg_right (abs_realLineEval_le_inv_sqrt_two_mul_norm u x)
        (abs_nonneg _)
    have hm_lhs : AEStronglyMeasurable
        (W1p.value (W1p.mul (p := (2 : ℝ≥0)) finrank_real_lt_two u' v') : ℝ → ℝ)
        (volume.restrict (⊤ : Opens ℝ)) := Lp.aestronglyMeasurable _
    have he := eLpNorm_mono_ae (p := 2) hm_lhs hpt
    rw [eLpNorm_const_smul ((Real.sqrt 2)⁻¹ * ‖u‖) (W1p.value v : ℝ → ℝ) 2
        (volume.restrict (⊤ : Opens ℝ)),
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity),
      ← Lp.eNorm_def, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)] at he
    rw [Lp.norm_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hgrad : ‖W1p.gradient (W1p.mul (p := (2 : ℝ≥0)) finrank_real_lt_two u' v')‖ ≤
      (Real.sqrt 2)⁻¹ * ‖u‖ * ‖W1p.gradient v‖ + (Real.sqrt 2)⁻¹ * ‖v‖ * ‖W1p.gradient u‖ := by
    have hterm : ∀ a b : W1p (volume : Measure ℝ) ⊤ 2,
        eLpNorm (fun x ↦ realLineEval a x • W1p.gradient b x) 2
          (volume.restrict (⊤ : Opens ℝ)) ≤
          ENNReal.ofReal ((Real.sqrt 2)⁻¹ * ‖a‖ * ‖W1p.gradient b‖) := by
      intro a b
      have hm_ab : AEStronglyMeasurable (fun x ↦ realLineEval a x • W1p.gradient b x)
          (volume.restrict (⊤ : Opens ℝ)) :=
        (continuous_realLineEval a).aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
      have hpt : ∀ᵐ x ∂volume.restrict (⊤ : Opens ℝ),
          ‖realLineEval a x • W1p.gradient b x‖ ≤
            ‖(((Real.sqrt 2)⁻¹ * ‖a‖) • (W1p.gradient b : ℝ → ℝ)) x‖ := by
        refine Eventually.of_forall fun x ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_norm, abs_mul,
          abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg 2))]
        exact mul_le_mul_of_nonneg_right (abs_realLineEval_le_inv_sqrt_two_mul_norm a x)
          (abs_nonneg _)
      have he := eLpNorm_mono_ae (p := 2) hm_ab hpt
      rw [eLpNorm_const_smul ((Real.sqrt 2)⁻¹ * ‖a‖) (W1p.gradient b : ℝ → ℝ) 2
          (volume.restrict (⊤ : Opens ℝ)),
        Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity),
        ← Lp.eNorm_def, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)] at he
      exact he
    have hae : (W1p.gradient (W1p.mul (p := (2 : ℝ≥0)) finrank_real_lt_two u' v') : ℝ → ℝ) =ᵐ[
          volume.restrict (⊤ : Opens ℝ)]
        fun x ↦ realLineEval u x • W1p.gradient v x + realLineEval v x • W1p.gradient u x := by
      filter_upwards [(W1p.gradient_mul_ae (p := (2 : ℝ≥0)) finrank_real_lt_two u' v').filter_mono
          (ae_mono restrict_top_volume_eq.le)] with x hx
      rw [hx, hu, hv_rep]
      rfl
    rw [Lp.norm_def, eLpNorm_congr_ae hae]
    have he : eLpNorm (fun x ↦ realLineEval u x • W1p.gradient v x +
          realLineEval v x • W1p.gradient u x) 2 (volume.restrict (⊤ : Opens ℝ)) ≤
        ENNReal.ofReal
          ((Real.sqrt 2)⁻¹ * ‖u‖ * ‖W1p.gradient v‖ +
            (Real.sqrt 2)⁻¹ * ‖v‖ * ‖W1p.gradient u‖) := by
      calc eLpNorm (fun x ↦ realLineEval u x • W1p.gradient v x +
              realLineEval v x • W1p.gradient u x) 2 (volume.restrict (⊤ : Opens ℝ))
          ≤ eLpNorm (fun x ↦ realLineEval u x • W1p.gradient v x) 2
              (volume.restrict (⊤ : Opens ℝ)) +
            eLpNorm (fun x ↦ realLineEval v x • W1p.gradient u x) 2
              (volume.restrict (⊤ : Opens ℝ)) := eLpNorm_add_le (by norm_num)
        _ ≤ ENNReal.ofReal ((Real.sqrt 2)⁻¹ * ‖u‖ * ‖W1p.gradient v‖) +
              ENNReal.ofReal ((Real.sqrt 2)⁻¹ * ‖v‖ * ‖W1p.gradient u‖) :=
            add_le_add (hterm u v) (hterm v u)
        _ = ENNReal.ofReal ((Real.sqrt 2)⁻¹ * ‖u‖ * ‖W1p.gradient v‖ +
              (Real.sqrt 2)⁻¹ * ‖v‖ * ‖W1p.gradient u‖) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hsq_uv : ‖W1p.mul (p := (2 : ℝ≥0)) finrank_real_lt_two u' v'‖ ^ 2 =
      ‖W1p.value (W1p.mul (p := (2 : ℝ≥0)) finrank_real_lt_two u' v')‖ ^ 2 +
        ‖W1p.gradient (W1p.mul (p := (2 : ℝ≥0)) finrank_real_lt_two u' v')‖ ^ 2 :=
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
      (W1p.mul (p := (2 : ℝ≥0)) finrank_real_lt_two u' v')
  have hsq_u : ‖u‖ ^ 2 = ‖W1p.value u‖ ^ 2 + ‖W1p.gradient u‖ ^ 2 :=
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u
  have hsq_v : ‖v‖ ^ 2 = ‖W1p.value v‖ ^ 2 + ‖W1p.gradient v‖ ^ 2 :=
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq v
  have hinv_sq : ((Real.sqrt 2)⁻¹) ^ 2 = (1 : ℝ) / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hsq2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hval_sq : ‖W1p.value (W1p.mul (p := (2 : ℝ≥0)) finrank_real_lt_two u' v')‖ ^ 2 ≤
      ((1 : ℝ) / 2) * ‖u‖ ^ 2 * ‖W1p.value v‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hval 2
    calc ‖W1p.value (W1p.mul (p := (2 : ℝ≥0)) finrank_real_lt_two u' v')‖ ^ 2
        ≤ ((Real.sqrt 2)⁻¹ * ‖u‖ * ‖W1p.value v‖) ^ 2 := h1
      _ = ((Real.sqrt 2)⁻¹) ^ 2 * ‖u‖ ^ 2 * ‖W1p.value v‖ ^ 2 := by ring
      _ = ((1 : ℝ) / 2) * ‖u‖ ^ 2 * ‖W1p.value v‖ ^ 2 := by rw [hinv_sq]
  have hgrad_sq : ‖W1p.gradient (W1p.mul (p := (2 : ℝ≥0)) finrank_real_lt_two u' v')‖ ^ 2 ≤
      ‖u‖ ^ 2 * ‖W1p.gradient v‖ ^ 2 + ‖v‖ ^ 2 * ‖W1p.gradient u‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hgrad 2
    have h2 : ((Real.sqrt 2)⁻¹ * ‖u‖ * ‖W1p.gradient v‖ +
        (Real.sqrt 2)⁻¹ * ‖v‖ * ‖W1p.gradient u‖) ^ 2 ≤
        2 * ((Real.sqrt 2)⁻¹ * ‖u‖ * ‖W1p.gradient v‖) ^ 2 +
          2 * ((Real.sqrt 2)⁻¹ * ‖v‖ * ‖W1p.gradient u‖) ^ 2 := by
      nlinarith [sq_nonneg ((Real.sqrt 2)⁻¹ * ‖u‖ * ‖W1p.gradient v‖ -
        (Real.sqrt 2)⁻¹ * ‖v‖ * ‖W1p.gradient u‖)]
    calc ‖W1p.gradient (W1p.mul (p := (2 : ℝ≥0)) finrank_real_lt_two u' v')‖ ^ 2
        ≤ 2 * ((Real.sqrt 2)⁻¹ * ‖u‖ * ‖W1p.gradient v‖) ^ 2 +
            2 * ((Real.sqrt 2)⁻¹ * ‖v‖ * ‖W1p.gradient u‖) ^ 2 := h1.trans h2
      _ = 2 * ((Real.sqrt 2)⁻¹) ^ 2 * ‖u‖ ^ 2 * ‖W1p.gradient v‖ ^ 2 +
            2 * ((Real.sqrt 2)⁻¹) ^ 2 * ‖v‖ ^ 2 * ‖W1p.gradient u‖ ^ 2 := by ring
      _ = ‖u‖ ^ 2 * ‖W1p.gradient v‖ ^ 2 + ‖v‖ ^ 2 * ‖W1p.gradient u‖ ^ 2 := by
          rw [hinv_sq]; ring
  have hnorm_sq : ‖W1p.mul (p := (2 : ℝ≥0)) finrank_real_lt_two u' v'‖ ^ 2 ≤
      (Real.sqrt 2 * ‖u‖ * ‖v‖) ^ 2 := by
    have htarget : (Real.sqrt 2 * ‖u‖ * ‖v‖) ^ 2 = 2 * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
      calc (Real.sqrt 2 * ‖u‖ * ‖v‖) ^ 2 = (Real.sqrt 2) ^ 2 * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by ring
        _ = 2 * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by rw [hsq2]
    rw [htarget]
    nlinarith [sq_nonneg ‖W1p.value u‖, sq_nonneg ‖W1p.gradient u‖,
      sq_nonneg ‖W1p.value v‖, sq_nonneg ‖W1p.gradient v‖]
  nlinarith [norm_nonneg (W1p.mul (p := (2 : ℝ≥0)) finrank_real_lt_two u' v'),
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg u)) (norm_nonneg v)]

/-- The bilinear multiplication operator on $H^1(\mathbb{R})$ is nonzero. -/
theorem mulL_real_ne_zero :
    W1p.mulL (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) (by simp) ≠ 0 := by
  intro h0
  let e : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) := realLineExp 0 1 zero_lt_one
  have h1 : realLineEval
      (W1p.mulL (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) finrank_real_lt_two e e) 0 = 1 := by
    rw [W1p.mulL_apply, realLineEval_mul, realLineEval_realLineExp]
    norm_num
  have h2 : realLineEval
      (W1p.mulL (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) finrank_real_lt_two e e) 0 = 0 := by
    rw [h0]
    simp only [zero_apply]
    exact realLineEval_zero 0
  linarith

/-- The operator norm of `W1p.mulL` on $H^1(\mathbb{R})$ is strictly positive. -/
theorem opNorm_mulL_real_pos :
    0 < ‖W1p.mulL (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) (by simp)‖ :=
  norm_pos_iff.mpr mulL_real_ne_zero

/-- The operator norm of `W1p.mulL` on $H^1(\mathbb{R})$ is at most $\sqrt{2}$. -/
theorem opNorm_mulL_real_le_sqrt_two :
    ‖W1p.mulL (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) (by simp)‖ ≤ Real.sqrt 2 :=
  ContinuousLinearMap.opNorm_le_bound₂ _ (Real.sqrt_nonneg 2) fun u v ↦ by
    rw [W1p.mulL_apply]
    exact norm_mul_le_sqrt_two u v

/-! ### Section 2: $W^{1,1}(\mathbb{R})$ Sum Norm and Young--Sobolev Convolution -/

/-- The sum norm
$\|K\|_{W^{1,1}(\mathbb{R})} = \|K\|_{L^1(\mathbb{R})} + \|K'\|_{L^1(\mathbb{R})}$ on
$W^{1,1}(\mathbb{R})$. -/
@[expose] def w1SumNorm (K : W1p (volume : Measure ℝ) ⊤ 1) : ℝ :=
  ‖W1p.value K‖ + ‖W1p.gradient K‖

/-- Definitional unfolding of `TauCeti.W1p.w1SumNorm`. -/
theorem w1SumNorm_def (K : W1p (volume : Measure ℝ) ⊤ 1) :
    w1SumNorm K = ‖W1p.value K‖ + ‖W1p.gradient K‖ := rfl

/-- The $W^{1,1}(\mathbb{R})$ sum norm is nonnegative. -/
theorem w1SumNorm_nonneg (K : W1p (volume : Measure ℝ) ⊤ 1) : 0 ≤ w1SumNorm K :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

/-- The $W^{1,1}(\mathbb{R})$ sum norm is strictly positive if and only if $K \ne 0$. -/
theorem w1SumNorm_pos_iff (K : W1p (volume : Measure ℝ) ⊤ 1) : 0 < w1SumNorm K ↔ K ≠ 0 := by
  constructor
  · intro hpos h0
    subst h0
    have hv : W1p.value (0 : W1p (volume : Measure ℝ) ⊤ 1) = 0 := map_zero W1p.value
    have hg : W1p.gradient (0 : W1p (volume : Measure ℝ) ⊤ 1) = 0 := map_zero W1p.gradient
    simp [w1SumNorm, hv, hg] at hpos
  · intro hne
    refine lt_of_le_of_ne (w1SumNorm_nonneg K) (fun h0 ↦ hne ?_)
    have hsum : ‖W1p.value K‖ + ‖W1p.gradient K‖ = 0 := h0.symm
    have hv0 : W1p.value K = 0 := norm_eq_zero.1 (by
      linarith [norm_nonneg (W1p.value K), norm_nonneg (W1p.gradient K)])
    have hg0 : W1p.gradient K = 0 := norm_eq_zero.1 (by
      linarith [norm_nonneg (W1p.value K), norm_nonneg (W1p.gradient K)])
    have hvz : W1p.value (0 : W1p (volume : Measure ℝ) ⊤ 1) = 0 := map_zero W1p.value
    have hgz : W1p.gradient (0 : W1p (volume : Measure ℝ) ⊤ 1) = 0 := map_zero W1p.gradient
    exact W1p.ext (hv0.trans hvz.symm) (hg0.trans hgz.symm)

private lemma integral_norm_lp_one_eq_norm {F : Type*} [NormedAddCommGroup F]
    (f : Lp F 1 (volume.restrict (⊤ : Opens ℝ))) :
    ∫ x : ℝ, ‖f x‖ = ‖f‖ := by
  have h := Lp.integral_norm_rpow_eq_norm_rpow (by norm_num : (1 : ℝ≥0∞) ≠ 0)
    ENNReal.one_ne_top f
  simp only [ENNReal.toReal_one, Real.rpow_one, Opens.coe_top, Measure.restrict_univ] at h
  exact h

private lemma integrable_lp_one_top (f : Lp ℝ 1 (volume.restrict (⊤ : Opens ℝ))) :
    Integrable (f : ℝ → ℝ) volume :=
  memLp_one_iff_integrable.mp ((Lp.memLp f).mono_measure restrict_top_volume_eq.ge)

/-- Every $K \in W^{1,1}(\mathbb{R})$ admits a continuous representative $\widetilde{K}$ bounded
uniformly by $\|K'\|_{L^1(\mathbb{R})}$ (and hence lying in $L^\infty(\mathbb{R})$ and
$L^2(\mathbb{R})$). -/
theorem exists_continuous_ae_eq_of_w11 (K : W1p (volume : Measure ℝ) ⊤ 1) :
    ∃ K₀ : ℝ → ℝ, Continuous K₀ ∧ (W1p.value K : ℝ → ℝ) =ᵐ[volume] K₀ ∧
      (∀ x : ℝ, |K₀ x| ≤ ‖W1p.gradient K‖) ∧ MemLp K₀ 2 volume := by
  have hline : HasWeakLineDerivOn volume ⊤ (W1p.value K : ℝ → ℝ) (W1p.gradient K : ℝ → ℝ) 1 := by
    refine ((W1p.hasWeakFDerivOn K).hasWeakLineDerivOn (1 : ℝ)).congr_ae_deriv ?_
    exact Eventually.of_forall fun x ↦ by simp [innerSL_apply_apply]
  obtain ⟨c, hc⟩ := hline.exists_ae_eq_add_intervalIntegral_top 0
  let K₀ : ℝ → ℝ := fun x ↦ c + ∫ s in (0 : ℝ)..x, (W1p.gradient K : ℝ → ℝ) s
  have hg_int : Integrable (W1p.gradient K : ℝ → ℝ) volume :=
    integrable_lp_one_top (W1p.gradient K)
  have hcont : Continuous K₀ :=
    continuous_const.add
      (intervalIntegral.continuous_primitive (fun _ _ ↦ hg_int.intervalIntegrable) 0)
  have hk_int : Integrable K₀ volume :=
    (integrable_lp_one_top (W1p.value K)).congr hc
  have hbound : ∀ x : ℝ, |K₀ x| ≤ ‖W1p.gradient K‖ := by
    intro x
    by_contra! hgt
    set ε : ℝ := (|K₀ x| - ‖W1p.gradient K‖) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((∫ t : ℝ, |K₀ t|) / ε)
    have hex : ∃ y ∈ Ioo x (x + N + 1), |K₀ y| < ε := by
      by_contra! hall
      have hset : ∫ t in Ioo x (x + N + 1), ε ≤ ∫ t in Ioo x (x + N + 1), |K₀ t| := by
        refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
          hk_int.abs.integrableOn measurableSet_Ioo fun t ht ↦ hall t ht
      rw [setIntegral_const, Measure.real, Real.volume_Ioo] at hset
      have hlen : x + N + 1 - x = (N : ℝ) + 1 := by ring
      rw [hlen, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hset
      have hle_tot := hset.trans (setIntegral_le_integral hk_int.abs
        (Eventually.of_forall fun _ ↦ abs_nonneg _))
      have hlt := (div_lt_iff₀ hε).1 hN
      nlinarith
    obtain ⟨y, _, hKy⟩ := hex
    have hdiff : K₀ x - K₀ y = ∫ s in y..x, (W1p.gradient K : ℝ → ℝ) s := by
      dsimp [K₀]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_int.intervalIntegrable (a := 0) (b := y))
        (hg_int.intervalIntegrable (a := y) (b := x))]
      ring
    have hint_le : |∫ s in y..x, (W1p.gradient K : ℝ → ℝ) s| ≤ ‖W1p.gradient K‖ := by
      rw [← Real.norm_eq_abs]
      calc ‖∫ s in y..x, (W1p.gradient K : ℝ → ℝ) s‖
          ≤ ∫ s in Ι y x, ‖(W1p.gradient K : ℝ → ℝ) s‖ :=
            intervalIntegral.norm_integral_le_integral_norm_uIoc
        _ ≤ ∫ s : ℝ, ‖(W1p.gradient K : ℝ → ℝ) s‖ :=
            setIntegral_le_integral hg_int.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
        _ = ‖W1p.gradient K‖ := integral_norm_lp_one_eq_norm (W1p.gradient K)
    have htri : |K₀ x| ≤ |K₀ x - K₀ y| + |K₀ y| := by
      simpa [sub_add_cancel] using abs_add_le (K₀ x - K₀ y) (K₀ y)
    rw [hdiff] at htri
    dsimp [ε] at hKy
    linarith
  have hmem2 : MemLp K₀ 2 volume := by
    refine (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).2 ?_
    refine (hk_int.abs.const_mul ‖W1p.gradient K‖).mono'
      (hcont.pow 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow, sq]
    exact mul_le_mul_of_nonneg_right (hbound x) (abs_nonneg _)
  exact ⟨K₀, hcont, hc, hbound, hmem2⟩

/-- For any $K \in W^{1,1}(\mathbb{R})$, $f \in L^2(\mathbb{R})$, and $x \in \mathbb{R}$, the
product $y \mapsto K(x - y) f(y)$ is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_w11_sub_mul_lp2 (K : W1p (volume : Measure ℝ) ⊤ 1)
    (f : Lp ℝ 2 (volume : Measure ℝ)) (x : ℝ) :
    Integrable (fun y : ℝ ↦ W1p.value K (x - y) * f y) volume := by
  obtain ⟨K₀, _, hK_ae, _, hK_mem2⟩ := exists_continuous_ae_eq_of_w11 K
  have hmp : MeasurePreserving (fun y : ℝ ↦ x - y) volume volume := by
    have hneg : MeasurePreserving (fun y : ℝ ↦ -y) volume volume :=
      Measure.measurePreserving_neg (volume : Measure ℝ)
    have hadd : MeasurePreserving (fun y : ℝ ↦ x + y) volume volume :=
      measurePreserving_add_left (volume : Measure ℝ) x
    have hcomp : MeasurePreserving ((fun y : ℝ ↦ x + y) ∘ (fun y : ℝ ↦ -y)) volume volume :=
      hadd.comp hneg
    simpa [Function.comp_def, sub_eq_add_neg] using hcomp
  have hK_shift : MemLp (fun y : ℝ ↦ W1p.value K (x - y)) 2 volume :=
    (hK_mem2.comp_measurePreserving hmp).ae_eq
      (EventuallyEq.symm (hmp.quasiMeasurePreserving.ae hK_ae))
  exact hK_shift.integrable_mul (Lp.memLp f)

private lemma memLp_two_conv_of_lp_one (k : Lp ℝ 1 (volume.restrict (⊤ : Opens ℝ)))
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    MemLp ((k : ℝ → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (f : ℝ → ℝ)) 2 volume ∧
    eLpNorm ((k : ℝ → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (f : ℝ → ℝ)) 2 volume ≤
      ENNReal.ofReal (‖k‖ * ‖f‖) := by
  have hk_asm : AEStronglyMeasurable (k : ℝ → ℝ) volume :=
    (integrable_lp_one_top k).aestronglyMeasurable
  have hf_asm : AEStronglyMeasurable (f : ℝ → ℝ) volume := Lp.aestronglyMeasurable f
  have hyoung := MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.mul ℝ ℝ) hk_asm hf_asm
    (p := 2) (by norm_num)
  have hL : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ by simp [norm_mul])
  have hk_enorm : eLpNorm (k : ℝ → ℝ) 1 volume = ENNReal.ofReal ‖k‖ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hk_asm, ← integral_norm_lp_one_eq_norm k,
      ofReal_integral_eq_lintegral_ofReal (integrable_lp_one_top k).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [ofReal_norm]
  have hf_enorm : eLpNorm (f : ℝ → ℝ) 2 volume = ENNReal.ofReal ‖f‖ := by
    rw [← Lp.eNorm_def, ofReal_norm]
  have he : eLpNorm ((k : ℝ → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (f : ℝ → ℝ)) 2 volume ≤
      ENNReal.ofReal (‖k‖ * ‖f‖) := by
    calc eLpNorm ((k : ℝ → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (f : ℝ → ℝ)) 2 volume
        ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * eLpNorm (k : ℝ → ℝ) 1 volume *
            eLpNorm (f : ℝ → ℝ) 2 volume := hyoung
      _ ≤ 1 * ENNReal.ofReal ‖k‖ * ENNReal.ofReal ‖f‖ := by
          rw [hk_enorm, hf_enorm]
          exact mul_le_mul_left (mul_le_mul_left hL _) _
      _ = ENNReal.ofReal (‖k‖ * ‖f‖) := by
          rw [one_mul, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ⟨(memLp_iff_eLpNorm_of_pos (by norm_num)).mpr (lt_of_le_of_lt he ENNReal.ofReal_lt_top), he⟩

private lemma quasiMeasurePreserving_prod_sub :
    QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.1 - p.2) (volume.prod volume) volume := by
  refine ⟨(measurable_fst.sub measurable_snd).aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s _ hvol ↦ ?_⟩
  let f : ℝ × ℝ → ℝ := fun p ↦ p.1 - p.2
  have hf_meas : Measurable f := measurable_fst.sub measurable_snd
  have hms : MeasurableSet (f ⁻¹' toMeasurable (volume : Measure ℝ) s) :=
    hf_meas (measurableSet_toMeasurable (volume : Measure ℝ) s)
  change (Measure.map f (volume.prod volume)) s = 0
  have hle : (Measure.map f (volume.prod volume)) s ≤
      (Measure.map f (volume.prod volume)) (toMeasurable (volume : Measure ℝ) s) :=
    measure_mono (subset_toMeasurable (volume : Measure ℝ) s)
  rw [Measure.map_apply hf_meas (measurableSet_toMeasurable (volume : Measure ℝ) s),
    Measure.prod_apply_symm hms] at hle
  have hzero : (∫⁻ y : ℝ, (volume : Measure ℝ)
      ((fun x : ℝ ↦ (x, y)) ⁻¹' (f ⁻¹' toMeasurable (volume : Measure ℝ) s))) = 0 := by
    have hfun : (fun y : ℝ ↦ (volume : Measure ℝ)
        ((fun x : ℝ ↦ (x, y)) ⁻¹' (f ⁻¹' toMeasurable (volume : Measure ℝ) s))) = fun _ ↦ 0 := by
      ext y
      have hsec : ((fun x : ℝ ↦ (x, y)) ⁻¹' (f ⁻¹' toMeasurable (volume : Measure ℝ) s)) =
          (· - y) ⁻¹' toMeasurable (volume : Measure ℝ) s := rfl
      rw [hsec, (measurePreserving_sub_right (volume : Measure ℝ) y).measure_preimage
        (measurableSet_toMeasurable (volume : Measure ℝ) s).nullMeasurableSet,
        measure_toMeasurable, hvol]
    rw [hfun, lintegral_zero]
  rw [hzero] at hle
  exact nonpos_iff_eq_zero.mp hle

private lemma quasiMeasurePreserving_prod_add :
    QuasiMeasurePreserving (fun q : ℝ × ℝ ↦ q.1 + q.2) (volume.prod volume) volume := by
  refine ⟨(measurable_fst.add measurable_snd).aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s _ hvol ↦ ?_⟩
  let f : ℝ × ℝ → ℝ := fun q ↦ q.1 + q.2
  have hf_meas : Measurable f := measurable_fst.add measurable_snd
  have hms : MeasurableSet (f ⁻¹' toMeasurable (volume : Measure ℝ) s) :=
    hf_meas (measurableSet_toMeasurable (volume : Measure ℝ) s)
  change (Measure.map f (volume.prod volume)) s = 0
  have hle : (Measure.map f (volume.prod volume)) s ≤
      (Measure.map f (volume.prod volume)) (toMeasurable (volume : Measure ℝ) s) :=
    measure_mono (subset_toMeasurable (volume : Measure ℝ) s)
  rw [Measure.map_apply hf_meas (measurableSet_toMeasurable (volume : Measure ℝ) s),
    Measure.prod_apply hms] at hle
  have hzero : (∫⁻ t : ℝ, (volume : Measure ℝ)
      (Prod.mk t ⁻¹' (f ⁻¹' toMeasurable (volume : Measure ℝ) s))) = 0 := by
    have hfun : (fun t : ℝ ↦ (volume : Measure ℝ)
        (Prod.mk t ⁻¹' (f ⁻¹' toMeasurable (volume : Measure ℝ) s))) = fun _ ↦ 0 := by
      ext t
      have hsec : Prod.mk t ⁻¹' (f ⁻¹' toMeasurable (volume : Measure ℝ) s) =
          (t + ·) ⁻¹' toMeasurable (volume : Measure ℝ) s := rfl
      rw [hsec, (measurePreserving_add_left (volume : Measure ℝ) t).measure_preimage
        (measurableSet_toMeasurable (volume : Measure ℝ) s).nullMeasurableSet,
        measure_toMeasurable, hvol]
    rw [hfun, lintegral_zero]
  rw [hzero] at hle
  exact nonpos_iff_eq_zero.mp hle

private lemma lintegral_enorm_rpow_two_rpow_half {g : ℝ → ℝ} (hg : MemLp g 2 volume) :
    (∫⁻ x : ℝ, ‖g x‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) = eLpNorm g 2 volume := by
  have h1 : ∫ x : ℝ, ‖(hg.toLp g) x‖ ^ (2 : ℝ) = ‖hg.toLp g‖ ^ (2 : ℝ) := by
    have h := Lp.integral_norm_rpow_eq_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      ENNReal.ofNat_ne_top (hg.toLp g)
    simpa using h
  have h2 : ∫ x : ℝ, ‖g x‖ ^ (2 : ℝ) = ‖hg.toLp g‖ ^ (2 : ℝ) := by
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
  have hint_sq : Integrable (fun x : ℝ ↦ ‖g x‖ ^ (2 : ℝ)) volume := by
    simpa [Real.rpow_two] using (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  have h3 : ENNReal.ofReal (∫ x : ℝ, ‖g x‖ ^ (2 : ℝ)) = ∫⁻ x : ℝ, ‖g x‖ₑ ^ (2 : ℝ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_sq
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), ofReal_norm]
  calc (∫⁻ x : ℝ, ‖g x‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)
      = ENNReal.ofReal (‖hg.toLp g‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by rw [← h3, h2]
    _ = ENNReal.ofReal ((‖hg.toLp g‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) :=
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) (2 : ℝ))
          (by norm_num : (0 : ℝ) ≤ 1 / 2)
    _ = ENNReal.ofReal ‖hg.toLp g‖ := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (by norm_num), Real.rpow_one]
    _ = eLpNorm (hg.toLp g : ℝ → ℝ) 2 volume := by rw [← Lp.eNorm_def, ofReal_norm]
    _ = eLpNorm g 2 volume := eLpNorm_congr_ae hg.coeFn_toLp

private lemma integrable_prod_testFunction_mul_conv
    (ψ : ℝ → ℝ) (hψc : Continuous ψ) (hψs : HasCompactSupport ψ)
    (k : ℝ → ℝ) (hk : Integrable k volume)
    (f : ℝ → ℝ) (hf : MemLp f 2 volume) :
    Integrable (fun p : ℝ × ℝ ↦ ψ p.1 * (k p.2 * f (p.1 - p.2))) (volume.prod volume) := by
  have hψ2 : MemLp ψ 2 volume := hψc.memLp_of_hasCompactSupport hψs
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ψ p.1 * (k p.2 * f (p.1 - p.2)))
      (volume.prod volume) :=
    ((hψc.measurable.comp measurable_fst).aestronglyMeasurable).mul
      ((hk.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
        (hf.aestronglyMeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_prod_sub))
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.eNorm]
  have hinner : ∀ t : ℝ,
      ∫⁻ x : ℝ, ‖ψ x * (k t * f (x - t))‖ₑ ≤
        ‖k t‖ₑ * (eLpNorm ψ 2 volume * eLpNorm f 2 volume) := by
    intro t
    have hft : MemLp (fun x : ℝ ↦ f (x - t)) 2 volume :=
      hf.comp_measurePreserving (measurePreserving_sub_right volume t)
    have hft_norm : eLpNorm (fun x : ℝ ↦ f (x - t)) 2 volume = eLpNorm f 2 volume :=
      eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (measurePreserving_sub_right volume t)
    have hcs : ∫⁻ x : ℝ, ‖ψ x‖ₑ * ‖f (x - t)‖ₑ ≤ eLpNorm ψ 2 volume * eLpNorm f 2 volume := by
      have hpq : (2 : ℝ).HolderConjugate 2 :=
        Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
      have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume
        hpq hψ2.aestronglyMeasurable.eNorm hft.aestronglyMeasurable.eNorm
      rw [lintegral_enorm_rpow_two_rpow_half hψ2, lintegral_enorm_rpow_two_rpow_half hft,
        hft_norm] at h1
      exact h1
    calc ∫⁻ x : ℝ, ‖ψ x * (k t * f (x - t))‖ₑ
        = ∫⁻ x : ℝ, ‖k t‖ₑ * (‖ψ x‖ₑ * ‖f (x - t)‖ₑ) := by
            refine lintegral_congr fun x ↦ ?_
            rw [eNorm_mul, eNorm_mul]
            ring
      _ = ‖k t‖ₑ * ∫⁻ x : ℝ, ‖ψ x‖ₑ * ‖f (x - t)‖ₑ :=
            lintegral_const_mul'' _ (hψ2.aestronglyMeasurable.eNorm.mul
              hft.aestronglyMeasurable.eNorm)
      _ ≤ ‖k t‖ₑ * (eLpNorm ψ 2 volume * eLpNorm f 2 volume) :=
            mul_le_mul_right hcs _
  calc ∫⁻ t : ℝ, ∫⁻ x : ℝ, ‖ψ x * (k t * f (x - t))‖ₑ
      ≤ ∫⁻ t : ℝ, ‖k t‖ₑ * (eLpNorm ψ 2 volume * eLpNorm f 2 volume) :=
          lintegral_mono hinner
    _ = (∫⁻ t : ℝ, ‖k t‖ₑ) * (eLpNorm ψ 2 volume * eLpNorm f 2 volume) :=
          lintegral_mul_const'' _ hk.aestronglyMeasurable.eNorm
    _ < ⊤ := ENNReal.mul_lt_top hk.hasFiniteIntegral
          (ENNReal.mul_lt_top hψ2.eLpNorm_lt_top hf.eLpNorm_lt_top)

private lemma integrable_prod_testFunction_add_mul
    (ψ : ℝ → ℝ) (hψc : Continuous ψ) (hψs : HasCompactSupport ψ)
    (k : ℝ → ℝ) (hk : Integrable k volume)
    (f : ℝ → ℝ) (hf : MemLp f 2 volume) :
    Integrable (fun q : ℝ × ℝ ↦ f q.2 * (ψ (q.1 + q.2) * k q.1)) (volume.prod volume) := by
  have hψ2 : MemLp ψ 2 volume := hψc.memLp_of_hasCompactSupport hψs
  have hmeas : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ f q.2 * (ψ (q.1 + q.2) * k q.1))
      (volume.prod volume) :=
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      (((hψc.measurable.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable).mul
        (hk.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst))
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hmeas.eNorm]
  have hinner : ∀ t : ℝ,
      ∫⁻ y : ℝ, ‖f y * (ψ (t + y) * k t)‖ₑ ≤
        ‖k t‖ₑ * (eLpNorm f 2 volume * eLpNorm ψ 2 volume) := by
    intro t
    have hψt : MemLp (fun y : ℝ ↦ ψ (t + y)) 2 volume :=
      hψ2.comp_measurePreserving (measurePreserving_add_left volume t)
    have hψt_norm : eLpNorm (fun y : ℝ ↦ ψ (t + y)) 2 volume = eLpNorm ψ 2 volume :=
      eLpNorm_comp_measurePreserving hψ2.aestronglyMeasurable (measurePreserving_add_left volume t)
    have hcs : ∫⁻ y : ℝ, ‖f y‖ₑ * ‖ψ (t + y)‖ₑ ≤ eLpNorm f 2 volume * eLpNorm ψ 2 volume := by
      have hpq : (2 : ℝ).HolderConjugate 2 :=
        Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
      have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume
        hpq hf.aestronglyMeasurable.eNorm hψt.aestronglyMeasurable.eNorm
      rw [lintegral_enorm_rpow_two_rpow_half hf, lintegral_enorm_rpow_two_rpow_half hψt,
        hψt_norm] at h1
      exact h1
    calc ∫⁻ y : ℝ, ‖f y * (ψ (t + y) * k t)‖ₑ
        = ∫⁻ y : ℝ, ‖k t‖ₑ * (‖f y‖ₑ * ‖ψ (t + y)‖ₑ) := by
            refine lintegral_congr fun y ↦ ?_
            rw [eNorm_mul, eNorm_mul]
            ring
      _ = ‖k t‖ₑ * ∫⁻ y : ℝ, ‖f y‖ₑ * ‖ψ (t + y)‖ₑ :=
            lintegral_const_mul'' _ (hf.aestronglyMeasurable.eNorm.mul
              hψt.aestronglyMeasurable.eNorm)
      _ ≤ ‖k t‖ₑ * (eLpNorm f 2 volume * eLpNorm ψ 2 volume) :=
            mul_le_mul_right hcs _
  calc ∫⁻ t : ℝ, ∫⁻ y : ℝ, ‖f y * (ψ (t + y) * k t)‖ₑ
      ≤ ∫⁻ t : ℝ, ‖k t‖ₑ * (eLpNorm f 2 volume * eLpNorm ψ 2 volume) :=
          lintegral_mono hinner
    _ = (∫⁻ t : ℝ, ‖k t‖ₑ) * (eLpNorm f 2 volume * eLpNorm ψ 2 volume) :=
          lintegral_mul_const'' _ hk.aestronglyMeasurable.eNorm
    _ < ⊤ := ENNReal.mul_lt_top hk.hasFiniteIntegral
          (ENNReal.mul_lt_top hf.eLpNorm_lt_top hψ2.eLpNorm_lt_top)

private lemma hasWeakFDerivOn_w11_conv_l2 (K : W1p (volume : Measure ℝ) ⊤ 1)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    HasWeakFDerivOn volume ⊤
      ((W1p.value K : ℝ → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (f : ℝ → ℝ))
      (fun x : ℝ ↦ innerSL ℝ
        (((W1p.gradient K : ℝ → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (f : ℝ → ℝ)) x)) := by
  have hk_int : Integrable (W1p.value K : ℝ → ℝ) volume :=
    integrable_lp_one_top (W1p.value K)
  have hdk_int : Integrable (W1p.gradient K : ℝ → ℝ) volume :=
    integrable_lp_one_top (W1p.gradient K)
  have hv_mem := (memLp_two_conv_of_lp_one (W1p.value K) f).1
  have hg_mem := (memLp_two_conv_of_lp_one (W1p.gradient K) f).1
  have hK_line : HasWeakLineDerivOn volume ⊤ (W1p.value K : ℝ → ℝ) (W1p.gradient K : ℝ → ℝ) 1 := by
    refine ((W1p.hasWeakFDerivOn K).hasWeakLineDerivOn (1 : ℝ)).congr_ae_deriv ?_
    exact Eventually.of_forall fun x ↦ by simp [innerSL_apply_apply]
  have hline : HasWeakLineDerivOn volume ⊤
      ((W1p.value K : ℝ → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (f : ℝ → ℝ))
      ((W1p.gradient K : ℝ → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (f : ℝ → ℝ)) 1 := by
    refine hasWeakLineDerivOn_iff_testFunction.mpr
      ⟨inferInstance, (hv_mem.locallyIntegrable (by norm_num)).locallyIntegrableOn _,
        (hg_mem.locallyIntegrable (by norm_num)).locallyIntegrableOn _, fun φ ↦ ?_⟩
    have hφc : Continuous (φ : ℝ → ℝ) := φ.contDiff.continuous
    have hφs : HasCompactSupport (φ : ℝ → ℝ) := φ.hasCompactSupport
    have hd : deriv (φ : ℝ → ℝ) = fun x : ℝ ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1 :=
      funext fun _ ↦ TauCeti.lineDeriv_one.symm
    have hφ'c : Continuous (fun x : ℝ ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1) :=
      hd ▸ φ.contDiff.continuous_deriv (WithTop.coe_le_coe.mpr le_top)
    have hφ's : HasCompactSupport (fun x : ℝ ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1) :=
      hd ▸ hφs.deriv
    have hp1 := integrable_prod_testFunction_mul_conv
      (fun x : ℝ ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1) hφ'c hφ's
      (W1p.value K : ℝ → ℝ) hk_int (f : ℝ → ℝ) (Lp.memLp f)
    have hp2 := integrable_prod_testFunction_mul_conv
      (φ : ℝ → ℝ) hφc hφs (W1p.gradient K : ℝ → ℝ) hdk_int (f : ℝ → ℝ) (Lp.memLp f)
    have hp1' := integrable_prod_testFunction_add_mul
      (fun x : ℝ ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1) hφ'c hφ's
      (W1p.value K : ℝ → ℝ) hk_int (f : ℝ → ℝ) (Lp.memLp f)
    have hp2' := integrable_prod_testFunction_add_mul
      (φ : ℝ → ℝ) hφc hφs (W1p.gradient K : ℝ → ℝ) hdk_int (f : ℝ → ℝ) (Lp.memLp f)
    have hL :
        ∫ x : ℝ, lineDeriv ℝ (φ : ℝ → ℝ) x 1 •
            ((W1p.value K : ℝ → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (f : ℝ → ℝ)) x =
          ∫ y : ℝ, f y *
            ∫ t : ℝ, lineDeriv ℝ (φ : ℝ → ℝ) (t + y) 1 • (W1p.value K : ℝ → ℝ) t := by
      have hrew :
          (fun x : ℝ ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1 •
            ((W1p.value K : ℝ → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (f : ℝ → ℝ)) x) =
          fun x : ℝ ↦ ∫ t : ℝ, lineDeriv ℝ (φ : ℝ → ℝ) x 1 *
            ((W1p.value K : ℝ → ℝ) t * f (x - t)) := by
        ext x
        rw [smul_eq_mul, convolution_def, ← MeasureTheory.integral_const_mul]
        simp [ContinuousLinearMap.mul_apply']
      rw [hrew, MeasureTheory.integral_integral_swap hp1]
      have hshift :
          (∫ t : ℝ, ∫ x : ℝ, lineDeriv ℝ (φ : ℝ → ℝ) x 1 *
            ((W1p.value K : ℝ → ℝ) t * f (x - t))) =
          ∫ t : ℝ, ∫ y : ℝ, f y *
            (lineDeriv ℝ (φ : ℝ → ℝ) (t + y) 1 • (W1p.value K : ℝ → ℝ) t) := by
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only
        have htr := integral_add_right_eq_self (μ := volume)
          (fun x : ℝ ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1 * ((W1p.value K : ℝ → ℝ) t * f (x - t))) t
        rw [← htr]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        simp only [add_sub_cancel_right, smul_eq_mul]
        ring_nf
      rw [hshift, MeasureTheory.integral_integral_swap hp1']
      exact integral_congr_ae (Eventually.of_forall fun y ↦ MeasureTheory.integral_const_mul _ _)
    have hR :
        ∫ x : ℝ, (φ : ℝ → ℝ) x •
            ((W1p.gradient K : ℝ → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (f : ℝ → ℝ)) x =
          ∫ y : ℝ, f y *
            ∫ t : ℝ, (φ : ℝ → ℝ) (t + y) • (W1p.gradient K : ℝ → ℝ) t := by
      have hrew :
          (fun x : ℝ ↦ (φ : ℝ → ℝ) x •
            ((W1p.gradient K : ℝ → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (f : ℝ → ℝ)) x) =
          fun x : ℝ ↦ ∫ t : ℝ, (φ : ℝ → ℝ) x *
            ((W1p.gradient K : ℝ → ℝ) t * f (x - t)) := by
        ext x
        rw [smul_eq_mul, convolution_def, ← MeasureTheory.integral_const_mul]
        simp [ContinuousLinearMap.mul_apply']
      rw [hrew, MeasureTheory.integral_integral_swap hp2]
      have hshift :
          (∫ t : ℝ, ∫ x : ℝ, (φ : ℝ → ℝ) x * ((W1p.gradient K : ℝ → ℝ) t * f (x - t))) =
          ∫ t : ℝ, ∫ y : ℝ, f y * ((φ : ℝ → ℝ) (t + y) • (W1p.gradient K : ℝ → ℝ) t) := by
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only
        have htr := integral_add_right_eq_self (μ := volume)
          (fun x : ℝ ↦ (φ : ℝ → ℝ) x * ((W1p.gradient K : ℝ → ℝ) t * f (x - t))) t
        rw [← htr]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        simp only [add_sub_cancel_right, smul_eq_mul]
        ring_nf
      rw [hshift, MeasureTheory.integral_integral_swap hp2']
      exact integral_congr_ae (Eventually.of_forall fun y ↦ MeasureTheory.integral_const_mul _ _)
    have hibp : ∀ y : ℝ,
        (∫ t : ℝ, lineDeriv ℝ (φ : ℝ → ℝ) (t + y) 1 • (W1p.value K : ℝ → ℝ) t) =
          -(∫ t : ℝ, (φ : ℝ → ℝ) (t + y) • (W1p.gradient K : ℝ → ℝ) t) := by
      intro y
      let φy : 𝓓((⊤ : Opens ℝ), ℝ) := translateTestFunction (mapsTo_univ (· + (-y)) _) φ
      have h1 : ∀ t : ℝ, lineDeriv ℝ (φ : ℝ → ℝ) (t + y) 1 =
          lineDeriv ℝ (φy : ℝ → ℝ) t 1 := by
        intro t
        dsimp [φy]
        rw [lineDeriv_translateTestFunction]
        ring_nf
      have h2 : ∀ t : ℝ, (φ : ℝ → ℝ) (t + y) = (φy : ℝ → ℝ) t := by
        intro t
        dsimp [φy]
        rw [translateTestFunction_apply]
        ring_nf
      simp_rw [h1, h2]
      exact hK_line.integral_lineDeriv_smul_eq_neg_integral_smul φy
    rw [hL, hR, ← MeasureTheory.integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [hibp y, mul_neg]
  refine hasWeakFDerivOn_iff.mpr fun v ↦ ?_
  have hv : v = v • (1 : ℝ) := by simp
  rw [hv]
  refine (hline.smul_direction v).congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
  simp [innerSL_apply_apply]

private def w11ConvH1 (K : W1p (volume : Measure ℝ) ⊤ 1) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    W1p (volume : Measure ℝ) ⊤ 2 :=
  let hv := (memLp_two_conv_of_lp_one (W1p.value K) f).1.mono_measure restrict_top_volume_eq.le
  let hg := (memLp_two_conv_of_lp_one (W1p.gradient K) f).1.mono_measure restrict_top_volume_eq.le
  W1p.mk (hv.toLp _) (hg.toLp _)
    (((hasWeakFDerivOn_w11_conv_l2 K f).congr_ae hv.coeFn_toLp.symm).congr_ae_deriv
      (hg.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx]))

private lemma value_w11ConvH1 (K : W1p (volume : Measure ℝ) ⊤ 1)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    W1p.value (w11ConvH1 K f) =
      ((memLp_two_conv_of_lp_one (W1p.value K) f).1.mono_measure restrict_top_volume_eq.le).toLp
        _ :=
  W1p.value_mk _ _ _

private lemma gradient_w11ConvH1 (K : W1p (volume : Measure ℝ) ⊤ 1)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    W1p.gradient (w11ConvH1 K f) =
      ((memLp_two_conv_of_lp_one (W1p.gradient K) f).1.mono_measure restrict_top_volume_eq.le).toLp
        _ :=
  W1p.gradient_mk _ _ _

private lemma value_w11ConvH1_ae (K : W1p (volume : Measure ℝ) ⊤ 1)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (W1p.value (w11ConvH1 K f) : ℝ → ℝ) =ᵐ[volume]
      ((W1p.value K : ℝ → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (f : ℝ → ℝ)) := by
  rw [value_w11ConvH1]
  exact (((memLp_two_conv_of_lp_one (W1p.value K) f).1.mono_measure
    restrict_top_volume_eq.le).coeFn_toLp).filter_mono (ae_mono restrict_top_volume_eq.ge)

private lemma gradient_w11ConvH1_ae (K : W1p (volume : Measure ℝ) ⊤ 1)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (W1p.gradient (w11ConvH1 K f) : ℝ → ℝ) =ᵐ[volume]
      ((W1p.gradient K : ℝ → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (f : ℝ → ℝ)) := by
  rw [gradient_w11ConvH1]
  exact (((memLp_two_conv_of_lp_one (W1p.gradient K) f).1.mono_measure
    restrict_top_volume_eq.le).coeFn_toLp).filter_mono (ae_mono restrict_top_volume_eq.ge)

private lemma norm_w11ConvH1_le (K : W1p (volume : Measure ℝ) ⊤ 1)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖w11ConvH1 K f‖ ≤ w1SumNorm K * ‖f‖ := by
  have hv : ‖W1p.value (w11ConvH1 K f)‖ ≤ ‖W1p.value K‖ * ‖f‖ := by
    let hm := (memLp_two_conv_of_lp_one (W1p.value K) f).1.mono_measure restrict_top_volume_eq.le
    rw [value_w11ConvH1, Lp.norm_def, eLpNorm_congr_ae hm.coeFn_toLp]
    have he : eLpNorm ((W1p.value K : ℝ → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (f : ℝ → ℝ)) 2
        (volume.restrict (⊤ : Opens ℝ)) ≤ ENNReal.ofReal (‖W1p.value K‖ * ‖f‖) := by
      convert (memLp_two_conv_of_lp_one (W1p.value K) f).2 using 1
      exact congrArg
        (fun μ : Measure ℝ ↦
          eLpNorm ((W1p.value K : ℝ → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (f : ℝ → ℝ)) 2 μ)
        restrict_top_volume_eq
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hg : ‖W1p.gradient (w11ConvH1 K f)‖ ≤ ‖W1p.gradient K‖ * ‖f‖ := by
    let hm := (memLp_two_conv_of_lp_one (W1p.gradient K) f).1.mono_measure restrict_top_volume_eq.le
    rw [gradient_w11ConvH1, Lp.norm_def, eLpNorm_congr_ae hm.coeFn_toLp]
    have he : eLpNorm ((W1p.gradient K : ℝ → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          (f : ℝ → ℝ)) 2 (volume.restrict (⊤ : Opens ℝ)) ≤
        ENNReal.ofReal (‖W1p.gradient K‖ * ‖f‖) := by
      convert (memLp_two_conv_of_lp_one (W1p.gradient K) f).2 using 1
      exact congrArg
        (fun μ : Measure ℝ ↦
          eLpNorm ((W1p.gradient K : ℝ → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (f : ℝ → ℝ)) 2 μ)
        restrict_top_volume_eq
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hsum := W1p.norm_le_norm_value_add_norm_gradient (w11ConvH1 K f)
  rw [w1SumNorm_def]
  nlinarith

private lemma measurePreserving_sub_left_vol (x : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ x - t) (volume : Measure ℝ) (volume : Measure ℝ) := by
  have hneg : MeasurePreserving (fun t : ℝ ↦ -t) volume volume :=
    Measure.measurePreserving_neg (volume : Measure ℝ)
  have hadd : MeasurePreserving (fun t : ℝ ↦ x + t) volume volume :=
    measurePreserving_add_left (volume : Measure ℝ) x
  simpa [Function.comp_def, sub_eq_add_neg] using hadd.comp hneg

private lemma integrable_w11_mul_lp2_sub (K : W1p (volume : Measure ℝ) ⊤ 1)
    (f : Lp ℝ 2 (volume : Measure ℝ)) (x : ℝ) :
    Integrable (fun t : ℝ ↦ W1p.value K t * f (x - t)) volume := by
  have h1 := ((measurePreserving_sub_left_vol x).integrable_comp_emb
    (Homeomorph.subLeft x).measurableEmbedding).mpr (integrable_w11_sub_mul_lp2 K f x)
  simpa [Function.comp_def, sub_sub_cancel] using h1

private lemma ae_integrable_lp_one_mul_lp_two
    (k : Lp ℝ 1 (volume.restrict (⊤ : Opens ℝ))) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ∀ᵐ x ∂volume, Integrable (fun t : ℝ ↦ (k : ℝ → ℝ) t * f (x - t)) volume := by
  have hk_aem : AEMeasurable (fun t : ℝ ↦ ‖(k : ℝ → ℝ) t‖ₑ) volume :=
    (integrable_lp_one_top k).aestronglyMeasurable.eNorm
  have hf_aem : AEMeasurable (fun y : ℝ ↦ ‖(f : ℝ → ℝ) y‖ₑ) volume :=
    (Lp.aestronglyMeasurable f).eNorm
  have hsq := MeasureTheory.lintegral_lconvolution_sq_le (μ := volume) hk_aem hf_aem
  have hk_fin : ∫⁻ y : ℝ, ‖(k : ℝ → ℝ) y‖ₑ < ⊤ :=
    (integrable_lp_one_top k).hasFiniteIntegral
  have hf_fin : ∫⁻ x : ℝ, ‖(f : ℝ → ℝ) x‖ₑ ^ 2 < ⊤ := by
    have h1 := lintegral_enorm_rpow_two_rpow_half (Lp.memLp f)
    have h2 : ((∫⁻ x : ℝ, ‖(f : ℝ → ℝ) x‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) =
        eLpNorm (f : ℝ → ℝ) 2 volume ^ (2 : ℝ) := congrArg (· ^ (2 : ℝ)) h1
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one] at h2
    simp only [ENNReal.rpow_two] at h2
    rw [h2]
    exact ENNReal.pow_lt_top (Lp.memLp f).eLpNorm_lt_top
  have hprod_lt : (∫⁻ y : ℝ, ‖(k : ℝ → ℝ) y‖ₑ) ^ 2 *
      ∫⁻ x : ℝ, ‖(f : ℝ → ℝ) x‖ₑ ^ 2 < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.pow_lt_top hk_fin) hf_fin
  have hlint_lt : ∫⁻ x : ℝ,
      ((fun t : ℝ ↦ ‖(k : ℝ → ℝ) t‖ₑ) ⋆ₗ[volume] (fun y : ℝ ↦ ‖(f : ℝ → ℝ) y‖ₑ)) x ^ 2 < ⊤ :=
    lt_of_le_of_lt hsq hprod_lt
  have hae_sq : ∀ᵐ x ∂volume,
      ((fun t : ℝ ↦ ‖(k : ℝ → ℝ) t‖ₑ) ⋆ₗ[volume] (fun y : ℝ ↦ ‖(f : ℝ → ℝ) y‖ₑ)) x ^ 2 < ⊤ :=
    ae_lt_top (by fun_prop) hlint_lt.ne
  filter_upwards [hae_sq] with x hx
  have hmp : MeasurePreserving (fun t : ℝ ↦ x - t) volume volume :=
    measurePreserving_sub_left_vol x
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (k : ℝ → ℝ) t * f (x - t)) volume :=
    (integrable_lp_one_top k).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving hmp.quasiMeasurePreserving)
  refine ⟨hmeas, ?_⟩
  have hbase :
      ((fun t : ℝ ↦ ‖(k : ℝ → ℝ) t‖ₑ) ⋆ₗ[volume] (fun y : ℝ ↦ ‖(f : ℝ → ℝ) y‖ₑ)) x < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    simp [htop] at hx
  rw [HasFiniteIntegral]
  have heq : (∫⁻ t : ℝ, ‖(k : ℝ → ℝ) t * f (x - t)‖ₑ) =
      ((fun t : ℝ ↦ ‖(k : ℝ → ℝ) t‖ₑ) ⋆ₗ[volume] (fun y : ℝ ↦ ‖(f : ℝ → ℝ) y‖ₑ)) x := by
    rw [lconvolution_def]
    refine lintegral_congr fun t ↦ ?_
    rw [eNorm_mul, sub_eq_neg_add]
  rw [heq]
  exact hbase

private lemma w11ConvH1_add_left (K₁ K₂ : W1p (volume : Measure ℝ) ⊤ 1)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    w11ConvH1 (K₁ + K₂) f = w11ConvH1 K₁ f + w11ConvH1 K₂ f := by
  apply W1p.ext <;> ext1
  · filter_upwards [(value_w11ConvH1_ae (K₁ + K₂) f).filter_mono
        (ae_mono restrict_top_volume_eq.le),
      (value_w11ConvH1_ae K₁ f).filter_mono (ae_mono restrict_top_volume_eq.le),
      (value_w11ConvH1_ae K₂ f).filter_mono (ae_mono restrict_top_volume_eq.le),
      W1p.value_add_ae (w11ConvH1 K₁ f) (w11ConvH1 K₂ f)] with x h12 h1 h2 hadd
    rw [h12, hadd, Pi.add_apply, h1, h2]
    simp only [convolution_def, ContinuousLinearMap.mul_apply']
    have hint_eq : (∫ t : ℝ, (W1p.value (K₁ + K₂) : ℝ → ℝ) t * f (x - t)) =
        ∫ t : ℝ, ((W1p.value K₁ : ℝ → ℝ) t * f (x - t) +
          (W1p.value K₂ : ℝ → ℝ) t * f (x - t)) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [(W1p.value_add_ae K₁ K₂).filter_mono
        (ae_mono restrict_top_volume_eq.ge)] with t ht
      rw [ht, Pi.add_apply, _root_.add_mul]
    rw [hint_eq]
    exact MeasureTheory.integral_add (integrable_w11_mul_lp2_sub K₁ f x)
      (integrable_w11_mul_lp2_sub K₂ f x)
  · have hgrad_add :
        (W1p.gradient (w11ConvH1 K₁ f + w11ConvH1 K₂ f) : ℝ → ℝ) =ᵐ[
          volume.restrict (⊤ : Opens ℝ)]
        (W1p.gradient (w11ConvH1 K₁ f) + W1p.gradient (w11ConvH1 K₂ f) : ℝ → ℝ) := by
      rw [map_add]
      exact Lp.coeFn_add (W1p.gradient (w11ConvH1 K₁ f)) (W1p.gradient (w11ConvH1 K₂ f))
    have hk_grad : (W1p.gradient (K₁ + K₂) : ℝ → ℝ) =ᵐ[volume]
        (W1p.gradient K₁ + W1p.gradient K₂ : ℝ → ℝ) := by
      rw [map_add]
      exact (Lp.coeFn_add (W1p.gradient K₁) (W1p.gradient K₂)).filter_mono
        (ae_mono restrict_top_volume_eq.ge)
    filter_upwards [(gradient_w11ConvH1_ae (K₁ + K₂) f).filter_mono
        (ae_mono restrict_top_volume_eq.le),
      (gradient_w11ConvH1_ae K₁ f).filter_mono (ae_mono restrict_top_volume_eq.le),
      (gradient_w11ConvH1_ae K₂ f).filter_mono (ae_mono restrict_top_volume_eq.le),
      hgrad_add,
      (ae_integrable_lp_one_mul_lp_two (W1p.gradient K₁) f).filter_mono
        (ae_mono restrict_top_volume_eq.le),
      (ae_integrable_lp_one_mul_lp_two (W1p.gradient K₂) f).filter_mono
        (ae_mono restrict_top_volume_eq.le)] with x h12 h1 h2 hadd hi1 hi2
    rw [h12, hadd, Pi.add_apply, h1, h2]
    simp only [convolution_def, ContinuousLinearMap.mul_apply']
    have hint_eq : (∫ t : ℝ, (W1p.gradient (K₁ + K₂) : ℝ → ℝ) t * f (x - t)) =
        ∫ t : ℝ, ((W1p.gradient K₁ : ℝ → ℝ) t * f (x - t) +
          (W1p.gradient K₂ : ℝ → ℝ) t * f (x - t)) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hk_grad] with t ht
      rw [ht, Pi.add_apply, _root_.add_mul]
    rw [hint_eq]
    exact MeasureTheory.integral_add hi1 hi2

private lemma w11ConvH1_smul_left (c : ℝ) (K : W1p (volume : Measure ℝ) ⊤ 1)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    w11ConvH1 (c • K) f = c • w11ConvH1 K f := by
  apply W1p.ext <;> ext1
  · filter_upwards [(value_w11ConvH1_ae (c • K) f).filter_mono
        (ae_mono restrict_top_volume_eq.le),
      (value_w11ConvH1_ae K f).filter_mono (ae_mono restrict_top_volume_eq.le),
      W1p.value_smul_ae c (w11ConvH1 K f)] with x hc h1 hsmul
    rw [hc, hsmul, Pi.smul_apply, smul_eq_mul, h1]
    simp only [convolution_def, ContinuousLinearMap.mul_apply']
    have hint_eq : (∫ t : ℝ, (W1p.value (c • K) : ℝ → ℝ) t * f (x - t)) =
        ∫ t : ℝ, c * ((W1p.value K : ℝ → ℝ) t * f (x - t)) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [(W1p.value_smul_ae c K).filter_mono
        (ae_mono restrict_top_volume_eq.ge)] with t ht
      rw [ht, Pi.smul_apply, smul_eq_mul, _root_.mul_assoc]
    rw [hint_eq]
    exact MeasureTheory.integral_const_mul c _
  · have hgrad_smul :
        (W1p.gradient (c • w11ConvH1 K f) : ℝ → ℝ) =ᵐ[volume.restrict (⊤ : Opens ℝ)]
        (c • W1p.gradient (w11ConvH1 K f) : ℝ → ℝ) := by
      have h : W1p.gradient (c • w11ConvH1 K f) = c • W1p.gradient (w11ConvH1 K f) :=
        map_smul W1p.gradient c (w11ConvH1 K f)
      rw [h]
      exact Lp.coeFn_smul c (W1p.gradient (w11ConvH1 K f))
    have hk_smul : (W1p.gradient (c • K) : ℝ → ℝ) =ᵐ[volume] (c • W1p.gradient K : ℝ → ℝ) := by
      have hk : W1p.gradient (c • K) = c • W1p.gradient K := map_smul W1p.gradient c K
      rw [hk]
      exact (Lp.coeFn_smul c (W1p.gradient K)).filter_mono (ae_mono restrict_top_volume_eq.ge)
    filter_upwards [(gradient_w11ConvH1_ae (c • K) f).filter_mono
        (ae_mono restrict_top_volume_eq.le),
      (gradient_w11ConvH1_ae K f).filter_mono (ae_mono restrict_top_volume_eq.le),
      hgrad_smul] with x hc h1 hsmul
    rw [hc, hsmul, Pi.smul_apply, smul_eq_mul, h1]
    simp only [convolution_def, ContinuousLinearMap.mul_apply']
    have hint_eq : (∫ t : ℝ, (W1p.gradient (c • K) : ℝ → ℝ) t * f (x - t)) =
        ∫ t : ℝ, c * ((W1p.gradient K : ℝ → ℝ) t * f (x - t)) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hk_smul] with t ht
      rw [ht, Pi.smul_apply, smul_eq_mul, _root_.mul_assoc]
    rw [hint_eq]
    exact MeasureTheory.integral_const_mul c _

private lemma w11ConvH1_add_right (K : W1p (volume : Measure ℝ) ⊤ 1)
    (f₁ f₂ : Lp ℝ 2 (volume : Measure ℝ)) :
    w11ConvH1 K (f₁ + f₂) = w11ConvH1 K f₁ + w11ConvH1 K f₂ := by
  apply W1p.ext <;> ext1
  · filter_upwards [(value_w11ConvH1_ae K (f₁ + f₂)).filter_mono
        (ae_mono restrict_top_volume_eq.le),
      (value_w11ConvH1_ae K f₁).filter_mono (ae_mono restrict_top_volume_eq.le),
      (value_w11ConvH1_ae K f₂).filter_mono (ae_mono restrict_top_volume_eq.le),
      W1p.value_add_ae (w11ConvH1 K f₁) (w11ConvH1 K f₂)] with x h12 h1 h2 hadd
    rw [h12, hadd, Pi.add_apply, h1, h2]
    simp only [convolution_def, ContinuousLinearMap.mul_apply']
    have hint_eq : (∫ t : ℝ, (W1p.value K : ℝ → ℝ) t * (f₁ + f₂) (x - t)) =
        ∫ t : ℝ, ((W1p.value K : ℝ → ℝ) t * f₁ (x - t) +
          (W1p.value K : ℝ → ℝ) t * f₂ (x - t)) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [(measurePreserving_sub_left_vol x).quasiMeasurePreserving.ae
        (Lp.coeFn_add f₁ f₂)] with t ht
      rw [ht, Pi.add_apply, _root_.mul_add]
    rw [hint_eq]
    exact MeasureTheory.integral_add (integrable_w11_mul_lp2_sub K f₁ x)
      (integrable_w11_mul_lp2_sub K f₂ x)
  · have hgrad_add :
        (W1p.gradient (w11ConvH1 K f₁ + w11ConvH1 K f₂) : ℝ → ℝ) =ᵐ[
          volume.restrict (⊤ : Opens ℝ)]
        (W1p.gradient (w11ConvH1 K f₁) + W1p.gradient (w11ConvH1 K f₂) : ℝ → ℝ) := by
      rw [map_add]
      exact Lp.coeFn_add (W1p.gradient (w11ConvH1 K f₁)) (W1p.gradient (w11ConvH1 K f₂))
    filter_upwards [(gradient_w11ConvH1_ae K (f₁ + f₂)).filter_mono
        (ae_mono restrict_top_volume_eq.le),
      (gradient_w11ConvH1_ae K f₁).filter_mono (ae_mono restrict_top_volume_eq.le),
      (gradient_w11ConvH1_ae K f₂).filter_mono (ae_mono restrict_top_volume_eq.le),
      hgrad_add,
      (ae_integrable_lp_one_mul_lp_two (W1p.gradient K) f₁).filter_mono
        (ae_mono restrict_top_volume_eq.le),
      (ae_integrable_lp_one_mul_lp_two (W1p.gradient K) f₂).filter_mono
        (ae_mono restrict_top_volume_eq.le)] with x h12 h1 h2 hadd hi1 hi2
    rw [h12, hadd, Pi.add_apply, h1, h2]
    simp only [convolution_def, ContinuousLinearMap.mul_apply']
    have hint_eq : (∫ t : ℝ, (W1p.gradient K : ℝ → ℝ) t * (f₁ + f₂) (x - t)) =
        ∫ t : ℝ, ((W1p.gradient K : ℝ → ℝ) t * f₁ (x - t) +
          (W1p.gradient K : ℝ → ℝ) t * f₂ (x - t)) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [(measurePreserving_sub_left_vol x).quasiMeasurePreserving.ae
        (Lp.coeFn_add f₁ f₂)] with t ht
      rw [ht, Pi.add_apply, _root_.mul_add]
    rw [hint_eq]
    exact MeasureTheory.integral_add hi1 hi2

private lemma w11ConvH1_smul_right (c : ℝ) (K : W1p (volume : Measure ℝ) ⊤ 1)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    w11ConvH1 K (c • f) = c • w11ConvH1 K f := by
  apply W1p.ext <;> ext1
  · filter_upwards [(value_w11ConvH1_ae K (c • f)).filter_mono
        (ae_mono restrict_top_volume_eq.le),
      (value_w11ConvH1_ae K f).filter_mono (ae_mono restrict_top_volume_eq.le),
      W1p.value_smul_ae c (w11ConvH1 K f)] with x hc h1 hsmul
    rw [hc, hsmul, Pi.smul_apply, smul_eq_mul, h1]
    simp only [convolution_def, ContinuousLinearMap.mul_apply']
    have hint_eq : (∫ t : ℝ, (W1p.value K : ℝ → ℝ) t * (c • f) (x - t)) =
        ∫ t : ℝ, c * ((W1p.value K : ℝ → ℝ) t * f (x - t)) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [(measurePreserving_sub_left_vol x).quasiMeasurePreserving.ae
        (Lp.coeFn_smul c f)] with t ht
      rw [ht, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hint_eq]
    exact MeasureTheory.integral_const_mul c _
  · have hgrad_smul :
        (W1p.gradient (c • w11ConvH1 K f) : ℝ → ℝ) =ᵐ[volume.restrict (⊤ : Opens ℝ)]
        (c • W1p.gradient (w11ConvH1 K f) : ℝ → ℝ) := by
      have h : W1p.gradient (c • w11ConvH1 K f) = c • W1p.gradient (w11ConvH1 K f) :=
        map_smul W1p.gradient c (w11ConvH1 K f)
      rw [h]
      exact Lp.coeFn_smul c (W1p.gradient (w11ConvH1 K f))
    filter_upwards [(gradient_w11ConvH1_ae K (c • f)).filter_mono
        (ae_mono restrict_top_volume_eq.le),
      (gradient_w11ConvH1_ae K f).filter_mono (ae_mono restrict_top_volume_eq.le),
      hgrad_smul] with x hc h1 hsmul
    rw [hc, hsmul, Pi.smul_apply, smul_eq_mul, h1]
    simp only [convolution_def, ContinuousLinearMap.mul_apply']
    have hint_eq : (∫ t : ℝ, (W1p.gradient K : ℝ → ℝ) t * (c • f) (x - t)) =
        ∫ t : ℝ, c * ((W1p.gradient K : ℝ → ℝ) t * f (x - t)) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [(measurePreserving_sub_left_vol x).quasiMeasurePreserving.ae
        (Lp.coeFn_smul c f)] with t ht
      rw [ht, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hint_eq]
    exact MeasureTheory.integral_const_mul c _

/-- Bounded bilinear Young--Sobolev convolution operator
$W^{1,1}(\mathbb{R}) \times L^2(\mathbb{R}) \to H^1(\mathbb{R})$, $(K, f) \mapsto K * f$. -/
def w11ConvH1L :
    W1p (volume : Measure ℝ) ⊤ 1 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) →L[ℝ]
      W1p (volume : Measure ℝ) ⊤ 2 :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ w11ConvH1 w11ConvH1_add_left w11ConvH1_smul_left
      w11ConvH1_add_right w11ConvH1_smul_right)
    2
    (fun K f ↦ by
      refine (norm_w11ConvH1_le K f).trans ?_
      rw [w1SumNorm_def]
      exact mul_le_mul_of_nonneg_right
        (by linarith [W1p.norm_value_le K, W1p.norm_gradient_le K])
        (norm_nonneg f))

private lemma w11ConvH1L_apply (K : W1p (volume : Measure ℝ) ⊤ 1)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    w11ConvH1L K f = w11ConvH1 K f := rfl

/-- Almost-everywhere $L^2(\mathbb{R})$ value of `w11ConvH1L K f`. -/
theorem h1ValueL_w11ConvH1L_ae (K : W1p (volume : Measure ℝ) ⊤ 1)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (h1ValueL (w11ConvH1L K f) : ℝ → ℝ) =ᵐ[volume]
      fun x : ℝ ↦ ∫ y : ℝ, W1p.value K (x - y) * f y := by
  filter_upwards [value_w11ConvH1_ae K f] with x hx
  rw [coeFn_h1ValueL, w11ConvH1L_apply, hx, convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  refine (MeasureTheory.integral_sub_left_eq_self
    (fun t : ℝ ↦ (W1p.value K : ℝ → ℝ) t * f (x - t)) volume x).symm.trans ?_
  exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun y ↦ by simp [sub_sub_cancel])

/-- Almost-everywhere weak derivative of `w11ConvH1L K f`. -/
theorem h1DerivL_w11ConvH1L_ae (K : W1p (volume : Measure ℝ) ⊤ 1)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (h1DerivL (w11ConvH1L K f) : ℝ → ℝ) =ᵐ[volume]
      ((W1p.gradient K : ℝ → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (f : ℝ → ℝ)) := by
  filter_upwards [gradient_w11ConvH1_ae K f] with x hx
  rw [coeFn_h1DerivL, w11ConvH1L_apply]
  exact hx

/-- Sharp Young--Sobolev operator bound
$\|K * f\|_{H^1(\mathbb{R})} \le \|K\|_{W^{1,1}(\mathbb{R})} \|f\|_{L^2(\mathbb{R})}$. -/
theorem norm_w11ConvH1L_le (K : W1p (volume : Measure ℝ) ⊤ 1)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖w11ConvH1L K f‖ ≤ w1SumNorm K * ‖f‖ :=
  norm_w11ConvH1_le K f

/-- Pointwise everywhere integral representation of the canonical continuous representative of
`w11ConvH1L K f`: $\widetilde{(K * f)}(x) = \int_{-\infty}^{\infty} K(x - y) f(y)\,dy$. -/
theorem realLineEval_w11ConvH1L (K : W1p (volume : Measure ℝ) ⊤ 1)
    (f : Lp ℝ 2 (volume : Measure ℝ)) (x : ℝ) :
    realLineEval (w11ConvH1L K f) x = ∫ y : ℝ, W1p.value K (x - y) * f y := by
  obtain ⟨K₀, hK₀_cont, hK₀_ae, _, hK₀_mem2⟩ := exists_continuous_ae_eq_of_w11 K
  let F : ℝ → ℝ := fun z : ℝ ↦ ∫ y : ℝ, K₀ (z - y) * f y
  let g_neg : Lp ℝ 2 (volume : Measure ℝ) :=
    Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg (volume : Measure ℝ)) f
  let k_lp : Lp ℝ 2 (volume : Measure ℝ) := hK₀_mem2.toLp K₀
  have hF_eq : ∀ z : ℝ,
      F z = inner ℝ k_lp
        (Lp.compMeasurePreserving (· + (-z)) (measurePreserving_add_right volume (-z)) g_neg) := by
    intro z
    rw [L2.inner_def]
    have hshift :
        (Lp.compMeasurePreserving (· + (-z)) (measurePreserving_add_right volume (-z)) g_neg :
          ℝ → ℝ) =ᵐ[volume] fun t : ℝ ↦ f (z - t) := by
      have h1 := Lp.coeFn_compMeasurePreserving g_neg (measurePreserving_add_right volume (-z))
      have h2 := Lp.coeFn_compMeasurePreserving f
        (Measure.measurePreserving_neg (volume : Measure ℝ))
      filter_upwards [h1, (measurePreserving_add_right volume (-z)).quasiMeasurePreserving.ae h2]
        with t ht1 ht2
      rw [ht1, Function.comp_apply, ht2, Function.comp_apply]
      congr 1
      ring
    have hswap : F z = ∫ t : ℝ, K₀ t * f (z - t) :=
      (MeasureTheory.integral_congr_ae
          (Eventually.of_forall fun y ↦ by simp [sub_sub_cancel])).trans
        (MeasureTheory.integral_sub_left_eq_self (fun t : ℝ ↦ K₀ t * f (z - t)) volume z)
    rw [hswap]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hK₀_mem2.coeFn_toLp, hshift] with t hk ht
    dsimp only [k_lp]
    rw [RCLike.inner_apply, conj_trivial, hk, ht]
    ring
  have hF_cont : Continuous F := by
    have h_eq_fn : F = (fun w : ℝ ↦ inner ℝ k_lp
        (Lp.compMeasurePreserving (· + w) (measurePreserving_add_right volume w) g_neg)) ∘
        Neg.neg :=
      funext hF_eq
    rw [h_eq_fn]
    exact (continuous_const.inner
      (Lp.continuous_compMeasurePreserving_add_right ENNReal.ofNat_ne_top g_neg)).comp
      continuous_neg
  have hF_pt : ∀ z : ℝ, F z = ∫ y : ℝ, W1p.value K (z - y) * f y := by
    intro z
    refine MeasureTheory.integral_congr_ae ?_
    have hmp : MeasurePreserving (fun y : ℝ ↦ z - y) volume volume := by
      have hneg : MeasurePreserving (fun y : ℝ ↦ -y) volume volume :=
        Measure.measurePreserving_neg (volume : Measure ℝ)
      have hadd : MeasurePreserving (fun y : ℝ ↦ z + y) volume volume :=
        measurePreserving_add_left (volume : Measure ℝ) z
      have hcomp : MeasurePreserving ((fun y : ℝ ↦ z + y) ∘ (fun y : ℝ ↦ -y)) volume volume :=
        hadd.comp hneg
      simpa [Function.comp_def, sub_eq_add_neg] using hcomp
    filter_upwards [hmp.quasiMeasurePreserving.ae hK₀_ae] with y hy
    rw [hy]
  have hae : (W1p.value (w11ConvH1L K f) : ℝ → ℝ) =ᵐ[volume] F := by
    filter_upwards [h1ValueL_w11ConvH1L_ae K f] with z hz
    rw [← coeFn_h1ValueL, hz, hF_pt z]
  exact (realLineEval_eq_of_continuous_ae_eq (w11ConvH1L K f) hF_cont hae x).trans (hF_pt x)

end TauCeti.W1p
