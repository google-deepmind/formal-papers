/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Zero-Mean Sobolev, Hölder, and Poincaré–Wirtinger Estimates on `[0, T]`

This module develops one-dimensional zero-mean decomposition, uniform Sobolev bounds,
`L¹`–`Lᵖ` Hölder estimates, variable-exponent `L^{p(t)}` to `L^{p_-}` truncation bounds,
zero-mean `Lᵖ` Poincaré–Wirtinger inequalities, `W^{1,p}([0, T]) ↪ C([0, T])` pointwise
embedding estimates, the algebraic root bound for `x^p - A x - B = 0`, and the intermediate
value subinterval crossing lemma used for Nagumo-type derivative bounds in periodic
`p(t)`-Laplacian and `p(t)`-Liénard differential equations.

## Main declarations

- `PaperLib.ODE.intervalMean`, `PaperLib.ODE.intervalMean_def`, `PaperLib.ODE.intervalMean_const`,
  `PaperLib.ODE.intervalMean_add`, `PaperLib.ODE.intervalMean_sub`,
  `PaperLib.ODE.intervalMean_const_mul`, `PaperLib.ODE.intervalMean_neg`,
  `PaperLib.ODE.intervalMean_zero`, `PaperLib.ODE.intervalMean_le_of_le`,
  `PaperLib.ODE.le_intervalMean_of_le`, `PaperLib.ODE.lt_intervalMean_of_lt`,
  `PaperLib.ODE.intervalMean_lt_of_lt`, `PaperLib.ODE.abs_intervalMean_le`:
  interval mean value `T⁻¹ * ∫ t in 0..T, v t` on `[0, T]` and its algebraic and order properties.
- `PaperLib.ODE.zeroMeanPart`, `PaperLib.ODE.zeroMeanPart_def`, `PaperLib.ODE.zeroMeanPart_apply`,
  `PaperLib.ODE.eq_intervalMean_add_zeroMeanPart`, `PaperLib.ODE.integral_zeroMeanPart_eq_zero`,
  `PaperLib.ODE.intervalMean_zeroMeanPart_eq_zero`,
  `PaperLib.ODE.zeroMeanPart_eq_self_of_intervalMean_eq_zero`:
  zero-mean oscillation component `v t - intervalMean T v` on `[0, T]`.
- `PaperLib.ODE.abs_zeroMeanPart_le_integral_abs_deriv_of_ac`,
  `PaperLib.ODE.abs_zeroMeanPart_le_integral_abs_deriv`,
  `PaperLib.ODE.abs_le_integral_abs_deriv_of_intervalMean_eq_zero`:
  one-dimensional zero-mean `L^∞`–`L¹` Sobolev inequalities for absolutely continuous and
  classically differentiable functions on `[0, T]`.
- `PaperLib.ODE.integral_abs_le_rpow_mul_integral_rpow`,
  `PaperLib.ODE.integral_rpow_pMin_le_of_variable_rpow`,
  `PaperLib.ODE.integral_abs_rpow_le_poincare_of_intervalMean_eq_zero`,
  `PaperLib.ODE.abs_le_w1p_norm_of_continuousOn`:
  Hölder `L¹`–`Lᵖ` inequality, variable-exponent `L^{p(t)}` to constant-exponent `L^{p_-}` bound,
  zero-mean `Lᵖ` Poincaré–Wirtinger inequality, and `W^{1,p}([0, T]) ↪ C([0, T])` uniform bound.
- `PaperLib.ODE.existsUnique_pos_root_rpow_sub_linear`, `PaperLib.ODE.rpowLinearRoot`,
  `PaperLib.ODE.rpowLinearRoot_def`, `PaperLib.ODE.rpowLinearRoot_pos`,
  `PaperLib.ODE.rpowLinearRoot_eq`, `PaperLib.ODE.le_rpowLinearRoot_of_rpow_le`:
  unique positive root of `x^p - A x - B = 0` (`p > 1`, `A ≥ 0`, `B > 0`) and subsolution bound.
- `PaperLib.ODE.exists_eq_endpoints_mem_Icc_of_continuousOn`:
  intermediate-value subinterval lemma extracting endpoints `t₀, t₁ ∈ [0, T]` where a continuous
  function `φ` attains `a < b` while remaining inside `[a, b]` on the enclosed subinterval.
- `PaperLib.ODE.abs_zeroMeanPart_eq_half_period_of_affine`,
  `PaperLib.ODE.not_abs_le_integral_abs_deriv_without_zeroMean`,
  `PaperLib.ODE.rpowLinearRoot_two_zero_one`:
  sharpness and concrete witness theorems.

## References

* Petru Jebelean, Jean Mawhin, Calin Serban, *Periodic solutions for p(t)-Lienard equations with
  a singular nonlinearity of attractive type*, arXiv:2506.04927 (2025) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace PaperLib.ODE

/-! ## Part 1: Mean Value and Zero-Mean Decomposition on `[0, T]` -/

section IntervalMean

/-- The interval mean value `T⁻¹ * ∫ t in 0..T, v t` of `v : ℝ → ℝ` over `[0, T]`. -/
@[expose] noncomputable def intervalMean (T : ℝ) (v : ℝ → ℝ) : ℝ :=
  T⁻¹ * ∫ t in (0 : ℝ)..T, v t

/-- Definitional unfolding of `PaperLib.ODE.intervalMean`. -/
theorem intervalMean_def (T : ℝ) (v : ℝ → ℝ) :
    intervalMean T v = T⁻¹ * ∫ t in (0 : ℝ)..T, v t :=
  rfl

/-- The interval mean of a constant function `c` on `[0, T]` (`T ≠ 0`) equals `c`. -/
@[simp]
theorem intervalMean_const {T : ℝ} (hT : T ≠ 0) (c : ℝ) :
    intervalMean T (fun _ ↦ c) = c := by
  simp [intervalMean, intervalIntegral.integral_const, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hT]

/-- The interval mean of the zero function on `[0, T]` is `0`. -/
@[simp]
theorem intervalMean_zero (T : ℝ) :
    intervalMean T (fun _ ↦ (0 : ℝ)) = 0 := by
  simp [intervalMean]

/-- Linearity of `PaperLib.ODE.intervalMean` with respect to addition of interval-integrable
functions. -/
theorem intervalMean_add {T : ℝ} {u v : ℝ → ℝ}
    (hu : IntervalIntegrable u volume 0 T) (hv : IntervalIntegrable v volume 0 T) :
    intervalMean T (fun t ↦ u t + v t) = intervalMean T u + intervalMean T v := by
  rw [intervalMean, intervalMean, intervalMean, intervalIntegral.integral_add hu hv, mul_add]

/-- Linearity of `PaperLib.ODE.intervalMean` with respect to subtraction of interval-integrable
functions. -/
theorem intervalMean_sub {T : ℝ} {u v : ℝ → ℝ}
    (hu : IntervalIntegrable u volume 0 T) (hv : IntervalIntegrable v volume 0 T) :
    intervalMean T (fun t ↦ u t - v t) = intervalMean T u - intervalMean T v := by
  rw [intervalMean, intervalMean, intervalMean, intervalIntegral.integral_sub hu hv, mul_sub]

/-- Homogeneity of `PaperLib.ODE.intervalMean` under left multiplication by a scalar constant. -/
@[simp]
theorem intervalMean_const_mul (T c : ℝ) (v : ℝ → ℝ) :
    intervalMean T (fun t ↦ c * v t) = c * intervalMean T v := by
  rw [intervalMean, intervalMean, intervalIntegral.integral_const_mul]
  ring

/-- Negation commutes with `PaperLib.ODE.intervalMean`. -/
@[simp]
theorem intervalMean_neg (T : ℝ) (v : ℝ → ℝ) :
    intervalMean T (fun t ↦ -v t) = -intervalMean T v := by
  rw [intervalMean, intervalMean, intervalIntegral.integral_neg, mul_neg]

/-- Upper bound on `PaperLib.ODE.intervalMean` from a pointwise upper bound on `[0, T]`. -/
theorem intervalMean_le_of_le {T c : ℝ} {v : ℝ → ℝ} (hT : 0 < T)
    (hv : IntervalIntegrable v volume 0 T) (hle : ∀ t ∈ Icc 0 T, v t ≤ c) :
    intervalMean T v ≤ c := by
  rw [← intervalMean_const hT.ne' c, intervalMean, intervalMean]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT.le)
  exact intervalIntegral.integral_mono_on hT.le hv intervalIntegrable_const hle

/-- Lower bound on `PaperLib.ODE.intervalMean` from a pointwise lower bound on `[0, T]`. -/
theorem le_intervalMean_of_le {T c : ℝ} {v : ℝ → ℝ} (hT : 0 < T)
    (hv : IntervalIntegrable v volume 0 T) (hle : ∀ t ∈ Icc 0 T, c ≤ v t) :
    c ≤ intervalMean T v := by
  rw [← intervalMean_const hT.ne' c, intervalMean, intervalMean]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT.le)
  exact intervalIntegral.integral_mono_on hT.le intervalIntegrable_const hv hle

/-- Strict lower bound on `PaperLib.ODE.intervalMean` for a continuous function strictly above `c`
on `[0, T]`. -/
theorem lt_intervalMean_of_lt {T c : ℝ} {v : ℝ → ℝ} (hT : 0 < T)
    (hv : ContinuousOn v (Icc 0 T)) (hlt : ∀ t ∈ Icc 0 T, c < v t) :
    c < intervalMean T v := by
  rw [← intervalMean_const hT.ne' c, intervalMean, intervalMean]
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hT)
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hT
    continuousOn_const hv (fun t ht ↦ (hlt t (Ioc_subset_Icc_self ht)).le)
    ⟨0, left_mem_Icc.mpr hT.le, hlt 0 (left_mem_Icc.mpr hT.le)⟩

/-- Strict upper bound on `PaperLib.ODE.intervalMean` for a continuous function strictly below `c`
on `[0, T]`. -/
theorem intervalMean_lt_of_lt {T c : ℝ} {v : ℝ → ℝ} (hT : 0 < T)
    (hv : ContinuousOn v (Icc 0 T)) (hlt : ∀ t ∈ Icc 0 T, v t < c) :
    intervalMean T v < c := by
  rw [← intervalMean_const hT.ne' c, intervalMean, intervalMean]
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hT)
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hT
    hv continuousOn_const (fun t ht ↦ (hlt t (Ioc_subset_Icc_self ht)).le)
    ⟨0, left_mem_Icc.mpr hT.le, hlt 0 (left_mem_Icc.mpr hT.le)⟩

/-- Triangle inequality for `PaperLib.ODE.intervalMean`:
`|intervalMean T v| ≤ T⁻¹ * ∫ t in 0..T, |v t|`. -/
theorem abs_intervalMean_le {T : ℝ} (hT : 0 < T) (v : ℝ → ℝ) :
    |intervalMean T v| ≤ T⁻¹ * ∫ t in (0 : ℝ)..T, |v t| := by
  rw [intervalMean, abs_mul, abs_of_pos (inv_pos.mpr hT)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT.le)
  simpa only [Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_integral_norm (f := v) hT.le

/-- The zero-mean oscillation part `v t - intervalMean T v` of `v : ℝ → ℝ` on `[0, T]`. -/
@[expose] noncomputable def zeroMeanPart (T : ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  v t - intervalMean T v

/-- Function-level unfolding of `PaperLib.ODE.zeroMeanPart`. -/
theorem zeroMeanPart_def (T : ℝ) (v : ℝ → ℝ) :
    zeroMeanPart T v = fun t ↦ v t - intervalMean T v :=
  rfl

@[simp, grind =]
theorem zeroMeanPart_apply (T : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    zeroMeanPart T v t = v t - intervalMean T v :=
  rfl

/-- Decomposition of any function `v` into its interval mean plus its zero-mean part. -/
theorem eq_intervalMean_add_zeroMeanPart (T : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    v t = intervalMean T v + zeroMeanPart T v t := by
  simp [zeroMeanPart]

/-- The integral of `PaperLib.ODE.zeroMeanPart T v` over `[0, T]` vanishes when `T ≠ 0` and `v`
is interval integrable. -/
theorem integral_zeroMeanPart_eq_zero {T : ℝ} {v : ℝ → ℝ} (hT : T ≠ 0)
    (hv : IntervalIntegrable v volume 0 T) :
    ∫ t in (0 : ℝ)..T, zeroMeanPart T v t = 0 := by
  simp only [zeroMeanPart_apply]
  rw [intervalIntegral.integral_sub hv intervalIntegrable_const,
    intervalIntegral.integral_const (intervalMean T v),
    smul_eq_mul, sub_zero, intervalMean, ← mul_assoc, mul_inv_cancel₀ hT, one_mul, sub_self]

/-- The interval mean of `PaperLib.ODE.zeroMeanPart T v` on `[0, T]` vanishes when `T ≠ 0` and
`v` is interval integrable. -/
theorem intervalMean_zeroMeanPart_eq_zero {T : ℝ} {v : ℝ → ℝ} (hT : T ≠ 0)
    (hv : IntervalIntegrable v volume 0 T) :
    intervalMean T (zeroMeanPart T v) = 0 := by
  rw [intervalMean, integral_zeroMeanPart_eq_zero hT hv, mul_zero]

/-- If `PaperLib.ODE.intervalMean T v = 0`, then `PaperLib.ODE.zeroMeanPart T v` coincides with
`v`. -/
theorem zeroMeanPart_eq_self_of_intervalMean_eq_zero {T : ℝ} {v : ℝ → ℝ}
    (hmean : intervalMean T v = 0) :
    zeroMeanPart T v = v := by
  ext t
  simp [hmean]

end IntervalMean

/-! ## Part 2: Zero-Mean Sobolev, Hölder, and Poincaré–Wirtinger Inequalities -/

section SobolevPoincare

private lemma exists_mem_Icc_eq_intervalMean {T : ℝ} {v : ℝ → ℝ} (hT : 0 < T)
    (hv : ContinuousOn v (Icc 0 T)) :
    ∃ τ ∈ Icc 0 T, v τ = intervalMean T v := by
  have hne : (Icc 0 T).Nonempty := nonempty_Icc.mpr hT.le
  obtain ⟨t_min, ht_min, hmin⟩ := isCompact_Icc.exists_isMinOn hne hv
  obtain ⟨t_max, ht_max, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hv
  have hvi : IntervalIntegrable v volume 0 T := hv.intervalIntegrable_of_Icc hT.le
  have hle_mean : v t_min ≤ intervalMean T v :=
    le_intervalMean_of_le hT hvi (fun s hs ↦ hmin hs)
  have hmean_le : intervalMean T v ≤ v t_max :=
    intervalMean_le_of_le hT hvi (fun s hs ↦ hmax hs)
  have huIcc : uIcc t_min t_max ⊆ Icc 0 T := uIcc_subset_Icc ht_min ht_max
  have hmem : intervalMean T v ∈ uIcc (v t_min) (v t_max) := by
    rw [uIcc_of_le (hle_mean.trans hmean_le)]
    exact ⟨hle_mean, hmean_le⟩
  obtain ⟨τ, hτ, hτeq⟩ := intermediate_value_uIcc (hv.mono huIcc) hmem
  exact ⟨τ, huIcc hτ, hτeq⟩

private lemma abs_sub_le_integral_abs_deriv_of_ac {T : ℝ} {v : ℝ → ℝ} (hT : 0 ≤ T)
    (hv : AbsolutelyContinuousOnInterval v 0 T) {s t : ℝ}
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    |v t - v s| ≤ ∫ r in (0 : ℝ)..T, |deriv v r| := by
  have hvi : IntervalIntegrable (deriv v) volume 0 T := hv.intervalIntegrable_deriv
  have hsub : uIcc s t ⊆ uIcc 0 T := by
    rw [uIcc_of_le hT]
    exact uIcc_subset_Icc hs ht
  have hftc : v t - v s = ∫ r in s..t, deriv v r :=
    ((hv.mono hsub).integral_deriv_eq_sub).symm
  rw [hftc]
  rcases le_total s t with hst | hts
  · calc |∫ r in s..t, deriv v r|
        ≤ ∫ r in s..t, |deriv v r| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (f := deriv v) hst
      _ ≤ ∫ r in (0 : ℝ)..T, |deriv v r| :=
          intervalIntegral.integral_mono_interval hs.1 hst ht.2
            (Eventually.of_forall fun _ ↦ abs_nonneg _) hvi.norm
  · rw [intervalIntegral.integral_symm, abs_neg]
    calc |∫ r in t..s, deriv v r|
        ≤ ∫ r in t..s, |deriv v r| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (f := deriv v) hts
      _ ≤ ∫ r in (0 : ℝ)..T, |deriv v r| :=
          intervalIntegral.integral_mono_interval ht.1 hts hs.2
            (Eventually.of_forall fun _ ↦ abs_nonneg _) hvi.norm

/-- **1D zero-mean Sobolev inequality (absolutely continuous version).** For `0 < T` and
`v : ℝ → ℝ` absolutely continuous on `[0, T]`, its zero-mean part satisfies
`|zeroMeanPart T v t| ≤ ∫ s in 0..T, |deriv v s|` for all `t ∈ [0, T]`. -/
theorem abs_zeroMeanPart_le_integral_abs_deriv_of_ac {T : ℝ} {v : ℝ → ℝ} (hT : 0 < T)
    (hv : AbsolutelyContinuousOnInterval v 0 T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |zeroMeanPart T v t| ≤ ∫ s in (0 : ℝ)..T, |deriv v s| := by
  have hv_cont : ContinuousOn v (Icc 0 T) := by
    simpa only [uIcc_of_le hT.le] using hv.continuousOn
  obtain ⟨τ, hτ, hτeq⟩ := exists_mem_Icc_eq_intervalMean hT hv_cont
  rw [zeroMeanPart_apply, ← hτeq]
  exact abs_sub_le_integral_abs_deriv_of_ac hT.le hv hτ ht

/-- **1D zero-mean Sobolev inequality (`C¹`-type version).** If `v` and `v'` are continuous on
`[0, T]` (`0 < T`) and `HasDerivAt v (v' t) t` holds on `(0, T)`, then
`|zeroMeanPart T v t| ≤ ∫ s in 0..T, |v' s|` for all `t ∈ [0, T]`. -/
theorem abs_zeroMeanPart_le_integral_abs_deriv {T : ℝ} {v v' : ℝ → ℝ} (hT : 0 < T)
    (hv : ContinuousOn v (Icc 0 T)) (hv' : ContinuousOn v' (Icc 0 T))
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt v (v' t) t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |zeroMeanPart T v t| ≤ ∫ s in (0 : ℝ)..T, |v' s| := by
  have hv_uIcc : ContinuousOn v (uIcc 0 T) := by rwa [uIcc_of_le hT.le]
  have hv'_int : IntervalIntegrable v' volume 0 T := hv'.intervalIntegrable_of_Icc hT.le
  have hac : AbsolutelyContinuousOnInterval v 0 T :=
    hv_uIcc.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := ∅) countable_empty
      (fun s hs ↦ by
        rw [min_eq_left hT.le, max_eq_right hT.le] at hs
        exact hderiv s hs.1) hv'_int
  have hcongr : ∫ s in (0 : ℝ)..T, |deriv v s| = ∫ s in (0 : ℝ)..T, |v' s| := by
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [(hderiv s hs).deriv]
  exact hcongr ▸ abs_zeroMeanPart_le_integral_abs_deriv_of_ac hT hac ht

/-- **1D Sobolev inequality for zero-mean functions.** Under the hypotheses of
`PaperLib.ODE.abs_zeroMeanPart_le_integral_abs_deriv` together with `intervalMean T v = 0`,
we have `|v t| ≤ ∫ s in 0..T, |v' s|` for all `t ∈ [0, T]`. -/
theorem abs_le_integral_abs_deriv_of_intervalMean_eq_zero {T : ℝ} {v v' : ℝ → ℝ} (hT : 0 < T)
    (hv : ContinuousOn v (Icc 0 T)) (hv' : ContinuousOn v' (Icc 0 T))
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt v (v' t) t) (hmean : intervalMean T v = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |v t| ≤ ∫ s in (0 : ℝ)..T, |v' s| := by
  have h := abs_zeroMeanPart_le_integral_abs_deriv hT hv hv' hderiv ht
  rwa [zeroMeanPart_apply, hmean, sub_zero] at h

/-- **`L¹`–`Lᵖ` Hölder inequality on `[0, T]`.** For `0 < T`, `1 < p`, and `w` continuous on
`[0, T]`, `∫ t in 0..T, |w t| ≤ T ^ ((p - 1) / p) * (∫ t in 0..T, |w t| ^ p) ^ (1 / p)`. -/
theorem integral_abs_le_rpow_mul_integral_rpow {T p : ℝ} {w : ℝ → ℝ} (hT : 0 < T) (hp : 1 < p)
    (hw : ContinuousOn w (Icc 0 T)) :
    ∫ t in (0 : ℝ)..T, |w t| ≤
      T ^ ((p - 1) / p) * (∫ t in (0 : ℝ)..T, |w t| ^ p) ^ (1 / p) := by
  set q := p / (p - 1) with hq_def
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    rw [hq_def]
    field_simp [hp_pos.ne', hp1_pos.ne']
    ring
  let μ := volume.restrict (Ioc 0 T)
  have : IsFiniteMeasure μ := by
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  have hw_meas : AEStronglyMeasurable (fun t ↦ |w t|) μ :=
    (hw.norm.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hw_lp : MemLp (fun t ↦ |w t|) (ENNReal.ofReal p) μ := by
    refine MemLp.of_bound hw_meas (max C 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_abs]
    exact (hC t (Ioc_subset_Icc_self ht)).trans (le_max_left C 0)
  have h1_lq : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal q) μ := memLp_const 1
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq
    (Eventually.of_forall fun t ↦ abs_nonneg (w t))
    (Eventually.of_forall fun _ ↦ zero_le_one) hw_lp h1_lq
  have hμ_real : μ.real univ = T := by
    change (volume.restrict (Ioc 0 T)).real univ = T
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hT.le]
  have hone_rpow : (fun _ : ℝ ↦ (1 : ℝ) ^ q) = fun _ : ℝ ↦ (1 : ℝ) := by
    ext
    exact Real.one_rpow q
  have h1_int : (∫ _ : ℝ, (1 : ℝ) ^ q ∂μ) ^ (1 / q) = T ^ ((p - 1) / p) := by
    rw [hone_rpow, integral_const, smul_eq_mul, mul_one, hμ_real, hq_def]
    congr 1
    field_simp [hp_pos.ne', hp1_pos.ne']
  rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
  calc ∫ t in Ioc 0 T, |w t|
      = ∫ t, |w t| * 1 ∂μ := by simp [μ]
    _ ≤ (∫ t, |w t| ^ p ∂μ) ^ (1 / p) * (∫ t, (1 : ℝ) ^ q ∂μ) ^ (1 / q) := hhold
    _ = T ^ ((p - 1) / p) * (∫ t in Ioc 0 T, |w t| ^ p) ^ (1 / p) := by
        rw [h1_int, mul_comm]

/-- **Variable-exponent `L^{p(t)}` to constant-exponent `L^{p_-}` bound.** If `p` and `w` are
continuous on `[0, T]` (`0 < T`), `1 < pMin ≤ p t` on `[0, T]`, and
`∫ t in 0..T, |w t| ^ p t ≤ M`, then `∫ t in 0..T, |w t| ^ pMin ≤ T + M`. -/
theorem integral_rpow_pMin_le_of_variable_rpow {T pMin M : ℝ} {p w : ℝ → ℝ}
    (hT : 0 < T) (hpMin : 1 < pMin) (hp : ContinuousOn p (Icc 0 T))
    (hp_le : ∀ t ∈ Icc 0 T, pMin ≤ p t) (hw : ContinuousOn w (Icc 0 T))
    (hM : ∫ t in (0 : ℝ)..T, |w t| ^ p t ≤ M) :
    ∫ t in (0 : ℝ)..T, |w t| ^ pMin ≤ T + M := by
  have hpMin_pos : 0 < pMin := zero_lt_one.trans hpMin
  have hw_pMin_cont : ContinuousOn (fun t ↦ |w t| ^ pMin) (Icc 0 T) :=
    hw.norm.rpow_const fun _ _ ↦ Or.inr hpMin_pos.le
  have hw_pt_cont : ContinuousOn (fun t ↦ |w t| ^ p t) (Icc 0 T) :=
    ContinuousOn.rpow hw.norm hp fun t ht ↦
      Or.inr (hpMin_pos.trans_le (hp_le t ht))
  have hpointwise : ∀ t ∈ Icc 0 T, |w t| ^ pMin ≤ 1 + |w t| ^ p t := by
    intro t ht
    rcases le_or_gt |w t| 1 with hle1 | hgt1
    · have h1 : |w t| ^ pMin ≤ 1 := Real.rpow_le_one (abs_nonneg _) hle1 hpMin_pos.le
      have h2 : 0 ≤ |w t| ^ p t := Real.rpow_nonneg (abs_nonneg _) _
      linarith
    · have h1 : |w t| ^ pMin ≤ |w t| ^ p t :=
        Real.rpow_le_rpow_of_exponent_le hgt1.le (hp_le t ht)
      linarith
  have hint_mono : ∫ t in (0 : ℝ)..T, |w t| ^ pMin ≤
      ∫ t in (0 : ℝ)..T, (1 + |w t| ^ p t) :=
    intervalIntegral.integral_mono_on hT.le
      (hw_pMin_cont.intervalIntegrable_of_Icc hT.le)
      ((continuousOn_const.add hw_pt_cont).intervalIntegrable_of_Icc hT.le)
      hpointwise
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (hw_pt_cont.intervalIntegrable_of_Icc hT.le),
    intervalIntegral.integral_const (1 : ℝ), smul_eq_mul, sub_zero, mul_one] at hint_mono
  linarith

/-- **1D zero-mean `Lᵖ` Poincaré–Wirtinger inequality.** If `v` and `v'` are continuous on
`[0, T]` (`0 < T`), `1 < p`, `HasDerivAt v (v' t) t` holds on `(0, T)`, and
`intervalMean T v = 0`, then `∫ t in 0..T, |v t| ^ p ≤ T ^ p * ∫ t in 0..T, |v' t| ^ p`. -/
theorem integral_abs_rpow_le_poincare_of_intervalMean_eq_zero {T p : ℝ} {v v' : ℝ → ℝ}
    (hT : 0 < T) (hp : 1 < p) (hv : ContinuousOn v (Icc 0 T))
    (hv' : ContinuousOn v' (Icc 0 T)) (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt v (v' t) t)
    (hmean : intervalMean T v = 0) :
    ∫ t in (0 : ℝ)..T, |v t| ^ p ≤ T ^ p * ∫ t in (0 : ℝ)..T, |v' t| ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hv'_p_nonneg : 0 ≤ ∫ s in (0 : ℝ)..T, |v' s| ^ p :=
    intervalIntegral.integral_nonneg hT.le fun s _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hsup : ∀ t ∈ Icc 0 T,
      |v t| ≤ T ^ ((p - 1) / p) * (∫ s in (0 : ℝ)..T, |v' s| ^ p) ^ (1 / p) := fun t ht ↦
    (abs_le_integral_abs_deriv_of_intervalMean_eq_zero hT hv hv' hderiv hmean ht).trans
      (integral_abs_le_rpow_mul_integral_rpow hT hp hv')
  have hrpow_bound : ∀ t ∈ Icc 0 T,
      |v t| ^ p ≤ T ^ (p - 1) * ∫ s in (0 : ℝ)..T, |v' s| ^ p := by
    intro t ht
    calc |v t| ^ p
        ≤ (T ^ ((p - 1) / p) * (∫ s in (0 : ℝ)..T, |v' s| ^ p) ^ (1 / p)) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) (hsup t ht) hp_pos.le
      _ = (T ^ ((p - 1) / p)) ^ p * ((∫ s in (0 : ℝ)..T, |v' s| ^ p) ^ (1 / p)) ^ p :=
          Real.mul_rpow (Real.rpow_nonneg hT.le _) (Real.rpow_nonneg hv'_p_nonneg _)
      _ = T ^ (p - 1) * ∫ s in (0 : ℝ)..T, |v' s| ^ p := by
          rw [← Real.rpow_mul hT.le, ← Real.rpow_mul hv'_p_nonneg,
            div_mul_cancel₀ _ hp_pos.ne', one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hv_p_int : IntervalIntegrable (fun t ↦ |v t| ^ p) volume 0 T :=
    (hv.norm.rpow_const fun _ _ ↦ Or.inr hp_pos.le).intervalIntegrable_of_Icc hT.le
  calc ∫ t in (0 : ℝ)..T, |v t| ^ p
      ≤ ∫ _ in (0 : ℝ)..T, T ^ (p - 1) * ∫ s in (0 : ℝ)..T, |v' s| ^ p :=
        intervalIntegral.integral_mono_on hT.le hv_p_int intervalIntegrable_const hrpow_bound
    _ = T * (T ^ (p - 1) * ∫ s in (0 : ℝ)..T, |v' s| ^ p) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    _ = T ^ p * ∫ s in (0 : ℝ)..T, |v' s| ^ p := by
        rw [← mul_assoc]
        congr 1
        nth_rw 1 [← Real.rpow_one T]
        rw [← Real.rpow_add hT]
        ring_nf

/-- **1D `W^{1,p}([0, T]) ↪ C([0, T])` pointwise embedding bound.** For `0 < T`, `1 < p`, `v`
and `v'` continuous on `[0, T]` with `HasDerivAt v (v' t) t` on `(0, T)`, and `t ∈ [0, T]`,
`|v t| ≤ (T ^ (-(1 / p)) + T ^ ((p - 1) / p)) * (∫ |v|^p + ∫ |v'|^p) ^ (1 / p)`. -/
theorem abs_le_w1p_norm_of_continuousOn {T p : ℝ} {v v' : ℝ → ℝ}
    (hT : 0 < T) (hp : 1 < p) (hv : ContinuousOn v (Icc 0 T))
    (hv' : ContinuousOn v' (Icc 0 T)) (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt v (v' t) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |v t| ≤ (T ^ (-(1 / p)) + T ^ ((p - 1) / p)) *
      ((∫ s in (0 : ℝ)..T, |v s| ^ p) + (∫ s in (0 : ℝ)..T, |v' s| ^ p)) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have h1p_nonneg : 0 ≤ 1 / p := div_nonneg zero_le_one hp_pos.le
  have hv_p_nonneg : 0 ≤ ∫ s in (0 : ℝ)..T, |v s| ^ p :=
    intervalIntegral.integral_nonneg hT.le fun s _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hv'_p_nonneg : 0 ≤ ∫ s in (0 : ℝ)..T, |v' s| ^ p :=
    intervalIntegral.integral_nonneg hT.le fun s _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  set W := (∫ s in (0 : ℝ)..T, |v s| ^ p) + (∫ s in (0 : ℝ)..T, |v' s| ^ p)
  have hmean_bound : |intervalMean T v| ≤ T ^ (-(1 / p)) * W ^ (1 / p) := by
    have h1 : |intervalMean T v| ≤ T⁻¹ *
        (T ^ ((p - 1) / p) * (∫ s in (0 : ℝ)..T, |v s| ^ p) ^ (1 / p)) :=
      (abs_intervalMean_le hT v).trans
        (mul_le_mul_of_nonneg_left (integral_abs_le_rpow_mul_integral_rpow hT hp hv)
          (inv_nonneg.mpr hT.le))
    have hT_exp : T⁻¹ * T ^ ((p - 1) / p) = T ^ (-(1 / p)) := by
      rw [← Real.rpow_neg_one T, ← Real.rpow_add hT]
      congr 1
      field_simp [hp_pos.ne']
      ring
    calc |intervalMean T v|
        ≤ (T⁻¹ * T ^ ((p - 1) / p)) * (∫ s in (0 : ℝ)..T, |v s| ^ p) ^ (1 / p) := by
          linarith
      _ = T ^ (-(1 / p)) * (∫ s in (0 : ℝ)..T, |v s| ^ p) ^ (1 / p) := by rw [hT_exp]
      _ ≤ T ^ (-(1 / p)) * W ^ (1 / p) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hv_p_nonneg (le_add_of_nonneg_right hv'_p_nonneg) h1p_nonneg)
            (Real.rpow_nonneg hT.le _)
  have hosc_bound : |zeroMeanPart T v t| ≤ T ^ ((p - 1) / p) * W ^ (1 / p) := by
    calc |zeroMeanPart T v t|
        ≤ ∫ s in (0 : ℝ)..T, |v' s| :=
          abs_zeroMeanPart_le_integral_abs_deriv hT hv hv' hderiv ht
      _ ≤ T ^ ((p - 1) / p) * (∫ s in (0 : ℝ)..T, |v' s| ^ p) ^ (1 / p) :=
          integral_abs_le_rpow_mul_integral_rpow hT hp hv'
      _ ≤ T ^ ((p - 1) / p) * W ^ (1 / p) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hv'_p_nonneg (le_add_of_nonneg_left hv_p_nonneg) h1p_nonneg)
            (Real.rpow_nonneg hT.le _)
  calc |v t|
      = |intervalMean T v + zeroMeanPart T v t| := by
        rw [← eq_intervalMean_add_zeroMeanPart T v t]
    _ ≤ |intervalMean T v| + |zeroMeanPart T v t| := abs_add_le _ _
    _ ≤ T ^ (-(1 / p)) * W ^ (1 / p) + T ^ ((p - 1) / p) * W ^ (1 / p) :=
        add_le_add hmean_bound hosc_bound
    _ = (T ^ (-(1 / p)) + T ^ ((p - 1) / p)) * W ^ (1 / p) := by ring

end SobolevPoincare

/-! ## Part 3: Algebraic Root Bound `x^p - A x - B = 0` -/

section RpowLinearRoot

private lemma strictMonoOn_rpow_sub_linear_above {p A : ℝ} (B : ℝ) (hp : 1 < p) {x₀ : ℝ}
    (hx₀_pos : 0 < x₀) (hx₀_deriv : A ≤ p * x₀ ^ (p - 1)) :
    StrictMonoOn (fun x : ℝ ↦ x ^ p - A * x - B) (Ici x₀) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  refine strictMonoOn_of_deriv_pos (convex_Ici x₀) ?_ ?_
  · refine ((ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hp_pos.le).sub
      (continuousOn_const.mul continuousOn_id)).sub continuousOn_const
  · rw [interior_Ici]
    intro x hx
    have hx_pos : 0 < x := hx₀_pos.trans hx
    have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ p) (p * x ^ (p - 1)) x := by
      simpa only [mul_one] using Real.hasDerivAt_rpow_const (p := p) (Or.inl hx_pos.ne')
    have hd2 : HasDerivAt (fun y : ℝ ↦ A * y) A x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul A
    have hder : HasDerivAt (fun y : ℝ ↦ y ^ p - A * y - B) (p * x ^ (p - 1) - A) x := by
      simpa only [sub_zero] using (hd1.fun_sub hd2).fun_sub (hasDerivAt_const x B)
    rw [hder.deriv]
    have hlt : x₀ ^ (p - 1) < x ^ (p - 1) := Real.rpow_lt_rpow hx₀_pos.le hx hp1_pos
    linarith [mul_lt_mul_of_pos_left hlt hp_pos]

private lemma rpow_sub_linear_neg_at_stationary {p A B : ℝ} (hp : 1 < p)
    (hB : 0 < B) {x : ℝ} (hx : 0 < x) (hle : p * x ^ (p - 1) ≤ A) :
    x ^ p - A * x - B < 0 := by
  have hxp : p * x ^ p = p * x ^ (p - 1) * x := by
    rw [mul_assoc, ← Real.rpow_add_one hx.ne', sub_add_cancel]
  have h1 : p * x ^ p ≤ A * x := by
    rw [hxp]
    exact mul_le_mul_of_nonneg_right hle hx.le
  have hxp_pos : 0 < x ^ p := Real.rpow_pos_of_pos hx p
  have h2 : x ^ p < p * x ^ p := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hp hxp_pos
  linarith

/-- **Existence and uniqueness of the positive root of `x^p - A x - B = 0`.** For `1 < p`,
`0 ≤ A`, and `0 < B`, there exists a unique `R > 0` such that `R ^ p - A * R - B = 0`. -/
theorem existsUnique_pos_root_rpow_sub_linear {p A B : ℝ}
    (hp : 1 < p) (hA : 0 ≤ A) (hB : 0 < B) :
    ∃! R : ℝ, 0 < R ∧ R ^ p - A * R - B = 0 := by
  set F : ℝ → ℝ := fun x ↦ x ^ p - A * x - B
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hF_cont : ContinuousOn F (Ici 0) :=
    ((ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hp_pos.le).sub
      (continuousOn_const.mul continuousOn_id)).sub continuousOn_const
  set M := max 1 ((A + B + 1) ^ (1 / (p - 1)))
  have hM_ge_one : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge_one
  have hM_rpow : A + B + 1 ≤ M ^ (p - 1) := by
    have hAB_pos : 0 ≤ A + B + 1 := by linarith
    calc A + B + 1
        = ((A + B + 1) ^ (1 / (p - 1))) ^ (p - 1) := by
          rw [← Real.rpow_mul hAB_pos, one_div_mul_cancel hp1_pos.ne', Real.rpow_one]
      _ ≤ M ^ (p - 1) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hAB_pos _) (le_max_right _ _) hp1_pos.le
  have hFM_pos : 0 < F M := by
    have hMp : M ^ p = M ^ (p - 1) * M := by
      rw [← Real.rpow_add_one hM_pos.ne', sub_add_cancel]
    have h1 : (A + B + 1) * M ≤ M ^ p := by
      rw [hMp]
      exact mul_le_mul_of_nonneg_right hM_rpow hM_pos.le
    have h2 : B + 1 ≤ (B + 1) * M := by nlinarith
    change 0 < M ^ p - A * M - B
    nlinarith
  have hF0_neg : F 0 < 0 := by
    change 0 ^ p - A * 0 - B < 0
    rw [Real.zero_rpow hp_pos.ne']
    linarith
  have h0_mem : (0 : ℝ) ∈ Icc (F 0) (F M) := ⟨hF0_neg.le, hFM_pos.le⟩
  obtain ⟨R, hR_Icc, hFR⟩ :=
    intermediate_value_Icc hM_pos.le (hF_cont.mono Icc_subset_Ici_self) h0_mem
  have hR_pos : 0 < R := by
    rcases eq_or_lt_of_le hR_Icc.1 with rfl | hpos
    · linarith [hF0_neg, hFR]
    · exact hpos
  refine ⟨R, ⟨hR_pos, hFR⟩, ?_⟩
  rintro S ⟨hS_pos, hFS⟩
  have hR_deriv : A < p * R ^ (p - 1) := by
    by_contra! hle
    exact (rpow_sub_linear_neg_at_stationary hp hB hR_pos hle).ne hFR
  have hS_deriv : A < p * S ^ (p - 1) := by
    by_contra! hle
    exact (rpow_sub_linear_neg_at_stationary hp hB hS_pos hle).ne hFS
  have hm_pos : 0 < min R S := lt_min hR_pos hS_pos
  have hm_deriv : A ≤ p * (min R S) ^ (p - 1) := by
    rcases le_total R S with hRS | hSR
    · rw [min_eq_left hRS]
      exact hR_deriv.le
    · rw [min_eq_right hSR]
      exact hS_deriv.le
  have hmono := strictMonoOn_rpow_sub_linear_above B hp hm_pos hm_deriv
  exact (hmono.injOn (min_le_left R S) (min_le_right R S) (hFR.trans hFS.symm)).symm

/-- The unique positive root of `x ^ p - A * x - B = 0` when `1 < p`, `0 ≤ A`, and `0 < B`,
defaulting to `0` outside that parameter domain. -/
noncomputable def rpowLinearRoot (p A B : ℝ) : ℝ :=
  @dite _ (1 < p ∧ 0 ≤ A ∧ 0 < B) (Classical.propDecidable _)
    (fun h ↦ (existsUnique_pos_root_rpow_sub_linear h.1 h.2.1 h.2.2).exists.choose)
    (fun _ ↦ 0)

/-- Definitional characterization of `PaperLib.ODE.rpowLinearRoot` in the valid parameter
domain. -/
theorem rpowLinearRoot_def {p A B : ℝ} (hp : 1 < p) (hA : 0 ≤ A) (hB : 0 < B) :
    rpowLinearRoot p A B =
      (existsUnique_pos_root_rpow_sub_linear hp hA hB).exists.choose := by
  classical
  simp [rpowLinearRoot, hp, hA, hB]

/-- Positivity of `PaperLib.ODE.rpowLinearRoot p A B` for `1 < p`, `0 ≤ A`, and `0 < B`. -/
theorem rpowLinearRoot_pos {p A B : ℝ} (hp : 1 < p) (hA : 0 ≤ A) (hB : 0 < B) :
    0 < rpowLinearRoot p A B := by
  rw [rpowLinearRoot_def hp hA hB]
  exact (existsUnique_pos_root_rpow_sub_linear hp hA hB).exists.choose_spec.1

/-- The algebraic root identity `R ^ p - A * R - B = 0` satisfied by `R = rpowLinearRoot p A B`. -/
theorem rpowLinearRoot_eq {p A B : ℝ} (hp : 1 < p) (hA : 0 ≤ A) (hB : 0 < B) :
    (rpowLinearRoot p A B) ^ p - A * rpowLinearRoot p A B - B = 0 := by
  rw [rpowLinearRoot_def hp hA hB]
  exact (existsUnique_pos_root_rpow_sub_linear hp hA hB).exists.choose_spec.2

/-- **Algebraic subsolution bound.** If `1 < p`, `0 ≤ A`, `0 < B`, `0 ≤ x`, and
`x ^ p ≤ A * x + B`, then `x ≤ rpowLinearRoot p A B`. -/
theorem le_rpowLinearRoot_of_rpow_le {p A B x : ℝ}
    (hp : 1 < p) (hA : 0 ≤ A) (hB : 0 < B) (hx : 0 ≤ x)
    (hle : x ^ p ≤ A * x + B) :
    x ≤ rpowLinearRoot p A B := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · exact (rpowLinearRoot_pos hp hA hB).le
  · set R := rpowLinearRoot p A B
    have hR_pos : 0 < R := rpowLinearRoot_pos hp hA hB
    have hFR : R ^ p - A * R - B = 0 := rpowLinearRoot_eq hp hA hB
    by_contra! hgt
    have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
    have hR_pow1 : R ^ p = R ^ (p - 1) * R := by
      rw [← Real.rpow_add_one hR_pos.ne', sub_add_cancel]
    have hx_pow1 : x ^ p = x ^ (p - 1) * x := by
      rw [← Real.rpow_add_one hx_pos.ne', sub_add_cancel]
    have hAR_lt : A * R < R ^ p := by linarith
    have hA_lt_Rpow : A < R ^ (p - 1) := by
      rw [hR_pow1] at hAR_lt
      exact lt_of_mul_lt_mul_right hAR_lt hR_pos.le
    have hRpow_lt_xpow : R ^ (p - 1) < x ^ (p - 1) :=
      Real.rpow_lt_rpow hR_pos.le hgt hp1_pos
    have h1 : R ^ (p - 1) * x < x ^ (p - 1) * x :=
      mul_lt_mul_of_pos_right hRpow_lt_xpow hx_pos
    have h2 : A * (x - R) < R ^ (p - 1) * (x - R) :=
      mul_lt_mul_of_pos_right hA_lt_Rpow (sub_pos.mpr hgt)
    rw [hx_pow1] at hle
    linarith [hR_pow1]

end RpowLinearRoot

/-! ## Part 4: Elementary IVT Interval Lemma and Sharpness Witnesses -/

section IVTIntervalLemma

private lemma exists_ordered_crossing_mem_Icc {α β a b : ℝ} {φ : ℝ → ℝ}
    (hαβ : α ≤ β) (hab : a < b) (hφ : ContinuousOn φ (Icc α β))
    (hφα : φ α ≤ a) (hφβ : b ≤ φ β) :
    ∃ t₀ ∈ Icc α β, ∃ t₁ ∈ Icc α β, t₀ < t₁ ∧ φ t₀ = a ∧ φ t₁ = b ∧
      ∀ t ∈ Icc t₀ t₁, φ t ∈ Icc a b := by
  let U := Icc α β ∩ φ ⁻¹' Ici b
  have hβ_U : β ∈ U := ⟨right_mem_Icc.mpr hαβ, hφβ⟩
  have hU_closed : IsClosed U := hφ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hU_ne : U.Nonempty := ⟨β, hβ_U⟩
  have hU_bdd : BddBelow U := ⟨α, fun _ ht ↦ ht.1.1⟩
  set t₁ := sInf U
  have ht₁_mem : t₁ ∈ U := hU_closed.csInf_mem hU_ne hU_bdd
  have ht₁_Icc : t₁ ∈ Icc α β := ht₁_mem.1
  have hα_lt_t₁ : α < t₁ := by
    rcases eq_or_lt_of_le ht₁_Icc.1 with h_eq | hlt
    · exfalso
      have : b ≤ φ α := h_eq ▸ ht₁_mem.2
      linarith
    · exact hlt
  have hφ_lt_b : ∀ t ∈ Ico α t₁, φ t < b := by
    intro t ht
    by_contra! hge
    have ht_U : t ∈ U := ⟨⟨ht.1, ht.2.le.trans ht₁_Icc.2⟩, hge⟩
    exact ht.2.not_ge (csInf_le hU_bdd ht_U)
  have hφt₁ : φ t₁ = b := by
    apply le_antisymm _ ht₁_mem.2
    by_contra! hgt
    have ha_mem : b ∈ Icc (φ α) (φ t₁) := ⟨hφα.trans hab.le, hgt.le⟩
    obtain ⟨s, hs_Icc, hφs⟩ :=
      intermediate_value_Icc hα_lt_t₁.le
        (hφ.mono (Icc_subset_Icc le_rfl ht₁_Icc.2)) ha_mem
    rcases eq_or_lt_of_le hs_Icc.2 with rfl | hs_lt
    · linarith
    · exact (hφ_lt_b s ⟨hs_Icc.1, hs_lt⟩).ne hφs
  let L := Icc α t₁ ∩ φ ⁻¹' Iic a
  have hα_L : α ∈ L := ⟨⟨le_rfl, hα_lt_t₁.le⟩, hφα⟩
  have hL_closed : IsClosed L :=
    (hφ.mono (Icc_subset_Icc le_rfl ht₁_Icc.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hL_ne : L.Nonempty := ⟨α, hα_L⟩
  have hL_bdd : BddAbove L := ⟨t₁, fun _ ht ↦ ht.1.2⟩
  set t₀ := sSup L
  have ht₀_mem : t₀ ∈ L := hL_closed.csSup_mem hL_ne hL_bdd
  have ht₀_Icc_t₁ : t₀ ∈ Icc α t₁ := ht₀_mem.1
  have ht₀_Icc : t₀ ∈ Icc α β := ⟨ht₀_Icc_t₁.1, ht₀_Icc_t₁.2.trans ht₁_Icc.2⟩
  have ht₀_lt_t₁ : t₀ < t₁ := by
    rcases eq_or_lt_of_le ht₀_Icc_t₁.2 with h_eq | hlt
    · exfalso
      have : φ t₁ ≤ a := h_eq ▸ ht₀_mem.2
      linarith
    · exact hlt
  have ha_lt_φ : ∀ t ∈ Ioc t₀ t₁, a < φ t := by
    intro t ht
    by_contra! hle
    have ht_L : t ∈ L := ⟨⟨ht₀_Icc_t₁.1.trans ht.1.le, ht.2⟩, hle⟩
    exact ht.1.not_ge (le_csSup hL_bdd ht_L)
  have hφt₀ : φ t₀ = a := by
    apply le_antisymm ht₀_mem.2
    by_contra! hlt
    have ha_mem : a ∈ Icc (φ t₀) (φ t₁) := ⟨hlt.le, hφt₁ ▸ hab.le⟩
    obtain ⟨s, hs_Icc, hφs⟩ :=
      intermediate_value_Icc ht₀_lt_t₁.le
        (hφ.mono (Icc_subset_Icc ht₀_Icc.1 ht₁_Icc.2)) ha_mem
    rcases eq_or_lt_of_le hs_Icc.1 with rfl | hs_gt
    · linarith
    · exact (ha_lt_φ s ⟨hs_gt, hs_Icc.2⟩).ne' hφs
  refine ⟨t₀, ht₀_Icc, t₁, ht₁_Icc, ht₀_lt_t₁, hφt₀, hφt₁, ?_⟩
  intro t ht
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · exact hφt₀.ge
    · exact (ha_lt_φ t ⟨hgt, ht.2⟩).le
  · rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact hφt₁.le
    · exact (hφ_lt_b t ⟨ht₀_Icc_t₁.1.trans ht.1, hlt⟩).le

/-- **Elementary intermediate-value subinterval lemma.** If `a < b`, `φ` is continuous on `[0, T]`,
and `φ τ₀ ≤ a`, `b ≤ φ τ₁` for some `τ₀, τ₁ ∈ [0, T]`, then there exist `t₀, t₁ ∈ [0, T]` with
`φ t₀ = a` and `φ t₁ = b` such that `φ` stays inside `[a, b]` on the closed subinterval between
`t₀` and `t₁`. -/
theorem exists_eq_endpoints_mem_Icc_of_continuousOn {T a b τ₀ τ₁ : ℝ} {φ : ℝ → ℝ}
    (hab : a < b) (hφ : ContinuousOn φ (Set.Icc 0 T))
    (hτ₀ : τ₀ ∈ Set.Icc 0 T) (hτ₁ : τ₁ ∈ Set.Icc 0 T)
    (hφ₀ : φ τ₀ ≤ a) (hφ₁ : b ≤ φ τ₁) :
    ∃ t₀ ∈ Set.Icc 0 T, ∃ t₁ ∈ Set.Icc 0 T, φ t₀ = a ∧ φ t₁ = b ∧
      (t₀ < t₁ → ∀ t ∈ Set.Icc t₀ t₁, φ t ∈ Set.Icc a b) ∧
      (t₁ < t₀ → ∀ t ∈ Set.Icc t₁ t₀, φ t ∈ Set.Icc a b) := by
  rcases le_total τ₀ τ₁ with hle | hge
  · have hsub : Icc τ₀ τ₁ ⊆ Icc 0 T := Icc_subset_Icc hτ₀.1 hτ₁.2
    obtain ⟨t₀, ht₀, t₁, ht₁, hlt, hφt₀, hφt₁, hrange⟩ :=
      exists_ordered_crossing_mem_Icc hle hab (hφ.mono hsub) hφ₀ hφ₁
    exact ⟨t₀, hsub ht₀, t₁, hsub ht₁, hφt₀, hφt₁,
      fun _ ↦ hrange, fun hgt ↦ absurd hgt hlt.not_gt⟩
  · let ψ : ℝ → ℝ := fun s ↦ φ (T - s)
    have hψ_cont : ContinuousOn ψ (Icc (T - τ₀) (T - τ₁)) := by
      refine hφ.comp (continuousOn_const.sub continuousOn_id) ?_
      intro s hs
      exact ⟨by linarith [hs.2, hτ₁.1], by linarith [hs.1, hτ₀.2]⟩
    have hle' : T - τ₀ ≤ T - τ₁ := by linarith
    have hψ₀ : ψ (T - τ₀) ≤ a := by simpa [ψ] using hφ₀
    have hψ₁ : b ≤ ψ (T - τ₁) := by simpa [ψ] using hφ₁
    obtain ⟨s₀, hs₀, s₁, hs₁, hlt, hψs₀, hψs₁, hrange⟩ :=
      exists_ordered_crossing_mem_Icc hle' hab hψ_cont hψ₀ hψ₁
    refine ⟨T - s₀, ⟨by linarith [hs₀.2, hτ₁.1], by linarith [hs₀.1, hτ₀.2]⟩,
      T - s₁, ⟨by linarith [hs₁.2, hτ₁.1], by linarith [hs₁.1, hτ₀.2]⟩,
      hψs₀, hψs₁, fun hgt ↦ absurd (by linarith : s₁ < s₀) hlt.not_gt, ?_⟩
    intro _ t ht
    have hs_mem : T - t ∈ Icc s₀ s₁ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa [ψ] using hrange (T - t) hs_mem

end IVTIntervalLemma

/-! ## Concrete Witnesses and Sharpness -/

section Witnesses

/-- **Sharpness witness for the zero-mean `L^∞`–`L¹` Sobolev bound.** On `[0, T]` (`0 < T`),
the affine function `v(t) = t` has `zeroMeanPart T id T = T / 2`, attaining half the `L¹` norm
`∫ s in 0..T, |1| = T` of its derivative. -/
theorem abs_zeroMeanPart_eq_half_period_of_affine {T : ℝ} (hT : 0 < T) :
    |zeroMeanPart T (fun t ↦ t) T| = T / 2 ∧
      ∫ _ in (0 : ℝ)..T, |(1 : ℝ)| = T := by
  have h_int : ∫ t in (0 : ℝ)..T, t = T ^ 2 / 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t * t / 2)
      (f' := fun t : ℝ ↦ t) (a := 0) (b := T)
      (fun x _ ↦ by
        have hd : HasDerivAt (fun t : ℝ ↦ t * t) (2 * x) x := by
          simpa [two_mul] using (hasDerivAt_id' x).fun_mul (hasDerivAt_id' x)
        simpa using hd.div_const 2)
      (continuous_id.intervalIntegrable 0 T)
    simpa [sq] using hftc
  have h_mean : intervalMean T (fun t ↦ t) = T / 2 := by
    rw [intervalMean, h_int]
    field_simp [hT.ne']
  refine ⟨?_, ?_⟩
  · rw [zeroMeanPart_apply, h_mean, show T - T / 2 = T / 2 by ring, abs_of_pos (half_pos hT)]
  · simp [abs_of_pos zero_lt_one, intervalIntegral.integral_const]

/-- **Sharpness of the zero-mean hypothesis.** Without `intervalMean T v = 0`, the nonzero
constant function `v(t) = 1` on `[0, 1]` violates `|v(t)| ≤ ∫ s in 0..1, |v'(s)|`. -/
theorem not_abs_le_integral_abs_deriv_without_zeroMean :
    ∃ v : ℝ → ℝ, ContinuousOn v (Icc 0 1) ∧
      (∀ t ∈ Ioo 0 1, HasDerivAt v 0 t) ∧
      ¬ (∀ t ∈ Icc 0 1, |v t| ≤ ∫ _ in (0 : ℝ)..1, |(0 : ℝ)|) := by
  refine ⟨fun _ ↦ 1, continuousOn_const, fun t _ ↦ hasDerivAt_const t 1, ?_⟩
  intro h
  have h0 := h 0 (left_mem_Icc.mpr zero_le_one)
  simp only [abs_one, abs_zero, intervalIntegral.integral_zero] at h0
  linarith

/-- **Concrete evaluation witness for `PaperLib.ODE.rpowLinearRoot`.** For `p = 2`, `A = 0`,
`B = 1`, the unique positive root of `x ^ 2 - 0 * x - 1 = 0` is
`rpowLinearRoot 2 0 1 = 1`. -/
theorem rpowLinearRoot_two_zero_one :
    rpowLinearRoot 2 0 1 = 1 := by
  have huniq := existsUnique_pos_root_rpow_sub_linear (p := 2) (A := 0) (B := 1)
    one_lt_two le_rfl zero_lt_one
  refine huniq.unique ⟨rpowLinearRoot_pos one_lt_two le_rfl zero_lt_one,
    rpowLinearRoot_eq one_lt_two le_rfl zero_lt_one⟩ ⟨zero_lt_one, ?_⟩
  norm_num

/-- **Concrete witness for `PaperLib.ODE.exists_eq_endpoints_mem_Icc_of_continuousOn`.**
The function `φ(t) = 2 * t` on `[0, 2]` crosses `[1, 3]` on a subinterval `[t₀, t₁] ⊆ [0, 2]`. -/
private theorem exists_eq_endpoints_mem_Icc_witness :
    ∃ t₀ ∈ Icc (0 : ℝ) 2, ∃ t₁ ∈ Icc (0 : ℝ) 2,
      2 * t₀ = 1 ∧ 2 * t₁ = 3 ∧
      (t₀ < t₁ → ∀ t ∈ Icc t₀ t₁, 2 * t ∈ Icc (1 : ℝ) 3) ∧
      (t₁ < t₀ → ∀ t ∈ Icc t₁ t₀, 2 * t ∈ Icc (1 : ℝ) 3) := by
  exact exists_eq_endpoints_mem_Icc_of_continuousOn (T := 2) (a := 1) (b := 3)
    (τ₀ := 0) (τ₁ := 2) (φ := fun t ↦ 2 * t)
    (by norm_num) (continuousOn_const.mul continuousOn_id)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Witnesses

end PaperLib.ODE
