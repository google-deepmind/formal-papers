/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.BihariOsgood
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Local Osgood Moduli and Equilibrium Non-Reachability in Normed Spaces

Local Osgood moduli at the origin and finite-time equilibrium non-reachability for absolutely
continuous curves in arbitrary real normed spaces:

1. **Local Osgood moduli (`ODE.IsLocalOsgoodModulus`)**: regularity, monotonicity, vanishing,
   positivity, and reciprocal divergence on `[0, r]`, scaling/restriction/comparison API, exact
   clamping bridge `ODE.isLocalOsgoodModulus_iff_isOsgoodModulus_min` to `ODE.IsOsgoodModulus`, and
   canonical positive/negative moduli (`id`, `s ↦ c * s`, `ODE.logOsgoodModulus`, sublinear powers,
   and `ODE.logPowModulus p`).
2. **Normed-space AC norm comparison**: absolute continuity of `t ↦ ‖x t‖`,
   `|deriv (fun s ↦ ‖x s‖) t| ≤ ‖v t‖` a.e., and `∫ s in ‖x b‖..‖x a‖, (ω s)⁻¹ ≤ ∫ τ in a..b, ℓ τ`.
3. **Equilibrium non-reachability**: local Osgood non-reachability
   (`ODE.ne_zero_of_isLocalOsgoodModulus`), linear-growth Lyapunov exponential lower bounds, local
   linear-growth and Carathéodory–Lipschitz non-reachability, plus positive and sharpness witnesses
   on `ℝ`.

## Main declarations

* `ODE.IsLocalOsgoodModulus`, `ODE.isLocalOsgoodModulus_def`, `ODE.isLocalOsgoodModulus_iff`,
  `ODE.IsLocalOsgoodModulus.{radius_pos,continuousOn,monotoneOn,map_zero,pos,nonneg}`,
  `ODE.IsLocalOsgoodModulus.{intervalIntegrable_inv,tendsto_integral_inv_of_pos,congr,const_mul}`,
  `ODE.IsLocalOsgoodModulus.{mono_radius,of_le_on_Ioc}`,
  `ODE.IsOsgoodModulus.isLocalOsgoodModulus`, `ODE.isLocalOsgoodModulus_iff_isOsgoodModulus_min`.
* `ODE.isLocalOsgoodModulus_id`, `ODE.isLocalOsgoodModulus_const_mul`, `ODE.logOsgoodModulus`,
  `ODE.continuousOn_logOsgoodModulus`, `ODE.monotoneOn_logOsgoodModulus`,
  `ODE.isLocalOsgoodModulus_logOsgoodModulus`, `ODE.not_isLocalOsgoodModulus_const_mul_rpow`,
  `ODE.not_exists_isLocalOsgoodModulus_ge_rpow`, `ODE.logPowModulus`,
  `ODE.continuousOn_logPowModulus`, `ODE.monotoneOn_logPowModulus`, `ODE.logPowModulus_pos`,
  `ODE.not_isLocalOsgoodModulus_logPowModulus`.
* `ODE.norm_absolutelyContinuousOnInterval`, `ODE.ae_abs_deriv_norm_le_of_ae_hasDerivAt`,
  `ODE.integral_inv_osgood_le_integral`.
* `ODE.ne_zero_of_isLocalOsgoodModulus`, `ODE.norm_ge_mul_exp_neg_integral_of_linear_growth`,
  `ODE.half_sq_norm_ge_mul_exp_neg_two_integral`, `ODE.ne_zero_of_local_linear_growth`,
  `ODE.ne_zero_of_local_lipschitz_zero`.
* `ODE.ne_zero_linear_singular_rate_witness`, `ODE.peanoExtinction`,
  `ODE.hasDerivAt_peanoExtinction`, `ODE.absolutelyContinuousOnInterval_peanoExtinction`,
  `ODE.exists_extinction_of_sqrt_modulus`, `ODE.exists_extinction_of_nonzero_at_zero`.

## References

* G. Díaz, J. I. Díaz, *Nonlinear evolution equations with a non-Lipschitz perturbation:
  convergence of successive approximations and uniqueness of solutions*, arXiv:2604.28086 (2026)
  (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace ODE

/-! ### Local Osgood moduli at the origin -/

section LocalOsgoodModulus

/-- A **local Osgood modulus** on `[0, r]` (`r > 0`) is continuous and nondecreasing on `[0, r]`,
vanishes at `0`, is strictly positive on `(0, r]`, and satisfies
`∫ s in ε..r, (ω s)⁻¹ → +∞` as `ε → 0⁺`. -/
def IsLocalOsgoodModulus (ω : ℝ → ℝ) (r : ℝ) : Prop :=
  0 < r ∧ ContinuousOn ω (Icc 0 r) ∧ MonotoneOn ω (Icc 0 r) ∧ ω 0 = 0 ∧
    (∀ s ∈ Ioc 0 r, 0 < ω s) ∧ Tendsto (fun ε ↦ ∫ s in ε..r, (ω s)⁻¹) (𝓝[>] 0) atTop

/-- Explicit defining formula for `ODE.IsLocalOsgoodModulus`. -/
theorem isLocalOsgoodModulus_def (ω : ℝ → ℝ) (r : ℝ) :
    IsLocalOsgoodModulus ω r = (0 < r ∧ ContinuousOn ω (Icc 0 r) ∧ MonotoneOn ω (Icc 0 r) ∧
      ω 0 = 0 ∧ (∀ s ∈ Ioc 0 r, 0 < ω s) ∧
      Tendsto (fun ε ↦ ∫ s in ε..r, (ω s)⁻¹) (𝓝[>] 0) atTop) :=
  rfl

@[simp, grind =]
theorem isLocalOsgoodModulus_iff {ω : ℝ → ℝ} {r : ℝ} :
    IsLocalOsgoodModulus ω r ↔ 0 < r ∧ ContinuousOn ω (Icc 0 r) ∧ MonotoneOn ω (Icc 0 r) ∧
      ω 0 = 0 ∧ (∀ s ∈ Ioc 0 r, 0 < ω s) ∧
      Tendsto (fun ε ↦ ∫ s in ε..r, (ω s)⁻¹) (𝓝[>] 0) atTop :=
  Iff.rfl

namespace IsLocalOsgoodModulus

variable {ω : ℝ → ℝ} {r : ℝ}

/-- The radius `r` of a local Osgood modulus is strictly positive. -/
theorem radius_pos (hω : IsLocalOsgoodModulus ω r) : 0 < r := hω.1

/-- A local Osgood modulus on `[0, r]` is continuous on `[0, r]`. -/
theorem continuousOn (hω : IsLocalOsgoodModulus ω r) : ContinuousOn ω (Icc 0 r) := hω.2.1

/-- A local Osgood modulus on `[0, r]` is nondecreasing on `[0, r]`. -/
theorem monotoneOn (hω : IsLocalOsgoodModulus ω r) : MonotoneOn ω (Icc 0 r) := hω.2.2.1

/-- A local Osgood modulus vanishes at `0`. -/
theorem map_zero (hω : IsLocalOsgoodModulus ω r) : ω 0 = 0 := hω.2.2.2.1

/-- A local Osgood modulus on `[0, r]` is strictly positive on `(0, r]`. -/
theorem pos (hω : IsLocalOsgoodModulus ω r) {s : ℝ} (hs : s ∈ Ioc 0 r) : 0 < ω s :=
  hω.2.2.2.2.1 s hs

/-- A local Osgood modulus on `[0, r]` is nonnegative on `[0, r]`. -/
theorem nonneg (hω : IsLocalOsgoodModulus ω r) {s : ℝ} (hs : s ∈ Icc 0 r) : 0 ≤ ω s := by
  rcases hs.1.eq_or_lt with rfl | hs0
  · simp [hω.map_zero]
  · exact (hω.pos ⟨hs0, hs.2⟩).le

private lemma intervalIntegrable_inv_of_pos_on_Ioc {ω : ℝ → ℝ} {r a b : ℝ}
    (hcont : ContinuousOn ω (Icc 0 r)) (hpos : ∀ s ∈ Ioc 0 r, 0 < ω s)
    (ha : a ∈ Ioc 0 r) (hb : b ∈ Ioc 0 r) :
    IntervalIntegrable (fun s ↦ (ω s)⁻¹) volume a b := by
  have hsub : uIcc a b ⊆ Ioc 0 r :=
    fun s hs ↦ ⟨(lt_min ha.1 hb.1).trans_le hs.1, hs.2.trans (max_le ha.2 hb.2)⟩
  exact ((hcont.mono (hsub.trans Ioc_subset_Icc_self)).inv₀ fun s hs ↦
    (hpos s (hsub hs)).ne').intervalIntegrable

/-- The reciprocal `(ω s)⁻¹` is interval-integrable between any two points of `(0, r]`. -/
theorem intervalIntegrable_inv (hω : IsLocalOsgoodModulus ω r) {a b : ℝ}
    (ha : a ∈ Ioc 0 r) (hb : b ∈ Ioc 0 r) :
    IntervalIntegrable (fun s ↦ (ω s)⁻¹) volume a b :=
  intervalIntegrable_inv_of_pos_on_Ioc hω.continuousOn (fun _ ↦ hω.pos) ha hb

/-- The reciprocal integral `∫ s in ε..δ, (ω s)⁻¹` diverges as `ε → 0⁺` for any `δ ∈ (0, r]`. -/
theorem tendsto_integral_inv_of_pos (hω : IsLocalOsgoodModulus ω r) {δ : ℝ}
    (hδ0 : 0 < δ) (hδr : δ ≤ r) :
    Tendsto (fun ε ↦ ∫ s in ε..δ, (ω s)⁻¹) (𝓝[>] 0) atTop := by
  have hshift : Tendsto (fun ε ↦ (∫ s in ε..r, (ω s)⁻¹) - ∫ s in δ..r, (ω s)⁻¹)
      (𝓝[>] 0) atTop := by
    simpa only [sub_eq_add_neg] using hω.2.2.2.2.2.atTop_add tendsto_const_nhds
  refine hshift.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ0] with ε hε
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (hω.intervalIntegrable_inv ⟨hε.1, hε.2.le.trans hδr⟩ ⟨hδ0, hδr⟩)
    (hω.intervalIntegrable_inv ⟨hδ0, hδr⟩ ⟨hω.radius_pos, le_rfl⟩)]

/-- Congruence of `ODE.IsLocalOsgoodModulus` under pointwise agreement on `[0, r]`. -/
theorem congr {ω₁ ω₂ : ℝ → ℝ} (hω : IsLocalOsgoodModulus ω₁ r) (h : EqOn ω₁ ω₂ (Icc 0 r)) :
    IsLocalOsgoodModulus ω₂ r := by
  refine ⟨hω.radius_pos, hω.continuousOn.congr h.symm, hω.monotoneOn.congr h,
    by rw [← h (left_mem_Icc.mpr hω.radius_pos.le), hω.map_zero],
    fun _ hs ↦ by rw [← h (Ioc_subset_Icc_self hs)]; exact hω.pos hs, hω.2.2.2.2.2.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hω.radius_pos] with ε hε
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hε.2.le] at hs; rw [h ⟨hε.1.le.trans hs.1, hs.2⟩]

/-- Positive scalar multiples `s ↦ c * ω s` (`c > 0`) preserve `ODE.IsLocalOsgoodModulus`. -/
theorem const_mul (hω : IsLocalOsgoodModulus ω r) {c : ℝ} (hc : 0 < c) :
    IsLocalOsgoodModulus (fun s ↦ c * ω s) r := by
  refine ⟨hω.radius_pos, continuousOn_const.mul hω.continuousOn,
    fun x hx y hy hxy ↦ mul_le_mul_of_nonneg_left (hω.monotoneOn hx hy hxy) hc.le,
    by simp [hω.map_zero], fun _ hs ↦ mul_pos hc (hω.pos hs),
    (Tendsto.const_mul_atTop (inv_pos.mpr hc) hω.2.2.2.2.2).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε _
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ (mul_inv c _).symm

/-- Restricting the radius of a local Osgood modulus to `r₁ ∈ (0, r₂]` preserves the property. -/
theorem mono_radius {r₁ r₂ : ℝ} (hω : IsLocalOsgoodModulus ω r₂) (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    IsLocalOsgoodModulus ω r₁ :=
  ⟨hr₁, hω.continuousOn.mono (Icc_subset_Icc_right hle),
    hω.monotoneOn.mono (Icc_subset_Icc_right hle), hω.map_zero,
    fun _ hs ↦ hω.pos ⟨hs.1, hs.2.trans hle⟩, hω.tendsto_integral_inv_of_pos hr₁ hle⟩

/-- **Comparison test for local Osgood moduli.**
A continuous nondecreasing function `ω₁` on `[0, r]` with `ω₁ 0 = 0` and `ω₁ > 0` on `(0, r]`
dominated by a local Osgood modulus `ω₂` on `(0, η]` (`0 < η ≤ r`) is a local Osgood modulus. -/
theorem of_le_on_Ioc {ω₁ ω₂ : ℝ → ℝ} {η : ℝ}
    (hcont : ContinuousOn ω₁ (Icc 0 r)) (hmono : MonotoneOn ω₁ (Icc 0 r))
    (h0 : ω₁ 0 = 0) (hpos : ∀ s ∈ Ioc 0 r, 0 < ω₁ s)
    (hω₂ : IsLocalOsgoodModulus ω₂ r) (hη0 : 0 < η) (hηr : η ≤ r)
    (hle : ∀ s ∈ Ioc 0 η, ω₁ s ≤ ω₂ s) :
    IsLocalOsgoodModulus ω₁ r := by
  refine ⟨hω₂.radius_pos, hcont, hmono, h0, hpos, tendsto_atTop_mono' (𝓝[>] 0) ?_
    ((hω₂.tendsto_integral_inv_of_pos hη0 hηr).atTop_add
      (tendsto_const_nhds (x := ∫ s in η..r, (ω₁ s)⁻¹)))⟩
  filter_upwards [Ioo_mem_nhdsGT hη0] with ε hε
  have hεr : ε ∈ Ioc 0 r := ⟨hε.1, hε.2.le.trans hηr⟩
  have hmono_int : (∫ s in ε..η, (ω₂ s)⁻¹) ≤ ∫ s in ε..η, (ω₁ s)⁻¹ :=
    intervalIntegral.integral_mono_on hε.2.le
      (hω₂.intervalIntegrable_inv hεr ⟨hη0, hηr⟩)
      (intervalIntegrable_inv_of_pos_on_Ioc hcont hpos hεr ⟨hη0, hηr⟩) fun s hs ↦
        inv_anti₀ (hpos s ⟨hε.1.trans_le hs.1, hs.2.trans hηr⟩) (hle s ⟨hε.1.trans_le hs.1, hs.2⟩)
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_inv_of_pos_on_Ioc hcont hpos hεr ⟨hη0, hηr⟩)
    (intervalIntegrable_inv_of_pos_on_Ioc hcont hpos ⟨hη0, hηr⟩ ⟨hω₂.radius_pos, le_rfl⟩)]

end IsLocalOsgoodModulus

/-- Every global `ODE.IsOsgoodModulus` restricts to a local Osgood modulus on `[0, r]` (`r > 0`). -/
theorem IsOsgoodModulus.isLocalOsgoodModulus {ω : ℝ → ℝ} (hω : IsOsgoodModulus ω)
    {r : ℝ} (hr : 0 < r) : IsLocalOsgoodModulus ω r := by
  rcases isOsgoodModulus_iff.mp hω with ⟨hcont, hmono, h0, hpos, hdiv⟩
  exact ⟨hr, hcont.mono Icc_subset_Ici_self, hmono.mono Icc_subset_Ici_self, h0,
    fun s hs ↦ hpos s hs.1, hdiv r hr⟩

/-- **Bridge between local and global Osgood moduli.**
`ω` is a local Osgood modulus on `[0, r]` iff `0 < r` and `s ↦ ω (min s r)` is a global
`ODE.IsOsgoodModulus`. -/
theorem isLocalOsgoodModulus_iff_isOsgoodModulus_min {ω : ℝ → ℝ} {r : ℝ} :
    IsLocalOsgoodModulus ω r ↔ 0 < r ∧ IsOsgoodModulus (fun s ↦ ω (min s r)) := by
  constructor
  · intro hω
    have hmaps : MapsTo (fun s ↦ min s r) (Ici 0) (Icc 0 r) :=
      fun s hs ↦ ⟨le_min hs hω.radius_pos.le, min_le_right s r⟩
    have hcont_ext : ContinuousOn (fun s ↦ ω (min s r)) (Ici 0) :=
      hω.continuousOn.comp (continuous_id.min continuous_const).continuousOn hmaps
    have hpos_ext : ∀ s > 0, 0 < ω (min s r) :=
      fun s hs ↦ hω.pos ⟨lt_min hs hω.radius_pos, min_le_right s r⟩
    refine ⟨hω.radius_pos, isOsgoodModulus_iff.mpr ⟨hcont_ext,
      fun x hx y hy hxy ↦ hω.monotoneOn (hmaps hx) (hmaps hy) (min_le_min_right r hxy),
      by simp [min_eq_left hω.radius_pos.le, hω.map_zero], hpos_ext, fun δ hδ ↦ ?_⟩⟩
    let δ₀ : ℝ := min δ r
    have hδ₀ : 0 < δ₀ := lt_min hδ hω.radius_pos
    refine ((hω.tendsto_integral_inv_of_pos hδ₀ (min_le_right δ r)).atTop_add
      (tendsto_const_nhds (x := ∫ s in δ₀..δ, (ω (min s r))⁻¹))).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with ε hε
    have hcongr : (∫ s in ε..δ₀, (ω s)⁻¹) = ∫ s in ε..δ₀, (ω (min s r))⁻¹ :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hε.2.le] at hs; rw [min_eq_left (hs.2.trans (min_le_right δ r))]
    rw [hcongr]
    simpa only [bihariPrimitive_def] using bihariPrimitive_add_adjacent
      (hcont_ext.mono Ioi_subset_Ici_self) hpos_ext hε.1 hδ₀ hδ
  · rintro ⟨hr, hglob⟩
    exact (hglob.isLocalOsgoodModulus hr).congr fun s hs ↦ congrArg ω (min_eq_left hs.2)

end LocalOsgoodModulus

/-! ### Canonical positive and negative local Osgood modulus witnesses -/

section ModulusWitnesses

private lemma tendsto_log_one_div_nhdsGT_zero :
    Tendsto (fun s : ℝ ↦ Real.log (1 / s)) (𝓝[>] 0) atTop :=
  (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr fun s ↦ by
    simp only [Function.comp_apply, one_div, Real.log_inv]

private lemma hasDerivAt_log_one_div {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.log (1 / x)) (-s⁻¹) s := by
  have h : (fun x : ℝ ↦ Real.log (1 / x)) = fun x ↦ -Real.log x := by
    ext x; rw [one_div, Real.log_inv]
  rw [h]; exact (Real.hasDerivAt_log hs).neg

private lemma log_one_div_ge_of_le_exp_neg {p s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ Real.exp (-p)) :
    p ≤ Real.log (1 / s) := by
  have hlog : Real.log s ≤ -p := by
    have := Real.log_le_log hs0 hs1; rwa [Real.log_exp] at this
  rw [one_div, Real.log_inv]; linarith

/-- The identity `id` is a local Osgood modulus on `[0, r]` for every `r > 0`. -/
theorem isLocalOsgoodModulus_id {r : ℝ} (hr : 0 < r) : IsLocalOsgoodModulus id r :=
  ((isOsgoodModulus_mul_max_zero one_pos).isLocalOsgoodModulus hr).congr fun s hs ↦ by
    simp [max_eq_left hs.1]

/-- For `c > 0` and `r > 0`, `s ↦ c * s` is a local Osgood modulus on `[0, r]`. -/
theorem isLocalOsgoodModulus_const_mul {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    IsLocalOsgoodModulus (fun s ↦ c * s) r :=
  (isLocalOsgoodModulus_id hr).const_mul hc

/-- The **logarithmic Osgood modulus** `ω(s) = s * log (1 / s)` for `s ≠ 0` and `ω(0) = 0`. -/
noncomputable def logOsgoodModulus (s : ℝ) : ℝ :=
  if s = 0 then 0 else s * Real.log (1 / s)

/-- Explicit defining formula for `ODE.logOsgoodModulus`. -/
theorem logOsgoodModulus_def (s : ℝ) :
    logOsgoodModulus s = if s = 0 then 0 else s * Real.log (1 / s) := rfl

@[simp, grind =]
theorem logOsgoodModulus_zero : logOsgoodModulus 0 = 0 := by simp [logOsgoodModulus]

theorem logOsgoodModulus_of_ne_zero {s : ℝ} (hs : s ≠ 0) :
    logOsgoodModulus s = s * Real.log (1 / s) := by simp [logOsgoodModulus, hs]

private lemma logOsgoodModulus_eq_neg_mul_log (s : ℝ) :
    logOsgoodModulus s = -(s * Real.log s) := by
  by_cases hs : s = 0
  · simp [hs]
  · rw [logOsgoodModulus_of_ne_zero hs, one_div, Real.log_inv, mul_neg]

/-- Continuity of `ODE.logOsgoodModulus` on `[0, ∞)`. -/
theorem continuousOn_logOsgoodModulus : ContinuousOn logOsgoodModulus (Ici 0) :=
  (continuous_neg.comp Real.continuous_mul_log).continuousOn.congr fun s _ ↦
    logOsgoodModulus_eq_neg_mul_log s

/-- Monotonicity of `ODE.logOsgoodModulus` on `[0, exp (-1)]`. -/
theorem monotoneOn_logOsgoodModulus :
    MonotoneOn logOsgoodModulus (Icc 0 (Real.exp (-1))) := by
  simpa only [funext logOsgoodModulus_eq_neg_mul_log] using
    Real.mul_log_strictAntiOn.antitoneOn.neg

/-- For every `r ∈ (0, exp (-1)]`, `ODE.logOsgoodModulus` is a local Osgood modulus on `[0, r]`. -/
theorem isLocalOsgoodModulus_logOsgoodModulus {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ Real.exp (-1)) :
    IsLocalOsgoodModulus logOsgoodModulus r := by
  have hcont : ContinuousOn logOsgoodModulus (Icc 0 r) :=
    continuousOn_logOsgoodModulus.mono Icc_subset_Ici_self
  have hpos : ∀ s ∈ Ioc 0 r, 0 < logOsgoodModulus s := fun s hs ↦ by
    rw [logOsgoodModulus_of_ne_zero hs.1.ne']
    exact mul_pos hs.1 (lt_of_lt_of_le zero_lt_one
      (log_one_div_ge_of_le_exp_neg hs.1 (hs.2.trans hr1)))
  refine ⟨hr0, hcont, monotoneOn_logOsgoodModulus.mono (Icc_subset_Icc_right hr1),
    logOsgoodModulus_zero, hpos, ?_⟩
  have hlim : Tendsto
      (fun ε : ℝ ↦ Real.log (Real.log (1 / ε)) - Real.log (Real.log (1 / r)))
      (𝓝[>] 0) atTop := by
    simpa only [sub_eq_add_neg, Function.comp_apply] using
      (Real.tendsto_log_atTop.comp tendsto_log_one_div_nhdsGT_zero).atTop_add tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr0] with ε hε
  let F : ℝ → ℝ := fun s ↦ -Real.log (Real.log (1 / s))
  have hF_deriv : ∀ s ∈ Icc ε r, HasDerivAt F ((logOsgoodModulus s)⁻¹) s := fun s hs ↦ by
    have hs0 : 0 < s := hε.1.trans_le hs.1
    have hlp : 0 < Real.log (1 / s) :=
      lt_of_lt_of_le zero_lt_one (log_one_div_ge_of_le_exp_neg hs0 (hs.2.trans hr1))
    refine ((hasDerivAt_log_one_div hs0.ne').log hlp.ne').neg.congr_deriv ?_
    rw [logOsgoodModulus_of_ne_zero hs0.ne']; field_simp [hs0.ne', hlp.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε.2.le
    (fun s hs ↦ (hF_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hF_deriv s (Ioo_subset_Icc_self hs))
    (IsLocalOsgoodModulus.intervalIntegrable_inv_of_pos_on_Ioc hcont hpos
      ⟨hε.1, hε.2.le⟩ ⟨hr0, le_rfl⟩)]
  simp only [F]; ring

/-- **Negative Hölder witness.**
For any `c, r : ℝ` and `α < 1`, `s ↦ c * s ^ α` is not a local Osgood modulus on `[0, r]`. -/
theorem not_isLocalOsgoodModulus_const_mul_rpow {c α r : ℝ} (hα1 : α < 1) :
    ¬ IsLocalOsgoodModulus (fun s ↦ c * s ^ α) r := by
  intro hω
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hpow0 : Tendsto (fun ε : ℝ ↦ ε ^ (1 - α)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow h1α.ne'] using
      (Real.continuousAt_rpow_const 0 (1 - α) (Or.inr h1α.le)).tendsto.mono_left nhdsWithin_le_nhds
  have hconv : Tendsto (fun ε ↦ ∫ s in ε..r, (c * s ^ α)⁻¹) (𝓝[>] 0)
      (𝓝 (c⁻¹ * (r ^ (1 - α) / (1 - α)))) := by
    refine (by simpa using ((tendsto_const_nhds.sub hpow0).div_const (1 - α)).const_mul c⁻¹ :
      Tendsto (fun ε : ℝ ↦ c⁻¹ * ((r ^ (1 - α) - ε ^ (1 - α)) / (1 - α))) (𝓝[>] 0) _).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hω.radius_pos] with ε hε
    have hcongr : (∫ s in ε..r, (c * s ^ α)⁻¹) = c⁻¹ * ∫ s in ε..r, s ^ (-α) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hε.2.le] at hs; rw [mul_inv, Real.rpow_neg (hε.1.le.trans hs.1)]
    rw [hcongr, integral_rpow (Or.inl (by linarith))]; ring_nf
  exact not_tendsto_nhds_of_tendsto_atTop hω.2.2.2.2.2 _ hconv

/-- **No local Osgood modulus dominates a sublinear Hölder power.**
For `c > 0`, `0 < α < 1`, and `r > 0`, no local Osgood modulus `ω` on `[0, r]` satisfies
`c * s ^ α ≤ ω s` on `(0, r]`. -/
theorem not_exists_isLocalOsgoodModulus_ge_rpow {c α r : ℝ}
    (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r) :
    ¬ ∃ ω, IsLocalOsgoodModulus ω r ∧ ∀ s ∈ Ioc 0 r, c * s ^ α ≤ ω s := by
  rintro ⟨ω, hω, hle⟩
  exact not_isLocalOsgoodModulus_const_mul_rpow hα1
    (hω.of_le_on_Ioc
      (continuousOn_const.mul fun s _ ↦
        (Real.continuousAt_rpow_const s α (Or.inr hα0.le)).continuousWithinAt)
      (fun x hx y _ hxy ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hxy hα0.le) hc.le)
      (by simp [Real.zero_rpow hα0.ne'])
      (fun s hs ↦ mul_pos hc (Real.rpow_pos_of_pos hs.1 α)) hr le_rfl hle)

/-- The **logarithmic-power modulus** `ω_p(s) = s * (log (1 / s)) ^ p` for `s ≠ 0` and
`ω_p(0) = 0`. -/
noncomputable def logPowModulus (p s : ℝ) : ℝ :=
  if s = 0 then 0 else s * (Real.log (1 / s)) ^ p

/-- Explicit defining formula for `ODE.logPowModulus`. -/
theorem logPowModulus_def (p s : ℝ) :
    logPowModulus p s = if s = 0 then 0 else s * (Real.log (1 / s)) ^ p := rfl

@[simp, grind =]
theorem logPowModulus_zero (p : ℝ) : logPowModulus p 0 = 0 := by simp [logPowModulus]

theorem logPowModulus_of_ne_zero {p s : ℝ} (hs : s ≠ 0) :
    logPowModulus p s = s * (Real.log (1 / s)) ^ p := by simp [logPowModulus, hs]

/-- Strict positivity of `ODE.logPowModulus p` on `(0, exp (-p)]` for `p > 0`. -/
theorem logPowModulus_pos {p s : ℝ} (hp : 0 < p) (hs : s ∈ Ioc 0 (Real.exp (-p))) :
    0 < logPowModulus p s := by
  rw [logPowModulus_of_ne_zero hs.1.ne']
  exact mul_pos hs.1 (Real.rpow_pos_of_pos (hp.trans_le (log_one_div_ge_of_le_exp_neg hs.1 hs.2)) p)

/-- Continuity of `ODE.logPowModulus p` on `[0, exp (-p)]` for every `p > 0`. -/
theorem continuousOn_logPowModulus {p : ℝ} (hp : 0 < p) :
    ContinuousOn (logPowModulus p) (Icc 0 (Real.exp (-p))) := by
  intro s hs
  rcases hs.1.eq_or_lt with rfl | hs0
  · rw [ContinuousWithinAt, logPowModulus_zero]
    have hgt : Tendsto (logPowModulus p) (𝓝[>] 0) (𝓝 0) := by
      refine ((isLittleO_rpow_exp_atTop p).tendsto_div_nhds_zero.comp
        tendsto_log_one_div_nhdsGT_zero).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [Function.comp_apply, Real.exp_log (one_div_pos.mpr hx), one_div, div_inv_eq_mul, mul_comm,
        ← one_div, logPowModulus_of_ne_zero hx.ne']
    have hIci : Tendsto (logPowModulus p) (𝓝[Ici (0 : ℝ)] 0) (𝓝 0) := by
      rw [← Ioi_union_left, nhdsWithin_union]
      refine tendsto_sup.mpr ⟨hgt, ?_⟩
      rw [nhdsWithin_singleton, tendsto_pure_left]
      exact fun U hU ↦ by simpa only [mem_preimage, logPowModulus_zero] using mem_of_mem_nhds hU
    exact hIci.mono_left (nhdsWithin_mono 0 Icc_subset_Ici_self)
  · have hlog_pos : 0 < Real.log (1 / s) := hp.trans_le (log_one_div_ge_of_le_exp_neg hs0 hs.2)
    have h1 : ContinuousAt (fun x : ℝ ↦ Real.log (1 / x)) s :=
      (Real.continuousAt_log (one_div_pos.mpr hs0).ne').comp
        (continuousAt_const.div continuousAt_id hs0.ne')
    have hcongr : logPowModulus p =ᶠ[𝓝 s] fun x ↦ x * (Real.log (1 / x)) ^ p := by
      filter_upwards [Ioi_mem_nhds hs0] with x hx; exact logPowModulus_of_ne_zero hx.ne'
    exact ((continuousAt_id.mul (h1.rpow_const (Or.inl hlog_pos.ne'))).congr
      hcongr.symm).continuousWithinAt

private lemma hasDerivAt_logPowModulus {p s : ℝ} (hp : 0 < p) (hs : s ∈ Ioo 0 (Real.exp (-p))) :
    HasDerivAt (logPowModulus p) ((Real.log (1 / s)) ^ (p - 1) * (Real.log (1 / s) - p)) s := by
  have hlog_pos : 0 < Real.log (1 / s) := hp.trans_le (log_one_div_ge_of_le_exp_neg hs.1 hs.2.le)
  have hmul := (hasDerivAt_id' s).mul
    ((hasDerivAt_log_one_div hs.1.ne').rpow_const (p := p) (Or.inl hlog_pos.ne'))
  have hcongr : logPowModulus p =ᶠ[𝓝 s] fun x ↦ x * (Real.log (1 / x)) ^ p := by
    filter_upwards [Ioi_mem_nhds hs.1] with x hx; exact logPowModulus_of_ne_zero hx.ne'
  refine (hmul.congr_of_eventuallyEq hcongr).congr_deriv ?_
  have hpow_eq : (Real.log (1 / s)) ^ p = (Real.log (1 / s)) ^ (p - 1) * Real.log (1 / s) := by
    rw [← Real.rpow_add_one hlog_pos.ne', sub_add_cancel]
  rw [hpow_eq]; field_simp [hs.1.ne']; ring

/-- Monotonicity of `ODE.logPowModulus p` on `[0, exp (-p)]` for every `p > 0`. -/
theorem monotoneOn_logPowModulus {p : ℝ} (hp : 0 < p) :
    MonotoneOn (logPowModulus p) (Icc 0 (Real.exp (-p))) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.exp (-p)))
    (continuousOn_logPowModulus hp) ?_ ?_
  · rw [interior_Icc]
    exact fun s hs ↦ (hasDerivAt_logPowModulus hp hs).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]; intro s hs
    rw [(hasDerivAt_logPowModulus hp hs).deriv]
    have hlog_ge : p ≤ Real.log (1 / s) := log_one_div_ge_of_le_exp_neg hs.1 hs.2.le
    exact mul_nonneg (Real.rpow_pos_of_pos (hp.trans_le hlog_ge) (p - 1)).le
      (sub_nonneg.mpr hlog_ge)

/-- **Sharpness of the logarithmic Osgood threshold.**
For `p > 1` and `r ∈ (0, exp (-p)]`, `ODE.logPowModulus p` is not a local Osgood modulus on
`[0, r]`. -/
theorem not_isLocalOsgoodModulus_logPowModulus {p r : ℝ}
    (hp : 1 < p) (hr0 : 0 < r) (hr1 : r ≤ Real.exp (-p)) :
    ¬ IsLocalOsgoodModulus (logPowModulus p) r := by
  intro hω
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpow0 : Tendsto (fun ε : ℝ ↦ (Real.log (1 / ε)) ^ (1 - p)) (𝓝[>] 0) (𝓝 0) :=
    ((tendsto_rpow_neg_atTop hp1).comp tendsto_log_one_div_nhdsGT_zero).congr fun ε ↦ by
      simp only [Function.comp_apply, show -(p - 1) = 1 - p by ring]
  have hconv : Tendsto (fun ε ↦ ∫ s in ε..r, (logPowModulus p s)⁻¹) (𝓝[>] 0)
      (𝓝 ((p - 1)⁻¹ * (Real.log (1 / r)) ^ (1 - p))) := by
    refine (by simpa using (tendsto_const_nhds.sub hpow0).const_mul (p - 1)⁻¹ :
      Tendsto (fun ε : ℝ ↦ (p - 1)⁻¹ * ((Real.log (1 / r)) ^ (1 - p) -
        (Real.log (1 / ε)) ^ (1 - p))) (𝓝[>] 0) _).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr0] with ε hε
    let G : ℝ → ℝ := fun s ↦ (p - 1)⁻¹ * (Real.log (1 / s)) ^ (1 - p)
    have hG_deriv : ∀ s ∈ Icc ε r, HasDerivAt G ((logPowModulus p s)⁻¹) s := fun s hs ↦ by
      have hs0 : 0 < s := hε.1.trans_le hs.1
      have hlog_pos : 0 < Real.log (1 / s) :=
        hp0.trans_le (log_one_div_ge_of_le_exp_neg hs0 (hs.2.trans hr1))
      refine (((hasDerivAt_log_one_div hs0.ne').rpow_const (p := 1 - p)
        (Or.inl hlog_pos.ne')).const_mul (p - 1)⁻¹).congr_deriv ?_
      rw [logPowModulus_of_ne_zero hs0.ne', show (1 - p - 1 : ℝ) = -p by ring,
        Real.rpow_neg hlog_pos.le, mul_inv]
      field_simp [hs0.ne', hp1.ne', (Real.rpow_pos_of_pos hlog_pos p).ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε.2.le
      (fun s hs ↦ (hG_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hG_deriv s (Ioo_subset_Icc_self hs))
      (hω.intervalIntegrable_inv ⟨hε.1, hε.2.le⟩ ⟨hr0, le_rfl⟩)]
    simp only [G]; ring
  exact not_tendsto_nhds_of_tendsto_atTop hω.2.2.2.2.2 _ hconv

end ModulusWitnesses

/-! ### Normed-space AC norm differential inequality and Osgood integral comparison -/

section ACComparison

/-- The norm `t ↦ ‖x t‖` of an absolutely continuous curve in a seminormed additive group is
absolutely continuous on the same interval. -/
theorem norm_absolutelyContinuousOnInterval {E : Type*} [SeminormedAddCommGroup E]
    {x : ℝ → E} {a b : ℝ} (hx : AbsolutelyContinuousOnInterval x a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ‖x t‖) a b :=
  lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hx

private lemma ae_differentiableAt_norm_of_ac {E : Type*} [SeminormedAddCommGroup E]
    {x : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hx : AbsolutelyContinuousOnInterval x a b) :
    ∀ᵐ t ∂volume.restrict (Icc a b), DifferentiableAt ℝ (fun s ↦ ‖x s‖) t := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(norm_absolutelyContinuousOnInterval hx).ae_differentiableAt] with t ht hmem
  exact ht (by rwa [uIcc_of_le hab])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma abs_deriv_norm_le_of_hasDerivAt {x : ℝ → E} {v : E} {t : ℝ}
    (hdiff : DifferentiableAt ℝ (fun s ↦ ‖x s‖) t) (hv : HasDerivAt x v t) :
    |deriv (fun s ↦ ‖x s‖) t| ≤ ‖v‖ := by
  refine le_of_tendsto_of_tendsto'
    (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).abs
    (hasDerivAt_iff_tendsto_slope.mp hv).norm fun s ↦ ?_
  simp only [slope, vsub_eq_sub, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le (x s) (x t)) (abs_nonneg _)

/-- **Normed-space AC norm derivative bound.**
If `x : ℝ → E` is absolutely continuous on `[a, b]` (`a ≤ b`) and has derivative `v t` almost
everywhere on `[a, b]`, then `|deriv (fun s ↦ ‖x s‖) t| ≤ ‖v t‖` almost everywhere on `[a, b]`. -/
theorem ae_abs_deriv_norm_le_of_ae_hasDerivAt {x v : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hx : AbsolutelyContinuousOnInterval x a b)
    (hv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (v t) t) :
    ∀ᵐ t ∂volume.restrict (Icc a b), |deriv (fun s ↦ ‖x s‖) t| ≤ ‖v t‖ := by
  filter_upwards [ae_differentiableAt_norm_of_ac hab hx, hv] with t hdiff hvt
  exact abs_deriv_norm_le_of_hasDerivAt hdiff hvt

/-- **Osgood integral comparison along nonvanishing AC trajectories.**
If `a ≤ b`, `x : ℝ → E` is absolutely continuous on `[a, b]` with `0 < ‖x t‖ ≤ r` on `[a, b]`, `ω`
is a local Osgood modulus on `[0, r]`, `ℓ` is integrable on `[a, b]`, and almost every `t ∈ [a, b]`
admits a derivative `v` of `x` with `‖v‖ ≤ ℓ t * ω ‖x t‖`, then
`∫ s in ‖x b‖..‖x a‖, (ω s)⁻¹ ≤ ∫ τ in a..b, ℓ τ`. -/
theorem integral_inv_osgood_le_integral {x : ℝ → E} {ω ℓ : ℝ → ℝ} {a b r : ℝ}
    (hab : a ≤ b) (hx : AbsolutelyContinuousOnInterval x a b)
    (hω : IsLocalOsgoodModulus ω r)
    (hnorm : ∀ t ∈ Icc a b, 0 < ‖x t‖ ∧ ‖x t‖ ≤ r)
    (hℓ : IntegrableOn ℓ (Icc a b))
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc a b),
      ∃ v, HasDerivAt x v t ∧ ‖v‖ ≤ ℓ t * ω ‖x t‖) :
    (∫ s in ‖x b‖..‖x a‖, (ω s)⁻¹) ≤ ∫ τ in a..b, ℓ τ := by
  let ωExt : ℝ → ℝ := fun s ↦ ω (min s r)
  rcases isOsgoodModulus_iff.mp (isLocalOsgoodModulus_iff_isOsgoodModulus_min.mp hω).2 with
    ⟨hcont_ext, _, _, hpos_ext, _⟩
  have hcont_Ioi : ContinuousOn ωExt (Ioi 0) := hcont_ext.mono Ioi_subset_Ici_self
  let F : ℝ → ℝ := bihariPrimitive ωExt r
  have hF_deriv : ∀ s > 0, HasDerivAt F (ωExt s)⁻¹ s :=
    fun s hs ↦ hasDerivAt_bihariPrimitive hω.radius_pos hs hcont_Ioi hpos_ext
  have hF_contDiffOn : ContDiffOn ℝ 1 F (Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun s hs ↦ (hF_deriv s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact (hcont_Ioi.inv₀ fun s hs ↦ (hpos_ext s hs).ne').congr fun s hs ↦ (hF_deriv s hs).deriv
  have hFu_ac : AbsolutelyContinuousOnInterval (F ∘ fun t ↦ ‖x t‖) a b := by
    refine (norm_absolutelyContinuousOnInterval hx).comp_of_contDiffAt ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [uIcc_of_le hab] at ht
    exact hF_contDiffOn.contDiffAt (Ioi_mem_nhds (hnorm t ht).1)
  have hFa_sub_Fb : F ‖x a‖ - F ‖x b‖ = ∫ s in ‖x b‖..‖x a‖, (ω s)⁻¹ := by
    have ha_mem : ‖x a‖ ∈ Ioc 0 r := hnorm a (left_mem_Icc.mpr hab)
    have hb_mem : ‖x b‖ ∈ Ioc 0 r := hnorm b (right_mem_Icc.mpr hab)
    have hadj := bihariPrimitive_add_adjacent hcont_Ioi hpos_ext hω.radius_pos hb_mem.1 ha_mem.1
    rw [show F ‖x a‖ - F ‖x b‖ = ∫ s in ‖x b‖..‖x a‖, (ωExt s)⁻¹ by
      simp only [F, bihariPrimitive_def] at hadj ⊢; linarith]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      simp only [ωExt, min_eq_left (hs.2.trans (max_le hb_mem.2 ha_mem.2))]
  have hle_ae : ∀ᵐ τ ∂volume.restrict (Icc a b), -deriv (F ∘ fun t ↦ ‖x t‖) τ ≤ ℓ τ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_differentiableAt_norm_of_ac hab hx,
      hderiv] with τ hτ hdiff ⟨v, hv, hv_le⟩
    have hτ_norm := hnorm τ hτ
    have hchain : HasDerivAt (F ∘ fun t ↦ ‖x t‖) ((ω ‖x τ‖)⁻¹ * deriv (fun t ↦ ‖x t‖) τ) τ := by
      simpa only [ωExt, min_eq_left hτ_norm.2] using
        (hF_deriv ‖x τ‖ hτ_norm.1).comp τ hdiff.hasDerivAt
    rw [hchain.deriv]
    have hωpos : 0 < ω ‖x τ‖ := hω.pos hτ_norm
    have hneg_le : -deriv (fun t ↦ ‖x t‖) τ ≤ ℓ τ * ω ‖x τ‖ :=
      (neg_le_abs _).trans ((abs_deriv_norm_le_of_hasDerivAt hdiff hv).trans hv_le)
    calc -((ω ‖x τ‖)⁻¹ * deriv (fun t ↦ ‖x t‖) τ)
        = (ω ‖x τ‖)⁻¹ * (-deriv (fun t ↦ ‖x t‖) τ) := by ring
      _ ≤ (ω ‖x τ‖)⁻¹ * (ℓ τ * ω ‖x τ‖) :=
          mul_le_mul_of_nonneg_left hneg_le (inv_pos.mpr hωpos).le
      _ = ℓ τ := by field_simp [hωpos.ne']
  calc (∫ s in ‖x b‖..‖x a‖, (ω s)⁻¹)
      = F ‖x a‖ - F ‖x b‖ := hFa_sub_Fb.symm
    _ = ∫ τ in a..b, -deriv (F ∘ fun t ↦ ‖x t‖) τ := by
        rw [intervalIntegral.integral_neg, hFu_ac.integral_deriv_eq_sub]
        simp only [Function.comp_apply]; ring
    _ ≤ ∫ τ in a..b, ℓ τ :=
        intervalIntegral.integral_mono_ae_restrict hab hFu_ac.intervalIntegrable_deriv.neg
          (hℓ.mono_set (uIcc_of_le hab ▸ Subset.rfl)).intervalIntegrable hle_ae

end ACComparison

/-! ### Equilibrium non-reachability theorems -/

section NonReachability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Osgood equilibrium non-reachability theorem.**
Let `x : ℝ → E` be locally absolutely continuous on `[a, T)` with `x a ≠ 0`, `ω` a local Osgood
modulus on `[0, r]`, and `ℓ` locally integrable on `[a, T)`. If for every `b ∈ [a, T)` and almost
every `t ∈ [a, b]`, `‖x t‖ ≤ r` implies `∃ v, HasDerivAt x v t ∧ ‖v‖ ≤ ℓ t * ω ‖x t‖`, then
`x t ≠ 0` for all `t ∈ [a, T)`. -/
theorem ne_zero_of_isLocalOsgoodModulus {x : ℝ → E} {ω ℓ : ℝ → ℝ} {a T r : ℝ}
    (hω : IsLocalOsgoodModulus ω r)
    (hx : ∀ b ∈ Ico a T, AbsolutelyContinuousOnInterval x a b)
    (ha : x a ≠ 0)
    (hℓ : ∀ b ∈ Ico a T, IntegrableOn ℓ (Icc a b))
    (hderiv : ∀ b ∈ Ico a T, ∀ᵐ t ∂volume.restrict (Icc a b),
      ‖x t‖ ≤ r → ∃ v, HasDerivAt x v t ∧ ‖v‖ ≤ ℓ t * ω ‖x t‖) :
    ∀ t ∈ Ico a T, x t ≠ 0 := by
  intro t₁ ht₁ ht₁_zero
  have hx_ac : AbsolutelyContinuousOnInterval x a t₁ := hx t₁ ht₁
  have hx_cont : ContinuousOn x (Icc a t₁) := by
    simpa only [uIcc_of_le ht₁.1] using hx_ac.continuousOn
  let Z : Set ℝ := Icc a t₁ ∩ x ⁻¹' {0}
  have hZ_bdd : BddBelow Z := ⟨a, fun _ hs ↦ hs.1.1⟩
  let tstar : ℝ := sInf Z
  have htstar_mem : tstar ∈ Z :=
    (hx_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).csInf_mem
      ⟨t₁, ⟨ht₁.1, le_rfl⟩, ht₁_zero⟩ hZ_bdd
  have htstar_zero : x tstar = 0 := htstar_mem.2
  have ha_lt : a < tstar := lt_of_le_of_ne htstar_mem.1.1 (fun h ↦ ha (h ▸ htstar_zero))
  have hne_before : ∀ t ∈ Ico a tstar, x t ≠ 0 := fun t ht hxt ↦
    not_lt_of_ge (csInf_le hZ_bdd ⟨⟨ht.1, ht.2.le.trans htstar_mem.1.2⟩, hxt⟩) ht.2
  have hnorm_cont : ContinuousOn (fun t ↦ ‖x t‖) (Icc a t₁) := hx_cont.norm
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (hnorm_cont tstar htstar_mem.1
      (Iio_mem_nhds (show ‖x tstar‖ < r by simp [htstar_zero, hω.radius_pos])))
  let t₀ : ℝ := max a (tstar - δ / 2)
  have ha_le_t₀ : a ≤ t₀ := le_max_left _ _
  have ht₀_lt : t₀ < tstar := max_lt ha_lt (by linarith)
  have hball_le : ∀ t ∈ Icc t₀ tstar, ‖x t‖ ≤ r := fun t ht ↦ by
    have hdist : dist t tstar < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
      linarith [le_max_right a (tstar - δ / 2), ht.1]
    exact (hball ⟨hdist, ⟨ha_le_t₀.trans ht.1, ht.2.trans htstar_mem.1.2⟩⟩).le
  have hℓ_abs : IntegrableOn (fun τ ↦ |ℓ τ|) (Icc t₀ tstar) :=
    ((hℓ t₁ ht₁).mono_set (Icc_subset_Icc ha_le_t₀ htstar_mem.1.2)).norm
  let M : ℝ := ∫ τ in Icc t₀ tstar, |ℓ τ|
  have hbound_ev : ∀ᶠ b in 𝓝[<] tstar, (∫ s in ‖x b‖..‖x t₀‖, (ω s)⁻¹) ≤ M := by
    filter_upwards [Ioo_mem_nhdsLT ht₀_lt] with b hb
    have hsub_t₁ : Icc t₀ b ⊆ Icc a t₁ := Icc_subset_Icc ha_le_t₀ (hb.2.le.trans htstar_mem.1.2)
    have hnorm_sub : ∀ t ∈ Icc t₀ b, 0 < ‖x t‖ ∧ ‖x t‖ ≤ r := fun t ht ↦
      ⟨norm_pos_iff.mpr (hne_before t ⟨ha_le_t₀.trans ht.1, ht.2.trans_lt hb.2⟩),
        hball_le t ⟨ht.1, ht.2.trans hb.2.le⟩⟩
    have hℓ_sub : IntegrableOn ℓ (Icc t₀ b) := (hℓ t₁ ht₁).mono_set hsub_t₁
    have hderiv_sub : ∀ᵐ t ∂volume.restrict (Icc t₀ b),
        ∃ v, HasDerivAt x v t ∧ ‖v‖ ≤ ℓ t * ω ‖x t‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae_restrict_of_subset hsub_t₁ (hderiv t₁ ht₁)] with t ht hdt
      exact hdt (hnorm_sub t ht).2
    have hcmp := integral_inv_osgood_le_integral hb.1.le
      (hx_ac.mono (by rw [uIcc_of_le hb.1.le, uIcc_of_le ht₁.1]; exact hsub_t₁))
      hω hnorm_sub hℓ_sub hderiv_sub
    have hM : (∫ τ in t₀..b, ℓ τ) ≤ M := by
      rw [intervalIntegral.integral_of_le hb.1.le]
      exact (integral_mono (hℓ_sub.mono_set Ioc_subset_Icc_self)
        (hℓ_sub.mono_set Ioc_subset_Icc_self).norm fun _ ↦ le_abs_self _).trans
        (integral_mono_measure
          (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hb.2.le)) le_rfl)
          (ae_of_all _ fun _ ↦ abs_nonneg _) hℓ_abs)
    exact hcmp.trans hM
  have htend_norm : Tendsto (fun b ↦ ‖x b‖) (𝓝[<] tstar) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont_lt : Tendsto (fun b ↦ ‖x b‖) (𝓝[Icc a t₁] tstar) (𝓝 0) := by
        simpa only [htstar_zero, norm_zero] using (hnorm_cont tstar htstar_mem.1).tendsto
      refine hcont_lt.mono_left (nhdsWithin_le_iff.mpr ?_)
      filter_upwards [Ioo_mem_nhdsLT ht₀_lt] with b hb
      exact ⟨ha_le_t₀.trans hb.1.le, hb.2.le.trans htstar_mem.1.2⟩
    · filter_upwards [Ioo_mem_nhdsLT ht₀_lt] with b hb
      exact norm_pos_iff.mpr (hne_before b ⟨ha_le_t₀.trans hb.1.le, hb.2⟩)
  have hdiv : Tendsto (fun b ↦ ∫ s in ‖x b‖..‖x t₀‖, (ω s)⁻¹) (𝓝[<] tstar) atTop :=
    (hω.tendsto_integral_inv_of_pos (norm_pos_iff.mpr (hne_before t₀ ⟨ha_le_t₀, ht₀_lt⟩))
      (hball_le t₀ ⟨le_rfl, ht₀_lt.le⟩)).comp htend_norm
  obtain ⟨_, hb_le, hb_gt⟩ := (hbound_ev.and (hdiv.eventually_gt_atTop M)).exists
  linarith

/-- **Linear-growth exponential norm lower bound along nonvanishing AC trajectories.**
If `a ≤ b`, `x : ℝ → E` is absolutely continuous on `[a, b]` with `0 < ‖x t‖` on `[a, b]`, `ℓ` is
integrable on `[a, b]`, and almost every `t ∈ [a, b]` admits a derivative `v` with
`‖v‖ ≤ ℓ t * ‖x t‖`, then `‖x a‖ * Real.exp (-∫ τ in a..b, ℓ τ) ≤ ‖x b‖`. -/
theorem norm_ge_mul_exp_neg_integral_of_linear_growth {x : ℝ → E} {ℓ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hx : AbsolutelyContinuousOnInterval x a b)
    (hpos : ∀ t ∈ Icc a b, 0 < ‖x t‖)
    (hℓ : IntegrableOn ℓ (Icc a b))
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc a b),
      ∃ v, HasDerivAt x v t ∧ ‖v‖ ≤ ℓ t * ‖x t‖) :
    ‖x a‖ * Real.exp (-∫ τ in a..b, ℓ τ) ≤ ‖x b‖ := by
  have hu_cont : ContinuousOn (fun t ↦ ‖x t‖) (Icc a b) := by
    simpa only [uIcc_of_le hab] using (norm_absolutelyContinuousOnInterval hx).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  have hcmp := integral_inv_osgood_le_integral hab hx
    (isLocalOsgoodModulus_id (lt_of_lt_of_le zero_lt_one (le_max_left 1 C)))
    (fun t ht ↦ ⟨hpos t ht, (le_trans (le_abs_self _) (hC t ht)).trans (le_max_right 1 C)⟩)
    hℓ hderiv
  have ha_pos : 0 < ‖x a‖ := hpos a (left_mem_Icc.mpr hab)
  have hb_pos : 0 < ‖x b‖ := hpos b (right_mem_Icc.mpr hab)
  rw [show (fun s : ℝ ↦ (id s)⁻¹) = fun s ↦ s⁻¹ from rfl, integral_inv_of_pos hb_pos ha_pos,
    Real.log_div ha_pos.ne' hb_pos.ne'] at hcmp
  have hexp := Real.exp_le_exp.mpr
    (show Real.log ‖x a‖ + -(∫ τ in a..b, ℓ τ) ≤ Real.log ‖x b‖ by linarith)
  rwa [Real.exp_add, Real.exp_log ha_pos, Real.exp_log hb_pos] at hexp

/-- **Quadratic Lyapunov energy lower bound under linear growth.**
Under the hypotheses of `ODE.norm_ge_mul_exp_neg_integral_of_linear_growth`,
`(1 / 2) * ‖x a‖ ^ 2 * Real.exp (-2 * ∫ τ in a..b, ℓ τ) ≤ (1 / 2) * ‖x b‖ ^ 2`. -/
theorem half_sq_norm_ge_mul_exp_neg_two_integral {x : ℝ → E} {ℓ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hx : AbsolutelyContinuousOnInterval x a b)
    (hpos : ∀ t ∈ Icc a b, 0 < ‖x t‖)
    (hℓ : IntegrableOn ℓ (Icc a b))
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc a b),
      ∃ v, HasDerivAt x v t ∧ ‖v‖ ≤ ℓ t * ‖x t‖) :
    (1 / 2) * ‖x a‖ ^ 2 * Real.exp (-2 * ∫ τ in a..b, ℓ τ) ≤ (1 / 2) * ‖x b‖ ^ 2 := by
  have hsq : (‖x a‖ * Real.exp (-∫ τ in a..b, ℓ τ)) ^ 2 ≤ ‖x b‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
      (norm_ge_mul_exp_neg_integral_of_linear_growth hab hx hpos hℓ hderiv) 2
  have hexp : (Real.exp (-∫ τ in a..b, ℓ τ)) ^ 2 = Real.exp (-2 * ∫ τ in a..b, ℓ τ) := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [mul_pow, hexp] at hsq; linarith

/-- **Local linear-growth equilibrium non-reachability.**
Specialization of `ODE.ne_zero_of_isLocalOsgoodModulus` to `ω = id`. -/
theorem ne_zero_of_local_linear_growth {x : ℝ → E} {ℓ : ℝ → ℝ} {a T r : ℝ}
    (hr : 0 < r)
    (hx : ∀ b ∈ Ico a T, AbsolutelyContinuousOnInterval x a b)
    (ha : x a ≠ 0)
    (hℓ : ∀ b ∈ Ico a T, IntegrableOn ℓ (Icc a b))
    (hderiv : ∀ b ∈ Ico a T, ∀ᵐ t ∂volume.restrict (Icc a b),
      ‖x t‖ ≤ r → ∃ v, HasDerivAt x v t ∧ ‖v‖ ≤ ℓ t * ‖x t‖) :
    ∀ t ∈ Ico a T, x t ≠ 0 :=
  ne_zero_of_isLocalOsgoodModulus (isLocalOsgoodModulus_id hr) hx ha hℓ hderiv

/-- **Local Carathéodory–Lipschitz equilibrium non-reachability.**
If `f : ℝ → E → E` satisfies `f t 0 = 0` on `[a, T)` and for every `b ∈ [a, T)` there exist `r > 0`
and `L` integrable on `[a, b]` with `‖f t y - f t z‖ ≤ L t * ‖y - z‖` for a.e. `t ∈ [a, b]` and
`y, z ∈ Metric.closedBall 0 r`, then every locally AC solution of `x'(t) = f t (x t)` a.e. on
`[a, T)` with `x a ≠ 0` satisfies `x t ≠ 0` for all `t ∈ [a, T)`. -/
theorem ne_zero_of_local_lipschitz_zero {f : ℝ → E → E} {x : ℝ → E} {a T : ℝ}
    (hf0 : ∀ t ∈ Ico a T, f t 0 = 0)
    (hlip : ∀ b ∈ Ico a T, ∃ r > 0, ∃ L : ℝ → ℝ, IntegrableOn L (Icc a b) ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        ∀ y ∈ Metric.closedBall (0 : E) r, ∀ z ∈ Metric.closedBall (0 : E) r,
          ‖f t y - f t z‖ ≤ L t * ‖y - z‖)
    (hx : ∀ b ∈ Ico a T, AbsolutelyContinuousOnInterval x a b)
    (ha : x a ≠ 0)
    (hsol : ∀ b ∈ Ico a T, ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (f t (x t)) t) :
    ∀ t ∈ Ico a T, x t ≠ 0 := by
  intro t₁ ht₁
  obtain ⟨b₀, ht₁_lt, hb₀_lt⟩ := exists_between ht₁.2
  obtain ⟨r, hr, L, hL, hL_ae⟩ := hlip b₀ ⟨ht₁.1.trans ht₁_lt.le, hb₀_lt⟩
  refine ne_zero_of_local_linear_growth (a := a) (T := b₀) (ℓ := L) hr
    (fun b hb ↦ hx b ⟨hb.1, hb.2.trans hb₀_lt⟩) ha
    (fun b hb ↦ hL.mono_set (Icc_subset_Icc_right hb.2.le))
    (fun b hb ↦ ?_) t₁ ⟨ht₁.1, ht₁_lt⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hb.2.le) hL_ae,
    hsol b ⟨hb.1, hb.2.trans hb₀_lt⟩] with t ht hlt hst hx_le
  refine ⟨f t (x t), hst, ?_⟩
  have hft0 : f t 0 = 0 := hf0 t ⟨ht.1, ht.2.trans_lt (hb.2.trans hb₀_lt)⟩
  simpa only [hft0, sub_zero] using hlt (x t) (by simpa [Metric.mem_closedBall] using hx_le) 0
    (by simp [hr.le])

end NonReachability

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma hasDerivAt_one_sub (t : ℝ) : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t :=
  (hasDerivAt_id t).const_sub 1

private lemma absolutelyContinuousOnInterval_one_sub (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun t : ℝ ↦ 1 - t) a b :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun s t ↦ by
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    rw [show (1 - s) - (1 - t) = -(s - t) by ring, abs_neg]).lipschitzOnWith
      |>.absolutelyContinuousOnInterval

/-- **Positive witness (locally integrable singular rate on `[0, 1)`).**
On `[0, 1)`, `x(t) = 1 - t` solves `x'(t) = -x(t) / (1 - t)` with `x(0) = 1 ≠ 0` and satisfies
every hypothesis of `ODE.ne_zero_of_local_lipschitz_zero`, yielding `1 - t ≠ 0` on `[0, 1)`. -/
theorem ne_zero_linear_singular_rate_witness :
    let f : ℝ → ℝ → ℝ := fun t y ↦ -y / (1 - t)
    let x : ℝ → ℝ := fun t ↦ 1 - t
    (∀ t ∈ Ico (0 : ℝ) 1, f t 0 = 0) ∧
    (∀ b ∈ Ico (0 : ℝ) 1, ∃ r > 0, ∃ L : ℝ → ℝ, IntegrableOn L (Icc 0 b) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 b),
        ∀ y ∈ Metric.closedBall (0 : ℝ) r, ∀ z ∈ Metric.closedBall (0 : ℝ) r,
          ‖f t y - f t z‖ ≤ L t * ‖y - z‖) ∧
    (∀ b ∈ Ico (0 : ℝ) 1, AbsolutelyContinuousOnInterval x 0 b) ∧
    x 0 ≠ 0 ∧
    (∀ b ∈ Ico (0 : ℝ) 1, ∀ᵐ t ∂volume.restrict (Icc 0 b), HasDerivAt x (f t (x t)) t) ∧
    (∀ t ∈ Ico (0 : ℝ) 1, x t ≠ 0) := by
  intro f x
  have hf0 : ∀ t ∈ Ico (0 : ℝ) 1, f t 0 = 0 := fun _ _ ↦ by simp [f]
  have hlip : ∀ b ∈ Ico (0 : ℝ) 1, ∃ r > 0, ∃ L : ℝ → ℝ, IntegrableOn L (Icc 0 b) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 b), ∀ y ∈ Metric.closedBall (0 : ℝ) r,
        ∀ z ∈ Metric.closedBall (0 : ℝ) r, ‖f t y - f t z‖ ≤ L t * ‖y - z‖ := fun b hb ↦ by
    refine ⟨1, one_pos, fun t ↦ (1 - t)⁻¹, ContinuousOn.integrableOn_Icc
      ((continuous_const.sub continuous_id).continuousOn.inv₀ fun t ht ↦
        sub_ne_zero.mpr (ht.2.trans_lt hb.2).ne'), ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht y _ z _
    have hpos : 0 < 1 - t := by linarith [ht.2, hb.2]
    have hdiff : f t y - f t z = -((1 - t)⁻¹ * (y - z)) := by
      simp only [f]; field_simp [hpos.ne']; ring
    rw [hdiff, norm_neg, norm_mul, Real.norm_of_nonneg (inv_pos.mpr hpos).le]
  have hx : ∀ b ∈ Ico (0 : ℝ) 1, AbsolutelyContinuousOnInterval x 0 b :=
    fun b _ ↦ absolutelyContinuousOnInterval_one_sub 0 b
  have ha : x 0 ≠ 0 := by norm_num [x]
  have hsol : ∀ b ∈ Ico (0 : ℝ) 1, ∀ᵐ t ∂volume.restrict (Icc 0 b),
      HasDerivAt x (f t (x t)) t := fun b hb ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hne : 1 - t ≠ 0 := by linarith [ht.2, hb.2]
    exact (hasDerivAt_one_sub t).congr_deriv (by simp only [f, x]; field_simp [hne])
  exact ⟨hf0, hlip, hx, ha, hsol, ne_zero_of_local_lipschitz_zero hf0 hlip hx ha hsol⟩

/-- The **Peano finite-time extinction curve** `t ↦ (max (1 - t) 0) ^ 2`. -/
def peanoExtinction (t : ℝ) : ℝ := (max (1 - t) 0) ^ 2

/-- Explicit defining formula for `ODE.peanoExtinction`. -/
theorem peanoExtinction_def (t : ℝ) : peanoExtinction t = (max (1 - t) 0) ^ 2 := rfl

@[simp, grind =]
theorem peanoExtinction_zero : peanoExtinction 0 = 1 := by norm_num [peanoExtinction]

@[simp, grind =]
theorem peanoExtinction_one : peanoExtinction 1 = 0 := by norm_num [peanoExtinction]

/-- `ODE.peanoExtinction` solves `x'(t) = -2 * Real.sqrt |x(t)|` everywhere on `ℝ`. -/
theorem hasDerivAt_peanoExtinction (t : ℝ) :
    HasDerivAt peanoExtinction (-2 * Real.sqrt |peanoExtinction t|) t := by
  rcases lt_trichotomy t 1 with ht | rfl | ht
  · have hcongr : peanoExtinction =ᶠ[𝓝 t] fun u ↦ (1 - u) ^ 2 := by
      filter_upwards [Iio_mem_nhds ht] with u hu
      simp only [peanoExtinction, max_eq_left (sub_nonneg.mpr hu.le)]
    refine (((hasDerivAt_one_sub t).pow 2).congr_of_eventuallyEq hcongr).congr_deriv ?_
    rw [peanoExtinction, max_eq_left (sub_nonneg.mpr ht.le), abs_of_nonneg (sq_nonneg (1 - t)),
      Real.sqrt_sq (sub_nonneg.mpr ht.le)]; ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [peanoExtinction_one, abs_zero, Real.sqrt_zero, mul_zero, sub_zero, smul_eq_mul]
    refine squeeze_zero_norm (fun u ↦ ?_)
      (by simpa only [Real.norm_eq_abs, abs_zero] using
        (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    by_cases hu : u = 0
    · simp [hu]
    · simp only [peanoExtinction, show 1 - (1 + u) = -u by ring]
      rcases le_total (-u) 0 with hneg | hpos
      · simp [max_eq_right hneg]
      · rw [max_eq_left hpos, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (sq_nonneg (-u)),
          neg_sq, sq, ← abs_mul_abs_self u]
        field_simp [abs_ne_zero.mpr hu]; exact le_rfl
  · have hcongr : peanoExtinction =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      simp only [peanoExtinction, max_eq_right (sub_nonpos.mpr hu.le), zero_pow two_ne_zero]
    refine ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hcongr).congr_deriv ?_
    simp [peanoExtinction, max_eq_right (sub_nonpos.mpr ht.le)]

/-- `ODE.peanoExtinction` is absolutely continuous on every compact interval `[a, b]`. -/
theorem absolutelyContinuousOnInterval_peanoExtinction (a b : ℝ) :
    AbsolutelyContinuousOnInterval peanoExtinction a b := by
  have hcont : Continuous peanoExtinction := by unfold peanoExtinction; fun_prop
  have hd_cont : Continuous (fun t ↦ -2 * Real.sqrt |peanoExtinction t|) := by fun_prop
  exact hcont.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    countable_empty (fun t _ ↦ hasDerivAt_peanoExtinction t) (hd_cont.intervalIntegrable a b)

/-- **Sharpness counterexample 1 (non-Osgood square-root modulus `α = 1 / 2`).**
On `[0, 2)`, `ODE.peanoExtinction` solves `x'(t) = -2 * √|x(t)|` with `x(0) = 1 ≠ 0` and hits `0`
at `t = 1`. -/
theorem exists_extinction_of_sqrt_modulus :
    ∃ x : ℝ → ℝ,
      (∀ b ∈ Ico (0 : ℝ) 2, AbsolutelyContinuousOnInterval x 0 b) ∧
      (∀ t ∈ Ico (0 : ℝ) 2, HasDerivAt x (-2 * Real.sqrt |x t|) t) ∧
      x 0 ≠ 0 ∧ ∃ t ∈ Ico (0 : ℝ) 2, x t = 0 :=
  ⟨peanoExtinction, fun b _ ↦ absolutelyContinuousOnInterval_peanoExtinction 0 b,
    fun t _ ↦ hasDerivAt_peanoExtinction t, by simp, 1, ⟨zero_le_one, one_lt_two⟩,
    peanoExtinction_one⟩

/-- **Sharpness counterexample 2 (non-vanishing drift at the origin).**
On `[0, 2)`, `x(t) = 1 - t` solves `x'(t) = -1` with `x(0) = 1 ≠ 0` and hits `0` at `t = 1`. -/
theorem exists_extinction_of_nonzero_at_zero :
    ∃ x : ℝ → ℝ,
      (∀ b ∈ Ico (0 : ℝ) 2, AbsolutelyContinuousOnInterval x 0 b) ∧
      (∀ t ∈ Ico (0 : ℝ) 2, HasDerivAt x (-1) t) ∧
      x 0 ≠ 0 ∧ ∃ t ∈ Ico (0 : ℝ) 2, x t = 0 :=
  ⟨fun t ↦ 1 - t, fun b _ ↦ absolutelyContinuousOnInterval_one_sub 0 b,
    fun t _ ↦ hasDerivAt_one_sub t, by norm_num, 1, ⟨zero_le_one, one_lt_two⟩, by norm_num⟩

end Witnesses

end ODE
