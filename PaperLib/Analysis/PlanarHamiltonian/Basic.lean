/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Planar Hamiltonian ODE Foundations for Signed Power Nonlinearities

Foundational Layer 3 calculus, algebraic, energy-conservation, uniqueness, and symmetry
infrastructure for the autonomous second-order angular ODE
$$w''(\theta) + \mu w(\theta) = \varepsilon w(\theta) |w(\theta)|^{q - 1}$$
and its equivalent first-order planar Hamiltonian system
$$x'(t) = y(t), \qquad y'(t) = Q(x(t)) := -\mu x(t) + \varepsilon x(t) |x(t)|^{q - 1}.$$

## Main declarations

- **Signed power (`signedPow`)**: `ODE.signedPow`, `ODE.signedPow_def`, `ODE.signedPow_apply`,
  `ODE.signedPow_zero`, `ODE.signedPow_neg`, `ODE.signedPow_one_left`, `ODE.signedPow_one_right`,
  `ODE.signedPow_of_pos`, `ODE.signedPow_of_nonneg`, `ODE.signedPow_of_neg`,
  `ODE.signedPow_of_nonpos`, `ODE.abs_signedPow`, `ODE.signedPow_mul`,
  `ODE.signedPow_eq_zero_iff`, `ODE.signedPow_pos_iff`, `ODE.signedPow_nonneg_iff`,
  `ODE.signedPow_neg_iff`, `ODE.mul_signedPow_eq_abs_rpow`, `ODE.strictMono_signedPow`,
  `ODE.continuous_signedPow_of_pos`, `ODE.hasDerivAt_signedPow_of_ne_zero`,
  `ODE.hasDerivAt_signedPow_of_one_lt`, `ODE.not_differentiableAt_signedPow_zero`,
  `ODE.hasDerivAt_abs_rpow_add_one`.
- **Force, potential, energy, and thresholds**: `ODE.planarForceQ`, `ODE.planarPotentialU`,
  `ODE.planarEnergyE`, `ODE.planarCriticalPoint`, `ODE.planarZeroIntercept`,
  `ODE.planarThresholdGamma` with `_def`/`_apply` APIs, parity, continuity, derivatives
  (`ODE.hasDerivAt_planarPotentialU`, `ODE.hasDerivAt_planarForceQ_of_ne_zero`,
  `ODE.hasDerivAt_planarForceQ_of_one_lt`, `ODE.not_differentiableAt_planarForceQ_zero`),
  local Lipschitz bound `ODE.abs_planarForceQ_sub_le_of_one_lt`, exact zero-set
  characterizations across all parameter regimes (`ε = ±1`, sign of `μ`, `q ≠ 1`), and
  potential/threshold identities (`ODE.planarPotentialU_pos_one_planarCriticalPoint`,
  `ODE.planarPotentialU_neg_one_planarCriticalPoint`, `ODE.sq_planarThresholdGamma_pos_one`,
  `ODE.sq_planarThresholdGamma_neg_one`, `ODE.sq_planarThresholdGamma_pos_one_of_lt_one`,
  `ODE.sq_planarThresholdGamma_neg_one_of_lt_one`, and positivity lemmas).
- **Classical solution predicates and symmetries**: `ODE.IsAngularODESol`,
  `ODE.IsPlanarSystemSol`, `ODE.isAngularODESol_iff_isPlanarSystemSol`,
  `ODE.IsAngularODESol.contDiff_two`, `ODE.planarSymmetryPhiX`, `ODE.planarSymmetryPhiY`,
  `ODE.planarOriginSymmetry`, closure under shift, negation, and axis reflections, and
  perpendicular axis-crossing derivatives.
- **First integral (energy conservation)**: `ODE.hasDerivAt_planarEnergyE_of_isPlanarSystemSol`,
  `ODE.planarEnergyE_eq_const_of_isPlanarSystemSol`, `ODE.sq_sub_sq_eq_planarPotentialU_sub`,
  `ODE.sq_sub_sq_eq_of_isPlanarSystemSol`, `ODE.sq_deriv_eq_of_isAngularODESol` (for all `0 < q`,
  including crossings of `x = 0` in the singular sublinear regime `0 < q < 1`).
- **Global Cauchy uniqueness and axis-reflection closure**:
  `ODE.IsPlanarSystemSol.eq_of_eq_at`, `ODE.IsPlanarSystemSol.eq_left_of_eq_at`,
  `ODE.IsPlanarSystemSol.eq_right_of_eq_at`, `ODE.IsAngularODESol.eq_of_eq_at`,
  reflection symmetry across axis crossings, anti-periodicity, and periodic closure (`1 < q`),
  together with `ODE.IsPlanarSystemSol.eq_of_eq_at_of_sublinear_ne_origin` and
  `ODE.IsPlanarSystemSol.periodic_of_axis_crossings_of_sublinear` for non-origin trajectories
  (`0 < q < 1`).
- **Non-vacuity and non-tautology witnesses**: `ODE.exists_isAngularODESol_witnesses`,
  `ODE.exists_isPlanarSystemSol_witnesses`, `ODE.not_isAngularODESol_const_one`.
-/

@[expose] public section

namespace ODE

open Filter Set Topology

/-! ### 1. Signed Power Function -/

private lemma tendsto_abs_rpow_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ ↦ |t| ^ p) (𝓝 0) (𝓝 0) := by
  have hcont : Continuous (fun t : ℝ ↦ |t| ^ p) :=
    Continuous.rpow_const continuous_abs fun _ ↦ Or.inr hp.le
  simpa [Real.zero_rpow hp.ne'] using hcont.tendsto 0

/-- Canonical odd real signed power `x * |x| ^ (q - 1)`. -/
noncomputable def signedPow (q x : ℝ) : ℝ := x * |x| ^ (q - 1)

/-- Explicit functional defining formula for `ODE.signedPow`. -/
theorem signedPow_def (q : ℝ) : signedPow q = fun x ↦ x * |x| ^ (q - 1) := rfl

@[simp, grind =]
theorem signedPow_apply (q x : ℝ) : signedPow q x = x * |x| ^ (q - 1) := rfl

theorem signedPow_zero (q : ℝ) : signedPow q 0 = 0 := by simp

theorem signedPow_neg (q x : ℝ) : signedPow q (-x) = -signedPow q x := by simp [abs_neg]

theorem signedPow_one_left (x : ℝ) : signedPow 1 x = x := by simp

theorem signedPow_one_right (q : ℝ) : signedPow q 1 = 1 := by simp

theorem signedPow_of_pos {q x : ℝ} (hx : 0 < x) : signedPow q x = x ^ q := by
  rw [signedPow_apply, abs_of_pos hx]
  calc x * x ^ (q - 1) = x ^ (1 : ℝ) * x ^ (q - 1) := by rw [Real.rpow_one]
    _ = x ^ (1 + (q - 1)) := (Real.rpow_add hx 1 (q - 1)).symm
    _ = x ^ q := by ring_nf

theorem signedPow_of_nonneg {q x : ℝ} (hq : q ≠ 0) (hx : 0 ≤ x) : signedPow q x = x ^ q := by
  rcases hx.eq_or_lt with rfl | hpos
  · rw [signedPow_zero, Real.zero_rpow hq]
  · exact signedPow_of_pos hpos

theorem signedPow_of_neg {q x : ℝ} (hx : x < 0) : signedPow q x = -((-x) ^ q) := by
  have h := signedPow_of_pos (q := q) (neg_pos.mpr hx); rw [signedPow_neg] at h; linarith

theorem signedPow_of_nonpos {q x : ℝ} (hq : q ≠ 0) (hx : x ≤ 0) :
    signedPow q x = -((-x) ^ q) := by
  have h := signedPow_of_nonneg hq (neg_nonneg.mpr hx); rw [signedPow_neg] at h; linarith

theorem abs_signedPow {q : ℝ} (hq : q ≠ 0) (x : ℝ) : |signedPow q x| = |x| ^ q := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [signedPow_of_neg hlt, abs_neg, abs_of_nonneg (Real.rpow_nonneg (neg_pos.mpr hlt).le q),
      abs_of_neg hlt]
  · rw [signedPow_zero, abs_zero, Real.zero_rpow hq]
  · rw [signedPow_of_pos hgt, abs_of_nonneg (Real.rpow_nonneg hgt.le q), abs_of_pos hgt]

theorem signedPow_mul (q a b : ℝ) : signedPow q (a * b) = signedPow q a * signedPow q b := by
  by_cases ha : a = 0; · subst ha; simp
  by_cases hb : b = 0; · subst hb; simp
  simp only [signedPow_apply, abs_mul, Real.mul_rpow (abs_nonneg a) (abs_nonneg b)]; ring

theorem signedPow_eq_zero_iff (q x : ℝ) : signedPow q x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ by_contra fun hx ↦ ?_, fun hx ↦ hx ▸ signedPow_zero q⟩
  exact mul_ne_zero hx (Real.rpow_pos_of_pos (abs_pos.mpr hx) (q - 1)).ne' h

theorem signedPow_pos_iff (q x : ℝ) : 0 < signedPow q x ↔ 0 < x := by
  refine ⟨fun h ↦ by_contra fun hx ↦ ?_, fun hx ↦ ?_⟩
  · exact not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hx)
      (Real.rpow_nonneg (abs_nonneg x) (q - 1))) h
  · rw [signedPow_of_pos hx]; exact Real.rpow_pos_of_pos hx q

theorem signedPow_nonneg_iff (q x : ℝ) : 0 ≤ signedPow q x ↔ 0 ≤ x := by
  refine ⟨fun h ↦ by_contra fun hx ↦ ?_,
    fun hx ↦ mul_nonneg hx (Real.rpow_nonneg (abs_nonneg x) (q - 1))⟩
  have hlt : x < 0 := lt_of_not_ge hx
  exact not_lt.mpr h (mul_neg_of_neg_of_pos hlt (Real.rpow_pos_of_pos (abs_pos.mpr hlt.ne) _))

theorem signedPow_neg_iff (q x : ℝ) : signedPow q x < 0 ↔ x < 0 := by
  rw [← not_le, ← not_le, signedPow_nonneg_iff]

theorem mul_signedPow_eq_abs_rpow {q : ℝ} (hq : q ≠ -1) (x : ℝ) :
    x * signedPow q x = |x| ^ (q + 1) := by
  by_cases hx : x = 0
  · subst hx; rw [zero_mul, abs_zero, Real.zero_rpow (by intro h; apply hq; linarith)]
  · have hpos : 0 < |x| := abs_pos.mpr hx
    calc x * signedPow q x = x ^ 2 * |x| ^ (q - 1) := by rw [signedPow_apply]; ring
      _ = |x| ^ (2 : ℝ) * |x| ^ (q - 1) := by rw [show (2 : ℝ) = (2 : ℕ) from rfl,
          Real.rpow_natCast, sq_abs]
      _ = |x| ^ (2 + (q - 1)) := (Real.rpow_add hpos 2 (q - 1)).symm
      _ = |x| ^ (q + 1) := by ring_nf

/-- For `q > 0`, `signedPow q` is strictly monotone on `ℝ`. -/
theorem strictMono_signedPow {q : ℝ} (hq : 0 < q) : StrictMono (signedPow q) := by
  intro a b hab
  rcases lt_or_ge a 0 with ha | ha
  · rcases lt_or_ge b 0 with hb | hb
    · rw [signedPow_of_neg ha, signedPow_of_neg hb, neg_lt_neg_iff]
      exact Real.rpow_lt_rpow (neg_pos.mpr hb).le (neg_lt_neg hab) hq
    · exact lt_of_lt_of_le ((signedPow_neg_iff q a).mpr ha) ((signedPow_nonneg_iff q b).mpr hb)
  · rw [signedPow_of_nonneg hq.ne' ha, signedPow_of_nonneg hq.ne' (ha.trans hab.le)]
    exact Real.rpow_lt_rpow ha hab hq

/-- For `q > 0`, `signedPow q` is continuous everywhere on `ℝ` (including `x = 0`). -/
theorem continuous_signedPow_of_pos {q : ℝ} (hq : 0 < q) : Continuous (signedPow q) := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x = 0
  · subst hx; rw [ContinuousAt, signedPow_zero]
    exact squeeze_zero_norm (fun t ↦ by rw [Real.norm_eq_abs, abs_signedPow hq.ne' t])
      (tendsto_abs_rpow_zero hq)
  · exact continuousAt_id.mul
      (continuous_abs.continuousAt.rpow_const (Or.inl (abs_pos.mpr hx).ne'))

/-- For any `q : ℝ` and `x ≠ 0`, `signedPow q` has derivative `q * |x| ^ (q - 1)` at `x`. -/
theorem hasDerivAt_signedPow_of_ne_zero {q x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (signedPow q) (q * |x| ^ (q - 1)) x := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have hev : signedPow q =ᶠ[𝓝 x] fun u : ℝ ↦ -((-u) ^ q) := by
      filter_upwards [Iio_mem_nhds hlt] with u hu; exact signedPow_of_neg hu
    have hd := ((Real.hasDerivAt_rpow_const (p := q) (Or.inl (neg_pos.mpr hlt).ne')).comp x
      (hasDerivAt_neg x)).neg
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_; rw [abs_of_neg hlt]; ring
  · exact False.elim (hx rfl)
  · have hev : signedPow q =ᶠ[𝓝 x] fun u : ℝ ↦ u ^ q := by
      filter_upwards [Ioi_mem_nhds hgt] with u hu; exact signedPow_of_pos hu
    refine ((Real.hasDerivAt_rpow_const (Or.inl hgt.ne')).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos hgt]

/-- For `1 < q`, `signedPow q` is differentiable everywhere on `ℝ` (including `x = 0`). -/
theorem hasDerivAt_signedPow_of_one_lt {q : ℝ} (hq : 1 < q) (x : ℝ) :
    HasDerivAt (signedPow q) (q * |x| ^ (q - 1)) x := by
  by_cases hx : x = 0
  · subst hx
    have hq1 : 0 < q - 1 := sub_pos.mpr hq
    rw [abs_zero, Real.zero_rpow hq1.ne', mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add, smul_eq_mul, signedPow_apply, zero_mul, sub_zero]
    refine squeeze_zero_norm (a := fun t : ℝ ↦ |t| ^ (q - 1)) (fun t ↦ ?_)
      ((tendsto_abs_rpow_zero hq1).mono_left nhdsWithin_le_nhds)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_rpow_of_nonneg (abs_nonneg t), abs_abs]
    by_cases ht : t = 0
    · subst ht; simp [Real.zero_rpow hq1.ne']
    · rw [← mul_assoc, abs_inv, inv_mul_cancel₀ (abs_pos.mpr ht).ne', one_mul]
  · exact hasDerivAt_signedPow_of_ne_zero hx

/-- For `q < 1`, `signedPow q` fails to be differentiable at `0`. -/
theorem not_differentiableAt_signedPow_zero {q : ℝ} (hq : q < 1) :
    ¬ DifferentiableAt ℝ (signedPow q) 0 := by
  intro hd
  have hL : Tendsto (fun t : ℝ ↦ t⁻¹ • (signedPow q (0 + t) - signedPow q 0))
      (𝓝[>] 0) (𝓝 (deriv (signedPow q) 0)) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hd.hasDerivAt).mono_left
      (nhdsWithin_mono 0 fun _ (hx : 0 < _) ↦ hx.ne')
  have hcongr : (fun t : ℝ ↦ t⁻¹ • (signedPow q (0 + t) - signedPow q 0)) =ᶠ[𝓝[>] 0]
      fun t : ℝ ↦ t ^ (q - 1) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [zero_add, smul_eq_mul, signedPow_apply, zero_mul, sub_zero, abs_of_pos ht]
    field_simp [ht.ne']
  have hpos : 0 < 1 - q := sub_pos.mpr hq
  have hzero : Tendsto (fun t : ℝ ↦ |t| ^ (1 - q)) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_abs_rpow_zero hpos).mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun t : ℝ ↦ t ^ (q - 1) * |t| ^ (1 - q)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hL.congr' hcongr).mul hzero
  have hone : (fun t : ℝ ↦ t ^ (q - 1) * |t| ^ (1 - q)) =ᶠ[𝓝[>] 0] fun _ ↦ (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [abs_of_pos ht, ← Real.rpow_add ht, show q - 1 + (1 - q) = 0 by ring, Real.rpow_zero]
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (hprod.congr' hone))

/-- For `0 < q`, `u ↦ |u| ^ (q + 1)` is differentiable everywhere on `ℝ` (including `u = 0`) with
derivative `(q + 1) * signedPow q u`, covering both `0 < q < 1` and `1 < q`. -/
theorem hasDerivAt_abs_rpow_add_one {q : ℝ} (hq : 0 < q) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ |u| ^ (q + 1)) ((q + 1) * signedPow q x) x := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have hev : (fun u : ℝ ↦ |u| ^ (q + 1)) =ᶠ[𝓝 x] fun u : ℝ ↦ (-u) ^ (q + 1) := by
      filter_upwards [Iio_mem_nhds hlt] with u hu; rw [abs_of_neg hu]
    have hd := (Real.hasDerivAt_rpow_const (p := q + 1) (Or.inl (neg_pos.mpr hlt).ne')).comp x
      (hasDerivAt_neg x)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [add_sub_cancel_right, signedPow_of_neg hlt]; ring
  · have hq1 : 0 < q + 1 := by linarith
    rw [signedPow_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add, abs_zero, Real.zero_rpow hq1.ne', sub_zero, smul_eq_mul]
    refine squeeze_zero_norm (a := fun t : ℝ ↦ |t| ^ q) (fun t ↦ ?_)
      ((tendsto_abs_rpow_zero hq).mono_left nhdsWithin_le_nhds)
    rw [Real.norm_eq_abs, abs_mul, Real.abs_rpow_of_nonneg (abs_nonneg t), abs_abs, abs_inv]
    by_cases ht : t = 0
    · subst ht; simp [Real.zero_rpow hq.ne', Real.zero_rpow hq1.ne']
    · have hpos : 0 < |t| := abs_pos.mpr ht
      rw [show q + 1 = 1 + q by ring, Real.rpow_add hpos, Real.rpow_one, ← mul_assoc,
        inv_mul_cancel₀ hpos.ne', one_mul]
  · have hev : (fun u : ℝ ↦ |u| ^ (q + 1)) =ᶠ[𝓝 x] fun u : ℝ ↦ u ^ (q + 1) := by
      filter_upwards [Ioi_mem_nhds hgt] with u hu; rw [abs_of_pos hu]
    have hd := Real.hasDerivAt_rpow_const (p := q + 1) (Or.inl hgt.ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [add_sub_cancel_right, signedPow_of_pos hgt]

/-! ### 2. Force, Potential, Energy, and Critical Parameters -/

/-- Restoring force `Q(x) = -μ * x + ε * signedPow q x` of the planar Hamiltonian system. -/
noncomputable def planarForceQ (μ ε q x : ℝ) : ℝ := -μ * x + ε * signedPow q x

/-- Explicit functional defining formula for `ODE.planarForceQ`. -/
theorem planarForceQ_def (μ ε q : ℝ) :
    planarForceQ μ ε q = fun x ↦ -μ * x + ε * signedPow q x := rfl

@[simp, grind =]
theorem planarForceQ_apply (μ ε q x : ℝ) :
    planarForceQ μ ε q x = -μ * x + ε * signedPow q x := rfl

/-- Potential `U(x) = μ * x ^ 2 - 2 * ε / (q + 1) * |x| ^ (q + 1)` satisfying `U'(x) = -2 Q(x)`. -/
noncomputable def planarPotentialU (μ ε q x : ℝ) : ℝ :=
  μ * x ^ 2 - 2 * ε / (q + 1) * |x| ^ (q + 1)

/-- Explicit functional defining formula for `ODE.planarPotentialU`. -/
theorem planarPotentialU_def (μ ε q : ℝ) :
    planarPotentialU μ ε q = fun x ↦ μ * x ^ 2 - 2 * ε / (q + 1) * |x| ^ (q + 1) := rfl

@[simp, grind =]
theorem planarPotentialU_apply (μ ε q x : ℝ) :
    planarPotentialU μ ε q x = μ * x ^ 2 - 2 * ε / (q + 1) * |x| ^ (q + 1) := rfl

/-- First integral / Hamiltonian energy `E(x, y) = y ^ 2 + U(x)`. -/
noncomputable def planarEnergyE (μ ε q x y : ℝ) : ℝ := y ^ 2 + planarPotentialU μ ε q x

/-- Explicit defining formula for `ODE.planarEnergyE`. -/
theorem planarEnergyE_def (μ ε q x : ℝ) :
    planarEnergyE μ ε q x = fun y ↦ y ^ 2 + planarPotentialU μ ε q x := rfl

@[simp, grind =]
theorem planarEnergyE_apply (μ ε q x y : ℝ) :
    planarEnergyE μ ε q x y = y ^ 2 + planarPotentialU μ ε q x := rfl

/-- Positive non-zero equilibrium coordinate `c = |μ| ^ (1 / (q - 1))`. -/
noncomputable def planarCriticalPoint (μ q : ℝ) : ℝ := |μ| ^ (1 / (q - 1))

/-- Explicit defining formula for `ODE.planarCriticalPoint`. -/
theorem planarCriticalPoint_def (μ : ℝ) :
    planarCriticalPoint μ = fun q ↦ |μ| ^ (1 / (q - 1)) := rfl

@[simp, grind =]
theorem planarCriticalPoint_apply (μ q : ℝ) :
    planarCriticalPoint μ q = |μ| ^ (1 / (q - 1)) := rfl

/-- Positive zero intercept `((q + 1) * |μ| / 2) ^ (1 / (q - 1))` of `U(x) = 0`. -/
noncomputable def planarZeroIntercept (μ q : ℝ) : ℝ := ((q + 1) * |μ| / 2) ^ (1 / (q - 1))

/-- Explicit defining formula for `ODE.planarZeroIntercept`. -/
theorem planarZeroIntercept_def (μ : ℝ) :
    planarZeroIntercept μ = fun q ↦ ((q + 1) * |μ| / 2) ^ (1 / (q - 1)) := rfl

@[simp, grind =]
theorem planarZeroIntercept_apply (μ q : ℝ) :
    planarZeroIntercept μ q = ((q + 1) * |μ| / 2) ^ (1 / (q - 1)) := rfl

/-- Critical velocity threshold `γ = √|U(c)|` at `c = planarCriticalPoint μ q`. Using `|U(c)|`
avoids `Real.sqrt`'s totalized zero default when `U(c) < 0` in the homoclinic regimes. -/
noncomputable def planarThresholdGamma (μ ε q : ℝ) : ℝ :=
  Real.sqrt |planarPotentialU μ ε q (planarCriticalPoint μ q)|

/-- Explicit defining formula for `ODE.planarThresholdGamma`. -/
theorem planarThresholdGamma_def (μ ε : ℝ) :
    planarThresholdGamma μ ε =
      fun q ↦ Real.sqrt |planarPotentialU μ ε q (planarCriticalPoint μ q)| := rfl

@[simp, grind =]
theorem planarThresholdGamma_apply (μ ε q : ℝ) :
    planarThresholdGamma μ ε q =
      Real.sqrt |planarPotentialU μ ε q (planarCriticalPoint μ q)| := rfl

theorem planarThresholdGamma_eq_sqrt_of_nonneg {μ ε q : ℝ}
    (hU : 0 ≤ planarPotentialU μ ε q (planarCriticalPoint μ q)) :
    planarThresholdGamma μ ε q =
      Real.sqrt (planarPotentialU μ ε q (planarCriticalPoint μ q)) := by
  rw [planarThresholdGamma_apply, abs_of_nonneg hU]

theorem planarForceQ_zero (μ ε q : ℝ) : planarForceQ μ ε q 0 = 0 := by simp

theorem planarForceQ_neg (μ ε q x : ℝ) : planarForceQ μ ε q (-x) = -planarForceQ μ ε q x := by
  rw [planarForceQ_apply, planarForceQ_apply, signedPow_neg]; ring

theorem planarForceQ_of_pos {μ ε q x : ℝ} (hx : 0 < x) :
    planarForceQ μ ε q x = -μ * x + ε * x ^ q := by rw [planarForceQ_apply, signedPow_of_pos hx]

theorem planarForceQ_of_nonneg {μ ε q x : ℝ} (hq : q ≠ 0) (hx : 0 ≤ x) :
    planarForceQ μ ε q x = -μ * x + ε * x ^ q := by
  rw [planarForceQ_apply, signedPow_of_nonneg hq hx]

theorem planarPotentialU_zero {μ ε q : ℝ} (hq : q ≠ -1) : planarPotentialU μ ε q 0 = 0 := by
  simp [Real.zero_rpow (show q + 1 ≠ 0 from fun h ↦ hq (by linarith))]

theorem planarPotentialU_neg (μ ε q x : ℝ) :
    planarPotentialU μ ε q (-x) = planarPotentialU μ ε q x := by simp [abs_neg]

theorem planarEnergyE_neg_left (μ ε q x y : ℝ) :
    planarEnergyE μ ε q (-x) y = planarEnergyE μ ε q x y := by simp [abs_neg]

theorem planarEnergyE_neg_right (μ ε q x y : ℝ) :
    planarEnergyE μ ε q x (-y) = planarEnergyE μ ε q x y := by simp

theorem planarEnergyE_zero_left {μ ε q : ℝ} (hq : q ≠ -1) (y : ℝ) :
    planarEnergyE μ ε q 0 y = y ^ 2 := by
  rw [planarEnergyE_apply, planarPotentialU_zero hq, add_zero]

theorem planarEnergyE_zero_right (μ ε q x : ℝ) :
    planarEnergyE μ ε q x 0 = planarPotentialU μ ε q x := by simp

/-- For `0 < q`, `planarForceQ μ ε q` is continuous everywhere on `ℝ`. -/
theorem continuous_planarForceQ_of_pos (μ ε : ℝ) {q : ℝ} (hq : 0 < q) :
    Continuous (planarForceQ μ ε q) :=
  (continuous_const.mul continuous_id).add (continuous_const.mul (continuous_signedPow_of_pos hq))

/-- For `-1 < q`, `planarPotentialU μ ε q` is continuous everywhere on `ℝ`. -/
theorem continuous_planarPotentialU_of_neg_one_lt (μ ε : ℝ) {q : ℝ} (hq : -1 < q) :
    Continuous (planarPotentialU μ ε q) :=
  (continuous_const.mul (continuous_pow 2)).sub
    (continuous_const.mul (Continuous.rpow_const continuous_abs fun _ ↦ Or.inr (by linarith)))

/-- For any `q : ℝ` and `x ≠ 0`, `planarForceQ μ ε q` has derivative
`-μ + ε * q * |x| ^ (q - 1)` at `x`. -/
theorem hasDerivAt_planarForceQ_of_ne_zero (μ ε : ℝ) {q x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (planarForceQ μ ε q) (-μ + ε * q * |x| ^ (q - 1)) x := by
  refine (((hasDerivAt_id x).const_mul (-μ)).add
    ((hasDerivAt_signedPow_of_ne_zero hx).const_mul ε)).congr_deriv ?_; ring

/-- For `1 < q`, `planarForceQ μ ε q` is differentiable everywhere on `ℝ`. -/
theorem hasDerivAt_planarForceQ_of_one_lt (μ ε : ℝ) {q : ℝ} (hq : 1 < q) (x : ℝ) :
    HasDerivAt (planarForceQ μ ε q) (-μ + ε * q * |x| ^ (q - 1)) x := by
  refine (((hasDerivAt_id x).const_mul (-μ)).add
    ((hasDerivAt_signedPow_of_one_lt hq x).const_mul ε)).congr_deriv ?_; ring

/-- For `q < 1` and `ε ≠ 0`, `planarForceQ μ ε q` fails to be differentiable at `0`. -/
theorem not_differentiableAt_planarForceQ_zero (μ : ℝ) {ε q : ℝ} (hε : ε ≠ 0) (hq : q < 1) :
    ¬ DifferentiableAt ℝ (planarForceQ μ ε q) 0 := by
  intro hd
  have h1 : DifferentiableAt ℝ (fun x : ℝ ↦ ε⁻¹ * (planarForceQ μ ε q x + μ * x)) 0 :=
    (hd.fun_add (differentiableAt_id.const_mul μ)).const_mul ε⁻¹
  have heq : (fun x : ℝ ↦ ε⁻¹ * (planarForceQ μ ε q x + μ * x)) = signedPow q := by
    ext x; rw [planarForceQ_apply]; field_simp [hε]; ring
  rw [heq] at h1; exact not_differentiableAt_signedPow_zero hq h1

/-- For `0 < q`, `planarPotentialU μ ε q` is differentiable everywhere on `ℝ` (including `x = 0`)
with derivative `-2 * planarForceQ μ ε q x`. -/
theorem hasDerivAt_planarPotentialU (μ ε : ℝ) {q : ℝ} (hq : 0 < q) (x : ℝ) :
    HasDerivAt (planarPotentialU μ ε q) (-2 * planarForceQ μ ε q x) x := by
  have hq1 : q + 1 ≠ 0 := by linarith
  refine (((hasDerivAt_pow 2 x).const_mul μ).sub
    ((hasDerivAt_abs_rpow_add_one hq x).const_mul (2 * ε / (q + 1)))).congr_deriv ?_
  rw [planarForceQ_apply]; field_simp [hq1]; ring

/-- Local Lipschitz bound for `planarForceQ μ ε q` on `[-M, M]` when `1 < q`. -/
theorem abs_planarForceQ_sub_le_of_one_lt (μ ε : ℝ) {q M u v : ℝ} (hq : 1 < q)
    (hu : |u| ≤ M) (hv : |v| ≤ M) :
    |planarForceQ μ ε q u - planarForceQ μ ε q v| ≤
      (|μ| + |ε| * q * M ^ (q - 1)) * |u - v| := by
  have hlip : ∀ a b : ℝ, a ≤ b → |a| ≤ M → |b| ≤ M →
      |planarForceQ μ ε q b - planarForceQ μ ε q a| ≤
        (|μ| + |ε| * q * M ^ (q - 1)) * (b - a) := by
    intro a b hab ha hb
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (planarForceQ μ ε q)
        (fun x ↦ -μ + ε * q * |x| ^ (q - 1)) hlt
        (continuous_planarForceQ_of_pos μ ε (zero_lt_one.trans hq)).continuousOn
        (fun x _ ↦ hasDerivAt_planarForceQ_of_one_lt μ ε hq x)
      have hpos : 0 < b - a := sub_pos.mpr hlt
      rw [((eq_div_iff hpos.ne').mp hceq).symm, abs_mul, abs_of_pos hpos]
      refine mul_le_mul_of_nonneg_right ?_ hpos.le
      have hcabs : |c| ≤ M := abs_le.mpr ⟨by linarith [(abs_le.mp ha).1, hc.1],
        by linarith [(abs_le.mp hb).2, hc.2]⟩
      have hcpow : |c| ^ (q - 1) ≤ M ^ (q - 1) :=
        Real.rpow_le_rpow (abs_nonneg c) hcabs (by linarith)
      have htri : |-μ + ε * q * |c| ^ (q - 1)| ≤ |μ| + |ε| * q * |c| ^ (q - 1) := by
        calc |-μ + ε * q * |c| ^ (q - 1)|
          _ ≤ |-μ| + |ε * q * |c| ^ (q - 1)| := abs_add_le _ _
          _ = |μ| + |ε| * q * |c| ^ (q - 1) := by
            rw [abs_neg, abs_mul, abs_mul, abs_of_pos (zero_lt_one.trans hq),
              abs_of_nonneg (Real.rpow_nonneg (abs_nonneg c) _)]
      have hmul : |ε| * q * |c| ^ (q - 1) ≤ |ε| * q * M ^ (q - 1) :=
        mul_le_mul_of_nonneg_left hcpow (mul_nonneg (abs_nonneg ε) (by linarith))
      linarith
  rcases le_total u v with huv | hvu
  · rw [abs_sub_comm (planarForceQ μ ε q u), abs_sub_comm u v,
      abs_of_nonneg (sub_nonneg.mpr huv)]
    exact hlip u v huv hu hv
  · rw [abs_of_nonneg (sub_nonneg.mpr hvu)]; exact hlip v u hvu hv hu

/-! ### 3. Critical Points, Zero Intercepts, and Threshold Identities -/

theorem planarCriticalPoint_pos {μ q : ℝ} (hμ : μ ≠ 0) : 0 < planarCriticalPoint μ q :=
  Real.rpow_pos_of_pos (abs_pos.mpr hμ) _

theorem planarCriticalPoint_rpow_sub_one (μ : ℝ) {q : ℝ} (hq : q ≠ 1) :
    planarCriticalPoint μ q ^ (q - 1) = |μ| := by
  rw [planarCriticalPoint_apply, ← Real.rpow_mul (abs_nonneg μ),
    one_div_mul_cancel (sub_ne_zero.mpr hq), Real.rpow_one]

theorem planarZeroIntercept_pos {μ q : ℝ} (hμ : μ ≠ 0) (hq : -1 < q) :
    0 < planarZeroIntercept μ q := by
  have hq1 : 0 < q + 1 := by linarith
  have hμa : 0 < |μ| := abs_pos.mpr hμ
  exact Real.rpow_pos_of_pos (by positivity) _

theorem planarZeroIntercept_rpow_sub_one (μ : ℝ) {q : ℝ} (hq1 : -1 < q) (hq2 : q ≠ 1) :
    planarZeroIntercept μ q ^ (q - 1) = (q + 1) * |μ| / 2 := by
  have hq0 : 0 < q + 1 := by linarith
  have hbase : 0 ≤ (q + 1) * |μ| / 2 := by positivity
  rw [planarZeroIntercept_apply, ← Real.rpow_mul hbase,
    one_div_mul_cancel (sub_ne_zero.mpr hq2), Real.rpow_one]

private lemma rpow_sub_one_eq_iff_abs_eq {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : q ≠ 1) :
    a ^ (q - 1) = b ↔ a = b ^ (1 / (q - 1)) := by
  have hne : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, ← Real.rpow_mul hb.le, one_div_mul_cancel hne,
    Real.rpow_one]⟩
  calc a = (a ^ (q - 1)) ^ (1 / (q - 1)) := by
        rw [← Real.rpow_mul ha.le, mul_one_div_cancel hne, Real.rpow_one]
    _ = b ^ (1 / (q - 1)) := by rw [h]

/-- Exact zero characterization of the restoring force `planarForceQ` for all real parameters. -/
theorem planarForceQ_eq_zero_iff (μ ε q x : ℝ) :
    planarForceQ μ ε q x = 0 ↔ x = 0 ∨ ε * |x| ^ (q - 1) = μ := by
  rw [planarForceQ_apply, signedPow_apply]
  have hfac : -μ * x + ε * (x * |x| ^ (q - 1)) = x * (ε * |x| ^ (q - 1) - μ) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero]

theorem planarForceQ_pos_one_eq_zero_iff_of_mu_nonpos {μ q : ℝ} (hμ : μ ≤ 0) (x : ℝ) :
    planarForceQ μ 1 q x = 0 ↔ x = 0 := by
  rw [planarForceQ_eq_zero_iff]
  refine ⟨fun h ↦ h.elim id fun heq ↦ by_contra fun hx ↦ ?_, Or.inl⟩
  have hpos : 0 < |x| ^ (q - 1) := Real.rpow_pos_of_pos (abs_pos.mpr hx) _
  linarith

theorem planarForceQ_pos_one_eq_zero_iff_of_mu_pos {μ q : ℝ} (hμ : 0 < μ) (hq : q ≠ 1) (x : ℝ) :
    planarForceQ μ 1 q x = 0 ↔
      x = 0 ∨ x = planarCriticalPoint μ q ∨ x = -planarCriticalPoint μ q := by
  rw [planarForceQ_eq_zero_iff]
  by_cases hx : x = 0; · subst hx; simp
  simp only [hx, false_or, one_mul, planarCriticalPoint_apply, abs_of_pos hμ]
  rw [rpow_sub_one_eq_iff_abs_eq (abs_pos.mpr hx) hμ hq]
  exact abs_eq (Real.rpow_nonneg hμ.le _)

theorem planarForceQ_neg_one_eq_zero_iff_of_mu_nonneg {μ q : ℝ} (hμ : 0 ≤ μ) (x : ℝ) :
    planarForceQ μ (-1) q x = 0 ↔ x = 0 := by
  rw [planarForceQ_eq_zero_iff]
  refine ⟨fun h ↦ h.elim id fun heq ↦ by_contra fun hx ↦ ?_, Or.inl⟩
  have hpos : 0 < |x| ^ (q - 1) := Real.rpow_pos_of_pos (abs_pos.mpr hx) _
  linarith

theorem planarForceQ_neg_one_eq_zero_iff_of_mu_neg {μ q : ℝ} (hμ : μ < 0) (hq : q ≠ 1) (x : ℝ) :
    planarForceQ μ (-1) q x = 0 ↔
      x = 0 ∨ x = planarCriticalPoint μ q ∨ x = -planarCriticalPoint μ q := by
  rw [planarForceQ_eq_zero_iff]
  by_cases hx : x = 0; · subst hx; simp
  simp only [hx, false_or, neg_mul, one_mul, neg_eq_iff_eq_neg, planarCriticalPoint_apply,
    abs_of_neg hμ]
  rw [rpow_sub_one_eq_iff_abs_eq (abs_pos.mpr hx) (neg_pos.mpr hμ) hq]
  exact abs_eq (Real.rpow_nonneg (neg_pos.mpr hμ).le _)

theorem planarForceQ_pos_one_planarCriticalPoint {μ q : ℝ} (hμ : 0 < μ) (hq : q ≠ 1) :
    planarForceQ μ 1 q (planarCriticalPoint μ q) = 0 :=
  (planarForceQ_pos_one_eq_zero_iff_of_mu_pos hμ hq _).mpr (Or.inr (Or.inl rfl))

theorem planarForceQ_neg_one_planarCriticalPoint {μ q : ℝ} (hμ : μ < 0) (hq : q ≠ 1) :
    planarForceQ μ (-1) q (planarCriticalPoint μ q) = 0 :=
  (planarForceQ_neg_one_eq_zero_iff_of_mu_neg hμ hq _).mpr (Or.inr (Or.inl rfl))

/-- Exact zero characterization of the potential `planarPotentialU` for `q ≠ -1`. -/
theorem planarPotentialU_eq_zero_iff {μ ε q : ℝ} (hq : q ≠ -1) (x : ℝ) :
    planarPotentialU μ ε q x = 0 ↔ x = 0 ∨ 2 * ε / (q + 1) * |x| ^ (q - 1) = μ := by
  by_cases hx : x = 0
  · subst hx; rw [planarPotentialU_zero hq]; simp
  · have hpos : 0 < |x| := abs_pos.mpr hx
    have hpow : |x| ^ (q + 1) = x ^ 2 * |x| ^ (q - 1) := by
      calc |x| ^ (q + 1) = |x| ^ ((2 : ℝ) + (q - 1)) := by ring_nf
        _ = |x| ^ (2 : ℝ) * |x| ^ (q - 1) := Real.rpow_add hpos 2 (q - 1)
        _ = x ^ 2 * |x| ^ (q - 1) := by
          rw [show (2 : ℝ) = (2 : ℕ) from rfl, Real.rpow_natCast, sq_abs]
    rw [planarPotentialU_apply, hpow]
    have hfac : μ * x ^ 2 - 2 * ε / (q + 1) * (x ^ 2 * |x| ^ (q - 1)) =
        x ^ 2 * (μ - 2 * ε / (q + 1) * |x| ^ (q - 1)) := by ring
    rw [hfac, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, eq_comm (a := μ)]

theorem planarPotentialU_pos_one_eq_zero_iff_of_mu_nonpos {μ q : ℝ} (hμ : μ ≤ 0) (hq : -1 < q)
    (x : ℝ) : planarPotentialU μ 1 q x = 0 ↔ x = 0 := by
  rw [planarPotentialU_eq_zero_iff (by linarith)]
  refine ⟨fun h ↦ h.elim id fun heq ↦ by_contra fun hx ↦ ?_, Or.inl⟩
  have hpos : 0 < 2 * 1 / (q + 1) * |x| ^ (q - 1) := by
    have : 0 < q + 1 := by linarith
    have := Real.rpow_pos_of_pos (abs_pos.mpr hx) (q - 1); positivity
  linarith

theorem planarPotentialU_pos_one_eq_zero_iff_of_mu_pos {μ q : ℝ} (hμ : 0 < μ) (hq1 : -1 < q)
    (hq2 : q ≠ 1) (x : ℝ) :
    planarPotentialU μ 1 q x = 0 ↔
      x = 0 ∨ x = planarZeroIntercept μ q ∨ x = -planarZeroIntercept μ q := by
  have hqpos : 0 < q + 1 := by linarith
  rw [planarPotentialU_eq_zero_iff (by linarith)]
  by_cases hx : x = 0; · subst hx; simp
  simp only [hx, false_or, planarZeroIntercept_apply]
  have heq : 2 * 1 / (q + 1) * |x| ^ (q - 1) = μ ↔ |x| ^ (q - 1) = (q + 1) * |μ| / 2 := by
    rw [abs_of_pos hμ]
    constructor <;> intro h <;> field_simp [hqpos.ne'] at h ⊢ <;> linarith
  have hbase : 0 < (q + 1) * |μ| / 2 := by positivity
  rw [heq, rpow_sub_one_eq_iff_abs_eq (abs_pos.mpr hx) hbase hq2]
  exact abs_eq (Real.rpow_nonneg hbase.le _)

theorem planarPotentialU_neg_one_eq_zero_iff_of_mu_nonneg {μ q : ℝ} (hμ : 0 ≤ μ) (hq : -1 < q)
    (x : ℝ) : planarPotentialU μ (-1) q x = 0 ↔ x = 0 := by
  rw [planarPotentialU_eq_zero_iff (by linarith)]
  refine ⟨fun h ↦ h.elim id fun heq ↦ by_contra fun hx ↦ ?_, Or.inl⟩
  have hpos : 0 < 2 / (q + 1) * |x| ^ (q - 1) := by
    have : 0 < q + 1 := by linarith
    have := Real.rpow_pos_of_pos (abs_pos.mpr hx) (q - 1); positivity
  have hrel : 2 * (-1) / (q + 1) * |x| ^ (q - 1) = -(2 / (q + 1) * |x| ^ (q - 1)) := by ring
  linarith

theorem planarPotentialU_neg_one_eq_zero_iff_of_mu_neg {μ q : ℝ} (hμ : μ < 0) (hq1 : -1 < q)
    (hq2 : q ≠ 1) (x : ℝ) :
    planarPotentialU μ (-1) q x = 0 ↔
      x = 0 ∨ x = planarZeroIntercept μ q ∨ x = -planarZeroIntercept μ q := by
  have hqpos : 0 < q + 1 := by linarith
  rw [planarPotentialU_eq_zero_iff (by linarith)]
  by_cases hx : x = 0; · subst hx; simp
  simp only [hx, false_or, planarZeroIntercept_apply]
  have heq : 2 * (-1) / (q + 1) * |x| ^ (q - 1) = μ ↔ |x| ^ (q - 1) = (q + 1) * |μ| / 2 := by
    rw [abs_of_neg hμ]
    constructor <;> intro h <;> field_simp [hqpos.ne'] at h ⊢ <;> linarith
  have hbase : 0 < (q + 1) * |μ| / 2 := by have := abs_pos.mpr hμ.ne; positivity
  rw [heq, rpow_sub_one_eq_iff_abs_eq (abs_pos.mpr hx) hbase hq2]
  exact abs_eq (Real.rpow_nonneg hbase.le _)

private lemma planarCriticalPoint_rpow_add_one {μ q : ℝ} (hμ : μ ≠ 0) (hq : q ≠ 1) :
    |planarCriticalPoint μ q| ^ (q + 1) = |μ| * planarCriticalPoint μ q ^ 2 := by
  have hc : 0 < planarCriticalPoint μ q := planarCriticalPoint_pos hμ
  rw [abs_of_pos hc]
  calc planarCriticalPoint μ q ^ (q + 1)
    _ = planarCriticalPoint μ q ^ ((2 : ℝ) + (q - 1)) := by ring_nf
    _ = planarCriticalPoint μ q ^ (2 : ℝ) * planarCriticalPoint μ q ^ (q - 1) :=
      Real.rpow_add hc 2 (q - 1)
    _ = planarCriticalPoint μ q ^ 2 * |μ| := by
      rw [show (2 : ℝ) = (2 : ℕ) from rfl, Real.rpow_natCast, planarCriticalPoint_rpow_sub_one μ hq]
    _ = |μ| * planarCriticalPoint μ q ^ 2 := by ring

theorem planarPotentialU_pos_one_planarCriticalPoint {μ q : ℝ} (hμ : 0 < μ) (hq : q ≠ 1)
    (hq1 : q ≠ -1) :
    planarPotentialU μ 1 q (planarCriticalPoint μ q) =
      (q - 1) / (q + 1) * μ * planarCriticalPoint μ q ^ 2 := by
  have hne : q + 1 ≠ 0 := fun h ↦ hq1 (by linarith)
  rw [planarPotentialU_apply, planarCriticalPoint_rpow_add_one hμ.ne' hq, abs_of_pos hμ]
  field_simp [hne]; ring

theorem planarPotentialU_neg_one_planarCriticalPoint {μ q : ℝ} (hμ : μ < 0) (hq : q ≠ 1)
    (hq1 : q ≠ -1) :
    planarPotentialU μ (-1) q (planarCriticalPoint μ q) =
      (q - 1) / (q + 1) * μ * planarCriticalPoint μ q ^ 2 := by
  have hne : q + 1 ≠ 0 := fun h ↦ hq1 (by linarith)
  rw [planarPotentialU_apply, planarCriticalPoint_rpow_add_one hμ.ne hq, abs_of_neg hμ]
  field_simp [hne]; ring

private lemma pos_of_nonneg_of_sq_pos {a : ℝ} (ha : 0 ≤ a) (hsq : 0 < a ^ 2) : 0 < a :=
  lt_of_le_of_ne ha fun h ↦ by rw [← h] at hsq; norm_num at hsq

theorem sq_planarThresholdGamma_pos_one {μ q : ℝ} (hμ : 0 < μ) (hq : 1 < q) :
    planarThresholdGamma μ 1 q ^ 2 =
      (q - 1) / (q + 1) * μ * planarCriticalPoint μ q ^ 2 := by
  have hU := planarPotentialU_pos_one_planarCriticalPoint hμ hq.ne' (by linarith)
  have hpos : 0 < planarPotentialU μ 1 q (planarCriticalPoint μ q) := by
    rw [hU]
    exact mul_pos (mul_pos (div_pos (by linarith) (by linarith)) hμ)
      (sq_pos_of_pos (planarCriticalPoint_pos hμ.ne'))
  rw [planarThresholdGamma_apply, Real.sq_sqrt (abs_nonneg _), abs_of_pos hpos, hU]

theorem planarThresholdGamma_pos_one_pos {μ q : ℝ} (hμ : 0 < μ) (hq : 1 < q) :
    0 < planarThresholdGamma μ 1 q :=
  pos_of_nonneg_of_sq_pos (Real.sqrt_nonneg _) <| by
    rw [sq_planarThresholdGamma_pos_one hμ hq]
    exact mul_pos (mul_pos (div_pos (by linarith) (by linarith)) hμ)
      (sq_pos_of_pos (planarCriticalPoint_pos hμ.ne'))

theorem sq_planarThresholdGamma_neg_one {μ q : ℝ} (hμ : μ < 0) (hq : 1 < q) :
    planarThresholdGamma μ (-1) q ^ 2 =
      -(q - 1) / (q + 1) * μ * planarCriticalPoint μ q ^ 2 := by
  have hU := planarPotentialU_neg_one_planarCriticalPoint hμ hq.ne' (by linarith)
  have hneg : planarPotentialU μ (-1) q (planarCriticalPoint μ q) < 0 := by
    rw [hU]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (div_pos (by linarith) (by linarith)) hμ)
      (sq_pos_of_pos (planarCriticalPoint_pos hμ.ne))
  rw [planarThresholdGamma_apply, Real.sq_sqrt (abs_nonneg _), abs_of_neg hneg, hU]; ring

theorem planarThresholdGamma_neg_one_pos {μ q : ℝ} (hμ : μ < 0) (hq : 1 < q) :
    0 < planarThresholdGamma μ (-1) q :=
  pos_of_nonneg_of_sq_pos (Real.sqrt_nonneg _) <| by
    rw [sq_planarThresholdGamma_neg_one hμ hq]
    exact mul_pos
      (mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (by linarith) (by linarith)) hμ)
      (sq_pos_of_pos (planarCriticalPoint_pos hμ.ne))

theorem sq_planarThresholdGamma_pos_one_of_lt_one {μ q : ℝ} (hμ : 0 < μ) (hq0 : -1 < q)
    (hq1 : q < 1) :
    planarThresholdGamma μ 1 q ^ 2 =
      (1 - q) / (q + 1) * μ * planarCriticalPoint μ q ^ 2 := by
  have hU := planarPotentialU_pos_one_planarCriticalPoint hμ hq1.ne (by linarith)
  have hneg : planarPotentialU μ 1 q (planarCriticalPoint μ q) < 0 := by
    rw [hU]
    exact mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) (by linarith)) hμ)
      (sq_pos_of_pos (planarCriticalPoint_pos hμ.ne'))
  rw [planarThresholdGamma_apply, Real.sq_sqrt (abs_nonneg _), abs_of_neg hneg, hU]; ring

theorem planarThresholdGamma_pos_one_pos_of_lt_one {μ q : ℝ} (hμ : 0 < μ) (hq0 : -1 < q)
    (hq1 : q < 1) : 0 < planarThresholdGamma μ 1 q :=
  pos_of_nonneg_of_sq_pos (Real.sqrt_nonneg _) <| by
    rw [sq_planarThresholdGamma_pos_one_of_lt_one hμ hq0 hq1]
    exact mul_pos (mul_pos (div_pos (by linarith) (by linarith)) hμ)
      (sq_pos_of_pos (planarCriticalPoint_pos hμ.ne'))

theorem sq_planarThresholdGamma_neg_one_of_lt_one {μ q : ℝ} (hμ : μ < 0) (hq0 : -1 < q)
    (hq1 : q < 1) :
    planarThresholdGamma μ (-1) q ^ 2 =
      (1 - q) / (q + 1) * (-μ) * planarCriticalPoint μ q ^ 2 := by
  have hU := planarPotentialU_neg_one_planarCriticalPoint hμ hq1.ne (by linarith)
  have hpos : 0 < planarPotentialU μ (-1) q (planarCriticalPoint μ q) := by
    rw [hU]
    exact mul_pos
      (mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (by linarith) (by linarith)) hμ)
      (sq_pos_of_pos (planarCriticalPoint_pos hμ.ne))
  rw [planarThresholdGamma_apply, Real.sq_sqrt (abs_nonneg _), abs_of_pos hpos, hU]; ring

theorem planarThresholdGamma_neg_one_pos_of_lt_one {μ q : ℝ} (hμ : μ < 0) (hq0 : -1 < q)
    (hq1 : q < 1) : 0 < planarThresholdGamma μ (-1) q :=
  pos_of_nonneg_of_sq_pos (Real.sqrt_nonneg _) <| by
    rw [sq_planarThresholdGamma_neg_one_of_lt_one hμ hq0 hq1]
    exact mul_pos (mul_pos (div_pos (by linarith) (by linarith)) (neg_pos.mpr hμ))
      (sq_pos_of_pos (planarCriticalPoint_pos hμ.ne))

/-! ### 4. Classical Solution Predicates and Phase-Space Symmetries -/

/-- Genuine classical solution predicate for `w'' + μ w = ε w |w|^{q - 1}` on `ℝ`, requiring
`HasDerivAt` for both `w` and `deriv w` everywhere on `ℝ`. -/
def IsAngularODESol (μ ε q : ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ θ : ℝ, HasDerivAt w (deriv w θ) θ ∧ HasDerivAt (deriv w) (planarForceQ μ ε q (w θ)) θ

/-- Explicit defining formula for `ODE.IsAngularODESol`. -/
theorem isAngularODESol_def (μ ε q : ℝ) (w : ℝ → ℝ) :
    IsAngularODESol μ ε q w =
      (∀ θ : ℝ, HasDerivAt w (deriv w θ) θ ∧
        HasDerivAt (deriv w) (planarForceQ μ ε q (w θ)) θ) := rfl

@[simp, grind =]
theorem isAngularODESol_iff (μ ε q : ℝ) (w : ℝ → ℝ) :
    IsAngularODESol μ ε q w ↔
      ∀ θ : ℝ, HasDerivAt w (deriv w θ) θ ∧
        HasDerivAt (deriv w) (planarForceQ μ ε q (w θ)) θ := Iff.rfl

/-- Genuine classical solution predicate for `x' = y`, `y' = planarForceQ μ ε q x` on `ℝ`. -/
def IsPlanarSystemSol (μ ε q : ℝ) (x y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt x (y t) t ∧ HasDerivAt y (planarForceQ μ ε q (x t)) t

/-- Explicit defining formula for `ODE.IsPlanarSystemSol`. -/
theorem isPlanarSystemSol_def (μ ε q : ℝ) (x y : ℝ → ℝ) :
    IsPlanarSystemSol μ ε q x y =
      (∀ t : ℝ, HasDerivAt x (y t) t ∧ HasDerivAt y (planarForceQ μ ε q (x t)) t) := rfl

@[simp, grind =]
theorem isPlanarSystemSol_iff (μ ε q : ℝ) (x y : ℝ → ℝ) :
    IsPlanarSystemSol μ ε q x y ↔
      ∀ t : ℝ, HasDerivAt x (y t) t ∧ HasDerivAt y (planarForceQ μ ε q (x t)) t := Iff.rfl

theorem IsAngularODESol.hasDerivAt {μ ε q : ℝ} {w : ℝ → ℝ} (hw : IsAngularODESol μ ε q w)
    (θ : ℝ) : HasDerivAt w (deriv w θ) θ := (hw θ).1

theorem IsAngularODESol.hasDerivAt_deriv {μ ε q : ℝ} {w : ℝ → ℝ} (hw : IsAngularODESol μ ε q w)
    (θ : ℝ) : HasDerivAt (deriv w) (planarForceQ μ ε q (w θ)) θ := (hw θ).2

theorem IsAngularODESol.differentiable {μ ε q : ℝ} {w : ℝ → ℝ} (hw : IsAngularODESol μ ε q w) :
    Differentiable ℝ w := fun θ ↦ (hw.hasDerivAt θ).differentiableAt

theorem IsAngularODESol.differentiable_deriv {μ ε q : ℝ} {w : ℝ → ℝ}
    (hw : IsAngularODESol μ ε q w) : Differentiable ℝ (deriv w) :=
  fun θ ↦ (hw.hasDerivAt_deriv θ).differentiableAt

theorem IsAngularODESol.continuous {μ ε q : ℝ} {w : ℝ → ℝ} (hw : IsAngularODESol μ ε q w) :
    Continuous w := hw.differentiable.continuous

theorem IsAngularODESol.continuous_deriv {μ ε q : ℝ} {w : ℝ → ℝ} (hw : IsAngularODESol μ ε q w) :
    Continuous (deriv w) := hw.differentiable_deriv.continuous

theorem IsAngularODESol.deriv_deriv {μ ε q : ℝ} {w : ℝ → ℝ} (hw : IsAngularODESol μ ε q w)
    (θ : ℝ) : deriv (deriv w) θ = planarForceQ μ ε q (w θ) := (hw.hasDerivAt_deriv θ).deriv

/-- When `0 < q`, every classical solution of `w'' + μ w = ε w |w|^{q - 1}` is `C^2` on `ℝ`. -/
theorem IsAngularODESol.contDiff_two {μ ε q : ℝ} (hq : 0 < q) {w : ℝ → ℝ}
    (hw : IsAngularODESol μ ε q w) : ContDiff ℝ 2 w := by
  rw [show (2 : WithTop (ENat)) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨hw.differentiable, by simp, contDiff_one_iff_deriv.mpr ⟨hw.differentiable_deriv, ?_⟩⟩
  rw [show deriv (deriv w) = fun θ ↦ planarForceQ μ ε q (w θ) from funext hw.deriv_deriv]
  exact (continuous_planarForceQ_of_pos μ ε hq).comp hw.continuous

theorem IsPlanarSystemSol.continuous_left {μ ε q : ℝ} {x y : ℝ → ℝ}
    (hxy : IsPlanarSystemSol μ ε q x y) : Continuous x :=
  continuous_iff_continuousAt.mpr fun t ↦ (hxy t).1.continuousAt

theorem IsPlanarSystemSol.continuous_right {μ ε q : ℝ} {x y : ℝ → ℝ}
    (hxy : IsPlanarSystemSol μ ε q x y) : Continuous y :=
  continuous_iff_continuousAt.mpr fun t ↦ (hxy t).2.continuousAt

theorem IsPlanarSystemSol.eq_deriv {μ ε q : ℝ} {x y : ℝ → ℝ}
    (hxy : IsPlanarSystemSol μ ε q x y) : y = deriv x :=
  funext fun t ↦ (hxy t).1.deriv.symm

theorem IsPlanarSystemSol.isAngularODESol {μ ε q : ℝ} {x y : ℝ → ℝ}
    (hxy : IsPlanarSystemSol μ ε q x y) : IsAngularODESol μ ε q x := by
  have hy := hxy.eq_deriv; subst hy; exact hxy

theorem IsAngularODESol.isPlanarSystemSol {μ ε q : ℝ} {w : ℝ → ℝ}
    (hw : IsAngularODESol μ ε q w) : IsPlanarSystemSol μ ε q w (deriv w) := hw

/-- Exact equivalence between the scalar second-order ODE and the first-order planar system. -/
theorem isAngularODESol_iff_isPlanarSystemSol (μ ε q : ℝ) (w : ℝ → ℝ) :
    IsAngularODESol μ ε q w ↔ IsPlanarSystemSol μ ε q w (deriv w) := Iff.rfl

/-- Existential equivalence between the scalar ODE and the first-order planar system. -/
theorem isAngularODESol_iff_exists_isPlanarSystemSol (μ ε q : ℝ) (w : ℝ → ℝ) :
    IsAngularODESol μ ε q w ↔ ∃ y : ℝ → ℝ, IsPlanarSystemSol μ ε q w y :=
  ⟨fun hw ↦ ⟨deriv w, hw.isPlanarSystemSol⟩, fun ⟨_, hxy⟩ ↦ hxy.isAngularODESol⟩

/-- A trajectory crossing the `y`-axis (`x t₀ = 0`) intersects it perpendicularly (`y'(t₀) = 0`). -/
theorem IsPlanarSystemSol.hasDerivAt_y_zero_of_x_eq_zero {μ ε q : ℝ} {x y : ℝ → ℝ}
    (hxy : IsPlanarSystemSol μ ε q x y) {t₀ : ℝ} (hx₀ : x t₀ = 0) : HasDerivAt y 0 t₀ := by
  simpa [hx₀, planarForceQ_zero] using (hxy t₀).2

/-- A trajectory crossing the `x`-axis (`y t₀ = 0`) intersects it perpendicularly (`x'(t₀) = 0`). -/
theorem IsPlanarSystemSol.hasDerivAt_x_zero_of_y_eq_zero {μ ε q : ℝ} {x y : ℝ → ℝ}
    (hxy : IsPlanarSystemSol μ ε q x y) {t₀ : ℝ} (hy₀ : y t₀ = 0) : HasDerivAt x 0 t₀ := by
  simpa [hy₀] using (hxy t₀).1

/-- The `y`-axis reflection `Φ_x : (t, x, y) ↦ (-t, -x, y)` of the planar system. -/
def planarSymmetryPhiX : ℝ × ℝ × ℝ ≃ ℝ × ℝ × ℝ where
  toFun p := (-p.1, -p.2.1, p.2.2)
  invFun p := (-p.1, -p.2.1, p.2.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

theorem planarSymmetryPhiX_def (p : ℝ × ℝ × ℝ) :
    planarSymmetryPhiX p = (-p.1, -p.2.1, p.2.2) := rfl

@[simp, grind =]
theorem planarSymmetryPhiX_apply (t x y : ℝ) :
    planarSymmetryPhiX (t, x, y) = (-t, -x, y) := rfl

@[simp, grind =]
theorem planarSymmetryPhiX_symm : planarSymmetryPhiX.symm = planarSymmetryPhiX := rfl

/-- The `x`-axis reflection `Φ_y : (t, x, y) ↦ (-t, x, -y)` of the planar system. -/
def planarSymmetryPhiY : ℝ × ℝ × ℝ ≃ ℝ × ℝ × ℝ where
  toFun p := (-p.1, p.2.1, -p.2.2)
  invFun p := (-p.1, p.2.1, -p.2.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

theorem planarSymmetryPhiY_def (p : ℝ × ℝ × ℝ) :
    planarSymmetryPhiY p = (-p.1, p.2.1, -p.2.2) := rfl

@[simp, grind =]
theorem planarSymmetryPhiY_apply (t x y : ℝ) :
    planarSymmetryPhiY (t, x, y) = (-t, x, -y) := rfl

@[simp, grind =]
theorem planarSymmetryPhiY_symm : planarSymmetryPhiY.symm = planarSymmetryPhiY := rfl

/-- Central origin inversion `(t, x, y) ↦ (t, -x, -y) = (Φ_x ∘ Φ_y)(t, x, y)`. -/
def planarOriginSymmetry : ℝ × ℝ × ℝ ≃ ℝ × ℝ × ℝ :=
  planarSymmetryPhiY.trans planarSymmetryPhiX

theorem planarOriginSymmetry_def :
    planarOriginSymmetry = planarSymmetryPhiY.trans planarSymmetryPhiX := rfl

@[simp, grind =]
theorem planarOriginSymmetry_apply (t x y : ℝ) :
    planarOriginSymmetry (t, x, y) = (t, -x, -y) := by simp [planarOriginSymmetry]

@[simp, grind =]
theorem planarOriginSymmetry_symm : planarOriginSymmetry.symm = planarOriginSymmetry := by
  ext ⟨t, x, y⟩ <;> simp [planarOriginSymmetry]

theorem isPlanarSystemSol_const_iff (μ ε q c d : ℝ) :
    IsPlanarSystemSol μ ε q (fun _ ↦ c) (fun _ ↦ d) ↔ d = 0 ∧ planarForceQ μ ε q c = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hd, hc⟩ t ↦ ⟨hd ▸ hasDerivAt_const t c,
    hc ▸ hasDerivAt_const t d⟩⟩
  obtain ⟨h1, h2⟩ := h 0
  exact ⟨((hasDerivAt_const 0 c).unique h1).symm, ((hasDerivAt_const 0 d).unique h2).symm⟩

theorem isPlanarSystemSol_zero (μ ε q : ℝ) : IsPlanarSystemSol μ ε q 0 0 :=
  (isPlanarSystemSol_const_iff μ ε q 0 0).mpr ⟨rfl, planarForceQ_zero μ ε q⟩

theorem isAngularODESol_const_iff (μ ε q c : ℝ) :
    IsAngularODESol μ ε q (fun _ ↦ c) ↔ planarForceQ μ ε q c = 0 := by
  rw [isAngularODESol_iff_exists_isPlanarSystemSol]
  refine ⟨fun ⟨y, hxy⟩ ↦ ?_, fun hc ↦ ⟨fun _ ↦ 0,
    (isPlanarSystemSol_const_iff μ ε q c 0).mpr ⟨rfl, hc⟩⟩⟩
  have hy0 : y = fun _ ↦ 0 := funext fun t ↦ ((hasDerivAt_const t c).unique (hxy t).1).symm
  subst hy0; exact ((isPlanarSystemSol_const_iff μ ε q c 0).mp hxy).2

theorem isAngularODESol_zero (μ ε q : ℝ) : IsAngularODESol μ ε q 0 :=
  (isAngularODESol_const_iff μ ε q 0).mpr (planarForceQ_zero μ ε q)

/-- Time-translation invariance of the autonomous planar system. -/
theorem IsPlanarSystemSol.shift {μ ε q : ℝ} {x y : ℝ → ℝ}
    (hxy : IsPlanarSystemSol μ ε q x y) (τ : ℝ) :
    IsPlanarSystemSol μ ε q (fun t ↦ x (t + τ)) (fun t ↦ y (t + τ)) := fun t ↦ by
  have ha : HasDerivAt (fun s : ℝ ↦ s + τ) 1 t := (hasDerivAt_id t).add_const τ
  exact ⟨((hxy (t + τ)).1.comp t ha).congr_deriv (mul_one _),
    ((hxy (t + τ)).2.comp t ha).congr_deriv (mul_one _)⟩

/-- Origin central symmetry `(x, y) ↦ (-x, -y)` of the planar system. -/
theorem IsPlanarSystemSol.neg {μ ε q : ℝ} {x y : ℝ → ℝ}
    (hxy : IsPlanarSystemSol μ ε q x y) :
    IsPlanarSystemSol μ ε q (fun t ↦ -x t) (fun t ↦ -y t) := fun t ↦ by
  refine ⟨(hxy t).1.neg, ?_⟩; rw [planarForceQ_neg]; exact (hxy t).2.neg

/-- `y`-axis reflection symmetry `Φ_x : (t, x, y) ↦ (-t, -x, y)` of the planar system. -/
theorem IsPlanarSystemSol.reflectX {μ ε q : ℝ} {x y : ℝ → ℝ}
    (hxy : IsPlanarSystemSol μ ε q x y) :
    IsPlanarSystemSol μ ε q (fun t ↦ -x (-t)) (fun t ↦ y (-t)) := fun t ↦ by
  have hn : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := hasDerivAt_neg t
  refine ⟨(((hxy (-t)).1.comp t hn).neg).congr_deriv (by ring), ?_⟩
  rw [planarForceQ_neg]
  exact ((hxy (-t)).2.comp t hn).congr_deriv (by ring)

/-- `x`-axis reflection symmetry `Φ_y : (t, x, y) ↦ (-t, x, -y)` of the planar system. -/
theorem IsPlanarSystemSol.reflectY {μ ε q : ℝ} {x y : ℝ → ℝ}
    (hxy : IsPlanarSystemSol μ ε q x y) :
    IsPlanarSystemSol μ ε q (fun t ↦ x (-t)) (fun t ↦ -y (-t)) := fun t ↦ by
  have hn : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := hasDerivAt_neg t
  exact ⟨((hxy (-t)).1.comp t hn).congr_deriv (by ring),
    (((hxy (-t)).2.comp t hn).neg).congr_deriv (by ring)⟩

/-- `y`-axis reflection centered at `t₀`: `t ↦ (-x (2 * t₀ - t), y (2 * t₀ - t))`. -/
theorem IsPlanarSystemSol.reflectXAt {μ ε q : ℝ} {x y : ℝ → ℝ}
    (hxy : IsPlanarSystemSol μ ε q x y) (t₀ : ℝ) :
    IsPlanarSystemSol μ ε q (fun t ↦ -x (2 * t₀ - t)) (fun t ↦ y (2 * t₀ - t)) := by
  have h := (hxy.reflectX).shift (-2 * t₀); convert h using 1 <;> ext t <;> ring_nf

/-- `x`-axis reflection centered at `t₀`: `t ↦ (x (2 * t₀ - t), -y (2 * t₀ - t))`. -/
theorem IsPlanarSystemSol.reflectYAt {μ ε q : ℝ} {x y : ℝ → ℝ}
    (hxy : IsPlanarSystemSol μ ε q x y) (t₀ : ℝ) :
    IsPlanarSystemSol μ ε q (fun t ↦ x (2 * t₀ - t)) (fun t ↦ -y (2 * t₀ - t)) := by
  have h := (hxy.reflectY).shift (-2 * t₀); convert h using 1 <;> ext t <;> ring_nf

theorem IsAngularODESol.neg {μ ε q : ℝ} {w : ℝ → ℝ} (hw : IsAngularODESol μ ε q w) :
    IsAngularODESol μ ε q (fun θ ↦ -w θ) := hw.isPlanarSystemSol.neg.isAngularODESol

theorem IsAngularODESol.shift {μ ε q : ℝ} {w : ℝ → ℝ} (hw : IsAngularODESol μ ε q w) (τ : ℝ) :
    IsAngularODESol μ ε q (fun θ ↦ w (θ + τ)) := (hw.isPlanarSystemSol.shift τ).isAngularODESol

theorem IsAngularODESol.reflect {μ ε q : ℝ} {w : ℝ → ℝ} (hw : IsAngularODESol μ ε q w) :
    IsAngularODESol μ ε q (fun θ ↦ w (-θ)) := hw.isPlanarSystemSol.reflectY.isAngularODESol

theorem IsAngularODESol.reflectAt {μ ε q : ℝ} {w : ℝ → ℝ} (hw : IsAngularODESol μ ε q w)
    (t₀ : ℝ) : IsAngularODESol μ ε q (fun θ ↦ w (2 * t₀ - θ)) :=
  (hw.isPlanarSystemSol.reflectYAt t₀).isAngularODESol

theorem IsAngularODESol.neg_reflectAt {μ ε q : ℝ} {w : ℝ → ℝ} (hw : IsAngularODESol μ ε q w)
    (t₀ : ℝ) : IsAngularODESol μ ε q (fun θ ↦ -w (2 * t₀ - θ)) :=
  (hw.isPlanarSystemSol.reflectXAt t₀).isAngularODESol

/-! ### 5. Energy Conservation (First Integral) -/

/-- Along any solution `(x, y)` with `0 < q`, `t ↦ planarEnergyE μ ε q (x t) (y t)` has derivative
`0` everywhere on `ℝ` (including at crossings `x(t) = 0` when `0 < q < 1`). -/
theorem hasDerivAt_planarEnergyE_of_isPlanarSystemSol {μ ε q : ℝ} (hq : 0 < q)
    {x y : ℝ → ℝ} (hxy : IsPlanarSystemSol μ ε q x y) (t : ℝ) :
    HasDerivAt (fun s ↦ planarEnergyE μ ε q (x s) (y s)) 0 t := by
  have hy2 := (hxy t).2.pow 2
  have hU := (hasDerivAt_planarPotentialU μ ε hq (x t)).comp t (hxy t).1
  refine (hy2.add hU).congr_deriv ?_; ring

/-- Global energy conservation for `0 < q`: `E(x(t), y(t)) = E(x(t₀), y(t₀))` for all `t, t₀`. -/
theorem planarEnergyE_eq_const_of_isPlanarSystemSol {μ ε q : ℝ} (hq : 0 < q)
    {x y : ℝ → ℝ} (hxy : IsPlanarSystemSol μ ε q x y) (t t₀ : ℝ) :
    planarEnergyE μ ε q (x t) (y t) = planarEnergyE μ ε q (x t₀) (y t₀) :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_planarEnergyE_of_isPlanarSystemSol hq hxy s).differentiableAt)
    (fun s ↦ (hasDerivAt_planarEnergyE_of_isPlanarSystemSol hq hxy s).deriv) t t₀

/-- Potential-difference form of the first integral along `(x, y)` for `0 < q`. -/
theorem sq_sub_sq_eq_planarPotentialU_sub {μ ε q : ℝ} (hq : 0 < q) {x y : ℝ → ℝ}
    (hxy : IsPlanarSystemSol μ ε q x y) (t t₀ : ℝ) :
    y t ^ 2 - y t₀ ^ 2 = planarPotentialU μ ε q (x t₀) - planarPotentialU μ ε q (x t) := by
  have hE := planarEnergyE_eq_const_of_isPlanarSystemSol hq hxy t t₀
  rw [planarEnergyE_apply, planarEnergyE_apply] at hE; linarith

/-- Explicit orbit equation along any solution `(x, y)` of the planar system for `0 < q`. -/
theorem sq_sub_sq_eq_of_isPlanarSystemSol {μ ε q : ℝ} (hq : 0 < q) {x y : ℝ → ℝ}
    (hxy : IsPlanarSystemSol μ ε q x y) (t t₀ : ℝ) :
    y t ^ 2 - y t₀ ^ 2 =
      -μ * (x t ^ 2 - x t₀ ^ 2) +
        2 * ε / (q + 1) * (|x t| ^ (q + 1) - |x t₀| ^ (q + 1)) := by
  have h := sq_sub_sq_eq_planarPotentialU_sub hq hxy t t₀
  rw [planarPotentialU_apply, planarPotentialU_apply] at h; linarith

/-- First integral identity for solutions `w` of `w'' + μ w = ε w |w|^{q - 1}` (`0 < q`). -/
theorem sq_deriv_eq_of_isAngularODESol {μ ε q : ℝ} (hq : 0 < q) {w : ℝ → ℝ}
    (hw : IsAngularODESol μ ε q w) (t t₀ : ℝ) :
    deriv w t ^ 2 =
      deriv w t₀ ^ 2 - μ * (w t ^ 2 - w t₀ ^ 2) +
        2 * ε / (q + 1) * (|w t| ^ (q + 1) - |w t₀| ^ (q + 1)) := by
  linarith [sq_sub_sq_eq_of_isPlanarSystemSol hq hw.isPlanarSystemSol t t₀]

/-! ### 6. Global Cauchy Uniqueness (`1 < q`) and Axis-Reflection Closure -/

private lemma sq_diff_eq_zero_of_lipschitz_on_Icc {μ ε q L a b : ℝ} {x₁ y₁ x₂ y₂ : ℝ → ℝ}
    (h₁ : IsPlanarSystemSol μ ε q x₁ y₁) (h₂ : IsPlanarSystemSol μ ε q x₂ y₂)
    (hL : 0 ≤ L) (hab : a ≤ b) (hxa : x₁ a = x₂ a) (hya : y₁ a = y₂ a)
    (hlip : ∀ τ ∈ Icc a b,
      |planarForceQ μ ε q (x₁ τ) - planarForceQ μ ε q (x₂ τ)| ≤ L * |x₁ τ - x₂ τ|) :
    (x₁ b - x₂ b) ^ 2 + (y₁ b - y₂ b) ^ 2 = 0 := by
  let K : ℝ := 2 + L ^ 2
  let f : ℝ → ℝ := fun τ ↦ (x₁ τ - x₂ τ) ^ 2 + (y₁ τ - y₂ τ) ^ 2
  let g : ℝ → ℝ := fun τ ↦ Real.exp (-K * (τ - a)) * f τ
  have hg_deriv : ∀ τ, HasDerivAt g (Real.exp (-K * (τ - a)) *
      ((2 * (x₁ τ - x₂ τ) * (y₁ τ - y₂ τ) +
        2 * (y₁ τ - y₂ τ) * (planarForceQ μ ε q (x₁ τ) - planarForceQ μ ε q (x₂ τ))) -
        K * f τ)) τ := fun τ ↦ by
    have hf : HasDerivAt f (2 * (x₁ τ - x₂ τ) * (y₁ τ - y₂ τ) +
        2 * (y₁ τ - y₂ τ) * (planarForceQ μ ε q (x₁ τ) - planarForceQ μ ε q (x₂ τ))) τ := by
      refine ((((h₁ τ).1.fun_sub (h₂ τ).1).pow 2).fun_add
        (((h₁ τ).2.fun_sub (h₂ τ).2).pow 2)).congr_deriv ?_; ring
    have hexp : HasDerivAt (fun z ↦ Real.exp (-K * (z - a)))
        (Real.exp (-K * (τ - a)) * (-K * 1)) τ :=
      (((hasDerivAt_id τ).sub_const a).const_mul (-K)).exp
    refine (hexp.mul hf).congr_deriv ?_; ring
  have hg_anti : AntitoneOn g (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun τ _ ↦ (hg_deriv τ).continuousAt.continuousWithinAt)
      (fun τ _ ↦ (hg_deriv τ).differentiableAt.differentiableWithinAt) fun τ hτ ↦ ?_
    rw [interior_Icc] at hτ; rw [(hg_deriv τ).deriv]
    set dx := x₁ τ - x₂ τ; set dy := y₁ τ - y₂ τ
    set dQ := planarForceQ μ ε q (x₁ τ) - planarForceQ μ ε q (x₂ τ)
    have hQ := hlip τ ⟨hτ.1.le, hτ.2.le⟩
    have hQ2 : dQ ^ 2 ≤ L ^ 2 * dx ^ 2 := by
      calc dQ ^ 2 = |dQ| ^ 2 := (sq_abs _).symm
        _ ≤ (L * |dx|) ^ 2 := by
          rw [sq_le_sq, abs_abs, abs_of_nonneg (mul_nonneg hL (abs_nonneg _))]; exact hQ
        _ = L ^ 2 * dx ^ 2 := by rw [mul_pow, sq_abs]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    change 2 * dx * dy + 2 * dy * dQ - (2 + L ^ 2) * (dx ^ 2 + dy ^ 2) ≤ 0
    nlinarith [sq_nonneg (dx - dy), sq_nonneg (dy - dQ), sq_nonneg L, sq_nonneg dy, hQ2]
  have hgb : g b ≤ 0 := by simpa [g, f, hxa, hya] using hg_anti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hgeq : g b = 0 := le_antisymm hgb
    (mul_nonneg (Real.exp_pos _).le (by dsimp [f]; positivity))
  exact (mul_eq_zero.mp hgeq).resolve_left (Real.exp_pos _).ne'

private lemma sq_diff_eq_zero_of_le {μ ε q : ℝ} (hq : 1 < q) {x₁ y₁ x₂ y₂ : ℝ → ℝ}
    (h₁ : IsPlanarSystemSol μ ε q x₁ y₁) (h₂ : IsPlanarSystemSol μ ε q x₂ y₂)
    {t₀ t : ℝ} (hx₀ : x₁ t₀ = x₂ t₀) (hy₀ : y₁ t₀ = y₂ t₀) (hle : t₀ ≤ t) :
    (x₁ t - x₂ t) ^ 2 + (y₁ t - y₂ t) ^ 2 = 0 := by
  obtain ⟨s₁, _, hs₁_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hle)
    (continuous_abs.comp h₁.continuous_left).continuousOn
  obtain ⟨s₂, _, hs₂_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hle)
    (continuous_abs.comp h₂.continuous_left).continuousOn
  let M : ℝ := max |x₁ s₁| |x₂ s₂|
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  have hL : 0 ≤ |μ| + |ε| * q * M ^ (q - 1) := by
    have hq0 : 0 < q := zero_lt_one.trans hq; positivity
  exact sq_diff_eq_zero_of_lipschitz_on_Icc h₁ h₂ hL hle hx₀ hy₀ fun τ hτ ↦
    abs_planarForceQ_sub_le_of_one_lt μ ε hq
      (le_trans (hs₁_max hτ) (le_max_left _ _)) (le_trans (hs₂_max hτ) (le_max_right _ _))

/-- Global initial-value uniqueness for the planar system when `1 < q`: any two solutions agreeing
at `t₀` coincide for all `t ∈ ℝ`. -/
theorem IsPlanarSystemSol.eq_of_eq_at {μ ε q : ℝ} (hq : 1 < q) {x₁ y₁ x₂ y₂ : ℝ → ℝ}
    (h₁ : IsPlanarSystemSol μ ε q x₁ y₁) (h₂ : IsPlanarSystemSol μ ε q x₂ y₂)
    {t₀ : ℝ} (hx₀ : x₁ t₀ = x₂ t₀) (hy₀ : y₁ t₀ = y₂ t₀) (t : ℝ) :
    x₁ t = x₂ t ∧ y₁ t = y₂ t := by
  have hsum : (x₁ t - x₂ t) ^ 2 + (y₁ t - y₂ t) ^ 2 = 0 := by
    rcases le_total t₀ t with hle | hle
    · exact sq_diff_eq_zero_of_le hq h₁ h₂ hx₀ hy₀ hle
    · have h := sq_diff_eq_zero_of_le hq h₁.reflectY h₂.reflectY
        (by simp [hx₀]) (by simp [hy₀]) (neg_le_neg hle)
      simp only [neg_neg] at h
      linarith [show (-y₁ t - -y₂ t) ^ 2 = (y₁ t - y₂ t) ^ 2 by ring]
  exact ⟨sub_eq_zero.mp (by nlinarith [sq_nonneg (x₁ t - x₂ t), sq_nonneg (y₁ t - y₂ t)]),
    sub_eq_zero.mp (by nlinarith [sq_nonneg (x₁ t - x₂ t), sq_nonneg (y₁ t - y₂ t)])⟩

theorem IsPlanarSystemSol.eq_left_of_eq_at {μ ε q : ℝ} (hq : 1 < q) {x₁ y₁ x₂ y₂ : ℝ → ℝ}
    (h₁ : IsPlanarSystemSol μ ε q x₁ y₁) (h₂ : IsPlanarSystemSol μ ε q x₂ y₂)
    {t₀ : ℝ} (hx₀ : x₁ t₀ = x₂ t₀) (hy₀ : y₁ t₀ = y₂ t₀) (t : ℝ) : x₁ t = x₂ t :=
  (h₁.eq_of_eq_at hq h₂ hx₀ hy₀ t).1

theorem IsPlanarSystemSol.eq_right_of_eq_at {μ ε q : ℝ} (hq : 1 < q) {x₁ y₁ x₂ y₂ : ℝ → ℝ}
    (h₁ : IsPlanarSystemSol μ ε q x₁ y₁) (h₂ : IsPlanarSystemSol μ ε q x₂ y₂)
    {t₀ : ℝ} (hx₀ : x₁ t₀ = x₂ t₀) (hy₀ : y₁ t₀ = y₂ t₀) (t : ℝ) : y₁ t = y₂ t :=
  (h₁.eq_of_eq_at hq h₂ hx₀ hy₀ t).2

/-- Global initial-value uniqueness for the scalar ODE `w'' + μ w = ε w |w|^{q - 1}` (`1 < q`). -/
theorem IsAngularODESol.eq_of_eq_at {μ ε q : ℝ} (hq : 1 < q) {w₁ w₂ : ℝ → ℝ}
    (hw₁ : IsAngularODESol μ ε q w₁) (hw₂ : IsAngularODESol μ ε q w₂)
    {t₀ : ℝ} (hw₀ : w₁ t₀ = w₂ t₀) (hdw₀ : deriv w₁ t₀ = deriv w₂ t₀) (t : ℝ) :
    w₁ t = w₂ t :=
  hw₁.isPlanarSystemSol.eq_left_of_eq_at hq hw₂.isPlanarSystemSol hw₀ hdw₀ t

/-- If `x t₀ = 0` (`1 < q`), then `x` is odd under time reflection across `t₀`. -/
theorem IsPlanarSystemSol.x_reflect_of_x_eq_zero {μ ε q : ℝ} (hq : 1 < q) {x y : ℝ → ℝ}
    (hxy : IsPlanarSystemSol μ ε q x y) {t₀ : ℝ} (hx₀ : x t₀ = 0) (t : ℝ) :
    x (2 * t₀ - t) = -x t :=
  neg_eq_iff_eq_neg.mp ((hxy.reflectXAt t₀).eq_left_of_eq_at hq hxy
    (by ring_nf; rw [hx₀, neg_zero]) (by ring_nf) t)

/-- If `x t₀ = 0` (`1 < q`), then `y` is even under time reflection across `t₀`. -/
theorem IsPlanarSystemSol.y_reflect_of_x_eq_zero {μ ε q : ℝ} (hq : 1 < q) {x y : ℝ → ℝ}
    (hxy : IsPlanarSystemSol μ ε q x y) {t₀ : ℝ} (hx₀ : x t₀ = 0) (t : ℝ) :
    y (2 * t₀ - t) = y t :=
  (hxy.reflectXAt t₀).eq_right_of_eq_at hq hxy (by ring_nf; rw [hx₀, neg_zero]) (by ring_nf) t

/-- If `y t₀ = 0` (`1 < q`), then `x` is even under time reflection across `t₀`. -/
theorem IsPlanarSystemSol.x_reflect_of_y_eq_zero {μ ε q : ℝ} (hq : 1 < q) {x y : ℝ → ℝ}
    (hxy : IsPlanarSystemSol μ ε q x y) {t₀ : ℝ} (hy₀ : y t₀ = 0) (t : ℝ) :
    x (2 * t₀ - t) = x t :=
  (hxy.reflectYAt t₀).eq_left_of_eq_at hq hxy (by ring_nf) (by ring_nf; rw [hy₀, neg_zero]) t

/-- If `y t₀ = 0` (`1 < q`), then `y` is odd under time reflection across `t₀`. -/
theorem IsPlanarSystemSol.y_reflect_of_y_eq_zero {μ ε q : ℝ} (hq : 1 < q) {x y : ℝ → ℝ}
    (hxy : IsPlanarSystemSol μ ε q x y) {t₀ : ℝ} (hy₀ : y t₀ = 0) (t : ℝ) :
    y (2 * t₀ - t) = -y t :=
  neg_eq_iff_eq_neg.mp ((hxy.reflectYAt t₀).eq_right_of_eq_at hq hxy
    (by ring_nf) (by ring_nf; rw [hy₀, neg_zero]) t)

/-- Any solution (`1 < q`) crossing the `y`-axis at `t₀` and the `x`-axis at `t₁` has anti-periodic
position with half-period `2 * (t₁ - t₀)`. -/
theorem IsPlanarSystemSol.antiperiodic_x_of_x_eq_zero_of_y_eq_zero {μ ε q : ℝ} (hq : 1 < q)
    {x y : ℝ → ℝ} (hxy : IsPlanarSystemSol μ ε q x y) {t₀ t₁ : ℝ}
    (hx₀ : x t₀ = 0) (hy₁ : y t₁ = 0) (t : ℝ) : x (t + 2 * (t₁ - t₀)) = -x t := by
  calc x (t + 2 * (t₁ - t₀)) = x (2 * t₁ - (2 * t₀ - t)) := by ring_nf
    _ = x (2 * t₀ - t) := hxy.x_reflect_of_y_eq_zero hq hy₁ (2 * t₀ - t)
    _ = -x t := hxy.x_reflect_of_x_eq_zero hq hx₀ t

/-- Any solution (`1 < q`) crossing the `y`-axis at `t₀` and the `x`-axis at `t₁` has anti-periodic
velocity with half-period `2 * (t₁ - t₀)`. -/
theorem IsPlanarSystemSol.antiperiodic_y_of_x_eq_zero_of_y_eq_zero {μ ε q : ℝ} (hq : 1 < q)
    {x y : ℝ → ℝ} (hxy : IsPlanarSystemSol μ ε q x y) {t₀ t₁ : ℝ}
    (hx₀ : x t₀ = 0) (hy₁ : y t₁ = 0) (t : ℝ) : y (t + 2 * (t₁ - t₀)) = -y t := by
  calc y (t + 2 * (t₁ - t₀)) = y (2 * t₁ - (2 * t₀ - t)) := by ring_nf
    _ = -y (2 * t₀ - t) := hxy.y_reflect_of_y_eq_zero hq hy₁ (2 * t₀ - t)
    _ = -y t := by rw [hxy.y_reflect_of_x_eq_zero hq hx₀ t]

/-- Any solution (`1 < q`) crossing both axes at `t₀` and `t₁` has `4 * (t₁ - t₀)`-periodic `x`. -/
theorem IsPlanarSystemSol.periodic_x_of_x_eq_zero_of_y_eq_zero {μ ε q : ℝ} (hq : 1 < q)
    {x y : ℝ → ℝ} (hxy : IsPlanarSystemSol μ ε q x y) {t₀ t₁ : ℝ}
    (hx₀ : x t₀ = 0) (hy₁ : y t₁ = 0) : Function.Periodic x (4 * (t₁ - t₀)) := fun t ↦ by
  calc x (t + 4 * (t₁ - t₀)) = x (t + 2 * (t₁ - t₀) + 2 * (t₁ - t₀)) := by ring_nf
    _ = -x (t + 2 * (t₁ - t₀)) :=
      hxy.antiperiodic_x_of_x_eq_zero_of_y_eq_zero hq hx₀ hy₁ (t + 2 * (t₁ - t₀))
    _ = -(-x t) := by rw [hxy.antiperiodic_x_of_x_eq_zero_of_y_eq_zero hq hx₀ hy₁ t]
    _ = x t := neg_neg _

/-- Any solution (`1 < q`) crossing both axes at `t₀` and `t₁` has `4 * (t₁ - t₀)`-periodic `y`. -/
theorem IsPlanarSystemSol.periodic_y_of_x_eq_zero_of_y_eq_zero {μ ε q : ℝ} (hq : 1 < q)
    {x y : ℝ → ℝ} (hxy : IsPlanarSystemSol μ ε q x y) {t₀ t₁ : ℝ}
    (hx₀ : x t₀ = 0) (hy₁ : y t₁ = 0) : Function.Periodic y (4 * (t₁ - t₀)) := fun t ↦ by
  calc y (t + 4 * (t₁ - t₀)) = y (t + 2 * (t₁ - t₀) + 2 * (t₁ - t₀)) := by ring_nf
    _ = -y (t + 2 * (t₁ - t₀)) :=
      hxy.antiperiodic_y_of_x_eq_zero_of_y_eq_zero hq hx₀ hy₁ (t + 2 * (t₁ - t₀))
    _ = -(-y t) := by rw [hxy.antiperiodic_y_of_x_eq_zero_of_y_eq_zero hq hx₀ hy₁ t]
    _ = y t := neg_neg _

/-- Any solution (`1 < q`) crossing the `x`-axis twice has `2 * (t₁ - t₀)`-periodic `x`. -/
theorem IsPlanarSystemSol.periodic_x_of_y_eq_zero_twice {μ ε q : ℝ} (hq : 1 < q)
    {x y : ℝ → ℝ} (hxy : IsPlanarSystemSol μ ε q x y) {t₀ t₁ : ℝ}
    (hy₀ : y t₀ = 0) (hy₁ : y t₁ = 0) : Function.Periodic x (2 * (t₁ - t₀)) := fun t ↦ by
  calc x (t + 2 * (t₁ - t₀)) = x (2 * t₁ - (2 * t₀ - t)) := by ring_nf
    _ = x (2 * t₀ - t) := hxy.x_reflect_of_y_eq_zero hq hy₁ (2 * t₀ - t)
    _ = x t := hxy.x_reflect_of_y_eq_zero hq hy₀ t

/-- Any solution (`1 < q`) crossing the `x`-axis twice has `2 * (t₁ - t₀)`-periodic `y`. -/
theorem IsPlanarSystemSol.periodic_y_of_y_eq_zero_twice {μ ε q : ℝ} (hq : 1 < q)
    {x y : ℝ → ℝ} (hxy : IsPlanarSystemSol μ ε q x y) {t₀ t₁ : ℝ}
    (hy₀ : y t₀ = 0) (hy₁ : y t₁ = 0) : Function.Periodic y (2 * (t₁ - t₀)) := fun t ↦ by
  calc y (t + 2 * (t₁ - t₀)) = y (2 * t₁ - (2 * t₀ - t)) := by ring_nf
    _ = -y (2 * t₀ - t) := hxy.y_reflect_of_y_eq_zero hq hy₁ (2 * t₀ - t)
    _ = -(-y t) := by rw [hxy.y_reflect_of_y_eq_zero hq hy₀ t]
    _ = y t := neg_neg _

/-- Any solution (`1 < q`) crossing the `y`-axis twice has `2 * (t₁ - t₀)`-periodic `x`. -/
theorem IsPlanarSystemSol.periodic_x_of_x_eq_zero_twice {μ ε q : ℝ} (hq : 1 < q)
    {x y : ℝ → ℝ} (hxy : IsPlanarSystemSol μ ε q x y) {t₀ t₁ : ℝ}
    (hx₀ : x t₀ = 0) (hx₁ : x t₁ = 0) : Function.Periodic x (2 * (t₁ - t₀)) := fun t ↦ by
  calc x (t + 2 * (t₁ - t₀)) = x (2 * t₁ - (2 * t₀ - t)) := by ring_nf
    _ = -x (2 * t₀ - t) := hxy.x_reflect_of_x_eq_zero hq hx₁ (2 * t₀ - t)
    _ = -(-x t) := by rw [hxy.x_reflect_of_x_eq_zero hq hx₀ t]
    _ = x t := neg_neg _

/-- Any solution (`1 < q`) crossing the `y`-axis twice has `2 * (t₁ - t₀)`-periodic `y`. -/
theorem IsPlanarSystemSol.periodic_y_of_x_eq_zero_twice {μ ε q : ℝ} (hq : 1 < q)
    {x y : ℝ → ℝ} (hxy : IsPlanarSystemSol μ ε q x y) {t₀ t₁ : ℝ}
    (hx₀ : x t₀ = 0) (hx₁ : x t₁ = 0) : Function.Periodic y (2 * (t₁ - t₀)) := fun t ↦ by
  calc y (t + 2 * (t₁ - t₀)) = y (2 * t₁ - (2 * t₀ - t)) := by ring_nf
    _ = y (2 * t₀ - t) := hxy.y_reflect_of_x_eq_zero hq hx₁ (2 * t₀ - t)
    _ = y t := hxy.y_reflect_of_x_eq_zero hq hx₀ t

private lemma abs_planarForceQ_sub_le_of_pos_on_Icc {μ ε q m u v : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hm : 0 < m) (hu : m ≤ |u|) (hv : m ≤ |v|) (hsgn : 0 < u * v) :
    |planarForceQ μ ε q u - planarForceQ μ ε q v| ≤
      (|μ| + |ε| * q * m ^ (q - 1)) * |u - v| := by
  have hlip : ∀ a b : ℝ, a ≤ b → m ≤ |a| → m ≤ |b| → 0 < a * b →
      |planarForceQ μ ε q b - planarForceQ μ ε q a| ≤
        (|μ| + |ε| * q * m ^ (q - 1)) * (b - a) := by
    intro a b hab ha hb hsg
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    · have hne : ∀ c ∈ Ioo a b, m ≤ |c| ∧ c ≠ 0 := fun c hc ↦ by
        rcases lt_or_gt_of_ne (left_ne_zero_of_mul hsg.ne') with han | hap
        · have hbn : b < 0 := by nlinarith
          have hcn : c < 0 := hc.2.trans hbn
          exact ⟨by rw [abs_of_neg hcn]; rw [abs_of_neg hbn] at hb; linarith [hc.2], hcn.ne⟩
        · have hcp : 0 < c := hap.trans hc.1
          exact ⟨by rw [abs_of_pos hcp]; rw [abs_of_pos hap] at ha; linarith [hc.1], hcp.ne'⟩
      obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (planarForceQ μ ε q)
        (fun x ↦ -μ + ε * q * |x| ^ (q - 1)) hlt
        (continuous_planarForceQ_of_pos μ ε hq0).continuousOn
        (fun x hx ↦ hasDerivAt_planarForceQ_of_ne_zero μ ε (hne x hx).2)
      have hpos : 0 < b - a := sub_pos.mpr hlt
      rw [((eq_div_iff hpos.ne').mp hceq).symm, abs_mul, abs_of_pos hpos]
      refine mul_le_mul_of_nonneg_right ?_ hpos.le
      have hcpow : |c| ^ (q - 1) ≤ m ^ (q - 1) :=
        Real.rpow_le_rpow_of_nonpos hm (hne c hc).1 (sub_nonpos.mpr hq1.le)
      have htri : |-μ + ε * q * |c| ^ (q - 1)| ≤ |μ| + |ε| * q * |c| ^ (q - 1) := by
        calc |-μ + ε * q * |c| ^ (q - 1)|
          _ ≤ |-μ| + |ε * q * |c| ^ (q - 1)| := abs_add_le _ _
          _ = |μ| + |ε| * q * |c| ^ (q - 1) := by
            rw [abs_neg, abs_mul, abs_mul, abs_of_pos hq0,
              abs_of_nonneg (Real.rpow_nonneg (abs_nonneg c) _)]
      have hmul : |ε| * q * |c| ^ (q - 1) ≤ |ε| * q * m ^ (q - 1) :=
        mul_le_mul_of_nonneg_left hcpow (mul_nonneg (abs_nonneg ε) hq0.le)
      linarith
  rcases le_total u v with huv | hvu
  · rw [abs_sub_comm (planarForceQ μ ε q u), abs_sub_comm u v,
      abs_of_nonneg (sub_nonneg.mpr huv)]
    exact hlip u v huv hu hv hsgn
  · rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact hlip v u hvu hv hu (by rwa [mul_comm])

private lemma eq_of_eq_at_sublinear_near_ne_zero {μ ε q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {x₁ y₁ x₂ y₂ : ℝ → ℝ} (h₁ : IsPlanarSystemSol μ ε q x₁ y₁)
    (h₂ : IsPlanarSystemSol μ ε q x₂ y₂) {s : ℝ} (hxs : x₁ s = x₂ s) (hys : y₁ s = y₂ s)
    (hne : x₁ s ≠ 0) :
    ∃ δ > 0, ∀ t ∈ Icc (s - δ) (s + δ), x₁ t = x₂ t ∧ y₁ t = y₂ t := by
  have hpos1 : |x₁ s| / 2 < |x₁ s| := half_lt_self (abs_pos.mpr hne)
  have hopen : IsOpen {t : ℝ | |x₁ s| / 2 < |x₁ t| ∧ |x₁ s| / 2 < |x₂ t| ∧
      0 < x₁ t * x₁ s ∧ 0 < x₂ t * x₁ s} :=
    (isOpen_Ioi.preimage (continuous_abs.comp h₁.continuous_left)).inter
      ((isOpen_Ioi.preimage (continuous_abs.comp h₂.continuous_left)).inter
        ((isOpen_Ioi.preimage (h₁.continuous_left.mul continuous_const)).inter
          (isOpen_Ioi.preimage (h₂.continuous_left.mul continuous_const))))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen s
    ⟨hpos1, hxs ▸ hpos1, mul_self_pos.mpr hne, hxs ▸ mul_self_pos.mpr hne⟩
  refine ⟨r / 2, half_pos hr, fun t ht ↦ ?_⟩
  let m : ℝ := |x₁ s| / 2; have hm : 0 < m := half_pos (abs_pos.mpr hne)
  let L : ℝ := |μ| + |ε| * q * m ^ (q - 1); have hL : 0 ≤ L := by dsimp [L]; positivity
  have hlip : ∀ u ∈ Icc (s - r / 2) (s + r / 2),
      |planarForceQ μ ε q (x₁ u) - planarForceQ μ ε q (x₂ u)| ≤ L * |x₁ u - x₂ u| := fun u hu ↦ by
    have hbu := hball (show u ∈ Metric.ball s r by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
    have hsq : 0 < (x₁ u * x₂ u) * (x₁ s ^ 2) := by
      linarith [mul_pos hbu.2.2.1 hbu.2.2.2]
    exact abs_planarForceQ_sub_le_of_pos_on_Icc hq0 hq1 hm hbu.1.le hbu.2.1.le
      ((mul_pos_iff_of_pos_right (sq_pos_of_ne_zero hne)).mp hsq)
  have hsum : (x₁ t - x₂ t) ^ 2 + (y₁ t - y₂ t) ^ 2 = 0 := by
    rcases le_total s t with hst | hts
    · exact sq_diff_eq_zero_of_lipschitz_on_Icc h₁ h₂ hL hst hxs hys fun τ hτ ↦
        hlip τ ⟨by linarith [hτ.1], hτ.2.trans ht.2⟩
    · have h := sq_diff_eq_zero_of_lipschitz_on_Icc h₁.reflectY h₂.reflectY hL (neg_le_neg hts)
        (by simp [hxs]) (by simp [hys]) fun τ hτ ↦
          hlip (-τ) ⟨by linarith [hτ.2, ht.1], by linarith [hτ.1]⟩
      simp only [neg_neg] at h
      linarith [show (-y₁ t - -y₂ t) ^ 2 = (y₁ t - y₂ t) ^ 2 by ring]
  exact ⟨sub_eq_zero.mp (by nlinarith [sq_nonneg (x₁ t - x₂ t), sq_nonneg (y₁ t - y₂ t)]),
    sub_eq_zero.mp (by nlinarith [sq_nonneg (x₁ t - x₂ t), sq_nonneg (y₁ t - y₂ t)])⟩

private lemma eq_of_eq_at_sublinear_near_zero_pos_y {μ ε q : ℝ} (hq0 : 0 < q)
    {x₁ y₁ x₂ y₂ : ℝ → ℝ} (h₁ : IsPlanarSystemSol μ ε q x₁ y₁)
    (h₂ : IsPlanarSystemSol μ ε q x₂ y₂) {s : ℝ} (hx₁s : x₁ s = 0) (hx₂s : x₂ s = 0)
    (hys : y₁ s = y₂ s) (hypos : 0 < y₁ s) :
    ∃ δ > 0, ∀ t ∈ Icc (s - δ) (s + δ), x₁ t = x₂ t ∧ y₁ t = y₂ t := by
  let E : ℝ := y₁ s ^ 2
  have hE₁ : ∀ t, y₁ t ^ 2 + planarPotentialU μ ε q (x₁ t) = E := fun t ↦ by
    have h := planarEnergyE_eq_const_of_isPlanarSystemSol hq0 h₁ t s
    rwa [planarEnergyE_apply, hx₁s, planarEnergyE_zero_left (by linarith)] at h
  have hE₂ : ∀ t, y₂ t ^ 2 + planarPotentialU μ ε q (x₂ t) = E := fun t ↦ by
    have h := planarEnergyE_eq_const_of_isPlanarSystemSol hq0 h₂ t s
    rwa [planarEnergyE_apply, hx₂s, planarEnergyE_zero_left (by linarith), ← hys] at h
  have hopen : IsOpen {t : ℝ | 0 < y₁ t ∧ 0 < y₂ t} :=
    (isOpen_Ioi.preimage h₁.continuous_right).inter (isOpen_Ioi.preimage h₂.continuous_right)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen s ⟨hypos, hys ▸ hypos⟩
  have hpos_y : ∀ t ∈ Icc (s - r / 2) (s + r / 2), 0 < y₁ t ∧ 0 < y₂ t := fun t ht ↦
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  have hy₁_eq : ∀ t ∈ Icc (s - r / 2) (s + r / 2),
      y₁ t = Real.sqrt (E - planarPotentialU μ ε q (x₁ t)) := fun t ht ↦ by
    rw [← Real.sqrt_sq (hpos_y t ht).1.le]; congr 1; linarith [hE₁ t]
  have hy₂_eq : ∀ t ∈ Icc (s - r / 2) (s + r / 2),
      y₂ t = Real.sqrt (E - planarPotentialU μ ε q (x₂ t)) := fun t ht ↦ by
    rw [← Real.sqrt_sq (hpos_y t ht).2.le]; congr 1; linarith [hE₂ t]
  have hUcont : Continuous (planarPotentialU μ ε q) :=
    continuous_planarPotentialU_of_neg_one_lt μ ε (by linarith)
  have hU0 : planarPotentialU μ ε q 0 < E := by
    rw [planarPotentialU_zero (by linarith)]; exact sq_pos_of_pos hypos
  obtain ⟨η, hη, hηU⟩ := Metric.isOpen_iff.mp (isOpen_Iio.preimage hUcont) 0 hU0
  let f : ℝ → ℝ := fun u ↦ (Real.sqrt (E - planarPotentialU μ ε q u))⁻¹
  have hf_cont : ContinuousOn f (Icc (-(η / 2)) (η / 2)) := by
    refine ContinuousOn.inv₀
      (Real.continuous_sqrt.continuousOn.comp
        (continuousOn_const.sub hUcont.continuousOn) (mapsTo_univ _ _)) fun u hu ↦ ?_
    have hlt : planarPotentialU μ ε q u < E := hηU (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hu.1, hu.2])
    exact (Real.sqrt_pos.mpr (sub_pos.mpr hlt)).ne'
  let F : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, f u
  have hF_deriv : ∀ x ∈ Ioo (-(η / 2)) (η / 2), HasDerivAt F (f x) x := fun x hx ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hf_cont.intervalIntegrable_of_Icc (by linarith)).mono_set
        (by
          rw [uIcc_of_le (by linarith : -(η / 2) ≤ η / 2)]
          exact uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨hx.1.le, hx.2.le⟩))
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
        (fun u hu ↦ hf_cont.continuousAt (Icc_mem_nhds hu.1 hu.2)) x hx)
      (hf_cont.continuousAt (Icc_mem_nhds hx.1 hx.2))
  have hopen_x : IsOpen {t : ℝ | |x₁ t| < η / 2 ∧ |x₂ t| < η / 2} :=
    (isOpen_Iio.preimage (continuous_abs.comp h₁.continuous_left)).inter
      (isOpen_Iio.preimage (continuous_abs.comp h₂.continuous_left))
  obtain ⟨δ₀, hδ₀, hball_x⟩ := Metric.isOpen_iff.mp hopen_x s
    ⟨by simpa [hx₁s] using half_pos hη, by simpa [hx₂s] using half_pos hη⟩
  let δ : ℝ := min (r / 2) (δ₀ / 2)
  have hδ : 0 < δ := lt_min (half_pos hr) (half_pos hδ₀)
  have hbd_x : ∀ t ∈ Icc (s - δ) (s + δ),
      x₁ t ∈ Ioo (-(η / 2)) (η / 2) ∧ x₂ t ∈ Ioo (-(η / 2)) (η / 2) := fun t ht ↦ by
    have hb := hball_x (show t ∈ Metric.ball s δ₀ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2, min_le_right (r / 2) (δ₀ / 2)])
    exact ⟨abs_lt.mp hb.1, abs_lt.mp hb.2⟩
  have hF_eq : ∀ {x y : ℝ → ℝ}, IsPlanarSystemSol μ ε q x y → x s = 0 →
      (∀ t ∈ Icc (s - δ) (s + δ), x t ∈ Ioo (-(η / 2)) (η / 2) ∧
        y t = Real.sqrt (E - planarPotentialU μ ε q (x t)) ∧ 0 < y t) →
      ∀ t ∈ Icc (s - δ) (s + δ), F (x t) = t - s := by
    intro x y hxy hxs hcond t ht
    have hd : ∀ u ∈ Icc (s - δ) (s + δ), HasDerivAt (fun z ↦ F (x z) - (z - s)) 0 u := by
      intro u hu
      obtain ⟨hxI, hyEq, hyP⟩ := hcond u hu
      have h1 : f (x u) * y u = 1 := by
        change (Real.sqrt (E - planarPotentialU μ ε q (x u)))⁻¹ * y u = 1
        rw [hyEq, inv_mul_cancel₀ (hyEq ▸ hyP.ne')]
      exact (((hF_deriv (x u) hxI).comp u (hxy u).1).sub
        ((hasDerivAt_id u).sub_const s)).congr_deriv (by linarith)
    have hconst : F (x t) - (t - s) = F (x s) - (s - s) := by
      have hc : ContinuousOn (fun z ↦ F (x z) - (z - s)) (Icc (s - δ) (s + δ)) :=
        fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt
      have hd' : DifferentiableOn ℝ (fun z ↦ F (x z) - (z - s)) (interior (Icc (s - δ) (s + δ))) :=
        fun u hu ↦ (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt
      have h0' : ∀ u ∈ interior (Icc (s - δ) (s + δ)), deriv (fun z ↦ F (x z) - (z - s)) u = 0 :=
        fun u hu ↦ (hd u (interior_subset hu)).deriv
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc hd' fun u hu ↦ (h0' u hu).ge
      have hanti := antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc hd' fun u hu ↦ (h0' u hu).le
      have hsI : s ∈ Icc (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
      rcases le_total s t with hst | hts
      · exact le_antisymm (hanti hsI ht hst) (hmono hsI ht hst)
      · exact le_antisymm (hmono ht hsI hts) (hanti ht hsI hts)
    have h0 : F (x s) - (s - s) = 0 := by simp [F, hxs]
    linarith
  have hF_mono : StrictMonoOn F (Ioo (-(η / 2)) (η / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun x hx ↦ (hF_deriv x hx).continuousAt.continuousWithinAt) fun x hx ↦ by
        rw [interior_Ioo] at hx; rw [(hF_deriv x hx).deriv]
        have hlt : planarPotentialU μ ε q x < E := hηU (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        exact inv_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hlt))
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have htI : ∀ u ∈ Icc (s - δ) (s + δ), u ∈ Icc (s - r / 2) (s + r / 2) := fun u hu ↦
    ⟨by linarith [hu.1, min_le_left (r / 2) (δ₀ / 2)],
      by linarith [hu.2, min_le_left (r / 2) (δ₀ / 2)]⟩
  have hF1 := hF_eq h₁ hx₁s (fun u hu ↦
    ⟨(hbd_x u hu).1, hy₁_eq u (htI u hu), (hpos_y u (htI u hu)).1⟩) t ht
  have hF2 := hF_eq h₂ hx₂s (fun u hu ↦
    ⟨(hbd_x u hu).2, hy₂_eq u (htI u hu), (hpos_y u (htI u hu)).2⟩) t ht
  have hxt : x₁ t = x₂ t := hF_mono.injOn (hbd_x t ht).1 (hbd_x t ht).2 (hF1.trans hF2.symm)
  exact ⟨hxt, by rw [hy₁_eq t (htI t ht), hy₂_eq t (htI t ht), hxt]⟩

/-- Global initial-value uniqueness for the sublinear (`0 < q < 1`) planar system along any
trajectory avoiding the singular origin `(0, 0)`: if `x₁ t₀ = x₂ t₀`, `y₁ t₀ = y₂ t₀`, and
`x₁ t ≠ 0 ∨ y₁ t ≠ 0` for all `t`, then `(x₁, y₁) = (x₂, y₂)` globally on `ℝ`. -/
theorem IsPlanarSystemSol.eq_of_eq_at_of_sublinear_ne_origin {μ ε q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) {x₁ y₁ x₂ y₂ : ℝ → ℝ} (h₁ : IsPlanarSystemSol μ ε q x₁ y₁)
    (h₂ : IsPlanarSystemSol μ ε q x₂ y₂) {t₀ : ℝ} (hx₀ : x₁ t₀ = x₂ t₀) (hy₀ : y₁ t₀ = y₂ t₀)
    (hne : ∀ t, x₁ t ≠ 0 ∨ y₁ t ≠ 0) (t : ℝ) : x₁ t = x₂ t ∧ y₁ t = y₂ t := by
  let S : Set ℝ := {s : ℝ | x₁ s = x₂ s ∧ y₁ s = y₂ s}
  have hS_closed : IsClosed S :=
    (isClosed_eq h₁.continuous_left h₂.continuous_left).inter
      (isClosed_eq h₁.continuous_right h₂.continuous_right)
  have hS_open : IsOpen S := Metric.isOpen_iff.mpr fun s ⟨hxs, hys⟩ ↦ by
    obtain ⟨δ, hδ, h⟩ : ∃ δ > 0, ∀ u ∈ Icc (s - δ) (s + δ), x₁ u = x₂ u ∧ y₁ u = y₂ u := by
      by_cases hx0 : x₁ s = 0
      · rcases lt_or_gt_of_ne ((hne s).resolve_left (not_not.mpr hx0)) with hyn | hyp
        · obtain ⟨δ, hδ, h⟩ := eq_of_eq_at_sublinear_near_zero_pos_y hq0 h₁.neg h₂.neg
            (by simp [hx0]) (by simp [← hxs, hx0]) (by simp [hys]) (neg_pos.mpr hyn)
          exact ⟨δ, hδ, fun u hu ↦ ⟨neg_inj.mp (h u hu).1, neg_inj.mp (h u hu).2⟩⟩
        · exact eq_of_eq_at_sublinear_near_zero_pos_y hq0 h₁ h₂ hx0 (hxs ▸ hx0) hys hyp
      · exact eq_of_eq_at_sublinear_near_ne_zero hq0 hq1 h₁ h₂ hxs hys hx0
    exact ⟨δ, hδ, fun u hu ↦ h u (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu; exact ⟨by linarith, by linarith⟩)⟩
  have hS_univ : S = univ :=
    (isClopen_iff.mp ⟨hS_closed, hS_open⟩).resolve_left
      (Set.ne_empty_iff_nonempty.mpr ⟨t₀, hx₀, hy₀⟩)
  have ht : t ∈ S := hS_univ.symm ▸ mem_univ t
  exact ht

/-- Sublinear (`0 < q < 1`) non-origin reflection symmetries and axis-crossing periodic closure:
any solution `(x, y)` with `x t₀ = 0`, `y t₀ ≠ 0`, and `y t₁ = 0` never hits the singular origin
`(0, 0)` (by energy conservation `E = y(t₀)² > 0`), is anti-periodic with half-period
`2 * (t₁ - t₀)`, and is periodic with period `4 * (t₁ - t₀)`. -/
theorem IsPlanarSystemSol.periodic_of_axis_crossings_of_sublinear {μ ε q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) {x y : ℝ → ℝ} (hxy : IsPlanarSystemSol μ ε q x y) {t₀ t₁ : ℝ}
    (hx₀ : x t₀ = 0) (hy₀ : y t₀ ≠ 0) (hy₁ : y t₁ = 0) :
    (∀ t, x (2 * t₀ - t) = -x t ∧ y (2 * t₀ - t) = y t) ∧
    (∀ t, x (2 * t₁ - t) = x t ∧ y (2 * t₁ - t) = -y t) ∧
    (∀ t, x (t + 2 * (t₁ - t₀)) = -x t ∧ y (t + 2 * (t₁ - t₀)) = -y t) ∧
    Function.Periodic x (4 * (t₁ - t₀)) ∧
    Function.Periodic y (4 * (t₁ - t₀)) := by
  have hne : ∀ t, x t ≠ 0 ∨ y t ≠ 0 := fun t ↦ by
    by_contra h; push Not at h
    have hE := planarEnergyE_eq_const_of_isPlanarSystemSol hq0 hxy t t₀
    rw [h.1, h.2, hx₀, planarEnergyE_zero_left (by linarith),
      planarEnergyE_zero_left (by linarith)] at hE
    exact hy₀ (sq_eq_zero_iff.mp (by linarith))
  have hrefX : ∀ t, x (2 * t₀ - t) = -x t ∧ y (2 * t₀ - t) = y t := fun t ↦ by
    have h := (hxy.reflectXAt t₀).eq_of_eq_at_of_sublinear_ne_origin hq0 hq1 hxy
      (t₀ := t₀) (by ring_nf; rw [hx₀, neg_zero]) (by ring_nf)
      (fun s ↦ (hne (2 * t₀ - s)).imp neg_ne_zero.mpr id) t
    exact ⟨neg_eq_iff_eq_neg.mp h.1, h.2⟩
  have hrefY : ∀ t, x (2 * t₁ - t) = x t ∧ y (2 * t₁ - t) = -y t := fun t ↦ by
    have h := (hxy.reflectYAt t₁).eq_of_eq_at_of_sublinear_ne_origin hq0 hq1 hxy
      (t₀ := t₁) (by ring_nf) (by ring_nf; rw [hy₁, neg_zero])
      (fun s ↦ (hne (2 * t₁ - s)).imp id neg_ne_zero.mpr) t
    exact ⟨h.1, neg_eq_iff_eq_neg.mp h.2⟩
  have hanti : ∀ t, x (t + 2 * (t₁ - t₀)) = -x t ∧ y (t + 2 * (t₁ - t₀)) = -y t := fun t ↦
    ⟨by rw [show t + 2 * (t₁ - t₀) = 2 * t₁ - (2 * t₀ - t) by ring, (hrefY _).1, (hrefX t).1],
     by rw [show t + 2 * (t₁ - t₀) = 2 * t₁ - (2 * t₀ - t) by ring, (hrefY _).2, (hrefX t).2]⟩
  refine ⟨hrefX, hrefY, hanti, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [show t + 4 * (t₁ - t₀) = t + 2 * (t₁ - t₀) + 2 * (t₁ - t₀) by ring,
      (hanti _).1, (hanti t).1, neg_neg]
  · rw [show t + 4 * (t₁ - t₀) = t + 2 * (t₁ - t₀) + 2 * (t₁ - t₀) by ring,
      (hanti _).2, (hanti t).2, neg_neg]

/-! ### 7. Non-Vacuity and Non-Tautology Witnesses -/

/-- Nonzero constant equilibrium solution at `c = planarCriticalPoint μ q` for `ε = 1, μ > 0`. -/
theorem isAngularODESol_const_planarCriticalPoint_pos_one {μ q : ℝ} (hμ : 0 < μ) (hq : q ≠ 1) :
    IsAngularODESol μ 1 q (fun _ ↦ planarCriticalPoint μ q) :=
  (isAngularODESol_const_iff μ 1 q _).mpr (planarForceQ_pos_one_planarCriticalPoint hμ hq)

/-- Nonzero constant equilibrium solution at `c = planarCriticalPoint μ q` for `ε = -1, μ < 0`. -/
theorem isAngularODESol_const_planarCriticalPoint_neg_one {μ q : ℝ} (hμ : μ < 0) (hq : q ≠ 1) :
    IsAngularODESol μ (-1) q (fun _ ↦ planarCriticalPoint μ q) :=
  (isAngularODESol_const_iff μ (-1) q _).mpr (planarForceQ_neg_one_planarCriticalPoint hμ hq)

/-- Non-tautology witness: the constant function `1` fails `IsAngularODESol 2 1 3`. -/
theorem not_isAngularODESol_const_one : ¬ IsAngularODESol 2 1 3 (fun _ ↦ 1) := by
  rw [isAngularODESol_const_iff, planarForceQ_apply, signedPow_one_right]; norm_num

/-- Non-vacuity and non-tautology witnesses for `ODE.IsAngularODESol` on `ℝ`:
zero solution, nonzero constant equilibrium `c = planarCriticalPoint μ q` (`ε = 1, μ > 0, q ≠ 1`),
and explicit non-solution `fun _ ↦ 1` at `μ = 2, ε = 1, q = 3`. -/
theorem exists_isAngularODESol_witnesses {μ q : ℝ} (hμ : 0 < μ) (hq : q ≠ 1) :
    IsAngularODESol μ 1 q 0 ∧
      (planarCriticalPoint μ q ≠ 0 ∧ IsAngularODESol μ 1 q (fun _ ↦ planarCriticalPoint μ q)) ∧
      ¬ IsAngularODESol 2 1 3 (fun _ ↦ 1) :=
  ⟨isAngularODESol_zero μ 1 q,
    ⟨(planarCriticalPoint_pos hμ.ne').ne',
      isAngularODESol_const_planarCriticalPoint_pos_one hμ hq⟩,
    not_isAngularODESol_const_one⟩

/-- Non-vacuity and non-tautology witnesses for `ODE.IsPlanarSystemSol` on `ℝ`:
zero solution, nonzero constant equilibrium, non-constant trajectory `(t, 1)` when `μ = ε = 0`,
and explicit non-solution `(1, 0)` at `μ = 2, ε = 1, q = 3`. -/
theorem exists_isPlanarSystemSol_witnesses {μ q : ℝ} (hμ : 0 < μ) (hq : q ≠ 1) :
    IsPlanarSystemSol μ 1 q 0 0 ∧
      (planarCriticalPoint μ q ≠ 0 ∧
        IsPlanarSystemSol μ 1 q (fun _ ↦ planarCriticalPoint μ q) (fun _ ↦ 0)) ∧
      IsPlanarSystemSol 0 0 q id (fun _ ↦ 1) ∧
      ¬ IsPlanarSystemSol 2 1 3 (fun _ ↦ 1) (fun _ ↦ 0) := by
  refine ⟨isPlanarSystemSol_zero μ 1 q,
    ⟨(planarCriticalPoint_pos hμ.ne').ne',
      (isPlanarSystemSol_const_iff μ 1 q _ 0).mpr
        ⟨rfl, planarForceQ_pos_one_planarCriticalPoint hμ hq⟩⟩, ?_, ?_⟩
  · exact fun t ↦ ⟨hasDerivAt_id t, by simpa [planarForceQ_apply] using hasDerivAt_const t (1 : ℝ)⟩
  · rw [isPlanarSystemSol_const_iff, planarForceQ_apply, signedPow_one_right]; norm_num

end ODE
