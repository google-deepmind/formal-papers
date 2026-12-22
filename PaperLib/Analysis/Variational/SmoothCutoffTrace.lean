/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Endpoint Cutoffs, Variational Fundamental Lemmas, and Open-Interval Boundary Traces

Reusable smooth test-function infrastructure, fundamental lemmas of the calculus of variations
against `C_c^∞` test functions (in 1D `L¹`, 1D continuous, 1D boundary-term extraction, 2D
rectangular continuous, and 2D spacetime weak boundary-identity forms), and Cauchy endpoint
boundary traces on open intervals `(0, w)` with values in a complete uniform space.

## Main declarations

* `TauCeti.smoothSubintervalBumpCfg`, `TauCeti.smoothSubintervalBump`,
  `TauCeti.smoothSubintervalBump_def`, `TauCeti.contDiff_smoothSubintervalBump`,
  `TauCeti.hasCompactSupport_smoothSubintervalBump`, `TauCeti.smoothSubintervalBump_midpoint`,
  `TauCeti.smoothSubintervalBump_eq_one_of_mem_Icc`,
  `TauCeti.tsupport_smoothSubintervalBump_subset_Ioo`,
  `TauCeti.intervalIntegral_smoothSubintervalBump_pos`:
  smooth `C_c^∞` bump compactly supported inside `(a, b)` with positive integral.
* `TauCeti.smoothEndpointCutoffCfg`, `TauCeti.smoothEndpointCutoff`,
  `TauCeti.smoothEndpointCutoff_def`, `TauCeti.contDiff_smoothEndpointCutoff`,
  `TauCeti.hasCompactSupport_smoothEndpointCutoff`, `TauCeti.smoothEndpointCutoff_zero`,
  `TauCeti.smoothEndpointCutoff_eq_one_of_abs_le`, `TauCeti.smoothEndpointCutoff_eq_zero_of_le_abs`,
  `TauCeti.tsupport_smoothEndpointCutoff_subset_Icc`,
  `TauCeti.intervalIntegral_deriv_smoothEndpointCutoff_eq_neg_one`,
  `TauCeti.setIntegral_Ioo_deriv_smoothEndpointCutoff_eq_neg_one`:
  smooth even `C_c^∞` endpoint cutoff around `0` with derivative integral `-1`.
* `TauCeti.ae_eq_zero_on_Icc_of_setIntegral_mul_smooth_tsupport_eq_zero`,
  `TauCeti.ae_eq_zero_on_Icc_of_intervalIntegral_mul_smooth_tsupport_eq_zero`,
  `TauCeti.ae_eq_zero_on_Icc_of_intervalIntegral_mul_smooth_eq_zero`,
  `TauCeti.eq_zero_on_Icc_of_intervalIntegral_mul_smooth_tsupport_eq_zero`,
  `TauCeti.eq_zero_on_Icc_of_intervalIntegral_mul_smooth_eq_zero`,
  `TauCeti.eq_zero_on_Icc_of_smooth_weak_boundary_identity`,
  `TauCeti.right_boundary_eq_zero_of_smooth_weak_boundary_identity`,
  `TauCeti.left_boundary_eq_zero_of_smooth_weak_boundary_identity`:
  1D `L¹` and continuous smooth fundamental lemmas and boundary-term extraction.
* `TauCeti.continuousOn_intervalIntegral_snd`,
  `TauCeti.eq_zero_on_prod_Icc_of_iterated_intervalIntegral_mul_smooth_tsupport_eq_zero`,
  `TauCeti.eq_zero_on_prod_Icc_of_iterated_intervalIntegral_mul_smooth_boundary_eq_zero`,
  `TauCeti.eq_zero_on_prod_Icc_of_spacetime_weak_boundary_identity`,
  `TauCeti.right_trace_eq_zero_on_Icc_of_spacetime_weak_boundary_identity`,
  `TauCeti.left_trace_eq_zero_on_Icc_of_spacetime_weak_boundary_identity`:
  parametric interval-integral continuity, 2D rectangular fundamental lemmas, and spacetime weak
  boundary-trace extraction.
* `TauCeti.nhdsWithin_Ioo_zero_neBot`, `TauCeti.nhdsWithin_Ioo_right_neBot`,
  `TauCeti.rightBoundaryTrace`, `TauCeti.leftBoundaryTrace`,
  `TauCeti.tendsto_rightBoundaryTrace`, `TauCeti.tendsto_leftBoundaryTrace`,
  `TauCeti.eq_rightBoundaryTrace_of_tendsto`, `TauCeti.eq_leftBoundaryTrace_of_tendsto`:
  Cauchy endpoint boundary traces on open intervals `(0, w)`.
* `TauCeti.exists_smooth_cutoff_and_fundamental_lemma_witness`,
  `TauCeti.exists_ae_zero_not_eq_zero_on_Icc_of_not_continuousOn`,
  `TauCeti.exists_open_interval_trace_witness`,
  `TauCeti.exists_continuousOn_Ioo_no_right_limit`:
  non-vacuity and sharpness witnesses on `ℝ`.

## References

* Alexandre M. Bayen, Alexander Keimer, Nils Müller, *A Proof of Kirchhoff's First Law for
  Hyperbolic Conservation Laws on Networks*, arXiv:2211.13730 (2022) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Interval Topology

namespace TauCeti

/-! ### Smooth 1D subinterval bumps and endpoint cutoffs -/

section SmoothCutoffs

/-- Configuration of a smooth bump centered at `(a + b) / 2` with inner radius `(b - a) / 4` and
outer radius `3 * (b - a) / 8` when `a < b`, and fallback radii `1 < 2` otherwise. -/
def smoothSubintervalBumpCfg (a b : ℝ) : ContDiffBump ((a + b) / 2) :=
  if h : a < b then ⟨(b - a) / 4, 3 * (b - a) / 8, by linarith, by linarith⟩
  else ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Smooth 1D subinterval bump associated with `TauCeti.smoothSubintervalBumpCfg a b`, taking values
in `[0, 1]`, equal to `1` on `[(3a + b) / 4, (a + 3b) / 4]`, and supported in `(a, b)` (`a < b`). -/
def smoothSubintervalBump (a b x : ℝ) : ℝ := smoothSubintervalBumpCfg a b x

/-- Definitional evaluation formula for `TauCeti.smoothSubintervalBump`. -/
theorem smoothSubintervalBump_def (a b x : ℝ) :
    smoothSubintervalBump a b x = smoothSubintervalBumpCfg a b x := (rfl)

@[simp, grind =] theorem smoothSubintervalBumpCfg_rIn_of_lt {a b : ℝ} (hab : a < b) :
    (smoothSubintervalBumpCfg a b).rIn = (b - a) / 4 := by simp [smoothSubintervalBumpCfg, hab]

@[simp, grind =] theorem smoothSubintervalBumpCfg_rOut_of_lt {a b : ℝ} (hab : a < b) :
    (smoothSubintervalBumpCfg a b).rOut = 3 * (b - a) / 8 := by simp [smoothSubintervalBumpCfg, hab]

/-- `TauCeti.smoothSubintervalBump a b` is `C^n` on `ℝ` for every `n : ℕ∞`. -/
theorem contDiff_smoothSubintervalBump (a b : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (smoothSubintervalBump a b) := (smoothSubintervalBumpCfg a b).contDiff

/-- `TauCeti.smoothSubintervalBump a b` has compact support in `ℝ`. -/
theorem hasCompactSupport_smoothSubintervalBump (a b : ℝ) :
    HasCompactSupport (smoothSubintervalBump a b) :=
  (smoothSubintervalBumpCfg a b).hasCompactSupport

/-- `TauCeti.smoothSubintervalBump a b` is everywhere nonnegative. -/
theorem smoothSubintervalBump_nonneg (a b x : ℝ) : 0 ≤ smoothSubintervalBump a b x :=
  (smoothSubintervalBumpCfg a b).nonneg

/-- `TauCeti.smoothSubintervalBump a b` is everywhere bounded above by `1`. -/
theorem smoothSubintervalBump_le_one (a b x : ℝ) : smoothSubintervalBump a b x ≤ 1 :=
  (smoothSubintervalBumpCfg a b).le_one

/-- `TauCeti.smoothSubintervalBump a b` equals `1` at the midpoint `(a + b) / 2`. -/
@[simp, grind =] theorem smoothSubintervalBump_midpoint (a b : ℝ) :
    smoothSubintervalBump a b ((a + b) / 2) = 1 :=
  (smoothSubintervalBumpCfg a b).one_of_mem_closedBall
    (mem_closedBall_self (smoothSubintervalBumpCfg a b).rIn_pos.le)

/-- For `a < b`, `TauCeti.smoothSubintervalBump a b` equals `1` on
`[(3 * a + b) / 4, (a + 3 * b) / 4]`. -/
theorem smoothSubintervalBump_eq_one_of_mem_Icc {a b x : ℝ} (hab : a < b)
    (hx : x ∈ Icc ((3 * a + b) / 4) ((a + 3 * b) / 4)) : smoothSubintervalBump a b x = 1 := by
  apply (smoothSubintervalBumpCfg a b).one_of_mem_closedBall
  rw [mem_closedBall, Real.dist_eq, smoothSubintervalBumpCfg_rIn_of_lt hab, abs_le]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- For `a < b`, `tsupport (smoothSubintervalBump a b)` is contained in `Ioo a b`. -/
theorem tsupport_smoothSubintervalBump_subset_Ioo {a b : ℝ} (hab : a < b) :
    tsupport (smoothSubintervalBump a b) ⊆ Ioo a b := fun x hx ↦ by
  rw [show smoothSubintervalBump a b = (smoothSubintervalBumpCfg a b : ℝ → ℝ) from rfl,
    (smoothSubintervalBumpCfg a b).tsupport_eq, mem_closedBall, Real.dist_eq,
    smoothSubintervalBumpCfg_rOut_of_lt hab, abs_le] at hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- For `a < b`, `TauCeti.smoothSubintervalBump a b` vanishes outside `Ioo a b`. -/
theorem smoothSubintervalBump_eq_zero_of_notMem_Ioo {a b x : ℝ} (hab : a < b) (hx : x ∉ Ioo a b) :
    smoothSubintervalBump a b x = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm ↦ hx (tsupport_smoothSubintervalBump_subset_Ioo hab hm)

/-- For `a < b`, `TauCeti.smoothSubintervalBump a b` vanishes at the left endpoint `a`. -/
@[simp] theorem smoothSubintervalBump_left {a b : ℝ} (hab : a < b) :
    smoothSubintervalBump a b a = 0 :=
  smoothSubintervalBump_eq_zero_of_notMem_Ioo hab fun h ↦ lt_irrefl a h.1

/-- For `a < b`, `TauCeti.smoothSubintervalBump a b` vanishes at the right endpoint `b`. -/
@[simp] theorem smoothSubintervalBump_right {a b : ℝ} (hab : a < b) :
    smoothSubintervalBump a b b = 0 :=
  smoothSubintervalBump_eq_zero_of_notMem_Ioo hab fun h ↦ lt_irrefl b h.2

/-- For `a < b`, `∫ x in a..b, smoothSubintervalBump a b x` is strictly positive. -/
theorem intervalIntegral_smoothSubintervalBump_pos {a b : ℝ} (hab : a < b) :
    0 < ∫ x in a..b, smoothSubintervalBump a b x :=
  intervalIntegral.integral_pos hab
    (contDiff_smoothSubintervalBump a b (n := 0)).continuous.continuousOn
    (fun x _ ↦ smoothSubintervalBump_nonneg a b x)
    ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, by simp⟩

/-- Configuration of a smooth even endpoint cutoff centered at `0` with radii
`ε / (2 * γ) < ε / γ` when `0 < ε / γ`, and fallback radii `1 < 2` otherwise. -/
def smoothEndpointCutoffCfg (ε γ : ℝ) : ContDiffBump (0 : ℝ) :=
  if h : 0 < ε / γ then
    ⟨ε / (2 * γ), ε / γ, by rw [mul_comm 2 γ, ← div_div]; linarith,
      by rw [mul_comm 2 γ, ← div_div]; linarith⟩
  else ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Smooth even endpoint cutoff around `0` associated with `TauCeti.smoothEndpointCutoffCfg ε γ`. -/
def smoothEndpointCutoff (ε γ x : ℝ) : ℝ := smoothEndpointCutoffCfg ε γ x

/-- Definitional evaluation formula for `TauCeti.smoothEndpointCutoff`. -/
theorem smoothEndpointCutoff_def (ε γ x : ℝ) :
    smoothEndpointCutoff ε γ x = smoothEndpointCutoffCfg ε γ x := (rfl)

@[simp, grind =] theorem smoothEndpointCutoffCfg_rIn_of_pos {ε γ : ℝ} (h : 0 < ε / γ) :
    (smoothEndpointCutoffCfg ε γ).rIn = ε / (2 * γ) := by simp [smoothEndpointCutoffCfg, h]

@[simp, grind =] theorem smoothEndpointCutoffCfg_rOut_of_pos {ε γ : ℝ} (h : 0 < ε / γ) :
    (smoothEndpointCutoffCfg ε γ).rOut = ε / γ := by simp [smoothEndpointCutoffCfg, h]

/-- `TauCeti.smoothEndpointCutoff ε γ` is `C^n` on `ℝ` for every `n : ℕ∞`. -/
theorem contDiff_smoothEndpointCutoff (ε γ : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (smoothEndpointCutoff ε γ) := (smoothEndpointCutoffCfg ε γ).contDiff

/-- `TauCeti.smoothEndpointCutoff ε γ` has compact support in `ℝ`. -/
theorem hasCompactSupport_smoothEndpointCutoff (ε γ : ℝ) :
    HasCompactSupport (smoothEndpointCutoff ε γ) := (smoothEndpointCutoffCfg ε γ).hasCompactSupport

/-- `TauCeti.smoothEndpointCutoff ε γ` is everywhere nonnegative. -/
theorem smoothEndpointCutoff_nonneg (ε γ x : ℝ) : 0 ≤ smoothEndpointCutoff ε γ x :=
  (smoothEndpointCutoffCfg ε γ).nonneg

/-- `TauCeti.smoothEndpointCutoff ε γ` is everywhere bounded above by `1`. -/
theorem smoothEndpointCutoff_le_one (ε γ x : ℝ) : smoothEndpointCutoff ε γ x ≤ 1 :=
  (smoothEndpointCutoffCfg ε γ).le_one

/-- `TauCeti.smoothEndpointCutoff ε γ` equals `1` at `0`. -/
@[simp, grind =] theorem smoothEndpointCutoff_zero (ε γ : ℝ) : smoothEndpointCutoff ε γ 0 = 1 :=
  (smoothEndpointCutoffCfg ε γ).one_of_mem_closedBall
    (mem_closedBall_self (smoothEndpointCutoffCfg ε γ).rIn_pos.le)

/-- `TauCeti.smoothEndpointCutoff ε γ` is even. -/
@[simp, grind =] theorem smoothEndpointCutoff_neg (ε γ x : ℝ) :
    smoothEndpointCutoff ε γ (-x) = smoothEndpointCutoff ε γ x :=
  (smoothEndpointCutoffCfg ε γ).neg x

/-- When `0 < ε / γ`, `TauCeti.smoothEndpointCutoff ε γ` equals `1` whenever `|x| ≤ ε / (2 * γ)`. -/
theorem smoothEndpointCutoff_eq_one_of_abs_le {ε γ x : ℝ} (h : 0 < ε / γ)
    (hx : |x| ≤ ε / (2 * γ)) : smoothEndpointCutoff ε γ x = 1 := by
  apply (smoothEndpointCutoffCfg ε γ).one_of_mem_closedBall
  simpa [mem_closedBall, Real.dist_eq, smoothEndpointCutoffCfg_rIn_of_pos h] using hx

/-- When `0 < ε / γ`, `TauCeti.smoothEndpointCutoff ε γ` vanishes whenever `ε / γ ≤ |x|`. -/
theorem smoothEndpointCutoff_eq_zero_of_le_abs {ε γ x : ℝ} (h : 0 < ε / γ) (hx : ε / γ ≤ |x|) :
    smoothEndpointCutoff ε γ x = 0 := by
  apply (smoothEndpointCutoffCfg ε γ).zero_of_le_dist
  simpa [Real.dist_eq, smoothEndpointCutoffCfg_rOut_of_pos h] using hx

/-- When `0 < ε / γ`, `tsupport (smoothEndpointCutoff ε γ) ⊆ Icc (-(ε / γ)) (ε / γ)`. -/
theorem tsupport_smoothEndpointCutoff_subset_Icc {ε γ : ℝ} (h : 0 < ε / γ) :
    tsupport (smoothEndpointCutoff ε γ) ⊆ Icc (-(ε / γ)) (ε / γ) := fun x hx ↦ by
  rw [show smoothEndpointCutoff ε γ = (smoothEndpointCutoffCfg ε γ : ℝ → ℝ) from rfl,
    (smoothEndpointCutoffCfg ε γ).tsupport_eq, mem_closedBall, Real.dist_eq, sub_zero,
    smoothEndpointCutoffCfg_rOut_of_pos h, abs_le] at hx
  exact hx

/-- When `0 < ε / γ < R`, `tsupport (smoothEndpointCutoff ε γ) ⊆ Ioo (-R) R`. -/
theorem tsupport_smoothEndpointCutoff_subset_Ioo_of_lt {ε γ R : ℝ} (h : 0 < ε / γ)
    (hR : ε / γ < R) : tsupport (smoothEndpointCutoff ε γ) ⊆ Ioo (-R) R :=
  (tsupport_smoothEndpointCutoff_subset_Icc h).trans fun _ hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- When `0 < ε / γ ≤ w`, `∫ x in 0..w, deriv (smoothEndpointCutoff ε γ) x = -1`. -/
theorem intervalIntegral_deriv_smoothEndpointCutoff_eq_neg_one {ε γ w : ℝ} (h : 0 < ε / γ)
    (hw : ε / γ ≤ w) : ∫ x in (0 : ℝ)..w, deriv (smoothEndpointCutoff ε γ) x = -1 := by
  have hcd : ContDiff ℝ 1 (smoothEndpointCutoff ε γ) := contDiff_smoothEndpointCutoff ε γ (n := 1)
  rw [intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hcd.differentiable one_ne_zero x)
      ((hcd.continuous_deriv le_rfl).intervalIntegrable 0 w),
    smoothEndpointCutoff_zero,
    smoothEndpointCutoff_eq_zero_of_le_abs h (by rw [abs_of_pos (h.trans_le hw)]; exact hw),
    zero_sub]

/-- When `0 < ε / γ ≤ w`, `∫ x in Ioo 0 w, deriv (smoothEndpointCutoff ε γ) x = -1`. -/
theorem setIntegral_Ioo_deriv_smoothEndpointCutoff_eq_neg_one {ε γ w : ℝ} (h : 0 < ε / γ)
    (hw : ε / γ ≤ w) : ∫ x in Ioo (0 : ℝ) w, deriv (smoothEndpointCutoff ε γ) x = -1 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (h.trans_le hw).le,
    intervalIntegral_deriv_smoothEndpointCutoff_eq_neg_one h hw]

end SmoothCutoffs

/-! ### Smooth fundamental lemmas of the calculus of variations -/

section SmoothFundamentalLemma1D

private theorem smooth_translated_endpoint_cutoff {a b : ℝ} (hab : a < b) :
    ContDiff ℝ ∞ (fun t ↦ smoothEndpointCutoff (b - a) 2 (t - b)) ∧
      HasCompactSupport (fun t ↦ smoothEndpointCutoff (b - a) 2 (t - b)) ∧
      smoothEndpointCutoff (b - a) 2 (b - b) = 1 ∧
      smoothEndpointCutoff (b - a) 2 (a - b) = 0 := by
  refine ⟨(contDiff_smoothEndpointCutoff (b - a) 2).comp (contDiff_id.sub contDiff_const),
    (hasCompactSupport_smoothEndpointCutoff (b - a) 2).comp_homeomorph (Homeomorph.subRight b),
    by simp, smoothEndpointCutoff_eq_zero_of_le_abs (by linarith) ?_⟩
  rw [abs_of_neg (by linarith)]; linarith

private theorem smooth_translated_left_cutoff {a b : ℝ} (hab : a < b) :
    ContDiff ℝ ∞ (fun t ↦ smoothEndpointCutoff (b - a) 2 (t - a)) ∧
      HasCompactSupport (fun t ↦ smoothEndpointCutoff (b - a) 2 (t - a)) ∧
      smoothEndpointCutoff (b - a) 2 (a - a) = 1 ∧
      smoothEndpointCutoff (b - a) 2 (b - a) = 0 := by
  refine ⟨(contDiff_smoothEndpointCutoff (b - a) 2).comp (contDiff_id.sub contDiff_const),
    (hasCompactSupport_smoothEndpointCutoff (b - a) 2).comp_homeomorph (Homeomorph.subRight a),
    by simp, smoothEndpointCutoff_eq_zero_of_le_abs (by linarith) ?_⟩
  rw [abs_of_pos (by linarith)]; linarith

/-- **1D `L¹` smooth fundamental lemma (set-integral form).** For any `a, b : ℝ` and `g : ℝ → ℝ`
integrable on `Icc a b`, if `∫ t in Icc a b, g t * φ t = 0` for every `φ ∈ C_c^∞(ℝ)` with
`tsupport φ ⊆ Ioo a b`, then `g t = 0` for Lebesgue-almost every `t ∈ Icc a b`. -/
theorem ae_eq_zero_on_Icc_of_setIntegral_mul_smooth_tsupport_eq_zero {a b : ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Icc a b) volume)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      ∫ t in Icc a b, g t * φ t = 0) :
    ∀ᵐ t ∂volume, t ∈ Icc a b → g t = 0 := by
  have hae_Ioo : ∀ᵐ t ∂volume, t ∈ Ioo a b → g t = 0 :=
    isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hg.mono_set Ioo_subset_Icc_self).locallyIntegrableOn fun φ hφ hsupp htsupp ↦ by
      have hcompl : ∀ t ∉ Icc a b, φ t • g t = 0 := fun t ht ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hmem ↦ ht (Ioo_subset_Icc_self (htsupp hmem)),
          zero_smul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
      simpa [smul_eq_mul, mul_comm] using h φ hφ hsupp htsupp
  filter_upwards [hae_Ioo, (Ioo_ae_eq_Icc (a := a) (b := b) (μ := volume)).mem_iff] with t ht hiff
  exact fun htIcc ↦ ht (hiff.2 htIcc)

/-- **1D `L¹` smooth fundamental lemma (interval-integral form, compact support in `(a, b)`).** For
`a ≤ b` and `g : ℝ → ℝ` interval-integrable on `a..b`, if `∫ t in a..b, g t * φ t = 0` for every
`φ ∈ C_c^∞(ℝ)` with `tsupport φ ⊆ Ioo a b`, then `g t = 0` for Lebesgue-almost every
`t ∈ Icc a b`. -/
theorem ae_eq_zero_on_Icc_of_intervalIntegral_mul_smooth_tsupport_eq_zero {a b : ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      ∫ t in a..b, g t * φ t = 0) :
    ∀ᵐ t ∂volume, t ∈ Icc a b → g t = 0 := by
  have hgIcc : IntegrableOn g (Icc a b) volume := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]; exact hg.1
  refine ae_eq_zero_on_Icc_of_setIntegral_mul_smooth_tsupport_eq_zero hgIcc fun φ hφ hs ht ↦ ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact h φ hφ hs ht

/-- **1D `L¹` smooth fundamental lemma (interval-integral form, all `C_c^∞(ℝ)` tests).** For
`a ≤ b` and `g : ℝ → ℝ` interval-integrable on `a..b`, if `∫ t in a..b, g t * φ t = 0` for every
`φ ∈ C_c^∞(ℝ)`, then `g t = 0` for Lebesgue-almost every `t ∈ Icc a b`. -/
theorem ae_eq_zero_on_Icc_of_intervalIntegral_mul_smooth_eq_zero {a b : ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ t in a..b, g t * φ t = 0) :
    ∀ᵐ t ∂volume, t ∈ Icc a b → g t = 0 :=
  ae_eq_zero_on_Icc_of_intervalIntegral_mul_smooth_tsupport_eq_zero hab hg
    fun φ hφ hsupp _ ↦ h φ hφ hsupp

/-- **1D continuous smooth fundamental lemma (compact support in `(a, b)`).** For `a < b` and
`g : ℝ → ℝ` continuous on `Icc a b`, if `∫ t in a..b, g t * φ t = 0` for every `φ ∈ C_c^∞(ℝ)` with
`tsupport φ ⊆ Ioo a b`, then `g t = 0` for every `t ∈ Icc a b`. -/
theorem eq_zero_on_Icc_of_intervalIntegral_mul_smooth_tsupport_eq_zero {a b : ℝ} {g : ℝ → ℝ}
    (hab : a < b) (hg : ContinuousOn g (Icc a b))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      ∫ t in a..b, g t * φ t = 0) :
    ∀ t ∈ Icc a b, g t = 0 := by
  have hae := ae_eq_zero_on_Icc_of_intervalIntegral_mul_smooth_tsupport_eq_zero hab.le
    (hg.intervalIntegrable_of_Icc hab.le) h
  have hIoo : ∀ t ∈ Ioo a b, g t = 0 := fun t ht ↦ by
    by_contra hne
    have hpos := ((hg.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo
      isOpen_ne).measure_pos volume ⟨t, ht, hne⟩
    exact hpos.ne' (measure_mono_null (s := {s ∈ Ioo a b | g s ≠ 0})
      (t := {s : ℝ | ¬ (s ∈ Icc a b → g s = 0)})
      (fun s hs h' ↦ hs.2 (h' (Ioo_subset_Icc_self hs.1))) (ae_iff.1 hae))
  have hsub : closure (Ioo a b) ⊆ {s ∈ Icc a b | g s = 0} :=
    (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).closure_subset_iff.2
      fun s hs ↦ ⟨Ioo_subset_Icc_self hs, hIoo s hs⟩
  rw [closure_Ioo hab.ne] at hsub
  exact fun t ht ↦ (hsub ht).2

/-- **1D continuous smooth fundamental lemma (all `C_c^∞(ℝ)` tests).** For `a < b` and `g : ℝ → ℝ`
continuous on `Icc a b`, if `∫ t in a..b, g t * φ t = 0` for every `φ ∈ C_c^∞(ℝ)`, then `g t = 0`
for every `t ∈ Icc a b`. -/
theorem eq_zero_on_Icc_of_intervalIntegral_mul_smooth_eq_zero {a b : ℝ} {g : ℝ → ℝ}
    (hab : a < b) (hg : ContinuousOn g (Icc a b))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ t in a..b, g t * φ t = 0) :
    ∀ t ∈ Icc a b, g t = 0 :=
  eq_zero_on_Icc_of_intervalIntegral_mul_smooth_tsupport_eq_zero hab hg
    fun φ hφ hsupp _ ↦ h φ hφ hsupp

/-- **Interior vanishing from a 1D smooth weak boundary identity.** For `a < b`, `g : ℝ → ℝ`
continuous on `Icc a b`, and `B_a, B_b : ℝ`, if
`(∫ t in a..b, g t * τ t) + B_b * τ b - B_a * τ a = 0` for all `τ ∈ C_c^∞(ℝ)`, then `g = 0` on
`Icc a b`. -/
theorem eq_zero_on_Icc_of_smooth_weak_boundary_identity {a b B_a B_b : ℝ} {g : ℝ → ℝ}
    (hab : a < b) (hg : ContinuousOn g (Icc a b))
    (h : ∀ τ : ℝ → ℝ, ContDiff ℝ ∞ τ → HasCompactSupport τ →
      (∫ t in a..b, g t * τ t) + B_b * τ b - B_a * τ a = 0) :
    ∀ t ∈ Icc a b, g t = 0 :=
  eq_zero_on_Icc_of_intervalIntegral_mul_smooth_tsupport_eq_zero hab hg fun φ hφ hsupp htsupp ↦ by
    have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl a (htsupp hm).1
    have hφb : φ b = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl b (htsupp hm).2
    simpa [hφa, hφb] using h φ hφ hsupp

/-- **Right boundary extraction from a 1D smooth weak boundary identity.** Under
`(∫ t in a..b, g t * τ t) + B_b * τ b - B_a * τ a = 0` for all `τ ∈ C_c^∞(ℝ)` with `a < b` and
`g` continuous on `Icc a b`, one has `B_b = 0`. -/
theorem right_boundary_eq_zero_of_smooth_weak_boundary_identity {a b B_a B_b : ℝ} {g : ℝ → ℝ}
    (hab : a < b) (hg : ContinuousOn g (Icc a b))
    (h : ∀ τ : ℝ → ℝ, ContDiff ℝ ∞ τ → HasCompactSupport τ →
      (∫ t in a..b, g t * τ t) + B_b * τ b - B_a * τ a = 0) : B_b = 0 := by
  have hg0 := eq_zero_on_Icc_of_smooth_weak_boundary_identity hab hg h
  obtain ⟨hτ, hsupp, hτb, hτa⟩ := smooth_translated_endpoint_cutoff hab
  have hval := h (fun t ↦ smoothEndpointCutoff (b - a) 2 (t - b)) hτ hsupp
  have hint : (∫ t in a..b, g t * smoothEndpointCutoff (b - a) 2 (t - b)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
      fun t ht ↦ by rw [uIcc_of_le hab.le] at ht; simp [hg0 t ht], intervalIntegral.integral_zero]
  simpa [hint, hτb, hτa] using hval

/-- **Left boundary extraction from a 1D smooth weak boundary identity.** Under
`(∫ t in a..b, g t * τ t) + B_b * τ b - B_a * τ a = 0` for all `τ ∈ C_c^∞(ℝ)` with `a < b` and
`g` continuous on `Icc a b`, one has `B_a = 0`. -/
theorem left_boundary_eq_zero_of_smooth_weak_boundary_identity {a b B_a B_b : ℝ} {g : ℝ → ℝ}
    (hab : a < b) (hg : ContinuousOn g (Icc a b))
    (h : ∀ τ : ℝ → ℝ, ContDiff ℝ ∞ τ → HasCompactSupport τ →
      (∫ t in a..b, g t * τ t) + B_b * τ b - B_a * τ a = 0) : B_a = 0 := by
  have hg0 := eq_zero_on_Icc_of_smooth_weak_boundary_identity hab hg h
  obtain ⟨hτ, hsupp, hτa, hτb⟩ := smooth_translated_left_cutoff hab
  have hval := h (fun t ↦ smoothEndpointCutoff (b - a) 2 (t - a)) hτ hsupp
  have hint : (∫ t in a..b, g t * smoothEndpointCutoff (b - a) 2 (t - a)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
      fun t ht ↦ by rw [uIcc_of_le hab.le] at ht; simp [hg0 t ht], intervalIntegral.integral_zero]
  simpa [hint, hτa, hτb] using hval

end SmoothFundamentalLemma1D

/-! ### 2D rectangular fundamental lemmas and spacetime weak boundary extraction -/

section SmoothFundamentalLemma2D

private theorem hasCompactSupport_mul_prod {τ η : ℝ → ℝ}
    (hτ : HasCompactSupport τ) (hη : HasCompactSupport η) :
    HasCompactSupport (fun p : ℝ × ℝ ↦ τ p.1 * η p.2) :=
  HasCompactSupport.of_support_subset_isCompact (hτ.isCompact.prod hη.isCompact) fun _ hp ↦
    ⟨subset_tsupport τ (left_ne_zero_of_mul hp), subset_tsupport η (right_ne_zero_of_mul hp)⟩

private theorem tsupport_mul_prod_subset {τ η : ℝ → ℝ} :
    tsupport (fun p : ℝ × ℝ ↦ τ p.1 * η p.2) ⊆ tsupport τ ×ˢ tsupport η :=
  closure_minimal (fun _ hp ↦ ⟨subset_tsupport τ (left_ne_zero_of_mul hp),
    subset_tsupport η (right_ne_zero_of_mul hp)⟩) ((isClosed_tsupport τ).prod (isClosed_tsupport η))

/-- **Parametric continuity of a weighted interval integral.** If `c ≤ d`, `h : ℝ × ℝ → ℝ` is
continuous on `Icc a b ×ˢ Icc c d`, and `η : ℝ → ℝ` is continuous on `Icc c d`, then
`t ↦ ∫ x in c..d, h (t, x) * η x` is continuous on `Icc a b`. -/
theorem continuousOn_intervalIntegral_snd {a b c d : ℝ} {h : ℝ × ℝ → ℝ} {η : ℝ → ℝ}
    (hcd : c ≤ d) (hh : ContinuousOn h (Icc a b ×ˢ Icc c d)) (hη : ContinuousOn η (Icc c d)) :
    ContinuousOn (fun t ↦ ∫ x in c..d, h (t, x) * η x) (Icc a b) := by
  have heq : (fun t ↦ ∫ x in c..d, h (t, x) * η x) = fun t ↦ ∫ x in Icc c d, h (t, x) * η x := by
    ext t; rw [intervalIntegral.integral_of_le hcd, integral_Icc_eq_integral_Ioc]
  rw [heq]
  have hprod : ContinuousOn (fun p : ℝ × ℝ ↦ h p * η p.2) (Icc a b ×ˢ Icc c d) :=
    hh.mul (hη.comp continuousOn_snd fun _ hp ↦ hp.2)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hprod.norm
  refine fun t₀ ht₀ ↦ continuousWithinAt_of_dominated (F := fun t x ↦ h (t, x) * η x)
    (bound := fun _ ↦ M) ?_ ?_ (integrableOn_const isCompact_Icc.measure_ne_top) ?_
  · refine eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_
    exact (hprod.comp (continuousOn_const.prodMk continuousOn_id)
      fun x hx ↦ ⟨ht, hx⟩).aestronglyMeasurable measurableSet_Icc
  · refine eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using hM ⟨(t, x), ⟨ht, hx⟩, rfl⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact (hprod.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, hx⟩) t₀ ht₀

/-- **2D rectangular smooth fundamental lemma (compact support in `(a, b) × (c, d)`).** For
`a < b`, `c < d`, and `h : ℝ × ℝ → ℝ` continuous on `Icc a b ×ˢ Icc c d`, if
`∫ t in a..b, ∫ x in c..d, h (t, x) * φ (t, x) = 0` for every `φ ∈ C_c^∞(ℝ × ℝ)` with
`tsupport φ ⊆ Ioo a b ×ˢ Ioo c d`, then `h (t, x) = 0` for all `t ∈ Icc a b` and `x ∈ Icc c d`. -/
theorem eq_zero_on_prod_Icc_of_iterated_intervalIntegral_mul_smooth_tsupport_eq_zero
    {a b c d : ℝ} {h : ℝ × ℝ → ℝ} (hab : a < b) (hcd : c < d)
    (hh : ContinuousOn h (Icc a b ×ˢ Icc c d))
    (hint : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ Ioo c d →
      ∫ t in a..b, ∫ x in c..d, h (t, x) * φ (t, x) = 0) :
    ∀ t ∈ Icc a b, ∀ x ∈ Icc c d, h (t, x) = 0 := by
  have hslice : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo c d →
      ∀ t ∈ Icc a b, ∫ x in c..d, h (t, x) * η x = 0 := fun η hη hη_supp hη_tsupp ↦ by
    refine eq_zero_on_Icc_of_intervalIntegral_mul_smooth_tsupport_eq_zero hab
      (continuousOn_intervalIntegral_snd hcd.le hh hη.continuous.continuousOn)
      fun τ hτ hτ_supp hτ_tsupp ↦ ?_
    let φ : ℝ × ℝ → ℝ := fun p ↦ τ p.1 * η p.2
    have heq : (∫ t in a..b, (∫ x in c..d, h (t, x) * η x) * τ t) =
        ∫ t in a..b, ∫ x in c..d, h (t, x) * φ (t, x) :=
      intervalIntegral.integral_congr fun t _ ↦ by
        rw [← intervalIntegral.integral_mul_const]
        exact intervalIntegral.integral_congr fun x _ ↦ by dsimp [φ]; ring
    rw [heq]
    exact hint φ ((hτ.comp contDiff_fst).mul (hη.comp contDiff_snd))
      (hasCompactSupport_mul_prod hτ_supp hη_supp)
      (tsupport_mul_prod_subset.trans (Set.prod_mono hτ_tsupp hη_tsupp))
  exact fun t ht ↦ eq_zero_on_Icc_of_intervalIntegral_mul_smooth_tsupport_eq_zero hcd
    (hh.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht, hx⟩)
    fun η hη hη_supp hη_tsupp ↦ hslice η hη hη_supp hη_tsupp t ht

/-- **2D rectangular smooth fundamental lemma (boundary-vanishing `C_c^∞(ℝ × ℝ)` tests).** For
`a < b`, `c < d`, and `h : ℝ × ℝ → ℝ` continuous on `Icc a b ×ˢ Icc c d`, if
`∫ t in a..b, ∫ x in c..d, h (t, x) * φ (t, x) = 0` for every `φ ∈ C_c^∞(ℝ × ℝ)` satisfying
`φ (t, c) = 0` and `φ (t, d) = 0` for all `t`, then `h (t, x) = 0` for all `t ∈ Icc a b` and
`x ∈ Icc c d`. -/
theorem eq_zero_on_prod_Icc_of_iterated_intervalIntegral_mul_smooth_boundary_eq_zero
    {a b c d : ℝ} {h : ℝ × ℝ → ℝ} (hab : a < b) (hcd : c < d)
    (hh : ContinuousOn h (Icc a b ×ˢ Icc c d))
    (hint : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∀ t, φ (t, c) = 0) → (∀ t, φ (t, d) = 0) →
      ∫ t in a..b, ∫ x in c..d, h (t, x) * φ (t, x) = 0) :
    ∀ t ∈ Icc a b, ∀ x ∈ Icc c d, h (t, x) = 0 :=
  eq_zero_on_prod_Icc_of_iterated_intervalIntegral_mul_smooth_tsupport_eq_zero hab hcd hh
    fun φ hφ hsupp htsupp ↦ hint φ hφ hsupp
      (fun _ ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ lt_irrefl c (htsupp hmem).2.1)
      (fun _ ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ lt_irrefl d (htsupp hmem).2.2)

private theorem iterated_intervalIntegral_eq_zero_of_eq_zero {T w : ℝ} {h φ : ℝ × ℝ → ℝ}
    (hT : 0 ≤ T) (hw : 0 ≤ w) (hh0 : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 w, h (t, x) = 0) :
    (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..w, h (t, x) * φ (t, x)) = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_,
    intervalIntegral.integral_zero]
  rw [uIcc_of_le hT] at ht
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ ?_,
    intervalIntegral.integral_zero]
  rw [uIcc_of_le hw] at hx; simp [hh0 t ht x hx]

/-- **Interior vanishing from a 2D spacetime weak boundary identity.** For `0 < T`, `0 < w`,
continuous `h : ℝ × ℝ → ℝ` on `Icc 0 T ×ˢ Icc 0 w`, and arbitrary boundary profiles
`B₀, Bw : ℝ → ℝ`, if `(∫ t in 0..T, ∫ x in 0..w, h (t, x) * φ (t, x)) +
∫ t in 0..T, (Bw t * φ (t, w) - B₀ t * φ (t, 0)) = 0` for every `φ ∈ C_c^∞(ℝ × ℝ)`, then
`h (t, x) = 0` for all `t ∈ Icc 0 T` and `x ∈ Icc 0 w`. -/
theorem eq_zero_on_prod_Icc_of_spacetime_weak_boundary_identity
    {T w : ℝ} {h : ℝ × ℝ → ℝ} {B₀ Bw : ℝ → ℝ} (hT : 0 < T) (hw : 0 < w)
    (hh : ContinuousOn h (Icc 0 T ×ˢ Icc 0 w))
    (hid : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..w, h (t, x) * φ (t, x)) +
        ∫ t in (0 : ℝ)..T, (Bw t * φ (t, w) - B₀ t * φ (t, 0)) = 0) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 w, h (t, x) = 0 :=
  eq_zero_on_prod_Icc_of_iterated_intervalIntegral_mul_smooth_boundary_eq_zero hT hw hh
    fun φ hφ hsupp h0 hw0 ↦ by simpa [h0, hw0] using hid φ hφ hsupp

/-- **Right boundary trace extraction from a 2D spacetime weak boundary identity.** Under the
spacetime weak boundary identity on `[0, T] × [0, w]` with `0 < T`, `0 < w`, `h` continuous on
`Icc 0 T ×ˢ Icc 0 w`, and `Bw` continuous on `Icc 0 T` (with no regularity assumed on `B₀`),
`Bw t = 0` for all `t ∈ Icc 0 T`. -/
theorem right_trace_eq_zero_on_Icc_of_spacetime_weak_boundary_identity
    {T w : ℝ} {h : ℝ × ℝ → ℝ} {B₀ Bw : ℝ → ℝ} (hT : 0 < T) (hw : 0 < w)
    (hh : ContinuousOn h (Icc 0 T ×ˢ Icc 0 w)) (hBw : ContinuousOn Bw (Icc 0 T))
    (hid : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..w, h (t, x) * φ (t, x)) +
        ∫ t in (0 : ℝ)..T, (Bw t * φ (t, w) - B₀ t * φ (t, 0)) = 0) :
    ∀ t ∈ Icc 0 T, Bw t = 0 := by
  have hh0 := eq_zero_on_prod_Icc_of_spacetime_weak_boundary_identity hT hw hh hid
  obtain ⟨hη, hη_supp, hηw, hη0⟩ := smooth_translated_endpoint_cutoff hw
  refine eq_zero_on_Icc_of_intervalIntegral_mul_smooth_eq_zero hT hBw fun τ hτ hτ_supp ↦ ?_
  let φ : ℝ × ℝ → ℝ := fun p ↦ τ p.1 * smoothEndpointCutoff (w - 0) 2 (p.2 - w)
  have hval := hid φ ((hτ.comp contDiff_fst).mul (hη.comp contDiff_snd))
    (hasCompactSupport_mul_prod hτ_supp hη_supp)
  rw [iterated_intervalIntegral_eq_zero_of_eq_zero hT.le hw.le hh0, zero_add] at hval
  refine Eq.trans (intervalIntegral.integral_congr fun t _ ↦ ?_) hval
  change Bw t * τ t = Bw t * (τ t * smoothEndpointCutoff (w - 0) 2 (w - w)) -
    B₀ t * (τ t * smoothEndpointCutoff (w - 0) 2 (0 - w))
  rw [hηw, hη0]; ring

/-- **Left boundary trace extraction from a 2D spacetime weak boundary identity.** Under the
spacetime weak boundary identity on `[0, T] × [0, w]` with `0 < T`, `0 < w`, `h` continuous on
`Icc 0 T ×ˢ Icc 0 w`, and `B₀` continuous on `Icc 0 T` (with no regularity assumed on `Bw`),
`B₀ t = 0` for all `t ∈ Icc 0 T`. -/
theorem left_trace_eq_zero_on_Icc_of_spacetime_weak_boundary_identity
    {T w : ℝ} {h : ℝ × ℝ → ℝ} {B₀ Bw : ℝ → ℝ} (hT : 0 < T) (hw : 0 < w)
    (hh : ContinuousOn h (Icc 0 T ×ˢ Icc 0 w)) (hB₀ : ContinuousOn B₀ (Icc 0 T))
    (hid : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..w, h (t, x) * φ (t, x)) +
        ∫ t in (0 : ℝ)..T, (Bw t * φ (t, w) - B₀ t * φ (t, 0)) = 0) :
    ∀ t ∈ Icc 0 T, B₀ t = 0 := by
  have hh0 := eq_zero_on_prod_Icc_of_spacetime_weak_boundary_identity hT hw hh hid
  obtain ⟨hη, hη_supp, hη0, hηw⟩ := smooth_translated_left_cutoff hw
  refine eq_zero_on_Icc_of_intervalIntegral_mul_smooth_eq_zero hT hB₀ fun τ hτ hτ_supp ↦ ?_
  let φ : ℝ × ℝ → ℝ := fun p ↦ τ p.1 * smoothEndpointCutoff (w - 0) 2 (p.2 - 0)
  have hval := hid φ ((hτ.comp contDiff_fst).mul (hη.comp contDiff_snd))
    (hasCompactSupport_mul_prod hτ_supp hη_supp)
  rw [iterated_intervalIntegral_eq_zero_of_eq_zero hT.le hw.le hh0, zero_add] at hval
  refine neg_eq_zero.1 (by
    rw [← intervalIntegral.integral_neg]
    refine Eq.trans (intervalIntegral.integral_congr fun t _ ↦ ?_) hval
    change -(B₀ t * τ t) = Bw t * (τ t * smoothEndpointCutoff (w - 0) 2 (w - 0)) -
      B₀ t * (τ t * smoothEndpointCutoff (w - 0) 2 (0 - 0))
    rw [hη0, hηw]; ring)

end SmoothFundamentalLemma2D

/-! ### Cauchy endpoint boundary traces on open intervals -/

section OpenIntervalBoundaryTrace

/-- For `0 < w`, the one-sided filter `𝓝[Ioo 0 w] 0` is nontrivial (`NeBot`). -/
theorem nhdsWithin_Ioo_zero_neBot {w : ℝ} (hw : 0 < w) : (𝓝[Ioo 0 w] (0 : ℝ)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo hw.ne]; exact left_mem_Icc.2 hw.le)

/-- For `0 < w`, the one-sided filter `𝓝[Ioo 0 w] w` is nontrivial (`NeBot`). -/
theorem nhdsWithin_Ioo_right_neBot {w : ℝ} (hw : 0 < w) : (𝓝[Ioo 0 w] w).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo hw.ne]; exact right_mem_Icc.2 hw.le)

/-- The **right-hand boundary trace** of `F : ℝ → E` at `0` along `Ioo 0 w`, defined as
`limUnder (𝓝[Ioo 0 w] 0) F`. -/
def rightBoundaryTrace {E : Type*} [TopologicalSpace E] (F : ℝ → E) (w : ℝ) : E :=
  let _ : Nonempty E := ⟨F 0⟩; limUnder (𝓝[Ioo 0 w] 0) F

/-- The **left-hand boundary trace** of `F : ℝ → E` at `w` along `Ioo 0 w`, defined as
`limUnder (𝓝[Ioo 0 w] w) F`. -/
def leftBoundaryTrace {E : Type*} [TopologicalSpace E] (F : ℝ → E) (w : ℝ) : E :=
  let _ : Nonempty E := ⟨F 0⟩; limUnder (𝓝[Ioo 0 w] w) F

/-- Definitional filter-limit formula for `TauCeti.rightBoundaryTrace`. -/
theorem rightBoundaryTrace_def {E : Type*} [TopologicalSpace E] [Nonempty E] (F : ℝ → E)
    (w : ℝ) : rightBoundaryTrace F w = limUnder (𝓝[Ioo 0 w] 0) F := by rfl

/-- Definitional filter-limit formula for `TauCeti.leftBoundaryTrace`. -/
theorem leftBoundaryTrace_def {E : Type*} [TopologicalSpace E] [Nonempty E] (F : ℝ → E)
    (w : ℝ) : leftBoundaryTrace F w = limUnder (𝓝[Ioo 0 w] w) F := by rfl

/-- `TauCeti.rightBoundaryTrace` depends only on the values of `F` on `Ioo 0 w`. -/
theorem rightBoundaryTrace_congr_on_Ioo {E : Type*} [TopologicalSpace E] {F G : ℝ → E} {w : ℝ}
    (hFG : EqOn F G (Ioo 0 w)) : rightBoundaryTrace F w = rightBoundaryTrace G w := by
  have _ : Nonempty E := ⟨F 0⟩
  simp only [rightBoundaryTrace_def, limUnder,
    Filter.map_congr (eventually_of_mem self_mem_nhdsWithin hFG)]

/-- `TauCeti.leftBoundaryTrace` depends only on the values of `F` on `Ioo 0 w`. -/
theorem leftBoundaryTrace_congr_on_Ioo {E : Type*} [TopologicalSpace E] {F G : ℝ → E} {w : ℝ}
    (hFG : EqOn F G (Ioo 0 w)) : leftBoundaryTrace F w = leftBoundaryTrace G w := by
  have _ : Nonempty E := ⟨F 0⟩
  simp only [leftBoundaryTrace_def, limUnder,
    Filter.map_congr (eventually_of_mem self_mem_nhdsWithin hFG)]

/-- **Existence of the right-hand trace at `0` for uniformly continuous maps.** If `0 < w` and
`F : ℝ → E` is uniformly continuous on `Ioo 0 w` into a complete uniform space `E`, then `F`
converges to `rightBoundaryTrace F w` along `𝓝[Ioo 0 w] 0`. -/
theorem tendsto_rightBoundaryTrace {E : Type*} [UniformSpace E] [CompleteSpace E] {F : ℝ → E}
    {w : ℝ} (hw : 0 < w) (hF : UniformContinuousOn F (Ioo 0 w)) :
    Tendsto F (𝓝[Ioo 0 w] 0) (𝓝 (rightBoundaryTrace F w)) :=
  ((cauchy_nhds.mono' (nhdsWithin_Ioo_zero_neBot hw) nhdsWithin_le_nhds).map_of_le hF
    (le_principal_iff.2 self_mem_nhdsWithin)).le_nhds_lim

/-- **Existence of the left-hand trace at `w` for uniformly continuous maps.** If `0 < w` and
`F : ℝ → E` is uniformly continuous on `Ioo 0 w` into a complete uniform space `E`, then `F`
converges to `leftBoundaryTrace F w` along `𝓝[Ioo 0 w] w`. -/
theorem tendsto_leftBoundaryTrace {E : Type*} [UniformSpace E] [CompleteSpace E] {F : ℝ → E}
    {w : ℝ} (hw : 0 < w) (hF : UniformContinuousOn F (Ioo 0 w)) :
    Tendsto F (𝓝[Ioo 0 w] w) (𝓝 (leftBoundaryTrace F w)) :=
  ((cauchy_nhds.mono' (nhdsWithin_Ioo_right_neBot hw) nhdsWithin_le_nhds).map_of_le hF
    (le_principal_iff.2 self_mem_nhdsWithin)).le_nhds_lim

/-- **Uniqueness of the right-hand trace at `0` in a Hausdorff space.** If `0 < w` and `F` tends
to `L` along `𝓝[Ioo 0 w] 0` in a `T2Space E`, then `L = rightBoundaryTrace F w`. -/
theorem eq_rightBoundaryTrace_of_tendsto {E : Type*} [TopologicalSpace E] [T2Space E]
    {F : ℝ → E} {w : ℝ} {L : E} (hw : 0 < w) (hL : Tendsto F (𝓝[Ioo 0 w] 0) (𝓝 L)) :
    L = rightBoundaryTrace F w := by
  have _ : Nonempty E := ⟨L⟩
  have _ : (𝓝[Ioo 0 w] (0 : ℝ)).NeBot := nhdsWithin_Ioo_zero_neBot hw
  exact hL.limUnder_eq.symm

/-- **Uniqueness of the left-hand trace at `w` in a Hausdorff space.** If `0 < w` and `F` tends
to `L` along `𝓝[Ioo 0 w] w` in a `T2Space E`, then `L = leftBoundaryTrace F w`. -/
theorem eq_leftBoundaryTrace_of_tendsto {E : Type*} [TopologicalSpace E] [T2Space E]
    {F : ℝ → E} {w : ℝ} {L : E} (hw : 0 < w) (hL : Tendsto F (𝓝[Ioo 0 w] w) (𝓝 L)) :
    L = leftBoundaryTrace F w := by
  have _ : Nonempty E := ⟨L⟩
  have _ : (𝓝[Ioo 0 w] w).NeBot := nhdsWithin_Ioo_right_neBot hw
  exact hL.limUnder_eq.symm

@[simp] theorem rightBoundaryTrace_const {E : Type*} [TopologicalSpace E] [T2Space E] {w : ℝ}
    (hw : 0 < w) (c : E) : rightBoundaryTrace (fun _ ↦ c) w = c :=
  (eq_rightBoundaryTrace_of_tendsto hw tendsto_const_nhds).symm

@[simp] theorem leftBoundaryTrace_const {E : Type*} [TopologicalSpace E] [T2Space E] {w : ℝ}
    (hw : 0 < w) (c : E) : leftBoundaryTrace (fun _ ↦ c) w = c :=
  (eq_leftBoundaryTrace_of_tendsto hw tendsto_const_nhds).symm

/-- For `F` continuous on `Icc 0 w` (`0 < w`) into a `T2Space`, `rightBoundaryTrace F w = F 0`. -/
theorem rightBoundaryTrace_eq_of_continuousOn {E : Type*} [TopologicalSpace E] [T2Space E]
    {F : ℝ → E} {w : ℝ} (hw : 0 < w) (hF : ContinuousOn F (Icc 0 w)) :
    rightBoundaryTrace F w = F 0 :=
  (eq_rightBoundaryTrace_of_tendsto hw
    ((hF 0 (left_mem_Icc.2 hw.le)).mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self))).symm

/-- For `F` continuous on `Icc 0 w` (`0 < w`) into a `T2Space`, `leftBoundaryTrace F w = F w`. -/
theorem leftBoundaryTrace_eq_of_continuousOn {E : Type*} [TopologicalSpace E] [T2Space E]
    {F : ℝ → E} {w : ℝ} (hw : 0 < w) (hF : ContinuousOn F (Icc 0 w)) :
    leftBoundaryTrace F w = F w :=
  (eq_leftBoundaryTrace_of_tendsto hw
    ((hF w (right_mem_Icc.2 hw.le)).mono_left (nhdsWithin_mono w Ioo_subset_Icc_self))).symm

end OpenIntervalBoundaryTrace

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Non-vacuity witness for smooth cutoffs on `ℝ`.** Exhibits `ψ, χ ∈ C_c^∞(ℝ)` on `[0, 1]`
with `tsupport ψ ⊆ Ioo 0 1`, `ψ (1 / 2) = 1`, `ψ 0 = ψ 1 = 0`, `0 < ∫ x in 0..1, ψ x`, `χ 0 = 1`,
`χ 1 = 0`, and `∫ x in 0..1, deriv χ x = -1`. -/
theorem exists_smooth_cutoff_and_fundamental_lemma_witness :
    ∃ ψ χ : ℝ → ℝ,
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo (0 : ℝ) 1 ∧
      ψ (1 / 2) = 1 ∧ ψ 0 = 0 ∧ ψ 1 = 0 ∧ 0 < ∫ x in (0 : ℝ)..1, ψ x ∧
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ χ 0 = 1 ∧ χ 1 = 0 ∧
      ∫ x in (0 : ℝ)..1, deriv χ x = -1 :=
  ⟨smoothSubintervalBump 0 1, smoothEndpointCutoff 1 2,
    contDiff_smoothSubintervalBump 0 1, hasCompactSupport_smoothSubintervalBump 0 1,
    tsupport_smoothSubintervalBump_subset_Ioo zero_lt_one,
    by simpa using smoothSubintervalBump_midpoint 0 1,
    smoothSubintervalBump_left zero_lt_one, smoothSubintervalBump_right zero_lt_one,
    intervalIntegral_smoothSubintervalBump_pos zero_lt_one,
    contDiff_smoothEndpointCutoff 1 2, hasCompactSupport_smoothEndpointCutoff 1 2,
    smoothEndpointCutoff_zero 1 2,
    smoothEndpointCutoff_eq_zero_of_le_abs (by norm_num) (by norm_num),
    intervalIntegral_deriv_smoothEndpointCutoff_eq_neg_one (by norm_num) (by norm_num)⟩

/-- **Sharpness witness (`ContinuousOn` guard in the 1D fundamental lemma).** Exhibits an
integrable `g : ℝ → ℝ` on `Icc 0 1` orthogonal to every `φ ∈ C_c^∞(ℝ)` on `0..1` that nonetheless
fails to vanish everywhere on `Icc 0 1`. -/
theorem exists_ae_zero_not_eq_zero_on_Icc_of_not_continuousOn :
    ∃ g : ℝ → ℝ,
      IntegrableOn g (Icc (0 : ℝ) 1) volume ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ t in (0 : ℝ)..1, g t * φ t = 0) ∧
      ∃ t ∈ Icc (0 : ℝ) 1, g t ≠ 0 := by
  let g : ℝ → ℝ := Set.indicator {(1 / 2 : ℝ)} (fun _ ↦ (1 : ℝ))
  have hge0 : g =ᵐ[volume] (0 : ℝ → ℝ) := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 / 2 : ℝ))] with t ht
    exact indicator_of_notMem ht _
  refine ⟨g, (integrableOn_zero (s := Icc (0 : ℝ) 1) (μ := volume)).congr_fun_ae
      (ae_restrict_of_ae hge0.symm),
    fun φ _ _ ↦ ?_, 1 / 2, ⟨by norm_num, by norm_num⟩, by simp [g]⟩
  rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ))]
  · exact intervalIntegral.integral_zero
  · filter_upwards [hge0] with t ht _ using by simp [ht]

/-- **Non-vacuity witness for open-interval boundary traces on `ℝ`.** Exhibits `F : ℝ → ℝ`
uniformly continuous on `Ioo 0 1` converging along `𝓝[Ioo 0 1] 0` and `𝓝[Ioo 0 1] 1` to distinct
endpoint traces `rightBoundaryTrace F 1 = 1` and `leftBoundaryTrace F 1 = 3`. -/
theorem exists_open_interval_trace_witness :
    ∃ F : ℝ → ℝ,
      UniformContinuousOn F (Ioo (0 : ℝ) 1) ∧
      Tendsto F (𝓝[Ioo 0 1] 0) (𝓝 (rightBoundaryTrace F 1)) ∧
      Tendsto F (𝓝[Ioo 0 1] 1) (𝓝 (leftBoundaryTrace F 1)) ∧
      rightBoundaryTrace F 1 = 1 ∧ leftBoundaryTrace F 1 = 3 := by
  let F : ℝ → ℝ := fun x ↦ 2 * x + 1
  have huc : UniformContinuousOn F (Ioo (0 : ℝ) 1) :=
    ((uniformContinuous_const_smul (2 : ℝ)).add uniformContinuous_const).uniformContinuousOn
  have hcont : ContinuousOn F (Icc (0 : ℝ) 1) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn
  refine ⟨F, huc, tendsto_rightBoundaryTrace zero_lt_one huc,
    tendsto_leftBoundaryTrace zero_lt_one huc, ?_, ?_⟩
  · rw [rightBoundaryTrace_eq_of_continuousOn zero_lt_one hcont]; norm_num [F]
  · rw [leftBoundaryTrace_eq_of_continuousOn zero_lt_one hcont]; norm_num [F]

/-- **Sharpness witness (`UniformContinuousOn` guard for open-interval boundary traces).**
Exhibits `F : ℝ → ℝ` continuous on `Ioo 0 1` admitting no finite limit along `𝓝[Ioo 0 1] 0`. -/
theorem exists_continuousOn_Ioo_no_right_limit :
    ∃ F : ℝ → ℝ, ContinuousOn F (Ioo (0 : ℝ) 1) ∧ ¬ ∃ L : ℝ, Tendsto F (𝓝[Ioo 0 1] 0) (𝓝 L) := by
  refine ⟨fun x ↦ x⁻¹, continuousOn_inv₀.mono fun x hx ↦ hx.1.ne', ?_⟩
  rintro ⟨L, hL⟩
  have _ : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := nhdsWithin_Ioo_zero_neBot zero_lt_one
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[Ioo 0 1] 0) (𝓝 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hone : Tendsto (fun x : ℝ ↦ x * x⁻¹) (𝓝[Ioo 0 1] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' <|
      eventually_of_mem self_mem_nhdsWithin fun x hx ↦ (mul_inv_cancel₀ hx.1.ne').symm
  exact zero_ne_one (α := ℝ) (by simpa using tendsto_nhds_unique (hid.mul hL) hone)

end Witnesses

end TauCeti
