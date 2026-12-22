/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Hyperbolic-Tangent Smooth Transition and Symmetric Plateau Cutoffs

This module connects Mathlib's smooth transition function `Real.smoothTransition` to the
hyperbolic tangent formula and builds a symmetric smooth plateau cutoff `Real.smoothPlateauCutoff`
with complete regularity, support, monotonicity, derivative-bound, and `L^p` integrability APIs.

## Mathematical summary

1. **Hyperbolic-tangent identification of `Real.smoothTransition`**:
   For `t ∈ (0, 1)`, `expNegInvGlue t = exp (-1 / t)` and
   `expNegInvGlue (1 - t) = exp (-1 / (1 - t))`, yielding the global reflection symmetry
   `smoothTransition (1 - t) = 1 - smoothTransition t`, the midpoint value
   `smoothTransition (1 / 2) = 1 / 2`, and the hyperbolic-tangent identity
   `smoothTransition t = (1 + tanh ((2 * t - 1) / (2 * t * (1 - t)))) / 2`.
   Under the affine rescaling `t = (x + 1) / 2` for `x ∈ (-1, 1)`, this becomes
   `smoothTransition ((x + 1) / 2) = (1 + tanh (2 * x / (1 - x ^ 2))) / 2`.
   Differentiation on `(0, 1)` gives
   `deriv smoothTransition t = (1 / t ^ 2 + 1 / (1 - t) ^ 2) * smoothTransition t *
   (1 - smoothTransition t) = (1 / t ^ 2 + 1 / (1 - t) ^ 2) / (4 * cosh y ^ 2) > 0`,
   proving `StrictMonoOn smoothTransition (Set.Icc 0 1)`.
   By contrast, truncating `(1 + tanh (2 * x / (1 - x ^ 2))) / 2` by zero outside `(-1, 1)` fails
   to be continuous at `x = 1` (left limit `1`, value `0`).

2. **Symmetric smooth plateau cutoff `Real.smoothPlateauCutoff`**:
   Defined for `R, δ, v : ℝ` by
   `smoothPlateauCutoff R δ v := smoothTransition ((R + δ - v) / δ) *
   smoothTransition ((R + δ + v) / δ)`.
   It is even in `v`, takes values in `[0, 1]`, is `C^∞` (`ContDiff ℝ n` for every `n : ℕ∞`), and
   for `0 < δ` satisfies `= 1 ↔ |v| ≤ R`, `= 0 ↔ R + δ ≤ |v|`, and `> 0 ↔ |v| < R + δ`, with
   exact hyperbolic-tangent formulas on the right ramp `(R, R + δ)` and left ramp
   `(-(R + δ), -R)` when `0 ≤ R`. Its support is `(-(R + δ), R + δ)`, its topological support
   is `[-(R + δ), R + δ]` whenever `0 < R + δ` (in particular `0 ≤ R`), all iterated derivatives
   are compactly supported and uniformly bounded, and multiplying by any continuous function yields
   a compactly supported `Integrable` and `MemLp` function for every `p : ℝ≥0∞` and any
   compact-finite measure.

## Main declarations

* `Real.smoothTransition_symm`, `Real.smoothTransition_add_symm`, `Real.smoothTransition_half`,
  `Real.smoothTransition_eq_exp_div`, `Real.smoothTransition_eq_half_one_add_tanh`,
  `Real.smoothTransition_midpoint_symm`, `Real.smoothTransition_midpoint_eq_half_one_add_tanh`,
  `Real.contDiff_smoothTransition_midpoint`.
* `Real.hasDerivAt_smoothTransition_Ioo`, `Real.deriv_smoothTransition_Ioo`,
  `Real.deriv_smoothTransition_eq_cosh_sq_Ioo`, `Real.deriv_smoothTransition_pos_of_mem_Ioo`,
  `Real.deriv_smoothTransition_eq_zero_of_nonpos`,
  `Real.deriv_smoothTransition_eq_zero_of_one_le`, `Real.deriv_smoothTransition_nonneg`,
  `Real.deriv_smoothTransition_symm`, `Real.deriv_smoothTransition_half`,
  `Real.strictMonoOn_smoothTransition_Icc`.
* `Real.tendsto_half_one_add_tanh_nhdsLT_one`, `Real.tendsto_half_one_add_tanh_nhdsGT_neg_one`,
  `Real.not_continuousAt_tanhIndicator_one`.
* `Real.smoothPlateauCutoff`, `Real.smoothPlateauCutoff_def`, `Real.smoothPlateauCutoff_neg`,
  `Real.smoothPlateauCutoff_zero_width`, `Real.smoothPlateauCutoff_nonneg`,
  `Real.smoothPlateauCutoff_le_one`, `Real.smoothPlateauCutoff_mem_Icc`,
  `Real.smoothPlateauCutoff_eq_right`, `Real.smoothPlateauCutoff_eq_left`,
  `Real.smoothPlateauCutoff_eq_one_sub_smoothTransition_right`,
  `Real.smoothPlateauCutoff_eq_one_sub_smoothTransition_left`,
  `Real.smoothPlateauCutoff_eq_one_iff`, `Real.smoothPlateauCutoff_eq_one_of_abs_le`,
  `Real.smoothPlateauCutoff_eq_zero_iff`, `Real.smoothPlateauCutoff_eq_zero_of_le_abs`,
  `Real.smoothPlateauCutoff_pos_iff`, `Real.smoothPlateauCutoff_zero`,
  `Real.smoothPlateauCutoff_midpoint_right`, `Real.smoothPlateauCutoff_midpoint_left`,
  `Real.smoothPlateauCutoff_eq_one_sub_tanh_right`,
  `Real.smoothPlateauCutoff_eq_one_sub_tanh_left`.
* `Real.contDiff_smoothPlateauCutoff`, `Real.continuous_smoothPlateauCutoff`,
  `Real.support_smoothPlateauCutoff`, `Real.tsupport_smoothPlateauCutoff_subset`,
  `Real.tsupport_smoothPlateauCutoff_eq_of_pos`, `Real.tsupport_smoothPlateauCutoff_eq`,
  `Real.hasCompactSupport_smoothPlateauCutoff`.
* `Real.antitoneOn_smoothPlateauCutoff_Ici_neg`, `Real.antitoneOn_smoothPlateauCutoff_Ici`,
  `Real.monotoneOn_smoothPlateauCutoff_Iic`, `Real.strictAntiOn_smoothPlateauCutoff_Icc`,
  `Real.strictMonoOn_smoothPlateauCutoff_Icc`.
* `Real.tsupport_iteratedDeriv_smoothPlateauCutoff_subset`,
  `Real.hasCompactSupport_iteratedDeriv_smoothPlateauCutoff`,
  `Real.exists_bound_iteratedDeriv_smoothPlateauCutoff`,
  `Real.exists_bound_iteratedDeriv_smoothPlateauCutoff_upto`.
* `Real.integrable_smoothPlateauCutoff`, `Real.memLp_smoothPlateauCutoff`,
  `Real.hasCompactSupport_mul_smoothPlateauCutoff`,
  `Real.hasCompactSupport_smul_smoothPlateauCutoff`,
  `Real.integrable_mul_smoothPlateauCutoff`, `Real.memLp_mul_smoothPlateauCutoff`,
  `Real.integrable_smul_smoothPlateauCutoff`, `Real.memLp_smul_smoothPlateauCutoff`.
* `Real.smoothPlateauCutoff_five_half_zero`, `Real.smoothPlateauCutoff_five_half_midpoint`,
  `Real.smoothPlateauCutoff_five_half_six`, `Real.smoothPlateauCutoff_neg_width_witness`,
  `Real.tsupport_smoothPlateauCutoff_neg_radius_witness`,
  `Real.smoothPlateauCutoff_neg_radius_tanh_witness`.

## References

* Ambre Chabert, *Weakly turbulent solution to Schrödinger equation on the two-dimensional torus
  with real potential decaying at infinity*, arXiv:2305.15939 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal ContDiff

namespace Real

/-! ### 1. Hyperbolic-Tangent Identification of `Real.smoothTransition` -/

section SmoothTransitionTanh

/-- Global reflection symmetry of `Real.smoothTransition` about `1 / 2`:
`smoothTransition (1 - t) = 1 - smoothTransition t` for every `t : ℝ`. -/
theorem smoothTransition_symm (t : ℝ) :
    smoothTransition (1 - t) = 1 - smoothTransition t := by
  have hden : expNegInvGlue t + expNegInvGlue (1 - t) ≠ 0 := (smoothTransition.pos_denom t).ne'
  simp only [smoothTransition, sub_sub_cancel]
  rw [add_comm (expNegInvGlue (1 - t)) (expNegInvGlue t)]
  field_simp [hden]
  ring

/-- Partition-of-unity identity: `smoothTransition t + smoothTransition (1 - t) = 1`. -/
theorem smoothTransition_add_symm (t : ℝ) :
    smoothTransition t + smoothTransition (1 - t) = 1 := by
  rw [smoothTransition_symm]
  ring

/-- Midpoint evaluation: `smoothTransition (1 / 2) = 1 / 2`. -/
theorem smoothTransition_half : smoothTransition (1 / 2) = 1 / 2 := by
  have h := smoothTransition_symm (1 / 2 : ℝ)
  norm_num at h
  linarith

/-- On `(0, 1)`, `Real.smoothTransition` simplifies to an explicit ratio of exponentials. -/
theorem smoothTransition_eq_exp_div {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    smoothTransition t = exp (-t⁻¹) / (exp (-t⁻¹) + exp (-(1 - t)⁻¹)) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  simp only [smoothTransition, expNegInvGlue, not_le.mpr ht0, not_le.mpr h1t, ite_false]

/-- Hyperbolic-tangent identification of `Real.smoothTransition` on `(0, 1)`:
`smoothTransition t = (1 + tanh ((2 * t - 1) / (2 * t * (1 - t)))) / 2`. -/
theorem smoothTransition_eq_half_one_add_tanh {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    smoothTransition t = (1 + tanh ((2 * t - 1) / (2 * t * (1 - t)))) / 2 := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  rw [smoothTransition_eq_exp_div ht0 ht1, tanh_eq]
  set y : ℝ := (2 * t - 1) / (2 * t * (1 - t))
  have hden_y : 0 < exp y + exp (-y) := add_pos (exp_pos _) (exp_pos _)
  have hden_e : 0 < exp (-t⁻¹) + exp (-(1 - t)⁻¹) := add_pos (exp_pos _) (exp_pos _)
  have hy_sub : 2 * y = -(t⁻¹) - -(1 - t)⁻¹ := by
    have ht0' : t ≠ 0 := ht0.ne'
    have h1t' : 1 - t ≠ 0 := h1t.ne'
    simp only [y]
    field_simp [ht0', h1t']
    ring
  have hmul : exp (-t⁻¹) * exp (-y) = exp (-(1 - t)⁻¹) * exp y := by
    rw [← exp_add, ← exp_add]
    congr 1
    linarith
  have hrhs : (1 + (exp y - exp (-y)) / (exp y + exp (-y))) / 2 = exp y / (exp y + exp (-y)) := by
    field_simp [hden_y.ne']
    ring
  rw [hrhs, div_eq_div_iff hden_e.ne' hden_y.ne']
  linarith [hmul]

/-- Midpoint reflection symmetry:
`smoothTransition ((-x + 1) / 2) = 1 - smoothTransition ((x + 1) / 2)`. -/
theorem smoothTransition_midpoint_symm (x : ℝ) :
    smoothTransition ((-x + 1) / 2) = 1 - smoothTransition ((x + 1) / 2) := by
  have h : (-x + 1) / 2 = 1 - (x + 1) / 2 := by ring
  rw [h, smoothTransition_symm]

/-- Under the affine rescaling `t = (x + 1) / 2` from `(-1, 1)` to `(0, 1)`,
`smoothTransition ((x + 1) / 2) = (1 + tanh (2 * x / (1 - x ^ 2))) / 2`. -/
theorem smoothTransition_midpoint_eq_half_one_add_tanh {x : ℝ} (hx0 : -1 < x) (hx1 : x < 1) :
    smoothTransition ((x + 1) / 2) = (1 + tanh (2 * x / (1 - x ^ 2))) / 2 := by
  have ht0 : 0 < (x + 1) / 2 := by linarith
  have ht1 : (x + 1) / 2 < 1 := by linarith
  rw [smoothTransition_eq_half_one_add_tanh ht0 ht1]
  have h1x : 1 - x ^ 2 ≠ 0 := by nlinarith
  have hden : 2 * ((x + 1) / 2) * (1 - (x + 1) / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero ht0.ne') (sub_pos.mpr ht1).ne'
  have harg : (2 * ((x + 1) / 2) - 1) / (2 * ((x + 1) / 2) * (1 - (x + 1) / 2)) =
      2 * x / (1 - x ^ 2) := by
    rw [div_eq_div_iff hden h1x]
    ring
  rw [harg]

/-- The midpoint-rescaled transition `x ↦ smoothTransition ((x + 1) / 2)` is `C^∞` on `ℝ`. -/
@[fun_prop]
theorem contDiff_smoothTransition_midpoint {n : ℕ∞} :
    ContDiff ℝ n (fun x : ℝ ↦ smoothTransition ((x + 1) / 2)) :=
  smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)

/-- Explicit derivative of `Real.smoothTransition` on `(0, 1)`:
`HasDerivAt smoothTransition ((1 / t ^ 2 + 1 / (1 - t) ^ 2) * smoothTransition t *
(1 - smoothTransition t)) t`. -/
theorem hasDerivAt_smoothTransition_Ioo {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt smoothTransition
      ((1 / t ^ 2 + 1 / (1 - t) ^ 2) * smoothTransition t * (1 - smoothTransition t)) t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have h_eq : smoothTransition =ᶠ[𝓝 t]
      fun s ↦ exp (-s⁻¹) / (exp (-s⁻¹) + exp (-(1 - s)⁻¹)) := by
    filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
    exact smoothTransition_eq_exp_div hs.1 hs.2
  have hg1 : HasDerivAt (fun s : ℝ ↦ exp (-s⁻¹)) (exp (-t⁻¹) * (1 / t ^ 2)) t := by
    have hinv : HasDerivAt (fun s : ℝ ↦ -s⁻¹) (1 / t ^ 2) t := by
      have h := (hasDerivAt_inv ht0.ne').fun_neg
      convert h using 1
      ring
    exact hinv.exp
  have hg2 : HasDerivAt (fun s : ℝ ↦ exp (-(1 - s)⁻¹))
      (exp (-(1 - t)⁻¹) * (-(1 / (1 - t) ^ 2))) t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
    have hinv : HasDerivAt (fun s : ℝ ↦ (1 - s)⁻¹) (1 / (1 - t) ^ 2) t := by
      have h := hsub.inv h1t.ne'
      convert h using 1
      ring
    have hneg : HasDerivAt (fun s : ℝ ↦ -(1 - s)⁻¹) (-(1 / (1 - t) ^ 2)) t := hinv.fun_neg
    exact hneg.exp
  have hden_pos : 0 < exp (-t⁻¹) + exp (-(1 - t)⁻¹) := add_pos (exp_pos _) (exp_pos _)
  have hq := hg1.fun_div (hg1.fun_add hg2) hden_pos.ne'
  refine (hq.congr_of_eventuallyEq h_eq).congr_deriv ?_
  rw [smoothTransition_eq_exp_div ht0 ht1]
  have hden : exp (-t⁻¹) + exp (-(1 - t)⁻¹) ≠ 0 := hden_pos.ne'
  field_simp [hden, ht0.ne', h1t.ne']
  ring

/-- Derivative formula for `Real.smoothTransition` on `(0, 1)`. -/
theorem deriv_smoothTransition_Ioo {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    deriv smoothTransition t =
      (1 / t ^ 2 + 1 / (1 - t) ^ 2) * smoothTransition t * (1 - smoothTransition t) :=
  (hasDerivAt_smoothTransition_Ioo ht0 ht1).deriv

/-- Hyperbolic-secant derivative formula for `Real.smoothTransition` on `(0, 1)`:
`deriv smoothTransition t = (1 / t ^ 2 + 1 / (1 - t) ^ 2) / (4 * cosh y ^ 2)`
where `y = (2 * t - 1) / (2 * t * (1 - t))`. -/
theorem deriv_smoothTransition_eq_cosh_sq_Ioo {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    deriv smoothTransition t =
      (1 / t ^ 2 + 1 / (1 - t) ^ 2) /
        (4 * cosh ((2 * t - 1) / (2 * t * (1 - t))) ^ 2) := by
  rw [deriv_smoothTransition_Ioo ht0 ht1, smoothTransition_eq_half_one_add_tanh ht0 ht1]
  set y : ℝ := (2 * t - 1) / (2 * t * (1 - t))
  have hc : cosh y ≠ 0 := (cosh_pos y).ne'
  have htanh_sq : 1 - tanh y ^ 2 = 1 / cosh y ^ 2 := by
    rw [tanh_eq_sinh_div_cosh]
    have hid : cosh y ^ 2 - sinh y ^ 2 = 1 := cosh_sq_sub_sinh_sq y
    field_simp [hc]
    linarith
  calc (1 / t ^ 2 + 1 / (1 - t) ^ 2) * ((1 + tanh y) / 2) * (1 - (1 + tanh y) / 2)
      = (1 / t ^ 2 + 1 / (1 - t) ^ 2) * ((1 - tanh y ^ 2) / 4) := by ring
    _ = (1 / t ^ 2 + 1 / (1 - t) ^ 2) * ((1 / cosh y ^ 2) / 4) := by rw [htanh_sq]
    _ = (1 / t ^ 2 + 1 / (1 - t) ^ 2) / (4 * cosh y ^ 2) := by field_simp [hc]

/-- `deriv Real.smoothTransition` is strictly positive on `(0, 1)`. -/
theorem deriv_smoothTransition_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < deriv smoothTransition t := by
  rw [deriv_smoothTransition_Ioo ht.1 ht.2]
  have h1 : 0 < 1 / t ^ 2 + 1 / (1 - t) ^ 2 :=
    add_pos (one_div_pos.mpr (sq_pos_of_pos ht.1))
      (one_div_pos.mpr (sq_pos_of_pos (sub_pos.mpr ht.2)))
  have h2 : 0 < smoothTransition t := smoothTransition.pos_of_pos ht.1
  have h3 : 0 < 1 - smoothTransition t := sub_pos.mpr (smoothTransition.lt_one_of_lt_one ht.2)
  exact mul_pos (mul_pos h1 h2) h3

/-- `deriv Real.smoothTransition` vanishes on `(-∞, 0]`. -/
theorem deriv_smoothTransition_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    deriv smoothTransition t = 0 := by
  have hcont : Continuous (deriv smoothTransition) :=
    (smoothTransition.contDiff (n := (1 : ℕ∞))).continuous_deriv le_rfl
  have hlt : ∀ s : ℝ, s < 0 → deriv smoothTransition s = 0 := fun s hs ↦ by
    have hev : smoothTransition =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hs] with u hu
      exact smoothTransition.zero_of_nonpos hu.le
    simpa using hev.deriv_eq
  rcases lt_or_eq_of_le ht with h | rfl
  · exact hlt t h
  · have hlim1 : Tendsto (deriv smoothTransition) (𝓝[<] 0) (𝓝 (deriv smoothTransition 0)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto (deriv smoothTransition) (𝓝[<] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' <| eventually_nhdsWithin_of_forall fun s hs ↦ (hlt s hs).symm
    exact tendsto_nhds_unique hlim1 hlim2

/-- Reflection symmetry of the derivative:
`deriv smoothTransition (1 - t) = deriv smoothTransition t`. -/
theorem deriv_smoothTransition_symm (t : ℝ) :
    deriv smoothTransition (1 - t) = deriv smoothTransition t := by
  have hd : HasDerivAt smoothTransition (deriv smoothTransition (1 - t)) (1 - t) :=
    ((smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) (1 - t)).hasDerivAt
  have hcomp : HasDerivAt (fun s : ℝ ↦ smoothTransition (1 - s))
      (deriv smoothTransition (1 - t) * (-1)) t :=
    hd.comp t ((hasDerivAt_id t).const_sub 1)
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - smoothTransition s) (-deriv smoothTransition t) t := by
    have hdt : HasDerivAt smoothTransition (deriv smoothTransition t) t :=
      ((smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) t).hasDerivAt
    exact hdt.const_sub 1
  have heq : (fun s : ℝ ↦ smoothTransition (1 - s)) = fun s ↦ 1 - smoothTransition s :=
    funext smoothTransition_symm
  rw [heq] at hcomp
  linarith [hcomp.unique hsub]

/-- `deriv Real.smoothTransition` vanishes on `[1, ∞)`. -/
theorem deriv_smoothTransition_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    deriv smoothTransition t = 0 := by
  have hsym := deriv_smoothTransition_symm t
  rw [← hsym]
  exact deriv_smoothTransition_eq_zero_of_nonpos (by linarith)

/-- `deriv Real.smoothTransition` is globally nonnegative. -/
theorem deriv_smoothTransition_nonneg (t : ℝ) : 0 ≤ deriv smoothTransition t := by
  by_cases h0 : t ≤ 0
  · rw [deriv_smoothTransition_eq_zero_of_nonpos h0]
  · by_cases h1 : 1 ≤ t
    · rw [deriv_smoothTransition_eq_zero_of_one_le h1]
    · exact (deriv_smoothTransition_pos_of_mem_Ioo ⟨not_le.mp h0, not_le.mp h1⟩).le

/-- Exact derivative value at the midpoint: `deriv smoothTransition (1 / 2) = 2`. -/
theorem deriv_smoothTransition_half : deriv smoothTransition (1 / 2) = 2 := by
  rw [deriv_smoothTransition_Ioo (by norm_num) (by norm_num), smoothTransition_half]
  norm_num

/-- `Real.smoothTransition` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_smoothTransition_Icc :
    StrictMonoOn smoothTransition (Set.Icc (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) smoothTransition.continuous.continuousOn ?_
  intro t ht
  rw [interior_Icc] at ht
  exact deriv_smoothTransition_pos_of_mem_Ioo ht

/-- Left-hand limit at `1`: `(1 + tanh (2 * x / (1 - x ^ 2))) / 2 → 1` as `x → 1⁻`. -/
theorem tendsto_half_one_add_tanh_nhdsLT_one :
    Tendsto (fun x : ℝ ↦ (1 + tanh (2 * x / (1 - x ^ 2))) / 2) (𝓝[<] 1) (𝓝 1) := by
  have hlim : Tendsto (fun x : ℝ ↦ smoothTransition ((x + 1) / 2)) (𝓝[<] 1) (𝓝 1) := by
    have hc : Continuous (fun x : ℝ ↦ smoothTransition ((x + 1) / 2)) :=
      smoothTransition.continuous.comp ((continuous_id.add continuous_const).div_const 2)
    have ht : Tendsto (fun x : ℝ ↦ smoothTransition ((x + 1) / 2)) (𝓝[<] (1 : ℝ))
        (𝓝 (smoothTransition (((1 : ℝ) + 1) / 2))) :=
      hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hval : smoothTransition (((1 : ℝ) + 1) / 2) = 1 := by norm_num
    rwa [hval] at ht
  refine hlim.congr' ?_
  have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
  filter_upwards [hmem] with x hx
  exact smoothTransition_midpoint_eq_half_one_add_tanh hx.1 hx.2

/-- Right-hand limit at `-1`: `(1 + tanh (2 * x / (1 - x ^ 2))) / 2 → 0` as `x → (-1)⁺`. -/
theorem tendsto_half_one_add_tanh_nhdsGT_neg_one :
    Tendsto (fun x : ℝ ↦ (1 + tanh (2 * x / (1 - x ^ 2))) / 2) (𝓝[>] (-1)) (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ ↦ smoothTransition ((x + 1) / 2)) (𝓝[>] (-1)) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ ↦ smoothTransition ((x + 1) / 2)) :=
      smoothTransition.continuous.comp ((continuous_id.add continuous_const).div_const 2)
    have ht : Tendsto (fun x : ℝ ↦ smoothTransition ((x + 1) / 2)) (𝓝[>] (-1 : ℝ))
        (𝓝 (smoothTransition (((-1 : ℝ) + 1) / 2))) :=
      hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hval : smoothTransition (((-1 : ℝ) + 1) / 2) = 0 := by norm_num
    rwa [hval] at ht
  refine hlim.congr' ?_
  have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝[>] (-1 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [hmem] with x hx
  exact smoothTransition_midpoint_eq_half_one_add_tanh hx.1 hx.2

/-- Continuity/sharpness witness: truncating `(1 + tanh (2 * x / (1 - x ^ 2))) / 2` to zero outside
`(-1, 1)` fails to be continuous at `x = 1`, because its left limit is `1` while its value at `1`
is `0`. This contrasts with the globally `C^∞` extension `x ↦ smoothTransition ((x + 1) / 2)`. -/
theorem not_continuousAt_tanhIndicator_one :
    ¬ ContinuousAt (fun x : ℝ ↦ if x ∈ Set.Ioo (-1 : ℝ) 1
      then (1 + tanh (2 * x / (1 - x ^ 2))) / 2 else 0) 1 := by
  intro hcont
  let f : ℝ → ℝ := fun x ↦ if x ∈ Set.Ioo (-1 : ℝ) 1
    then (1 + tanh (2 * x / (1 - x ^ 2))) / 2 else 0
  have hf1 : f 1 = 0 := by simp [f]
  have hlim0 : Tendsto f (𝓝[<] 1) (𝓝 0) := by
    rw [← hf1]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim1 : Tendsto f (𝓝[<] 1) (𝓝 1) := by
    refine tendsto_half_one_add_tanh_nhdsLT_one.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with x hx
    simp only [f, eq_true hx, ite_true]
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hlim0 hlim1
  norm_num at h01

end SmoothTransitionTanh

/-! ### 2. Symmetric Smooth Plateau Cutoff `Real.smoothPlateauCutoff` -/

section SmoothPlateauCutoff

/-- Symmetric smooth plateau cutoff centered at `0` with flat plateau `[-R, R]` and transition
ramps of width `δ`:
`smoothPlateauCutoff R δ v = smoothTransition ((R + δ - v) / δ) *
smoothTransition ((R + δ + v) / δ)`.
For `0 < δ`, it is `C^∞` everywhere, even in `v`, takes values in `[0, 1]`, equals `1` iff
`|v| ≤ R`, equals `0` iff `R + δ ≤ |v|`, and is strictly positive iff `|v| < R + δ`. -/
def smoothPlateauCutoff (R δ v : ℝ) : ℝ :=
  smoothTransition ((R + δ - v) / δ) * smoothTransition ((R + δ + v) / δ)

/-- Definitional expansion of `Real.smoothPlateauCutoff`. -/
theorem smoothPlateauCutoff_def (R δ v : ℝ) :
    smoothPlateauCutoff R δ v =
      smoothTransition ((R + δ - v) / δ) * smoothTransition ((R + δ + v) / δ) := rfl

/-- Evenness of `Real.smoothPlateauCutoff` in its argument `v`. -/
@[simp]
theorem smoothPlateauCutoff_neg (R δ v : ℝ) :
    smoothPlateauCutoff R δ (-v) = smoothPlateauCutoff R δ v := by
  simp only [smoothPlateauCutoff, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]

/-- Sharpness degeneracy at zero ramp width: `smoothPlateauCutoff R 0 v = 0` for all `R, v : ℝ`. -/
@[simp]
theorem smoothPlateauCutoff_zero_width (R v : ℝ) :
    smoothPlateauCutoff R 0 v = 0 := by
  simp [smoothPlateauCutoff]

/-- `Real.smoothPlateauCutoff` is globally nonnegative. -/
theorem smoothPlateauCutoff_nonneg (R δ v : ℝ) : 0 ≤ smoothPlateauCutoff R δ v :=
  mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)

/-- `Real.smoothPlateauCutoff` is bounded above by `1`. -/
theorem smoothPlateauCutoff_le_one (R δ v : ℝ) : smoothPlateauCutoff R δ v ≤ 1 := by
  rw [smoothPlateauCutoff]
  simpa only [mul_one] using mul_le_mul (smoothTransition.le_one _) (smoothTransition.le_one _)
    (smoothTransition.nonneg _) zero_le_one

/-- `Real.smoothPlateauCutoff` takes values in `[0, 1]`. -/
theorem smoothPlateauCutoff_mem_Icc (R δ v : ℝ) :
    smoothPlateauCutoff R δ v ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨smoothPlateauCutoff_nonneg R δ v, smoothPlateauCutoff_le_one R δ v⟩

/-- For `0 < δ` and `-R ≤ v`, the left transition factor equals `1`, so `smoothPlateauCutoff`
reduces to the right transition factor. -/
theorem smoothPlateauCutoff_eq_right {R δ v : ℝ} (hδ : 0 < δ) (hv : -R ≤ v) :
    smoothPlateauCutoff R δ v = smoothTransition ((R + δ - v) / δ) := by
  have hle : 1 ≤ (R + δ + v) / δ := (one_le_div hδ).mpr (by linarith)
  simp only [smoothPlateauCutoff, smoothTransition.one_of_one_le hle, mul_one]

/-- For `0 < δ` and `v ≤ R`, the right transition factor equals `1`, so `smoothPlateauCutoff`
reduces to the left transition factor. -/
theorem smoothPlateauCutoff_eq_left {R δ v : ℝ} (hδ : 0 < δ) (hv : v ≤ R) :
    smoothPlateauCutoff R δ v = smoothTransition ((R + δ + v) / δ) := by
  have hle : 1 ≤ (R + δ - v) / δ := (one_le_div hδ).mpr (by linarith)
  simp only [smoothPlateauCutoff, smoothTransition.one_of_one_le hle, one_mul]

/-- Reflection form on `[-R, ∞)`:
`smoothPlateauCutoff R δ v = 1 - smoothTransition ((v - R) / δ)`. -/
theorem smoothPlateauCutoff_eq_one_sub_smoothTransition_right {R δ v : ℝ}
    (hδ : 0 < δ) (hv : -R ≤ v) :
    smoothPlateauCutoff R δ v = 1 - smoothTransition ((v - R) / δ) := by
  rw [smoothPlateauCutoff_eq_right hδ hv]
  have harg : (R + δ - v) / δ = 1 - (v - R) / δ := by field_simp [hδ.ne']; ring
  rw [harg, smoothTransition_symm]

/-- Reflection form on `(-∞, R]`:
`smoothPlateauCutoff R δ v = 1 - smoothTransition ((-v - R) / δ)`. -/
theorem smoothPlateauCutoff_eq_one_sub_smoothTransition_left {R δ v : ℝ}
    (hδ : 0 < δ) (hv : v ≤ R) :
    smoothPlateauCutoff R δ v = 1 - smoothTransition ((-v - R) / δ) := by
  rw [← smoothPlateauCutoff_neg,
    smoothPlateauCutoff_eq_one_sub_smoothTransition_right hδ (by linarith)]

/-- Characterization of the unit plateau: for `0 < δ`,
`smoothPlateauCutoff R δ v = 1 ↔ |v| ≤ R`. -/
theorem smoothPlateauCutoff_eq_one_iff {R δ v : ℝ} (hδ : 0 < δ) :
    smoothPlateauCutoff R δ v = 1 ↔ |v| ≤ R := by
  constructor
  · intro h
    have ha0 : 0 ≤ smoothTransition ((R + δ - v) / δ) := smoothTransition.nonneg _
    have hb0 : 0 ≤ smoothTransition ((R + δ + v) / δ) := smoothTransition.nonneg _
    have ha1 : smoothTransition ((R + δ - v) / δ) ≤ 1 := smoothTransition.le_one _
    have hb1 : smoothTransition ((R + δ + v) / δ) ≤ 1 := smoothTransition.le_one _
    have hmul : smoothTransition ((R + δ - v) / δ) * smoothTransition ((R + δ + v) / δ) = 1 := h
    have ha : smoothTransition ((R + δ - v) / δ) = 1 := by nlinarith
    have hb : smoothTransition ((R + δ + v) / δ) = 1 := by nlinarith
    rw [smoothTransition.eq_one_iff_one_le, one_le_div hδ] at ha hb
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hv
    obtain ⟨h1, h2⟩ := abs_le.mp hv
    rw [smoothPlateauCutoff_eq_right hδ h1]
    exact smoothTransition.one_of_one_le ((one_le_div hδ).mpr (by linarith))

/-- On `|v| ≤ R` (with `0 < δ`), `smoothPlateauCutoff R δ v = 1`. -/
theorem smoothPlateauCutoff_eq_one_of_abs_le {R δ v : ℝ} (hδ : 0 < δ) (hv : |v| ≤ R) :
    smoothPlateauCutoff R δ v = 1 :=
  (smoothPlateauCutoff_eq_one_iff hδ).mpr hv

/-- Characterization of vanishing: for `0 < δ`,
`smoothPlateauCutoff R δ v = 0 ↔ R + δ ≤ |v|`. -/
theorem smoothPlateauCutoff_eq_zero_iff {R δ v : ℝ} (hδ : 0 < δ) :
    smoothPlateauCutoff R δ v = 0 ↔ R + δ ≤ |v| := by
  simp only [smoothPlateauCutoff, mul_eq_zero, smoothTransition.zero_iff_nonpos,
    div_le_iff₀ hδ, zero_mul]
  rw [le_abs]
  constructor
  · rintro (h1 | h2)
    · left; linarith
    · right; linarith
  · rintro (h1 | h2)
    · left; linarith
    · right; linarith

/-- Outside `(-(R + δ), R + δ)` (with `0 < δ`), `smoothPlateauCutoff R δ v = 0`. -/
theorem smoothPlateauCutoff_eq_zero_of_le_abs {R δ v : ℝ} (hδ : 0 < δ) (hv : R + δ ≤ |v|) :
    smoothPlateauCutoff R δ v = 0 :=
  (smoothPlateauCutoff_eq_zero_iff hδ).mpr hv

/-- Characterization of strict positivity: for `0 < δ`,
`0 < smoothPlateauCutoff R δ v ↔ |v| < R + δ`. -/
theorem smoothPlateauCutoff_pos_iff {R δ v : ℝ} (hδ : 0 < δ) :
    0 < smoothPlateauCutoff R δ v ↔ |v| < R + δ := by
  have hge := smoothPlateauCutoff_nonneg R δ v
  constructor
  · intro hpos
    by_contra hle
    exact hpos.ne' ((smoothPlateauCutoff_eq_zero_iff hδ).mpr (not_lt.mp hle))
  · intro hlt
    exact lt_of_le_of_ne hge fun h0 ↦ hlt.not_ge ((smoothPlateauCutoff_eq_zero_iff hδ).mp h0.symm)

/-- Value at the origin: for `0 ≤ R` and `0 < δ`, `smoothPlateauCutoff R δ 0 = 1`. -/
theorem smoothPlateauCutoff_zero {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    smoothPlateauCutoff R δ 0 = 1 :=
  smoothPlateauCutoff_eq_one_of_abs_le hδ (by simpa using hR)

/-- Value at the right ramp midpoint: for `0 ≤ R` and `0 < δ`,
`smoothPlateauCutoff R δ (R + δ / 2) = 1 / 2`. -/
theorem smoothPlateauCutoff_midpoint_right {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    smoothPlateauCutoff R δ (R + δ / 2) = 1 / 2 := by
  rw [smoothPlateauCutoff_eq_right hδ (by linarith)]
  have harg : (R + δ - (R + δ / 2)) / δ = 1 / 2 := by field_simp [hδ.ne']; ring
  rw [harg, smoothTransition_half]

/-- Value at the left ramp midpoint: for `0 ≤ R` and `0 < δ`,
`smoothPlateauCutoff R δ (-(R + δ / 2)) = 1 / 2`. -/
theorem smoothPlateauCutoff_midpoint_left {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    smoothPlateauCutoff R δ (-(R + δ / 2)) = 1 / 2 := by
  rw [smoothPlateauCutoff_neg, smoothPlateauCutoff_midpoint_right hR hδ]

/-- Hyperbolic-tangent formula on the right ramp `(R, R + δ)`: for `0 ≤ R`, `0 < δ`,
`R < v`, and `v < R + δ`, writing `u = 2 * (v - R) / δ - 1`,
`smoothPlateauCutoff R δ v = 1 - (1 + tanh (2 * u / (1 - u ^ 2))) / 2`. -/
theorem smoothPlateauCutoff_eq_one_sub_tanh_right {R δ v : ℝ}
    (hR : 0 ≤ R) (hδ : 0 < δ) (hRv : R < v) (hv : v < R + δ) :
    smoothPlateauCutoff R δ v =
      1 - (1 + tanh (2 * (2 * (v - R) / δ - 1) / (1 - (2 * (v - R) / δ - 1) ^ 2))) / 2 := by
  rw [smoothPlateauCutoff_eq_one_sub_smoothTransition_right hδ (by linarith)]
  have hu0 : -1 < 2 * (v - R) / δ - 1 := by
    have : 0 < 2 * (v - R) / δ := div_pos (by linarith) hδ
    linarith
  have hu1 : 2 * (v - R) / δ - 1 < 1 := by
    have : 2 * (v - R) / δ < 2 := by
      rw [div_lt_iff₀ hδ]
      linarith
    linarith
  have harg : (v - R) / δ = ((2 * (v - R) / δ - 1) + 1) / 2 := by ring
  rw [harg, smoothTransition_midpoint_eq_half_one_add_tanh hu0 hu1]

/-- Hyperbolic-tangent formula on the left ramp `(-(R + δ), -R)`: for `0 ≤ R`, `0 < δ`,
`-(R + δ) < v`, and `v < -R`, writing `u = 2 * (-v - R) / δ - 1`,
`smoothPlateauCutoff R δ v = 1 - (1 + tanh (2 * u / (1 - u ^ 2))) / 2`. -/
theorem smoothPlateauCutoff_eq_one_sub_tanh_left {R δ v : ℝ}
    (hR : 0 ≤ R) (hδ : 0 < δ) (hv1 : -(R + δ) < v) (hv2 : v < -R) :
    smoothPlateauCutoff R δ v =
      1 - (1 + tanh (2 * (2 * (-v - R) / δ - 1) / (1 - (2 * (-v - R) / δ - 1) ^ 2))) / 2 := by
  rw [← smoothPlateauCutoff_neg]
  exact smoothPlateauCutoff_eq_one_sub_tanh_right hR hδ (by linarith) (by linarith)

/-! ### 3. Regularity, Support, Monotonicity, and Uniform Derivative Bounds -/

/-- `Real.smoothPlateauCutoff R δ` is `C^n` for every `n : ℕ∞` (and in particular `C^∞`). -/
@[fun_prop]
theorem contDiff_smoothPlateauCutoff (R δ : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (smoothPlateauCutoff R δ) :=
  (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const δ)).mul
    (smoothTransition.contDiff.comp ((contDiff_const.add contDiff_id).div_const δ))

/-- `Real.smoothPlateauCutoff R δ` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_smoothPlateauCutoff (R δ : ℝ) : Continuous (smoothPlateauCutoff R δ) :=
  (contDiff_smoothPlateauCutoff R δ (n := (0 : ℕ∞))).continuous

/-- Exact open support of `Real.smoothPlateauCutoff R δ` for `0 < δ`. -/
theorem support_smoothPlateauCutoff {R δ : ℝ} (hδ : 0 < δ) :
    Function.support (smoothPlateauCutoff R δ) = Set.Ioo (-(R + δ)) (R + δ) := by
  ext v
  rw [Function.mem_support, ne_eq, smoothPlateauCutoff_eq_zero_iff hδ, not_le, abs_lt,
    Set.mem_Ioo]

/-- For `0 < δ`, the topological support of `smoothPlateauCutoff R δ` is contained in
`[-(R + δ), R + δ]`. -/
theorem tsupport_smoothPlateauCutoff_subset {R δ : ℝ} (hδ : 0 < δ) :
    tsupport (smoothPlateauCutoff R δ) ⊆ Set.Icc (-(R + δ)) (R + δ) := by
  rw [tsupport, support_smoothPlateauCutoff hδ]
  exact closure_minimal Set.Ioo_subset_Icc_self isClosed_Icc

/-- For `0 < δ` and `0 < R + δ`, the topological support of `smoothPlateauCutoff R δ` equals
`[-(R + δ), R + δ]`. -/
theorem tsupport_smoothPlateauCutoff_eq_of_pos {R δ : ℝ} (hδ : 0 < δ) (hRδ : 0 < R + δ) :
    tsupport (smoothPlateauCutoff R δ) = Set.Icc (-(R + δ)) (R + δ) := by
  rw [tsupport, support_smoothPlateauCutoff hδ]
  exact closure_Ioo (by linarith)

/-- For `0 ≤ R` and `0 < δ`, the topological support of `smoothPlateauCutoff R δ` equals
`[-(R + δ), R + δ]`. -/
theorem tsupport_smoothPlateauCutoff_eq {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    tsupport (smoothPlateauCutoff R δ) = Set.Icc (-(R + δ)) (R + δ) :=
  tsupport_smoothPlateauCutoff_eq_of_pos hδ (add_pos_of_nonneg_of_pos hR hδ)

/-- For `0 < δ`, `Real.smoothPlateauCutoff R δ` has compact support. -/
theorem hasCompactSupport_smoothPlateauCutoff (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (smoothPlateauCutoff R δ) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc <| by
    rw [support_smoothPlateauCutoff hδ]
    exact Set.Ioo_subset_Icc_self

/-- For `0 < δ`, `smoothPlateauCutoff R δ` is antitone on `[-R, ∞)`. -/
theorem antitoneOn_smoothPlateauCutoff_Ici_neg (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    AntitoneOn (smoothPlateauCutoff R δ) (Set.Ici (-R)) := by
  intro u hu v hv huv
  rw [smoothPlateauCutoff_eq_right hδ hu, smoothPlateauCutoff_eq_right hδ hv]
  exact smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hδ.le)

/-- For `0 ≤ R` and `0 < δ`, `smoothPlateauCutoff R δ` is antitone on `[0, ∞)`. -/
theorem antitoneOn_smoothPlateauCutoff_Ici {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    AntitoneOn (smoothPlateauCutoff R δ) (Set.Ici 0) :=
  (antitoneOn_smoothPlateauCutoff_Ici_neg R hδ).mono fun _ hx ↦
    le_trans (neg_nonpos.mpr hR) hx

/-- For `0 ≤ R` and `0 < δ`, `smoothPlateauCutoff R δ` is monotone on `(-∞, 0]`. -/
theorem monotoneOn_smoothPlateauCutoff_Iic {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    MonotoneOn (smoothPlateauCutoff R δ) (Set.Iic 0) := by
  intro u hu v hv huv
  rw [← smoothPlateauCutoff_neg R δ u, ← smoothPlateauCutoff_neg R δ v]
  exact antitoneOn_smoothPlateauCutoff_Ici hR hδ (neg_nonneg.mpr hv) (neg_nonneg.mpr hu)
    (neg_le_neg huv)

/-- For `0 ≤ R` and `0 < δ`, `smoothPlateauCutoff R δ` is strictly decreasing on `[R, R + δ]`. -/
theorem strictAntiOn_smoothPlateauCutoff_Icc {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    StrictAntiOn (smoothPlateauCutoff R δ) (Set.Icc R (R + δ)) := by
  intro u hu v hv huv
  have hru : -R ≤ u := by linarith [hu.1, hR]
  have hrv : -R ≤ v := by linarith [hv.1, hR]
  rw [smoothPlateauCutoff_eq_right hδ hrv, smoothPlateauCutoff_eq_right hδ hru]
  have hu' : (R + δ - u) / δ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hu.2]) hδ.le, (div_le_one hδ).mpr (by linarith [hu.1])⟩
  have hv' : (R + δ - v) / δ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hv.2]) hδ.le, (div_le_one hδ).mpr (by linarith [hv.1])⟩
  exact strictMonoOn_smoothTransition_Icc hv' hu' (div_lt_div_of_pos_right (by linarith) hδ)

/-- For `0 ≤ R` and `0 < δ`, `smoothPlateauCutoff R δ` is strictly increasing on
`[-(R + δ), -R]`. -/
theorem strictMonoOn_smoothPlateauCutoff_Icc {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    StrictMonoOn (smoothPlateauCutoff R δ) (Set.Icc (-(R + δ)) (-R)) := by
  intro u hu v hv huv
  rw [← smoothPlateauCutoff_neg R δ u, ← smoothPlateauCutoff_neg R δ v]
  exact strictAntiOn_smoothPlateauCutoff_Icc hR hδ
    ⟨by linarith [hv.2], by linarith [hv.1]⟩
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
    (neg_lt_neg huv)

/-- Every iterated derivative of `smoothPlateauCutoff R δ` (with `0 < δ`) has topological support
contained in `[-(R + δ), R + δ]`. -/
theorem tsupport_iteratedDeriv_smoothPlateauCutoff_subset (R : ℝ) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    tsupport (iteratedDeriv k (smoothPlateauCutoff R δ)) ⊆ Set.Icc (-(R + δ)) (R + δ) := by
  induction k with
  | zero =>
    simpa [iteratedDeriv_zero] using tsupport_smoothPlateauCutoff_subset hδ
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

/-- Every iterated derivative of `smoothPlateauCutoff R δ` (with `0 < δ`) has compact support. -/
theorem hasCompactSupport_iteratedDeriv_smoothPlateauCutoff (R : ℝ) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k (smoothPlateauCutoff R δ)) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc <|
    (subset_tsupport _).trans (tsupport_iteratedDeriv_smoothPlateauCutoff_subset R hδ k)

/-- Every iterated derivative of `smoothPlateauCutoff R δ` (with `0 < δ`) is uniformly bounded on
`ℝ`. -/
theorem exists_bound_iteratedDeriv_smoothPlateauCutoff (R : ℝ) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ, |iteratedDeriv k (smoothPlateauCutoff R δ) v| ≤ C := by
  have hcont : Continuous (iteratedDeriv k (smoothPlateauCutoff R δ)) :=
    (contDiff_smoothPlateauCutoff R δ (n := (⊤ : ℕ∞))).continuous_iteratedDeriv k (by simp)
  have hcs := hasCompactSupport_iteratedDeriv_smoothPlateauCutoff R hδ k
  obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuous hcont
  refine ⟨max 0 C, le_max_left _ _, fun v ↦ ?_⟩
  exact (show |iteratedDeriv k (smoothPlateauCutoff R δ) v| =
    ‖iteratedDeriv k (smoothPlateauCutoff R δ) v‖ from (Real.norm_eq_abs _).symm).trans_le
    ((hC v).trans (le_max_right _ _))

/-- Simultaneous uniform bound for all iterated derivatives of `smoothPlateauCutoff R δ` up to
order `m`. -/
theorem exists_bound_iteratedDeriv_smoothPlateauCutoff_upto (R : ℝ) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ m, ∀ v : ℝ, |iteratedDeriv k (smoothPlateauCutoff R δ) v| ≤ C := by
  have key : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ v : ℝ, |iteratedDeriv k (smoothPlateauCutoff R δ) v| ≤ C :=
    fun k ↦ exists_bound_iteratedDeriv_smoothPlateauCutoff R hδ k
  choose A hA0 hA using key
  refine ⟨(Finset.range (m + 1)).sup' ⟨0, by simp⟩ A, ?_, fun k hk v ↦ ?_⟩
  · exact (hA0 0).trans (Finset.le_sup' A (by simp))
  · exact (hA k v).trans (Finset.le_sup' A (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

/-! ### 4. Integrability and `L^p` Membership API -/

/-- For `0 < δ`, `smoothPlateauCutoff R δ` is integrable with respect to any measure finite on
compacts (in particular Lebesgue `volume`). -/
theorem integrable_smoothPlateauCutoff (R : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {μ : Measure ℝ} [IsFiniteMeasureOnCompacts μ] :
    Integrable (smoothPlateauCutoff R δ) μ :=
  (continuous_smoothPlateauCutoff R δ).integrable_of_hasCompactSupport
    (hasCompactSupport_smoothPlateauCutoff R hδ)

/-- For `0 < δ` and every `p : ℝ≥0∞`, `smoothPlateauCutoff R δ` belongs to `L^p(μ)` for any
measure finite on compacts (in particular Lebesgue `volume`). -/
theorem memLp_smoothPlateauCutoff (R : ℝ) {δ : ℝ} (hδ : 0 < δ) (p : ℝ≥0∞)
    {μ : Measure ℝ} [IsFiniteMeasureOnCompacts μ] :
    MemLp (smoothPlateauCutoff R δ) p μ :=
  (continuous_smoothPlateauCutoff R δ).memLp_of_hasCompactSupport
    (hasCompactSupport_smoothPlateauCutoff R hδ)

/-- Multiplying any function `f : ℝ → ℝ` by `smoothPlateauCutoff R δ` (with `0 < δ`) yields a
compactly supported function. -/
theorem hasCompactSupport_mul_smoothPlateauCutoff (R : ℝ) {δ : ℝ} (hδ : 0 < δ) (f : ℝ → ℝ) :
    HasCompactSupport (fun v ↦ f v * smoothPlateauCutoff R δ v) :=
  (hasCompactSupport_smoothPlateauCutoff R hδ).mul_left

/-- Scaling any map `f : ℝ → E` by `smoothPlateauCutoff R δ` (with `0 < δ`) yields a compactly
supported map. -/
theorem hasCompactSupport_smul_smoothPlateauCutoff {E : Type*} [Zero E] [SMulWithZero ℝ E]
    (R : ℝ) {δ : ℝ} (hδ : 0 < δ) (f : ℝ → E) :
    HasCompactSupport (fun v ↦ smoothPlateauCutoff R δ v • f v) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun v hv ↦ by
    have h0 : smoothPlateauCutoff R δ v ≠ 0 := fun h ↦ hv (by simp [h])
    exact Set.Ioo_subset_Icc_self ((support_smoothPlateauCutoff hδ).subset h0)

/-- For `0 < δ`, multiplying any continuous `f : ℝ → ℝ` by `smoothPlateauCutoff R δ` yields an
integrable function with respect to any compact-finite measure `μ`. -/
theorem integrable_mul_smoothPlateauCutoff (R : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {f : ℝ → ℝ} (hf : Continuous f) {μ : Measure ℝ} [IsFiniteMeasureOnCompacts μ] :
    Integrable (fun v ↦ f v * smoothPlateauCutoff R δ v) μ :=
  (hf.mul (continuous_smoothPlateauCutoff R δ)).integrable_of_hasCompactSupport
    (hasCompactSupport_mul_smoothPlateauCutoff R hδ f)

/-- For `0 < δ` and every `p : ℝ≥0∞`, multiplying any continuous `f : ℝ → ℝ` by
`smoothPlateauCutoff R δ` belongs to `L^p(μ)` for any compact-finite measure `μ`. -/
theorem memLp_mul_smoothPlateauCutoff (R : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {f : ℝ → ℝ} (hf : Continuous f) (p : ℝ≥0∞) {μ : Measure ℝ} [IsFiniteMeasureOnCompacts μ] :
    MemLp (fun v ↦ f v * smoothPlateauCutoff R δ v) p μ :=
  (hf.mul (continuous_smoothPlateauCutoff R δ)).memLp_of_hasCompactSupport
    (hasCompactSupport_mul_smoothPlateauCutoff R hδ f)

/-- Vector-valued variant: for `0 < δ`, scaling any continuous `f : ℝ → E` by
`smoothPlateauCutoff R δ` is Bochner-integrable for any compact-finite measure `μ`. -/
theorem integrable_smul_smoothPlateauCutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) {δ : ℝ} (hδ : 0 < δ) {f : ℝ → E} (hf : Continuous f)
    {μ : Measure ℝ} [IsFiniteMeasureOnCompacts μ] :
    Integrable (fun v ↦ smoothPlateauCutoff R δ v • f v) μ :=
  ((continuous_smoothPlateauCutoff R δ).smul hf).integrable_of_hasCompactSupport
    (hasCompactSupport_smul_smoothPlateauCutoff R hδ f)

/-- Vector-valued variant: for `0 < δ` and every `p : ℝ≥0∞`, scaling any continuous `f : ℝ → E` by
`smoothPlateauCutoff R δ` belongs to `L^p(μ)` for any compact-finite measure `μ`. -/
theorem memLp_smul_smoothPlateauCutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) {δ : ℝ} (hδ : 0 < δ) {f : ℝ → E} (hf : Continuous f) (p : ℝ≥0∞)
    {μ : Measure ℝ} [IsFiniteMeasureOnCompacts μ] :
    MemLp (fun v ↦ smoothPlateauCutoff R δ v • f v) p μ :=
  ((continuous_smoothPlateauCutoff R δ).smul hf).memLp_of_hasCompactSupport
    (hasCompactSupport_smul_smoothPlateauCutoff R hδ f)

/-! ### 5. Concrete Witnesses and Sharpness Counterexamples -/

/-- Positive plateau evaluation witness: `smoothPlateauCutoff 5 (1 / 2) 0 = 1`. -/
theorem smoothPlateauCutoff_five_half_zero :
    smoothPlateauCutoff 5 (1 / 2) 0 = 1 :=
  smoothPlateauCutoff_zero (by norm_num) (by norm_num)

/-- Ramp-midpoint evaluation witness: `smoothPlateauCutoff 5 (1 / 2) (21 / 4) = 1 / 2`. -/
theorem smoothPlateauCutoff_five_half_midpoint :
    smoothPlateauCutoff 5 (1 / 2) (21 / 4) = 1 / 2 := by
  have h : (21 / 4 : ℝ) = 5 + (1 / 2) / 2 := by norm_num
  rw [h]
  exact smoothPlateauCutoff_midpoint_right (by norm_num) (by norm_num)

/-- Exterior vanishing witness: `smoothPlateauCutoff 5 (1 / 2) 6 = 0`. -/
theorem smoothPlateauCutoff_five_half_six :
    smoothPlateauCutoff 5 (1 / 2) 6 = 0 :=
  smoothPlateauCutoff_eq_zero_of_le_abs (by norm_num) (by norm_num)

/-- Sharpness witness for `0 < δ`: at negative width `δ = -1`, `smoothPlateauCutoff 5 (-1) 0 = 0`
(failing to equal `1` on the plateau). -/
theorem smoothPlateauCutoff_neg_width_witness :
    smoothPlateauCutoff 5 (-1) 0 = 0 := by
  simp only [smoothPlateauCutoff]
  have h : (5 + (-1 : ℝ) - 0) / (-1 : ℝ) ≤ 0 := by norm_num
  rw [smoothTransition.zero_of_nonpos h, zero_mul]

/-- Sharpness witness for `0 < R + δ` in `tsupport_smoothPlateauCutoff_eq`: when `R = -1` and
`δ = 1`, `R + δ = 0`, so `tsupport (smoothPlateauCutoff (-1) 1) = ∅ ≠ Set.Icc 0 0`. -/
theorem tsupport_smoothPlateauCutoff_neg_radius_witness :
    tsupport (smoothPlateauCutoff (-1) 1) = ∅ ∧
      tsupport (smoothPlateauCutoff (-1) 1) ≠ Set.Icc (-((-1 : ℝ) + 1)) ((-1 : ℝ) + 1) := by
  have hsupp : Function.support (smoothPlateauCutoff (-1) 1) = ∅ := by
    rw [support_smoothPlateauCutoff (by norm_num : (0 : ℝ) < 1)]
    norm_num
  have hts : tsupport (smoothPlateauCutoff (-1) 1) = ∅ := by
    simp [tsupport, hsupp]
  refine ⟨hts, ?_⟩
  rw [hts]
  intro h
  have h0 : (0 : ℝ) ∈ Set.Icc (-((-1 : ℝ) + 1)) ((-1 : ℝ) + 1) := by norm_num
  rw [← h] at h0
  exact h0

/-- Sharpness witness for `0 ≤ R` in `smoothPlateauCutoff_eq_one_sub_tanh_right`: when `R = -1`,
`δ = 2`, and `v = -1 / 2`, we have `R < v < R + δ`, yet the left factor is strictly less than `1`,
so `smoothPlateauCutoff (-1) 2 (-1 / 2) < 1 - (1 + tanh (2 * u / (1 - u ^ 2))) / 2`. -/
theorem smoothPlateauCutoff_neg_radius_tanh_witness :
    smoothPlateauCutoff (-1) 2 (-1 / 2) <
      1 - (1 + tanh (2 * (2 * ((-1 / 2 : ℝ) - (-1)) / 2 - 1) /
        (1 - (2 * ((-1 / 2 : ℝ) - (-1)) / 2 - 1) ^ 2))) / 2 := by
  have h1 : 0 < smoothTransition (((-1 : ℝ) + 2 - (-1 / 2)) / 2) :=
    smoothTransition.pos_of_pos (by norm_num)
  have h2 : smoothTransition (((-1 : ℝ) + 2 + (-1 / 2)) / 2) < 1 :=
    smoothTransition.lt_one_of_lt_one (by norm_num)
  have hmul : smoothPlateauCutoff (-1) 2 (-1 / 2) <
      smoothTransition (((-1 : ℝ) + 2 - (-1 / 2)) / 2) := by
    simpa only [smoothPlateauCutoff, mul_one] using mul_lt_mul_of_pos_left h2 h1
  have hrhs : smoothTransition (((-1 : ℝ) + 2 - (-1 / 2)) / 2) =
      1 - (1 + tanh (2 * (2 * ((-1 / 2 : ℝ) - (-1)) / 2 - 1) /
        (1 - (2 * ((-1 / 2 : ℝ) - (-1)) / 2 - 1) ^ 2))) / 2 := by
    have hsym : ((-1 : ℝ) + 2 - (-1 / 2)) / 2 = 1 - ((-1 / 2 : ℝ) - (-1)) / 2 := by norm_num
    rw [hsym, smoothTransition_symm]
    have harg : ((-1 / 2 : ℝ) - (-1)) / 2 = ((2 * ((-1 / 2 : ℝ) - (-1)) / 2 - 1) + 1) / 2 := by
      norm_num
    rw [harg, smoothTransition_midpoint_eq_half_one_add_tanh (by norm_num) (by norm_num)]
  linarith

end SmoothPlateauCutoff

end Real
