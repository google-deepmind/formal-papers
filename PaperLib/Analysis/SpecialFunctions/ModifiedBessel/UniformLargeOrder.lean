/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.I

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Debye Uniform Large-Order Asymptotic Bounds for `Real.besselI`

This file develops the uniform large-order Debye asymptotic bounds for `Real.besselI ν (ν * z)` on
any compact positive interval `Set.Icc a b` (`0 < a`, `a ≤ b`) as `ν → ∞`.

Starting from Poisson's integral representation (`Real.besselI_eq_poisson_integral`), we factor
the integrand around the exact saddle point `s₀(z) = z / (1 + √(1 + z ^ 2)) ∈ (0, 1)` of the
Debye phase `ψ_z(s) = z * s + log (1 - s ^ 2)`, establish global (`ψ_z''(s) ≤ -2`) and uniform
local (`ψ_z''(s) ≥ -K(a, b)`) quadratic bounds, combine them with continuous Stirling estimates
(`Real.sqrt_two_pi_mul_rpow_lt_Gamma`, `Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp`), the Gaussian
integral, and the arcsine integral `∫_{-1}^1 (1 - s ^ 2) ^ (-1 / 2) = π`, and deduce matching
uniform lower, upper, and logarithmic bounds together with explicit evaluations and sharpness
results.

## Main declarations

* `Real.besselIDebyeEta`, `Real.besselIDebyeEta_def`, `Real.hasDerivAt_besselIDebyeEta`,
  `Real.deriv_besselIDebyeEta`, `Real.strictMonoOn_besselIDebyeEta`,
  `Real.besselIDebyeEta_one`, `Real.besselIDebyeEta_one_pos`,
  `Real.tendsto_besselIDebyeEta_nhdsGT_zero`, `Real.tendsto_besselIDebyeEta_atTop`:
  the Debye large-order exponent `η(z) = √(1 + z ^ 2) + log (z / (1 + √(1 + z ^ 2)))`, its
  derivative `√(1 + z ^ 2) / z`, strict monotonicity on `(0, ∞)`, value at `1`, and endpoint
  limits.
* `Real.exists_const_mul_le_besselI_mul`: uniform Debye lower bound
  `(c / √ν) * exp (ν * besselIDebyeEta z) ≤ besselI ν (ν * z)` for `1 ≤ ν` and `z ∈ Icc a b`.
* `Real.exists_besselI_mul_le_const_mul`: uniform Debye upper bound
  `besselI ν (ν * z) ≤ (C / √ν) * exp (ν * besselIDebyeEta z)` for `1 ≤ ν` and `z ∈ Icc a b`.
* `Real.exists_abs_log_besselI_mul_sub_le`: uniform logarithmic Debye asymptotic bound
  `|log (besselI ν (ν * z)) - ν * besselIDebyeEta z| ≤ C * log ν` for `2 ≤ ν` and `z ∈ Icc a b`.
* `Real.besselI_one_half_half_eq`, `Real.not_exists_const_mul_le_besselI_neg_three_halves`,
  `Real.not_exists_const_mul_exp_le_besselI_mul_one`: explicit evaluation at `ν = 1 / 2, z = 1`
  and sharpness results for the positive-order hypothesis and the `1 / √ν` prefactor.

## References

* Adeel Mahmood, Aaron B. Wagner, *Channel Coding for Gaussian Channels With Mean and Variance
  Constraints*, arXiv:2501.10953 (2025) (source licensed under CC BY 4.0).
-/

open Filter MeasureTheory Set Topology

namespace Real

/-! ### Debye large-order exponent `besselIDebyeEta` -/

/-- The Debye large-order exponent `η(z) = √(1 + z ^ 2) + log (z / (1 + √(1 + z ^ 2)))`
governing the exponential growth of `besselI ν (ν * z)` as `ν → ∞` for `z > 0`. -/
@[expose, pp_nodot]
public noncomputable def besselIDebyeEta (z : ℝ) : ℝ :=
  √(1 + z ^ 2) + log (z / (1 + √(1 + z ^ 2)))

/-- Unfolds `Real.besselIDebyeEta` to `√(1 + z ^ 2) + log (z / (1 + √(1 + z ^ 2)))`. -/
public theorem besselIDebyeEta_def (z : ℝ) :
    besselIDebyeEta z = √(1 + z ^ 2) + log (z / (1 + √(1 + z ^ 2))) := rfl

/-- For every `0 < z`, `Real.besselIDebyeEta` is differentiable at `z` with derivative
`√(1 + z ^ 2) / z`. -/
public theorem hasDerivAt_besselIDebyeEta {z : ℝ} (hz : 0 < z) :
    HasDerivAt besselIDebyeEta (√(1 + z ^ 2) / z) z := by
  have h1z_pos : 0 < 1 + z ^ 2 := by positivity
  set r : ℝ := √(1 + z ^ 2)
  have hr_pos : 0 < r := sqrt_pos.mpr h1z_pos
  have hr_sq : r ^ 2 = 1 + z ^ 2 := sq_sqrt h1z_pos.le
  have h1r_pos : 0 < 1 + r := by positivity
  have hr_deriv : HasDerivAt (fun t : ℝ ↦ √(1 + t ^ 2)) (z / r) z := by
    have hsq : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * z) z := by
      simpa using (hasDerivAt_pow 2 z).const_add (1 : ℝ)
    exact (hsq.sqrt h1z_pos.ne').congr_deriv (by
      change 2 * z / (2 * r) = z / r
      field_simp [hr_pos.ne'])
  have hq_deriv : HasDerivAt (fun t : ℝ ↦ t / (1 + √(1 + t ^ 2)))
      ((1 * (1 + r) - z * (z / r)) / (1 + r) ^ 2) z :=
    (hasDerivAt_id z).div (hr_deriv.const_add 1) h1r_pos.ne'
  have hlog_deriv : HasDerivAt (fun t : ℝ ↦ log (t / (1 + √(1 + t ^ 2))))
      (((1 * (1 + r) - z * (z / r)) / (1 + r) ^ 2) / (z / (1 + r))) z :=
    hq_deriv.log (div_pos hz h1r_pos).ne'
  refine (hr_deriv.add hlog_deriv).congr_deriv ?_
  have hz_ne : z ≠ 0 := hz.ne'
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have h1r_ne : 1 + r ≠ 0 := h1r_pos.ne'
  field_simp [hz_ne, hr_ne, h1r_ne]
  rw [show z ^ 2 = r ^ 2 - 1 by linarith [hr_sq]]
  ring

/-- For every `0 < z`, `deriv Real.besselIDebyeEta z = √(1 + z ^ 2) / z`. -/
public theorem deriv_besselIDebyeEta {z : ℝ} (hz : 0 < z) :
    deriv besselIDebyeEta z = √(1 + z ^ 2) / z :=
  (hasDerivAt_besselIDebyeEta hz).deriv

/-- `Real.besselIDebyeEta` is strictly increasing on `(0, ∞)`. -/
public theorem strictMonoOn_besselIDebyeEta : StrictMonoOn besselIDebyeEta (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun z hz ↦ (hasDerivAt_besselIDebyeEta hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ ?_)
  rw [interior_Ioi, mem_Ioi] at hz
  rw [deriv_besselIDebyeEta hz]
  positivity

/-- Exact value of `Real.besselIDebyeEta` at `z = 1`: `√2 - log (1 + √2)`. -/
public theorem besselIDebyeEta_one : besselIDebyeEta 1 = √2 - log (1 + √2) := by
  rw [besselIDebyeEta_def, one_pow, one_add_one_eq_two, one_div, log_inv]
  ring

/-- `Real.besselIDebyeEta 1` is strictly positive. -/
public theorem besselIDebyeEta_one_pos : 0 < besselIDebyeEta 1 := by
  rw [besselIDebyeEta_one]
  have hsqrt2_gt : (1 : ℝ) < √2 := lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt2_lt : √2 < 3 / 2 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hexp_gt : (5 / 2 : ℝ) < exp 1 := lt_trans (by norm_num) exp_one_gt_d9
  have hlog_lt : log (1 + √2) < 1 := by
    have h1 : log (1 + √2) < log (exp 1) :=
      log_lt_log (by linarith [sqrt_nonneg 2]) (by linarith)
    rwa [log_exp] at h1
  linarith

/-- Right limit at `0`: `Real.besselIDebyeEta z → -∞` as `z → 0⁺`. -/
public theorem tendsto_besselIDebyeEta_nhdsGT_zero :
    Tendsto besselIDebyeEta (𝓝[>] 0) atBot := by
  have hdiv : Tendsto (fun z : ℝ ↦ z / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_nhdsWithin_of_forall fun z (hz : 0 < z) ↦ half_pos hz)
    simpa using ((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun z : ℝ ↦ 2 + log (z / 2)) (𝓝[>] 0) atBot :=
    tendsto_atBot_add_const_left (𝓝[>] 0) 2 (tendsto_log_nhdsGT_zero.comp hdiv)
  refine tendsto_atBot_mono' (𝓝[>] 0) ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z hz
  rw [besselIDebyeEta_def]
  have hsqrt : √(1 + z ^ 2) ≤ 1 + z := (sqrt_le_left (by linarith [hz.1])).mpr (by nlinarith [hz.1])
  have hden : (2 : ℝ) ≤ 1 + √(1 + z ^ 2) := by
    have : (1 : ℝ) ≤ √(1 + z ^ 2) := one_le_sqrt.mpr (by linarith [sq_nonneg z])
    linarith
  have hlog : log (z / (1 + √(1 + z ^ 2))) ≤ log (z / 2) :=
    log_le_log (div_pos hz.1 (by positivity)) (div_le_div_of_nonneg_left hz.1.le two_pos hden)
  linarith [hz.2]

/-- Large-argument limit: `Real.besselIDebyeEta z → +∞` as `z → +∞`. -/
public theorem tendsto_besselIDebyeEta_atTop :
    Tendsto besselIDebyeEta atTop atTop := by
  have hlim : Tendsto (fun z : ℝ ↦ z - log 3) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-log 3) tendsto_id
  refine tendsto_atTop_mono' atTop ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with z (hz : 1 ≤ z)
  rw [besselIDebyeEta_def]
  have hz_pos : 0 < z := by linarith
  have hz_le : z ≤ √(1 + z ^ 2) := le_sqrt_of_sq_le (by linarith)
  have hsqrt_le : √(1 + z ^ 2) ≤ 1 + z := (sqrt_le_left (by positivity)).mpr (by nlinarith)
  have hden_le : 1 + √(1 + z ^ 2) ≤ 3 * z := by linarith
  have harg : (1 / 3 : ℝ) ≤ z / (1 + √(1 + z ^ 2)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hlog : -log 3 ≤ log (z / (1 + √(1 + z ^ 2))) := by
    rw [← log_inv, show (3 : ℝ)⁻¹ = 1 / 3 by norm_num]
    exact log_le_log (by positivity) harg
  linarith

/-! ### Saddle-point phase analysis and Stirling prefactor bounds -/

private lemma le_at_critical_of_deriv_antitoneOn {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (hf'_anti : AntitoneOn f' D)
    {s₀ : ℝ} (hs₀ : s₀ ∈ D) (hf'₀ : f' s₀ = 0) {s : ℝ} (hs : s ∈ D) :
    f s ≤ f s₀ := by
  rcases le_total s s₀ with hle | hle
  · have hmono : MonotoneOn f (Icc s s₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc s s₀)
        (fun x hx ↦ (hf x (hD.ordConnected.out hs hs₀ hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hf x (hD.ordConnected.out hs hs₀
          (interior_subset hx))).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ ?_)
      have hxD : x ∈ D := hD.ordConnected.out hs hs₀ (interior_subset hx)
      rw [(hf x hxD).deriv, ← hf'₀]
      exact hf'_anti hxD hs₀ (interior_subset hx).2
    exact hmono (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
  · have hanti : AntitoneOn f (Icc s₀ s) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc s₀ s)
        (fun x hx ↦ (hf x (hD.ordConnected.out hs₀ hs hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hf x (hD.ordConnected.out hs₀ hs
          (interior_subset hx))).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ ?_)
      have hxD : x ∈ D := hD.ordConnected.out hs₀ hs (interior_subset hx)
      rw [(hf x hxD).deriv, ← hf'₀]
      exact hf'_anti hs₀ hxD (interior_subset hx).1
    exact hanti (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle

private lemma at_critical_le_of_deriv_monotoneOn {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (hf'_mono : MonotoneOn f' D)
    {s₀ : ℝ} (hs₀ : s₀ ∈ D) (hf'₀ : f' s₀ = 0) {s : ℝ} (hs : s ∈ D) :
    f s₀ ≤ f s := by
  have hneg := le_at_critical_of_deriv_antitoneOn hD
    (f := fun x ↦ -f x) (f' := fun x ↦ -f' x)
    (fun x hx ↦ (hf x hx).neg) (fun x hx y hy hxy ↦ neg_le_neg (hf'_mono hx hy hxy))
    hs₀ (by simp [hf'₀]) hs
  linarith

private noncomputable def debyeSaddle (z : ℝ) : ℝ := z / (1 + √(1 + z ^ 2))

private lemma debyeSaddle_mem_Ioo {z : ℝ} (hz : 0 < z) :
    debyeSaddle z ∈ Ioo (0 : ℝ) 1 := by
  have hz_lt : z < √(1 + z ^ 2) := lt_sqrt_of_sq_lt (by linarith)
  have hden : 0 < 1 + √(1 + z ^ 2) := by positivity
  refine ⟨div_pos hz hden, ?_⟩
  rw [debyeSaddle, div_lt_one hden]
  linarith

private lemma one_sub_debyeSaddle_sq {z : ℝ} :
    1 - debyeSaddle z ^ 2 = 2 / (1 + √(1 + z ^ 2)) := by
  dsimp [debyeSaddle]
  set r : ℝ := √(1 + z ^ 2)
  have hr_pos : 0 < r := sqrt_pos.mpr (by positivity)
  have h1r : 1 + r ≠ 0 := by positivity
  have hrsq : r ^ 2 = 1 + z ^ 2 := sq_sqrt (by positivity)
  field_simp [h1r]
  rw [show z ^ 2 = r ^ 2 - 1 by linarith [hrsq]]
  ring

private lemma debyePhase_at_saddle_identity {z : ℝ} (hz : 0 < z) :
    z / 2 * exp (z * debyeSaddle z + log (1 - debyeSaddle z ^ 2)) =
      exp (besselIDebyeEta z - 1) := by
  set r : ℝ := √(1 + z ^ 2)
  have hr_pos : 0 < r := sqrt_pos.mpr (by positivity)
  have hrsq : r ^ 2 = 1 + z ^ 2 := sq_sqrt (by positivity)
  have h1r_pos : 0 < 1 + r := by positivity
  have hzs0 : z * debyeSaddle z = r - 1 := by
    dsimp [debyeSaddle]
    change z * (z / (1 + r)) = r - 1
    field_simp [h1r_pos.ne']
    rw [show z ^ 2 = r ^ 2 - 1 by linarith [hrsq]]
    ring
  rw [hzs0, one_sub_debyeSaddle_sq, exp_add, exp_log (by positivity),
    besselIDebyeEta_def, show √(1 + z ^ 2) + log (z / (1 + r)) - 1 = (r - 1) + log (z / (1 + r))
      by ring,
    exp_add, exp_log (div_pos hz h1r_pos)]
  ring

private lemma hasDerivAt_debyePhase (z : ℝ) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ z * t + log (1 - t ^ 2)) (z - 2 * s / (1 - s ^ 2)) s := by
  have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have h1 : HasDerivAt (fun t : ℝ ↦ z * t) z s := by
    simpa using (hasDerivAt_id s).const_mul z
  have h2 : HasDerivAt (fun t : ℝ ↦ log (1 - t ^ 2)) (-2 * s / (1 - s ^ 2)) s := by
    have hp : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * s) s := by
      simpa using ((hasDerivAt_pow 2 s).const_sub (1 : ℝ)).congr_deriv (by ring)
    exact hp.log h1s.ne'
  exact (h1.add h2).congr_deriv (by ring)

private lemma hasDerivAt_debyePhaseDeriv (z : ℝ) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ z - 2 * t / (1 - t ^ 2))
      (-(2 * (1 + s ^ 2) / (1 - s ^ 2) ^ 2)) s := by
  have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hq : HasDerivAt (fun t : ℝ ↦ 2 * t / (1 - t ^ 2))
      ((2 * (1 - s ^ 2) - 2 * s * (-2 * s)) / (1 - s ^ 2) ^ 2) s := by
    have hn : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 s := by
      simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
    have hd : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * s) s := by
      simpa using ((hasDerivAt_pow 2 s).const_sub (1 : ℝ)).congr_deriv (by ring)
    exact hn.div hd h1s.ne'
  refine ((hasDerivAt_const s z).sub hq).congr_deriv ?_
  field_simp [h1s.ne']
  ring

private lemma debyePhase_sub_le_neg_sq {z : ℝ} (hz : 0 < z) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    (z * s + log (1 - s ^ 2)) -
        (z * debyeSaddle z + log (1 - debyeSaddle z ^ 2)) ≤ -(s - debyeSaddle z) ^ 2 := by
  set s₀ : ℝ := debyeSaddle z
  have hs₀ : s₀ ∈ Ioo (-1 : ℝ) 1 := by
    have h := debyeSaddle_mem_Ioo hz
    exact ⟨by linarith [h.1], h.2⟩
  let g : ℝ → ℝ := fun t ↦ z * t + log (1 - t ^ 2) + (t - s₀) ^ 2
  let g' : ℝ → ℝ := fun t ↦ z - 2 * t / (1 - t ^ 2) + 2 * (t - s₀)
  have hg : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hq : HasDerivAt (fun u : ℝ ↦ (u - s₀) ^ 2) (2 * (t - s₀)) t := by
      convert ((hasDerivAt_id' t).sub_const s₀).pow 2 using 1
      ring
    exact (hasDerivAt_debyePhase z ht).add hq
  have hg'_anti : AntitoneOn g' (Ioo (-1 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo (-1) 1)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · have hlin : HasDerivAt (fun u : ℝ ↦ 2 * (u - s₀)) 2 t := by
        simpa using ((hasDerivAt_id' t).sub_const s₀).const_mul (2 : ℝ)
      exact ((hasDerivAt_debyePhaseDeriv z ht).add hlin).continuousAt.continuousWithinAt
    · rw [interior_Ioo] at ht
      have hlin : HasDerivAt (fun u : ℝ ↦ 2 * (u - s₀)) 2 t := by
        simpa using ((hasDerivAt_id' t).sub_const s₀).const_mul (2 : ℝ)
      exact ((hasDerivAt_debyePhaseDeriv z ht).add hlin).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo] at ht
      have hlin : HasDerivAt (fun u : ℝ ↦ 2 * (u - s₀)) 2 t := by
        simpa using ((hasDerivAt_id' t).sub_const s₀).const_mul (2 : ℝ)
      have hg'_hd : HasDerivAt g' (-(2 * (1 + t ^ 2) / (1 - t ^ 2) ^ 2) + 2) t :=
        (hasDerivAt_debyePhaseDeriv z ht).add hlin
      rw [hg'_hd.deriv]
      have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have h1t_le : 1 - t ^ 2 ≤ 1 := by linarith [sq_nonneg t]
      have hsq_le : (1 - t ^ 2) ^ 2 ≤ 1 + t ^ 2 := by
        nlinarith [sq_nonneg t]
      have hratio : 1 ≤ (1 + t ^ 2) / (1 - t ^ 2) ^ 2 :=
        (one_le_div (sq_pos_of_pos h1t)).mpr hsq_le
      have hratio2 : 2 ≤ 2 * (1 + t ^ 2) / (1 - t ^ 2) ^ 2 := by
        rw [mul_div_assoc]
        linarith
      linarith
  have hg'₀ : g' s₀ = 0 := by
    dsimp [g', s₀]
    rw [one_sub_debyeSaddle_sq, debyeSaddle]
    have hden : 0 < 1 + √(1 + z ^ 2) := by positivity
    field_simp [hden.ne']
    ring
  have hle := le_at_critical_of_deriv_antitoneOn (convex_Ioo (-1) 1) hg hg'_anti hs₀ hg'₀ hs
  dsimp [g] at hle
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hle
  linarith

private lemma debyeSaddle_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    debyeSaddle x ≤ debyeSaddle y := by
  dsimp [debyeSaddle]
  have hy : 0 < y := hx.trans_le hxy
  have hx_den : 0 < 1 + √(1 + x ^ 2) := by positivity
  have hy_den : 0 < 1 + √(1 + y ^ 2) := by positivity
  rw [div_le_div_iff₀ hx_den hy_den]
  have hsq : x * √(1 + y ^ 2) ≤ y * √(1 + x ^ 2) := by
    have hx_eq : √(x ^ 2 * (1 + y ^ 2)) = x * √(1 + y ^ 2) := by
      rw [sqrt_mul (sq_nonneg x), sqrt_sq hx.le]
    have hy_eq : √(y ^ 2 * (1 + x ^ 2)) = y * √(1 + x ^ 2) := by
      rw [sqrt_mul (sq_nonneg y), sqrt_sq hy.le]
    rw [← hx_eq, ← hy_eq]
    refine sqrt_le_sqrt ?_
    have hxy_sq : x ^ 2 ≤ y ^ 2 := by nlinarith
    linarith [show x ^ 2 * (1 + y ^ 2) = x ^ 2 + x ^ 2 * y ^ 2 by ring,
      show y ^ 2 * (1 + x ^ 2) = y ^ 2 + x ^ 2 * y ^ 2 by ring]
  linarith

private noncomputable def debyeDelta (a b : ℝ) : ℝ :=
  min (debyeSaddle a) (1 - debyeSaddle b) / 2

private lemma debyeDelta_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : 0 < debyeDelta a b := by
  dsimp [debyeDelta]
  have hb : 0 < b := ha.trans_le hab
  have ha_mem := debyeSaddle_mem_Ioo ha
  have hb_mem := debyeSaddle_mem_Ioo hb
  exact half_pos (lt_min ha_mem.1 (sub_pos.mpr hb_mem.2))

private lemma debyeSaddle_nhd_subset {a b z : ℝ} (ha : 0 < a) (hz : z ∈ Icc a b) :
    Icc (debyeSaddle z - debyeDelta a b) (debyeSaddle z + debyeDelta a b) ⊆
      Icc (debyeDelta a b) (1 - debyeDelta a b) := by
  have hz_pos : 0 < z := ha.trans_le hz.1
  have hla : debyeSaddle a ≤ debyeSaddle z := debyeSaddle_mono ha hz.1
  have hlb : debyeSaddle z ≤ debyeSaddle b := debyeSaddle_mono hz_pos hz.2
  have hs_lo : 2 * debyeDelta a b ≤ debyeSaddle z := by
    have hmin : min (debyeSaddle a) (1 - debyeSaddle b) ≤ debyeSaddle a := min_le_left _ _
    dsimp [debyeDelta]
    linarith
  have hs_hi : debyeSaddle z ≤ 1 - 2 * debyeDelta a b := by
    have hmin : min (debyeSaddle a) (1 - debyeSaddle b) ≤ 1 - debyeSaddle b := min_le_right _ _
    have h1 : 2 * debyeDelta a b ≤ 1 - debyeSaddle b := by
      dsimp [debyeDelta]
      linarith
    linarith
  intro s hs
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

private lemma debyePhase_sub_ge_neg_quad {a b z : ℝ} (ha : 0 < a) (hab : a ≤ b) (hz : z ∈ Icc a b)
    {s : ℝ} (hs : s ∈ Icc (debyeSaddle z - debyeDelta a b) (debyeSaddle z + debyeDelta a b)) :
    -(2 / debyeDelta a b ^ 2) * (s - debyeSaddle z) ^ 2 ≤
      (z * s + log (1 - s ^ 2)) - (z * debyeSaddle z + log (1 - debyeSaddle z ^ 2)) := by
  set δ₀ : ℝ := debyeDelta a b
  set K : ℝ := 4 / δ₀ ^ 2
  set s₀ : ℝ := debyeSaddle z
  have hδ₀_pos : 0 < δ₀ := debyeDelta_pos ha hab
  have hsub := debyeSaddle_nhd_subset ha hz
  have hsub_Ioo : Icc (s₀ - δ₀) (s₀ + δ₀) ⊆ Ioo (-1 : ℝ) 1 := fun t ht ↦ by
    have ht' := hsub ht
    exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  have hs₀ : s₀ ∈ Icc (s₀ - δ₀) (s₀ + δ₀) := ⟨by linarith, by linarith⟩
  let h : ℝ → ℝ := fun t ↦ z * t + log (1 - t ^ 2) + (K / 2) * (t - s₀) ^ 2
  let h' : ℝ → ℝ := fun t ↦ z - 2 * t / (1 - t ^ 2) + K * (t - s₀)
  have hh : ∀ t ∈ Icc (s₀ - δ₀) (s₀ + δ₀), HasDerivAt h (h' t) t := fun t ht ↦ by
    have hq : HasDerivAt (fun u : ℝ ↦ (K / 2) * (u - s₀) ^ 2) (K * (t - s₀)) t := by
      convert (((hasDerivAt_id' t).sub_const s₀).pow 2).const_mul (K / 2) using 1
      ring
    exact (hasDerivAt_debyePhase z (hsub_Ioo ht)).add hq
  have hh'_mono : MonotoneOn h' (Icc (s₀ - δ₀) (s₀ + δ₀)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · have hlin : HasDerivAt (fun u : ℝ ↦ K * (u - s₀)) K t := by
        simpa using ((hasDerivAt_id' t).sub_const s₀).const_mul K
      exact ((hasDerivAt_debyePhaseDeriv z (hsub_Ioo ht)).add hlin).continuousAt.continuousWithinAt
    · have htI : t ∈ Icc (s₀ - δ₀) (s₀ + δ₀) := interior_subset ht
      have hlin : HasDerivAt (fun u : ℝ ↦ K * (u - s₀)) K t := by
        simpa using ((hasDerivAt_id' t).sub_const s₀).const_mul K
      exact ((hasDerivAt_debyePhaseDeriv z (hsub_Ioo htI)).add hlin).differentiableAt
        |>.differentiableWithinAt
    · have htI : t ∈ Icc (s₀ - δ₀) (s₀ + δ₀) := interior_subset ht
      have htJ : t ∈ Icc δ₀ (1 - δ₀) := hsub htI
      have hlin : HasDerivAt (fun u : ℝ ↦ K * (u - s₀)) K t := by
        simpa using ((hasDerivAt_id' t).sub_const s₀).const_mul K
      have hh'_hd : HasDerivAt h' (-(2 * (1 + t ^ 2) / (1 - t ^ 2) ^ 2) + K) t :=
        (hasDerivAt_debyePhaseDeriv z (hsub_Ioo htI)).add hlin
      rw [hh'_hd.deriv]
      have ht0 : 0 ≤ t := by linarith [htJ.1]
      have ht1 : t ≤ 1 := by linarith [htJ.2]
      have h1mt : δ₀ ≤ 1 - t := by linarith [htJ.2]
      have h1pt : 1 ≤ 1 + t := by linarith
      have h1t_ge : δ₀ ≤ 1 - t ^ 2 := by
        calc δ₀ = δ₀ * 1 := (mul_one _).symm
          _ ≤ (1 - t) * (1 + t) := mul_le_mul h1mt h1pt zero_le_one (by linarith)
          _ = 1 - t ^ 2 := by ring
      have h1t_sq : δ₀ ^ 2 ≤ (1 - t ^ 2) ^ 2 := by nlinarith
      have hnum_le : 2 * (1 + t ^ 2) ≤ 4 := by nlinarith
      have hfrac_le : 2 * (1 + t ^ 2) / (1 - t ^ 2) ^ 2 ≤ K := by
        dsimp [K]
        exact div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos hδ₀_pos) h1t_sq
      linarith
  have hh'₀ : h' s₀ = 0 := by
    dsimp [h', s₀]
    rw [one_sub_debyeSaddle_sq, debyeSaddle]
    have hden : 0 < 1 + √(1 + z ^ 2) := by positivity
    field_simp [hden.ne']
    ring
  have hge := at_critical_le_of_deriv_monotoneOn (convex_Icc _ _) hh hh'_mono hs₀ hh'₀ hs
  dsimp [h, K] at hge
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero] at hge
  have hcoef : 4 / δ₀ ^ 2 / 2 = 2 / δ₀ ^ 2 := by ring
  have hneg : -(2 / δ₀ ^ 2) * (s - s₀) ^ 2 = -(2 / δ₀ ^ 2 * (s - s₀) ^ 2) := by ring
  rw [hcoef] at hge
  linarith

private lemma stirling_poisson_prefactor_bounds {ν : ℝ} (hν : 1 ≤ ν) :
    exp (-1 / 18) / (√2 * π) ≤ ν ^ ν * exp (-ν) / (Gamma (ν + 1 / 2) * √π) ∧
      ν ^ ν * exp (-ν) / (Gamma (ν + 1 / 2) * √π) ≤ exp (1 / 6) / (√2 * π) := by
  have hν_pos : 0 < ν := by linarith
  have ht_pos : 0 < ν + 1 / 2 := by positivity
  have hG_pos : 0 < Gamma (ν + 1 / 2) := Gamma_pos_of_pos ht_pos
  have hst_lo := sqrt_two_pi_mul_rpow_lt_Gamma ht_pos
  have hst_hi := Gamma_lt_sqrt_two_pi_mul_rpow_exp ht_pos
  rw [show ν + 1 / 2 - 1 / 2 = ν by ring] at hst_lo hst_hi
  have hlog_u : 1 / (2 * ν + 1) ≤ log (1 + 1 / (2 * ν)) ∧
      log (1 + 1 / (2 * ν)) ≤ 1 / (2 * ν) := by
    have hpos : 0 < 1 + 1 / (2 * ν) := by positivity
    have hhi := log_le_sub_one_of_pos hpos
    have hlo_inv := log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [log_inv] at hlo_inv
    have hinv_eq : 1 - (1 + 1 / (2 * ν))⁻¹ = 1 / (2 * ν + 1) := by
      field_simp [hν_pos.ne']
      ring
    exact ⟨by linarith, by linarith⟩
  have hmul_log : 1 / 3 ≤ ν * log (1 + 1 / (2 * ν)) ∧
      ν * log (1 + 1 / (2 * ν)) ≤ 1 / 2 := by
    refine ⟨?_, ?_⟩
    · have h13 : (1 / 3 : ℝ) ≤ ν / (2 * ν + 1) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      calc (1 / 3 : ℝ) ≤ ν * (1 / (2 * ν + 1)) := by simpa [div_eq_mul_inv] using h13
        _ ≤ ν * log (1 + 1 / (2 * ν)) := mul_le_mul_of_nonneg_left hlog_u.1 hν_pos.le
    · calc ν * log (1 + 1 / (2 * ν)) ≤ ν * (1 / (2 * ν)) :=
            mul_le_mul_of_nonneg_left hlog_u.2 hν_pos.le
        _ = 1 / 2 := by field_simp [hν_pos.ne']
  have hratio_eq : ν ^ ν * exp (-ν) / ((ν + 1 / 2) ^ ν * exp (-(ν + 1 / 2))) =
      exp (1 / 2 - ν * log (1 + 1 / (2 * ν))) := by
    have hrpow : ν ^ ν / (ν + 1 / 2) ^ ν = exp (- (ν * log (1 + 1 / (2 * ν)))) := by
      rw [← div_rpow hν_pos.le ht_pos.le, rpow_def_of_pos (div_pos hν_pos ht_pos)]
      have hdiv : ν / (ν + 1 / 2) = (1 + 1 / (2 * ν))⁻¹ := by
        field_simp [hν_pos.ne', ht_pos.ne']
      rw [hdiv, log_inv]
      congr 1
      ring
    rw [show ν ^ ν * exp (-ν) / ((ν + 1 / 2) ^ ν * exp (-(ν + 1 / 2))) =
        (ν ^ ν / (ν + 1 / 2) ^ ν) * (exp (-ν) / exp (-(ν + 1 / 2))) by ring,
      hrpow, ← exp_sub, ← exp_add]
    congr 1
    ring
  have hratio_bounds : 1 ≤ ν ^ ν * exp (-ν) / ((ν + 1 / 2) ^ ν * exp (-(ν + 1 / 2))) ∧
      ν ^ ν * exp (-ν) / ((ν + 1 / 2) ^ ν * exp (-(ν + 1 / 2))) ≤ exp (1 / 6) := by
    rw [hratio_eq]
    exact ⟨one_le_exp_iff.mpr (by linarith), exp_le_exp.mpr (by linarith)⟩
  have hsqrt_id : √(2 * π) * √π = √2 * π := by
    rw [sqrt_mul zero_le_two, mul_assoc, mul_self_sqrt pi_pos.le]
  have hfac_eq : ν ^ ν * exp (-ν) / (Gamma (ν + 1 / 2) * √π) =
      (((ν + 1 / 2) ^ ν * exp (-(ν + 1 / 2))) / Gamma (ν + 1 / 2)) *
        (ν ^ ν * exp (-ν) / ((ν + 1 / 2) ^ ν * exp (-(ν + 1 / 2)))) / √π := by
    have h1 : (ν + 1 / 2) ^ ν * exp (-(ν + 1 / 2)) ≠ 0 := by positivity
    field_simp [h1, hG_pos.ne', (sqrt_pos.mpr pi_pos).ne']
  have hgam_lo : exp (-1 / 18) / √(2 * π) ≤
      ((ν + 1 / 2) ^ ν * exp (-(ν + 1 / 2))) / Gamma (ν + 1 / 2) := by
    have hGam_le : Gamma (ν + 1 / 2) ≤
        √(2 * π) * (ν + 1 / 2) ^ ν * exp (-(ν + 1 / 2)) * exp (1 / 18) := by
      calc Gamma (ν + 1 / 2)
          ≤ √(2 * π) * (ν + 1 / 2) ^ ν * exp (-(ν + 1 / 2)) * exp (1 / (12 * (ν + 1 / 2))) :=
            hst_hi.le
        _ ≤ √(2 * π) * (ν + 1 / 2) ^ ν * exp (-(ν + 1 / 2)) * exp (1 / 18) := by
            gcongr; linarith
    rw [div_le_div_iff₀ (sqrt_pos.mpr (by positivity)) hG_pos]
    have hmul := mul_le_mul_of_nonneg_left hGam_le (exp_pos (-1 / 18)).le
    have hexp_c : exp (-1 / 18) * exp (1 / 18) = 1 := by
      rw [← exp_add, show (-1 / 18 : ℝ) + 1 / 18 = 0 by ring, exp_zero]
    nlinarith [show exp (-1 / 18) * (√(2 * π) * (ν + 1 / 2) ^ ν * exp (-(ν + 1 / 2)) *
        exp (1 / 18)) =
      (exp (-1 / 18) * exp (1 / 18)) * (√(2 * π) * ((ν + 1 / 2) ^ ν * exp (-(ν + 1 / 2))))
      by ring, hexp_c]
  have hgam_hi : ((ν + 1 / 2) ^ ν * exp (-(ν + 1 / 2))) / Gamma (ν + 1 / 2) ≤ 1 / √(2 * π) := by
    rw [div_le_div_iff₀ hG_pos (sqrt_pos.mpr (by positivity))]
    linarith [hst_lo]
  rw [hfac_eq]
  constructor
  · have h1 : exp (-1 / 18) / √(2 * π) * 1 / √π ≤
        (((ν + 1 / 2) ^ ν * exp (-(ν + 1 / 2))) / Gamma (ν + 1 / 2)) *
          (ν ^ ν * exp (-ν) / ((ν + 1 / 2) ^ ν * exp (-(ν + 1 / 2)))) / √π := by
      gcongr
      exact hratio_bounds.1
    refine le_trans (le_of_eq ?_) h1
    rw [← hsqrt_id]
    field_simp [(sqrt_pos.mpr (by positivity : 0 < 2 * π)).ne', (sqrt_pos.mpr pi_pos).ne']
  · have h2 : (((ν + 1 / 2) ^ ν * exp (-(ν + 1 / 2))) / Gamma (ν + 1 / 2)) *
          (ν ^ ν * exp (-ν) / ((ν + 1 / 2) ^ ν * exp (-(ν + 1 / 2)))) / √π ≤
        1 / √(2 * π) * exp (1 / 6) / √π := by
      gcongr
      exact hratio_bounds.2
    refine h2.trans_eq ?_
    rw [← hsqrt_id]
    field_simp [(sqrt_pos.mpr (by positivity : 0 < 2 * π)).ne', (sqrt_pos.mpr pi_pos).ne']

private lemma besselI_mul_eq_debye_integral {ν z : ℝ} (hν : 1 ≤ ν) (hz : 0 < z) :
    besselI ν (ν * z) =
      (ν ^ ν * exp (-ν) / (Gamma (ν + 1 / 2) * √π)) * exp (ν * besselIDebyeEta z) *
        ∫ s in Ioo (-1 : ℝ) 1,
          exp (ν * ((z * s + log (1 - s ^ 2)) -
            (z * debyeSaddle z + log (1 - debyeSaddle z ^ 2)))) *
            (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) := by
  have hν_pos : 0 < ν := by linarith
  have hx_pos : 0 < ν * z := mul_pos hν_pos hz
  rw [besselI_eq_poisson_integral (by linarith) hx_pos]
  have hsym : ∫ s in (-1 : ℝ)..1, exp (-(ν * z) * s) * (1 - s ^ 2) ^ (ν - 1 / 2) =
      ∫ s in (-1 : ℝ)..1, exp ((ν * z) * s) * (1 - s ^ 2) ^ (ν - 1 / 2) := by
    have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
      (fun s : ℝ ↦ exp ((ν * z) * s) * (1 - s ^ 2) ^ (ν - 1 / 2))
    simpa [neg_sq, mul_neg, neg_mul] using h
  rw [hsym, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo]
  set ψ₀ : ℝ := z * debyeSaddle z + log (1 - debyeSaddle z ^ 2)
  set I : ℝ := ∫ s in Ioo (-1 : ℝ) 1,
    exp (ν * ((z * s + log (1 - s ^ 2)) - ψ₀)) * (1 - s ^ 2) ^ (-(1 / 2 : ℝ))
  have hcongr : ∫ s in Ioo (-1 : ℝ) 1, exp ((ν * z) * s) * (1 - s ^ 2) ^ (ν - 1 / 2) =
      exp (ν * ψ₀) * I := by
    dsimp [I]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hrpow : (1 - s ^ 2) ^ (ν - 1 / 2) =
        exp (ν * log (1 - s ^ 2)) * (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) := by
      rw [show ν - 1 / 2 = ν + -(1 / 2 : ℝ) by ring, rpow_add h1s, rpow_def_of_pos h1s,
        mul_comm (log (1 - s ^ 2)) ν]
    rw [hrpow, ← mul_assoc, ← exp_add, ← mul_assoc, ← exp_add]
    congr 2
    ring
  have hpref : (ν * z / 2) ^ ν * exp (ν * ψ₀) =
      ν ^ ν * exp (-ν) * exp (ν * besselIDebyeEta z) := by
    have hzs : (ν * z / 2) ^ ν = ν ^ ν * (z / 2) ^ ν := by
      rw [show ν * z / 2 = ν * (z / 2) by ring, mul_rpow hν_pos.le (half_pos hz).le]
    have hexp_ψ : exp (ν * ψ₀) = (exp ψ₀) ^ ν := by
      rw [rpow_def_of_pos (exp_pos ψ₀), log_exp, mul_comm]
    have hexp_eta : (z / 2 * exp ψ₀) ^ ν = exp (-ν) * exp (ν * besselIDebyeEta z) := by
      rw [debyePhase_at_saddle_identity hz, rpow_def_of_pos (exp_pos _), log_exp,
        show (besselIDebyeEta z - 1) * ν = -ν + ν * besselIDebyeEta z by ring, exp_add]
    calc (ν * z / 2) ^ ν * exp (ν * ψ₀)
        = ν ^ ν * ((z / 2) ^ ν * (exp ψ₀) ^ ν) := by rw [hzs, hexp_ψ]; ring
      _ = ν ^ ν * ((z / 2 * exp ψ₀) ^ ν) := by
          rw [mul_rpow (half_pos hz).le (exp_pos ψ₀).le]
      _ = ν ^ ν * exp (-ν) * exp (ν * besselIDebyeEta z) := by
          rw [hexp_eta]; ring
  rw [hcongr]
  calc (ν * z / 2) ^ ν / (Gamma (ν + 1 / 2) * √π) * (exp (ν * ψ₀) * I)
      = ((ν * z / 2) ^ ν * exp (ν * ψ₀) / (Gamma (ν + 1 / 2) * √π)) * I := by ring
    _ = (ν ^ ν * exp (-ν) / (Gamma (ν + 1 / 2) * √π)) * exp (ν * besselIDebyeEta z) * I := by
        rw [hpref]; ring

private lemma integrableOn_debye_integrand {ν : ℝ} (hν : 1 ≤ ν) (z : ℝ) :
    IntegrableOn (fun s : ℝ ↦
      exp (ν * ((z * s + log (1 - s ^ 2)) -
        (z * debyeSaddle z + log (1 - debyeSaddle z ^ 2)))) *
        (1 - s ^ 2) ^ (-(1 / 2 : ℝ))) (Ioo (-1) 1) := by
  have hint := intervalIntegrable_poissonBesselI (ν := ν) (by linarith) (-(ν * z))
  have hint_Ioo : IntegrableOn
      (fun s : ℝ ↦ exp ((ν * z) * s) * (1 - s ^ 2) ^ (ν - 1 / 2)) (Ioo (-1) 1) := by
    have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).1 hint
    exact h.congr_fun (fun s _ ↦ by rw [neg_neg]) measurableSet_Ioo
  set ψ₀ : ℝ := z * debyeSaddle z + log (1 - debyeSaddle z ^ 2)
  refine IntegrableOn.congr_fun (hint_Ioo.const_mul (exp (-(ν * ψ₀))))
    (fun s hs ↦ ?_) measurableSet_Ioo
  have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hrpow : (1 - s ^ 2) ^ (ν - 1 / 2) =
      exp (ν * log (1 - s ^ 2)) * (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) := by
    rw [show ν - 1 / 2 = ν + -(1 / 2 : ℝ) by ring, rpow_add h1s, rpow_def_of_pos h1s,
      mul_comm (log (1 - s ^ 2)) ν]
  rw [hrpow, ← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add]
  congr 2
  ring

/-! ### Uniform Debye large-order bounds -/

/-- **Uniform Debye lower bound**: for any compact interval `Set.Icc a b ⊆ (0, ∞)`, there exists
`c > 0` such that `(c / √ν) * exp (ν * besselIDebyeEta z) ≤ besselI ν (ν * z)` for all `1 ≤ ν`
and all `z ∈ Set.Icc a b`. -/
public theorem exists_const_mul_le_besselI_mul {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ c > 0, ∀ ν : ℝ, 1 ≤ ν → ∀ z ∈ Icc a b,
      (c / √ν) * exp (ν * besselIDebyeEta z) ≤ besselI ν (ν * z) := by
  set δ₀ : ℝ := debyeDelta a b
  have hδ₀_pos : 0 < δ₀ := debyeDelta_pos ha hab
  set c : ℝ := exp (-1 / 18) / (√2 * π) * (δ₀ * exp (-2))
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, fun ν hν z hz ↦ ?_⟩
  have hz_pos : 0 < z := ha.trans_le hz.1
  have hν_pos : 0 < ν := by linarith
  have hsqrt_pos : 0 < √ν := sqrt_pos.mpr hν_pos
  have hsqrt_ge : 1 ≤ √ν := one_le_sqrt.mpr hν
  set δ : ℝ := δ₀ / √ν
  have hδ_pos : 0 < δ := div_pos hδ₀_pos hsqrt_pos
  have hδ_le : δ ≤ δ₀ := div_le_self hδ₀_pos.le hsqrt_ge
  set s₀ : ℝ := debyeSaddle z
  have hsub_nhd : Icc s₀ (s₀ + δ) ⊆ Icc (s₀ - δ₀) (s₀ + δ₀) := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsub_Ioo : Icc s₀ (s₀ + δ) ⊆ Ioo (-1 : ℝ) 1 := fun s hs ↦ by
    have h1 := debyeSaddle_nhd_subset ha hz (hsub_nhd hs)
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  let integrand : ℝ → ℝ := fun s ↦
    exp (ν * ((z * s + log (1 - s ^ 2)) - (z * s₀ + log (1 - s₀ ^ 2)))) *
      (1 - s ^ 2) ^ (-(1 / 2 : ℝ))
  have hint_full : IntegrableOn integrand (Ioo (-1) 1) := integrableOn_debye_integrand hν z
  have hint_sub : IntegrableOn integrand (Icc s₀ (s₀ + δ)) := hint_full.mono_set hsub_Ioo
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ exp (-2)) (Icc s₀ (s₀ + δ)) :=
    integrableOn_const (by simp [Real.volume_Icc])
  have hlower_on : ∀ s ∈ Icc s₀ (s₀ + δ), exp (-2) ≤ integrand s := fun s hs ↦ by
    have hphase := debyePhase_sub_ge_neg_quad ha hab hz (hsub_nhd hs)
    have hs_sq : (s - s₀) ^ 2 ≤ δ ^ 2 := by
      have h1 : 0 ≤ s - s₀ := by linarith [hs.1]
      have h2 : s - s₀ ≤ δ := by linarith [hs.2]
      nlinarith
    have hνδ : ν * δ ^ 2 = δ₀ ^ 2 := by
      dsimp [δ]
      rw [div_pow, sq_sqrt hν_pos.le]
      field_simp [hν_pos.ne']
    have hexp_ge : -2 ≤ ν * ((z * s + log (1 - s ^ 2)) - (z * s₀ + log (1 - s₀ ^ 2))) := by
      calc (-2 : ℝ) = -(2 / δ₀ ^ 2) * δ₀ ^ 2 := by field_simp [hδ₀_pos.ne']
        _ = -(ν * (2 / δ₀ ^ 2 * δ ^ 2)) := by rw [← hνδ]; ring
        _ ≤ -(ν * (2 / δ₀ ^ 2 * (s - s₀) ^ 2)) := neg_le_neg (by gcongr)
        _ = ν * (-(2 / δ₀ ^ 2) * (s - s₀) ^ 2) := by ring
        _ ≤ ν * ((z * s + log (1 - s ^ 2)) - (z * s₀ + log (1 - s₀ ^ 2))) :=
            mul_le_mul_of_nonneg_left hphase hν_pos.le
    have hs_Ioo := hsub_Ioo hs
    have h1s_pos : 0 < 1 - s ^ 2 := by nlinarith [hs_Ioo.1, hs_Ioo.2]
    have h1s_le : 1 - s ^ 2 ≤ 1 := by linarith [sq_nonneg s]
    have hrpow_ge : 1 ≤ (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) :=
      one_le_rpow_of_pos_of_le_one_of_nonpos h1s_pos h1s_le (by norm_num)
    calc exp (-2)
        = exp (-2) * 1 := (mul_one _).symm
      _ ≤ integrand s := mul_le_mul (exp_le_exp.mpr hexp_ge) hrpow_ge zero_le_one (exp_pos _).le
  have hint_lower : δ * exp (-2) ≤ ∫ s in Ioo (-1 : ℝ) 1, integrand s := by
    calc δ * exp (-2)
        = ∫ _ in Icc s₀ (s₀ + δ), exp (-2) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
            show s₀ + δ - s₀ = δ by ring, ENNReal.toReal_ofReal hδ_pos.le]
      _ ≤ ∫ s in Icc s₀ (s₀ + δ), integrand s :=
          setIntegral_mono_on hconst_int hint_sub measurableSet_Icc hlower_on
      _ ≤ ∫ s in Ioo (-1 : ℝ) 1, integrand s := by
          refine setIntegral_mono_set hint_full ?_ hsub_Ioo.eventuallySubset
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
          exact mul_nonneg (exp_pos _).le (rpow_nonneg h1s _)
  have hpref := (stirling_poisson_prefactor_bounds hν).1
  have hfac_eq := besselI_mul_eq_debye_integral hν hz_pos
  have hexp_pos : 0 < exp (ν * besselIDebyeEta z) := exp_pos _
  have hpref_pos : 0 < exp (-1 / 18) / (√2 * π) := by positivity
  calc (c / √ν) * exp (ν * besselIDebyeEta z)
      = (exp (-1 / 18) / (√2 * π)) * exp (ν * besselIDebyeEta z) * (δ * exp (-2)) := by
          dsimp [c, δ]; ring
    _ ≤ (ν ^ ν * exp (-ν) / (Gamma (ν + 1 / 2) * √π)) * exp (ν * besselIDebyeEta z) *
          ∫ s in Ioo (-1 : ℝ) 1, integrand s := by
          gcongr
    _ = besselI ν (ν * z) := hfac_eq.symm

/-- **Uniform Debye upper bound**: for any compact interval `Set.Icc a b ⊆ (0, ∞)`, there exists
`C > 0` such that `besselI ν (ν * z) ≤ (C / √ν) * exp (ν * besselIDebyeEta z)` for all `1 ≤ ν`
and all `z ∈ Set.Icc a b`. -/
public theorem exists_besselI_mul_le_const_mul {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C > 0, ∀ ν : ℝ, 1 ≤ ν → ∀ z ∈ Icc a b,
      besselI ν (ν * z) ≤ (C / √ν) * exp (ν * besselIDebyeEta z) := by
  set δ₀ : ℝ := debyeDelta a b
  have hδ₀_pos : 0 < δ₀ := debyeDelta_pos ha hab
  set C : ℝ := exp (1 / 6) / (√2 * π) * (δ₀ ^ (-(1 / 2 : ℝ)) * √π + π / (2 * δ₀))
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun ν hν z hz ↦ ?_⟩
  have hz_pos : 0 < z := ha.trans_le hz.1
  have hν_pos : 0 < ν := by linarith
  have hsqrt_pos : 0 < √ν := sqrt_pos.mpr hν_pos
  set s₀ : ℝ := debyeSaddle z
  let integrand : ℝ → ℝ := fun s ↦
    exp (ν * ((z * s + log (1 - s ^ 2)) - (z * s₀ + log (1 - s₀ ^ 2)))) *
      (1 - s ^ 2) ^ (-(1 / 2 : ℝ))
  let g1 : ℝ → ℝ := fun s ↦ δ₀ ^ (-(1 / 2 : ℝ)) * exp (-ν * (s - s₀) ^ 2)
  let g2 : ℝ → ℝ := fun s ↦ exp (-ν * δ₀ ^ 2) * (1 / √(1 - s ^ 2))
  have hdom : ∀ s ∈ Ioo (-1 : ℝ) 1, integrand s ≤ g1 s + g2 s := fun s hs ↦ by
    have hphase := debyePhase_sub_le_neg_sq hz_pos hs
    have h1s_pos : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hrpow_eq : (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) = 1 / √(1 - s ^ 2) := by
      rw [rpow_neg h1s_pos.le, ← sqrt_eq_rpow, one_div]
    have hg1_nn : 0 ≤ g1 s := mul_nonneg (rpow_nonneg hδ₀_pos.le _) (exp_pos _).le
    have hg2_nn : 0 ≤ g2 s := mul_nonneg (exp_pos _).le (one_div_nonneg.mpr (sqrt_nonneg _))
    by_cases hnear : |s - s₀| ≤ δ₀
    · have hs_nhd : s ∈ Icc (s₀ - δ₀) (s₀ + δ₀) := by
        have habs := abs_le.mp hnear
        exact ⟨by linarith, by linarith⟩
      have hs_Icc : s ∈ Icc δ₀ (1 - δ₀) := debyeSaddle_nhd_subset ha hz hs_nhd
      have h1mt : δ₀ ≤ 1 - s := by linarith [hs_Icc.2]
      have h1pt : 1 ≤ 1 + s := by linarith [hs_Icc.1]
      have h1s_ge : δ₀ ≤ 1 - s ^ 2 := by
        calc δ₀ = δ₀ * 1 := (mul_one _).symm
          _ ≤ (1 - s) * (1 + s) := mul_le_mul h1mt h1pt zero_le_one (by linarith)
          _ = 1 - s ^ 2 := by ring
      have hrpow_le : (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) ≤ δ₀ ^ (-(1 / 2 : ℝ)) :=
        rpow_le_rpow_of_nonpos hδ₀_pos h1s_ge (by norm_num)
      have hexp_le : exp (ν * ((z * s + log (1 - s ^ 2)) - (z * s₀ + log (1 - s₀ ^ 2)))) ≤
          exp (-ν * (s - s₀) ^ 2) := by
        refine exp_le_exp.mpr ?_
        calc ν * ((z * s + log (1 - s ^ 2)) - (z * s₀ + log (1 - s₀ ^ 2)))
            ≤ ν * (-(s - s₀) ^ 2) := mul_le_mul_of_nonneg_left hphase hν_pos.le
          _ = -ν * (s - s₀) ^ 2 := by ring
      have hmul : integrand s ≤ g1 s := by
        dsimp [integrand, g1]
        rw [mul_comm (δ₀ ^ (-(1 / 2 : ℝ)))]
        exact mul_le_mul hexp_le hrpow_le (rpow_nonneg h1s_pos.le _) (exp_pos _).le
      linarith
    · push Not at hnear
      have hsq_ge : δ₀ ^ 2 ≤ (s - s₀) ^ 2 := by
        rw [← sq_abs (s - s₀)]
        nlinarith [hδ₀_pos]
      have hexp_le : exp (ν * ((z * s + log (1 - s ^ 2)) - (z * s₀ + log (1 - s₀ ^ 2)))) ≤
          exp (-ν * δ₀ ^ 2) := by
        refine exp_le_exp.mpr ?_
        calc ν * ((z * s + log (1 - s ^ 2)) - (z * s₀ + log (1 - s₀ ^ 2)))
            ≤ ν * (-(s - s₀) ^ 2) := mul_le_mul_of_nonneg_left hphase hν_pos.le
          _ ≤ ν * (-δ₀ ^ 2) := mul_le_mul_of_nonneg_left (neg_le_neg hsq_ge) hν_pos.le
          _ = -ν * δ₀ ^ 2 := by ring
      have hmul : integrand s ≤ g2 s := by
        dsimp [integrand, g2]
        rw [hrpow_eq]
        exact mul_le_mul_of_nonneg_right hexp_le (one_div_nonneg.mpr (sqrt_nonneg _))
      linarith
  have hg1_full : Integrable (fun s : ℝ ↦ exp (-ν * (s - s₀) ^ 2)) :=
    (integrable_exp_neg_mul_sq hν_pos).comp_sub_right s₀
  have hg1_int : IntegrableOn g1 (Ioo (-1) 1) :=
    (hg1_full.const_mul (δ₀ ^ (-(1 / 2 : ℝ)))).integrableOn
  have hg2_int : IntegrableOn g2 (Ioo (-1) 1) :=
    (TauCeti.integrable_one_div_sqrt_one_sub_sq.const_mul (exp (-ν * δ₀ ^ 2))).integrableOn
  have hint_full : IntegrableOn integrand (Ioo (-1) 1) := integrableOn_debye_integrand hν z
  have hg1_val : ∫ s in Ioo (-1 : ℝ) 1, exp (-ν * (s - s₀) ^ 2) ≤ √π / √ν := by
    have hset : ∫ s in Ioo (-1 : ℝ) 1, exp (-ν * (s - s₀) ^ 2) ≤
        ∫ s : ℝ, exp (-ν * (s - s₀) ^ 2) :=
      setIntegral_le_integral hg1_full (ae_of_all _ fun _ ↦ (exp_pos _).le)
    have htrans : ∫ s : ℝ, exp (-ν * (s - s₀) ^ 2) = ∫ s : ℝ, exp (-ν * s ^ 2) :=
      integral_sub_right_eq_self (fun s : ℝ ↦ exp (-ν * s ^ 2)) s₀
    rw [htrans, integral_gaussian ν, sqrt_div pi_pos.le] at hset
    exact hset
  have hg2_val : ∫ s in Ioo (-1 : ℝ) 1, 1 / √(1 - s ^ 2) = π := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      TauCeti.integral_one_div_sqrt_one_sub_sq, arcsin_one, arcsin_neg, arcsin_one]
    ring
  have hexp_tail : exp (-ν * δ₀ ^ 2) ≤ 1 / (2 * δ₀ * √ν) := by
    have ham : 2 * (δ₀ * √ν) ≤ 1 + ν * δ₀ ^ 2 := by
      have hsq : (1 - δ₀ * √ν) ^ 2 = 1 - 2 * (δ₀ * √ν) + ν * δ₀ ^ 2 := by
        rw [sub_sq, mul_pow, sq_sqrt hν_pos.le]
        ring
      linarith [sq_nonneg (1 - δ₀ * √ν)]
    have hexp_ge : 2 * δ₀ * √ν ≤ exp (ν * δ₀ ^ 2) := by
      linarith [add_one_le_exp (ν * δ₀ ^ 2)]
    rw [show -ν * δ₀ ^ 2 = -(ν * δ₀ ^ 2) by ring, exp_neg]
    simpa [one_div] using inv_anti₀ (by positivity : 0 < 2 * δ₀ * √ν) hexp_ge
  have hint_upper : ∫ s in Ioo (-1 : ℝ) 1, integrand s ≤
      (δ₀ ^ (-(1 / 2 : ℝ)) * √π + π / (2 * δ₀)) / √ν := by
    calc ∫ s in Ioo (-1 : ℝ) 1, integrand s
        ≤ ∫ s in Ioo (-1 : ℝ) 1, g1 s + g2 s :=
          setIntegral_mono_on hint_full (hg1_int.add hg2_int) measurableSet_Ioo hdom
      _ = (∫ s in Ioo (-1 : ℝ) 1, g1 s) + ∫ s in Ioo (-1 : ℝ) 1, g2 s :=
          integral_add hg1_int hg2_int
      _ = δ₀ ^ (-(1 / 2 : ℝ)) * (∫ s in Ioo (-1 : ℝ) 1, exp (-ν * (s - s₀) ^ 2)) +
            exp (-ν * δ₀ ^ 2) * (∫ s in Ioo (-1 : ℝ) 1, 1 / √(1 - s ^ 2)) := by
          dsimp only [g1, g2]
          rw [integral_const_mul, integral_const_mul]
      _ ≤ δ₀ ^ (-(1 / 2 : ℝ)) * (√π / √ν) + (1 / (2 * δ₀ * √ν)) * π := by
          have h1 : δ₀ ^ (-(1 / 2 : ℝ)) * (∫ s in Ioo (-1 : ℝ) 1, exp (-ν * (s - s₀) ^ 2)) ≤
              δ₀ ^ (-(1 / 2 : ℝ)) * (√π / √ν) :=
            mul_le_mul_of_nonneg_left hg1_val (rpow_nonneg hδ₀_pos.le _)
          have h2 : exp (-ν * δ₀ ^ 2) * (∫ s in Ioo (-1 : ℝ) 1, 1 / √(1 - s ^ 2)) ≤
              (1 / (2 * δ₀ * √ν)) * π := by
            rw [hg2_val]
            exact mul_le_mul_of_nonneg_right hexp_tail pi_pos.le
          linarith
      _ = (δ₀ ^ (-(1 / 2 : ℝ)) * √π + π / (2 * δ₀)) / √ν := by ring
  have hpref := (stirling_poisson_prefactor_bounds hν).2
  have hfac_eq := besselI_mul_eq_debye_integral hν hz_pos
  have hint_nn : 0 ≤ ∫ s in Ioo (-1 : ℝ) 1, integrand s :=
    setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (exp_pos _).le (rpow_nonneg (by nlinarith [hs.1, hs.2]) _)
  have hexp_pos : 0 < exp (ν * besselIDebyeEta z) := exp_pos _
  calc besselI ν (ν * z)
      = (ν ^ ν * exp (-ν) / (Gamma (ν + 1 / 2) * √π)) * exp (ν * besselIDebyeEta z) *
          ∫ s in Ioo (-1 : ℝ) 1, integrand s := hfac_eq
    _ ≤ (exp (1 / 6) / (√2 * π)) * exp (ν * besselIDebyeEta z) *
          ((δ₀ ^ (-(1 / 2 : ℝ)) * √π + π / (2 * δ₀)) / √ν) := by
          gcongr
    _ = (C / √ν) * exp (ν * besselIDebyeEta z) := by
          dsimp [C]; ring

/-- **Uniform logarithmic Debye asymptotic bound**: for any compact interval
`Set.Icc a b ⊆ (0, ∞)`, there exists `C > 0` such that
`|log (besselI ν (ν * z)) - ν * besselIDebyeEta z| ≤ C * log ν` for all `2 ≤ ν` and all
`z ∈ Set.Icc a b`. -/
public theorem exists_abs_log_besselI_mul_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C > 0, ∀ ν : ℝ, 2 ≤ ν → ∀ z ∈ Icc a b,
      |log (besselI ν (ν * z)) - ν * besselIDebyeEta z| ≤ C * log ν := by
  obtain ⟨c, hc_pos, hlo⟩ := exists_const_mul_le_besselI_mul ha hab
  obtain ⟨C₁, hC₁_pos, hhi⟩ := exists_besselI_mul_le_const_mul ha hab
  set M : ℝ := max |log c| |log C₁|
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  set C : ℝ := M / log 2 + 1 / 2
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun ν hν z hz ↦ ?_⟩
  have hν1 : 1 ≤ ν := by linarith
  have hν_pos : 0 < ν := by linarith
  have hsqrt_pos : 0 < √ν := sqrt_pos.mpr hν_pos
  have hlo_pos : 0 < (c / √ν) * exp (ν * besselIDebyeEta z) := by positivity
  have hI_pos : 0 < besselI ν (ν * z) := hlo_pos.trans_le (hlo ν hν1 z hz)
  have hlog_lo : log c - 1 / 2 * log ν ≤ log (besselI ν (ν * z)) - ν * besselIDebyeEta z := by
    have h := log_le_log hlo_pos (hlo ν hν1 z hz)
    rw [log_mul (div_pos hc_pos hsqrt_pos).ne' (exp_pos _).ne',
      log_div hc_pos.ne' hsqrt_pos.ne', log_exp, log_sqrt hν_pos.le] at h
    linarith
  have hlog_hi : log (besselI ν (ν * z)) - ν * besselIDebyeEta z ≤ log C₁ - 1 / 2 * log ν := by
    have h := log_le_log hI_pos (hhi ν hν1 z hz)
    rw [log_mul (div_pos hC₁_pos hsqrt_pos).ne' (exp_pos _).ne',
      log_div hC₁_pos.ne' hsqrt_pos.ne', log_exp, log_sqrt hν_pos.le] at h
    linarith
  have hlog_nu_ge : log 2 ≤ log ν := log_le_log zero_lt_two hν
  have habs : |log (besselI ν (ν * z)) - ν * besselIDebyeEta z| ≤ M + 1 / 2 * log ν := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have : -M ≤ log c := neg_le.mp ((neg_le_abs (log c)).trans (le_max_left _ _))
      linarith [le_abs_self (log c)]
    · have : log C₁ ≤ M := (le_abs_self (log C₁)).trans (le_max_right _ _)
      linarith
  have hM_le : M ≤ (M / log 2) * log ν := by
    calc M = (M / log 2) * log 2 := by field_simp [hlog2.ne']
      _ ≤ (M / log 2) * log ν := mul_le_mul_of_nonneg_left hlog_nu_ge (by positivity)
  calc |log (besselI ν (ν * z)) - ν * besselIDebyeEta z|
      ≤ M + 1 / 2 * log ν := habs
    _ ≤ (M / log 2) * log ν + 1 / 2 * log ν := by linarith
    _ = C * log ν := by dsimp [C]; ring

/-! ### Explicit evaluations and sharpness results -/

/-- Exact evaluation at `ν = 1 / 2, z = 1`:
`besselI (1 / 2) ((1 / 2) * 1) = 2 / √π * sinh (1 / 2)` and `0 < besselI (1 / 2) (1 / 2)`. -/
public theorem besselI_one_half_half_eq :
    besselI (1 / 2) ((1 / 2) * 1) = 2 / √π * sinh (1 / 2) ∧ 0 < besselI (1 / 2) (1 / 2) := by
  have h := besselI_one_half (by norm_num : (0 : ℝ) < 1 / 2)
  have hsqrt : √(2 / (π * (1 / 2))) = 2 / √π := by
    rw [show 2 / (π * (1 / 2)) = 4 / π by ring, sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
  rw [mul_one, h, hsqrt]
  refine ⟨rfl, ?_⟩
  have hsh : 0 < sinh (1 / 2) := sinh_pos_iff.mpr (by norm_num)
  positivity

/-- Sharpness of the positive-order hypothesis: at `ν = -3 / 2` and `z = 2 / 3`,
`besselI (-3 / 2) (|-3 / 2| * (2 / 3)) = besselI (-3 / 2) 1 < 0`, so no constant `c > 0`
satisfies `(c / √|-3 / 2|) * exp (|-3 / 2| * besselIDebyeEta (2 / 3)) ≤ besselI (-3 / 2) 1`. -/
public theorem not_exists_const_mul_le_besselI_neg_three_halves :
    ¬ ∃ c : ℝ, 0 < c ∧
      (c / √|(-3 / 2 : ℝ)|) * exp (|(-3 / 2 : ℝ)| * besselIDebyeEta (2 / 3)) ≤
        besselI (-3 / 2) (|(-3 / 2 : ℝ)| * (2 / 3)) := by
  rintro ⟨c, hc, hbd⟩
  have harg : |(-3 / 2 : ℝ)| * (2 / 3) = 1 := by norm_num
  rw [harg] at hbd
  have hlhs : 0 < (c / √|(-3 / 2 : ℝ)|) * exp (|(-3 / 2 : ℝ)| * besselIDebyeEta (2 / 3)) := by
    have : (0 : ℝ) < |(-3 / 2 : ℝ)| := by norm_num
    positivity
  linarith [besselI_neg_three_halves_one_neg]

/-- Sharpness of the `1 / √ν` prefactor: at `z = 1`, no constant `c > 0` satisfies
`c * exp (ν * besselIDebyeEta 1) ≤ besselI ν (ν * 1)` for all `1 ≤ ν`. -/
public theorem not_exists_const_mul_exp_le_besselI_mul_one :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ ν : ℝ, 1 ≤ ν →
      c * exp (ν * besselIDebyeEta 1) ≤ besselI ν (ν * 1) := by
  rintro ⟨c, hc, hlo⟩
  obtain ⟨C, hC, hhi⟩ := exists_besselI_mul_le_const_mul zero_lt_one le_rfl
  set ν : ℝ := max 1 ((C / c + 1) ^ 2)
  have hν1 : 1 ≤ ν := le_max_left _ _
  have hν_sq : (C / c + 1) ^ 2 ≤ ν := le_max_right _ _
  have hsqrt_ge : C / c + 1 ≤ √ν := (le_sqrt (by positivity) (by linarith)).mpr hν_sq
  have hsqrt_pos : 0 < √ν := sqrt_pos.mpr (by linarith)
  have hle := (hlo ν hν1).trans (hhi ν hν1 1 ⟨le_rfl, le_rfl⟩)
  have hexp_pos : 0 < exp (ν * besselIDebyeEta 1) := exp_pos _
  have hc_le : c ≤ C / √ν := le_of_mul_le_mul_right hle hexp_pos
  have hc_lt : C / √ν < c := by
    rw [div_lt_iff₀ hsqrt_pos]
    have h1 : C / c < √ν := by linarith
    have h2 : C < √ν * c := (div_lt_iff₀ hc).mp h1
    linarith
  linarith

end Real
