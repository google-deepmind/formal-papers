module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Moving-Average Fractional Kernels and L² Theory

This module defines the causal and well-balanced moving-average fractional Brownian motion (fBm)
kernels, their normalization constants, and their exponentially damped regularizations, proves
positivity and Euler Gamma-reflection identities for the normalization constants, and establishes
square-integrability (`L²(ℝ)`) and `L²`-convergence of the damped approximation for all Hurst
parameters `H ∈ (0, 1)`.

## Main declarations

* `ProbabilityTheory.fbmPlusKernel`, `ProbabilityTheory.fbmMinusKernel`: the forward and backward
  fractional difference kernels `(t - x)_+^β - (-x)_+^β` and `(x - t)_+^β - x_+^β` with
  `u_+^0 := 1_{u > 0}`.
* `ProbabilityTheory.causalFbmConst`, `ProbabilityTheory.wellBalancedFbmConst`: the canonical
  normalization constants for causal and well-balanced moving-average fBm.
* `ProbabilityTheory.causalFbmKernel`, `ProbabilityTheory.wellBalancedFbmKernel`: the scaled
  moving-average kernels.
* `ProbabilityTheory.causalFbmConst_pos`, `ProbabilityTheory.wellBalancedFbmConst_pos`,
  `ProbabilityTheory.causalFbmConst_mul_gamma`,
  `ProbabilityTheory.two_mul_wellBalancedFbmConst_mul_gamma_cos`: positivity and Gamma-reflection
  identities for the normalization constants.
* `ProbabilityTheory.dampedPosRpow`, `ProbabilityTheory.dampedFbmPlus`: exponentially damped
  positive-part power and forward fractional difference kernels.
* `ProbabilityTheory.memLp_fbmPlusKernel`, `ProbabilityTheory.memLp_fbmMinusKernel`,
  `ProbabilityTheory.memLp_causalFbmKernel`, `ProbabilityTheory.memLp_wellBalancedFbmKernel`:
  `L²(ℝ)` membership for `0 < H < 1`.
* `ProbabilityTheory.integrable_dampedPosRpow`, `ProbabilityTheory.integrable_dampedFbmPlus`,
  `ProbabilityTheory.memLp_dampedFbmPlus`, `ProbabilityTheory.tendsto_sq_dampedFbmPlus`: `L¹(ℝ)`
  integrability and `L²(ℝ)` convergence as the damping parameter vanishes.

## References

* Hubert Woszczek, Agnieszka Wylomanska, *Cyclic fractional Gaussian noise: time and frequency
  domain properties*, arXiv:2604.22813 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Kernels, Normalization Constants, and Basic Identities -/

/-- Forward moving-average fractional difference kernel `(t - x)_+^β - (-x)_+^β`, where
`u_+^β` equals `u ^ β` for `u > 0` and `0` for `u ≤ 0` (so `u_+^0 = 1_{u > 0}`). -/
noncomputable def fbmPlusKernel (t β x : ℝ) : ℝ :=
  (if 0 < t - x then (t - x) ^ β else 0) - (if 0 < -x then (-x) ^ β else 0)

/-- Definitional unfolding of `ProbabilityTheory.fbmPlusKernel`. -/
theorem fbmPlusKernel_def (t β x : ℝ) :
    fbmPlusKernel t β x =
      (if 0 < t - x then (t - x) ^ β else 0) - (if 0 < -x then (-x) ^ β else 0) := by
  rfl

/-- Evaluation of `ProbabilityTheory.fbmPlusKernel`. -/
@[simp, grind =]
theorem fbmPlusKernel_apply (t β x : ℝ) :
    fbmPlusKernel t β x =
      (if 0 < t - x then (t - x) ^ β else 0) - (if 0 < -x then (-x) ^ β else 0) := by
  rfl

/-- Backward moving-average fractional difference kernel `(x - t)_+^β - x_+^β`, where
`u_+^β` equals `u ^ β` for `u > 0` and `0` for `u ≤ 0` (so `u_+^0 = 1_{u > 0}`). -/
noncomputable def fbmMinusKernel (t β x : ℝ) : ℝ :=
  (if 0 < -(t - x) then (-(t - x)) ^ β else 0) - (if 0 < x then x ^ β else 0)

/-- Definitional unfolding of `ProbabilityTheory.fbmMinusKernel`. -/
theorem fbmMinusKernel_def (t β x : ℝ) :
    fbmMinusKernel t β x =
      (if 0 < -(t - x) then (-(t - x)) ^ β else 0) - (if 0 < x then x ^ β else 0) := by
  rfl

/-- Evaluation of `ProbabilityTheory.fbmMinusKernel`. -/
@[simp, grind =]
theorem fbmMinusKernel_apply (t β x : ℝ) :
    fbmMinusKernel t β x =
      (if 0 < -(t - x) then (-(t - x)) ^ β else 0) - (if 0 < x then x ^ β else 0) := by
  rfl

private lemma posRpow_eq_max_of_ne_zero {β : ℝ} (hβ : β ≠ 0) (u : ℝ) :
    (if 0 < u then u ^ β else 0) = (max u 0) ^ β := by
  split_ifs with hu
  · rw [max_eq_left hu.le]
  · rw [max_eq_right (not_lt.mp hu), Real.zero_rpow hβ]

/-- For nonzero exponent `β ≠ 0`, `ProbabilityTheory.fbmPlusKernel` agrees pointwise with the
positive-part power difference `(max (t - x) 0) ^ β - (max (-x) 0) ^ β`. -/
theorem fbmPlusKernel_eq_max_of_ne_zero {β : ℝ} (hβ : β ≠ 0) (t x : ℝ) :
    fbmPlusKernel t β x = (max (t - x) 0) ^ β - (max (-x) 0) ^ β := by
  rw [fbmPlusKernel_apply, posRpow_eq_max_of_ne_zero hβ, posRpow_eq_max_of_ne_zero hβ]

/-- For nonzero exponent `β ≠ 0`, `ProbabilityTheory.fbmMinusKernel` agrees pointwise with the
positive-part power difference `(max (-(t - x)) 0) ^ β - (max x 0) ^ β`. -/
theorem fbmMinusKernel_eq_max_of_ne_zero {β : ℝ} (hβ : β ≠ 0) (t x : ℝ) :
    fbmMinusKernel t β x = (max (-(t - x)) 0) ^ β - (max x 0) ^ β := by
  rw [fbmMinusKernel_apply, posRpow_eq_max_of_ne_zero hβ, posRpow_eq_max_of_ne_zero hβ]

/-- Reflection symmetry relating the backward and forward fractional difference kernels:
`fbmMinusKernel t β x = fbmPlusKernel (-t) β (-x)`. -/
theorem fbmMinusKernel_eq_fbmPlusKernel_neg (t β x : ℝ) :
    fbmMinusKernel t β x = fbmPlusKernel (-t) β (-x) := by
  simp only [fbmMinusKernel_apply, fbmPlusKernel_apply, sub_eq_add_neg, neg_add, neg_neg]

/-- Normalization constant `√(Γ(2H + 1) sin(πH)) / Γ(H + 1/2)` for the causal moving-average
representation of fractional Brownian motion with Hurst parameter `H`. -/
noncomputable def causalFbmConst (H : ℝ) : ℝ :=
  Real.sqrt (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H) / (Real.Gamma (H + 1 / 2)) ^ 2)

/-- Definitional unfolding of `ProbabilityTheory.causalFbmConst`. -/
theorem causalFbmConst_def (H : ℝ) :
    causalFbmConst H =
      Real.sqrt
        (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H) / (Real.Gamma (H + 1 / 2)) ^ 2) := by
  rfl

/-- Evaluation of `ProbabilityTheory.causalFbmConst`. -/
@[simp, grind =]
theorem causalFbmConst_apply (H : ℝ) :
    causalFbmConst H =
      Real.sqrt
        (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H) / (Real.Gamma (H + 1 / 2)) ^ 2) := by
  rfl

/-- Normalization constant for the well-balanced moving-average representation of fractional
Brownian motion with Hurst parameter `H`, taking the value `1 / 2` at `H = 1 / 2`. -/
noncomputable def wellBalancedFbmConst (H : ℝ) : ℝ :=
  if H = 1 / 2 then 1 / 2
  else Real.sqrt (2 * H * (1 - 2 * H) * Real.pi /
    (8 * Real.Gamma (2 - 2 * H) * Real.cos (Real.pi * H) *
      (Real.Gamma (H + 1 / 2)) ^ 2 * (Real.cos (Real.pi * (H - 1 / 2) / 2)) ^ 2))

/-- Definitional unfolding of `ProbabilityTheory.wellBalancedFbmConst`. -/
theorem wellBalancedFbmConst_def (H : ℝ) :
    wellBalancedFbmConst H =
      if H = 1 / 2 then 1 / 2
      else Real.sqrt (2 * H * (1 - 2 * H) * Real.pi /
        (8 * Real.Gamma (2 - 2 * H) * Real.cos (Real.pi * H) *
          (Real.Gamma (H + 1 / 2)) ^ 2 * (Real.cos (Real.pi * (H - 1 / 2) / 2)) ^ 2)) := by
  rfl

/-- Evaluation of `ProbabilityTheory.wellBalancedFbmConst`. -/
@[simp, grind =]
theorem wellBalancedFbmConst_apply (H : ℝ) :
    wellBalancedFbmConst H =
      if H = 1 / 2 then 1 / 2
      else Real.sqrt (2 * H * (1 - 2 * H) * Real.pi /
        (8 * Real.Gamma (2 - 2 * H) * Real.cos (Real.pi * H) *
          (Real.Gamma (H + 1 / 2)) ^ 2 * (Real.cos (Real.pi * (H - 1 / 2) / 2)) ^ 2)) := by
  rfl

/-- Causal moving-average kernel `σ * causalFbmConst H * fbmPlusKernel t (H - 1 / 2) x` for
fractional Brownian motion with scale `σ` and Hurst parameter `H`. -/
noncomputable def causalFbmKernel (σ H t x : ℝ) : ℝ :=
  σ * causalFbmConst H * fbmPlusKernel t (H - 1 / 2) x

/-- Definitional unfolding of `ProbabilityTheory.causalFbmKernel`. -/
theorem causalFbmKernel_def (σ H t x : ℝ) :
    causalFbmKernel σ H t x = σ * causalFbmConst H * fbmPlusKernel t (H - 1 / 2) x := by
  rfl

/-- Evaluation of `ProbabilityTheory.causalFbmKernel`. -/
@[simp, grind =]
theorem causalFbmKernel_apply (σ H t x : ℝ) :
    causalFbmKernel σ H t x = σ * causalFbmConst H * fbmPlusKernel t (H - 1 / 2) x := by
  rfl

/-- Well-balanced moving-average kernel
`σ * wellBalancedFbmConst H * (fbmPlusKernel t (H - 1 / 2) x - fbmMinusKernel t (H - 1 / 2) x)`. -/
noncomputable def wellBalancedFbmKernel (σ H t x : ℝ) : ℝ :=
  σ * wellBalancedFbmConst H *
    (fbmPlusKernel t (H - 1 / 2) x - fbmMinusKernel t (H - 1 / 2) x)

/-- Definitional unfolding of `ProbabilityTheory.wellBalancedFbmKernel`. -/
theorem wellBalancedFbmKernel_def (σ H t x : ℝ) :
    wellBalancedFbmKernel σ H t x =
      σ * wellBalancedFbmConst H *
        (fbmPlusKernel t (H - 1 / 2) x - fbmMinusKernel t (H - 1 / 2) x) := by
  rfl

/-- Evaluation of `ProbabilityTheory.wellBalancedFbmKernel`. -/
@[simp, grind =]
theorem wellBalancedFbmKernel_apply (σ H t x : ℝ) :
    wellBalancedFbmKernel σ H t x =
      σ * wellBalancedFbmConst H *
        (fbmPlusKernel t (H - 1 / 2) x - fbmMinusKernel t (H - 1 / 2) x) := by
  rfl

/-! ### 2. Positivity and Gamma-Reflection Identities for Normalization Constants -/

/-- For `0 < H < 1`, the causal fBm normalization constant `causalFbmConst H` is positive. -/
theorem causalFbmConst_pos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) : 0 < causalFbmConst H := by
  rw [causalFbmConst_apply]
  have hΓ1 : 0 < Real.Gamma (2 * H + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hsin : 0 < Real.sin (Real.pi * H) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hΓ2 : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  exact Real.sqrt_pos.mpr (div_pos (mul_pos hΓ1 hsin) (sq_pos_of_pos hΓ2))

/-- For `0 < H < 1`, `causalFbmConst H * Γ(H + 1 / 2) = √(Γ(2H + 1) sin(πH))`. -/
theorem causalFbmConst_mul_gamma {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    causalFbmConst H * Real.Gamma (H + 1 / 2) =
      Real.sqrt (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H)) := by
  have hΓ1 : 0 < Real.Gamma (2 * H + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hsin : 0 < Real.sin (Real.pi * H) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hΓ2 : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  rw [causalFbmConst_apply, Real.sqrt_div (mul_pos hΓ1 hsin).le,
    Real.sqrt_sq hΓ2.le, div_mul_cancel₀ _ hΓ2.ne']

private lemma cos_pi_sub_half_div_two_pos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    0 < Real.cos (Real.pi * (H - 1 / 2) / 2) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [Real.pi_pos]

private lemma cos_pi_mul_ne_zero {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hH : H ≠ 1 / 2) :
    Real.cos (Real.pi * H) ≠ 0 := by
  intro hcos
  rcases Real.cos_eq_zero_iff.mp hcos with ⟨k, hk⟩
  have hk' : H = k + 1 / 2 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp at hk
    linarith
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < k)
    have h2 : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 1)
    omega
  apply hH
  simp [hk', hk0]

private lemma wellBalancedFbmConst_radicand_eq {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hH : H ≠ 1 / 2) :
    2 * H * (1 - 2 * H) * Real.pi /
      (8 * Real.Gamma (2 - 2 * H) * Real.cos (Real.pi * H) *
        (Real.Gamma (H + 1 / 2)) ^ 2 * (Real.cos (Real.pi * (H - 1 / 2) / 2)) ^ 2) =
      Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H) /
        (2 * Real.Gamma (H + 1 / 2) * Real.cos (Real.pi * (H - 1 / 2) / 2)) ^ 2 := by
  have hΓ_sub : 0 < Real.Gamma (2 - 2 * H) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ_half : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hcos_half : 0 < Real.cos (Real.pi * (H - 1 / 2) / 2) :=
    cos_pi_sub_half_div_two_pos hH0 hH1
  have hsin : 0 < Real.sin (Real.pi * H) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hcos : Real.cos (Real.pi * H) ≠ 0 := cos_pi_mul_ne_zero hH0 hH1 hH
  have hsin_refl : Real.sin (Real.pi * (2 * H - 1)) =
      -2 * Real.sin (Real.pi * H) * Real.cos (Real.pi * H) := by
    rw [show Real.pi * (2 * H - 1) = 2 * (Real.pi * H) - Real.pi by ring,
      Real.sin_sub_pi, Real.sin_two_mul]
    ring
  have hrefl : Real.Gamma (2 * H - 1) * Real.Gamma (2 - 2 * H) =
      Real.pi / (-2 * Real.sin (Real.pi * H) * Real.cos (Real.pi * H)) := by
    have h := Real.Gamma_mul_Gamma_one_sub (2 * H - 1)
    rw [show 1 - (2 * H - 1) = 2 - 2 * H by ring, hsin_refl] at h
    exact h
  have hΓ_2H : Real.Gamma (2 * H) = (2 * H - 1) * Real.Gamma (2 * H - 1) := by
    have h := Real.Gamma_add_one (show 2 * H - 1 ≠ 0 by intro heq; apply hH; linarith)
    rwa [show 2 * H - 1 + 1 = 2 * H by ring] at h
  have hΓ_2H1 : Real.Gamma (2 * H + 1) = 2 * H * (2 * H - 1) * Real.Gamma (2 * H - 1) := by
    rw [Real.Gamma_add_one (by linarith), hΓ_2H]
    ring
  have hΓ_neg : Real.Gamma (2 * H - 1) =
      Real.pi /
        (-2 * Real.sin (Real.pi * H) * Real.cos (Real.pi * H) * Real.Gamma (2 - 2 * H)) := by
    rw [← div_div, eq_div_iff hΓ_sub.ne']
    exact hrefl
  rw [hΓ_2H1, hΓ_neg]
  have hden1 : 8 * Real.Gamma (2 - 2 * H) * Real.cos (Real.pi * H) *
      (Real.Gamma (H + 1 / 2)) ^ 2 * (Real.cos (Real.pi * (H - 1 / 2) / 2)) ^ 2 ≠ 0 := by
    positivity
  have hden2 : (2 * Real.Gamma (H + 1 / 2) * Real.cos (Real.pi * (H - 1 / 2) / 2)) ^ 2 ≠ 0 := by
    positivity
  have hden3 : -2 * Real.sin (Real.pi * H) * Real.cos (Real.pi * H) *
      Real.Gamma (2 - 2 * H) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hsin.ne') hcos) hΓ_sub.ne'
  rw [div_eq_div_iff hden1 hden2]
  have hcancel :
      (Real.pi / (-2 * Real.sin (Real.pi * H) * Real.cos (Real.pi * H) *
        Real.Gamma (2 - 2 * H))) *
      (-2 * Real.sin (Real.pi * H) * Real.cos (Real.pi * H) * Real.Gamma (2 - 2 * H)) =
        Real.pi :=
    div_mul_cancel₀ _ hden3
  calc
    2 * H * (1 - 2 * H) * Real.pi *
        (2 * Real.Gamma (H + 1 / 2) * Real.cos (Real.pi * (H - 1 / 2) / 2)) ^ 2
      = (2 * H * (2 * H - 1) * Real.pi) *
          (-4 * (Real.Gamma (H + 1 / 2)) ^ 2 * (Real.cos (Real.pi * (H - 1 / 2) / 2)) ^ 2) := by
          ring
    _ = 2 * H * (2 * H - 1) *
          ((Real.pi / (-2 * Real.sin (Real.pi * H) * Real.cos (Real.pi * H) *
            Real.Gamma (2 - 2 * H))) *
          (-2 * Real.sin (Real.pi * H) * Real.cos (Real.pi * H) * Real.Gamma (2 - 2 * H))) *
          (-4 * (Real.Gamma (H + 1 / 2)) ^ 2 * (Real.cos (Real.pi * (H - 1 / 2) / 2)) ^ 2) := by
          rw [hcancel]
    _ = _ := by ring

/-- For `0 < H < 1`, the well-balanced fBm normalization constant `wellBalancedFbmConst H`
is positive. -/
theorem wellBalancedFbmConst_pos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    0 < wellBalancedFbmConst H := by
  rw [wellBalancedFbmConst_apply]
  split_ifs with hH
  · norm_num
  · rw [wellBalancedFbmConst_radicand_eq hH0 hH1 hH]
    have hΓ1 : 0 < Real.Gamma (2 * H + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hsin : 0 < Real.sin (Real.pi * H) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hΓ2 : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hcos : 0 < Real.cos (Real.pi * (H - 1 / 2) / 2) :=
      cos_pi_sub_half_div_two_pos hH0 hH1
    exact Real.sqrt_pos.mpr (div_pos (mul_pos hΓ1 hsin) (sq_pos_of_pos (by positivity)))

/-- For `0 < H < 1`, Euler's reflection identity yields
`2 * wellBalancedFbmConst H * Γ(H + 1 / 2) * cos(π(H - 1/2) / 2) = √(Γ(2H + 1) sin(πH))`. -/
theorem two_mul_wellBalancedFbmConst_mul_gamma_cos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    2 * wellBalancedFbmConst H * Real.Gamma (H + 1 / 2) * Real.cos (Real.pi * (H - 1 / 2) / 2) =
      Real.sqrt (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H)) := by
  rw [wellBalancedFbmConst_apply]
  split_ifs with hH
  · subst hH
    rw [show (1 / 2 - 1 / 2 : ℝ) = 0 by norm_num, mul_zero, zero_div, Real.cos_zero,
      show 2 * (1 / 2 : ℝ) = 1 by norm_num, one_mul, mul_one]
    have h1 : (1 / 2 + 1 / 2 : ℝ) = 1 := by norm_num
    have h2 : (1 + 1 : ℝ) = 2 := by norm_num
    have h3 : (Real.pi * (1 / 2 : ℝ) : ℝ) = Real.pi / 2 := by ring
    rw [h1, h2, h3, Real.Gamma_one, Real.Gamma_two, Real.sin_pi_div_two, mul_one, Real.sqrt_one]
  · rw [wellBalancedFbmConst_radicand_eq hH0 hH1 hH]
    have hΓ1 : 0 < Real.Gamma (2 * H + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hsin : 0 < Real.sin (Real.pi * H) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hΓ2 : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hcos : 0 < Real.cos (Real.pi * (H - 1 / 2) / 2) :=
      cos_pi_sub_half_div_two_pos hH0 hH1
    have hden : 0 < 2 * Real.Gamma (H + 1 / 2) * Real.cos (Real.pi * (H - 1 / 2) / 2) := by
      positivity
    rw [Real.sqrt_div (mul_pos hΓ1 hsin).le, Real.sqrt_sq hden.le]
    calc
      2 * (Real.sqrt (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H)) /
            (2 * Real.Gamma (H + 1 / 2) * Real.cos (Real.pi * (H - 1 / 2) / 2))) *
          Real.Gamma (H + 1 / 2) * Real.cos (Real.pi * (H - 1 / 2) / 2)
        = (Real.sqrt (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H)) /
            (2 * Real.Gamma (H + 1 / 2) * Real.cos (Real.pi * (H - 1 / 2) / 2))) *
          (2 * Real.Gamma (H + 1 / 2) * Real.cos (Real.pi * (H - 1 / 2) / 2)) := by ring
      _ = Real.sqrt (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H)) :=
          div_mul_cancel₀ _ hden.ne'

/-! ### 3. Square-Integrability (`L²(ℝ)`) and Exponentially Damped Approximation -/

private noncomputable def posRpow (β u : ℝ) : ℝ :=
  if 0 < u then u ^ β else 0

/-- Exponentially damped positive-part power kernel `u ↦ exp (-ε * u) * u ^ β` for `u > 0`,
and `0` for `u ≤ 0`. -/
noncomputable def dampedPosRpow (ε β u : ℝ) : ℝ :=
  if 0 < u then Real.exp (-ε * u) * u ^ β else 0

/-- Definitional unfolding of `ProbabilityTheory.dampedPosRpow`. -/
theorem dampedPosRpow_def (ε β u : ℝ) :
    dampedPosRpow ε β u = if 0 < u then Real.exp (-ε * u) * u ^ β else 0 := by
  rfl

/-- Evaluation of `ProbabilityTheory.dampedPosRpow`. -/
@[simp, grind =]
theorem dampedPosRpow_apply (ε β u : ℝ) :
    dampedPosRpow ε β u = if 0 < u then Real.exp (-ε * u) * u ^ β else 0 := by
  rfl

/-- Exponentially damped forward moving-average fractional difference kernel
`dampedPosRpow ε β (t - x) - dampedPosRpow ε β (-x)`. -/
noncomputable def dampedFbmPlus (ε t β x : ℝ) : ℝ :=
  dampedPosRpow ε β (t - x) - dampedPosRpow ε β (-x)

/-- Definitional unfolding of `ProbabilityTheory.dampedFbmPlus`. -/
theorem dampedFbmPlus_def (ε t β x : ℝ) :
    dampedFbmPlus ε t β x = dampedPosRpow ε β (t - x) - dampedPosRpow ε β (-x) := by
  rfl

/-- Evaluation of `ProbabilityTheory.dampedFbmPlus`. -/
@[simp, grind =]
theorem dampedFbmPlus_apply (ε t β x : ℝ) :
    dampedFbmPlus ε t β x = dampedPosRpow ε β (t - x) - dampedPosRpow ε β (-x) := by
  rfl

private lemma measurable_posRpow (β : ℝ) : Measurable (posRpow β) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (measurable_id.pow_const β) measurable_const

private lemma measurable_fbmPlusKernel (t β : ℝ) : Measurable (fbmPlusKernel t β) := by
  have h : fbmPlusKernel t β = fun x ↦ posRpow β (t - x) - posRpow β (-x) := by
    ext x
    simp [fbmPlusKernel_apply, posRpow]
  rw [h]
  exact ((measurable_posRpow β).comp (measurable_const.sub measurable_id)).sub
    ((measurable_posRpow β).comp measurable_neg)

/-- For every damping parameter `ε` and exponent `β`, `ProbabilityTheory.dampedPosRpow ε β` is
Borel measurable on `ℝ`. -/
theorem measurable_dampedPosRpow (ε β : ℝ) : Measurable (dampedPosRpow ε β) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (((measurable_const.mul measurable_id).exp).mul (measurable_id.pow_const β)) measurable_const

private lemma measurable_dampedFbmPlus (ε t β : ℝ) : Measurable (dampedFbmPlus ε t β) := by
  have h : dampedFbmPlus ε t β = fun x ↦ dampedPosRpow ε β (t - x) - dampedPosRpow ε β (-x) := by
    ext x
    exact dampedFbmPlus_apply ε t β x
  rw [h]
  exact ((measurable_dampedPosRpow ε β).comp (measurable_const.sub measurable_id)).sub
    ((measurable_dampedPosRpow ε β).comp measurable_neg)

/-- `ProbabilityTheory.dampedPosRpow ε β u` is everywhere nonnegative on `ℝ`. -/
theorem dampedPosRpow_nonneg (ε β u : ℝ) : 0 ≤ dampedPosRpow ε β u := by
  rw [dampedPosRpow_apply]
  split_ifs <;> positivity

private lemma integrableOn_posRpow_sq_Ioc (c : ℝ) {β : ℝ} (hβ : -1 / 2 < β) (R : ℝ) :
    IntegrableOn (fun x : ℝ ↦ (posRpow β (c - x)) ^ 2) (Ioc (-R) R) := by
  let M : ℝ := |c| + |R| + 1
  have hM : 0 < M := by positivity
  have hint_Ioc : IntegrableOn (fun u : ℝ ↦ u ^ (2 * β)) (Ioc 0 M) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hM.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 2 * β))
  have hint_ind : Integrable (Set.indicator (Ioc 0 M) (fun u : ℝ ↦ u ^ (2 * β))) volume :=
    (integrable_indicator_iff measurableSet_Ioc).2 hint_Ioc
  have hint_comp :
      Integrable (fun x : ℝ ↦ Set.indicator (Ioc 0 M) (fun u : ℝ ↦ u ^ (2 * β)) (c - x)) volume :=
    hint_ind.comp_sub_left c
  refine hint_comp.integrableOn.mono' ((measurable_posRpow β).comp
    (measurable_const.sub measurable_id) |>.pow_const 2).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _), posRpow]
  split_ifs with hcx
  · have hle : c - x ≤ M := by
      have h1 : -x < R := neg_lt.mpr hx.1
      linarith [le_abs_self c, le_abs_self R]
    rw [Set.indicator_of_mem (⟨hcx, hle⟩ : c - x ∈ Ioc 0 M), ← Real.rpow_natCast,
      ← Real.rpow_mul hcx.le, Nat.cast_ofNat, mul_comm β 2]
  · rw [zero_pow (by norm_num)]
    exact Set.indicator_nonneg
      (fun u (hu : u ∈ Ioc 0 M) ↦ Real.rpow_nonneg hu.1.le (2 * β)) (c - x)

private lemma abs_rpow_add_sub_rpow_le (t : ℝ) {β : ℝ} (hβ1 : β < 1 / 2) {u : ℝ}
    (hu : 2 * |t| + 1 ≤ u) :
    |(u + t) ^ β - u ^ β| ≤ |β| * 2 ^ (1 - β) * |t| * u ^ (β - 1) := by
  have hu_pos : 0 < u := by linarith [abs_nonneg t]
  have hu2_pos : 0 < u / 2 := half_pos hu_pos
  have hu_mem : u ∈ Ici (u / 2) := mem_Ici.mpr (by linarith)
  have hut_mem : u + t ∈ Ici (u / 2) := mem_Ici.mpr (by linarith [neg_abs_le t])
  have hmvt := (convex_Ici (u / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y : ℝ ↦ y ^ β) (f' := fun y : ℝ ↦ β * y ^ (β - 1))
    (fun y hy ↦ (Real.hasDerivAt_rpow_const
      (Or.inl (lt_of_lt_of_le hu2_pos hy).ne')).hasDerivWithinAt)
    (fun y hy ↦ by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hu2_pos hy) _)]
      have hle := Real.rpow_le_rpow_of_nonpos hu2_pos hy (by linarith : β - 1 ≤ 0)
      have hpow2 : (u / 2) ^ (β - 1) = 2 ^ (1 - β) * u ^ (β - 1) := by
        rw [div_eq_mul_inv, Real.mul_rpow hu_pos.le (by norm_num),
          Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_sub, mul_comm]
      exact mul_le_mul_of_nonneg_left (hle.trans_eq hpow2) (abs_nonneg β))
    hu_mem hut_mem
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at hmvt
  exact hmvt.trans_eq (by ring)

private lemma abs_exp_neg_mul_sub_exp_neg_mul_le (t : ℝ) {ε u : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ (|t| + 1)⁻¹) (hu : 2 * |t| + 1 ≤ u) :
    |Real.exp (-ε * (u + t)) - Real.exp (-ε * u)| ≤ Real.exp 1 * |t| * u⁻¹ := by
  have hu_pos : 0 < u := by linarith [abs_nonneg t]
  have h1 : Real.exp (-ε * (u + t)) - Real.exp (-ε * u) =
      Real.exp (-ε * u) * (Real.exp (-ε * t) - 1) := by
    rw [show -ε * (u + t) = -ε * u + -ε * t by ring, Real.exp_add]
    ring
  have hexp_u : Real.exp (-ε * u) ≤ (ε * u)⁻¹ := by
    have hle : ε * u ≤ Real.exp (ε * u) := by linarith [Real.add_one_le_exp (ε * u)]
    rw [show -ε * u = -(ε * u) by ring, Real.exp_neg]
    exact inv_anti₀ (by positivity) hle
  have hexp_t : |Real.exp (-ε * t) - 1| ≤ Real.exp 1 * (ε * |t|) := by
    have hmem : -ε * t ∈ Icc (-1 : ℝ) 1 := by
      have hle1 : ε * |t| ≤ 1 := by
        calc ε * |t| ≤ (|t| + 1)⁻¹ * |t| := by gcongr
          _ ≤ (|t| + 1)⁻¹ * (|t| + 1) := by gcongr; linarith
          _ = 1 := inv_mul_cancel₀ (by positivity)
      rw [mem_Icc, ← abs_le, neg_mul, abs_neg, abs_mul, abs_of_pos hε0]
      exact hle1
    have hmvt := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.exp) (f' := Real.exp)
      (fun y _ ↦ (Real.hasDerivAt_exp y).hasDerivWithinAt)
      (fun y hy ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos y)]
        exact Real.exp_le_exp.mpr hy.2)
      (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1) hmem
    simpa only [Real.norm_eq_abs, Real.exp_zero, sub_zero, neg_mul, abs_neg, abs_mul,
      abs_of_pos hε0] using hmvt
  rw [h1, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-ε * u) * |Real.exp (-ε * t) - 1|
      ≤ (ε * u)⁻¹ * (Real.exp 1 * (ε * |t|)) :=
        mul_le_mul hexp_u hexp_t (abs_nonneg _) (by positivity)
    _ = Real.exp 1 * |t| * u⁻¹ := by
        field_simp [hε0.ne', hu_pos.ne']

private lemma abs_dampedFbmPlus_le_tail (t β : ℝ) (hβ1 : β < 1 / 2) {ε x : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ (|t| + 1)⁻¹) (hx : x ≤ -(2 * |t| + 1)) :
    |dampedFbmPlus ε t β x| ≤
      (|β| * 2 ^ (1 - β) * |t| + Real.exp 1 * |t|) * (-x) ^ (β - 1) := by
  set u := -x
  have hu : 2 * |t| + 1 ≤ u := by dsimp [u]; linarith
  have hu_pos : 0 < u := by linarith [abs_nonneg t]
  have hut_pos : 0 < t - x := by linarith [neg_abs_le t]
  have htx : t - x = u + t := by dsimp [u]; ring
  rw [dampedFbmPlus_apply, dampedPosRpow_apply, dampedPosRpow_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd hut_pos h,
    ite_eq_left_iff.mpr fun h ↦ absurd hu_pos h, htx]
  have hsplit : Real.exp (-ε * (u + t)) * (u + t) ^ β - Real.exp (-ε * u) * u ^ β =
      Real.exp (-ε * (u + t)) * ((u + t) ^ β - u ^ β) +
        (Real.exp (-ε * (u + t)) - Real.exp (-ε * u)) * u ^ β := by ring
  rw [hsplit]
  have hterm1 : |Real.exp (-ε * (u + t)) * ((u + t) ^ β - u ^ β)| ≤
      |β| * 2 ^ (1 - β) * |t| * u ^ (β - 1) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (-ε * (u + t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [show 0 < u + t from by linarith])
    exact (mul_le_of_le_one_left (abs_nonneg _) hexp_le).trans
      (abs_rpow_add_sub_rpow_le t hβ1 hu)
  have hterm2 : |(Real.exp (-ε * (u + t)) - Real.exp (-ε * u)) * u ^ β| ≤
      Real.exp 1 * |t| * u ^ (β - 1) := by
    rcases eq_or_lt_of_le hε0 with rfl | hε_pos
    · simp only [neg_zero, zero_mul, sub_self, abs_zero, zero_mul]
      positivity
    · rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
      have hexp := abs_exp_neg_mul_sub_exp_neg_mul_le t hε_pos hε1 hu
      calc |Real.exp (-ε * (u + t)) - Real.exp (-ε * u)| * u ^ β
          ≤ (Real.exp 1 * |t| * u⁻¹) * u ^ β :=
            mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hu_pos.le _)
        _ = Real.exp 1 * |t| * u ^ (β - 1) := by
            rw [mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hu_pos, neg_add_eq_sub]
  exact (abs_add_le _ _).trans (by linarith)

private noncomputable def fbmPlusMajorant (t β x : ℝ) : ℝ :=
  if x ≤ -(2 * |t| + 1) then
    (|β| * 2 ^ (1 - β) * |t| + Real.exp 1 * |t|) * (-x) ^ (β - 1)
  else if x ≤ 2 * |t| + 1 then
    posRpow β (t - x) + posRpow β (-x)
  else 0

private lemma integrable_fbmPlusMajorant_sq (t : ℝ) {β : ℝ} (hβ0 : -1 / 2 < β)
    (hβ1 : β < 1 / 2) : Integrable (fun x : ℝ ↦ (fbmPlusMajorant t β x) ^ 2) volume := by
  set R : ℝ := 2 * |t| + 1
  have hR : 0 < R := by positivity
  set K : ℝ := |β| * 2 ^ (1 - β) * |t| + Real.exp 1 * |t|
  have hint_tail : IntegrableOn (fun x : ℝ ↦ (K * (-x) ^ (β - 1)) ^ 2) (Iic (-R)) := by
    have hIoi : IntegrableOn (fun u : ℝ ↦ K ^ 2 * u ^ (2 * β - 2)) (Ioi R) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : 2 * β - 2 < -1) hR).const_mul (K ^ 2)
    have hIic : IntegrableOn (fun x : ℝ ↦ K ^ 2 * (-x) ^ (2 * β - 2)) (Iic (-R)) := by
      have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (f := fun u : ℝ ↦ K ^ 2 * u ^ (2 * β - 2)) (Homeomorph.neg ℝ).measurableEmbedding
        (s := Ioi R)
      rw [neg_preimage, neg_Ioi] at h
      exact (h.2 hIoi).congr_set_ae Iio_ae_eq_Iic.symm
    refine hIic.congr_fun (fun x hx ↦ ?_) measurableSet_Iic
    dsimp only
    have hx_neg : 0 < -x := by linarith [mem_Iic.mp hx]
    rw [mul_pow, ← Real.rpow_natCast ((-x) ^ (β - 1)) 2, ← Real.rpow_mul hx_neg.le,
      Nat.cast_ofNat]
    congr 2
    ring
  have hint_mid : IntegrableOn (fun x : ℝ ↦ (posRpow β (t - x) + posRpow β (-x)) ^ 2)
      (Ioc (-R) R) := by
    have h1 := (integrableOn_posRpow_sq_Ioc t hβ0 R).const_mul 2
    have h2 := (integrableOn_posRpow_sq_Ioc 0 hβ0 R).const_mul 2
    refine (h1.add h2).mono' ?_ ?_
    · exact (((measurable_posRpow β).comp (measurable_const.sub measurable_id)).add
        ((measurable_posRpow β).comp measurable_neg)).pow_const 2 |>.aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun x _ ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply, zero_sub]
      nlinarith [sq_nonneg (posRpow β (t - x) - posRpow β (-x))]
  have h1 : IntegrableOn (fun x : ℝ ↦ (fbmPlusMajorant t β x) ^ 2) (Iic (-R)) :=
    hint_tail.congr_fun (fun x hx ↦ by
      rw [fbmPlusMajorant, ite_eq_left_iff.mpr fun h ↦ absurd (mem_Iic.mp hx) h])
      measurableSet_Iic
  have h2 : IntegrableOn (fun x : ℝ ↦ (fbmPlusMajorant t β x) ^ 2) (Ioc (-R) R) :=
    hint_mid.congr_fun (fun x hx ↦ by
      rw [fbmPlusMajorant, ite_eq_right_iff.mpr fun h ↦ absurd hx.1 (not_lt.mpr h),
        ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h]) measurableSet_Ioc
  have h3 : IntegrableOn (fun x : ℝ ↦ (fbmPlusMajorant t β x) ^ 2) (Ioi R) :=
    integrableOn_zero.congr_fun (fun x hx ↦ by
      have hgt : R < x := mem_Ioi.mp hx
      have hlt : -(2 * |t| + 1) < x := by linarith
      rw [fbmPlusMajorant, ite_eq_right_iff.mpr fun h ↦ absurd hlt (not_lt.mpr h),
        ite_eq_right_iff.mpr fun h ↦ absurd hgt (not_lt.mpr h), zero_pow (by norm_num)])
      measurableSet_Ioi
  have h12 : IntegrableOn (fun x : ℝ ↦ (fbmPlusMajorant t β x) ^ 2) (Iic R) := by
    rw [← Iic_union_Ioc_eq_Iic (by linarith : -R ≤ R)]
    exact h1.union h2
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := R)]
  exact h12.union h3

private lemma abs_dampedPosRpow_le_posRpow {ε : ℝ} (hε : 0 ≤ ε) (β u : ℝ) :
    |dampedPosRpow ε β u| ≤ posRpow β u := by
  rw [dampedPosRpow_apply, posRpow]
  split_ifs with hu
  · have hexp : Real.exp (-ε * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le _))]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hu.le _) hexp
  · simp

private lemma abs_dampedFbmPlus_le_majorant (t β : ℝ) (hβ1 : β < 1 / 2) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ (|t| + 1)⁻¹) (x : ℝ) :
    |dampedFbmPlus ε t β x| ≤ fbmPlusMajorant t β x := by
  rw [fbmPlusMajorant]
  split_ifs with hx1 hx2
  · exact abs_dampedFbmPlus_le_tail t β hβ1 hε0 hε1 hx1
  · rw [dampedFbmPlus_apply]
    calc |dampedPosRpow ε β (t - x) - dampedPosRpow ε β (-x)|
        ≤ |dampedPosRpow ε β (t - x)| + |dampedPosRpow ε β (-x)| := abs_sub _ _
      _ ≤ posRpow β (t - x) + posRpow β (-x) :=
          add_le_add (abs_dampedPosRpow_le_posRpow hε0 β (t - x))
            (abs_dampedPosRpow_le_posRpow hε0 β (-x))
  · have hgt : 2 * |t| + 1 < x := not_le.mp hx2
    have h1 : ¬ (0 < t - x) := by linarith [le_abs_self t]
    have h2 : ¬ (0 < -x) := by linarith [abs_nonneg t]
    simp [dampedFbmPlus_apply, dampedPosRpow_apply, h1, h2]

private lemma dampedFbmPlus_zero (t β x : ℝ) :
    dampedFbmPlus 0 t β x = fbmPlusKernel t β x := by
  simp [dampedFbmPlus_apply, dampedPosRpow_apply, fbmPlusKernel_apply]

/-- For `0 < H < 1`, the forward fractional difference kernel `fbmPlusKernel t (H - 1 / 2)`
belongs to `L²(ℝ)`. -/
theorem memLp_fbmPlusKernel {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (t : ℝ) :
    MemLp (fbmPlusKernel t (H - 1 / 2)) 2 volume := by
  set β : ℝ := H - 1 / 2
  have hβ_def : β = H - 1 / 2 := rfl
  have hβ0 : -1 / 2 < β := by linarith [hβ_def]
  have hβ1 : β < 1 / 2 := by linarith [hβ_def]
  refine (memLp_two_iff_integrable_sq (measurable_fbmPlusKernel t β).aestronglyMeasurable).2 ?_
  refine (integrable_fbmPlusMajorant_sq t hβ0 hβ1).mono'
    ((measurable_fbmPlusKernel t β).pow_const 2).aestronglyMeasurable ?_
  refine ae_of_all _ fun x ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _), ← dampedFbmPlus_zero]
  have habs := abs_dampedFbmPlus_le_majorant t β hβ1 le_rfl (by positivity) x
  nlinarith [abs_nonneg (dampedFbmPlus 0 t β x), sq_abs (dampedFbmPlus 0 t β x)]

/-- For `0 < H < 1`, the backward fractional difference kernel `fbmMinusKernel t (H - 1 / 2)`
belongs to `L²(ℝ)`. -/
theorem memLp_fbmMinusKernel {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (t : ℝ) :
    MemLp (fbmMinusKernel t (H - 1 / 2)) 2 volume := by
  have heq : fbmMinusKernel t (H - 1 / 2) = fun x ↦ fbmPlusKernel (-t) (H - 1 / 2) (-x) :=
    funext (fbmMinusKernel_eq_fbmPlusKernel_neg t (H - 1 / 2))
  rw [heq]
  exact (memLp_fbmPlusKernel hH0 hH1 (-t)).comp_measurePreserving
    (Measure.measurePreserving_neg volume)

/-- For `0 < H < 1`, the causal fBm kernel `causalFbmKernel σ H t` belongs to `L²(ℝ)`. -/
theorem memLp_causalFbmKernel {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (σ t : ℝ) :
    MemLp (causalFbmKernel σ H t) 2 volume := by
  have heq : causalFbmKernel σ H t = (σ * causalFbmConst H) • fbmPlusKernel t (H - 1 / 2) :=
    funext fun x ↦ causalFbmKernel_apply σ H t x
  rw [heq]
  exact (memLp_fbmPlusKernel hH0 hH1 t).const_smul (σ * causalFbmConst H)

/-- For `0 < H < 1`, the well-balanced fBm kernel `wellBalancedFbmKernel σ H t` belongs to
`L²(ℝ)`. -/
theorem memLp_wellBalancedFbmKernel {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (σ t : ℝ) :
    MemLp (wellBalancedFbmKernel σ H t) 2 volume := by
  have heq : wellBalancedFbmKernel σ H t =
      (σ * wellBalancedFbmConst H) •
        (fbmPlusKernel t (H - 1 / 2) - fbmMinusKernel t (H - 1 / 2)) :=
    funext fun x ↦ wellBalancedFbmKernel_apply σ H t x
  rw [heq]
  exact ((memLp_fbmPlusKernel hH0 hH1 t).sub
    (memLp_fbmMinusKernel hH0 hH1 t)).const_smul (σ * wellBalancedFbmConst H)

/-- For `ε > 0` and `β > -1`, `ProbabilityTheory.dampedPosRpow ε β` is Lebesgue integrable on
`ℝ`. -/
theorem integrable_dampedPosRpow {ε β : ℝ} (hε : 0 < ε) (hβ : -1 < β) :
    Integrable (dampedPosRpow ε β) volume := by
  have hind : dampedPosRpow ε β =
      Set.indicator (Ioi 0) (fun u : ℝ ↦ u ^ β * Real.exp (-(ε * u))) := by
    ext u
    by_cases hu : 0 < u <;> simp [dampedPosRpow_apply, hu, mul_comm]
  rw [hind, integrable_indicator_iff measurableSet_Ioi]
  simpa only [add_sub_cancel_right] using
    TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := β + 1) (by linarith) hε

/-- For `ε > 0` and `β > -1`, `ProbabilityTheory.dampedFbmPlus ε t β` is Lebesgue integrable on
`ℝ`. -/
theorem integrable_dampedFbmPlus {ε t β : ℝ} (hε : 0 < ε) (hβ : -1 < β) :
    Integrable (dampedFbmPlus ε t β) volume := by
  have heq : dampedFbmPlus ε t β =
      (fun x ↦ dampedPosRpow ε β (t - x)) - (fun x ↦ dampedPosRpow ε β (-x)) :=
    funext fun x ↦ dampedFbmPlus_apply ε t β x
  rw [heq]
  exact ((integrable_dampedPosRpow hε hβ).comp_sub_left t).sub
    ((integrable_dampedPosRpow hε hβ).comp_neg)

/-- For `0 ≤ ε ≤ (|t| + 1)⁻¹` and `-1 / 2 < β < 1 / 2`, the damped forward fractional difference
kernel `ProbabilityTheory.dampedFbmPlus ε t β` belongs to `L²(ℝ)`. -/
theorem memLp_dampedFbmPlus {ε t β : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ (|t| + 1)⁻¹)
    (hβ0 : -1 / 2 < β) (hβ1 : β < 1 / 2) :
    MemLp (dampedFbmPlus ε t β) 2 volume := by
  refine (memLp_two_iff_integrable_sq
    (measurable_dampedFbmPlus ε t β).aestronglyMeasurable).2 ?_
  refine (integrable_fbmPlusMajorant_sq t hβ0 hβ1).mono'
    ((measurable_dampedFbmPlus ε t β).pow_const 2).aestronglyMeasurable ?_
  refine ae_of_all _ fun x ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have habs := abs_dampedFbmPlus_le_majorant t β hβ1 hε0 hε1 x
  nlinarith [abs_nonneg (dampedFbmPlus ε t β x), sq_abs (dampedFbmPlus ε t β x)]

/-- For `-1 / 2 < β < 1 / 2`, the damped forward fractional difference kernel
`ProbabilityTheory.dampedFbmPlus ε t β` converges in `L²(ℝ)` to
`ProbabilityTheory.fbmPlusKernel t β` as `ε → 0⁺`. -/
theorem tendsto_sq_dampedFbmPlus (t : ℝ) {β : ℝ} (hβ0 : -1 / 2 < β) (hβ1 : β < 1 / 2) :
    Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, (dampedFbmPlus ε t β x - fbmPlusKernel t β x) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (F := fun ε x : ℝ ↦ (dampedFbmPlus ε t β x - fbmPlusKernel t β x) ^ 2)
    (f := fun _ : ℝ ↦ (0 : ℝ)) (l := 𝓝[>] (0 : ℝ)) (μ := (volume : Measure ℝ))
    (fun x : ℝ ↦ 4 * (fbmPlusMajorant t β x) ^ 2) ?_ ?_ ?_ ?_
  · simpa only [integral_zero] using hlim
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds (by positivity : (0 : ℝ) < (|t| + 1)⁻¹)] with ε hε _
    exact ((measurable_dampedFbmPlus ε t β).sub
      (measurable_fbmPlusKernel t β)).pow_const 2 |>.aestronglyMeasurable
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds (by positivity : (0 : ℝ) < (|t| + 1)⁻¹)] with ε hε hε0
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := abs_dampedFbmPlus_le_majorant t β hβ1 (le_of_lt hε0) (le_of_lt hε) x
    have h2 : |fbmPlusKernel t β x| ≤ fbmPlusMajorant t β x := by
      rw [← dampedFbmPlus_zero]
      exact abs_dampedFbmPlus_le_majorant t β hβ1 le_rfl (by positivity) x
    have hsub : |dampedFbmPlus ε t β x - fbmPlusKernel t β x| ≤ 2 * fbmPlusMajorant t β x := by
      linarith [abs_sub (dampedFbmPlus ε t β x) (fbmPlusKernel t β x)]
    nlinarith [abs_nonneg (dampedFbmPlus ε t β x - fbmPlusKernel t β x),
      sq_abs (dampedFbmPlus ε t β x - fbmPlusKernel t β x)]
  · exact (integrable_fbmPlusMajorant_sq t hβ0 hβ1).const_mul 4
  · refine ae_of_all _ fun x ↦ ?_
    have hterm : ∀ c : ℝ, Tendsto (fun ε : ℝ ↦ dampedPosRpow ε β c) (𝓝[>] 0)
        (𝓝 (posRpow β c)) := fun c ↦ by
      simp_rw [dampedPosRpow_apply]
      rw [posRpow]
      split_ifs with hc
      · have hexp : Tendsto (fun ε : ℝ ↦ Real.exp (-ε * c) * c ^ β) (𝓝[>] 0)
            (𝓝 (Real.exp (-0 * c) * c ^ β)) :=
          ((continuous_neg.mul continuous_const).rexp.mul continuous_const).continuousWithinAt
        simpa using hexp
      · exact tendsto_const_nhds
    have hsub := (hterm (t - x)).sub (hterm (-x))
    have hsq : Tendsto (fun ε : ℝ ↦ (dampedFbmPlus ε t β x - fbmPlusKernel t β x) ^ 2)
        (𝓝[>] 0) (𝓝 ((posRpow β (t - x) - posRpow β (-x) - fbmPlusKernel t β x) ^ 2)) :=
      (hsub.sub tendsto_const_nhds).pow 2
    simpa [fbmPlusKernel_apply, posRpow] using hsq

end ProbabilityTheory
