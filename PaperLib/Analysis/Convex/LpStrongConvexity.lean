/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.Basic.Real.Sign
public import PaperLib.Analysis.Convex.LpStrongConvex

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Monoid

/-!
# Kindermann Bregman Symmetry and $\mathbb{R}^\iota$ Extensions of $\ell_r$ Strong Convexity

This module extends `PaperLib.Analysis.Convex.LpStrongConvex` with Kindermann's scalar and
separable approximate Bregman symmetry inequalities and $\mathbb{R}^\iota$ coordinate-space
wrappers (`Convex.lpVecNorm`, `Convex.lpHalfNormSq`, `Convex.lpHalfNormSqGrad`), factoring the
norm carrier, differentiability, and Ball–Carlen–Lieb strong convexity onto `Convex.lpNorm`,
`Convex.lpSqPotential`, `Convex.lpSqGrad`, `Convex.strongConvex_lpSqPotential`, and
`Convex.ballCarlenLieb_piLp`:

1. **Scalar $\ell_r$ power potential and Kindermann approximate Bregman symmetry**:
   $\varphi_r(x) = |x|^r / r$, its continuous odd derivative $\varphi_r'$, its Bregman divergence
   $D_{\varphi_r}(a, b)$, and Kindermann's bound
   $D_{\varphi_r}(b, a) \le \frac{2}{r - 1} D_{\varphi_r}(a, b)$ (`Convex.lpPowerBregman_symm_le`).
2. **Coordinate-space $\ell_r$ wrappers on `ι → ℝ`**:
   `Convex.lpVecNorm`, `Convex.lpVecNormGrad`, `Convex.lpHalfNormSq`, and
   `Convex.lpHalfNormSqGrad`, factored onto `Convex.lpNorm` and `Convex.lpSqPotential` with
   dual-norm and `PiLp` bridges, Fr\'echet differentiability (`Convex.hasFDerivAt_lpVecNorm`,
   `Convex.hasFDerivAt_lpHalfNormSq`), the quadratic Bregman lower bound
   `Convex.lpHalfNormSq_bregman_ge` via `Convex.strongConvex_lpSqPotential`,
   `Convex.strongConvexOn_lpHalfNormSq`, and `Convex.ballCarlenLieb_lp` via
   `Convex.ballCarlenLieb_piLp` (re-exporting `Convex.strongConvexOn_piLp_half_norm_sq`,
   `Convex.strongConvexOn_piLp_half_norm_sq_of_ennreal`, `Convex.ballCarlenLieb_real`, and
   `Convex.ballCarlenLieb_piLp` from `PaperLib.Analysis.Convex.LpStrongConvex`).
3. **Separable $\ell_r$ Bregman symmetry**:
   coordinate-sum Bregman divergence `Convex.lpPowerSumBregman` and its symmetry bound
   `Convex.lpPowerSum_bregman_symm_le`.

## References

* K. Ball, E. A. Carlen, and E. H. Lieb, *Sharp uniform convexity and smoothness inequalities
  for trace norms*, Invent. Math. 115 (1994), 463–482.
* S. M. Kakade, S. Shalev-Shwartz, and A. Tewari, *Regularization techniques for learning with
  matrices*, J. Mach. Learn. Res. 13 (2012), 1865–1890.
* S. Kindermann, *Convex Tikhonov regularization in Banach spaces: New results on convergence
  rates*, J. Inverse Ill-Posed Probl. 27 (2019), no. 2, 193–211.
* Jack J. Mayo, *Minimax-Optimal Small-Loss Bounds for Online Linear Optimisation on $\ell_p$
  Balls*, arXiv:2610.36097 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Real Set Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace Convex

/-! ### Scalar $\ell_r$ power potential -/

section ScalarPower

/-- The scalar $\ell_r$ power potential `φ_r(x) = |x| ^ r / r`. -/
def lpPower (r x : ℝ) : ℝ := |x| ^ r / r

/-- Function-level unfolding of `Convex.lpPower`. -/
theorem lpPower_def (r : ℝ) : lpPower r = fun x ↦ |x| ^ r / r := by rfl

/-- Pointwise defining formula of `Convex.lpPower`. -/
theorem lpPower_apply (r x : ℝ) : lpPower r x = |x| ^ r / r := by rfl

@[simp, grind =]
theorem lpPower_zero (r : ℝ) : lpPower r 0 = 0 := by
  by_cases hr : r = 0 <;> simp [lpPower_apply, hr]

/-- Evenness of `Convex.lpPower`: `lpPower r (-x) = lpPower r x`. -/
theorem lpPower_neg (r x : ℝ) : lpPower r (-x) = lpPower r x := by
  simp [lpPower_apply, abs_neg]

/-- Nonnegativity of `Convex.lpPower` for `0 ≤ r`. -/
theorem lpPower_nonneg {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : 0 ≤ lpPower r x :=
  div_nonneg (rpow_nonneg (abs_nonneg x) r) hr

/-- Positive homogeneity of order `r` for `Convex.lpPower`. -/
theorem lpPower_smul (r c x : ℝ) : lpPower r (c * x) = |c| ^ r * lpPower r x := by
  rw [lpPower_apply, lpPower_apply, abs_mul, mul_rpow (abs_nonneg c) (abs_nonneg x),
    mul_div_assoc]

/-- The derivative of `lpPower r` for `1 < r`, written as an odd branch expression avoiding
`0 ^ (r - 1)` ambiguities. -/
def lpPowerDeriv (r x : ℝ) : ℝ :=
  if x = 0 then 0 else if 0 < x then x ^ (r - 1) else -((-x) ^ (r - 1))

/-- Function-level unfolding of `Convex.lpPowerDeriv`. -/
theorem lpPowerDeriv_def (r : ℝ) :
    lpPowerDeriv r =
      fun x ↦ if x = 0 then 0 else if 0 < x then x ^ (r - 1) else -((-x) ^ (r - 1)) := by rfl

/-- Pointwise defining formula of `Convex.lpPowerDeriv`. -/
theorem lpPowerDeriv_apply (r x : ℝ) :
    lpPowerDeriv r x =
      if x = 0 then 0 else if 0 < x then x ^ (r - 1) else -((-x) ^ (r - 1)) := by rfl

@[simp, grind =]
theorem lpPowerDeriv_zero (r : ℝ) : lpPowerDeriv r 0 = 0 := by
  simp [lpPowerDeriv_apply]

/-- Value of `Convex.lpPowerDeriv` at positive inputs. -/
theorem lpPowerDeriv_of_pos {r x : ℝ} (hx : 0 < x) : lpPowerDeriv r x = x ^ (r - 1) := by
  simp [lpPowerDeriv_apply, hx.ne', hx]

/-- Value of `Convex.lpPowerDeriv` at negative inputs. -/
theorem lpPowerDeriv_of_neg {r x : ℝ} (hx : x < 0) :
    lpPowerDeriv r x = -((-x) ^ (r - 1)) := by
  simp [lpPowerDeriv_apply, hx.ne, hx.not_gt]

/-- `Convex.lpPowerDeriv r x` equals `Real.sign x * |x| ^ (r - 1)`. -/
theorem lpPowerDeriv_eq_sign_mul (r x : ℝ) :
    lpPowerDeriv r x = Real.sign x * |x| ^ (r - 1) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [lpPowerDeriv_of_neg hx, Real.sign_of_neg hx, abs_of_neg hx, neg_one_mul]
  · simp
  · rw [lpPowerDeriv_of_pos hx, Real.sign_of_pos hx, abs_of_pos hx, one_mul]

/-- Oddness of `Convex.lpPowerDeriv`. -/
theorem lpPowerDeriv_neg (r x : ℝ) : lpPowerDeriv r (-x) = -lpPowerDeriv r x := by
  rw [lpPowerDeriv_eq_sign_mul, lpPowerDeriv_eq_sign_mul, Real.sign_neg, abs_neg, neg_mul]

/-- Euler homogeneity identity `lpPowerDeriv r x * x = |x| ^ r` for `r ≠ 0`. -/
theorem lpPowerDeriv_mul_self {r : ℝ} (hr : r ≠ 0) (x : ℝ) :
    lpPowerDeriv r x * x = |x| ^ r := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [lpPowerDeriv_of_neg hx, abs_of_neg hx,
      show -((-x) ^ (r - 1)) * x = (-x) ^ (r - 1) * (-x) by ring,
      ← rpow_add_one (neg_pos.mpr hx).ne', sub_add_cancel]
  · simp [hr]
  · rw [lpPowerDeriv_of_pos hx, abs_of_pos hx, ← rpow_add_one hx.ne', sub_add_cancel]

private theorem sign_mul_eq (c x : ℝ) : Real.sign (c * x) = Real.sign c * Real.sign x := by
  rcases lt_trichotomy c 0 with hc | rfl | hc <;>
    rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hc, Real.sign_of_neg hx,
      Real.sign_of_pos (mul_pos_of_neg_of_neg hc hx)]; ring
  · simp
  · rw [Real.sign_of_neg hc, Real.sign_of_pos hx,
      Real.sign_of_neg (mul_neg_of_neg_of_pos hc hx), neg_one_mul]
  · simp
  · simp
  · simp
  · rw [Real.sign_of_pos hc, Real.sign_of_neg hx,
      Real.sign_of_neg (mul_neg_of_pos_of_neg hc hx), one_mul]
  · simp
  · rw [Real.sign_of_pos hc, Real.sign_of_pos hx, Real.sign_of_pos (mul_pos hc hx), one_mul]

/-- Scaling identity `lpPowerDeriv r (c * x) * c = |c| ^ r * lpPowerDeriv r x` for `r ≠ 0`. -/
theorem lpPowerDeriv_smul_mul {r : ℝ} (hr : r ≠ 0) (c x : ℝ) :
    lpPowerDeriv r (c * x) * c = |c| ^ r * lpPowerDeriv r x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [hr]
  have hsc : Real.sign c * c = |c| := by
    rcases lt_or_gt_of_ne hc with h | h
    · rw [Real.sign_of_neg h, abs_of_neg h, neg_one_mul]
    · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]
  rw [lpPowerDeriv_eq_sign_mul, lpPowerDeriv_eq_sign_mul, sign_mul_eq, abs_mul,
    mul_rpow (abs_nonneg c) (abs_nonneg x)]
  calc Real.sign c * Real.sign x * (|c| ^ (r - 1) * |x| ^ (r - 1)) * c
      = (|c| ^ (r - 1) * (Real.sign c * c)) * (Real.sign x * |x| ^ (r - 1)) := by ring
    _ = (|c| ^ (r - 1) * |c|) * (Real.sign x * |x| ^ (r - 1)) := by rw [hsc]
    _ = |c| ^ r * (Real.sign x * |x| ^ (r - 1)) := by
        rw [← rpow_add_one (abs_pos.mpr hc).ne', sub_add_cancel]

/-- For `1 < r`, `lpPower r` is differentiable everywhere on `ℝ` with derivative
`lpPowerDeriv r x`. -/
theorem hasDerivAt_lpPower {r : ℝ} (hr : 1 < r) (x : ℝ) :
    HasDerivAt (lpPower r) (lpPowerDeriv r x) x := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr).ne'
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [lpPowerDeriv_of_neg hx]
    have hev : lpPower r =ᶠ[𝓝 x] fun y : ℝ ↦ (-y) ^ r / r := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [lpPower_apply, abs_of_neg hy]
    have hpow : HasDerivAt (fun y : ℝ ↦ (-y) ^ r) ((-1) * r * (-x) ^ (r - 1)) x :=
      (hasDerivAt_neg x).rpow_const (Or.inl (neg_pos.mpr hx).ne')
    have hdiv : HasDerivAt (fun y : ℝ ↦ (-y) ^ r / r) (-((-x) ^ (r - 1))) x := by
      convert hpow.div_const r using 1
      field_simp [hr0]
    exact hdiv.congr_of_eventuallyEq hev
  · rw [lpPowerDeriv_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hc : ContinuousAt (fun y : ℝ ↦ |y| ^ (r - 1) / r) 0 :=
      (continuousAt_id.abs.rpow_const (Or.inr (sub_pos.mpr hr).le)).div_const r
    have hlim : Tendsto (fun y : ℝ ↦ |y| ^ (r - 1) / r) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
      simpa only [abs_zero, zero_rpow (sub_pos.mpr hr).ne', zero_div] using ht
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (hlim.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
    rw [zero_add, lpPower_zero, sub_zero, smul_eq_mul, lpPower_apply, Real.norm_eq_abs,
      abs_mul, abs_inv, abs_div, abs_of_nonneg (rpow_nonneg (abs_nonneg y) r),
      abs_of_pos (zero_lt_one.trans hr), rpow_sub_one (abs_pos.mpr hy).ne']
    field_simp [(abs_pos.mpr hy).ne', hr0]
  · rw [lpPowerDeriv_of_pos hx]
    have hev : lpPower r =ᶠ[𝓝 x] fun y : ℝ ↦ y ^ r / r := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [lpPower_apply, abs_of_pos hy]
    have hpow : HasDerivAt (fun y : ℝ ↦ y ^ r) (1 * r * x ^ (r - 1)) x :=
      (hasDerivAt_id x).rpow_const (Or.inl hx.ne')
    have hdiv : HasDerivAt (fun y : ℝ ↦ y ^ r / r) (x ^ (r - 1)) x := by
      convert hpow.div_const r using 1
      field_simp [hr0]
    exact hdiv.congr_of_eventuallyEq hev

/-- Differentiability of `Convex.lpPower r` on `ℝ` for `1 < r`. -/
theorem differentiable_lpPower {r : ℝ} (hr : 1 < r) : Differentiable ℝ (lpPower r) :=
  fun x ↦ (hasDerivAt_lpPower hr x).differentiableAt

/-- Value of `deriv (lpPower r)` for `1 < r`. -/
theorem deriv_lpPower {r : ℝ} (hr : 1 < r) (x : ℝ) : deriv (lpPower r) x = lpPowerDeriv r x :=
  (hasDerivAt_lpPower hr x).deriv

/-- Continuity of `Convex.lpPowerDeriv r` for `1 < r`. -/
theorem continuous_lpPowerDeriv {r : ℝ} (hr : 1 < r) : Continuous (lpPowerDeriv r) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine ((continuousAt_id.neg.rpow_const
      (Or.inr (sub_pos.mpr hr).le)).neg).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    rw [lpPowerDeriv_of_neg hy]; rfl
  · change Tendsto (lpPowerDeriv r) (𝓝 0) (𝓝 (lpPowerDeriv r 0))
    rw [lpPowerDeriv_zero]
    have hlim : Tendsto (fun y : ℝ ↦ |y| ^ (r - 1)) (𝓝 0) (𝓝 0) := by
      have ht := ((continuousAt_id (x := (0 : ℝ))).abs.rpow_const
        (Or.inr (sub_pos.mpr hr).le)).tendsto
      simpa only [id_eq, abs_zero, zero_rpow (sub_pos.mpr hr).ne'] using ht
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (hlim.congr fun y ↦ ?_)
    rw [Real.norm_eq_abs, lpPowerDeriv_eq_sign_mul, abs_mul,
      abs_of_nonneg (rpow_nonneg (abs_nonneg y) _)]
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [Real.sign_of_neg hy, abs_neg, abs_one, one_mul]
    · simp [(sub_pos.mpr hr).ne']
    · rw [Real.sign_of_pos hy, abs_one, one_mul]
  · refine (continuousAt_id.rpow_const (Or.inr (sub_pos.mpr hr).le)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [lpPowerDeriv_of_pos hy]; rfl

/-- Strict monotonicity of `Convex.lpPowerDeriv r` on `ℝ` for `1 < r`. -/
theorem strictMono_lpPowerDeriv {r : ℝ} (hr : 1 < r) : StrictMono (lpPowerDeriv r) := by
  intro a b hab
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [lpPowerDeriv_of_neg ha, lpPowerDeriv_of_neg hb, neg_lt_neg_iff]
      exact rpow_lt_rpow (neg_pos.mpr hb).le (neg_lt_neg hab) hr1
    · rw [lpPowerDeriv_of_neg ha, lpPowerDeriv_zero, neg_lt_zero]
      exact rpow_pos_of_pos (neg_pos.mpr ha) _
    · rw [lpPowerDeriv_of_neg ha, lpPowerDeriv_of_pos hb]
      exact (neg_lt_zero.mpr (rpow_pos_of_pos (neg_pos.mpr ha) _)).trans
        (rpow_pos_of_pos hb _)
  · rw [lpPowerDeriv_zero, lpPowerDeriv_of_pos hab]
    exact rpow_pos_of_pos hab _
  · rw [lpPowerDeriv_of_pos ha, lpPowerDeriv_of_pos (ha.trans hab)]
    exact rpow_lt_rpow ha.le hab hr1

/-- The scalar $\ell_r$ Bregman divergence
`lpPowerBregman r a b = lpPower r a - lpPower r b - lpPowerDeriv r b * (a - b)`. -/
def lpPowerBregman (r a b : ℝ) : ℝ :=
  lpPower r a - lpPower r b - lpPowerDeriv r b * (a - b)

/-- Function-level unfolding of `Convex.lpPowerBregman`. -/
theorem lpPowerBregman_def (r : ℝ) :
    lpPowerBregman r = fun a b ↦ lpPower r a - lpPower r b - lpPowerDeriv r b * (a - b) := by
  rfl

/-- Pointwise defining formula of `Convex.lpPowerBregman`. -/
theorem lpPowerBregman_apply (r a b : ℝ) :
    lpPowerBregman r a b = lpPower r a - lpPower r b - lpPowerDeriv r b * (a - b) := by rfl

@[simp, grind =]
theorem lpPowerBregman_self (r a : ℝ) : lpPowerBregman r a a = 0 := by
  simp [lpPowerBregman_apply]

/-- Bregman divergence to `0`: `lpPowerBregman r a 0 = lpPower r a`. -/
theorem lpPowerBregman_zero_right (r a : ℝ) : lpPowerBregman r a 0 = lpPower r a := by
  simp [lpPowerBregman_apply]

/-- Bregman divergence from `0`: `lpPowerBregman r 0 b = (r - 1) / r * |b| ^ r` for `r ≠ 0`. -/
theorem lpPowerBregman_zero_left {r : ℝ} (hr : r ≠ 0) (b : ℝ) :
    lpPowerBregman r 0 b = (r - 1) / r * |b| ^ r := by
  rw [lpPowerBregman_apply, lpPower_zero, lpPower_apply, zero_sub, zero_sub, mul_neg,
    sub_neg_eq_add, lpPowerDeriv_mul_self hr b]
  field_simp [hr]
  ring

private theorem lpPower_sub_ge_slope {r : ℝ} (hr : 1 < r) {a b : ℝ} (hab : a < b) :
    lpPowerDeriv r a * (b - a) ≤ lpPower r b - lpPower r a ∧
      lpPower r b - lpPower r a ≤ lpPowerDeriv r b * (b - a) := by
  have hcont : ContinuousOn (lpPower r) (Icc a b) :=
    (differentiable_lpPower hr).continuous.continuousOn
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (lpPower r) (lpPowerDeriv r) hab hcont
    fun x _ ↦ hasDerivAt_lpPower hr x
  have hba : 0 < b - a := sub_pos.mpr hab
  have h1 : lpPower r b - lpPower r a = lpPowerDeriv r c * (b - a) := by
    rw [hslope, div_mul_cancel₀ _ hba.ne']
  rw [h1]
  exact ⟨mul_le_mul_of_nonneg_right ((strictMono_lpPowerDeriv hr).monotone hc.1.le) hba.le,
    mul_le_mul_of_nonneg_right ((strictMono_lpPowerDeriv hr).monotone hc.2.le) hba.le⟩

/-- Nonnegativity of `Convex.lpPowerBregman` for `1 < r`. -/
theorem lpPowerBregman_nonneg {r : ℝ} (hr : 1 < r) (a b : ℝ) :
    0 ≤ lpPowerBregman r a b := by
  rw [lpPowerBregman_apply]
  rcases lt_trichotomy a b with hab | rfl | hab
  · linarith [(lpPower_sub_ge_slope hr hab).2]
  · simp
  · linarith [(lpPower_sub_ge_slope hr hab).1]

/-- Scaling homogeneity of `Convex.lpPowerBregman` for `r ≠ 0`. -/
theorem lpPowerBregman_smul {r : ℝ} (hr : r ≠ 0) (c a b : ℝ) :
    lpPowerBregman r (c * a) (c * b) = |c| ^ r * lpPowerBregman r a b := by
  rw [lpPowerBregman_apply, lpPowerBregman_apply, lpPower_smul, lpPower_smul, ← mul_sub c a b,
    ← mul_assoc, lpPowerDeriv_smul_mul hr c b, mul_assoc]
  ring

private theorem lpPowerBregman_one_symm_nonneg {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) {x : ℝ}
    (hx : 0 ≤ x) :
    (r - 1) * lpPowerBregman r 1 x ≤ lpPowerBregman r x 1 := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr1).ne'
  rcases hx.eq_or_lt with rfl | hxpos
  · rw [lpPowerBregman_zero_left hr0 1, lpPowerBregman_zero_right, lpPower_apply]
    simp only [abs_one, one_rpow]
    ring_nf
    rfl
  · have hgm := geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hr2) (sub_nonneg.mpr hr1.le)
      hx zero_le_one (by ring : (2 - r) + (r - 1) = 1)
    rw [one_rpow, mul_one, mul_one] at hgm
    have hmul := mul_le_mul_of_nonneg_right hgm (rpow_nonneg hx (r - 1))
    have hpow1 : x ^ (2 - r) * x ^ (r - 1) = x := by
      rw [← rpow_add hxpos, show (2 - r) + (r - 1) = 1 by ring, rpow_one]
    have hpow2 : x ^ (r - 1) * x = x ^ r := by rw [← rpow_add_one hxpos.ne', sub_add_cancel]
    rw [hpow1, add_mul, mul_assoc, mul_comm x (x ^ (r - 1)), hpow2] at hmul
    have hb1 : lpPowerBregman r 1 x = 1 / r - x ^ r / r - x ^ (r - 1) + x ^ r := by
      rw [lpPowerBregman_apply, lpPower_apply, lpPower_apply, lpPowerDeriv_of_pos hxpos,
        abs_one, one_rpow, abs_of_pos hxpos]
      calc 1 / r - x ^ r / r - x ^ (r - 1) * (1 - x)
          = 1 / r - x ^ r / r - x ^ (r - 1) + x ^ (r - 1) * x := by ring
        _ = 1 / r - x ^ r / r - x ^ (r - 1) + x ^ r := by rw [hpow2]
    have hb2 : lpPowerBregman r x 1 = x ^ r / r - 1 / r - (x - 1) := by
      rw [lpPowerBregman_apply, lpPower_apply, lpPower_apply, lpPowerDeriv_of_pos one_pos,
        one_rpow, abs_of_pos hxpos, abs_one, one_rpow, one_mul]
    rw [hb1, hb2]
    have hid : (r - 1) * (1 / r - x ^ r / r - x ^ (r - 1) + x ^ r) -
        (x ^ r / r - 1 / r - (x - 1)) = x - ((2 - r) * x ^ r + (r - 1) * x ^ (r - 1)) := by
      field_simp [hr0]; ring
    linarith

private theorem lpPowerBregman_one_symm_neg {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) {x : ℝ}
    (hx : x < 0) :
    (r - 1) * lpPowerBregman r 1 x ≤ 2 * lpPowerBregman r x 1 := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr1).ne'
  set t : ℝ := -x
  have ht : 0 < t := neg_pos.mpr hx
  have hgm := geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hr1.le) (sub_nonneg.mpr hr2)
    ht.le zero_le_one (by ring : (r - 1) + (2 - r) = 1)
  rw [one_rpow, mul_one, mul_one] at hgm
  have hpow : t ^ (r - 1) * t = t ^ r := by rw [← rpow_add_one ht.ne', sub_add_cancel]
  have hb1 : lpPowerBregman r 1 x = 1 / r - t ^ r / r + t ^ (r - 1) + t ^ r := by
    rw [lpPowerBregman_apply, lpPower_apply, lpPower_apply, lpPowerDeriv_of_neg hx,
      abs_one, one_rpow, abs_of_neg hx]
    change 1 / r - t ^ r / r - -(t ^ (r - 1)) * (1 - x) = _
    rw [show 1 - x = 1 + t by simp [t]; ring]
    calc 1 / r - t ^ r / r - -(t ^ (r - 1)) * (1 + t)
        = 1 / r - t ^ r / r + t ^ (r - 1) + t ^ (r - 1) * t := by ring
      _ = 1 / r - t ^ r / r + t ^ (r - 1) + t ^ r := by rw [hpow]
  have hb2 : lpPowerBregman r x 1 = t ^ r / r - 1 / r + t + 1 := by
    rw [lpPowerBregman_apply, lpPower_apply, lpPower_apply, lpPowerDeriv_of_pos one_pos,
      one_rpow, abs_of_neg hx, abs_one, one_rpow, one_mul]
    change t ^ r / r - 1 / r - (x - 1) = _
    simp [t]; ring
  rw [hb1, hb2]
  have hr1_pos : 0 < r - 1 := sub_pos.mpr hr1
  have hr1_le : r - 1 ≤ 1 := sub_le_iff_le_add.mpr (by linarith)
  have hsq : (r - 1) ^ 2 ≤ 2 := by nlinarith
  have h1 : 0 ≤ (2 - (r - 1) ^ 2) / r * t ^ r :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hsq) (hrpos_le hr1)) (rpow_nonneg ht.le r)
  have h2 : 0 ≤ (2 - (r - 1) ^ 2) * t := mul_nonneg (sub_nonneg.mpr hsq) ht.le
  have h3 : 0 ≤ (r - 1) ^ 3 / r := div_nonneg (pow_nonneg hr1_pos.le 3) (hrpos_le hr1)
  have hbound : (r - 1) * (1 / r - t ^ r / r + t ^ (r - 1) + t ^ r) ≤
      (r - 1) * (1 / r - t ^ r / r + ((r - 1) * t + (2 - r)) + t ^ r) := by gcongr
  have hdiff : 2 * (t ^ r / r - 1 / r + t + 1) -
      (r - 1) * (1 / r - t ^ r / r + ((r - 1) * t + (2 - r)) + t ^ r) =
      (2 - (r - 1) ^ 2) / r * t ^ r + (2 - (r - 1) ^ 2) * t + (r - 1) ^ 3 / r := by
    field_simp [hr0]; ring
  linarith
where
  hrpos_le {r : ℝ} (hr1 : 1 < r) : 0 ≤ r := (zero_lt_one.trans hr1).le

/-- **Kindermann scalar approximate Bregman symmetry** (2019): for `1 < r ≤ 2` and `a, b : ℝ`,
`lpPowerBregman r b a ≤ (2 / (r - 1)) * lpPowerBregman r a b`. -/
theorem lpPowerBregman_symm_le {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (a b : ℝ) :
    lpPowerBregman r b a ≤ (2 / (r - 1)) * lpPowerBregman r a b := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr1).ne'
  have hr1_pos : 0 < r - 1 := sub_pos.mpr hr1
  rw [← mul_le_mul_iff_left₀ hr1_pos, mul_right_comm, div_mul_cancel₀ _ hr1_pos.ne',
    mul_comm _ (r - 1)]
  by_cases hb : b = 0
  · subst hb
    rw [lpPowerBregman_zero_left hr0 a, lpPowerBregman_zero_right, lpPower_apply]
    have hsq : (r - 1) ^ 2 ≤ 2 := by nlinarith
    have ha : 0 ≤ |a| ^ r / r :=
      div_nonneg (rpow_nonneg (abs_nonneg a) r) (zero_lt_one.trans hr1).le
    calc (r - 1) * ((r - 1) / r * |a| ^ r) = (r - 1) ^ 2 * (|a| ^ r / r) := by ring
      _ ≤ 2 * (|a| ^ r / r) := mul_le_mul_of_nonneg_right hsq ha
  · have hlhs : lpPowerBregman r b a = |b| ^ r * lpPowerBregman r 1 (a / b) := by
      rw [show lpPowerBregman r b a = lpPowerBregman r (b * 1) (b * (a / b)) by
        congr 1 <;> field_simp [hb]]
      exact lpPowerBregman_smul hr0 b 1 (a / b)
    have hrhs : lpPowerBregman r a b = |b| ^ r * lpPowerBregman r (a / b) 1 := by
      rw [show lpPowerBregman r a b = lpPowerBregman r (b * (a / b)) (b * 1) by
        congr 1 <;> field_simp [hb]]
      exact lpPowerBregman_smul hr0 b (a / b) 1
    rw [hlhs, hrhs]
    have hbase : (r - 1) * lpPowerBregman r 1 (a / b) ≤ 2 * lpPowerBregman r (a / b) 1 := by
      rcases le_or_gt 0 (a / b) with h | h
      · exact (lpPowerBregman_one_symm_nonneg hr1 hr2 h).trans
          (le_mul_of_one_le_left (lpPowerBregman_nonneg hr1 _ _) one_le_two)
      · exact lpPowerBregman_one_symm_neg hr1 hr2 h
    calc (r - 1) * (|b| ^ r * lpPowerBregman r 1 (a / b))
        = |b| ^ r * ((r - 1) * lpPowerBregman r 1 (a / b)) := by ring
      _ ≤ |b| ^ r * (2 * lpPowerBregman r (a / b) 1) :=
          mul_le_mul_of_nonneg_left hbase (rpow_nonneg (abs_nonneg b) r)
      _ = 2 * (|b| ^ r * lpPowerBregman r (a / b) 1) := by ring

end ScalarPower

/-! ### Finite-dimensional $\ell_r$ norm, gradients, and squared-half potential -/

section VectorLpNorm

variable {ι : Type*} [Fintype ι]

private def toEuclid (v : ι → ℝ) : EuclideanSpace ℝ (Fin (Fintype.card ι)) :=
  WithLp.toLp 2 (v ∘ (Fintype.equivFin ι).symm)

private lemma toEuclid_apply (v : ι → ℝ) (i : ι) :
    toEuclid v (Fintype.equivFin ι i) = v i := by
  simp [toEuclid]

private lemma toEuclid_zero : toEuclid (0 : ι → ℝ) = 0 := by
  ext j; simp [toEuclid]

private lemma toEuclid_neg (v : ι → ℝ) : toEuclid (-v) = -toEuclid v := by
  ext j; simp [toEuclid]

private lemma toEuclid_add (u v : ι → ℝ) : toEuclid (u + v) = toEuclid u + toEuclid v := by
  ext j; simp [toEuclid]

private lemma toEuclid_sub (u v : ι → ℝ) : toEuclid (u - v) = toEuclid u - toEuclid v := by
  ext j; simp [toEuclid]

private lemma toEuclid_smul (c : ℝ) (v : ι → ℝ) : toEuclid (c • v) = c • toEuclid v := by
  ext j; simp [toEuclid]

private lemma toEuclid_eq_zero_iff (v : ι → ℝ) : toEuclid v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by subst h; exact toEuclid_zero⟩
  have hj := congrArg (fun z : EuclideanSpace ℝ (Fin (Fintype.card ι)) ↦
    z (Fintype.equivFin ι i)) h
  simpa [toEuclid_apply] using hj

private def toEuclidCLM : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (Fintype.card ι)) where
  toFun := toEuclid
  map_add' := toEuclid_add
  map_smul' := toEuclid_smul
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ continuous_apply ((Fintype.equivFin ι).symm j))

private lemma toEuclidCLM_apply (v : ι → ℝ) : toEuclidCLM v = toEuclid v := rfl

/-- The finite-dimensional $\ell_r$ norm `‖v‖_r = (∑ i, |v i| ^ r) ^ (1 / r)` on `ι → ℝ`,
factored onto `Convex.lpNorm` for `0 < r`. -/
def lpVecNorm (r : ℝ) (v : ι → ℝ) : ℝ :=
  if 0 < r then lpNorm (ENNReal.ofReal r) (toEuclid v)
  else (∑ i : ι, |v i| ^ r) ^ (1 / r)

private lemma lpVecNorm_of_pos {r : ℝ} (hr : 0 < r) (v : ι → ℝ) :
    lpVecNorm r v = lpNorm (ENNReal.ofReal r) (toEuclid v) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hr h

/-- Pointwise defining formula of `Convex.lpVecNorm`. -/
theorem lpVecNorm_apply (r : ℝ) (v : ι → ℝ) :
    lpVecNorm r v = (∑ i : ι, |v i| ^ r) ^ (1 / r) := by
  by_cases hr : 0 < r
  · rw [lpVecNorm_of_pos hr, lpNorm_ofReal_eq_sum hr]
    congr 1
    exact (Fintype.equivFin ι).symm.sum_comp fun i ↦ |v i| ^ r
  · exact ite_eq_right_iff.mpr fun h ↦ absurd h hr

/-- Function-level unfolding of `Convex.lpVecNorm`. -/
theorem lpVecNorm_def (r : ℝ) :
    lpVecNorm (ι := ι) r = fun v ↦ (∑ i : ι, |v i| ^ r) ^ (1 / r) :=
  funext (lpVecNorm_apply r)

@[simp]
theorem lpVecNorm_zero {r : ℝ} (hr : r ≠ 0) : lpVecNorm r (0 : ι → ℝ) = 0 := by
  simp [lpVecNorm_apply, hr]

/-- Nonnegativity of `Convex.lpVecNorm`. -/
theorem lpVecNorm_nonneg (r : ℝ) (v : ι → ℝ) : 0 ≤ lpVecNorm r v := by
  by_cases hr : 0 < r
  · rw [lpVecNorm_of_pos hr]
    exact lpNorm_nonneg _ _
  · rw [lpVecNorm_apply]
    exact rpow_nonneg (sum_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) r) _

/-- `r`-th power of `Convex.lpVecNorm`: `lpVecNorm r v ^ r = ∑ i, |v i| ^ r` for `r ≠ 0`. -/
theorem lpVecNorm_rpow {r : ℝ} (hr : r ≠ 0) (v : ι → ℝ) :
    lpVecNorm r v ^ r = ∑ i : ι, |v i| ^ r := by
  rw [lpVecNorm_apply, ← rpow_mul (sum_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) r),
    one_div_mul_cancel hr, rpow_one]

/-- Definiteness of `Convex.lpVecNorm` for `0 < r`: `lpVecNorm r v = 0 ↔ v = 0`. -/
theorem lpVecNorm_eq_zero_iff {r : ℝ} (hr : 0 < r) (v : ι → ℝ) :
    lpVecNorm r v = 0 ↔ v = 0 := by
  rw [lpVecNorm_of_pos hr, lpNorm_eq_zero_iff, toEuclid_eq_zero_iff]

/-- Positivity of `Convex.lpVecNorm` for `0 < r`: `0 < lpVecNorm r v ↔ v ≠ 0`. -/
theorem lpVecNorm_pos_iff {r : ℝ} (hr : 0 < r) (v : ι → ℝ) :
    0 < lpVecNorm r v ↔ v ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (lpVecNorm_nonneg r v), ne_comm]
  simp only [ne_eq, lpVecNorm_eq_zero_iff hr v]

/-- Evenness of `Convex.lpVecNorm`. -/
theorem lpVecNorm_neg (r : ℝ) (v : ι → ℝ) : lpVecNorm r (-v) = lpVecNorm r v := by
  by_cases hr : 0 < r
  · simp [lpVecNorm_of_pos hr, toEuclid_neg]
  · simp [lpVecNorm_apply, abs_neg]

/-- Positive homogeneity of `Convex.lpVecNorm` for `0 < r`. -/
theorem lpVecNorm_smul {r : ℝ} (hr : 0 < r) (c : ℝ) (v : ι → ℝ) :
    lpVecNorm r (c • v) = |c| * lpVecNorm r v := by
  rw [lpVecNorm_apply, lpVecNorm_apply]
  have hsum : ∑ i : ι, |(c • v) i| ^ r = |c| ^ r * ∑ i : ι, |v i| ^ r := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_rpow (abs_nonneg c) (abs_nonneg (v i))]
  rw [hsum, mul_rpow (rpow_nonneg (abs_nonneg c) r)
    (sum_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) r),
    ← rpow_mul (abs_nonneg c), mul_one_div_cancel hr.ne', rpow_one]

/-- Coordinatewise bound `|v i| ≤ lpVecNorm r v` for `0 < r`. -/
theorem abs_le_lpVecNorm {r : ℝ} (hr : 0 < r) (v : ι → ℝ) (i : ι) :
    |v i| ≤ lpVecNorm r v := by
  rw [lpVecNorm_of_pos hr, ← toEuclid_apply v i]
  exact abs_apply_le_lpNorm (ENNReal.ofReal_pos.mpr hr) (toEuclid v) (Fintype.equivFin ι i)

/-- Sup-norm bound `‖v‖ ≤ lpVecNorm r v` on `ι → ℝ` for `0 < r`. -/
theorem norm_le_lpVecNorm {r : ℝ} (hr : 0 < r) (v : ι → ℝ) : ‖v‖ ≤ lpVecNorm r v :=
  (pi_norm_le_iff_of_nonneg (lpVecNorm_nonneg r v)).mpr fun i ↦ abs_le_lpVecNorm hr v i

/-- Triangle inequality (Minkowski) for `Convex.lpVecNorm` when `1 ≤ r`. -/
theorem lpVecNorm_add_le {r : ℝ} (hr : 1 ≤ r) (u v : ι → ℝ) :
    lpVecNorm r (u + v) ≤ lpVecNorm r u + lpVecNorm r v := by
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hq : 1 ≤ ENNReal.ofReal r := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr
  rw [lpVecNorm_of_pos hrpos, lpVecNorm_of_pos hrpos, lpVecNorm_of_pos hrpos, toEuclid_add]
  exact lpNorm_add_le hq (toEuclid u) (toEuclid v)

/-- Canonical bridge between `Convex.lpVecNorm` and `PiLp (ENNReal.ofReal r) (fun _ : ι ↦ ℝ)`:
`lpVecNorm r (WithLp.ofLp v) = ‖v‖` for `0 < r`. -/
theorem lpVecNorm_ofLp_eq_norm {r : ℝ} (hr : 0 < r)
    (v : PiLp (ENNReal.ofReal r) (fun _ : ι ↦ ℝ)) :
    lpVecNorm r (WithLp.ofLp v) = ‖v‖ := by
  have htoReal : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr.le
  rw [PiLp.norm_eq_sum (by rw [htoReal]; exact hr), lpVecNorm_apply]
  simp [htoReal, Real.norm_eq_abs]

/-- Canonical bridge from `PiLp` to `Convex.lpVecNorm`:
`‖WithLp.toLp (ENNReal.ofReal r) v‖ = lpVecNorm r v` for `0 < r`. -/
theorem norm_toLp_eq_lpVecNorm {r : ℝ} (hr : 0 < r) (v : ι → ℝ) :
    ‖WithLp.toLp (ENNReal.ofReal r) v‖ = lpVecNorm r v := by
  rw [← lpVecNorm_ofLp_eq_norm hr (WithLp.toLp (ENNReal.ofReal r) v)]

/-- `i`-th coordinate of the gradient of `lpVecNorm r`, equal to
`lpPowerDeriv r (v i) / lpVecNorm r v ^ (r - 1)`. At `v = 0` this vanishes identically. -/
def lpVecNormGrad (r : ℝ) (v : ι → ℝ) (i : ι) : ℝ :=
  lpPowerDeriv r (v i) / lpVecNorm r v ^ (r - 1)

/-- Function-level unfolding of `Convex.lpVecNormGrad`. -/
theorem lpVecNormGrad_def (r : ℝ) :
    lpVecNormGrad (ι := ι) r = fun v i ↦ lpPowerDeriv r (v i) / lpVecNorm r v ^ (r - 1) := by rfl

/-- Pointwise defining formula of `Convex.lpVecNormGrad`. -/
theorem lpVecNormGrad_apply (r : ℝ) (v : ι → ℝ) (i : ι) :
    lpVecNormGrad r v i = lpPowerDeriv r (v i) / lpVecNorm r v ^ (r - 1) := by rfl

@[simp]
theorem lpVecNormGrad_zero (r : ℝ) (i : ι) : lpVecNormGrad r (0 : ι → ℝ) i = 0 := by
  simp [lpVecNormGrad_apply]

/-- Fr\'echet differentiability of `Convex.lpVecNorm r` away from `0` for `1 < r`. -/
theorem hasFDerivAt_lpVecNorm {r : ℝ} (hr : 1 < r) {v : ι → ℝ} (hv : v ≠ 0) :
    HasFDerivAt (lpVecNorm r)
      (∑ i : ι, lpVecNormGrad r v i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) v := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr).ne'
  have hcoord : ∀ i : ι, HasFDerivAt (fun w : ι → ℝ ↦ |w i| ^ r)
      ((r * lpPowerDeriv r (v i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) v := fun i ↦ by
    have hpow := ((hasDerivAt_lpPower hr (v i)).comp_hasFDerivAt v
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt).const_mul r
    convert hpow using 1
    · ext w; rw [Function.comp_apply, lpPower_apply, mul_div_cancel₀ _ hr0]; rfl
    · rw [smul_smul]
  have hsum : HasFDerivAt (fun w : ι → ℝ ↦ ∑ i : ι, |w i| ^ r)
      (∑ i : ι, (r * lpPowerDeriv r (v i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) v := by
    simpa only [Finset.sum_apply] using HasFDerivAt.fun_sum (u := univ) fun i _ ↦ hcoord i
  have hnorm_pos : 0 < lpVecNorm r v := (lpVecNorm_pos_iff (zero_lt_one.trans hr) v).mpr hv
  have hS_pos : 0 < ∑ i : ι, |v i| ^ r := by
    rw [← lpVecNorm_rpow hr0 v]; exact rpow_pos_of_pos hnorm_pos r
  have hrpow := hsum.rpow_const (p := 1 / r) (Or.inl hS_pos.ne')
  have hcoeff : ((1 / r) * (∑ i : ι, |v i| ^ r) ^ (1 / r - 1)) * r =
      (lpVecNorm r v ^ (r - 1))⁻¹ := by
    rw [← lpVecNorm_rpow hr0 v, ← rpow_mul hnorm_pos.le, ← rpow_neg hnorm_pos.le]
    have hexp : r * (1 / r - 1) = -(r - 1) := by field_simp [hr0]; ring
    rw [hexp]
    field_simp [hr0]
  have hderiv_eq : ((1 / r) * (∑ i : ι, |v i| ^ r) ^ (1 / r - 1)) •
      ∑ i : ι, (r * lpPowerDeriv r (v i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i =
      ∑ i : ι, lpVecNormGrad r v i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i := by
    rw [smul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, show (1 / r * (∑ j : ι, |v j| ^ r) ^ (1 / r - 1)) * (r * lpPowerDeriv r (v i)) =
        ((1 / r * (∑ j : ι, |v j| ^ r) ^ (1 / r - 1)) * r) * lpPowerDeriv r (v i) by ring,
      hcoeff, lpVecNormGrad_apply, div_eq_mul_inv, mul_comm]
  rw [hderiv_eq] at hrpow
  rw [lpVecNorm_def]
  exact hrpow

/-- Norming-functional pairing identity `∑ i, lpVecNormGrad r v i * v i = lpVecNorm r v`
for `0 < r`. -/
theorem inner_lpVecNormGrad_self {r : ℝ} (hr : 0 < r) (v : ι → ℝ) :
    ∑ i : ι, lpVecNormGrad r v i * v i = lpVecNorm r v := by
  by_cases hv : v = 0
  · subst hv; simp [hr.ne']
  have hpos : 0 < lpVecNorm r v := (lpVecNorm_pos_iff hr v).mpr hv
  calc ∑ i : ι, lpVecNormGrad r v i * v i
      = (∑ i : ι, lpPowerDeriv r (v i) * v i) / lpVecNorm r v ^ (r - 1) := by
          simp_rw [lpVecNormGrad_apply, div_mul_eq_mul_div, ← sum_div]
    _ = (∑ i : ι, |v i| ^ r) / lpVecNorm r v ^ (r - 1) := by
          congr 1; exact sum_congr rfl fun i _ ↦ lpPowerDeriv_mul_self hr.ne' (v i)
    _ = lpVecNorm r v ^ r / lpVecNorm r v ^ (r - 1) := by rw [lpVecNorm_rpow hr.ne' v]
    _ = lpVecNorm r v := by
          rw [rpow_sub_one hpos.ne', div_div_eq_mul_div,
            mul_div_cancel_left₀ _ (rpow_pos_of_pos hpos r).ne']

/-- Unit dual norm of `lpVecNormGrad r v` in $\ell_s$ when `r.HolderConjugate s` and `v ≠ 0`. -/
theorem lpVecNorm_lpVecNormGrad_eq_one {r s : ℝ} (hrs : r.HolderConjugate s) {v : ι → ℝ}
    (hv : v ≠ 0) :
    lpVecNorm s (lpVecNormGrad r v) = 1 := by
  have hr : 0 < r := hrs.pos
  have hpos : 0 < lpVecNorm r v := (lpVecNorm_pos_iff hr v).mpr hv
  have hden_pos : 0 < lpVecNorm r v ^ (r - 1) := rpow_pos_of_pos hpos _
  have hexp : (r - 1) * s = r := by
    have h := hrs.inv_add_inv_eq_one
    have hr0 : r ≠ 0 := hr.ne'
    have hs0 : s ≠ 0 := hrs.symm.pos.ne'
    field_simp [hr0, hs0] at h ⊢
    linarith
  have hsum : ∑ i : ι, |lpVecNormGrad r v i| ^ s = 1 := by
    calc ∑ i : ι, |lpVecNormGrad r v i| ^ s
        = ∑ i : ι, (|v i| ^ (r - 1) / lpVecNorm r v ^ (r - 1)) ^ s := by
            refine sum_congr rfl fun i _ ↦ ?_
            rw [lpVecNormGrad_apply, abs_div, abs_of_pos hden_pos, lpPowerDeriv_eq_sign_mul,
              abs_mul,
              abs_of_nonneg (rpow_nonneg (abs_nonneg (v i)) _)]
            rcases lt_trichotomy (v i) 0 with hlt | h0 | hgt
            · rw [Real.sign_of_neg hlt, abs_neg, abs_one, one_mul]
            · simp [h0, hrs.sub_one_pos.ne']
            · rw [Real.sign_of_pos hgt, abs_one, one_mul]
      _ = (∑ i : ι, |v i| ^ r) / lpVecNorm r v ^ r := by
            simp_rw [div_rpow (rpow_nonneg (abs_nonneg _) _) hden_pos.le,
              ← rpow_mul (abs_nonneg _), ← rpow_mul hpos.le, hexp, ← sum_div]
      _ = 1 := by rw [← lpVecNorm_rpow hr.ne' v, div_self (rpow_pos_of_pos hpos r).ne']
  rw [lpVecNorm_apply, hsum, one_rpow]

/-- Hölder inequality in `Convex.lpVecNorm` form. -/
theorem sum_mul_le_lpVecNorm_mul_lpVecNorm {r s : ℝ} (hrs : r.HolderConjugate s) (w v : ι → ℝ) :
    ∑ i : ι, w i * v i ≤ lpVecNorm s w * lpVecNorm r v := by
  simpa only [lpVecNorm_apply] using Real.inner_le_Lp_mul_Lq (univ : Finset ι) w v hrs.symm

/-- Dual-norm characterization of `Convex.lpVecNorm r v` for `r.HolderConjugate s`. -/
theorem lpVecNorm_eq_dual {r s : ℝ} (hrs : r.HolderConjugate s) (v : ι → ℝ) :
    IsGreatest ((fun w : ι → ℝ ↦ ∑ i : ι, w i * v i) '' {w | lpVecNorm s w ≤ 1})
      (lpVecNorm r v) := by
  refine ⟨?_, ?_⟩
  · by_cases hv : v = 0
    · refine ⟨0, ?_, ?_⟩
      · simp [lpVecNorm_zero hrs.symm.ne_zero]
      · simp [hv, lpVecNorm_zero hrs.pos.ne']
    · refine ⟨lpVecNormGrad r v, ?_, inner_lpVecNormGrad_self hrs.pos v⟩
      simp [lpVecNorm_lpVecNormGrad_eq_one hrs hv]
  · rintro _ ⟨w, hw, rfl⟩
    exact (sum_mul_le_lpVecNorm_mul_lpVecNorm hrs w v).trans
      (by simpa using mul_le_mul_of_nonneg_right hw (lpVecNorm_nonneg r v))

/-- Squared-half $\ell_r$ potential `G_r(v) = ‖v‖_r ^ 2 / 2`, factored onto
`Convex.lpSqPotential` for `0 < r`. -/
def lpHalfNormSq (r : ℝ) (v : ι → ℝ) : ℝ :=
  if 0 < r then lpSqPotential r 0 (toEuclid v) else lpVecNorm r v ^ 2 / 2

private lemma lpHalfNormSq_of_pos {r : ℝ} (hr : 0 < r) (v : ι → ℝ) :
    lpHalfNormSq r v = lpSqPotential r 0 (toEuclid v) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hr h

/-- Pointwise defining formula of `Convex.lpHalfNormSq`. -/
theorem lpHalfNormSq_apply (r : ℝ) (v : ι → ℝ) :
    lpHalfNormSq r v = lpVecNorm r v ^ 2 / 2 := by
  by_cases hr : 0 < r
  · rw [lpHalfNormSq_of_pos hr, lpSqPotential_def, sub_zero, ← lpVecNorm_of_pos hr]
    ring
  · exact ite_eq_right_iff.mpr fun h ↦ absurd h hr

/-- Function-level unfolding of `Convex.lpHalfNormSq`. -/
theorem lpHalfNormSq_def (r : ℝ) :
    lpHalfNormSq (ι := ι) r = fun v ↦ lpVecNorm r v ^ 2 / 2 :=
  funext (lpHalfNormSq_apply r)

@[simp]
theorem lpHalfNormSq_zero {r : ℝ} (hr : r ≠ 0) : lpHalfNormSq r (0 : ι → ℝ) = 0 := by
  simp [lpHalfNormSq_apply, lpVecNorm_zero hr]

/-- Nonnegativity of `Convex.lpHalfNormSq`. -/
theorem lpHalfNormSq_nonneg (r : ℝ) (v : ι → ℝ) : 0 ≤ lpHalfNormSq r v := by
  rw [lpHalfNormSq_apply]; positivity

/-- Canonical `PiLp` bridge: `lpHalfNormSq r (WithLp.ofLp v) = ‖v‖ ^ 2 / 2` for `0 < r`. -/
theorem lpHalfNormSq_ofLp_eq {r : ℝ} (hr : 0 < r)
    (v : PiLp (ENNReal.ofReal r) (fun _ : ι ↦ ℝ)) :
    lpHalfNormSq r (WithLp.ofLp v) = ‖v‖ ^ 2 / 2 := by
  rw [lpHalfNormSq_apply, lpVecNorm_ofLp_eq_norm hr]

/-- `i`-th coordinate of the gradient of `lpHalfNormSq r`: `lpVecNorm r v * lpVecNormGrad r v i`. -/
def lpHalfNormSqGrad (r : ℝ) (v : ι → ℝ) (i : ι) : ℝ :=
  lpVecNorm r v * lpVecNormGrad r v i

/-- Function-level unfolding of `Convex.lpHalfNormSqGrad`. -/
theorem lpHalfNormSqGrad_def (r : ℝ) :
    lpHalfNormSqGrad (ι := ι) r = fun v i ↦ lpVecNorm r v * lpVecNormGrad r v i := by rfl

/-- Pointwise defining formula of `Convex.lpHalfNormSqGrad`. -/
theorem lpHalfNormSqGrad_apply (r : ℝ) (v : ι → ℝ) (i : ι) :
    lpHalfNormSqGrad r v i = lpVecNorm r v * lpVecNormGrad r v i := by rfl

@[simp]
theorem lpHalfNormSqGrad_zero (r : ℝ) (i : ι) :
    lpHalfNormSqGrad r (0 : ι → ℝ) i = 0 := by
  simp [lpHalfNormSqGrad_apply]

/-- Branch-free representation
`lpHalfNormSqGrad r v i = lpVecNorm r v ^ (2 - r) * lpPowerDeriv r (v i)` for `0 < r`. -/
theorem lpHalfNormSqGrad_eq_rpow_mul {r : ℝ} (hr : 0 < r) (v : ι → ℝ) (i : ι) :
    lpHalfNormSqGrad r v i = lpVecNorm r v ^ (2 - r) * lpPowerDeriv r (v i) := by
  by_cases hv : v = 0
  · subst hv; simp
  have hpos : 0 < lpVecNorm r v := (lpVecNorm_pos_iff hr v).mpr hv
  have hpow : lpVecNorm r v / lpVecNorm r v ^ (r - 1) = lpVecNorm r v ^ (2 - r) := by
    rw [div_eq_mul_inv, ← rpow_neg hpos.le, mul_comm, ← rpow_add_one hpos.ne']
    congr 1; ring
  rw [lpHalfNormSqGrad_apply, lpVecNormGrad_apply, ← mul_div_assoc, mul_comm (lpVecNorm r v),
    mul_div_assoc, hpow, mul_comm]

private lemma abs_rpow_sub_two_mul_self (r t : ℝ) : |t| ^ (r - 2) * t = lpPowerDeriv r t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [lpPowerDeriv_of_neg ht, abs_of_neg ht,
      show (-t) ^ (r - 2) * t = -((-t) ^ (r - 2) * (-t)) by ring,
      ← rpow_add_one (neg_pos.mpr ht).ne', show r - 2 + 1 = r - 1 by ring]
  · simp
  · rw [lpPowerDeriv_of_pos ht, abs_of_pos ht, ← rpow_add_one ht.ne',
      show r - 2 + 1 = r - 1 by ring]

private lemma lpHalfNormSqGrad_eq_lpSqGrad {r : ℝ} (hr : 0 < r) (v : ι → ℝ) (i : ι) :
    lpHalfNormSqGrad r v i = lpSqGrad r 0 (toEuclid v) (Fintype.equivFin ι i) := by
  rw [lpHalfNormSqGrad_eq_rpow_mul hr, lpSqGrad_apply, sub_zero, ← lpVecNorm_of_pos hr,
    toEuclid_apply, mul_assoc, abs_rpow_sub_two_mul_self]

private lemma inner_lpSqGrad_toEuclid {r : ℝ} (hr : 0 < r) (v h : ι → ℝ) :
    ⟪lpSqGrad r 0 (toEuclid v), toEuclid h⟫_ℝ = ∑ i : ι, lpHalfNormSqGrad r v i * h i := by
  rw [PiLp.inner_apply, ← (Fintype.equivFin ι).sum_comp]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Real.inner_apply, toEuclid_apply, ← lpHalfNormSqGrad_eq_lpSqGrad hr, mul_comm]

/-- Euler identity `∑ i, lpHalfNormSqGrad r v i * v i = lpVecNorm r v ^ 2` for `0 < r`. -/
theorem inner_lpHalfNormSqGrad_self {r : ℝ} (hr : 0 < r) (v : ι → ℝ) :
    ∑ i : ι, lpHalfNormSqGrad r v i * v i = lpVecNorm r v ^ 2 := by
  calc ∑ i : ι, lpHalfNormSqGrad r v i * v i
      = lpVecNorm r v * ∑ i : ι, lpVecNormGrad r v i * v i := by
          rw [mul_sum]; refine sum_congr rfl fun i _ ↦ ?_; rw [lpHalfNormSqGrad_apply, mul_assoc]
    _ = lpVecNorm r v ^ 2 := by rw [inner_lpVecNormGrad_self hr v, sq]

/-- Global Fr\'echet differentiability of `Convex.lpHalfNormSq r` on `ι → ℝ` for `1 < r`,
factored onto `Convex.hasGradientAt_lpSqPotential`. -/
theorem hasFDerivAt_lpHalfNormSq {r : ℝ} (hr : 1 < r) (v : ι → ℝ) :
    HasFDerivAt (lpHalfNormSq r)
      (∑ i : ι, lpHalfNormSqGrad r v i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) v := by
  have hrpos : 0 < r := zero_lt_one.trans hr
  have hfun : lpHalfNormSq (ι := ι) r = fun w ↦ lpSqPotential r 0 (toEuclidCLM w) := by
    ext w
    exact lpHalfNormSq_of_pos hrpos w
  rw [hfun]
  have hgrad := (hasGradientAt_lpSqPotential hr 0 (toEuclid v)).hasFDerivAt
  have hcomp := hgrad.comp v (toEuclidCLM (ι := ι)).hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    toEuclidCLM_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact inner_lpSqGrad_toEuclid hrpos v h

/-- Global Fr\'echet differentiability of `Convex.lpHalfNormSq r` on `ι → ℝ` for `1 < r`. -/
theorem differentiable_lpHalfNormSq {r : ℝ} (hr : 1 < r) :
    Differentiable ℝ (lpHalfNormSq (ι := ι) r) :=
  fun v ↦ (hasFDerivAt_lpHalfNormSq hr v).differentiableAt

end VectorLpNorm

/-! ### Strong convexity and Ball–Carlen–Lieb inequalities -/

section StrongConvexity

variable {ι : Type*} [Fintype ι]

/-- **Strong convexity Bregman lower bound for `G_r(v) = ‖v‖_r ^ 2 / 2`** ($1 < r \le 2$),
factored onto `Convex.strongConvex_lpSqPotential`:
`((r - 1) / 2) * lpVecNorm r (v' - v) ^ 2 ≤
lpHalfNormSq r v' - lpHalfNormSq r v - ∑ i, lpHalfNormSqGrad r v i * (v' i - v i)`. -/
theorem lpHalfNormSq_bregman_ge {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (v v' : ι → ℝ) :
    ((r - 1) / 2) * lpVecNorm r (v' - v) ^ 2 ≤
      lpHalfNormSq r v' - lpHalfNormSq r v - ∑ i : ι, lpHalfNormSqGrad r v i * (v' i - v i) := by
  have hrpos : 0 < r := zero_lt_one.trans hr1
  have hsc := strongConvex_lpSqPotential hr1 hr2 (toEuclid v) (toEuclid v') 0
  rw [← toEuclid_sub, ← lpVecNorm_of_pos hrpos, ← lpHalfNormSq_of_pos hrpos v',
    ← lpHalfNormSq_of_pos hrpos v, inner_lpSqGrad_toEuclid hrpos v (v' - v)] at hsc
  simpa only [Pi.sub_apply] using hsc

/-- Convex-combination strong convexity inequality for `Convex.lpHalfNormSq r` on `ι → ℝ`
($1 < r \le 2$), factored onto `Convex.lpSqPotential_convex_comb_le`. -/
theorem lpHalfNormSq_strongConvex_ineq {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (u v : ι → ℝ) :
    lpHalfNormSq r (a • u + b • v) ≤
      a * lpHalfNormSq r u + b * lpHalfNormSq r v -
        a * b * ((r - 1) / 2) * lpVecNorm r (u - v) ^ 2 := by
  have hrpos : 0 < r := zero_lt_one.trans hr1
  have hcc := lpSqPotential_convex_comb_le hr1 hr2 0 (toEuclid u) (toEuclid v) ha hb hab
  rw [← toEuclid_smul, ← toEuclid_smul, ← toEuclid_add, ← toEuclid_sub,
    ← lpHalfNormSq_of_pos hrpos, ← lpHalfNormSq_of_pos hrpos u, ← lpHalfNormSq_of_pos hrpos v,
    ← lpVecNorm_of_pos hrpos] at hcc
  linarith

/-- `Convex.lpHalfNormSq r` is `(r - 1)`-strongly convex on `ι → ℝ` (with respect to the
canonical sup norm) for `1 < r ≤ 2`. -/
theorem strongConvexOn_lpHalfNormSq {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) :
    StrongConvexOn Set.univ (r - 1) (lpHalfNormSq (ι := ι) r) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hineq := lpHalfNormSq_strongConvex_ineq hr1 hr2 ha hb hab u v
  have hnorm : ‖u - v‖ ^ 2 ≤ lpVecNorm r (u - v) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_lpVecNorm (zero_lt_one.trans hr1) (u - v)) 2
  have hm := mul_le_mul_of_nonneg_left hnorm
    (mul_nonneg (mul_nonneg ha hb) (div_nonneg (sub_pos.mpr hr1).le zero_le_two))
  simp only [smul_eq_mul]
  linarith

/-- **Finite-dimensional $\ell_r$ Ball–Carlen–Lieb 2-point inequality** ($1 < r \le 2$),
factored onto `Convex.ballCarlenLieb_piLp`. -/
theorem ballCarlenLieb_lp {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (u v : ι → ℝ) :
    (lpVecNorm r ((1 / 2 : ℝ) • (u + v)) ^ 2 +
        (r - 1) * lpVecNorm r ((1 / 2 : ℝ) • (u - v)) ^ 2) ^ (r / 2) ≤
      (lpVecNorm r u ^ r + lpVecNorm r v ^ r) / 2 := by
  have hrpos : 0 < r := zero_lt_one.trans hr1
  have hb := ballCarlenLieb_piLp hr1 hr2
    (WithLp.toLp (ENNReal.ofReal r) u) (WithLp.toLp (ENNReal.ofReal r) v)
  have hadd : (1 / 2 : ℝ) • (WithLp.toLp (ENNReal.ofReal r) u +
      WithLp.toLp (ENNReal.ofReal r) v) =
      WithLp.toLp (ENNReal.ofReal r) ((1 / 2 : ℝ) • (u + v)) := rfl
  have hsub : (1 / 2 : ℝ) • (WithLp.toLp (ENNReal.ofReal r) u -
      WithLp.toLp (ENNReal.ofReal r) v) =
      WithLp.toLp (ENNReal.ofReal r) ((1 / 2 : ℝ) • (u - v)) := rfl
  rwa [hadd, hsub, norm_toLp_eq_lpVecNorm hrpos, norm_toLp_eq_lpVecNorm hrpos,
    norm_toLp_eq_lpVecNorm hrpos, norm_toLp_eq_lpVecNorm hrpos] at hb

end StrongConvexity

/-! ### Separable $\ell_r$ Bregman divergence and witnesses -/

section SeparableBregman

variable {ι : Type*} [Fintype ι]

/-- Separable $\ell_r$ power potential `P_r(v) = ∑ i, lpPower r (v i)`. -/
def lpPowerSum (r : ℝ) (v : ι → ℝ) : ℝ := ∑ i : ι, lpPower r (v i)

/-- Function-level unfolding of `Convex.lpPowerSum`. -/
theorem lpPowerSum_def (r : ℝ) :
    lpPowerSum (ι := ι) r = fun v ↦ ∑ i : ι, lpPower r (v i) := by rfl

/-- Pointwise defining formula of `Convex.lpPowerSum`. -/
theorem lpPowerSum_apply (r : ℝ) (v : ι → ℝ) :
    lpPowerSum r v = ∑ i : ι, lpPower r (v i) := by rfl

@[simp]
theorem lpPowerSum_zero (r : ℝ) : lpPowerSum r (0 : ι → ℝ) = 0 := by
  simp [lpPowerSum_apply]

/-- Separable $\ell_r$ Bregman divergence `∑ i, lpPowerBregman r (u i) (v i)`. -/
def lpPowerSumBregman (r : ℝ) (u v : ι → ℝ) : ℝ :=
  ∑ i : ι, lpPowerBregman r (u i) (v i)

/-- Function-level unfolding of `Convex.lpPowerSumBregman`. -/
theorem lpPowerSumBregman_def (r : ℝ) :
    lpPowerSumBregman (ι := ι) r = fun u v ↦ ∑ i : ι, lpPowerBregman r (u i) (v i) := by rfl

/-- Pointwise defining formula of `Convex.lpPowerSumBregman`. -/
theorem lpPowerSumBregman_apply (r : ℝ) (u v : ι → ℝ) :
    lpPowerSumBregman r u v = ∑ i : ι, lpPowerBregman r (u i) (v i) := by rfl

@[simp, grind =]
theorem lpPowerSumBregman_self (r : ℝ) (v : ι → ℝ) : lpPowerSumBregman r v v = 0 := by
  simp [lpPowerSumBregman_apply]

/-- Expansion of `Convex.lpPowerSumBregman` as `P_r(u) - P_r(v) - ∑ i, φ_r'(v_i)(u_i - v_i)`. -/
theorem lpPowerSumBregman_eq_sub (r : ℝ) (u v : ι → ℝ) :
    lpPowerSumBregman r u v =
      lpPowerSum r u - lpPowerSum r v - ∑ i : ι, lpPowerDeriv r (v i) * (u i - v i) := by
  simp only [lpPowerSumBregman_apply, lpPowerBregman_apply, lpPowerSum_apply, sum_sub_distrib]

/-- Nonnegativity of `Convex.lpPowerSumBregman` for `1 < r`. -/
theorem lpPowerSumBregman_nonneg {r : ℝ} (hr : 1 < r) (u v : ι → ℝ) :
    0 ≤ lpPowerSumBregman r u v :=
  sum_nonneg fun i _ ↦ lpPowerBregman_nonneg hr (u i) (v i)

/-- **Kindermann separable $\ell_r$ approximate Bregman symmetry** (2019): for `1 < r ≤ 2`
and `u, v : ι → ℝ`, `lpPowerSumBregman r v u ≤ (2 / (r - 1)) * lpPowerSumBregman r u v`. -/
theorem lpPowerSum_bregman_symm_le {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (u v : ι → ℝ) :
    lpPowerSumBregman r v u ≤ (2 / (r - 1)) * lpPowerSumBregman r u v := by
  rw [lpPowerSumBregman_apply, lpPowerSumBregman_apply, mul_sum]
  exact sum_le_sum fun i _ ↦ lpPowerBregman_symm_le hr1 hr2 (u i) (v i)

end SeparableBregman

section Witnesses

private theorem four_rpow_three_halves : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← rpow_natCast (2 : ℝ) 2, Nat.cast_ofNat,
    ← rpow_mul zero_le_two]
  norm_num

private theorem sixteen_rpow_three_halves : (16 : ℝ) ^ (3 / 2 : ℝ) = 64 := by
  rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← rpow_natCast (4 : ℝ) 2, Nat.cast_ofNat,
    ← rpow_mul zero_le_four]
  norm_num

/-- Non-degenerate scalar Ball–Carlen–Lieb witness at `r = 3 / 2`, `a = 16`, `b = 4`,
verifying strict inequality `118 ^ (3 / 4) < 36`. -/
private theorem ballCarlenLieb_real_witness :
    let r : ℝ := 3 / 2
    let a : ℝ := 16
    let b : ℝ := 4
    (((a + b) / 2) ^ 2 + (r - 1) * ((a - b) / 2) ^ 2) ^ (r / 2) ≤
      (|a| ^ r + |b| ^ r) / 2 ∧
      (((a + b) / 2) ^ 2 + (r - 1) * ((a - b) / 2) ^ 2) ^ (r / 2) <
        (|a| ^ r + |b| ^ r) / 2 := by
  refine ⟨ballCarlenLieb_real (by norm_num) (by norm_num) 16 4, ?_⟩
  have hlhs : (((16 + 4 : ℝ) / 2) ^ 2 + (3 / 2 - 1) * ((16 - 4) / 2) ^ 2) ^ ((3 / 2 : ℝ) / 2) =
      (118 : ℝ) ^ ((3 : ℝ) / 4) := by norm_num
  have hrhs : (|(16 : ℝ)| ^ (3 / 2 : ℝ) + |(4 : ℝ)| ^ (3 / 2 : ℝ)) / 2 = 36 := by
    norm_num [sixteen_rpow_three_halves, four_rpow_three_halves]
  rw [hlhs, hrhs]
  have hpow4 : ((118 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) < (36 : ℝ) ^ (4 : ℕ) := by
    rw [← rpow_natCast ((118 : ℝ) ^ ((3 : ℝ) / 4)) 4, Nat.cast_ofNat, ← rpow_mul (by norm_num)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) hpow4

/-- Non-degenerate `Fin 2` witness for `Convex.lpHalfNormSq_bregman_ge` at `r = 3 / 2`,
`v = ![4, 0]`, `v' = ![0, 4]`. -/
private theorem lpHalfNormSq_bregman_ge_witness :
    let r : ℝ := 3 / 2
    let v : Fin 2 → ℝ := ![4, 0]
    let v' : Fin 2 → ℝ := ![0, 4]
    ((r - 1) / 2) * lpVecNorm r (v' - v) ^ 2 ≤
      lpHalfNormSq r v' - lpHalfNormSq r v - ∑ i : Fin 2, lpHalfNormSqGrad r v i * (v' i - v i) ∧
      ((r - 1) / 2) * lpVecNorm r (v' - v) ^ 2 < 16 := by
  refine ⟨lpHalfNormSq_bregman_ge (by norm_num) (by norm_num) ![4, 0] ![0, 4], ?_⟩
  have hsub :
      lpVecNorm (3 / 2 : ℝ) ((![0, 4] : Fin 2 → ℝ) - ![4, 0]) = (16 : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [lpVecNorm_apply, Fin.sum_univ_two]
    simp [four_rpow_three_halves]
    norm_num
  rw [hsub, ← rpow_natCast ((16 : ℝ) ^ ((2 : ℝ) / 3)) 2, Nat.cast_ofNat,
    ← rpow_mul (by norm_num)]
  have h4 := rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 16)
    (by norm_num : (2 : ℝ) / 3 * 2 < 3 / 2)
  linarith [h4, sixteen_rpow_three_halves]

/-- Non-degenerate asymmetric `Fin 2` witness for `Convex.lpPowerSum_bregman_symm_le` at
`r = 3 / 2`, `u = ![0, 0]`, `v = ![1, 4]`, showing `D(v, u) = 6 > 3 = D(u, v)` while
`D(v, u) ≤ 4 * D(u, v) = 12`. -/
private theorem lpPowerSum_bregman_symm_le_witness :
    let r : ℝ := 3 / 2
    let u : Fin 2 → ℝ := ![0, 0]
    let v : Fin 2 → ℝ := ![1, 4]
    lpPowerSumBregman r v u ≤ (2 / (r - 1)) * lpPowerSumBregman r u v ∧
      lpPowerSumBregman r v u = 6 ∧ lpPowerSumBregman r u v = 3 := by
  refine ⟨lpPowerSum_bregman_symm_le (by norm_num) (by norm_num) ![0, 0] ![1, 4], ?_, ?_⟩
  · rw [lpPowerSumBregman_apply, Fin.sum_univ_two]
    simp [lpPowerBregman_zero_right, lpPower_apply, four_rpow_three_halves]
    norm_num
  · rw [lpPowerSumBregman_apply, Fin.sum_univ_two]
    simp [lpPowerBregman_zero_left (by norm_num : (3 / 2 : ℝ) ≠ 0), four_rpow_three_halves]
    norm_num

end Witnesses

end Convex
