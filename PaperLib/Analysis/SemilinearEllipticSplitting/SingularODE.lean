/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.MeasureTheory.Integral.Cosh

/-!
# Singular Radial ODE Solver and Stability Estimates

This module develops a unified global solver and quantitative stability theory for singular
radial second-order ODEs
$$y''(r) + \frac{N - 1}{r} y'(r) = H(r, y(r)), \qquad y(0) = y_0,\quad y'(0) = 0,$$
valid for all dimensions $N \ge 1$ and continuous, uniformly $y$-Lipschitz forcing $H$.

We also provide the extended and clamped superlinear nonlinearities `gExt`, `gClamp`, and their
derivatives `gExtDeriv`, `gClampDeriv` for $p > 2$, together with a second-order Taylor estimate
on compact positive intervals.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction NNReal

namespace TauCeti

section SingularODE

/-! ### Section 1: Extended and clamped superlinear nonlinearities -/

/-- The extended radial nonlinearity `g(u) = u - (max 0 u)^(p - 1)`, which is `C¹` on all of `ℝ`
for every `p > 2`. -/
noncomputable def gExt (p u : ℝ) : ℝ :=
  u - (max 0 u) ^ (p - 1)

/-- Derivative of `gExt`: `g'(u) = 1 - (p - 1) * (max 0 u)^(p - 2)`. -/
noncomputable def gExtDeriv (p u : ℝ) : ℝ :=
  1 - (p - 1) * (max 0 u) ^ (p - 2)

/-- Globally Lipschitz clamped nonlinearity matching `gExt` on `(-∞, M]`. -/
noncomputable def gClamp (p M u : ℝ) : ℝ :=
  u - (max 0 (min u M)) ^ (p - 1)

/-- Bounded continuous derivative weight matching `gExtDeriv` on `(-∞, M]`. -/
noncomputable def gClampDeriv (p M u : ℝ) : ℝ :=
  1 - (p - 1) * (max 0 (min u M)) ^ (p - 2)

lemma gExt_of_nonneg {p u : ℝ} (hu : 0 ≤ u) :
    gExt p u = u - u ^ (p - 1) := by
  simp [gExt, max_eq_right hu]

lemma gExtDeriv_of_nonneg {p u : ℝ} (hu : 0 ≤ u) :
    gExtDeriv p u = 1 - (p - 1) * u ^ (p - 2) := by
  simp [gExtDeriv, max_eq_right hu]

lemma gClamp_eq_gExt {p M u : ℝ} (hu : u ≤ M) :
    gClamp p M u = gExt p u := by
  simp [gClamp, gExt, min_eq_left hu]

lemma gClampDeriv_eq_gExtDeriv {p M u : ℝ} (hu : u ≤ M) :
    gClampDeriv p M u = gExtDeriv p u := by
  simp [gClampDeriv, gExtDeriv, min_eq_left hu]

@[simp]
lemma gClamp_zero {p M : ℝ} (hp : 2 < p) : gClamp p M 0 = 0 := by
  simp [gClamp, Real.zero_rpow (by linarith : p - 1 ≠ 0)]

lemma continuous_gExt {p : ℝ} (hp : 2 < p) : Continuous (gExt p) := by
  unfold gExt
  exact continuous_id.sub
    ((continuous_const.max continuous_id).rpow_const fun _ ↦ Or.inr (by linarith))

lemma continuous_gExtDeriv {p : ℝ} (hp : 2 < p) : Continuous (gExtDeriv p) := by
  unfold gExtDeriv
  exact continuous_const.sub
    (continuous_const.mul
      ((continuous_const.max continuous_id).rpow_const fun _ ↦ Or.inr (by linarith)))

lemma continuous_gClamp {p M : ℝ} (hp : 2 < p) : Continuous (gClamp p M) := by
  unfold gClamp
  exact continuous_id.sub
    ((continuous_const.max (continuous_id.min continuous_const)).rpow_const
      fun _ ↦ Or.inr (by linarith))

lemma continuous_gClampDeriv {p M : ℝ} (hp : 2 < p) : Continuous (gClampDeriv p M) := by
  unfold gClampDeriv
  exact continuous_const.sub
    (continuous_const.mul
      ((continuous_const.max (continuous_id.min continuous_const)).rpow_const
        fun _ ↦ Or.inr (by linarith)))

/-- For `p > 2`, `u ↦ (max 0 u)^(p - 1)` is differentiable everywhere on `ℝ` with derivative
`(p - 1) * (max 0 u)^(p - 2)`. -/
lemma hasDerivAt_max_zero_rpow {p : ℝ} (hp : 2 < p) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max 0 t) ^ (p - 1))
      ((p - 1) * (max 0 u) ^ (p - 2)) u := by
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · have hzero : (fun t : ℝ ↦ (max 0 t) ^ (p - 1)) =ᶠ[𝓝 u] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      rw [max_eq_left (le_of_lt ht), Real.zero_rpow (by linarith)]
    have hval : (p - 1) * (max 0 u) ^ (p - 2) = 0 := by
      rw [max_eq_left hlt.le, Real.zero_rpow (by linarith), mul_zero]
    rw [hval]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hzero
  · have hval : (p - 1) * (max 0 (0 : ℝ)) ^ (p - 2) = 0 := by
      rw [max_self, Real.zero_rpow (by linarith), mul_zero]
    rw [hval, hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (a := fun t : ℝ ↦ |t| ^ (p - 2)) (fun t ↦ ?_) ?_
    · by_cases ht : t = 0
      · subst ht
        simp [Real.zero_rpow (by linarith : p - 2 ≠ 0)]
      · rw [zero_add, max_self, Real.zero_rpow (by linarith : p - 1 ≠ 0), sub_zero, smul_eq_mul,
          norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv,
          abs_of_nonneg (Real.rpow_nonneg (le_max_left 0 t) _)]
        have hle : max 0 t ≤ |t| := max_le (abs_nonneg t) (le_abs_self t)
        have hpow : (max 0 t) ^ (p - 1) ≤ |t| ^ (p - 1) :=
          Real.rpow_le_rpow (le_max_left 0 t) hle (by linarith)
        have habs_pos : 0 < |t| := abs_pos.mpr ht
        calc |t|⁻¹ * (max 0 t) ^ (p - 1)
            ≤ |t|⁻¹ * |t| ^ (p - 1) := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr habs_pos.le)
          _ = |t| ^ (p - 2) := by
              rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add habs_pos, Real.rpow_one,
                ← mul_assoc, inv_mul_cancel₀ habs_pos.ne', one_mul]
    · have hcont : Continuous (fun t : ℝ ↦ |t| ^ (p - 2)) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
      have h0 : |(0 : ℝ)| ^ (p - 2) = 0 := by
        rw [abs_zero, Real.zero_rpow (by linarith : p - 2 ≠ 0)]
      have hten : Tendsto (fun t : ℝ ↦ |t| ^ (p - 2)) (𝓝 0) (𝓝 0) := by
        simpa only [h0] using (hcont.continuousAt (x := (0 : ℝ))).tendsto
      exact hten.mono_left nhdsWithin_le_nhds
  · have hpos : (fun t : ℝ ↦ (max 0 t) ^ (p - 1)) =ᶠ[𝓝 u] (fun t : ℝ ↦ t ^ (p - 1)) := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      rw [max_eq_right (le_of_lt ht)]
    have hderiv := Real.hasDerivAt_rpow_const (x := u) (p := p - 1) (Or.inl hgt.ne')
    rw [show p - 1 - 1 = p - 2 by ring] at hderiv
    rw [max_eq_right hgt.le]
    exact hderiv.congr_of_eventuallyEq hpos

lemma hasDerivAt_gExt {p : ℝ} (hp : 2 < p) (u : ℝ) :
    HasDerivAt (gExt p) (gExtDeriv p u) u := by
  change HasDerivAt (fun t : ℝ ↦ t - (max 0 t) ^ (p - 1))
    (1 - (p - 1) * (max 0 u) ^ (p - 2)) u
  exact (hasDerivAt_id' u).sub (hasDerivAt_max_zero_rpow hp u)

/-- Derivative of `(max 0 u)^p / p - u^2 / 2` is `-gExt p u`. -/
lemma hasDerivAt_radPotential {p : ℝ} (hp : 2 < p) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max 0 t) ^ p / p - t ^ 2 / 2) (-gExt p u) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (max 0 t) ^ p) (p * (max 0 u) ^ (p - 1)) u := by
    have hp1 : 2 < p + 1 := by linarith
    have h := hasDerivAt_max_zero_rpow hp1 u
    have he1 : p + 1 - 1 = p := by ring
    have he2 : p + 1 - 2 = p - 1 := by ring
    rwa [he1, he2] at h
  have h2 : HasDerivAt (fun t : ℝ ↦ (max 0 t) ^ p / p) ((max 0 u) ^ (p - 1)) u := by
    convert h1.div_const p using 1
    field_simp [(by linarith : p ≠ 0)]
  have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) u u := by
    convert ((hasDerivAt_pow 2 u).div_const 2) using 1
    ring
  convert h2.sub h3 using 1
  simp [gExt]

/-- Lipschitz constant for `gClamp p M`. -/
noncomputable def gLipConst (p M : ℝ) : ℝ :=
  1 + (p - 1) * (max 0 M) ^ (p - 2)

lemma gLipConst_pos {p M : ℝ} (hp : 2 < p) : 0 < gLipConst p M := by
  unfold gLipConst
  have h1 : 0 ≤ (p - 1) * (max 0 M) ^ (p - 2) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (le_max_left 0 M) _)
  linarith

lemma abs_gClampDeriv_le {p M : ℝ} (hp : 2 < p) (u : ℝ) :
    |gClampDeriv p M u| ≤ gLipConst p M := by
  unfold gClampDeriv gLipConst
  have hle : max 0 (min u M) ≤ max 0 M := max_le_max_left 0 (min_le_right u M)
  have hpow : (max 0 (min u M)) ^ (p - 2) ≤ (max 0 M) ^ (p - 2) :=
    Real.rpow_le_rpow (le_max_left 0 _) hle (by linarith)
  have hnn : 0 ≤ (p - 1) * (max 0 (min u M)) ^ (p - 2) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (le_max_left 0 _) _)
  have hmul : (p - 1) * (max 0 (min u M)) ^ (p - 2) ≤ (p - 1) * (max 0 M) ^ (p - 2) :=
    mul_le_mul_of_nonneg_left hpow (by linarith)
  rw [abs_le]
  constructor <;> linarith

private lemma abs_clamp_sub_le (M u v : ℝ) :
    |max 0 (min u M) - max 0 (min v M)| ≤ |u - v| := by
  have h1 : |min u M - min v M| ≤ |u - v| := by
    rw [abs_le]
    rcases le_total u M with hu | hu <;> rcases le_total v M with hv | hv <;>
      simp only [min_eq_left, min_eq_right, hu, hv] <;>
      constructor <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]
  have h2 : |max 0 (min u M) - max 0 (min v M)| ≤ |min u M - min v M| := by
    rw [abs_le]
    rcases le_total 0 (min u M) with hu | hu <;> rcases le_total 0 (min v M) with hv | hv <;>
      simp only [max_eq_left, max_eq_right, hu, hv] <;>
      constructor <;> linarith [le_abs_self (min u M - min v M), neg_le_abs (min u M - min v M)]
  exact h2.trans h1

lemma abs_gClamp_sub_le {p M : ℝ} (hp : 2 < p) (u v : ℝ) :
    |gClamp p M u - gClamp p M v| ≤ gLipConst p M * |u - v| := by
  set a : ℝ := max 0 (min u M)
  set b : ℝ := max 0 (min v M)
  have hab_dist : |a - b| ≤ |u - v| := abs_clamp_sub_le M u v
  have hpow_diff : |a ^ (p - 1) - b ^ (p - 1)| ≤
      (p - 1) * (max 0 M) ^ (p - 2) * |a - b| := by
    have ha_le : a ≤ max 0 M := max_le_max_left 0 (min_le_right u M)
    have hb_le : b ≤ max 0 M := max_le_max_left 0 (min_le_right v M)
    have hderiv_bound : ∀ t ∈ convexHull ℝ ({a, b} : Set ℝ),
        ‖(p - 1) * (max 0 t) ^ (p - 2)‖ ≤ (p - 1) * (max 0 M) ^ (p - 2) := by
      intro t ht
      rw [convexHull_pair] at ht
      have ht_le : t ≤ max 0 M := by
        obtain ⟨x, y, hx, hy, hxy, rfl⟩ := ht
        simp only [smul_eq_mul]
        have hx' := mul_le_mul_of_nonneg_left ha_le hx
        have hy' := mul_le_mul_of_nonneg_left hb_le hy
        calc x * a + y * b ≤ x * max 0 M + y * max 0 M := add_le_add hx' hy'
          _ = (x + y) * max 0 M := by ring
          _ = max 0 M := by rw [hxy, one_mul]
      have hmt : max 0 t ≤ max 0 M := max_le (le_max_left 0 M) ht_le
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (by linarith) (Real.rpow_nonneg (le_max_left 0 t) _))]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (le_max_left 0 t) hmt (by linarith)) (by linarith)
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ ↦ (max 0 t) ^ (p - 1))
      (f' := fun t : ℝ ↦ (p - 1) * (max 0 t) ^ (p - 2))
      (s := convexHull ℝ ({a, b} : Set ℝ)) (x := b) (y := a)
      (fun t _ ↦ (hasDerivAt_max_zero_rpow hp t).hasDerivWithinAt)
      hderiv_bound (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
    simpa [Real.norm_eq_abs, max_eq_right (le_max_left 0 (min u M)),
      max_eq_right (le_max_left 0 (min v M)), a, b] using hmv
  have h1 : |gClamp p M u - gClamp p M v| ≤ |u - v| + |a ^ (p - 1) - b ^ (p - 1)| := by
    have heq : gClamp p M u - gClamp p M v = (u - v) - (a ^ (p - 1) - b ^ (p - 1)) := by
      simp [gClamp, a, b]; ring
    rw [heq]
    exact abs_sub _ _
  have h2 : (p - 1) * (max 0 M) ^ (p - 2) * |a - b| ≤
      (p - 1) * (max 0 M) ^ (p - 2) * |u - v| :=
    mul_le_mul_of_nonneg_left hab_dist
      (mul_nonneg (by linarith) (Real.rpow_nonneg (le_max_left 0 M) _))
  unfold gLipConst
  nlinarith

/-- Second-order Taylor bound for `gExt` on a compact positive interval `[m, M]`. -/
lemma abs_gExt_taylor_le {p m M : ℝ} (hp : 2 < p) (hm : 0 < m)
    {u u₀ : ℝ} (hu : u ∈ Icc m M) (hu₀ : u₀ ∈ Icc m M) :
    |gExt p u - gExt p u₀ - gExtDeriv p u₀ * (u - u₀)| ≤
      (p - 1) * (p - 2) * max (m ^ (p - 3)) (M ^ (p - 3)) * (u - u₀) ^ 2 := by
  set C : ℝ := (p - 1) * (p - 2) * max (m ^ (p - 3)) (M ^ (p - 3))
  have hC_nn : 0 ≤ C := by
    have h1 : 0 ≤ m ^ (p - 3) := Real.rpow_nonneg hm.le _
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (le_trans h1 (le_max_left _ _))
  have hlip_deriv : ∀ a ∈ Icc m M, ∀ b ∈ Icc m M,
      |gExtDeriv p a - gExtDeriv p b| ≤ C * |a - b| := by
    intro a ha b hb
    have hderiv_g' : ∀ t ∈ Icc m M,
        HasDerivWithinAt (gExtDeriv p) (-(p - 1) * (p - 2) * t ^ (p - 3)) (Icc m M) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hm ht.1
      have hev : gExtDeriv p =ᶠ[𝓝 t] fun s : ℝ ↦ 1 - (p - 1) * s ^ (p - 2) := by
        filter_upwards [Ioi_mem_nhds ht_pos] with s hs
        exact gExtDeriv_of_nonneg (le_of_lt hs)
      have hr : HasDerivAt (fun s : ℝ ↦ s ^ (p - 2)) ((p - 2) * t ^ (p - 3)) t := by
        simpa [show p - 2 - 1 = p - 3 by ring] using
          Real.hasDerivAt_rpow_const (x := t) (p := p - 2) (Or.inl ht_pos.ne')
      have hd : HasDerivAt (fun s : ℝ ↦ 1 - (p - 1) * s ^ (p - 2))
          (-(p - 1) * (p - 2) * t ^ (p - 3)) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hr.const_mul (p - 1)) using 1
        ring
      exact (hd.congr_of_eventuallyEq hev).hasDerivWithinAt
    have hbound : ∀ t ∈ Icc m M, ‖-(p - 1) * (p - 2) * t ^ (p - 3)‖ ≤ C := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hm ht.1
      rw [Real.norm_eq_abs,
        show -(p - 1) * (p - 2) * t ^ (p - 3) = -((p - 1) * (p - 2) * t ^ (p - 3)) by ring,
        abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
          (Real.rpow_nonneg ht_pos.le _))]
      have hpow_le : t ^ (p - 3) ≤ max (m ^ (p - 3)) (M ^ (p - 3)) := by
        by_cases hp3 : 0 ≤ p - 3
        · exact (Real.rpow_le_rpow ht_pos.le ht.2 hp3).trans (le_max_right _ _)
        · push Not at hp3
          exact (Real.rpow_le_rpow_of_nonpos hm ht.1 hp3.le).trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (by linarith) (by linarith))
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv_g' hbound
      (convex_Icc m M) hb ha
    simpa [Real.norm_eq_abs] using hmv
  have hderiv_r : ∀ t ∈ Icc m M,
      HasDerivWithinAt (fun s : ℝ ↦ gExt p s - gExtDeriv p u₀ * s)
        (gExtDeriv p t - gExtDeriv p u₀) (Icc m M) t := fun t _ ↦ by
    have h1 := (hasDerivAt_gExt hp t).sub ((hasDerivAt_id' t).const_mul (gExtDeriv p u₀))
    rw [mul_one] at h1
    exact h1.hasDerivWithinAt
  have hsub_Icc : convexHull ℝ ({u₀, u} : Set ℝ) ⊆ Icc m M :=
    convexHull_min (pair_subset hu₀ hu) (convex_Icc m M)
  have hbound_r : ∀ t ∈ convexHull ℝ ({u₀, u} : Set ℝ),
      ‖gExtDeriv p t - gExtDeriv p u₀‖ ≤ C * |u - u₀| := by
    intro t ht
    have ht_mem : t ∈ Icc m M := hsub_Icc ht
    have ht_dist : |t - u₀| ≤ |u - u₀| := by
      rw [convexHull_pair] at ht
      obtain ⟨x, y, hx, hy, hxy, rfl⟩ := ht
      simp only [smul_eq_mul]
      have hsub : x * u₀ + y * u - u₀ = y * (u - u₀) := by
        calc x * u₀ + y * u - u₀ = x * u₀ + y * u - (x + y) * u₀ := by rw [hxy, one_mul]
          _ = y * (u - u₀) := by ring
      rw [hsub, abs_mul, abs_of_nonneg hy]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    rw [Real.norm_eq_abs]
    exact (hlip_deriv t ht_mem u₀ hu₀).trans (mul_le_mul_of_nonneg_left ht_dist hC_nn)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ ↦ gExt p s - gExtDeriv p u₀ * s)
    (f' := fun t : ℝ ↦ gExtDeriv p t - gExtDeriv p u₀)
    (s := convexHull ℝ ({u₀, u} : Set ℝ)) (x := u₀) (y := u)
    (fun t ht ↦ (hderiv_r t (hsub_Icc ht)).mono hsub_Icc)
    hbound_r (convex_convexHull ℝ _)
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
  have heq : (gExt p u - gExtDeriv p u₀ * u) - (gExt p u₀ - gExtDeriv p u₀ * u₀) =
      gExt p u - gExt p u₀ - gExtDeriv p u₀ * (u - u₀) := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, heq] at hmv
  calc |gExt p u - gExt p u₀ - gExtDeriv p u₀ * (u - u₀)|
      ≤ C * |u - u₀| * |u - u₀| := hmv
    _ = C * (u - u₀) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-! ### Section 2: Global solution of a non-autonomous globally Lipschitz ODE -/

private noncomputable def nonautCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℝ) (y₀ : E) (w : ℝ →ᵇ E) (t : ℝ) : E :=
  y₀ + Real.cosh (2 * k * t) • w t

private lemma continuous_nonautCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℝ) (y₀ : E) (w : ℝ →ᵇ E) : Continuous (nonautCurve k y₀ w) := by
  have hw : Continuous (⇑w) := w.continuous
  unfold nonautCurve
  fun_prop

private lemma norm_nonautCurve_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℝ) (y₀ : E) (w : ℝ →ᵇ E) (t : ℝ) :
    ‖nonautCurve k y₀ w t - y₀‖ ≤ Real.cosh (2 * k * t) * ‖w‖ := by
  simp only [nonautCurve, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (Real.cosh_pos _).le]
  exact mul_le_mul_of_nonneg_left (w.norm_coe_le_norm t) (Real.cosh_pos _).le

private noncomputable def nonautPicardMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → E) (k : ℝ) (y₀ : E) (w : ℝ →ᵇ E) (t : ℝ) : E :=
  (Real.cosh (2 * k * t))⁻¹ • ∫ s in (0 : ℝ)..t, F s (nonautCurve k y₀ w s)

private lemma continuous_nonautPicardMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → E} (hFc : Continuous (Function.uncurry F)) (k : ℝ) (y₀ : E) (w : ℝ →ᵇ E) :
    Continuous (nonautPicardMap F k y₀ w) := by
  have hcomp : Continuous fun s : ℝ ↦ F s (nonautCurve k y₀ w s) :=
    hFc.comp (continuous_id.prodMk (continuous_nonautCurve k y₀ w))
  have hint : Continuous fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, F s (nonautCurve k y₀ w s) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hcomp.intervalIntegrable a b) 0
  have hinv : Continuous fun t : ℝ ↦ (Real.cosh (2 * k * t))⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun t ↦ (Real.cosh_pos _).ne'
  exact hinv.smul hint

private lemma norm_nonautPicardMap_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → E} {k C₀ : ℝ} (hk : 0 < k) (hC₀ : 0 ≤ C₀) {y₀ : E}
    (hF0 : ∀ s, ‖F s y₀‖ ≤ C₀) (hFlip : ∀ s y z, ‖F s y - F s z‖ ≤ k * ‖y - z‖)
    (w : ℝ →ᵇ E) (t : ℝ) :
    ‖nonautPicardMap F k y₀ w t‖ ≤ (C₀ + k * ‖w‖) / (2 * k) := by
  have hCnn : 0 ≤ C₀ + k * ‖w‖ := by positivity
  have hbound : ∀ s : ℝ, ‖F s (nonautCurve k y₀ w s)‖ ≤ (C₀ + k * ‖w‖) * Real.cosh (2 * k * s) :=
    fun s ↦ by
      have h1 : ‖F s (nonautCurve k y₀ w s) - F s y₀‖ ≤ k * (Real.cosh (2 * k * s) * ‖w‖) :=
        (hFlip s _ _).trans
          (mul_le_mul_of_nonneg_left (norm_nonautCurve_sub_le k y₀ w s) hk.le)
      have h2 := norm_sub_norm_le (F s (nonautCurve k y₀ w s)) (F s y₀)
      have h3 : (1 : ℝ) ≤ Real.cosh (2 * k * s) := Real.one_le_cosh _
      nlinarith [hF0 s, hC₀, norm_nonneg w, hk.le, mul_nonneg hk.le (norm_nonneg w)]
  have hstep : ‖∫ s in (0 : ℝ)..t, F s (nonautCurve k y₀ w s)‖ ≤
      (C₀ + k * ‖w‖) * Real.cosh (2 * k * t) / (2 * k) :=
    (TauCeti.norm_intervalIntegral_le_cosh (by positivity) hCnn t (.of_forall hbound)).trans_eq
      (by rw [abs_of_pos (by positivity)])
  have hcosh : 0 < Real.cosh (2 * k * t) := Real.cosh_pos _
  rw [nonautPicardMap, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hcosh),
    inv_mul_le_iff₀ hcosh]
  refine hstep.trans_eq ?_
  field_simp

private noncomputable def nonautPicardOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → E} (hFc : Continuous (Function.uncurry F)) {k C₀ : ℝ} (hk : 0 < k) (hC₀ : 0 ≤ C₀)
    {y₀ : E} (hF0 : ∀ s, ‖F s y₀‖ ≤ C₀) (hFlip : ∀ s y z, ‖F s y - F s z‖ ≤ k * ‖y - z‖)
    (w : ℝ →ᵇ E) : ℝ →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup (nonautPicardMap F k y₀ w)
    (continuous_nonautPicardMap hFc k y₀ w) _ (norm_nonautPicardMap_le hk hC₀ hF0 hFlip w)

private lemma contractingWith_nonautPicardOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → E} (hFc : Continuous (Function.uncurry F)) {k C₀ : ℝ} (hk : 0 < k) (hC₀ : 0 ≤ C₀)
    {y₀ : E} (hF0 : ∀ s, ‖F s y₀‖ ≤ C₀) (hFlip : ∀ s y z, ‖F s y - F s z‖ ≤ k * ‖y - z‖) :
    ContractingWith (1 / 2 : ℝ≥0) (nonautPicardOp hFc hk hC₀ hF0 hFlip) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
  have hcast : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hcast, BoundedContinuousFunction.dist_le (by positivity)]
  intro t
  have hcosh : 0 < Real.cosh (2 * k * t) := Real.cosh_pos _
  have hi₁ : ∀ a b : ℝ, IntervalIntegrable (fun s ↦ F s (nonautCurve k y₀ w₁ s)) volume a b :=
    fun a b ↦ (hFc.comp (continuous_id.prodMk (continuous_nonautCurve k y₀ w₁))).intervalIntegrable
      a b
  have hi₂ : ∀ a b : ℝ, IntervalIntegrable (fun s ↦ F s (nonautCurve k y₀ w₂ s)) volume a b :=
    fun a b ↦ (hFc.comp (continuous_id.prodMk (continuous_nonautCurve k y₀ w₂))).intervalIntegrable
      a b
  have hbound : ∀ s : ℝ, ‖F s (nonautCurve k y₀ w₁ s) - F s (nonautCurve k y₀ w₂ s)‖ ≤
      k * dist w₁ w₂ * Real.cosh (2 * k * s) := fun s ↦ by
    have hdiff : ‖nonautCurve k y₀ w₁ s - nonautCurve k y₀ w₂ s‖ ≤
        Real.cosh (2 * k * s) * dist w₁ w₂ := by
      have heq : nonautCurve k y₀ w₁ s - nonautCurve k y₀ w₂ s =
          Real.cosh (2 * k * s) • (w₁ s - w₂ s) := by
        simp [nonautCurve, smul_sub]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
      exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact w₁.dist_coe_le_dist s)
        (Real.cosh_pos _).le
    calc ‖F s (nonautCurve k y₀ w₁ s) - F s (nonautCurve k y₀ w₂ s)‖
        ≤ k * ‖nonautCurve k y₀ w₁ s - nonautCurve k y₀ w₂ s‖ := hFlip s _ _
      _ ≤ k * (Real.cosh (2 * k * s) * dist w₁ w₂) := mul_le_mul_of_nonneg_left hdiff hk.le
      _ = k * dist w₁ w₂ * Real.cosh (2 * k * s) := by ring
  have hsub : ∫ s in (0 : ℝ)..t, (F s (nonautCurve k y₀ w₁ s) - F s (nonautCurve k y₀ w₂ s)) =
      (∫ s in (0 : ℝ)..t, F s (nonautCurve k y₀ w₁ s)) -
        ∫ s in (0 : ℝ)..t, F s (nonautCurve k y₀ w₂ s) :=
    intervalIntegral.integral_sub (hi₁ 0 t) (hi₂ 0 t)
  have hint := TauCeti.norm_intervalIntegral_le_cosh
    (F := fun s ↦ F s (nonautCurve k y₀ w₁ s) - F s (nonautCurve k y₀ w₂ s))
    (by positivity) (mul_nonneg hk.le dist_nonneg) t (.of_forall hbound)
  rw [hsub, abs_of_pos (by positivity)] at hint
  rw [dist_eq_norm]
  change ‖nonautPicardMap F k y₀ w₁ t - nonautPicardMap F k y₀ w₂ t‖ ≤ 1 / 2 * dist w₁ w₂
  rw [nonautPicardMap, nonautPicardMap, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hcosh), inv_mul_le_iff₀ hcosh]
  refine hint.trans_eq ?_
  field_simp

/-- Global solution of a non-autonomous ODE `γ'(t) = F t (γ t)` with `γ 0 = y₀` for any continuous
vector field `F` that is uniformly Lipschitz in state and uniformly bounded along `y₀`. -/
noncomputable def globalNonautSol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E → E} (hFc : Continuous (Function.uncurry F))
    {k C₀ : ℝ} (hk : 0 < k) (hC₀ : 0 ≤ C₀) {y₀ : E}
    (hF0 : ∀ s, ‖F s y₀‖ ≤ C₀) (hFlip : ∀ s y z, ‖F s y - F s z‖ ≤ k * ‖y - z‖) : ℝ → E :=
  nonautCurve k y₀ (ContractingWith.fixedPoint _
    (contractingWith_nonautPicardOp hFc hk hC₀ hF0 hFlip))

lemma globalNonautSol_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E → E} (hFc : Continuous (Function.uncurry F))
    {k C₀ : ℝ} (hk : 0 < k) (hC₀ : 0 ≤ C₀) {y₀ : E}
    (hF0 : ∀ s, ‖F s y₀‖ ≤ C₀) (hFlip : ∀ s y z, ‖F s y - F s z‖ ≤ k * ‖y - z‖) (t : ℝ) :
    globalNonautSol hFc hk hC₀ hF0 hFlip t =
      y₀ + ∫ s in (0 : ℝ)..t, F s (globalNonautSol hFc hk hC₀ hF0 hFlip s) := by
  have hfix := ContractingWith.fixedPoint_isFixedPt
    (contractingWith_nonautPicardOp hFc hk hC₀ hF0 hFlip)
  have hpt := congrArg (fun w : ℝ →ᵇ E ↦ w t) hfix
  change nonautPicardMap F k y₀ _ t = _ at hpt
  unfold globalNonautSol
  conv_lhs => unfold nonautCurve
  rw [← hpt, nonautPicardMap, smul_inv_smul₀ (Real.cosh_pos (2 * k * t)).ne']

lemma globalNonautSol_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E → E} (hFc : Continuous (Function.uncurry F))
    {k C₀ : ℝ} (hk : 0 < k) (hC₀ : 0 ≤ C₀) {y₀ : E}
    (hF0 : ∀ s, ‖F s y₀‖ ≤ C₀) (hFlip : ∀ s y z, ‖F s y - F s z‖ ≤ k * ‖y - z‖) :
    globalNonautSol hFc hk hC₀ hF0 hFlip 0 = y₀ := by
  simpa using globalNonautSol_eq_integral hFc hk hC₀ hF0 hFlip 0

lemma continuous_globalNonautSol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E → E} (hFc : Continuous (Function.uncurry F))
    {k C₀ : ℝ} (hk : 0 < k) (hC₀ : 0 ≤ C₀) {y₀ : E}
    (hF0 : ∀ s, ‖F s y₀‖ ≤ C₀) (hFlip : ∀ s y z, ‖F s y - F s z‖ ≤ k * ‖y - z‖) :
    Continuous (globalNonautSol hFc hk hC₀ hF0 hFlip) :=
  continuous_nonautCurve _ _ _

lemma hasDerivAt_globalNonautSol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E → E} (hFc : Continuous (Function.uncurry F))
    {k C₀ : ℝ} (hk : 0 < k) (hC₀ : 0 ≤ C₀) {y₀ : E}
    (hF0 : ∀ s, ‖F s y₀‖ ≤ C₀) (hFlip : ∀ s y z, ‖F s y - F s z‖ ≤ k * ‖y - z‖) (t : ℝ) :
    HasDerivAt (globalNonautSol hFc hk hC₀ hF0 hFlip)
      (F t (globalNonautSol hFc hk hC₀ hF0 hFlip t)) t := by
  have hcomp : Continuous fun s : ℝ ↦ F s (globalNonautSol hFc hk hC₀ hF0 hFlip s) :=
    hFc.comp (continuous_id.prodMk (continuous_globalNonautSol hFc hk hC₀ hF0 hFlip))
  have hprim : HasDerivAt
      (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, F s (globalNonautSol hFc hk hC₀ hF0 hFlip s))
      (F t (globalNonautSol hFc hk hC₀ hF0 hFlip t)) t :=
    intervalIntegral.integral_hasDerivAt_right (hcomp.intervalIntegrable _ _)
      (hcomp.stronglyMeasurableAtFilter _ _) hcomp.continuousAt
  exact (hprim.const_add y₀).congr_of_eventuallyEq
    (.of_forall fun r ↦ globalNonautSol_eq_integral hFc hk hC₀ hF0 hFlip r)

/-! ### Section 3: Unified singular radial ODE solver, perturbation bound, and uniqueness -/

private noncomputable def proj01 (t : ℝ) : Icc (0 : ℝ) 1 :=
  projIcc 0 1 zero_le_one t

private lemma continuous_proj01 : Continuous proj01 :=
  continuous_projIcc (h := zero_le_one)

private lemma proj01_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (proj01 t : ℝ) = t := by
  simp [proj01, projIcc_of_mem zero_le_one ht]

private noncomputable def volterraMap (N : ℕ) (δ : ℝ) (H : ℝ → ℝ → ℝ) (y₀ : ℝ)
    (f : C(Icc (0 : ℝ) 1, ℝ)) (t : Icc (0 : ℝ) 1) : ℝ :=
  y₀ + δ ^ 2 * ∫ s in (0 : ℝ)..(t : ℝ),
    s * ∫ σ in (0 : ℝ)..1, σ ^ (N - 1) * H (δ * s * σ) (f (proj01 (s * σ)))

private lemma continuous_volterraInner (N : ℕ) (δ : ℝ) {H : ℝ → ℝ → ℝ}
    (hHc : Continuous (Function.uncurry H)) (f : C(Icc (0 : ℝ) 1, ℝ)) :
    Continuous (fun s : ℝ ↦
      s * ∫ σ in (0 : ℝ)..1, σ ^ (N - 1) * H (δ * s * σ) (f (proj01 (s * σ)))) := by
  have hjoint : Continuous (fun p : ℝ × ℝ ↦
      p.2 ^ (N - 1) * H (δ * p.1 * p.2) (f (proj01 (p.1 * p.2)))) := by
    have hf : Continuous (⇑f) := f.continuous
    refine (continuous_snd.pow (N - 1)).mul ?_
    exact hHc.comp (((continuous_const.mul continuous_fst).mul continuous_snd).prodMk
      (hf.comp (continuous_proj01.comp (continuous_fst.mul continuous_snd))))
  have hint : Continuous (fun s : ℝ ↦
      ∫ σ in (0 : ℝ)..1, σ ^ (N - 1) * H (δ * s * σ) (f (proj01 (s * σ)))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 1
  exact continuous_id.mul hint

private noncomputable def volterraOp (N : ℕ) (δ : ℝ) {H : ℝ → ℝ → ℝ}
    (hHc : Continuous (Function.uncurry H)) (y₀ : ℝ)
    (f : C(Icc (0 : ℝ) 1, ℝ)) : C(Icc (0 : ℝ) 1, ℝ) where
  toFun := volterraMap N δ H y₀ f
  continuous_toFun := by
    have hinner := continuous_volterraInner N δ hHc f
    have hprim : Continuous (fun t : ℝ ↦
        ∫ s in (0 : ℝ)..t,
          s * ∫ σ in (0 : ℝ)..1, σ ^ (N - 1) * H (δ * s * σ) (f (proj01 (s * σ)))) :=
      intervalIntegral.continuous_primitive (fun a b ↦ hinner.intervalIntegrable a b) 0
    exact continuous_const.add (continuous_const.mul (hprim.comp continuous_subtypeVal))

private lemma contractingWith_volterraOp {N : ℕ} {δ K : ℝ} (hK : 0 < K)
    (hδK : δ ^ 2 * K ≤ 1) {H : ℝ → ℝ → ℝ} (hHc : Continuous (Function.uncurry H))
    (hHlip : ∀ r y₁ y₂, |H r y₁ - H r y₂| ≤ K * |y₁ - y₂|) (y₀ : ℝ) :
    ContractingWith (1 / 2 : ℝ≥0) (volterraOp N δ hHc y₀) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f₁ f₂ ↦ ?_⟩
  have hcast : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hcast, ContinuousMap.dist_le (by positivity)]
  intro t
  have ht0 : (0 : ℝ) ≤ t := t.property.1
  have ht1 : (t : ℝ) ≤ 1 := t.property.2
  have h1 := continuous_volterraInner N δ hHc f₁
  have h2 := continuous_volterraInner N δ hHc f₂
  have hsub :
      volterraOp N δ hHc y₀ f₁ t - volterraOp N δ hHc y₀ f₂ t =
      δ ^ 2 * ∫ s in (0 : ℝ)..(t : ℝ),
        ((s * ∫ σ in (0 : ℝ)..1, σ ^ (N - 1) * H (δ * s * σ) (f₁ (proj01 (s * σ)))) -
         (s * ∫ σ in (0 : ℝ)..1, σ ^ (N - 1) * H (δ * s * σ) (f₂ (proj01 (s * σ))))) := by
    change volterraMap N δ H y₀ f₁ t - volterraMap N δ H y₀ f₂ t = _
    unfold volterraMap
    rw [add_sub_add_left_eq_sub, ← mul_sub,
      ← intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  rw [dist_eq_norm, Real.norm_eq_abs, hsub, abs_mul, abs_of_nonneg (sq_nonneg δ)]
  have hinner_bound : ∀ s ∈ Ioc (0 : ℝ) (t : ℝ),
      ‖(s * ∫ σ in (0 : ℝ)..1, σ ^ (N - 1) * H (δ * s * σ) (f₁ (proj01 (s * σ)))) -
       (s * ∫ σ in (0 : ℝ)..1, σ ^ (N - 1) * H (δ * s * σ) (f₂ (proj01 (s * σ))))‖ ≤
      s * (K * dist f₁ f₂) := by
    intro s hs
    have hi1 : Continuous fun σ : ℝ ↦ σ ^ (N - 1) * H (δ * s * σ) (f₁ (proj01 (s * σ))) := by
      have hf := f₁.continuous
      exact (continuous_id.pow (N - 1)).mul
        (hHc.comp ((continuous_const.mul continuous_id).prodMk
          (hf.comp (continuous_proj01.comp (continuous_const.mul continuous_id)))))
    have hi2 : Continuous fun σ : ℝ ↦ σ ^ (N - 1) * H (δ * s * σ) (f₂ (proj01 (s * σ))) := by
      have hf := f₂.continuous
      exact (continuous_id.pow (N - 1)).mul
        (hHc.comp ((continuous_const.mul continuous_id).prodMk
          (hf.comp (continuous_proj01.comp (continuous_const.mul continuous_id)))))
    rw [← mul_sub, ← intervalIntegral.integral_sub (hi1.intervalIntegrable _ _)
      (hi2.intervalIntegrable _ _), norm_mul, Real.norm_eq_abs, abs_of_nonneg hs.1.le]
    refine mul_le_mul_of_nonneg_left ?_ hs.1.le
    have hσ_bound : ∀ σ ∈ uIoc (0 : ℝ) 1,
        ‖σ ^ (N - 1) * H (δ * s * σ) (f₁ (proj01 (s * σ))) -
         σ ^ (N - 1) * H (δ * s * σ) (f₂ (proj01 (s * σ)))‖ ≤ K * dist f₁ f₂ := by
      intro σ hσ
      rw [uIoc_of_le zero_le_one] at hσ
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hσ.1.le _)]
      have hpow1 : σ ^ (N - 1) ≤ 1 := pow_le_one₀ hσ.1.le hσ.2
      have hdist : |f₁ (proj01 (s * σ)) - f₂ (proj01 (s * σ))| ≤ dist f₁ f₂ := by
        rw [← Real.norm_eq_abs, ← dist_eq_norm]
        exact ContinuousMap.dist_apply_le_dist _
      calc σ ^ (N - 1) * |H (δ * s * σ) (f₁ (proj01 (s * σ))) -
              H (δ * s * σ) (f₂ (proj01 (s * σ)))|
          ≤ 1 * (K * |f₁ (proj01 (s * σ)) - f₂ (proj01 (s * σ))|) :=
            mul_le_mul hpow1 (hHlip _ _ _) (abs_nonneg _) zero_le_one
        _ ≤ K * dist f₁ f₂ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hdist hK.le
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hσ_bound
    simpa [abs_of_nonneg zero_le_one] using hle
  have hint_le : ‖∫ s in (0 : ℝ)..(t : ℝ),
      ((s * ∫ σ in (0 : ℝ)..1, σ ^ (N - 1) * H (δ * s * σ) (f₁ (proj01 (s * σ)))) -
       (s * ∫ σ in (0 : ℝ)..1, σ ^ (N - 1) * H (δ * s * σ) (f₂ (proj01 (s * σ)))))‖ ≤
      ∫ s in (0 : ℝ)..(t : ℝ), s * (K * dist f₁ f₂) :=
    intervalIntegral.norm_integral_le_of_norm_le ht0
      (Eventually.of_forall fun s hs ↦ hinner_bound s hs)
      ((continuous_id.mul continuous_const).intervalIntegrable _ _)
  have hint_eval : ∫ s in (0 : ℝ)..(t : ℝ), s * (K * dist f₁ f₂) =
      (t : ℝ) ^ 2 / 2 * (K * dist f₁ f₂) := by
    rw [intervalIntegral.integral_mul_const]
    have hsq : ∫ s in (0 : ℝ)..(t : ℝ), s = (t : ℝ) ^ 2 / 2 := by
      simp
    rw [hsq]
  rw [← Real.norm_eq_abs]
  calc δ ^ 2 * ‖∫ s in (0 : ℝ)..(t : ℝ), _‖
      ≤ δ ^ 2 * ((t : ℝ) ^ 2 / 2 * (K * dist f₁ f₂)) := by
        rw [← hint_eval]; exact mul_le_mul_of_nonneg_left hint_le (sq_nonneg δ)
    _ = (δ ^ 2 * K) * ((t : ℝ) ^ 2 / 2) * dist f₁ f₂ := by ring
    _ ≤ 1 * (1 / 2) * dist f₁ f₂ := by
        have ht2 : (t : ℝ) ^ 2 / 2 ≤ 1 / 2 := by nlinarith
        have hmul1 : (δ ^ 2 * K) * ((t : ℝ) ^ 2 / 2) ≤ 1 * (1 / 2) :=
          mul_le_mul hδK ht2 (by positivity) zero_le_one
        exact mul_le_mul_of_nonneg_right hmul1 dist_nonneg
    _ = 1 / 2 * dist f₁ f₂ := by ring

private noncomputable def volterraFixed {N : ℕ} {δ K : ℝ} (hK : 0 < K)
    (hδK : δ ^ 2 * K ≤ 1) {H : ℝ → ℝ → ℝ} (hHc : Continuous (Function.uncurry H))
    (hHlip : ∀ r y₁ y₂, |H r y₁ - H r y₂| ≤ K * |y₁ - y₂|) (y₀ : ℝ) : C(Icc (0 : ℝ) 1, ℝ) :=
  ContractingWith.fixedPoint _ (contractingWith_volterraOp (N := N) hK hδK hHc hHlip y₀)

private lemma volterraFixed_eq {N : ℕ} {δ K : ℝ} (hK : 0 < K)
    (hδK : δ ^ 2 * K ≤ 1) {H : ℝ → ℝ → ℝ} (hHc : Continuous (Function.uncurry H))
    (hHlip : ∀ r y₁ y₂, |H r y₁ - H r y₂| ≤ K * |y₁ - y₂|) (y₀ : ℝ) (t : Icc (0 : ℝ) 1) :
    volterraFixed (N := N) hK hδK hHc hHlip y₀ t =
      y₀ + δ ^ 2 * ∫ s in (0 : ℝ)..(t : ℝ),
        s * ∫ σ in (0 : ℝ)..1,
          σ ^ (N - 1) * H (δ * s * σ)
            (volterraFixed (N := N) hK hδK hHc hHlip y₀ (proj01 (s * σ))) := by
  have hfix := ContractingWith.fixedPoint_isFixedPt
    (contractingWith_volterraOp (N := N) hK hδK hHc hHlip y₀)
  exact (congrArg (fun g : C(Icc (0 : ℝ) 1, ℝ) ↦ g t) hfix).symm

/-- Non-autonomous 2D extension field on `[δ, ∞)` shifted to `t = r - δ`. -/
private noncomputable def extField (N : ℕ) (δ : ℝ) (H : ℝ → ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) :
    ℝ × ℝ :=
  (z.2, -(((N : ℝ) - 1) / max (δ + t) δ) * z.2 + H (δ + t) z.1)

private lemma continuous_extField (N : ℕ) {δ : ℝ} (hδ : 0 < δ) {H : ℝ → ℝ → ℝ}
    (hHc : Continuous (Function.uncurry H)) :
    Continuous (Function.uncurry (extField N δ H)) := by
  have hmax_ne : ∀ p : ℝ × (ℝ × ℝ), max (δ + p.1) δ ≠ 0 :=
    fun p ↦ ne_of_gt (lt_of_lt_of_le hδ (le_max_right _ _))
  refine continuous_snd.snd.prodMk ?_
  refine ((((continuous_const.div
    ((continuous_const.add continuous_fst).max continuous_const) hmax_ne).neg).mul
    continuous_snd.snd).add ?_)
  exact hHc.comp ((continuous_const.add continuous_fst).prodMk continuous_snd.fst)

private lemma norm_extField_le {N : ℕ} (hN : 1 ≤ N) {δ K C₀ : ℝ} (hδ : 0 < δ)
    {H : ℝ → ℝ → ℝ} (hH0 : ∀ r, |H r 0| ≤ C₀)
    (hHlip : ∀ r y₁ y₂, |H r y₁ - H r y₂| ≤ K * |y₁ - y₂|) (yδ : ℝ × ℝ) (s : ℝ) :
    ‖extField N δ H s yδ‖ ≤
      |yδ.2| + (((N : ℝ) - 1) / δ) * |yδ.2| + (C₀ + K * |yδ.1|) := by
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hden_ge : δ ≤ max (δ + s) δ := le_max_right _ _
  have hcoef_le : ((N : ℝ) - 1) / max (δ + s) δ ≤ ((N : ℝ) - 1) / δ :=
    div_le_div_of_nonneg_left hN1 hδ hden_ge
  have hH_le : |H (δ + s) yδ.1| ≤ C₀ + K * |yδ.1| := by
    have hsub := hHlip (δ + s) yδ.1 0
    rw [sub_zero] at hsub
    have htri := abs_sub_abs_le_abs_sub (H (δ + s) yδ.1) (H (δ + s) 0)
    linarith [hH0 (δ + s)]
  rw [extField, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  have hC₀_nn : 0 ≤ C₀ := le_trans (abs_nonneg _) (hH0 0)
  have hK_nn : 0 ≤ K := by
    by_contra hlt; push Not at hlt
    have h := hHlip 0 1 0
    simp only [sub_zero, abs_one, mul_one] at h
    linarith [abs_nonneg (H 0 1 - H 0 0)]
  constructor
  · have : 0 ≤ ((N : ℝ) - 1) / δ := div_nonneg hN1 hδ.le
    nlinarith [abs_nonneg yδ.1, abs_nonneg yδ.2]
  · calc |-(((N : ℝ) - 1) / max (δ + s) δ) * yδ.2 + H (δ + s) yδ.1|
        ≤ |-(((N : ℝ) - 1) / max (δ + s) δ) * yδ.2| + |H (δ + s) yδ.1| := abs_add_le _ _
      _ = ((N : ℝ) - 1) / max (δ + s) δ * |yδ.2| + |H (δ + s) yδ.1| := by
          rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg hN1 (lt_of_lt_of_le hδ hden_ge).le)]
      _ ≤ ((N : ℝ) - 1) / δ * |yδ.2| + (C₀ + K * |yδ.1|) :=
          add_le_add (mul_le_mul_of_nonneg_right hcoef_le (abs_nonneg _)) hH_le
      _ ≤ |yδ.2| + ((N : ℝ) - 1) / δ * |yδ.2| + (C₀ + K * |yδ.1|) := by
          linarith [abs_nonneg yδ.2]

private lemma lipschitz_extField {N : ℕ} (hN : 1 ≤ N) {δ K : ℝ} (hδ : 0 < δ) (hK : 0 < K)
    {H : ℝ → ℝ → ℝ} (hHlip : ∀ r y₁ y₂, |H r y₁ - H r y₂| ≤ K * |y₁ - y₂|)
    (s : ℝ) (z₁ z₂ : ℝ × ℝ) :
    ‖extField N δ H s z₁ - extField N δ H s z₂‖ ≤
      (1 + ((N : ℝ) - 1) / δ + K) * ‖z₁ - z₂‖ := by
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hden_ge : δ ≤ max (δ + s) δ := le_max_right _ _
  have hcoef_le : ((N : ℝ) - 1) / max (δ + s) δ ≤ ((N : ℝ) - 1) / δ :=
    div_le_div_of_nonneg_left hN1 hδ hden_ge
  have hz1 : |z₁.1 - z₂.1| ≤ ‖z₁ - z₂‖ := by
    simpa [Real.norm_eq_abs] using norm_fst_le (z₁ - z₂)
  have hz2 : |z₁.2 - z₂.2| ≤ ‖z₁ - z₂‖ := by
    simpa [Real.norm_eq_abs] using norm_snd_le (z₁ - z₂)
  rw [extField, extField, Prod.norm_def, max_le_iff, Prod.fst_sub, Prod.snd_sub,
    Real.norm_eq_abs, Real.norm_eq_abs]
  constructor
  · have hK1 : 1 ≤ 1 + ((N : ℝ) - 1) / δ + K := by
      have : 0 ≤ ((N : ℝ) - 1) / δ := div_nonneg hN1 hδ.le
      linarith
    exact hz2.trans (le_mul_of_one_le_left (norm_nonneg _) hK1)
  · have heq :
        (-(((N : ℝ) - 1) / max (δ + s) δ) * z₁.2 + H (δ + s) z₁.1) -
        (-(((N : ℝ) - 1) / max (δ + s) δ) * z₂.2 + H (δ + s) z₂.1) =
        -(((N : ℝ) - 1) / max (δ + s) δ) * (z₁.2 - z₂.2) +
          (H (δ + s) z₁.1 - H (δ + s) z₂.1) := by ring
    rw [heq]
    calc |-(((N : ℝ) - 1) / max (δ + s) δ) * (z₁.2 - z₂.2) +
            (H (δ + s) z₁.1 - H (δ + s) z₂.1)|
        ≤ |-(((N : ℝ) - 1) / max (δ + s) δ) * (z₁.2 - z₂.2)| +
          |H (δ + s) z₁.1 - H (δ + s) z₂.1| := abs_add_le _ _
      _ = ((N : ℝ) - 1) / max (δ + s) δ * |z₁.2 - z₂.2| +
          |H (δ + s) z₁.1 - H (δ + s) z₂.1| := by
          rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg hN1 (lt_of_lt_of_le hδ hden_ge).le)]
      _ ≤ ((N : ℝ) - 1) / δ * ‖z₁ - z₂‖ + K * ‖z₁ - z₂‖ :=
          add_le_add
            (mul_le_mul hcoef_le hz2 (abs_nonneg _) (div_nonneg hN1 hδ.le))
            ((hHlip _ _ _).trans (mul_le_mul_of_nonneg_left hz1 hK.le))
      _ ≤ (1 + ((N : ℝ) - 1) / δ + K) * ‖z₁ - z₂‖ := by nlinarith [norm_nonneg (z₁ - z₂)]

/-- Global glued solution `(y, v)` of the singular radial ODE
`y' = v`, `v' = -((N - 1)/r) v + H r y` on `[0, ∞)` with `y(0) = y₀`, `v(0) = 0`. -/
noncomputable def singularSolPair {N : ℕ} (hN : 1 ≤ N) {δ K C₀ : ℝ} (hδ : 0 < δ) (hK : 0 < K)
    (hδK : δ ^ 2 * K ≤ 1) (hC₀ : 0 ≤ C₀) {H : ℝ → ℝ → ℝ}
    (hHc : Continuous (Function.uncurry H))
    (hH0 : ∀ r, |H r 0| ≤ C₀)
    (hHlip : ∀ r y₁ y₂, |H r y₁ - H r y₂| ≤ K * |y₁ - y₂|) (y₀ : ℝ) : ℝ → ℝ × ℝ :=
  let f := volterraFixed (N := N) hK hδK hHc hHlip y₀
  let y_loc : ℝ → ℝ := fun r ↦ f (proj01 (r / δ))
  let v_loc : ℝ → ℝ := fun r ↦
    r * ∫ σ in (0 : ℝ)..1, σ ^ (N - 1) * H (r * σ) (y_loc (r * σ))
  let yδ : ℝ × ℝ := (y_loc δ, v_loc δ)
  let hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  let hdiv : 0 ≤ ((N : ℝ) - 1) / δ := div_nonneg hN1 hδ.le
  let extSol := globalNonautSol (continuous_extField N hδ hHc)
    (show 0 < 1 + ((N : ℝ) - 1) / δ + K by linarith)
    (show 0 ≤ |yδ.2| + (((N : ℝ) - 1) / δ) * |yδ.2| + (C₀ + K * |yδ.1|) by positivity)
    (norm_extField_le hN hδ hH0 hHlip yδ)
    (lipschitz_extField hN hδ hK hHlip)
  fun r ↦ if r ≤ δ then (y_loc r, v_loc r) else extSol (r - δ)

/-- The glued solution `singularSolPair` is continuous on `ℝ`, starts at `(y₀, 0)`, and solves
the singular radial ODE `y' = v`, `v' = -((N - 1)/r) v + H r y` at every `r > 0`. -/
theorem singularSolPair_spec {N : ℕ} (hN : 1 ≤ N) {δ K C₀ : ℝ} (hδ : 0 < δ) (hK : 0 < K)
    (hδK : δ ^ 2 * K ≤ 1) (hC₀ : 0 ≤ C₀) {H : ℝ → ℝ → ℝ}
    (hHc : Continuous (Function.uncurry H))
    (hH0 : ∀ r, |H r 0| ≤ C₀)
    (hHlip : ∀ r y₁ y₂, |H r y₁ - H r y₂| ≤ K * |y₁ - y₂|) (y₀ : ℝ) :
    let z := singularSolPair hN hδ hK hδK hC₀ hHc hH0 hHlip y₀
    (z 0).1 = y₀ ∧ (z 0).2 = 0 ∧
    Continuous (fun r ↦ (z r).1) ∧ Continuous (fun r ↦ (z r).2) ∧
    (∀ r : ℝ, 0 < r → HasDerivAt (fun s ↦ (z s).1) (z r).2 r) ∧
    (∀ r : ℝ, 0 < r →
      HasDerivAt (fun s ↦ (z s).2) (-(((N : ℝ) - 1) / r) * (z r).2 + H r (z r).1) r) := by
  dsimp only [singularSolPair]
  set f := volterraFixed (N := N) hK hδK hHc hHlip y₀
  set y_loc : ℝ → ℝ := fun r ↦ f (proj01 (r / δ))
  set v_loc : ℝ → ℝ := fun r ↦
    r * ∫ σ in (0 : ℝ)..1, σ ^ (N - 1) * H (r * σ) (y_loc (r * σ))
  set yδ : ℝ × ℝ := (y_loc δ, v_loc δ)
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hdiv : 0 ≤ ((N : ℝ) - 1) / δ := div_nonneg hN1 hδ.le
  set extSol := globalNonautSol (continuous_extField N hδ hHc)
    (show 0 < 1 + ((N : ℝ) - 1) / δ + K by linarith)
    (show 0 ≤ |yδ.2| + (((N : ℝ) - 1) / δ) * |yδ.2| + (C₀ + K * |yδ.1|) by positivity)
    (norm_extField_le hN hδ hH0 hHlip yδ)
    (lipschitz_extField hN hδ hK hHlip)
  set z : ℝ → ℝ × ℝ := fun r ↦ if r ≤ δ then (y_loc r, v_loc r) else extSol (r - δ)
  have hy_loc_cont : Continuous y_loc :=
    f.continuous.comp (continuous_proj01.comp (continuous_id.div_const δ))
  have hv_loc_cont : Continuous v_loc := by
    have hjoint : Continuous (fun p : ℝ × ℝ ↦
        p.2 ^ (N - 1) * H (p.1 * p.2) (y_loc (p.1 * p.2))) :=
      (continuous_snd.pow (N - 1)).mul
        (hHc.comp ((continuous_fst.mul continuous_snd).prodMk
          (hy_loc_cont.comp (continuous_fst.mul continuous_snd))))
    exact continuous_id.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 1)
  have hext_cont : Continuous extSol := continuous_globalNonautSol _ _ _ _ _
  have hext_zero : extSol 0 = (y_loc δ, v_loc δ) := globalNonautSol_zero _ _ _ _ _
  have hz_cont : Continuous z := by
    have h1 : Continuous (fun r : ℝ ↦ (y_loc r, v_loc r)) := hy_loc_cont.prodMk hv_loc_cont
    have h2 : Continuous (fun r : ℝ ↦ extSol (r - δ)) :=
      hext_cont.comp (continuous_id.sub continuous_const)
    refine Continuous.if_le h1 h2 continuous_id continuous_const fun r hr ↦ ?_
    rw [hr, sub_self, hext_zero]
  have hy_loc_int : ∀ r ∈ Icc (0 : ℝ) δ, y_loc r = y₀ + ∫ u in (0 : ℝ)..r, v_loc u := by
    intro r hr
    have hrδ : r / δ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hr.1 hδ.le, (div_le_one hδ).mpr hr.2⟩
    have hfix := volterraFixed_eq (N := N) hK hδK hHc hHlip y₀ ⟨r / δ, hrδ⟩
    have hyr : y_loc r = f ⟨r / δ, hrδ⟩ := by
      change f (proj01 (r / δ)) = f ⟨r / δ, hrδ⟩
      congr 1; ext; exact proj01_of_mem hrδ
    rw [hyr]
    change f ⟨r / δ, hrδ⟩ = y₀ + ∫ u in (0 : ℝ)..r, v_loc u
    rw [hfix]
    congr 1
    have hsub_var : δ * ∫ s in (0 : ℝ)..(r / δ), v_loc (δ * s) = ∫ u in (0 : ℝ)..r, v_loc u := by
      simp [mul_zero, mul_div_cancel₀ r hδ.ne']
    rw [← hsub_var]
    dsimp only
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [v_loc]
    rw [show δ ^ 2 * (s * ∫ σ in (0 : ℝ)..1,
        σ ^ (N - 1) * H (δ * s * σ) (f (proj01 (s * σ)))) =
      δ * (δ * s * ∫ σ in (0 : ℝ)..1,
        σ ^ (N - 1) * H (δ * s * σ) (f (proj01 (s * σ)))) by ring]
    congr 2
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    have hdiv_eq : δ * s * σ / δ = s * σ := by field_simp [hδ.ne']
    simp [y_loc, hdiv_eq]
  have hv_loc_int : ∀ r : ℝ, 0 < r →
      r ^ (N - 1) * v_loc r = ∫ τ in (0 : ℝ)..r, τ ^ (N - 1) * H τ (y_loc τ) := by
    intro r hr
    simp only [v_loc]
    have hch := intervalIntegral.mul_integral_comp_mul_left
      (f := fun τ : ℝ ↦ τ ^ (N - 1) * H τ (y_loc τ)) (a := (0 : ℝ)) (b := 1) (c := r)
    rw [mul_zero, mul_one] at hch
    rw [← hch, ← mul_assoc, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    rw [mul_pow]; ring
  have hy_loc_deriv : ∀ r ∈ Ioc (0 : ℝ) δ,
      HasDerivWithinAt (fun s ↦ (z s).1) (v_loc r) (Iic δ) r := by
    intro r hr
    have hprim : HasDerivAt (fun s : ℝ ↦ y₀ + ∫ u in (0 : ℝ)..s, v_loc u) (v_loc r) r :=
      (intervalIntegral.integral_hasDerivAt_right (hv_loc_cont.intervalIntegrable 0 r)
        (hv_loc_cont.stronglyMeasurableAtFilter _ _) hv_loc_cont.continuousAt).const_add y₀
    have heq : (fun s ↦ (z s).1) =ᶠ[𝓝[Iic δ] r] fun s : ℝ ↦ y₀ + ∫ u in (0 : ℝ)..s, v_loc u := by
      have hmem : Ioc (0 : ℝ) δ ∈ 𝓝[Iic δ] r :=
        mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, hr.1, fun s hs ↦ ⟨hs.1, hs.2⟩⟩
      filter_upwards [hmem] with s hs
      have hzs : z s = (y_loc s, v_loc s) := by simp [z, hs.2]
      rw [hzs]; exact hy_loc_int s ⟨hs.1.le, hs.2⟩
    have hzr : (z r).1 = y₀ + ∫ u in (0 : ℝ)..r, v_loc u := by
      have : z r = (y_loc r, v_loc r) := by simp [z, hr.2]
      rw [this]; exact hy_loc_int r ⟨hr.1.le, hr.2⟩
    exact hprim.hasDerivWithinAt.congr_of_eventuallyEq heq hzr
  have hv_loc_deriv : ∀ r ∈ Ioc (0 : ℝ) δ,
      HasDerivWithinAt (fun s ↦ (z s).2)
        (-(((N : ℝ) - 1) / r) * v_loc r + H r (y_loc r)) (Iic δ) r := by
    intro r hr
    have hr_pos : 0 < r := hr.1
    have hcont_int : Continuous fun τ : ℝ ↦ τ ^ (N - 1) * H τ (y_loc τ) :=
      (continuous_id.pow (N - 1)).mul (hHc.comp (continuous_id.prodMk hy_loc_cont))
    have hprim : HasDerivAt (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, τ ^ (N - 1) * H τ (y_loc τ))
        (r ^ (N - 1) * H r (y_loc r)) r :=
      intervalIntegral.integral_hasDerivAt_right (hcont_int.intervalIntegrable 0 r)
        (hcont_int.stronglyMeasurableAtFilter _ _) hcont_int.continuousAt
    have hpow_ne : r ^ (N - 1) ≠ 0 := pow_ne_zero _ hr_pos.ne'
    have hpow_deriv : HasDerivAt (fun s : ℝ ↦ s ^ (N - 1))
        (((N - 1 : ℕ) : ℝ) * r ^ (N - 1 - 1)) r := by
      simpa using hasDerivAt_pow (N - 1) r
    have hdiv_deriv := hprim.div hpow_deriv hpow_ne
    have hval_eq : (r ^ (N - 1) * H r (y_loc r) * r ^ (N - 1) -
        (∫ τ in (0 : ℝ)..r, τ ^ (N - 1) * H τ (y_loc τ)) *
          (((N - 1 : ℕ) : ℝ) * r ^ (N - 1 - 1))) / (r ^ (N - 1)) ^ 2 =
        -(((N : ℝ) - 1) / r) * v_loc r + H r (y_loc r) := by
      rw [← hv_loc_int r hr_pos]
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
      rw [hcast]
      rcases N with _ | _ | m
      · omega
      · simp
      · have hpow_split : r ^ (m + 1) = r * r ^ m := by ring
        have hsub1 : m + 2 - 1 = m + 1 := rfl
        have hsub2 : m + 1 - 1 = m := rfl
        simp only [hsub1, hsub2]
        have hr_ne : r ≠ 0 := hr_pos.ne'
        have hrm_ne : r ^ m ≠ 0 := pow_ne_zero _ hr_ne
        rw [hpow_split]; field_simp [hr_ne, hrm_ne]; ring
    rw [hval_eq] at hdiv_deriv
    have heq : (fun s ↦ (z s).2) =ᶠ[𝓝[Iic δ] r]
        fun s : ℝ ↦ (∫ τ in (0 : ℝ)..s, τ ^ (N - 1) * H τ (y_loc τ)) / s ^ (N - 1) := by
      have hmem : Ioc (0 : ℝ) δ ∈ 𝓝[Iic δ] r :=
        mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, hr_pos, fun s hs ↦ ⟨hs.1, hs.2⟩⟩
      filter_upwards [hmem] with s hs
      have hzs : z s = (y_loc s, v_loc s) := by simp [z, hs.2]
      rw [hzs, ← hv_loc_int s hs.1, mul_div_cancel_left₀ _ (pow_ne_zero _ hs.1.ne')]
    have hzr : (z r).2 = (∫ τ in (0 : ℝ)..r, τ ^ (N - 1) * H τ (y_loc τ)) / r ^ (N - 1) := by
      have : z r = (y_loc r, v_loc r) := by simp [z, hr.2]
      rw [this, ← hv_loc_int r hr_pos, mul_div_cancel_left₀ _ hpow_ne]
    exact hdiv_deriv.hasDerivWithinAt.congr_of_eventuallyEq heq hzr
  have hext_deriv : ∀ r : ℝ, δ ≤ r →
      HasDerivWithinAt (fun s ↦ (z s).1) (z r).2 (Ici δ) r ∧
      HasDerivWithinAt (fun s ↦ (z s).2)
        (-(((N : ℝ) - 1) / r) * (z r).2 + H r (z r).1) (Ici δ) r := by
    intro r hr
    have hextd : HasDerivAt extSol (extField N δ H (r - δ) (extSol (r - δ))) (r - δ) :=
      hasDerivAt_globalNonautSol _ _ _ _ _ (r - δ)
    have hshift := hextd.scomp r ((hasDerivAt_id' r).sub_const δ)
    rw [one_smul] at hshift
    have hmax : max (δ + (r - δ)) δ = r := by rw [add_sub_cancel, max_eq_left hr]
    have hadd : δ + (r - δ) = r := add_sub_cancel δ r
    have hzr : z r = extSol (r - δ) := by
      by_cases hle : r ≤ δ
      · have heq : r = δ := le_antisymm hle hr
        subst heq; simp [z, hext_zero]
      · simp [z, hle]
    have heq_Ici : EqOn z (fun s ↦ extSol (s - δ)) (Ici δ) := by
      intro s hs
      by_cases hle : s ≤ δ
      · have heq : s = δ := le_antisymm hle hs
        subst heq; simp [z, hext_zero]
      · simp [z, hle]
    have h1 : HasDerivWithinAt (fun s ↦ (z s).1)
        (extField N δ H (r - δ) (extSol (r - δ))).1 (Ici δ) r :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r hshift).hasDerivWithinAt.congr
        (fun s hs ↦ congrArg Prod.fst (heq_Ici hs)) (congrArg Prod.fst hzr)
    have h2 : HasDerivWithinAt (fun s ↦ (z s).2)
        (extField N δ H (r - δ) (extSol (r - δ))).2 (Ici δ) r :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r hshift).hasDerivWithinAt.congr
        (fun s hs ↦ congrArg Prod.snd (heq_Ici hs)) (congrArg Prod.snd hzr)
    have hfld1 : (extField N δ H (r - δ) (extSol (r - δ))).1 = (z r).2 := by
      simp [extField, hzr]
    have hfld2 : (extField N δ H (r - δ) (extSol (r - δ))).2 =
        -(((N : ℝ) - 1) / r) * (z r).2 + H r (z r).1 := by
      dsimp only [extField]
      rw [hmax, hadd, ← hzr]
    rw [hfld1] at h1
    rw [hfld2] at h2
    exact ⟨h1, h2⟩
  change (z 0).1 = y₀ ∧ (z 0).2 = 0 ∧
    Continuous (fun r ↦ (z r).1) ∧ Continuous (fun r ↦ (z r).2) ∧
    (∀ r : ℝ, 0 < r → HasDerivAt (fun s ↦ (z s).1) (z r).2 r) ∧
    (∀ r : ℝ, 0 < r →
      HasDerivAt (fun s ↦ (z s).2) (-(((N : ℝ) - 1) / r) * (z r).2 + H r (z r).1) r)
  refine ⟨?_, ?_, hz_cont.fst, hz_cont.snd, ?_, ?_⟩
  · have hz0 : z 0 = (y_loc 0, v_loc 0) := by simp [z, hδ.le]
    rw [hz0, hy_loc_int 0 ⟨le_rfl, hδ.le⟩, intervalIntegral.integral_same, add_zero]
  · have hz0 : z 0 = (y_loc 0, v_loc 0) := by simp [z, hδ.le]
    rw [hz0]; simp [v_loc]
  · intro r hr
    rcases lt_trichotomy r δ with hlt | rfl | hgt
    · have hz_eq : z r = (y_loc r, v_loc r) := by simp [z, hlt.le]
      rw [hz_eq]
      exact (hy_loc_deriv r ⟨hr, hlt.le⟩).hasDerivAt (Iic_mem_nhds hlt)
    · have hL := hy_loc_deriv r ⟨hr, le_rfl⟩
      have hR := (hext_deriv r le_rfl).1
      have hz_eq : z r = (y_loc r, v_loc r) := by simp [z]
      rw [hz_eq] at hR ⊢
      exact hasDerivWithinAt_univ.mp (by simpa [Iic_union_Ici] using hL.union hR)
    · exact (hext_deriv r hgt.le).1.hasDerivAt (Ici_mem_nhds hgt)
  · intro r hr
    rcases lt_trichotomy r δ with hlt | rfl | hgt
    · have hz_eq : z r = (y_loc r, v_loc r) := by simp [z, hlt.le]
      rw [hz_eq]
      exact (hv_loc_deriv r ⟨hr, hlt.le⟩).hasDerivAt (Iic_mem_nhds hlt)
    · have hL := hv_loc_deriv r ⟨hr, le_rfl⟩
      have hR := (hext_deriv r le_rfl).2
      have hz_eq : z r = (y_loc r, v_loc r) := by simp [z]
      rw [hz_eq] at hR ⊢
      exact hasDerivWithinAt_univ.mp (by simpa [Iic_union_Ici] using hL.union hR)
    · exact (hext_deriv r hgt.le).2.hasDerivAt (Ici_mem_nhds hgt)

/-- Quantitative stability bound for two solutions of perturbed singular radial ODEs on `[0, R]`. -/
theorem singularODE_dist_bound {N : ℕ} (hN : 1 ≤ N) {R K η : ℝ} (hR : 0 < R) (hK : 0 < K)
    (hη : 0 ≤ η) {H₁ H₂ : ℝ → ℝ → ℝ} {y₁ v₁ y₂ v₂ : ℝ → ℝ}
    (hy₁c : ContinuousOn y₁ (Icc 0 R)) (hv₁c : ContinuousOn v₁ (Icc 0 R))
    (hy₂c : ContinuousOn y₂ (Icc 0 R)) (hv₂c : ContinuousOn v₂ (Icc 0 R))
    (hv₁0 : v₁ 0 = 0) (hv₂0 : v₂ 0 = 0)
    (hH_int : ContinuousOn (fun r ↦ r ^ (N - 1) * (H₁ r (y₁ r) - H₂ r (y₂ r))) (Icc 0 R))
    (hH_est : ∀ r ∈ Icc 0 R, |H₁ r (y₁ r) - H₂ r (y₂ r)| ≤ K * |y₁ r - y₂ r| + η)
    (hy₁d : ∀ r ∈ Ioo 0 R, HasDerivAt y₁ (v₁ r) r)
    (hv₁d : ∀ r ∈ Ioo 0 R, HasDerivAt v₁ (-(((N : ℝ) - 1) / r) * v₁ r + H₁ r (y₁ r)) r)
    (hy₂d : ∀ r ∈ Ioo 0 R, HasDerivAt y₂ (v₂ r) r)
    (hv₂d : ∀ r ∈ Ioo 0 R, HasDerivAt v₂ (-(((N : ℝ) - 1) / r) * v₂ r + H₂ r (y₂ r)) r) :
    let r₀ : ℝ := min R (1 / Real.sqrt (K + 1))
    let K_g : ℝ := 1 + ((N : ℝ) - 1) / r₀ + K
    let M₀ : ℝ := 2 * |y₁ 0 - y₂ 0| + r₀ ^ 2 * η
    let D₀ : ℝ := max M₀ ((K * M₀ + η) * r₀)
    ∀ r ∈ Icc 0 R,
      |y₁ r - y₂ r| ≤ gronwallBound D₀ K_g η R ∧
      |v₁ r - v₂ r| ≤ gronwallBound D₀ K_g η R := by
  intro r₀ K_g M₀ D₀
  set dy : ℝ → ℝ := fun r ↦ y₁ r - y₂ r
  set dv : ℝ → ℝ := fun r ↦ v₁ r - v₂ r
  have hdyc : ContinuousOn dy (Icc 0 R) := hy₁c.sub hy₂c
  have hdvc : ContinuousOn dv (Icc 0 R) := hv₁c.sub hv₂c
  have hdv0 : dv 0 = 0 := by simp [dv, hv₁0, hv₂0]
  have hr₀_pos : 0 < r₀ := lt_min hR (by positivity)
  have hr₀_leR : r₀ ≤ R := min_le_left _ _
  have hr₀_sq : K * r₀ ^ 2 ≤ 1 := by
    have h1 : r₀ ≤ 1 / Real.sqrt (K + 1) := min_le_right _ _
    have h2 : r₀ ^ 2 ≤ (1 / Real.sqrt (K + 1)) ^ 2 := pow_le_pow_left₀ hr₀_pos.le h1 2
    rw [div_pow, one_pow, Real.sq_sqrt (by linarith)] at h2
    calc K * r₀ ^ 2 ≤ K * (1 / (K + 1)) := mul_le_mul_of_nonneg_left h2 hK.le
      _ = K / (K + 1) := by ring
      _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hKg_nn : 0 ≤ K_g := by
    have : 0 ≤ ((N : ℝ) - 1) / r₀ := div_nonneg hN1 hr₀_pos.le
    linarith
  have hM₀_nn : 0 ≤ M₀ := by positivity
  have hD₀_nn : 0 ≤ D₀ := le_trans hM₀_nn (le_max_left _ _)
  have hdv_int : ∀ r ∈ Icc 0 R,
      r ^ (N - 1) * dv r = ∫ t in (0 : ℝ)..r, t ^ (N - 1) * (H₁ t (y₁ t) - H₂ t (y₂ t)) := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · simp [hdv0]
    · have hderiv_w : ∀ t ∈ Ioo 0 r,
          HasDerivAt (fun s : ℝ ↦ s ^ (N - 1) * dv s)
            (t ^ (N - 1) * (H₁ t (y₁ t) - H₂ t (y₂ t))) t := by
        intro t ht
        have ht_in : t ∈ Ioo 0 R := ⟨ht.1, lt_of_lt_of_le ht.2 hr.2⟩
        have hdv_t : HasDerivAt dv
            (-(((N : ℝ) - 1) / t) * dv t + (H₁ t (y₁ t) - H₂ t (y₂ t))) t := by
          convert (hv₁d t ht_in).sub (hv₂d t ht_in) using 1
          simp only [dv]; ring
        have hpow_t : HasDerivAt (fun s : ℝ ↦ s ^ (N - 1))
            (((N - 1 : ℕ) : ℝ) * t ^ (N - 1 - 1)) t := by
          simpa using hasDerivAt_pow (N - 1) t
        convert hpow_t.mul hdv_t using 1
        have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
        rw [hcast]
        rcases N with _ | _ | m
        · omega
        · simp
        · have hsub1 : m + 2 - 1 = m + 1 := rfl
          have hsub2 : m + 1 - 1 = m := rfl
          simp only [hsub1, hsub2]; field_simp [ht.1.ne']; ring
      have hw_cont : ContinuousOn (fun s : ℝ ↦ s ^ (N - 1) * dv s) (Icc 0 r) :=
        ((continuous_id.pow (N - 1)).continuousOn).mul (hdvc.mono (Icc_subset_Icc_right hr.2))
      have hint_w := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 hw_cont
        hderiv_w ((hH_int.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1)
      simpa [hdv0] using hint_w.symm
  have hdy_int : ∀ r ∈ Icc 0 R, dy r = dy 0 + ∫ s in (0 : ℝ)..r, dv s := by
    intro r hr
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
      (hdyc.mono (Icc_subset_Icc_right hr.2))
      (fun t ht ↦ (hy₁d t ⟨ht.1, lt_of_lt_of_le ht.2 hr.2⟩).sub
        (hy₂d t ⟨ht.1, lt_of_lt_of_le ht.2 hr.2⟩))
      ((hdvc.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1)
    linarith
  obtain ⟨rm, hrm_mem, hrm_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr₀_pos.le)
      (continuous_abs.comp_continuousOn (hdyc.mono (Icc_subset_Icc_right hr₀_leR)))
  set M : ℝ := |dy rm|
  have hM_bound : ∀ t ∈ Icc 0 r₀, |dy t| ≤ M := fun t ht ↦ hrm_max ht
  have hdv_bound : ∀ r ∈ Icc 0 r₀, |dv r| ≤ (K * M + η) * r := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · simp [hdv0]
    · have hle_int : |r ^ (N - 1) * dv r| ≤ ∫ t in (0 : ℝ)..r, t ^ (N - 1) * (K * M + η) := by
        rw [hdv_int r ⟨hr.1, hr.2.trans hr₀_leR⟩, ← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le hr.1
          (Eventually.of_forall fun t ht ↦ ?_)
          (((continuous_id.pow (N - 1)).mul continuous_const).intervalIntegrable _ _)
        have ht_in : t ∈ Icc 0 r₀ := ⟨ht.1.le, ht.2.trans hr.2⟩
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht.1.le _)]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht.1.le _)
        have h1 := hH_est t ⟨ht_in.1, ht_in.2.trans hr₀_leR⟩
        have h2 := mul_le_mul_of_nonneg_left (hM_bound t ht_in) hK.le
        linarith
      have heval : ∫ t in (0 : ℝ)..r, t ^ (N - 1) * (K * M + η) =
          r ^ N / (N : ℝ) * (K * M + η) := by
        rw [intervalIntegral.integral_mul_const, integral_pow]
        have hN_eq : N - 1 + 1 = N := Nat.sub_add_cancel hN
        have hN_cast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
          rw [Nat.cast_sub hN, Nat.cast_one]; ring
        rw [hN_eq, zero_pow (by omega), sub_zero, hN_cast]
      rw [heval, abs_mul, abs_of_nonneg (pow_nonneg hr_pos.le _)] at hle_int
      have hr_pow : r ^ N = r ^ (N - 1) * r := by
        conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ]
      rw [hr_pow] at hle_int
      have hN1' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hKMη : 0 ≤ K * M + η := by positivity
      have hle2 : r ^ (N - 1) * |dv r| ≤ r ^ (N - 1) * ((K * M + η) * r) := by
        calc r ^ (N - 1) * |dv r|
            ≤ r ^ (N - 1) * r / (N : ℝ) * (K * M + η) := hle_int
          _ = r ^ (N - 1) * ((K * M + η) * r) / (N : ℝ) := by ring
          _ ≤ r ^ (N - 1) * ((K * M + η) * r) := div_le_self (by positivity) hN1'
      exact le_of_mul_le_mul_left hle2 (pow_pos hr_pos _)
  have hM_le_M₀ : M ≤ M₀ := by
    have hdy_rm : |dy rm| ≤ |dy 0| + ∫ s in (0 : ℝ)..rm, (K * M + η) * s := by
      rw [hdy_int rm ⟨hrm_mem.1, hrm_mem.2.trans hr₀_leR⟩]
      refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le hrm_mem.1
        (Eventually.of_forall fun s hs ↦ ?_)
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)
      rw [Real.norm_eq_abs]
      exact hdv_bound s ⟨hs.1.le, hs.2.trans hrm_mem.2⟩
    have heval : ∫ s in (0 : ℝ)..rm, (K * M + η) * s = (K * M + η) * (rm ^ 2 / 2) := by
      rw [intervalIntegral.integral_const_mul]
      have hsq : ∫ s in (0 : ℝ)..rm, s = rm ^ 2 / 2 := by
        simp
      rw [hsq]
    rw [heval] at hdy_rm
    have hrm_sq : rm ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ hrm_mem.1 hrm_mem.2 2
    have hKMη : 0 ≤ K * M + η := by positivity
    have hstep : M ≤ |dy 0| + (1 / 2) * M + r₀ ^ 2 / 2 * η := by
      calc M = |dy rm| := rfl
        _ ≤ |dy 0| + (K * M + η) * (rm ^ 2 / 2) := hdy_rm
        _ ≤ |dy 0| + (K * M + η) * (r₀ ^ 2 / 2) := by nlinarith
        _ = |dy 0| + (K * r₀ ^ 2) * ((1 / 2) * M) + r₀ ^ 2 / 2 * η := by ring
        _ ≤ |dy 0| + 1 * ((1 / 2) * M) + r₀ ^ 2 / 2 * η := by
            have := mul_le_mul_of_nonneg_right hr₀_sq (show 0 ≤ (1 / 2) * M by positivity)
            linarith
        _ = |dy 0| + (1 / 2) * M + r₀ ^ 2 / 2 * η := by ring
    dsimp only [M₀, dy] at *
    linarith
  have hnorm_r₀ : ∀ r ∈ Icc 0 r₀, |dy r| ≤ D₀ ∧ |dv r| ≤ D₀ := fun r hr ↦ by
    refine ⟨(hM_bound r hr).trans (hM_le_M₀.trans (le_max_left _ _)), ?_⟩
    have h1 := hdv_bound r hr
    have h2 : (K * M + η) * r ≤ (K * M₀ + η) * r₀ :=
      mul_le_mul (by nlinarith) hr.2 hr.1 (by positivity)
    exact (h1.trans h2).trans (le_max_right _ _)
  have hD₀_le_gron : D₀ ≤ gronwallBound D₀ K_g η R := by
    have hmono := gronwallBound_mono hD₀_nn hη hKg_nn hR.le
    simpa [gronwallBound_x0] using hmono
  have hgron : ∀ r ∈ Icc r₀ R, ‖(dy r, dv r)‖ ≤ gronwallBound D₀ K_g η (r - r₀) := by
    refine norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun t ↦ (dy t, dv t))
      (f' := fun t ↦ (dv t, -(((N : ℝ) - 1) / t) * dv t + (H₁ t (y₁ t) - H₂ t (y₂ t))))
      (δ := D₀) (K := K_g) (ε := η) (a := r₀) (b := R) ?_ ?_ ?_ ?_
    · exact (hdyc.mono (Icc_subset_Icc_left hr₀_pos.le)).prodMk
        (hdvc.mono (Icc_subset_Icc_left hr₀_pos.le))
    · intro t ht
      have ht_in : t ∈ Ioo 0 R := ⟨lt_of_lt_of_le hr₀_pos ht.1, ht.2⟩
      have h1 : HasDerivAt dy (dv t) t := (hy₁d t ht_in).sub (hy₂d t ht_in)
      have h2 : HasDerivAt dv
          (-(((N : ℝ) - 1) / t) * dv t + (H₁ t (y₁ t) - H₂ t (y₂ t))) t := by
        convert (hv₁d t ht_in).sub (hv₂d t ht_in) using 1
        simp only [dv]; ring
      exact (HasDerivAt.prodMk h1 h2).hasDerivWithinAt
    · rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
      exact hnorm_r₀ r₀ ⟨hr₀_pos.le, le_rfl⟩
    · intro t ht
      have hcoef : ((N : ℝ) - 1) / t ≤ ((N : ℝ) - 1) / r₀ :=
        div_le_div_of_nonneg_left hN1 hr₀_pos ht.1
      have ht_in : t ∈ Icc 0 R := ⟨le_trans hr₀_pos.le ht.1, ht.2.le⟩
      have hdy_le : |dy t| ≤ ‖(dy t, dv t)‖ := by
        simp [Real.norm_eq_abs]
      have hdv_le : |dv t| ≤ ‖(dy t, dv t)‖ := by
        simp [Real.norm_eq_abs]
      rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
      constructor
      · have hKg1 : 1 ≤ K_g := by
          have : 0 ≤ ((N : ℝ) - 1) / r₀ := div_nonneg hN1 hr₀_pos.le
          linarith
        exact hdv_le.trans (by nlinarith [norm_nonneg (dy t, dv t)])
      · have hH_le : |H₁ t (y₁ t) - H₂ t (y₂ t)| ≤ K * ‖(dy t, dv t)‖ + η := by
          have h1 := hH_est t ht_in
          have h2 := mul_le_mul_of_nonneg_left hdy_le hK.le
          linarith
        calc |-(((N : ℝ) - 1) / t) * dv t + (H₁ t (y₁ t) - H₂ t (y₂ t))|
            ≤ |-(((N : ℝ) - 1) / t) * dv t| + |H₁ t (y₁ t) - H₂ t (y₂ t)| := abs_add_le _ _
          _ = ((N : ℝ) - 1) / t * |dv t| + |H₁ t (y₁ t) - H₂ t (y₂ t)| := by
              rw [abs_mul, abs_neg,
                abs_of_nonneg (div_nonneg hN1 (lt_of_lt_of_le hr₀_pos ht.1).le)]
          _ ≤ ((N : ℝ) - 1) / r₀ * ‖(dy t, dv t)‖ + (K * ‖(dy t, dv t)‖ + η) :=
              add_le_add
                (mul_le_mul hcoef hdv_le (abs_nonneg _) (div_nonneg hN1 hr₀_pos.le)) hH_le
          _ ≤ K_g * ‖(dy t, dv t)‖ + η := by nlinarith [norm_nonneg (dy t, dv t)]
  intro r hr
  by_cases hle : r ≤ r₀
  · have h := hnorm_r₀ r ⟨hr.1, hle⟩
    exact ⟨h.1.trans hD₀_le_gron, h.2.trans hD₀_le_gron⟩
  · push Not at hle
    have h1 := hgron r ⟨hle.le, hr.2⟩
    have h2 : gronwallBound D₀ K_g η (r - r₀) ≤ gronwallBound D₀ K_g η R :=
      gronwallBound_mono hD₀_nn hη hKg_nn (by linarith [hr.2])
    have h3 : ‖(dy r, dv r)‖ ≤ gronwallBound D₀ K_g η R := h1.trans h2
    have hdy_r : |dy r| ≤ ‖(dy r, dv r)‖ := by
      simp [Real.norm_eq_abs]
    have hdv_r : |dv r| ≤ ‖(dy r, dv r)‖ := by
      simp [Real.norm_eq_abs]
    exact ⟨hdy_r.trans h3, hdv_r.trans h3⟩

/-- Singular IVP uniqueness on `[0, T]` as an immediate corollary of `singularODE_dist_bound`. -/
theorem singularODE_unique_on {N : ℕ} (hN : 1 ≤ N) {T K : ℝ} (hT : 0 < T) (hK : 0 < K)
    {H : ℝ → ℝ → ℝ} {y₁ v₁ y₂ v₂ : ℝ → ℝ}
    (hy₁c : ContinuousOn y₁ (Icc 0 T)) (hv₁c : ContinuousOn v₁ (Icc 0 T))
    (hy₂c : ContinuousOn y₂ (Icc 0 T)) (hv₂c : ContinuousOn v₂ (Icc 0 T))
    (hy0 : y₁ 0 = y₂ 0) (hv₁0 : v₁ 0 = 0) (hv₂0 : v₂ 0 = 0)
    (hH_int : ContinuousOn (fun r ↦ r ^ (N - 1) * (H r (y₁ r) - H r (y₂ r))) (Icc 0 T))
    (hHlip : ∀ r ∈ Icc 0 T, |H r (y₁ r) - H r (y₂ r)| ≤ K * |y₁ r - y₂ r|)
    (hy₁d : ∀ r ∈ Ioo 0 T, HasDerivAt y₁ (v₁ r) r)
    (hv₁d : ∀ r ∈ Ioo 0 T, HasDerivAt v₁ (-(((N : ℝ) - 1) / r) * v₁ r + H r (y₁ r)) r)
    (hy₂d : ∀ r ∈ Ioo 0 T, HasDerivAt y₂ (v₂ r) r)
    (hv₂d : ∀ r ∈ Ioo 0 T, HasDerivAt v₂ (-(((N : ℝ) - 1) / r) * v₂ r + H r (y₂ r)) r) :
    ∀ r ∈ Icc 0 T, y₁ r = y₂ r ∧ v₁ r = v₂ r := by
  intro r hr
  have h := singularODE_dist_bound hN hT hK le_rfl (H₁ := H) (H₂ := H)
    hy₁c hv₁c hy₂c hv₂c hv₁0 hv₂0 hH_int (fun t ht ↦ by rw [add_zero]; exact hHlip t ht)
    hy₁d hv₁d hy₂d hv₂d r hr
  simp only [hy0, sub_self, abs_zero, mul_zero, add_zero, zero_mul, max_self,
    gronwallBound_ε0_δ0] at h
  exact ⟨sub_eq_zero.mp (abs_nonpos_iff.mp h.1), sub_eq_zero.mp (abs_nonpos_iff.mp h.2)⟩

end SingularODE

end TauCeti
