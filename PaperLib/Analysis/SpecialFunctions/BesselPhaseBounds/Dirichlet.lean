/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.BesselPhaseBounds.Phase
public import PaperLib.Analysis.SpecialFunctions.HankelAsymptotics

import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Real-Order Scaled Hankel Limits and Dirichlet Liouville–Olver Prüfer Phase

This module establishes the large-argument scaled Hankel cosine and sine limits for `Real.besselJ ν`
and `deriv (Real.besselJ ν)` across all real orders `ν > -1 / 2`, and constructs the continuous
Dirichlet Liouville–Olver Prüfer phase `Real.dirPruferTheta ν` on `(ν, ∞)` for `ν ≥ 0`:

1. **Scaled real-order Hankel limits** (`Real.tendsto_sqrt_mul_besselJ_sub_hankel_real`,
   `Real.tendsto_sqrt_mul_deriv_besselJ_add_hankel_real`): for every `-1 / 2 < ν`,
   `√x * besselJ ν x - √(2 / π) * cos (hankelPhase ν x) → 0` and
   `√x * deriv (besselJ ν) x + √(2 / π) * sin (hankelPhase ν x) → 0` as `x → ∞`.
2. **Dirichlet Liouville–Olver Prüfer phase** (`Real.dirPruferTheta`): anchored at the first
   positive zero `j_{ν, 1} = Real.besselJOrderZero ν 1`, strictly increasing on `(ν, ∞)`, taking
   exact value `(k - 1) * π` at `j_{ν, k}` (`k ≥ 1`), with strictly increasing phase defect
   `dirPruferTheta ν x - realBesselPhase ν x` converging to `-3 * π / 4` as `x → ∞`.

## Main declarations

* `Real.tendsto_sqrt_mul_besselJ_sub_hankel_real`,
  `Real.tendsto_sqrt_mul_deriv_besselJ_add_hankel_real`.
* `Real.dirPruferTheta`, `Real.dirPruferTheta_def`, `Real.dirPruferTheta_besselJOrderZero_one`,
  `Real.strictMonoOn_dirPruferTheta`, `Real.dirPruferTheta_besselJOrderZero`,
  `Real.strictMonoOn_dirPruferTheta_sub_realBesselPhase`,
  `Real.tendsto_dirPruferTheta_sub_realBesselPhase`.

## References

* Nikolay Filonov, Michael Levitin, Iosif Polterovich, David A. Sher, *P\'olya's conjecture for
  Euclidean balls*, arXiv:2203.07696 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real ContDiff

namespace Real

/-! ### Scaled large-argument Hankel cosine and sine limits for real orders -/

/-- For every real order `ν > -1 / 2`,
`√x * besselJ ν x - √(2 / π) * cos (hankelPhase ν x) → 0` as `x → ∞`. -/
theorem tendsto_sqrt_mul_besselJ_sub_hankel_real {ν : ℝ} (hν : -1 / 2 < ν) :
    Tendsto (fun x : ℝ ↦ √x * besselJ ν x - √(2 / π) * cos (hankelPhase ν x)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_besselJ_sub_hankelCosApprox_le hν 1
  let c₁ : ℝ := hankelCoeff ν 1
  refine squeeze_zero_norm' (a := fun x : ℝ ↦ (√(2 / π) * |c₁| + C) * x⁻¹) ?_
    (by simpa using tendsto_inv_atTop_zero.const_mul (√(2 / π) * |c₁| + C))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have happrox : √x * hankelCosApprox ν 1 x =
      √(2 / π) * cos (hankelPhase ν x) - √(2 / π) * sin (hankelPhase ν x) * (c₁ * x⁻¹) := by
    rw [hankelCosApprox_def,
      show hankelEvenPoly ν 1 x = 1 by rw [hankelEvenPoly_succ, hankelEvenPoly_zero]; simp,
      show hankelOddPoly ν 1 x = c₁ * x⁻¹ by
        rw [hankelOddPoly_succ, hankelOddPoly_zero]; simp [c₁],
      mul_one, ← mul_assoc,
      show √x * √(2 / (π * x)) = √(2 / π) by
        rw [← sqrt_mul hx0.le]; congr 1; field_simp [hx0.ne']]
    ring
  have h1 : |√x * besselJ ν x - √x * hankelCosApprox ν 1 x| ≤ C * x ^ (-2 : ℝ) := by
    rw [← mul_sub, abs_mul, abs_of_pos (sqrt_pos.mpr hx0)]
    calc √x * |besselJ ν x - hankelCosApprox ν 1 x|
        ≤ √x * (C * x ^ (-(2 * ((1 : ℕ) : ℝ) + 1 / 2))) :=
          mul_le_mul_of_nonneg_left (hbd x hx) (sqrt_nonneg x)
      _ = C * (x ^ (1 / 2 : ℝ) * x ^ (-(5 / 2 : ℝ))) := by rw [sqrt_eq_rpow]; norm_num; ring
      _ = C * x ^ (-2 : ℝ) := by rw [← rpow_add hx0]; norm_num
  have hx2 : x ^ (-2 : ℝ) ≤ x⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg hx0.le, rpow_natCast]
    exact inv_anti₀ hx0 (by nlinarith)
  have h2 : |√(2 / π) * sin (hankelPhase ν x) * (c₁ * x⁻¹)| ≤ √(2 / π) * |c₁| * x⁻¹ := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _), abs_of_pos (inv_pos.mpr hx0)]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_sin_le_one _) (sqrt_nonneg _)) (by positivity)).trans_eq
      (by ring)
  rw [norm_eq_abs, show √x * besselJ ν x - √(2 / π) * cos (hankelPhase ν x) =
    (√x * besselJ ν x - √x * hankelCosApprox ν 1 x) -
      √(2 / π) * sin (hankelPhase ν x) * (c₁ * x⁻¹) by linarith [happrox]]
  exact (abs_sub _ _).trans ((add_le_add (h1.trans (mul_le_mul_of_nonneg_left hx2 hC)) h2).trans_eq
    (by ring))

/-- For every real order `ν > -1 / 2`,
`√x * deriv (besselJ ν) x + √(2 / π) * sin (hankelPhase ν x) → 0` as `x → ∞`. -/
theorem tendsto_sqrt_mul_deriv_besselJ_add_hankel_real {ν : ℝ} (hν : -1 / 2 < ν) :
    Tendsto (fun x : ℝ ↦ √x * deriv (besselJ ν) x + √(2 / π) * sin (hankelPhase ν x))
      atTop (𝓝 0) := by
  have hJ := tendsto_sqrt_mul_besselJ_sub_hankel_real hν
  have hJp := tendsto_sqrt_mul_besselJ_sub_hankel_real (by linarith : -1 / 2 < ν + 1)
  have hterm : Tendsto (fun x : ℝ ↦ (ν / x) * (√x * besselJ ν x)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ ν / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hbdd : ∀ᶠ x in atTop, |√x * besselJ ν x| ≤ √(2 / π) + 1 := by
      filter_upwards [hJ.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with x hx
      rw [Real.dist_eq, sub_zero] at hx
      have hc : |√(2 / π) * cos (hankelPhase ν x)| ≤ √(2 / π) := by
        rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
        exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_cos_le_one _)
      have h1 := abs_lt.mp hx; have h2 := abs_le.mp hc
      rw [abs_le]; constructor <;> linarith
    have hfn : Tendsto (fun x : ℝ ↦ |ν / x|) atTop (𝓝 0) := by
      have h := (continuous_abs.tendsto (0 : ℝ)).comp h0; rw [abs_zero] at h
      exact h.congr fun _ ↦ rfl
    refine squeeze_zero_norm' (a := fun x : ℝ ↦ |ν / x| * (√(2 / π) + 1)) ?_
      (by simpa using hfn.mul_const (√(2 / π) + 1))
    filter_upwards [hbdd] with x hx
    rw [norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  refine (by simpa using hterm.sub hJp :
    Tendsto (fun x : ℝ ↦ (ν / x) * (√x * besselJ ν x) -
      (√x * besselJ (ν + 1) x - √(2 / π) * cos (hankelPhase (ν + 1) x))) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hd : deriv (besselJ ν) x = ν / x * besselJ ν x - besselJ (ν + 1) x := by
    have h := deriv_besselJ ν hx
    field_simp [hx.ne'] at h ⊢
    linarith
  rw [hd, show hankelPhase (ν + 1) x = hankelPhase ν x - π / 2 by
    rw [hankelPhase_def, hankelPhase_def]; ring, cos_sub_pi_div_two]
  ring

/-! ### Liouville–Olver Prüfer transformation for real-order Bessel zeros -/

private lemma hasDerivAt_sqrt_sq_sub_dir {c x : ℝ} (h : c ^ 2 < x ^ 2) :
    HasDerivAt (fun y : ℝ ↦ √(y ^ 2 - c ^ 2)) (x / √(x ^ 2 - c ^ 2)) x := by
  have hs : 0 < x ^ 2 - c ^ 2 := sub_pos.mpr h
  refine ((hasDerivAt_sqrt hs.ne').comp x (by simpa using (hasDerivAt_pow 2 x).sub_const (c ^ 2))
    ).congr_deriv ?_
  field_simp [(sqrt_pos.mpr hs).ne']

private lemma hasDerivAt_deriv_besselJ_dir (ν : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (besselJ ν)) (deriv (deriv (besselJ ν)) r) r := by
  have hev : deriv (besselJ ν) =ᶠ[𝓝 r] fun y ↦ (besselJ (ν - 1) y - besselJ (ν + 1) y) / 2 := by
    filter_upwards [eventually_gt_nhds hr] with y hy using deriv_besselJ_eq_sub_div ν hy
  exact ((((hasDerivAt_besselJ_div (ν - 1) hr).sub
    (hasDerivAt_besselJ_div (ν + 1) hr)).div_const 2).congr_of_eventuallyEq hev
    ).differentiableAt.hasDerivAt

private def dirPruferA (ν x : ℝ) : ℝ :=
  -x * deriv (besselJ ν) x - x ^ 2 / (2 * (x ^ 2 - ν ^ 2)) * besselJ ν x

private def dirPruferB (ν x : ℝ) : ℝ := -√(x ^ 2 - ν ^ 2) * besselJ ν x

private def dirPruferR (ν x : ℝ) : ℝ :=
  x ^ 2 * (x ^ 2 + 4 * ν ^ 2) / (4 * (x ^ 2 - ν ^ 2) ^ 3)

private def dirPruferOmega (ν x : ℝ) : ℝ :=
  (√(x ^ 2 - ν ^ 2) / x) *
    (1 + dirPruferR ν x * dirPruferB ν x ^ 2 / (dirPruferA ν x ^ 2 + dirPruferB ν x ^ 2))

/-- Continuous Dirichlet Liouville–Olver Prüfer phase on `(ν, ∞)` anchored at the first positive
zero `j_{ν, 1} = Real.besselJOrderZero ν 1`. -/
def dirPruferTheta (ν x : ℝ) : ℝ :=
  ∫ t in besselJOrderZero ν 1..x, (√(t ^ 2 - ν ^ 2) / t) *
    (1 + (t ^ 2 * (t ^ 2 + 4 * ν ^ 2) / (4 * (t ^ 2 - ν ^ 2) ^ 3)) *
      (-√(t ^ 2 - ν ^ 2) * besselJ ν t) ^ 2 /
      ((-t * deriv (besselJ ν) t - t ^ 2 / (2 * (t ^ 2 - ν ^ 2)) * besselJ ν t) ^ 2 +
        (-√(t ^ 2 - ν ^ 2) * besselJ ν t) ^ 2))

/-- Unfolding formula for `Real.dirPruferTheta`. -/
lemma dirPruferTheta_def (ν x : ℝ) :
    dirPruferTheta ν x = ∫ t in besselJOrderZero ν 1..x, (√(t ^ 2 - ν ^ 2) / t) *
      (1 + (t ^ 2 * (t ^ 2 + 4 * ν ^ 2) / (4 * (t ^ 2 - ν ^ 2) ^ 3)) *
        (-√(t ^ 2 - ν ^ 2) * besselJ ν t) ^ 2 /
        ((-t * deriv (besselJ ν) t - t ^ 2 / (2 * (t ^ 2 - ν ^ 2)) * besselJ ν t) ^ 2 +
          (-√(t ^ 2 - ν ^ 2) * besselJ ν t) ^ 2)) := rfl

/-- Anchor vanishing `Real.dirPruferTheta ν (Real.besselJOrderZero ν 1) = 0` for all `ν : ℝ`. -/
@[grind =]
theorem dirPruferTheta_besselJOrderZero_one (ν : ℝ) :
    dirPruferTheta ν (besselJOrderZero ν 1) = 0 := by
  rw [dirPruferTheta_def, intervalIntegral.integral_same]

private lemma dirPrufer_norm_sq_pos {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : ν < x) :
    0 < dirPruferA ν x ^ 2 + dirPruferB ν x ^ 2 := by
  have hx0 : 0 < x := hν.trans_lt hx
  have hp : 0 < √(x ^ 2 - ν ^ 2) := sqrt_pos.mpr (by nlinarith)
  by_contra! hle
  have hA0 : dirPruferA ν x = 0 := by
    nlinarith [sq_nonneg (dirPruferA ν x), sq_nonneg (dirPruferB ν x)]
  have hB0 : dirPruferB ν x = 0 := by
    nlinarith [sq_nonneg (dirPruferA ν x), sq_nonneg (dirPruferB ν x)]
  have hJ0 : besselJ ν x = 0 := (mul_eq_zero.mp hB0).resolve_left (neg_ne_zero.mpr hp.ne')
  have hd0 : deriv (besselJ ν) x = 0 := by
    dsimp only [dirPruferA] at hA0
    rw [hJ0, mul_zero, sub_zero] at hA0
    exact (mul_eq_zero.mp hA0).resolve_left (neg_ne_zero.mpr hx0.ne')
  exact deriv_besselJ_ne_zero_of_eq_zero (by linarith) hx0 hJ0 hd0

private def dirPruferDerivA (ν x : ℝ) : ℝ :=
  ((x ^ 2 - ν ^ 2) / x + ν ^ 2 * x / (x ^ 2 - ν ^ 2) ^ 2) * besselJ ν x -
    x ^ 2 / (2 * (x ^ 2 - ν ^ 2)) * deriv (besselJ ν) x

private def dirPruferDerivB (ν x : ℝ) : ℝ :=
  -(x / √(x ^ 2 - ν ^ 2) * besselJ ν x + √(x ^ 2 - ν ^ 2) * deriv (besselJ ν) x)

private lemma hasDerivAt_dirPruferA_dirPruferB {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : ν < x) :
    HasDerivAt (dirPruferA ν) (dirPruferDerivA ν x) x ∧
      HasDerivAt (dirPruferB ν) (dirPruferDerivB ν x) x := by
  have hx0 : 0 < x := hν.trans_lt hx
  have hs_pos : 0 < x ^ 2 - ν ^ 2 := by nlinarith
  set p : ℝ := √(x ^ 2 - ν ^ 2)
  have hJd : HasDerivAt (besselJ ν) (deriv (besselJ ν) x) x :=
    (hasDerivAt_besselJ ν hx0).differentiableAt.hasDerivAt
  have hdJd : HasDerivAt (deriv (besselJ ν)) (deriv (deriv (besselJ ν)) x) x :=
    hasDerivAt_deriv_besselJ_dir ν hx0
  have ho := sq_mul_deriv_deriv_besselJ_add ν hx0
  have hp_d : HasDerivAt (fun y : ℝ ↦ √(y ^ 2 - ν ^ 2)) (x / p) x :=
    hasDerivAt_sqrt_sq_sub_dir (by nlinarith)
  have hB : HasDerivAt (dirPruferB ν) (dirPruferDerivB ν x) x := by
    rw [show dirPruferB ν = fun y : ℝ ↦ -(√(y ^ 2 - ν ^ 2) * besselJ ν y) from
      funext fun _ ↦ neg_mul _ _]
    exact (hp_d.fun_mul hJd).neg.congr_deriv rfl
  have hrat_d : HasDerivAt (fun y : ℝ ↦ y ^ 2 / (2 * (y ^ 2 - ν ^ 2)))
      (-(ν ^ 2 * x) / (x ^ 2 - ν ^ 2) ^ 2) x := by
    refine ((hasDerivAt_pow 2 x).fun_div
      (((hasDerivAt_pow 2 x).sub_const (ν ^ 2)).const_mul 2) (by positivity)).congr_deriv ?_
    change (↑2 * x ^ (2 - 1) * (2 * (x ^ 2 - ν ^ 2)) -
      x ^ 2 * (2 * (↑2 * x ^ (2 - 1)))) / (2 * (x ^ 2 - ν ^ 2)) ^ 2 =
      -(ν ^ 2 * x) / (x ^ 2 - ν ^ 2) ^ 2
    field_simp [hs_pos.ne']; ring
  have hterm1 : HasDerivAt (fun y : ℝ ↦ -y * deriv (besselJ ν) y)
      ((x ^ 2 - ν ^ 2) / x * besselJ ν x) x := by
    rw [show (fun y : ℝ ↦ -y * deriv (besselJ ν) y) = fun y ↦ -(y * deriv (besselJ ν) y) from
      funext fun _ ↦ neg_mul _ _]
    refine ((hasDerivAt_id' x).fun_mul hdJd).neg.congr_deriv ?_
    change -(1 * deriv (besselJ ν) x + x * deriv (deriv (besselJ ν)) x) =
      (x ^ 2 - ν ^ 2) / x * besselJ ν x
    field_simp [hx0.ne']; linear_combination -ho
  exact ⟨(hterm1.fun_sub (hrat_d.fun_mul hJd)).congr_deriv (by dsimp only [dirPruferDerivA]; ring),
    hB⟩

private lemma dirPrufer_wronskian_eq {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : ν < x) :
    (dirPruferA ν x * dirPruferDerivB ν x - dirPruferDerivA ν x * dirPruferB ν x) /
      (dirPruferA ν x ^ 2 + dirPruferB ν x ^ 2) = dirPruferOmega ν x := by
  have hx0 : 0 < x := hν.trans_lt hx
  have hs_pos : 0 < x ^ 2 - ν ^ 2 := by nlinarith
  set p : ℝ := √(x ^ 2 - ν ^ 2)
  have hp_pos : 0 < p := sqrt_pos.mpr hs_pos
  have hp_sq : p ^ 2 = x ^ 2 - ν ^ 2 := sq_sqrt hs_pos.le
  have hnorm_pos : 0 < dirPruferA ν x ^ 2 + dirPruferB ν x ^ 2 := dirPrufer_norm_sq_pos hν hx
  set J := besselJ ν x; set dJ := deriv (besselJ ν) x
  have hnum : dirPruferA ν x * dirPruferDerivB ν x - dirPruferDerivA ν x * dirPruferB ν x =
      (p / x) * (dirPruferA ν x ^ 2 + dirPruferB ν x ^ 2 +
        dirPruferR ν x * dirPruferB ν x ^ 2) := by
    dsimp only [dirPruferA, dirPruferB, dirPruferDerivA, dirPruferDerivB, dirPruferR]
    change (-x * dJ - x ^ 2 / (2 * (x ^ 2 - ν ^ 2)) * J) * -(x / p * J + p * dJ) -
        (((x ^ 2 - ν ^ 2) / x + ν ^ 2 * x / (x ^ 2 - ν ^ 2) ^ 2) * J -
          x ^ 2 / (2 * (x ^ 2 - ν ^ 2)) * dJ) * (-p * J) =
      (p / x) * ((-x * dJ - x ^ 2 / (2 * (x ^ 2 - ν ^ 2)) * J) ^ 2 + (-p * J) ^ 2 +
        (x ^ 2 * (x ^ 2 + 4 * ν ^ 2) / (4 * (x ^ 2 - ν ^ 2) ^ 3)) * (-p * J) ^ 2)
    rw [show x ^ 2 - ν ^ 2 = p ^ 2 from hp_sq.symm]
    field_simp [hx0.ne', hp_pos.ne']; ring
  dsimp only [dirPruferOmega]; rw [hnum]; change (p / x) * _ / _ = (p / x) * _
  field_simp [hx0.ne', hnorm_pos.ne']

private lemma continuousOn_dirPruferOmega {ν : ℝ} (hν : 0 ≤ ν) :
    ContinuousOn (dirPruferOmega ν) (Ioi ν) := fun x (hx : ν < x) ↦ by
  have hx0 : 0 < x := hν.trans_lt hx
  have hs_pos : 0 < x ^ 2 - ν ^ 2 := by nlinarith
  have hcA := (hasDerivAt_dirPruferA_dirPruferB hν hx).1.continuousAt
  have hcB := (hasDerivAt_dirPruferA_dirPruferB hν hx).2.continuousAt
  have hcR : ContinuousAt (dirPruferR ν) x :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
  have hc1 : ContinuousAt (fun y : ℝ ↦ √(y ^ 2 - ν ^ 2) / y) x :=
    ContinuousAt.div ((continuous_sqrt.comp (by fun_prop)).continuousAt) continuousAt_id hx0.ne'
  exact (hc1.mul (continuousAt_const.add ((hcR.mul (hcB.pow 2)).div
    ((hcA.pow 2).add (hcB.pow 2)) (dirPrufer_norm_sq_pos hν hx).ne'))).continuousWithinAt

private lemma hasDerivAt_dirPruferTheta {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : ν < x) :
    HasDerivAt (dirPruferTheta ν) (dirPruferOmega ν x) x := by
  have hsub : uIcc (besselJOrderZero ν 1) x ⊆ Ioi ν := fun t ht ↦
    lt_of_lt_of_le (lt_min (lt_besselJOrderZero hν le_rfl) hx) ht.1
  exact intervalIntegral.integral_hasDerivAt_right
    (((continuousOn_dirPruferOmega hν).mono hsub).intervalIntegrable)
    ((continuousOn_dirPruferOmega hν).stronglyMeasurableAtFilter isOpen_Ioi x hx)
    ((continuousOn_dirPruferOmega hν).continuousAt (isOpen_Ioi.mem_nhds hx))

private lemma deriv_besselJ_neg_at_first_zero {ν : ℝ} (hν : -1 < ν) :
    deriv (besselJ ν) (besselJOrderZero ν 1) < 0 := by
  set z₁ := besselJOrderZero ν 1
  have hz₁_pos : 0 < z₁ := besselJOrderZero_pos hν le_rfl
  have hz₁_zero : besselJ ν z₁ = 0 := besselJ_besselJOrderZero hν le_rfl
  have hd_ne : deriv (besselJ ν) z₁ ≠ 0 := deriv_besselJ_besselJOrderZero_ne_zero hν le_rfl
  have hd_le : deriv (besselJ ν) z₁ ≤ 0 := by
    refine le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp
      (hasDerivAt_besselJ ν hz₁_pos).differentiableAt.hasDerivAt).1 ?_
    filter_upwards [Ioo_mem_nhdsLT hz₁_pos] with x hx
    rw [slope_def_field, hz₁_zero, sub_zero]
    have hx_pos_J : 0 < besselJ ν x := by
      rw [besselJ_eq_rpow_mul_besselJOrderReduced]
      refine mul_pos (rpow_pos_of_pos (half_pos hx.1) ν) ?_
      by_contra! hle
      have h0 : 0 < besselJOrderReduced ν (0 ^ 2) := by
        rw [zero_pow two_ne_zero, besselJOrderReduced_zero]
        exact inv_pos.mpr (Gamma_pos_of_pos (by linarith))
      have hcont : ContinuousOn (fun y : ℝ ↦ besselJOrderReduced ν (y ^ 2)) (Icc 0 x) :=
        ((contDiff_besselJOrderReduced ν).continuous.comp (continuous_pow 2)).continuousOn
      obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hx.1.le hcont ⟨hle, h0.le⟩
      have hfc' : besselJOrderReduced ν (c ^ 2) = 0 := hfc
      have hc_pos : 0 < c := lt_of_le_of_ne hc.1 fun h ↦ by rw [← h] at hfc'; exact h0.ne' hfc'
      have hJc : besselJ ν c = 0 := by
        rw [besselJ_eq_rpow_mul_besselJOrderReduced, hfc', mul_zero]
      have hz_le : z₁ ≤ c := by
        dsimp only [z₁]; rw [besselJOrderZero_succ, besselJOrderZero_zero]
        exact csInf_le ⟨0, fun _ hy ↦ hy.1.le⟩ ⟨hc_pos, hJc⟩
      linarith [hc.2, hx.2]
    exact div_nonpos_of_nonneg_of_nonpos hx_pos_J.le (sub_nonpos.mpr hx.2.le)
  exact lt_of_le_of_ne hd_le hd_ne

private lemma dirPrufer_polar_eq {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : ν < x) :
    dirPruferA ν x = √(dirPruferA ν x ^ 2 + dirPruferB ν x ^ 2) * cos (dirPruferTheta ν x) ∧
    dirPruferB ν x = √(dirPruferA ν x ^ 2 + dirPruferB ν x ^ 2) * sin (dirPruferTheta ν x) := by
  let u : ℝ → ℝ := fun t ↦ dirPruferA ν t / √(dirPruferA ν t ^ 2 + dirPruferB ν t ^ 2)
  let v : ℝ → ℝ := fun t ↦ dirPruferB ν t / √(dirPruferA ν t ^ 2 + dirPruferB ν t ^ 2)
  let F : ℝ → ℝ := fun t ↦ (u t - cos (dirPruferTheta ν t)) ^ 2 +
    (v t - sin (dirPruferTheta ν t)) ^ 2
  have hF_deriv : ∀ t ∈ Ioi ν, HasDerivAt F 0 t := fun t (ht : ν < t) ↦ by
    obtain ⟨hdA, hdB⟩ := hasDerivAt_dirPruferA_dirPruferB hν ht
    have hw := dirPrufer_wronskian_eq hν ht
    set A := dirPruferA ν t; set B := dirPruferB ν t
    set dA := dirPruferDerivA ν t; set dB := dirPruferDerivB ν t
    set N : ℝ := A ^ 2 + B ^ 2
    have hN_pos : 0 < N := dirPrufer_norm_sq_pos hν ht
    set r : ℝ := √N
    have hr_pos : 0 < r := sqrt_pos.mpr hN_pos
    have hr_sq : r ^ 2 = A ^ 2 + B ^ 2 := sq_sqrt hN_pos.le
    have hN_d := ((hdA.pow 2).fun_add (hdB.pow 2)).congr_deriv
      (show ↑2 * A ^ (2 - 1) * dA + ↑2 * B ^ (2 - 1) * dB = 2 * A * dA + 2 * B * dB by ring)
    have hr_d : HasDerivAt (fun y : ℝ ↦ √(dirPruferA ν y ^ 2 + dirPruferB ν y ^ 2))
        ((A * dA + B * dB) / r) t :=
      ((hasDerivAt_sqrt hN_pos.ne').comp t hN_d).congr_deriv (by field_simp [hr_pos.ne']; ring)
    have hu_d : HasDerivAt u ((-B * (A * dB - dA * B)) / (r * N)) t := by
      refine (hdA.fun_div hr_d hr_pos.ne').congr_deriv ?_
      change (dA * r - A * ((A * dA + B * dB) / r)) / r ^ 2 = (-B * (A * dB - dA * B)) / (r * N)
      field_simp [hr_pos.ne', hN_pos.ne']; dsimp only [N]; rw [hr_sq]; ring
    have hv_d : HasDerivAt v ((A * (A * dB - dA * B)) / (r * N)) t := by
      refine (hdB.fun_div hr_d hr_pos.ne').congr_deriv ?_
      change (dB * r - B * ((A * dA + B * dB) / r)) / r ^ 2 = (A * (A * dB - dA * B)) / (r * N)
      field_simp [hr_pos.ne', hN_pos.ne']; dsimp only [N]; rw [hr_sq]; ring
    have hth_d := hasDerivAt_dirPruferTheta hν ht
    refine (((hu_d.fun_sub hth_d.cos).pow 2).fun_add
      ((hv_d.fun_sub hth_d.sin).pow 2)).congr_deriv ?_
    change ↑2 * (A / r - cos (dirPruferTheta ν t)) ^ (2 - 1) *
        ((-B * (A * dB - dA * B)) / (r * N) - -sin (dirPruferTheta ν t) * dirPruferOmega ν t) +
      ↑2 * (B / r - sin (dirPruferTheta ν t)) ^ (2 - 1) *
        ((A * (A * dB - dA * B)) / (r * N) - cos (dirPruferTheta ν t) * dirPruferOmega ν t) = 0
    rw [(div_eq_iff hN_pos.ne').mp hw]; field_simp [hr_pos.ne', hN_pos.ne']; ring
  have hz1 : ν < besselJOrderZero ν 1 := lt_besselJOrderZero hν le_rfl
  have hcont : ContinuousOn F (Ioi ν) := fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt
  have hmono : MonotoneOn F (Ioi ν) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _) hcont
      (fun t ht ↦ (hF_deriv t (interior_subset ht)).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
  have hanti : AntitoneOn F (Ioi ν) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) hcont
      (fun t ht ↦ (hF_deriv t (interior_subset ht)).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
  have hFx_eq : F x = F (besselJOrderZero ν 1) := by
    rcases le_total x (besselJOrderZero ν 1) with hle | hle
    · exact le_antisymm (hmono hx hz1 hle) (hanti hx hz1 hle)
    · exact le_antisymm (hanti hz1 hx hle) (hmono hz1 hx hle)
  have hFz1 : F (besselJOrderZero ν 1) = 0 := by
    set z₁ := besselJOrderZero ν 1
    have hz₁_pos : 0 < z₁ := hν.trans_lt hz1
    have hJ0 : besselJ ν z₁ = 0 := besselJ_besselJOrderZero (by linarith) le_rfl
    have hd_neg : deriv (besselJ ν) z₁ < 0 := deriv_besselJ_neg_at_first_zero (by linarith)
    have hAz1 : 0 < dirPruferA ν z₁ := by
      dsimp only [dirPruferA]; rw [hJ0, mul_zero, sub_zero]; nlinarith
    dsimp only [F, u, v]
    rw [dirPruferTheta_besselJOrderZero_one, cos_zero, sin_zero,
      show dirPruferB ν z₁ = 0 by simp [dirPruferB, hJ0],
      zero_pow two_ne_zero, add_zero, zero_div, sub_zero, sqrt_sq hAz1.le, div_self hAz1.ne',
      sub_self]
    norm_num
  have hFx : F x = 0 := hFx_eq.trans hFz1
  have hu_eq : u x = cos (dirPruferTheta ν x) := by
    nlinarith [sq_nonneg (u x - cos (dirPruferTheta ν x)),
      sq_nonneg (v x - sin (dirPruferTheta ν x))]
  have hv_eq : v x = sin (dirPruferTheta ν x) := by
    nlinarith [sq_nonneg (u x - cos (dirPruferTheta ν x)),
      sq_nonneg (v x - sin (dirPruferTheta ν x))]
  have hr_ne : √(dirPruferA ν x ^ 2 + dirPruferB ν x ^ 2) ≠ 0 :=
    (sqrt_pos.mpr (dirPrufer_norm_sq_pos hν hx)).ne'
  dsimp only [u, v] at hu_eq hv_eq
  exact ⟨((div_eq_iff hr_ne).mp hu_eq).trans (mul_comm _ _),
    ((div_eq_iff hr_ne).mp hv_eq).trans (mul_comm _ _)⟩

private lemma dirPrufer_zero_iff {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : ν < x) :
    besselJ ν x = 0 ↔ sin (dirPruferTheta ν x) = 0 := by
  have hp : 0 < √(x ^ 2 - ν ^ 2) := sqrt_pos.mpr (by nlinarith)
  have hr : 0 < √(dirPruferA ν x ^ 2 + dirPruferB ν x ^ 2) :=
    sqrt_pos.mpr (dirPrufer_norm_sq_pos hν hx)
  have hv := (dirPrufer_polar_eq hν hx).2
  change -√(x ^ 2 - ν ^ 2) * besselJ ν x =
    √(dirPruferA ν x ^ 2 + dirPruferB ν x ^ 2) * sin (dirPruferTheta ν x) at hv
  exact ⟨fun hJ ↦ (mul_eq_zero.mp (by rw [← hv, hJ, mul_zero])).resolve_left hr.ne',
    fun hs ↦ (mul_eq_zero.mp (by rwa [hs, mul_zero] at hv)).resolve_left (neg_ne_zero.mpr hp.ne')⟩

private lemma dirPruferOmega_pos {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : ν < x) :
    0 < dirPruferOmega ν x := by
  have hx0 : 0 < x := hν.trans_lt hx
  have hs_pos : 0 < x ^ 2 - ν ^ 2 := by nlinarith
  have hR : 0 ≤ dirPruferR ν x := by dsimp only [dirPruferR]; positivity
  have hN : 0 < dirPruferA ν x ^ 2 + dirPruferB ν x ^ 2 := dirPrufer_norm_sq_pos hν hx
  dsimp only [dirPruferOmega]
  exact mul_pos (div_pos (sqrt_pos.mpr hs_pos) hx0) (by positivity)

/-- Strict monotonicity of `Real.dirPruferTheta ν` on `(ν, ∞)` for every `ν ≥ 0`. -/
theorem strictMonoOn_dirPruferTheta {ν : ℝ} (hν : 0 ≤ ν) :
    StrictMonoOn (dirPruferTheta ν) (Ioi ν) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi ν)
    (fun x hx ↦ (hasDerivAt_dirPruferTheta hν hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_dirPruferTheta hν hx).deriv]
  exact dirPruferOmega_pos hν hx

/-- Exact Prüfer phase evaluation `dirPruferTheta ν (besselJOrderZero ν k) = (k - 1) * π`
at every positive root `j_{ν, k}` (`ν ≥ 0`, `k ≥ 1`). -/
theorem dirPruferTheta_besselJOrderZero {ν : ℝ} (hν : 0 ≤ ν) {k : ℕ} (hk : 1 ≤ k) :
    dirPruferTheta ν (besselJOrderZero ν k) = ((k - 1 : ℕ) : ℝ) * π := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  rw [add_comm 1 m, add_tsub_cancel_right]
  induction m with
  | zero =>
    rw [Nat.zero_add, dirPruferTheta_besselJOrderZero_one, Nat.cast_zero, zero_mul]
  | succ m ih =>
    set a := besselJOrderZero ν (m + 1)
    set b := besselJOrderZero ν (m + 2)
    have ha_gt : ν < a := lt_besselJOrderZero hν (by omega)
    have hab : a < b := strictMono_besselJOrderZero (by linarith) (Nat.lt_succ_self (m + 1))
    have hb_gt : ν < b := ha_gt.trans hab
    have hlt_pi : ∀ x ∈ Ioo a b, dirPruferTheta ν x < ((m + 1 : ℕ) : ℝ) * π := fun x hx ↦ by
      by_contra! hge
      have hcont : ContinuousOn (dirPruferTheta ν) (Icc a x) := fun y hy ↦
        (hasDerivAt_dirPruferTheta hν (ha_gt.trans_le hy.1)).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hx.1.le hcont
        ⟨by rw [ih]; push_cast; linarith [pi_pos], hge⟩
      have hc_gt : a < c := lt_of_le_of_ne hc.1 fun h ↦ by
        rw [← h, ih] at hce; push_cast at hce; linarith [pi_pos]
      have hJc : besselJ ν c = 0 :=
        (dirPrufer_zero_iff hν (ha_gt.trans hc_gt)).mpr (by rw [hce, sin_nat_mul_pi])
      have hb_le : b ≤ c := by
        dsimp only [b]; rw [besselJOrderZero_succ]
        exact csInf_le ⟨a, fun _ hy ↦ hy.1.le⟩ ⟨hc_gt, hJc⟩
      linarith [hc.2, hx.2]
    have hb_gt_m : (m : ℝ) * π < dirPruferTheta ν b :=
      ih ▸ strictMonoOn_dirPruferTheta hν ha_gt hb_gt hab
    have hb_le_m1 : dirPruferTheta ν b ≤ ((m + 1 : ℕ) : ℝ) * π := by
      have htend_b : Tendsto (dirPruferTheta ν) (𝓝[<] b) (𝓝 (dirPruferTheta ν b)) :=
        (hasDerivAt_dirPruferTheta hν hb_gt).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto htend_b ?_
      filter_upwards [Ioo_mem_nhdsLT hab] with x hx using (hlt_pi x hx).le
    have hsin_b : sin (dirPruferTheta ν b) = 0 :=
      (dirPrufer_zero_iff hν hb_gt).mp (besselJ_besselJOrderZero (by linarith) (by omega))
    obtain ⟨n, hn⟩ := sin_eq_zero_iff.mp hsin_b
    have hn_gt : (m : ℤ) < n := by
      by_contra! hle
      exact hb_gt_m.not_ge (hn ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hle) pi_pos.le)
    have hn_le : n ≤ (m : ℤ) + 1 := by
      by_contra! hgt
      have h2 : ((m + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
        have hgt' : (m : ℤ) + 2 ≤ n := by omega
        exact_mod_cast hgt'
      have hge := mul_le_mul_of_nonneg_right h2 pi_pos.le
      rw [hn] at hge
      push_cast at hge hb_le_m1
      linarith [pi_pos]
    have hn_eq : n = (m : ℤ) + 1 := by omega
    rw [← hn, hn_eq]; push_cast; ring

/-- Strict monotonicity of the Dirichlet phase defect
`x ↦ Real.dirPruferTheta ν x - Real.realBesselPhase ν x` on `(ν, ∞)` for every `ν ≥ 0`. -/
theorem strictMonoOn_dirPruferTheta_sub_realBesselPhase {ν : ℝ} (hν : 0 ≤ ν) :
    StrictMonoOn (fun x : ℝ ↦ dirPruferTheta ν x - realBesselPhase ν x) (Ioi ν) := by
  have hderiv : ∀ x ∈ Ioi ν,
      HasDerivAt (fun y : ℝ ↦ dirPruferTheta ν y - realBesselPhase ν y)
        (√(x ^ 2 - ν ^ 2) / x * dirPruferR ν x *
          (dirPruferB ν x ^ 2 / (dirPruferA ν x ^ 2 + dirPruferB ν x ^ 2))) x :=
    fun x (hx : ν < x) ↦
      ((hasDerivAt_dirPruferTheta hν hx).fun_sub (hasDerivAt_realBesselPhase hν hx)).congr_deriv
        (by dsimp only [dirPruferOmega]; ring)
  have hmono : MonotoneOn (fun x : ℝ ↦ dirPruferTheta ν x - realBesselPhase ν x) (Ioi ν) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi ν)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt) fun x hx ↦ by
        have hxn : ν < x := interior_subset hx
        have hx0 : 0 < x := hν.trans_lt hxn
        have hs_pos : 0 < x ^ 2 - ν ^ 2 := by nlinarith
        have hR : 0 ≤ dirPruferR ν x := by dsimp only [dirPruferR]; positivity
        have hN : 0 < dirPruferA ν x ^ 2 + dirPruferB ν x ^ 2 := dirPrufer_norm_sq_pos hν hxn
        positivity
  intro x hx y hy hxy
  refine lt_of_le_of_ne (hmono hx hy hxy.le) fun heq ↦ ?_
  dsimp only at heq
  have hc_mid : (x + y) / 2 ∈ Ioo x y := ⟨by linarith, by linarith⟩
  have hconst : ∀ t ∈ Icc x y,
      dirPruferTheta ν t - realBesselPhase ν t = dirPruferTheta ν x - realBesselPhase ν x :=
    fun t ht ↦ le_antisymm ((hmono (hx.trans_le ht.1) hy ht.2).trans_eq heq.symm)
      (hmono hx (hx.trans_le ht.1) ht.1)
  have hJ_zero : ∀ t ∈ Ioo x y, besselJ ν t = 0 := fun t ht ↦ by
    have htn : ν < t := hx.trans ht.1
    have ht0 : 0 < t := hν.trans_lt htn
    have hs_pos : 0 < t ^ 2 - ν ^ 2 := by nlinarith
    have hR_pos : 0 < dirPruferR ν t := by dsimp only [dirPruferR]; positivity
    have hN_pos : 0 < dirPruferA ν t ^ 2 + dirPruferB ν t ^ 2 := dirPrufer_norm_sq_pos hν htn
    have hev : (fun z : ℝ ↦ dirPruferTheta ν z - realBesselPhase ν z) =ᶠ[𝓝 t]
        fun _ ↦ dirPruferTheta ν x - realBesselPhase ν x := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with z hz using hconst z (Ioo_subset_Icc_self hz)
    have hd1 := (hderiv t htn).deriv
    rw [((hasDerivAt_const t _).congr_of_eventuallyEq hev).deriv] at hd1
    have hB0 : dirPruferB ν t = 0 := sq_eq_zero_iff.mp
      ((div_eq_zero_iff.mp ((mul_eq_zero.mp hd1.symm).resolve_left (by positivity))).resolve_right
        hN_pos.ne')
    exact (mul_eq_zero.mp hB0).resolve_left (neg_ne_zero.mpr (sqrt_pos.mpr hs_pos).ne')
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (eventually_besselJOrderReduced_sq_ne_zero (by linarith : -1 < ν) ((x + y) / 2)))
  set t₁ := min ((x + y) / 2 + ε / 2) ((x + y + 2 * y) / 4)
  have ht₁_gt : (x + y) / 2 < t₁ := lt_min (by linarith) (by linarith [hc_mid.2])
  have ht₁_mem : t₁ ∈ Ioo x y :=
    ⟨hc_mid.1.trans ht₁_gt, (min_le_right _ _).trans_lt (by linarith [hc_mid.2])⟩
  have ht₁_dist : dist t₁ ((x + y) / 2) < ε := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
    linarith [min_le_left ((x + y) / 2 + ε / 2) ((x + y + 2 * y) / 4)]
  have hJt₁ := hJ_zero t₁ ht₁_mem
  rw [besselJ_eq_rpow_mul_besselJOrderReduced] at hJt₁
  exact hball ht₁_dist ht₁_gt.ne'
    ((mul_eq_zero.mp hJt₁).resolve_left
      (rpow_pos_of_pos (half_pos (hν.trans_lt (hx.trans ht₁_mem.1))) ν).ne')

private lemma tendsto_mul_bdd_zero_dir {f g : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    {M : ℝ} (hg : ∀ᶠ x in atTop, |g x| ≤ M) :
    Tendsto (fun x : ℝ ↦ f x * g x) atTop (𝓝 0) := by
  have hfn : Tendsto (fun x : ℝ ↦ |f x|) atTop (𝓝 0) := by
    have h := (continuous_abs.tendsto (0 : ℝ)).comp hf; rw [abs_zero] at h
    exact h.congr fun _ ↦ rfl
  refine squeeze_zero_norm' (a := fun x : ℝ ↦ |f x| * max M 0) ?_
    (by simpa using hfn.mul_const (max M 0))
  filter_upwards [hg] with x hx
  rw [norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hx.trans (le_max_left M 0)) (abs_nonneg _)

private lemma tendsto_dirPruferA_dirPruferB_div_sqrt {ν : ℝ} (hν : 0 ≤ ν) :
    Tendsto (fun x : ℝ ↦ dirPruferA ν x / √x -
        √(2 / π) * cos (realBesselPhase ν x - 3 * π / 4)) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ dirPruferB ν x / √x -
        √(2 / π) * sin (realBesselPhase ν x - 3 * π / 4)) atTop (𝓝 0) := by
  have hJ_lim := tendsto_sqrt_mul_besselJ_sub_hankel_real (by linarith : -1 / 2 < ν)
  have hdJ_lim := tendsto_sqrt_mul_deriv_besselJ_add_hankel_real (by linarith : -1 / 2 < ν)
  have hph_abs : Tendsto (fun x : ℝ ↦ |realBesselPhase ν x - (x - ν * π / 2)|) atTop (𝓝 0) := by
    have h := (continuous_abs.tendsto (0 : ℝ)).comp (tendsto_realBesselPhase_sub_linear hν)
    rw [abs_zero] at h; exact h.congr fun _ ↦ rfl
  have hpx : Tendsto (fun x : ℝ ↦ √(x ^ 2 - ν ^ 2) / x) atTop (𝓝 1) := by
    have hev : (fun x : ℝ ↦ √(x ^ 2 - ν ^ 2) / x) =ᶠ[atTop]
        fun x : ℝ ↦ √(1 - ν ^ 2 / x ^ 2) := by
      filter_upwards [eventually_gt_atTop ν] with x hx
      have hx0 : 0 < x := hν.trans_lt hx
      rw [show 1 - ν ^ 2 / x ^ 2 = (x ^ 2 - ν ^ 2) / x ^ 2 by field_simp [hx0.ne'],
        sqrt_div (by nlinarith), sqrt_sq hx0.le]
    rw [tendsto_congr' hev]
    have h1 : Tendsto (fun x : ℝ ↦ (1 : ℝ) - ν ^ 2 / x ^ 2) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
    have hs := (continuous_sqrt.tendsto 1).comp h1; rw [sqrt_one] at hs
    exact hs.congr fun _ ↦ rfl
  have hcoefA : Tendsto (fun x : ℝ ↦ x / (2 * (x ^ 2 - ν ^ 2))) atTop (𝓝 0) := by
    have hev : (fun x : ℝ ↦ x / (2 * (x ^ 2 - ν ^ 2))) =ᶠ[atTop]
        fun x : ℝ ↦ (1 / (2 * (1 - ν ^ 2 / x ^ 2))) * x⁻¹ := by
      filter_upwards [eventually_gt_atTop ν] with x hx
      have hx0 : 0 < x := hν.trans_lt hx
      have hs0 : x ^ 2 - ν ^ 2 ≠ 0 := (sub_pos.mpr (by nlinarith)).ne'
      have h1 : 1 - ν ^ 2 / x ^ 2 ≠ 0 := by
        rw [show 1 - ν ^ 2 / x ^ 2 = (x ^ 2 - ν ^ 2) / x ^ 2 by field_simp [hx0.ne']]
        exact div_ne_zero hs0 (pow_ne_zero 2 hx0.ne')
      field_simp [hx0.ne', hs0, h1]
    rw [tendsto_congr' hev]
    have hq : Tendsto (fun x : ℝ ↦ ν ^ 2 / x ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    have hrat : Tendsto (fun x : ℝ ↦ 1 / (2 * (1 - ν ^ 2 / x ^ 2))) atTop (𝓝 (1 / 2)) := by
      have hden_t : Tendsto (fun x : ℝ ↦ 2 * (1 - ν ^ 2 / x ^ 2)) atTop (𝓝 2) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hq)
      exact (tendsto_const_nhds (x := (1 : ℝ))).div hden_t two_ne_zero
    simpa using hrat.mul tendsto_inv_atTop_zero
  have hcos_shift : Tendsto (fun x : ℝ ↦
      cos (hankelPhase ν x) - cos (realBesselPhase ν x - π / 4)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x : ℝ ↦ |realBesselPhase ν x - (x - ν * π / 2)|) ?_ hph_abs
    filter_upwards with x; rw [norm_eq_abs, hankelPhase_def]
    have hlip := Real.abs_cos_sub_cos_le (x - ν * π / 2 - π / 4) (realBesselPhase ν x - π / 4)
    rwa [show |(x - ν * π / 2 - π / 4) - (realBesselPhase ν x - π / 4)| =
      |realBesselPhase ν x - (x - ν * π / 2)| by rw [← abs_neg]; congr 1; ring] at hlip
  have hsin_shift : Tendsto (fun x : ℝ ↦
      sin (hankelPhase ν x) - sin (realBesselPhase ν x - π / 4)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x : ℝ ↦ |realBesselPhase ν x - (x - ν * π / 2)|) ?_ hph_abs
    filter_upwards with x; rw [norm_eq_abs, hankelPhase_def]
    have hlip := Real.abs_sin_sub_sin_le (x - ν * π / 2 - π / 4) (realBesselPhase ν x - π / 4)
    rwa [show |(x - ν * π / 2 - π / 4) - (realBesselPhase ν x - π / 4)| =
      |realBesselPhase ν x - (x - ν * π / 2)| by rw [← abs_neg]; congr 1; ring] at hlip
  have hJ_bdd : ∀ᶠ x in atTop, |√x * besselJ ν x| ≤ √(2 / π) + 1 := by
    filter_upwards [hJ_lim.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with x hx
    rw [Real.dist_eq, sub_zero] at hx
    have hc1 : |√(2 / π) * cos (hankelPhase ν x)| ≤ √(2 / π) := by
      rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
      exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_cos_le_one _)
    have h := abs_lt.mp hx; have hc := abs_le.mp hc1; rw [abs_le]; constructor <;> linarith
  constructor
  · have ht1 : Tendsto (fun x : ℝ ↦ -(√x * deriv (besselJ ν) x +
        √(2 / π) * sin (hankelPhase ν x))) atTop (𝓝 0) := by simpa using hdJ_lim.neg
    have ht2 : Tendsto (fun x : ℝ ↦ √(2 / π) *
        (sin (hankelPhase ν x) - sin (realBesselPhase ν x - π / 4))) atTop (𝓝 0) := by
      simpa using hsin_shift.const_mul (√(2 / π))
    have ht3 := tendsto_mul_bdd_zero_dir hcoefA hJ_bdd
    refine (by simpa using (ht1.add ht2).sub ht3 : Tendsto (fun x : ℝ ↦
      -(√x * deriv (besselJ ν) x + √(2 / π) * sin (hankelPhase ν x)) +
        √(2 / π) * (sin (hankelPhase ν x) - sin (realBesselPhase ν x - π / 4)) -
        (x / (2 * (x ^ 2 - ν ^ 2))) * (√x * besselJ ν x)) atTop (𝓝 0)).congr' ?_
    filter_upwards [eventually_gt_atTop ν] with x hx
    have hx0 : 0 < x := hν.trans_lt hx
    have hs0 : √x ≠ 0 := (sqrt_pos.mpr hx0).ne'
    have hp2 : x ^ 2 - ν ^ 2 ≠ 0 := (sub_pos.mpr (by nlinarith)).ne'
    have htrig : cos (realBesselPhase ν x - 3 * π / 4) = sin (realBesselPhase ν x - π / 4) := by
      rw [show realBesselPhase ν x - 3 * π / 4 = (realBesselPhase ν x - π / 4) - π / 2 by ring,
        cos_sub_pi_div_two]
    dsimp only [dirPruferA]; rw [htrig]
    have hmul : √x * (2 * (x ^ 2 - ν ^ 2)) *
        (-(√x * deriv (besselJ ν) x + √(2 / π) * sin (hankelPhase ν x)) +
          √(2 / π) * (sin (hankelPhase ν x) - sin (realBesselPhase ν x - π / 4)) -
          (x / (2 * (x ^ 2 - ν ^ 2))) * (√x * besselJ ν x)) =
        √x * (2 * (x ^ 2 - ν ^ 2)) *
          ((-x * deriv (besselJ ν) x - x ^ 2 / (2 * (x ^ 2 - ν ^ 2)) * besselJ ν x) /
            √x - √(2 / π) * sin (realBesselPhase ν x - π / 4)) := by
      field_simp [hx0.ne', hs0, hp2]
      linear_combination
        (-2 * (x ^ 2 - ν ^ 2) * deriv (besselJ ν) x - x * besselJ ν x) * sq_sqrt hx0.le
    exact mul_left_cancel₀ (mul_ne_zero hs0 (mul_ne_zero two_ne_zero hp2)) hmul
  · have ht1 := tendsto_mul_bdd_zero_dir
      (by simpa using hpx.sub_const 1 :
        Tendsto (fun x : ℝ ↦ √(x ^ 2 - ν ^ 2) / x - 1) atTop (𝓝 0)) hJ_bdd
    have ht2 : Tendsto (fun x : ℝ ↦ √(2 / π) *
        (cos (hankelPhase ν x) - cos (realBesselPhase ν x - π / 4))) atTop (𝓝 0) := by
      simpa using hcos_shift.const_mul (√(2 / π))
    refine (by simpa using ((ht1.add hJ_lim).add ht2).neg : Tendsto (fun x : ℝ ↦
      -((√(x ^ 2 - ν ^ 2) / x - 1) * (√x * besselJ ν x) +
        (√x * besselJ ν x - √(2 / π) * cos (hankelPhase ν x)) +
        √(2 / π) * (cos (hankelPhase ν x) - cos (realBesselPhase ν x - π / 4))))
      atTop (𝓝 0)).congr' ?_
    filter_upwards [eventually_gt_atTop ν] with x hx
    have hx0 : 0 < x := hν.trans_lt hx
    have hs0 : √x ≠ 0 := (sqrt_pos.mpr hx0).ne'
    have htrig : sin (realBesselPhase ν x - 3 * π / 4) = -cos (realBesselPhase ν x - π / 4) := by
      rw [show realBesselPhase ν x - 3 * π / 4 = (realBesselPhase ν x - π / 4) - π / 2 by ring,
        sin_sub_pi_div_two]
    dsimp only [dirPruferB]; rw [htrig]
    have hmul : (x * √x) *
        (-((√(x ^ 2 - ν ^ 2) / x - 1) * (√x * besselJ ν x) +
          (√x * besselJ ν x - √(2 / π) * cos (hankelPhase ν x)) +
          √(2 / π) * (cos (hankelPhase ν x) - cos (realBesselPhase ν x - π / 4)))) =
        (x * √x) * (-√(x ^ 2 - ν ^ 2) * besselJ ν x / √x -
          √(2 / π) * -cos (realBesselPhase ν x - π / 4)) := by
      field_simp [hx0.ne', hs0]
      linear_combination -(√(x ^ 2 - ν ^ 2) * besselJ ν x) * sq_sqrt hx0.le
    exact mul_left_cancel₀ (mul_ne_zero hx0.ne' hs0) hmul

private lemma tendsto_cos_sin_dirPruferTheta_sub_realBesselPhase {ν : ℝ} (hν : 0 ≤ ν) :
    Tendsto (fun x : ℝ ↦ cos (dirPruferTheta ν x - realBesselPhase ν x)) atTop
        (𝓝 (cos (-3 * π / 4))) ∧
      Tendsto (fun x : ℝ ↦ sin (dirPruferTheta ν x - realBesselPhase ν x)) atTop
        (𝓝 (sin (-3 * π / 4))) := by
  obtain ⟨hA_scale, hB_scale⟩ := tendsto_dirPruferA_dirPruferB_div_sqrt hν
  let cA : ℝ → ℝ := fun x ↦ √(2 / π) * cos (realBesselPhase ν x - 3 * π / 4)
  let cB : ℝ → ℝ := fun x ↦ √(2 / π) * sin (realBesselPhase ν x - 3 * π / 4)
  let eA : ℝ → ℝ := fun x ↦ dirPruferA ν x / √x - cA x
  let eB : ℝ → ℝ := fun x ↦ dirPruferB ν x / √x - cB x
  have hr_scale : Tendsto (fun x : ℝ ↦ √(dirPruferA ν x ^ 2 + dirPruferB ν x ^ 2) / √x)
      atTop (𝓝 (√(2 / π))) := by
    have hpA := tendsto_mul_bdd_zero_dir (g := fun x ↦ 2 * cA x) (M := 2 * √(2 / π)) hA_scale
      (Eventually.of_forall fun x ↦ by
        dsimp only [cA]
        rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg (sqrt_nonneg _), ← mul_assoc]
        exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _))
    have hpB := tendsto_mul_bdd_zero_dir (g := fun x ↦ 2 * cB x) (M := 2 * √(2 / π)) hB_scale
      (Eventually.of_forall fun x ↦ by
        dsimp only [cB]
        rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg (sqrt_nonneg _), ← mul_assoc]
        exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _))
    have hsq : Tendsto (fun x : ℝ ↦ (dirPruferA ν x / √x) ^ 2 + (dirPruferB ν x / √x) ^ 2)
        atTop (𝓝 (2 / π)) := by
      have hz : Tendsto (fun x ↦ eA x ^ 2 + eA x * (2 * cA x) + eB x ^ 2 + eB x * (2 * cB x))
          atTop (𝓝 0) := by
        have h := (((hA_scale.pow 2).add hpA).add (hB_scale.pow 2)).add hpB
        simpa only [eA, eB, cA, cB, add_zero, zero_pow two_ne_zero] using h
      have hrem : Tendsto (fun x ↦ 2 / π +
          (eA x ^ 2 + eA x * (2 * cA x) + eB x ^ 2 + eB x * (2 * cB x))) atTop (𝓝 (2 / π)) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := (2 / π : ℝ))).add hz
      refine hrem.congr' ?_; filter_upwards with x
      have hsc : cA x ^ 2 + cB x ^ 2 = 2 / π := by
        dsimp only [cA, cB]
        rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, sq_sqrt (by positivity)]
      dsimp only [eA, eB]; linear_combination -hsc
    refine ((continuous_sqrt.tendsto (2 / π)).comp hsq).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Function.comp_apply]
    rw [div_pow, div_pow, ← add_div, sqrt_div (by positivity), sqrt_sq (sqrt_pos.mpr hx).le]
  have hc2pi : √(2 / π) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  have hr_sub : Tendsto (fun x : ℝ ↦
      √(2 / π) - √(dirPruferA ν x ^ 2 + dirPruferB ν x ^ 2) / √x) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := √(2 / π))).sub hr_scale
  let dC : ℝ → ℝ := fun x ↦ cos (dirPruferTheta ν x) - cos (realBesselPhase ν x - 3 * π / 4)
  let dS : ℝ → ℝ := fun x ↦ sin (dirPruferTheta ν x) - sin (realBesselPhase ν x - 3 * π / 4)
  have hcos_diff : Tendsto dC atTop (𝓝 0) := by
    have hp := tendsto_mul_bdd_zero_dir
      (g := fun x : ℝ ↦ cos (realBesselPhase ν x - 3 * π / 4)) (M := 1) hr_sub
      (Eventually.of_forall fun _ ↦ abs_cos_le_one _)
    have hdiv := (hA_scale.add hp).div hr_scale hc2pi; rw [add_zero, zero_div] at hdiv
    refine hdiv.congr' ?_; filter_upwards [eventually_gt_atTop ν] with x hx
    have hs0 : √x ≠ 0 := (sqrt_pos.mpr (hν.trans_lt hx)).ne'
    have hr0 : √(dirPruferA ν x ^ 2 + dirPruferB ν x ^ 2) ≠ 0 :=
      (sqrt_pos.mpr (dirPrufer_norm_sq_pos hν hx)).ne'
    dsimp only [Pi.div_apply, dC]; field_simp [hs0, hr0]
    linear_combination (dirPrufer_polar_eq hν hx).1
  have hsin_diff : Tendsto dS atTop (𝓝 0) := by
    have hp := tendsto_mul_bdd_zero_dir
      (g := fun x : ℝ ↦ sin (realBesselPhase ν x - 3 * π / 4)) (M := 1) hr_sub
      (Eventually.of_forall fun _ ↦ abs_sin_le_one _)
    have hdiv := (hB_scale.add hp).div hr_scale hc2pi; rw [add_zero, zero_div] at hdiv
    refine hdiv.congr' ?_; filter_upwards [eventually_gt_atTop ν] with x hx
    have hs0 : √x ≠ 0 := (sqrt_pos.mpr (hν.trans_lt hx)).ne'
    have hr0 : √(dirPruferA ν x ^ 2 + dirPruferB ν x ^ 2) ≠ 0 :=
      (sqrt_pos.mpr (dirPrufer_norm_sq_pos hν hx)).ne'
    dsimp only [Pi.div_apply, dS]; field_simp [hs0, hr0]
    linear_combination (dirPrufer_polar_eq hν hx).2
  constructor
  · have hp1 := tendsto_mul_bdd_zero_dir (g := fun x : ℝ ↦ cos (realBesselPhase ν x)) (M := 1)
      hcos_diff (Eventually.of_forall fun _ ↦ abs_cos_le_one _)
    have hp2 := tendsto_mul_bdd_zero_dir (g := fun x : ℝ ↦ sin (realBesselPhase ν x)) (M := 1)
      hsin_diff (Eventually.of_forall fun _ ↦ abs_sin_le_one _)
    have ht : Tendsto (fun x : ℝ ↦ cos (-3 * π / 4) +
        dC x * cos (realBesselPhase ν x) + dS x * sin (realBesselPhase ν x))
        atTop (𝓝 (cos (-3 * π / 4))) := by
      simpa using ((tendsto_const_nhds (x := cos (-3 * π / 4))).add hp1).add hp2
    refine ht.congr' ?_; filter_upwards with x; dsimp only [dC, dS]
    have h1 := cos_sub (dirPruferTheta ν x) (realBesselPhase ν x)
    have h2 : cos (-3 * π / 4) = cos (realBesselPhase ν x - 3 * π / 4) *
        cos (realBesselPhase ν x) + sin (realBesselPhase ν x - 3 * π / 4) *
        sin (realBesselPhase ν x) := by rw [← cos_sub]; congr 1; ring
    linear_combination -h1 + h2
  · have hp1 := tendsto_mul_bdd_zero_dir (g := fun x : ℝ ↦ cos (realBesselPhase ν x)) (M := 1)
      hsin_diff (Eventually.of_forall fun _ ↦ abs_cos_le_one _)
    have hp2 := tendsto_mul_bdd_zero_dir (g := fun x : ℝ ↦ sin (realBesselPhase ν x)) (M := 1)
      hcos_diff (Eventually.of_forall fun _ ↦ abs_sin_le_one _)
    have ht : Tendsto (fun x : ℝ ↦ sin (-3 * π / 4) +
        dS x * cos (realBesselPhase ν x) - dC x * sin (realBesselPhase ν x))
        atTop (𝓝 (sin (-3 * π / 4))) := by
      simpa using ((tendsto_const_nhds (x := sin (-3 * π / 4))).add hp1).sub hp2
    refine ht.congr' ?_; filter_upwards with x; dsimp only [dC, dS]
    have h1 := sin_sub (dirPruferTheta ν x) (realBesselPhase ν x)
    have h2 : sin (-3 * π / 4) = sin (realBesselPhase ν x - 3 * π / 4) *
        cos (realBesselPhase ν x) - cos (realBesselPhase ν x - 3 * π / 4) *
        sin (realBesselPhase ν x) := by rw [← sin_sub]; congr 1; ring
    linear_combination -h1 + h2

private lemma dirPruferTheta_sub_realBesselPhase_le {ν : ℝ} (hν : 0 ≤ ν) :
    ∀ x ≥ besselJOrderZero ν 1, dirPruferTheta ν x - realBesselPhase ν x ≤ 2 / 3 := by
  let f : ℝ → ℝ := fun x ↦ dirPruferTheta ν x - realBesselPhase ν x
  set z₁ := besselJOrderZero ν 1
  have hz₁_gt : ν < z₁ := lt_besselJOrderZero hν le_rfl
  let Q : ℝ → ℝ := fun x ↦
    1 / (4 * √(x ^ 2 - ν ^ 2)) + 5 * ν ^ 2 / (12 * √(x ^ 2 - ν ^ 2) ^ 3)
  have hQ_deriv : ∀ x > ν,
      HasDerivAt Q (-(√(x ^ 2 - ν ^ 2) / x * dirPruferR ν x)) x := fun x hx ↦ by
    have hx0 : 0 < x := hν.trans_lt hx
    have hs_pos : 0 < x ^ 2 - ν ^ 2 := by nlinarith
    set p : ℝ := √(x ^ 2 - ν ^ 2)
    have hp_pos : 0 < p := sqrt_pos.mpr hs_pos
    have hp_sq : p ^ 2 = x ^ 2 - ν ^ 2 := sq_sqrt hs_pos.le
    have hp_d : HasDerivAt (fun y : ℝ ↦ √(y ^ 2 - ν ^ 2)) (x / p) x :=
      hasDerivAt_sqrt_sq_sub_dir (by nlinarith)
    have ht1 : HasDerivAt (fun y : ℝ ↦ 1 / (4 * √(y ^ 2 - ν ^ 2))) (-(x / (4 * p ^ 3))) x := by
      have h4p : 4 * p ≠ 0 := by positivity
      refine ((hasDerivAt_const x (1 : ℝ)).fun_div (hp_d.const_mul 4) h4p).congr_deriv ?_
      change (0 * (4 * p) - 1 * (4 * (x / p))) / (4 * p) ^ 2 = -(x / (4 * p ^ 3))
      field_simp [hp_pos.ne']; ring
    have ht2 : HasDerivAt (fun y : ℝ ↦ 5 * ν ^ 2 / (12 * √(y ^ 2 - ν ^ 2) ^ 3))
        (-(5 * ν ^ 2 * x / (4 * p ^ 5))) x := by
      have h12p : 12 * p ^ 3 ≠ 0 := by positivity
      refine ((hasDerivAt_const x (5 * ν ^ 2)).fun_div
        ((hp_d.pow 3).const_mul 12) h12p).congr_deriv ?_
      change (0 * (12 * p ^ 3) - 5 * ν ^ 2 * (12 * (↑3 * p ^ (3 - 1) * (x / p)))) /
        (12 * p ^ 3) ^ 2 = -(5 * ν ^ 2 * x / (4 * p ^ 5))
      field_simp [hp_pos.ne']; ring
    refine (ht1.fun_add ht2).congr_deriv ?_
    dsimp only [dirPruferR]
    change -(x / (4 * p ^ 3)) + -(5 * ν ^ 2 * x / (4 * p ^ 5)) =
      -(p / x * (x ^ 2 * (x ^ 2 + 4 * ν ^ 2) / (4 * (x ^ 2 - ν ^ 2) ^ 3)))
    rw [show (x ^ 2 - ν ^ 2) ^ 3 = p ^ 6 by rw [← hp_sq]; ring]
    have hmul : (4 * x * p ^ 5) * (-(x / (4 * p ^ 3)) + -(5 * ν ^ 2 * x / (4 * p ^ 5))) =
        (4 * x * p ^ 5) * -(p / x * (x ^ 2 * (x ^ 2 + 4 * ν ^ 2) / (4 * p ^ 6))) := by
      field_simp [hx0.ne', hp_pos.ne']; linear_combination -hp_sq
    have hc_pos : 0 < 4 * x * p ^ 5 := by positivity
    exact mul_left_cancel₀ hc_pos.ne' hmul
  have hf_add_Q_anti : AntitoneOn (fun x : ℝ ↦ f x + Q x) (Ici z₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici z₁)
      (fun x hx ↦ (((hasDerivAt_dirPruferTheta hν (hz₁_gt.trans_le hx)).fun_sub
        (hasDerivAt_realBesselPhase hν (hz₁_gt.trans_le hx))).fun_add
        (hQ_deriv x (hz₁_gt.trans_le hx))).continuousAt.continuousWithinAt)
      (fun x hx ↦ (((hasDerivAt_dirPruferTheta hν (hz₁_gt.trans_le (interior_subset hx))).fun_sub
        (hasDerivAt_realBesselPhase hν (hz₁_gt.trans_le (interior_subset hx)))).fun_add
        (hQ_deriv x (hz₁_gt.trans_le (interior_subset hx)))).hasDerivWithinAt)
      fun x hx ↦ ?_
    have hxn : ν < x := hz₁_gt.trans_le (interior_subset hx)
    have hx0 : 0 < x := hν.trans_lt hxn
    have hs_pos : 0 < x ^ 2 - ν ^ 2 := by nlinarith
    have hR : 0 ≤ dirPruferR ν x := by dsimp only [dirPruferR]; positivity
    have hN : 0 < dirPruferA ν x ^ 2 + dirPruferB ν x ^ 2 := dirPrufer_norm_sq_pos hν hxn
    rw [show dirPruferOmega ν x - √(x ^ 2 - ν ^ 2) / x + -(√(x ^ 2 - ν ^ 2) / x * dirPruferR ν x) =
        -(√(x ^ 2 - ν ^ 2) / x * dirPruferR ν x *
          (1 - dirPruferB ν x ^ 2 / (dirPruferA ν x ^ 2 + dirPruferB ν x ^ 2))) by
      dsimp only [dirPruferOmega]; ring]
    have hle1 : dirPruferB ν x ^ 2 / (dirPruferA ν x ^ 2 + dirPruferB ν x ^ 2) ≤ 1 :=
      (div_le_one hN).mpr (by linarith [sq_nonneg (dirPruferA ν x)])
    linarith [mul_nonneg (by positivity : 0 ≤ √(x ^ 2 - ν ^ 2) / x * dirPruferR ν x)
      (sub_nonneg.mpr hle1)]
  have hp_z₁_ge : max 1 (ν ^ (2 / 3 : ℝ)) ≤ √(z₁ ^ 2 - ν ^ 2) := by
    by_cases hν1 : 1 ≤ ν
    · have hge2 := sqrt_sq_add_rpow_lt_besselJOrderZero_one hν1
      have hsq2 : ν ^ 2 + ν ^ (4 / 3 : ℝ) < z₁ ^ 2 := by
        have h := sq_lt_sq' (by linarith [sqrt_nonneg (ν ^ 2 + ν ^ (4 / 3 : ℝ))]) hge2
        rwa [sq_sqrt (by positivity)] at h
      have hu_ge : ν ^ (2 / 3 : ℝ) ≤ √(z₁ ^ 2 - ν ^ 2) := by
        rw [← sqrt_sq (rpow_nonneg hν _), show (ν ^ (2 / 3 : ℝ)) ^ 2 = ν ^ (4 / 3 : ℝ) by
          rw [← rpow_natCast, ← rpow_mul hν]; norm_num]
        exact sqrt_le_sqrt (by linarith)
      exact max_le ((one_le_rpow hν1 (by norm_num)).trans hu_ge) hu_ge
    · have hp1 : 1 ≤ √(z₁ ^ 2 - ν ^ 2) := by
        have hge := two_mul_sqrt_lt_besselJOrderZero_one (by linarith : -1 < ν)
        have hz_sq : 4 * (ν + 1) < z₁ ^ 2 := by
          have h1 := sq_lt_sq' (by linarith [sqrt_nonneg (ν + 1)]) hge
          rw [mul_pow, sq_sqrt (by linarith)] at h1; linarith
        simpa using sqrt_le_sqrt (by nlinarith [not_le.mp hν1] : 1 ≤ z₁ ^ 2 - ν ^ 2)
      exact max_le hp1 ((rpow_le_one hν (not_le.mp hν1).le (by norm_num)).trans hp1)
  have hQ_z₁_le : Q z₁ ≤ 2 / 3 := by
    set pz := √(z₁ ^ 2 - ν ^ 2)
    have hpz_ge1 : 1 ≤ pz := (le_max_left _ _).trans hp_z₁_ge
    have hpz_ge_u : ν ^ (2 / 3 : ℝ) ≤ pz := (le_max_right _ _).trans hp_z₁_ge
    have h1 : 1 / (4 * pz) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    have h2 : 5 * ν ^ 2 / (12 * pz ^ 3) ≤ 5 / 12 := by
      have hc : (ν ^ (2 / 3 : ℝ)) ^ 3 = ν ^ 2 := by rw [← rpow_natCast, ← rpow_mul hν]; norm_num
      have hcube : ν ^ 2 ≤ pz ^ 3 := hc ▸ pow_le_pow_left₀ (rpow_nonneg hν _) hpz_ge_u 3
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    dsimp only [Q]; linarith
  have hfz₁_neg : f z₁ < 0 := by
    dsimp only [f]
    rw [dirPruferTheta_besselJOrderZero_one, zero_sub, neg_lt_zero]
    exact realBesselPhase_pos hν hz₁_gt
  intro x hx
  have hs : 0 < x ^ 2 - ν ^ 2 := by nlinarith [hz₁_gt.trans_le hx]
  have hQ_nonneg : 0 ≤ Q x := by dsimp only [Q]; positivity
  linarith [hf_add_Q_anti le_rfl hx hx]

/-- Exact asymptotic limit `lim_{x → ∞} (dirPruferTheta ν x - realBesselPhase ν x) = -3 * π / 4`
for every real order `ν ≥ 0`. -/
theorem tendsto_dirPruferTheta_sub_realBesselPhase {ν : ℝ} (hν : 0 ≤ ν) :
    Tendsto (fun x : ℝ ↦ dirPruferTheta ν x - realBesselPhase ν x) atTop (𝓝 (-3 * π / 4)) := by
  let f : ℝ → ℝ := fun x ↦ dirPruferTheta ν x - realBesselPhase ν x
  set z₁ := besselJOrderZero ν 1
  have hz₁_gt : ν < z₁ := lt_besselJOrderZero hν le_rfl
  have hmono : MonotoneOn f (Ici z₁) :=
    (strictMonoOn_dirPruferTheta_sub_realBesselPhase hν).monotoneOn.mono fun _ hx ↦
      hz₁_gt.trans_le hx
  have hf_upper := dirPruferTheta_sub_realBesselPhase_le hν
  have hbdd : BddAbove (f '' Ici z₁) := ⟨2 / 3, by rintro _ ⟨x, hx, rfl⟩; exact hf_upper x hx⟩
  let L : ℝ := sSup (f '' Ici z₁)
  have hlim_L : Tendsto f atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hne_set : (f '' Ici z₁).Nonempty := ⟨f z₁, ⟨z₁, le_rfl, rfl⟩⟩
    obtain ⟨_, ⟨X, hX, rfl⟩, hXL⟩ := exists_lt_of_lt_csSup hne_set (by linarith : L - ε < L)
    refine ⟨X, fun x hx ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hmono hX (hX.trans hx) hx, le_csSup hbdd ⟨x, hX.trans hx, rfl⟩]
  have hL_upper : L ≤ 2 / 3 :=
    le_of_tendsto hlim_L (by filter_upwards [eventually_ge_atTop z₁] with x hx using hf_upper x hx)
  have hL_gt : -11 * π / 4 < L := by
    by_cases hν1 : 1 ≤ ν
    · have hν_pos : 0 < ν := zero_lt_one.trans_le hν1
      set u₁ : ℝ := ν ^ (2 / 3 : ℝ)
      have hu₁_pos : 0 < u₁ := rpow_pos_of_pos hν_pos _
      have hu₁_sq : u₁ ^ 2 = ν ^ (4 / 3 : ℝ) := by
        dsimp only [u₁]; rw [← rpow_natCast, ← rpow_mul hν]; norm_num
      have hu₁_cube : u₁ ^ 3 = ν ^ 2 := by
        dsimp only [u₁]; rw [← rpow_natCast, ← rpow_mul hν]; norm_num
      set x₁ : ℝ := √(ν ^ 2 + u₁ ^ 2)
      have hx₁_gt : ν < x₁ := by
        calc ν = √(ν ^ 2) := (sqrt_sq hν).symm
          _ < √(ν ^ 2 + u₁ ^ 2) :=
            sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (sq_pos_of_pos hu₁_pos))
      have hx₁_lt_z₁ : x₁ < z₁ := by
        dsimp only [x₁, z₁]; rw [hu₁_sq]; exact sqrt_sq_add_rpow_lt_besselJOrderZero_one hν1
      have hp_x₁ : √(x₁ ^ 2 - ν ^ 2) = u₁ := by
        dsimp only [x₁]; rw [sq_sqrt (by positivity), add_sub_cancel_left, sqrt_sq hu₁_pos.le]
      have hth_x₁ : realBesselPhase ν x₁ ≤ 1 / 3 :=
        (realBesselPhase_le_sqrt_pow_three_div hν_pos hx₁_gt.le).trans_eq (by
          rw [hp_x₁, hu₁_cube]; field_simp [hν_pos.ne'])
      have hTheta_x₁ : -π < dirPruferTheta ν x₁ := by
        by_contra! hle
        have hcont_th : ContinuousOn (dirPruferTheta ν) (Icc x₁ z₁) := fun y hy ↦
          (hasDerivAt_dirPruferTheta hν (hx₁_gt.trans_le hy.1)).continuousAt.continuousWithinAt
        have hth_z₁ : dirPruferTheta ν z₁ = 0 := dirPruferTheta_besselJOrderZero_one ν
        obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hx₁_lt_z₁.le hcont_th
          ⟨hle, by rw [hth_z₁]; linarith [pi_pos]⟩
        have hc_lt : c < z₁ := lt_of_le_of_ne hc.2 fun h ↦ by
          rw [h, hth_z₁] at hce; linarith [pi_pos]
        have hJc : besselJ ν c = 0 := (dirPrufer_zero_iff hν (hx₁_gt.trans_le hc.1)).mpr
          (by rw [hce, sin_neg, sin_pi, neg_zero])
        have hc_pos : 0 < c := hν_pos.trans (hx₁_gt.trans_le hc.1)
        have hz₁_le : z₁ ≤ c := by
          dsimp only [z₁]; rw [besselJOrderZero_succ, besselJOrderZero_zero]
          exact csInf_le ⟨0, fun _ hy ↦ hy.1.le⟩ ⟨hc_pos, hJc⟩
        linarith
      have hfx₁ : -(π + 1 / 3) < f x₁ := by dsimp only [f]; linarith
      have hfz₁_gt : f x₁ < f z₁ :=
        strictMonoOn_dirPruferTheta_sub_realBesselPhase hν hx₁_gt hz₁_gt hx₁_lt_z₁
      linarith [le_csSup hbdd ⟨z₁, le_rfl, rfl⟩, pi_gt_three]
    · push Not at hν1
      have hs2_lt : √2 < 3 / 2 := by
        rw [← sqrt_sq (by positivity : (0 : ℝ) ≤ 3 / 2)]
        exact sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hz₁_lt_25 : z₁ < 5 * π / 2 := by
        have hν_pi : |ν| * √2 ≤ π := by
          rw [abs_of_nonneg hν]; nlinarith [pi_gt_three, sqrt_nonneg 2]
        obtain ⟨r, hr, hJr⟩ := exists_besselJ_order_zero_mem_Icc ν pi_pos hν_pi
        have hz₁_le : z₁ ≤ r := by
          dsimp only [z₁]; rw [besselJOrderZero_succ, besselJOrderZero_zero]
          exact csInf_le ⟨0, fun _ hy ↦ hy.1.le⟩ ⟨pi_pos.trans_le hr.1, hJr⟩
        nlinarith [hr.2, pi_pos]
      have hph_z₁' : realBesselPhase ν z₁ < 5 * π / 2 := by
        rw [realBesselPhase_of_ge hν hz₁_gt.le]
        have hs : √(z₁ ^ 2 - ν ^ 2) ≤ z₁ :=
          (sqrt_le_sqrt (by nlinarith)).trans_eq (sqrt_sq (hν.trans_lt hz₁_gt).le)
        linarith [mul_nonneg hν (arccos_nonneg (ν / z₁))]
      have hfz₁_gt' : -(5 * π / 2) < f z₁ := by
        dsimp only [f]; rw [dirPruferTheta_besselJOrderZero_one, zero_sub]; linarith
      linarith [le_csSup hbdd ⟨z₁, le_rfl, rfl⟩, pi_pos]
  obtain ⟨hcos_lim, hsin_lim⟩ := tendsto_cos_sin_dirPruferTheta_sub_realBesselPhase hν
  have hcos_L : cos L = cos (-3 * π / 4) :=
    tendsto_nhds_unique ((continuous_cos.tendsto L).comp hlim_L) hcos_lim
  have hsin_L : sin L = sin (-3 * π / 4) :=
    tendsto_nhds_unique ((continuous_sin.tendsto L).comp hlim_L) hsin_lim
  have hcos_diff : cos (L + 3 * π / 4) = 1 := by
    rw [show L + 3 * π / 4 = L - (-3 * π / 4) by ring, cos_sub, hcos_L, hsin_L, ← sq, ← sq,
      cos_sq_add_sin_sq]
  have hsin_half : sin ((L + 3 * π / 4) / 2) = 0 := by
    have hd := cos_two_mul ((L + 3 * π / 4) / 2)
    rw [show 2 * ((L + 3 * π / 4) / 2) = L + 3 * π / 4 by ring, hcos_diff] at hd
    nlinarith [cos_sq_add_sin_sq ((L + 3 * π / 4) / 2)]
  obtain ⟨m, hm⟩ := sin_eq_zero_iff.mp hsin_half
  have hLm : L = -3 * π / 4 + 2 * (m : ℝ) * π := by linarith
  have hm0 : m = 0 := by
    by_contra hm_ne
    rcases lt_or_gt_of_ne hm_ne with hm_neg | hm_pos
    · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm_neg
      linarith [pi_pos, show L ≤ -11 * π / 4 by nlinarith [pi_pos]]
    · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      linarith [pi_gt_three, show 5 * π / 4 ≤ L by nlinarith [pi_pos]]
  rw [hm0, Int.cast_zero, mul_zero, zero_mul, add_zero] at hLm
  rwa [hLm] at hlim_L

end Real

end
