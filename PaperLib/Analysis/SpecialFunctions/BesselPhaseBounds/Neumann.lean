/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.BesselPhaseBounds.Dirichlet

import PaperLib.Analysis.SpecialFunctions.BesselIntegral
import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Real-Order Neumann Liouville–Olver Prüfer Phase for Bessel Derivative Zeros

This module constructs the continuous Neumann Liouville–Olver Prüfer phase `Real.neuPruferEta ν` on
`(ν, ∞)` for every positive real order `ν > 0`, anchored at the first positive stationary point
`j'_{ν, 1} = Real.besselJDerivPosZero ν 0`:

1. **Exact root quantization** (`Real.neuPruferEta_besselJDerivPosZero`): for every `ν > 0` and
   `k : ℕ`, `neuPruferEta ν (besselJDerivPosZero ν k) = k * π`.
2. **Strict antotonicity of the Neumann phase defect**
   (`Real.strictAntiOn_neuPruferEta_sub_realBesselPhase`): on `[j'_{ν, 1}, ∞)`,
   `x ↦ neuPruferEta ν x - realBesselPhase ν x` is strictly decreasing.
3. **Exact asymptotic limit** (`Real.tendsto_neuPruferEta_sub_realBesselPhase`):
   `lim_{x → ∞} (neuPruferEta ν x - realBesselPhase ν x) = -π / 4` uniformly for every `ν > 0`.

## Main declarations

* `Real.neuPruferEta`, `Real.neuPruferEta_def`, `Real.neuPruferEta_besselJDerivPosZero_zero`,
  `Real.neuPruferEta_besselJDerivPosZero`,
  `Real.strictAntiOn_neuPruferEta_sub_realBesselPhase`,
  `Real.tendsto_neuPruferEta_sub_realBesselPhase`.

## References

* Nikolay Filonov, Michael Levitin, Iosif Polterovich, David A. Sher, *P\'olya's conjecture for
  Euclidean balls*, arXiv:2203.07696 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real ContDiff

namespace Real

private lemma hasDerivAt_sqrt_sq_sub_neu {c x : ℝ} (h : c ^ 2 < x ^ 2) :
    HasDerivAt (fun y : ℝ ↦ √(y ^ 2 - c ^ 2)) (x / √(x ^ 2 - c ^ 2)) x := by
  have hs : 0 < x ^ 2 - c ^ 2 := sub_pos.mpr h
  refine ((hasDerivAt_sqrt hs.ne').comp x (by simpa using (hasDerivAt_pow 2 x).sub_const (c ^ 2))
    ).congr_deriv ?_
  field_simp [(sqrt_pos.mpr hs).ne']

private lemma hasDerivAt_deriv_besselJ_neu (ν : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (besselJ ν)) (deriv (deriv (besselJ ν)) r) r := by
  have hev : deriv (besselJ ν) =ᶠ[𝓝 r] fun y ↦ (besselJ (ν - 1) y - besselJ (ν + 1) y) / 2 := by
    filter_upwards [eventually_gt_nhds hr] with y hy using deriv_besselJ_eq_sub_div ν hy
  exact ((((hasDerivAt_besselJ_div (ν - 1) hr).sub
    (hasDerivAt_besselJ_div (ν + 1) hr)).div_const 2).congr_of_eventuallyEq hev
    ).differentiableAt.hasDerivAt

/-! ### Real-order Liouville–Olver Prüfer transformation for positive-order `J_ν'` -/

private def neuPruferA (ν x : ℝ) : ℝ :=
  √(x ^ 2 - ν ^ 2) * besselJ ν x +
    x ^ 3 * deriv (besselJ ν) x / (2 * √(x ^ 2 - ν ^ 2) ^ 3)

private def neuPruferB (ν x : ℝ) : ℝ := -x * deriv (besselJ ν) x

private def neuPruferR (ν x : ℝ) : ℝ :=
  x ^ 2 * (3 * x ^ 2 + 4 * ν ^ 2) / (4 * (x ^ 2 - ν ^ 2) ^ 3)

private def neuPruferOmega (ν x : ℝ) : ℝ :=
  (√(x ^ 2 - ν ^ 2) / x) *
    (1 - neuPruferR ν x * neuPruferB ν x ^ 2 / (neuPruferA ν x ^ 2 + neuPruferB ν x ^ 2))

/-- Continuous Neumann Liouville–Olver Prüfer phase on `(ν, ∞)` anchored at the first positive
critical point `j'_{ν, 1} = Real.besselJDerivPosZero ν 0`. -/
def neuPruferEta (ν x : ℝ) : ℝ :=
  ∫ t in besselJDerivPosZero ν 0..x,
    (√(t ^ 2 - ν ^ 2) / t) *
      (1 - (t ^ 2 * (3 * t ^ 2 + 4 * ν ^ 2) / (4 * (t ^ 2 - ν ^ 2) ^ 3)) *
        (-t * deriv (besselJ ν) t) ^ 2 /
        ((√(t ^ 2 - ν ^ 2) * besselJ ν t +
            t ^ 3 * deriv (besselJ ν) t / (2 * √(t ^ 2 - ν ^ 2) ^ 3)) ^ 2 +
          (-t * deriv (besselJ ν) t) ^ 2))

/-- Unfolding formula for `Real.neuPruferEta`. -/
lemma neuPruferEta_def (ν x : ℝ) :
    neuPruferEta ν x =
      ∫ t in besselJDerivPosZero ν 0..x,
        (√(t ^ 2 - ν ^ 2) / t) *
          (1 - (t ^ 2 * (3 * t ^ 2 + 4 * ν ^ 2) / (4 * (t ^ 2 - ν ^ 2) ^ 3)) *
            (-t * deriv (besselJ ν) t) ^ 2 /
            ((√(t ^ 2 - ν ^ 2) * besselJ ν t +
                t ^ 3 * deriv (besselJ ν) t / (2 * √(t ^ 2 - ν ^ 2) ^ 3)) ^ 2 +
              (-t * deriv (besselJ ν) t) ^ 2)) := rfl

/-- Anchor vanishing `Real.neuPruferEta ν (Real.besselJDerivPosZero ν 0) = 0` for all `ν : ℝ`. -/
@[grind =]
theorem neuPruferEta_besselJDerivPosZero_zero (ν : ℝ) :
    neuPruferEta ν (besselJDerivPosZero ν 0) = 0 := by
  rw [neuPruferEta_def, intervalIntegral.integral_same]

private lemma neuPrufer_norm_sq_pos {ν : ℝ} (hν : 0 < ν) {x : ℝ} (hx : ν < x) :
    0 < neuPruferA ν x ^ 2 + neuPruferB ν x ^ 2 := by
  have hx0 : 0 < x := hν.trans hx
  have hp : 0 < √(x ^ 2 - ν ^ 2) := sqrt_pos.mpr (by nlinarith)
  by_contra! hle
  have hA0 : neuPruferA ν x = 0 := by
    nlinarith [sq_nonneg (neuPruferA ν x), sq_nonneg (neuPruferB ν x)]
  have hB0 : neuPruferB ν x = 0 := by
    nlinarith [sq_nonneg (neuPruferA ν x), sq_nonneg (neuPruferB ν x)]
  have hd0 : deriv (besselJ ν) x = 0 :=
    (mul_eq_zero.mp hB0).resolve_left (neg_ne_zero.mpr hx0.ne')
  have hJ0 : besselJ ν x = 0 := by
    dsimp only [neuPruferA] at hA0; rw [hd0, mul_zero, zero_div, add_zero] at hA0
    exact (mul_eq_zero.mp hA0).resolve_left hp.ne'
  exact deriv_besselJ_ne_zero_of_eq_zero (by linarith) hx0 hJ0 hd0

private def neuPruferDerivA (ν x : ℝ) : ℝ :=
  (x / (2 * √(x ^ 2 - ν ^ 2))) * besselJ ν x +
    (√(x ^ 2 - ν ^ 2) + x ^ 2 / √(x ^ 2 - ν ^ 2) ^ 3 -
      3 * x ^ 4 / (2 * √(x ^ 2 - ν ^ 2) ^ 5)) * deriv (besselJ ν) x

private def neuPruferDerivB (ν x : ℝ) : ℝ := (x ^ 2 - ν ^ 2) / x * besselJ ν x

private lemma hasDerivAt_neuPruferA_neuPruferB {ν : ℝ} (hν : 0 < ν) {x : ℝ} (hx : ν < x) :
    HasDerivAt (neuPruferA ν) (neuPruferDerivA ν x) x ∧
      HasDerivAt (neuPruferB ν) (neuPruferDerivB ν x) x := by
  have hx0 : 0 < x := hν.trans hx
  have hs_pos : 0 < x ^ 2 - ν ^ 2 := by nlinarith
  set p : ℝ := √(x ^ 2 - ν ^ 2)
  have hp_pos : 0 < p := sqrt_pos.mpr hs_pos
  have hp_sq : p ^ 2 = x ^ 2 - ν ^ 2 := sq_sqrt hs_pos.le
  have hJd : HasDerivAt (besselJ ν) (deriv (besselJ ν) x) x :=
    (hasDerivAt_besselJ ν hx0).differentiableAt.hasDerivAt
  have hdJd : HasDerivAt (deriv (besselJ ν)) (deriv (deriv (besselJ ν)) x) x :=
    hasDerivAt_deriv_besselJ_neu ν hx0
  have ho := sq_mul_deriv_deriv_besselJ_add ν hx0
  have hB : HasDerivAt (neuPruferB ν) (neuPruferDerivB ν x) x := by
    have hmul_id : neuPruferB ν = fun y : ℝ ↦ -(y * deriv (besselJ ν) y) :=
      funext fun _ ↦ neg_mul _ _
    rw [hmul_id]
    refine ((hasDerivAt_id' x).fun_mul hdJd).neg.congr_deriv ?_
    change -(1 * deriv (besselJ ν) x + x * deriv (deriv (besselJ ν)) x) =
      (x ^ 2 - ν ^ 2) / x * besselJ ν x
    field_simp [hx0.ne']; linear_combination -ho
  have hp_d : HasDerivAt (fun y : ℝ ↦ √(y ^ 2 - ν ^ 2)) (x / p) x :=
    hasDerivAt_sqrt_sq_sub_neu (by nlinarith)
  have hp3_d : HasDerivAt (fun y : ℝ ↦ 2 * √(y ^ 2 - ν ^ 2) ^ 3) (6 * p * x) x := by
    refine ((hp_d.pow 3).const_mul 2).congr_deriv ?_
    change 2 * (↑3 * p ^ (3 - 1) * (x / p)) = 6 * p * x; field_simp [hp_pos.ne']; ring
  have hnum_d : HasDerivAt (fun y : ℝ ↦ y ^ 3 * deriv (besselJ ν) y)
      (2 * x ^ 2 * deriv (besselJ ν) x - x * (x ^ 2 - ν ^ 2) * besselJ ν x) x := by
    refine ((hasDerivAt_pow 3 x).fun_mul hdJd).congr_deriv ?_
    change ↑3 * x ^ (3 - 1) * deriv (besselJ ν) x + x ^ 3 * deriv (deriv (besselJ ν)) x =
      2 * x ^ 2 * deriv (besselJ ν) x - x * (x ^ 2 - ν ^ 2) * besselJ ν x
    linear_combination x * ho
  have hA : HasDerivAt (neuPruferA ν) (neuPruferDerivA ν x) x := by
    have hden_ne : 2 * p ^ 3 ≠ 0 := by positivity
    refine ((hp_d.fun_mul hJd).fun_add (hnum_d.fun_div hp3_d hden_ne)).congr_deriv ?_
    change (x / p * besselJ ν x + p * deriv (besselJ ν) x) +
        ((2 * x ^ 2 * deriv (besselJ ν) x - x * (x ^ 2 - ν ^ 2) * besselJ ν x) * (2 * p ^ 3) -
          x ^ 3 * deriv (besselJ ν) x * (6 * p * x)) / (2 * p ^ 3) ^ 2 =
      (x / (2 * p)) * besselJ ν x +
        (p + x ^ 2 / p ^ 3 - 3 * x ^ 4 / (2 * p ^ 5)) * deriv (besselJ ν) x
    have h1 : (2 * p ^ 5) * ((x / p * besselJ ν x + p * deriv (besselJ ν) x) +
        ((2 * x ^ 2 * deriv (besselJ ν) x - x * (x ^ 2 - ν ^ 2) * besselJ ν x) * (2 * p ^ 3) -
          x ^ 3 * deriv (besselJ ν) x * (6 * p * x)) / (2 * p ^ 3) ^ 2) =
        (2 * p ^ 5) * ((x / (2 * p)) * besselJ ν x +
          (p + x ^ 2 / p ^ 3 - 3 * x ^ 4 / (2 * p ^ 5)) * deriv (besselJ ν) x) := by
      field_simp [hp_pos.ne']
      linear_combination (2 * p ^ 2 * x * besselJ ν x) * hp_sq
    have hc_pos : 0 < 2 * p ^ 5 := by positivity
    exact mul_left_cancel₀ hc_pos.ne' h1
  exact ⟨hA, hB⟩

private lemma neuPrufer_wronskian_eq {ν : ℝ} (hν : 0 < ν) {x : ℝ} (hx : ν < x) :
    (neuPruferA ν x * neuPruferDerivB ν x - neuPruferDerivA ν x * neuPruferB ν x) /
      (neuPruferA ν x ^ 2 + neuPruferB ν x ^ 2) = neuPruferOmega ν x := by
  set p : ℝ := √(x ^ 2 - ν ^ 2)
  have hs_pos : 0 < x ^ 2 - ν ^ 2 := by nlinarith
  have hp_pos : 0 < p := sqrt_pos.mpr hs_pos
  have hp_sq : p ^ 2 = x ^ 2 - ν ^ 2 := sq_sqrt hs_pos.le
  have hx0 : 0 < x := hν.trans hx
  have hnorm_pos : 0 < neuPruferA ν x ^ 2 + neuPruferB ν x ^ 2 := neuPrufer_norm_sq_pos hν hx
  set J := besselJ ν x; set dJ := deriv (besselJ ν) x
  have hnum : neuPruferA ν x * neuPruferDerivB ν x - neuPruferDerivA ν x * neuPruferB ν x =
      (p / x) * (neuPruferA ν x ^ 2 + neuPruferB ν x ^ 2 -
        (x ^ 2 * (3 * x ^ 2 + 4 * ν ^ 2) / (4 * p ^ 6)) * neuPruferB ν x ^ 2) := by
    change (p * J + x ^ 3 * dJ / (2 * p ^ 3)) * ((x ^ 2 - ν ^ 2) / x * J) -
      (((x / (2 * p)) * J +
        (p + x ^ 2 / p ^ 3 - 3 * x ^ 4 / (2 * p ^ 5)) * dJ) * (-x * dJ)) =
      (p / x) * ((p * J + x ^ 3 * dJ / (2 * p ^ 3)) ^ 2 + (-x * dJ) ^ 2 -
        (x ^ 2 * (3 * x ^ 2 + 4 * ν ^ 2) / (4 * p ^ 6)) * (-x * dJ) ^ 2)
    rw [show x ^ 2 - ν ^ 2 = p ^ 2 from hp_sq.symm]
    have hmul : (4 * x * p ^ 5) *
        ((p * J + x ^ 3 * dJ / (2 * p ^ 3)) * (p ^ 2 / x * J) -
          (((x / (2 * p)) * J +
            (p + x ^ 2 / p ^ 3 - 3 * x ^ 4 / (2 * p ^ 5)) * dJ) * (-x * dJ))) =
        (4 * x * p ^ 5) *
          ((p / x) * ((p * J + x ^ 3 * dJ / (2 * p ^ 3)) ^ 2 + (-x * dJ) ^ 2 -
            (x ^ 2 * (3 * x ^ 2 + 4 * ν ^ 2) / (4 * p ^ 6)) * (-x * dJ) ^ 2)) := by
      field_simp [hx0.ne', hp_pos.ne']
      linear_combination (16 * x ^ 4 * dJ ^ 2) * hp_sq
    have hc_pos : 0 < 4 * x * p ^ 5 := by positivity
    exact mul_left_cancel₀ hc_pos.ne' hmul
  have hp6 : (x ^ 2 - ν ^ 2) ^ 3 = p ^ 6 := by rw [← hp_sq]; ring
  dsimp only [neuPruferOmega, neuPruferR]
  rw [hp6, hnum]; change (p / x) * _ / _ = (p / x) * _
  field_simp [hx0.ne', hnorm_pos.ne']

private lemma continuousOn_neuPruferOmega {ν : ℝ} (hν : 0 < ν) :
    ContinuousOn (neuPruferOmega ν) (Ioi ν) := fun x (hx : ν < x) ↦ by
  have hx0 : 0 < x := hν.trans hx
  have hs_pos : 0 < x ^ 2 - ν ^ 2 := by nlinarith
  have hcA := (hasDerivAt_neuPruferA_neuPruferB hν hx).1.continuousAt
  have hcB := (hasDerivAt_neuPruferA_neuPruferB hν hx).2.continuousAt
  have hcR : ContinuousAt (neuPruferR ν) x :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
  have hc1 : ContinuousAt (fun y : ℝ ↦ √(y ^ 2 - ν ^ 2) / y) x :=
    ContinuousAt.div ((continuous_sqrt.comp (by fun_prop)).continuousAt) continuousAt_id hx0.ne'
  exact (hc1.mul (continuousAt_const.sub ((hcR.mul (hcB.pow 2)).div
    ((hcA.pow 2).add (hcB.pow 2)) (neuPrufer_norm_sq_pos hν hx).ne'))).continuousWithinAt

private lemma hasDerivAt_neuPruferEta {ν : ℝ} (hν : 0 < ν) {x : ℝ} (hx : ν < x) :
    HasDerivAt (neuPruferEta ν) (neuPruferOmega ν x) x := by
  have hsub : uIcc (besselJDerivPosZero ν 0) x ⊆ Ioi ν := fun t ht ↦
    lt_of_lt_of_le (lt_min (lt_besselJDerivPosZero hν.le 0) hx) ht.1
  exact intervalIntegral.integral_hasDerivAt_right
    (((continuousOn_neuPruferOmega hν).mono hsub).intervalIntegrable)
    ((continuousOn_neuPruferOmega hν).stronglyMeasurableAtFilter isOpen_Ioi x hx)
    ((continuousOn_neuPruferOmega hν).continuousAt (isOpen_Ioi.mem_nhds hx))

private lemma neuPrufer_polar_eq {ν : ℝ} (hν : 0 < ν) {x : ℝ} (hx : ν < x) :
    neuPruferA ν x = √(neuPruferA ν x ^ 2 + neuPruferB ν x ^ 2) * cos (neuPruferEta ν x) ∧
    neuPruferB ν x = √(neuPruferA ν x ^ 2 + neuPruferB ν x ^ 2) * sin (neuPruferEta ν x) := by
  let u : ℝ → ℝ := fun t ↦ neuPruferA ν t / √(neuPruferA ν t ^ 2 + neuPruferB ν t ^ 2)
  let v : ℝ → ℝ := fun t ↦ neuPruferB ν t / √(neuPruferA ν t ^ 2 + neuPruferB ν t ^ 2)
  let F : ℝ → ℝ := fun t ↦ (u t - cos (neuPruferEta ν t)) ^ 2 + (v t - sin (neuPruferEta ν t)) ^ 2
  have hF_deriv : ∀ t ∈ Ioi ν, HasDerivAt F 0 t := fun t (ht : ν < t) ↦ by
    obtain ⟨hdA, hdB⟩ := hasDerivAt_neuPruferA_neuPruferB hν ht
    have hw := neuPrufer_wronskian_eq hν ht
    set A := neuPruferA ν t; set B := neuPruferB ν t
    set dA := neuPruferDerivA ν t; set dB := neuPruferDerivB ν t
    set N : ℝ := A ^ 2 + B ^ 2
    have hN_pos : 0 < N := neuPrufer_norm_sq_pos hν ht
    set r : ℝ := √N
    have hr_pos : 0 < r := sqrt_pos.mpr hN_pos
    have hr_sq : r ^ 2 = A ^ 2 + B ^ 2 := sq_sqrt hN_pos.le
    have hN_d := ((hdA.pow 2).fun_add (hdB.pow 2)).congr_deriv
      (show ↑2 * A ^ (2 - 1) * dA + ↑2 * B ^ (2 - 1) * dB = 2 * A * dA + 2 * B * dB by ring)
    have hr_d : HasDerivAt (fun y : ℝ ↦ √(neuPruferA ν y ^ 2 + neuPruferB ν y ^ 2))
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
    have heta_d := hasDerivAt_neuPruferEta hν ht
    refine (((hu_d.fun_sub heta_d.cos).pow 2).fun_add
      ((hv_d.fun_sub heta_d.sin).pow 2)).congr_deriv ?_
    change ↑2 * (A / r - cos (neuPruferEta ν t)) ^ (2 - 1) *
        ((-B * (A * dB - dA * B)) / (r * N) - -sin (neuPruferEta ν t) * neuPruferOmega ν t) +
      ↑2 * (B / r - sin (neuPruferEta ν t)) ^ (2 - 1) *
        ((A * (A * dB - dA * B)) / (r * N) - cos (neuPruferEta ν t) * neuPruferOmega ν t) = 0
    rw [(div_eq_iff hN_pos.ne').mp hw]; field_simp [hr_pos.ne', hN_pos.ne']; ring
  have ha0 : ν < besselJDerivPosZero ν 0 := lt_besselJDerivPosZero hν.le 0
  have hcont : ContinuousOn F (Ioi ν) := fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt
  have hmono : MonotoneOn F (Ioi ν) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _) hcont
      (fun t ht ↦ (hF_deriv t (interior_subset ht)).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
  have hanti : AntitoneOn F (Ioi ν) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) hcont
      (fun t ht ↦ (hF_deriv t (interior_subset ht)).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
  have hFx_eq : F x = F (besselJDerivPosZero ν 0) := by
    rcases le_total x (besselJDerivPosZero ν 0) with hle | hle
    · exact le_antisymm (hmono hx ha0 hle) (hanti hx ha0 hle)
    · exact le_antisymm (hanti ha0 hx hle) (hmono ha0 hx hle)
  have hFa0 : F (besselJDerivPosZero ν 0) = 0 := by
    set a₀ := besselJDerivPosZero ν 0
    have hd0 : deriv (besselJ ν) a₀ = 0 := deriv_besselJ_besselJDerivPosZero hν.le 0
    have hJpos : 0 < besselJ ν a₀ := besselJ_pos_of_pos_of_lt_first_zero (by linarith)
      (besselJDerivPosZero_pos hν.le 0) (besselJDerivPosZero_zero_lt_besselJOrderZero_one hν)
    have hAa0 : 0 < neuPruferA ν a₀ := by
      dsimp only [neuPruferA]; rw [hd0, mul_zero, zero_div, add_zero]
      exact mul_pos (sqrt_pos.mpr (by nlinarith)) hJpos
    dsimp only [F, u, v]
    rw [neuPruferEta_besselJDerivPosZero_zero, cos_zero, sin_zero,
      show neuPruferB ν a₀ = 0 by simp [neuPruferB, hd0],
      zero_pow two_ne_zero, add_zero, zero_div, sub_zero, sqrt_sq hAa0.le, div_self hAa0.ne',
      sub_self]
    norm_num
  have hFx : F x = 0 := hFx_eq.trans hFa0
  have hu_eq : u x = cos (neuPruferEta ν x) := by
    nlinarith [sq_nonneg (u x - cos (neuPruferEta ν x)), sq_nonneg (v x - sin (neuPruferEta ν x))]
  have hv_eq : v x = sin (neuPruferEta ν x) := by
    nlinarith [sq_nonneg (u x - cos (neuPruferEta ν x)), sq_nonneg (v x - sin (neuPruferEta ν x))]
  have hr_ne : √(neuPruferA ν x ^ 2 + neuPruferB ν x ^ 2) ≠ 0 :=
    (sqrt_pos.mpr (neuPrufer_norm_sq_pos hν hx)).ne'
  dsimp only [u, v] at hu_eq hv_eq
  exact ⟨((div_eq_iff hr_ne).mp hu_eq).trans (mul_comm _ _),
    ((div_eq_iff hr_ne).mp hv_eq).trans (mul_comm _ _)⟩

private lemma neuPrufer_deriv_zero_iff {ν : ℝ} (hν : 0 < ν) {x : ℝ} (hx : ν < x) :
    deriv (besselJ ν) x = 0 ↔ sin (neuPruferEta ν x) = 0 := by
  have hx0 : 0 < x := hν.trans hx
  have hr : 0 < √(neuPruferA ν x ^ 2 + neuPruferB ν x ^ 2) :=
    sqrt_pos.mpr (neuPrufer_norm_sq_pos hν hx)
  have hv := (neuPrufer_polar_eq hν hx).2
  change -x * deriv (besselJ ν) x =
    √(neuPruferA ν x ^ 2 + neuPruferB ν x ^ 2) * sin (neuPruferEta ν x) at hv
  exact ⟨fun hd ↦ (mul_eq_zero.mp (by rw [← hv, hd, mul_zero])).resolve_left hr.ne',
    fun hs ↦ (mul_eq_zero.mp (by rwa [hs, mul_zero] at hv)).resolve_left (neg_ne_zero.mpr hx0.ne')⟩

private lemma neuPruferEta_besselJDerivPosZero_aux {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    neuPruferEta ν (besselJDerivPosZero ν k) = (k : ℝ) * π ∧
      (∀ x ∈ Ioo (besselJDerivPosZero ν k) (besselJDerivPosZero ν (k + 1)),
        (k : ℝ) * π < neuPruferEta ν x ∧ neuPruferEta ν x < ((k : ℝ) + 1) * π) := by
  have hd_pos_at_root : ∀ x > ν, deriv (besselJ ν) x = 0 → 0 < neuPruferOmega ν x :=
    fun x hx hd ↦ by
      have hx0 : 0 < x := hν.trans hx
      dsimp only [neuPruferOmega, neuPruferB]
      rw [hd, mul_zero, zero_pow two_ne_zero, mul_zero, zero_div, sub_zero, mul_one]
      exact div_pos (sqrt_pos.mpr (by nlinarith)) hx0
  have hstep : ∀ k : ℕ, neuPruferEta ν (besselJDerivPosZero ν k) = (k : ℝ) * π →
      (∀ x ∈ Ioo (besselJDerivPosZero ν k) (besselJDerivPosZero ν (k + 1)),
        (k : ℝ) * π < neuPruferEta ν x ∧ neuPruferEta ν x < ((k : ℝ) + 1) * π) ∧
      neuPruferEta ν (besselJDerivPosZero ν (k + 1)) = ((k + 1 : ℕ) : ℝ) * π := by
    intro k ih
    set a := besselJDerivPosZero ν k; set b := besselJDerivPosZero ν (k + 1)
    have ha_gt : ν < a := lt_besselJDerivPosZero hν.le k
    have hab : a < b := strictMono_besselJDerivPosZero hν.le (Nat.lt_succ_self k)
    have hb_gt : ν < b := ha_gt.trans hab
    have hda : deriv (besselJ ν) a = 0 := deriv_besselJ_besselJDerivPosZero hν.le k
    have hdb : deriv (besselJ ν) b = 0 := deriv_besselJ_besselJDerivPosZero hν.le (k + 1)
    have hne : ∀ x ∈ Ioo a b, sin (neuPruferEta ν x) ≠ 0 := fun x hx hs ↦ by
      have hd := (neuPrufer_deriv_zero_iff hν (ha_gt.trans hx.1)).mpr hs
      have hle : b ≤ x := by
        dsimp only [b]; rw [besselJDerivPosZero_succ]
        exact csInf_le ⟨a, fun _ hy ↦ hy.1.le⟩ ⟨hx.1, hd⟩
      linarith [hx.2]
    have hcont_eta : ContinuousOn (neuPruferEta ν) (Icc a b) :=
      fun x hx ↦ (hasDerivAt_neuPruferEta hν (ha_gt.trans_le hx.1)).continuousAt.continuousWithinAt
    have hgt_near : ∀ᶠ x in 𝓝[>] a, (k : ℝ) * π < neuPruferEta ν x := by
      have hpos_a : 0 < neuPruferOmega ν a := hd_pos_at_root a ha_gt hda
      have hsub : Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ ht ↦ ne_of_gt ht
      have hslope :=
        (hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_neuPruferEta hν ha_gt)).mono_left
          (nhdsWithin_mono 0 hsub)
      have hev := hslope.eventually (Ioi_mem_nhds (half_lt_self hpos_a))
      have hcont_sub : Continuous (fun x : ℝ ↦ x - a) := continuous_id.sub continuous_const
      have h0 : Tendsto (fun x : ℝ ↦ x - a) (𝓝[>] a) (𝓝 0) := by
        simpa [sub_self] using (hcont_sub.tendsto a).mono_left nhdsWithin_le_nhds
      have hshift : Tendsto (fun x : ℝ ↦ x - a) (𝓝[>] a) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
        ⟨h0, by filter_upwards [self_mem_nhdsWithin] with x (hx : a < x) using sub_pos.mpr hx⟩
      filter_upwards [hshift.eventually hev, self_mem_nhdsWithin] with x hx (hax : a < x)
      dsimp only [smul_eq_mul] at hx; rw [show a + (x - a) = x by ring, ih] at hx
      have hpos_sub : 0 < x - a := sub_pos.mpr hax
      have hm := mul_lt_mul_of_pos_left hx hpos_sub
      rw [← mul_assoc, mul_inv_cancel₀ hpos_sub.ne', one_mul] at hm; nlinarith
    obtain ⟨x₀, hx₀_gt_kpi, hx₀_mem⟩ := (hgt_near.and (Ioo_mem_nhdsGT hab)).exists
    have hlt_all : ∀ x ∈ Ioo a b,
        (k : ℝ) * π < neuPruferEta ν x ∧ neuPruferEta ν x < ((k : ℝ) + 1) * π := by
      have hx₀_upper : neuPruferEta ν x₀ < ((k : ℝ) + 1) * π := by
        by_contra! hge
        obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hx₀_mem.1.le
          (hcont_eta.mono (Icc_subset_Icc_right hx₀_mem.2.le)) ⟨by rw [ih]; linarith [pi_pos], hge⟩
        have hc_gt : a < c := lt_of_le_of_ne hc.1 fun h ↦ by rw [← h, ih] at hce; linarith [pi_pos]
        exact hne c ⟨hc_gt, lt_of_le_of_lt hc.2 hx₀_mem.2⟩
          (by rw [hce, show ((k : ℝ) + 1) * π = ((k + 1 : ℕ) : ℝ) * π by push_cast; ring,
            sin_nat_mul_pi])
      intro x hx; constructor
      · by_contra! hle
        obtain ⟨c, hc, hce⟩ := isPreconnected_Ioo.intermediate_value hx hx₀_mem
          (hcont_eta.mono Ioo_subset_Icc_self) ⟨hle, hx₀_gt_kpi.le⟩
        exact hne c hc (by rw [hce, sin_nat_mul_pi])
      · by_contra! hge
        obtain ⟨c, hc, hce⟩ := isPreconnected_Ioo.intermediate_value hx₀_mem hx
          (hcont_eta.mono Ioo_subset_Icc_self) ⟨hx₀_upper.le, hge⟩
        exact hne c hc (by
          rw [hce, show ((k : ℝ) + 1) * π = ((k + 1 : ℕ) : ℝ) * π by push_cast; ring,
            sin_nat_mul_pi])
    refine ⟨hlt_all, ?_⟩
    have htend_b : Tendsto (neuPruferEta ν) (𝓝[<] b) (𝓝 (neuPruferEta ν b)) :=
      (hasDerivAt_neuPruferEta hν hb_gt).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hb_ge : (k : ℝ) * π ≤ neuPruferEta ν b := ge_of_tendsto htend_b
      (by filter_upwards [Ioo_mem_nhdsLT hab] with x hx using (hlt_all x hx).1.le)
    have hb_le : neuPruferEta ν b ≤ ((k : ℝ) + 1) * π := le_of_tendsto htend_b
      (by filter_upwards [Ioo_mem_nhdsLT hab] with x hx using (hlt_all x hx).2.le)
    have hb_ne_low : neuPruferEta ν b ≠ (k : ℝ) * π := fun heq ↦ by
      have hpos_b : 0 < neuPruferOmega ν b := hd_pos_at_root b hb_gt hdb
      have hsub : Iio (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ ht ↦ ne_of_lt ht
      have hslope :=
        (hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_neuPruferEta hν hb_gt)).mono_left
          (nhdsWithin_mono 0 hsub)
      have hev := hslope.eventually (Ioi_mem_nhds (half_lt_self hpos_b))
      have hcont_sub : Continuous (fun x : ℝ ↦ x - b) := continuous_id.sub continuous_const
      have h0 : Tendsto (fun x : ℝ ↦ x - b) (𝓝[<] b) (𝓝 0) := by
        simpa [sub_self] using (hcont_sub.tendsto b).mono_left nhdsWithin_le_nhds
      have hshift : Tendsto (fun x : ℝ ↦ x - b) (𝓝[<] b) (𝓝[<] 0) := tendsto_nhdsWithin_iff.mpr
        ⟨h0, by filter_upwards [self_mem_nhdsWithin] with x (hx : x < b) using sub_neg.mpr hx⟩
      obtain ⟨x, ⟨hx_sl, hxb⟩, hx_mem⟩ :=
        ((hshift.eventually hev).and (self_mem_nhdsWithin)).and (Ioo_mem_nhdsLT hab) |>.exists
      dsimp only [smul_eq_mul] at hx_sl; rw [show b + (x - b) = x by ring, heq] at hx_sl
      have hneg : x - b < 0 := sub_neg.mpr hxb
      have hm := mul_lt_mul_of_neg_left hx_sl hneg
      rw [← mul_assoc, mul_inv_cancel₀ hneg.ne, one_mul] at hm; nlinarith [(hlt_all x hx_mem).1]
    obtain ⟨m, hm⟩ := sin_eq_zero_iff.mp ((neuPrufer_deriv_zero_iff hν hb_gt).mp hdb)
    have hm_gt : (k : ℤ) < m := by
      by_contra! hle
      exact hb_ne_low (le_antisymm
        (hm ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hle) pi_pos.le) hb_ge)
    have hm_le : m ≤ (k : ℤ) + 1 := by
      by_contra! hgt
      linarith [pi_pos, hm,
        mul_le_mul_of_nonneg_right (show (k : ℝ) + 2 ≤ (m : ℝ) by exact_mod_cast hgt) pi_pos.le]
    have hm_eq : m = (k : ℤ) + 1 := by omega
    rw [← hm, hm_eq]; push_cast; ring
  have heq_all : ∀ k : ℕ, neuPruferEta ν (besselJDerivPosZero ν k) = (k : ℝ) * π := fun k ↦ by
    induction k with
    | zero => rw [neuPruferEta_besselJDerivPosZero_zero]; simp
    | succ k ih => exact (hstep k ih).2
  exact ⟨heq_all k, (hstep k (heq_all k)).1⟩

/-- Exact Prüfer phase evaluation `neuPruferEta ν (besselJDerivPosZero ν k) = k * π` at every
positive critical point `j'_{ν, k + 1}` (`ν > 0`, `k : ℕ`). -/
theorem neuPruferEta_besselJDerivPosZero {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    neuPruferEta ν (besselJDerivPosZero ν k) = (k : ℝ) * π :=
  (neuPruferEta_besselJDerivPosZero_aux hν k).1

/-- Strict antotonicity of the Neumann phase defect
`x ↦ Real.neuPruferEta ν x - Real.realBesselPhase ν x` on `[besselJDerivPosZero ν 0, ∞)`
for every `ν > 0`. -/
theorem strictAntiOn_neuPruferEta_sub_realBesselPhase {ν : ℝ} (hν : 0 < ν) :
    StrictAntiOn (fun x : ℝ ↦ neuPruferEta ν x - realBesselPhase ν x)
      (Ici (besselJDerivPosZero ν 0)) := by
  set a₀ := besselJDerivPosZero ν 0
  have ha₀ : ν < a₀ := lt_besselJDerivPosZero hν.le 0
  have hderiv : ∀ x ∈ Ici a₀,
      HasDerivAt (fun y : ℝ ↦ neuPruferEta ν y - realBesselPhase ν y)
        (-(√(x ^ 2 - ν ^ 2) / x * neuPruferR ν x *
          (neuPruferB ν x ^ 2 / (neuPruferA ν x ^ 2 + neuPruferB ν x ^ 2)))) x :=
    fun x (hx : a₀ ≤ x) ↦ by
      have hxn : ν < x := ha₀.trans_le hx
      exact ((hasDerivAt_neuPruferEta hν hxn).fun_sub
        (hasDerivAt_realBesselPhase hν.le hxn)).congr_deriv (by dsimp only [neuPruferOmega]; ring)
  have hanti : AntitoneOn (fun x : ℝ ↦ neuPruferEta ν x - realBesselPhase ν x) (Ici a₀) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a₀)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt) fun x hx ↦ by
        have hxn : ν < x := ha₀.trans_le (interior_subset hx)
        have hx0 : 0 < x := hν.trans hxn
        have hs_pos : 0 < x ^ 2 - ν ^ 2 := by nlinarith
        have hR : 0 ≤ neuPruferR ν x := by dsimp only [neuPruferR]; positivity
        have hN : 0 < neuPruferA ν x ^ 2 + neuPruferB ν x ^ 2 := neuPrufer_norm_sq_pos hν hxn
        linarith [show 0 ≤ √(x ^ 2 - ν ^ 2) / x * neuPruferR ν x *
          (neuPruferB ν x ^ 2 / (neuPruferA ν x ^ 2 + neuPruferB ν x ^ 2)) by positivity]
  intro x hx y hy hxy
  refine lt_of_le_of_ne (hanti hx hy hxy.le) fun heq ↦ ?_
  dsimp only at heq
  have hc_mid : (x + y) / 2 ∈ Ioo x y := ⟨by linarith, by linarith⟩
  have hconst_mid : ∀ t ∈ Icc x y,
      neuPruferEta ν t - realBesselPhase ν t = neuPruferEta ν x - realBesselPhase ν x :=
    fun t ht ↦ by
      have h1 := hanti hx (hx.trans ht.1) ht.1; have h2 := hanti (hx.trans ht.1) hy ht.2
      linarith
  have hdJ_zero : ∀ t ∈ Ioo x y, deriv (besselJ ν) t = 0 := fun t ht ↦ by
    have htn : ν < t := ha₀.trans_le (hx.trans ht.1.le)
    have ht0 : 0 < t := hν.trans htn
    have hs_pos : 0 < t ^ 2 - ν ^ 2 := by nlinarith
    have hR_pos : 0 < neuPruferR ν t := by dsimp only [neuPruferR]; positivity
    have hN_pos : 0 < neuPruferA ν t ^ 2 + neuPruferB ν t ^ 2 := neuPrufer_norm_sq_pos hν htn
    have hev : (fun z : ℝ ↦ neuPruferEta ν z - realBesselPhase ν z) =ᶠ[𝓝 t]
        fun _ ↦ neuPruferEta ν x - realBesselPhase ν x := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with z hz
      exact hconst_mid z (Ioo_subset_Icc_self hz)
    have hd1 := (hderiv t (hx.trans ht.1.le)).deriv
    rw [((hasDerivAt_const t _).congr_of_eventuallyEq hev).deriv] at hd1
    have hprod0 : (√(t ^ 2 - ν ^ 2) / t * neuPruferR ν t) *
        (neuPruferB ν t ^ 2 / (neuPruferA ν t ^ 2 + neuPruferB ν t ^ 2)) = 0 := by linarith
    have hB0 : neuPruferB ν t = 0 := sq_eq_zero_iff.mp
      ((div_eq_zero_iff.mp ((mul_eq_zero.mp hprod0).resolve_left (by positivity))).resolve_right
        hN_pos.ne')
    exact (mul_eq_zero.mp hB0).resolve_left (neg_ne_zero.mpr ht0.ne')
  have hJ_zero : ∀ t ∈ Ioo x y, besselJ ν t = 0 := fun t ht ↦ by
    have htn : ν < t := ha₀.trans_le (hx.trans ht.1.le)
    have ht0 : 0 < t := hν.trans htn
    have hev_d : deriv (besselJ ν) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with z hz using hdJ_zero z hz
    have hdd0 : deriv (deriv (besselJ ν)) t = 0 :=
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev_d).deriv
    have ho := sq_mul_deriv_deriv_besselJ_add ν ht0
    rw [hdd0, hdJ_zero t ht, mul_zero, mul_zero, zero_add, zero_add] at ho
    exact (mul_eq_zero.mp ho).resolve_left (sub_pos.mpr (by nlinarith)).ne'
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
      (rpow_pos_of_pos (half_pos (hν.trans (ha₀.trans_le (hx.trans ht₁_mem.1.le)))) ν).ne')

private lemma tendsto_mul_bdd_zero_neu {f g : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0))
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

private lemma tendsto_neuPruferA_neuPruferB_div_sqrt {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun x : ℝ ↦ neuPruferA ν x / √x -
        √(2 / π) * cos (realBesselPhase ν x - π / 4)) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ neuPruferB ν x / √x -
        √(2 / π) * sin (realBesselPhase ν x - π / 4)) atTop (𝓝 0) := by
  have hJ_lim := tendsto_sqrt_mul_besselJ_sub_hankel_real (by linarith : -1 / 2 < ν)
  have hdJ_lim := tendsto_sqrt_mul_deriv_besselJ_add_hankel_real (by linarith : -1 / 2 < ν)
  have hph_abs : Tendsto (fun x : ℝ ↦ |realBesselPhase ν x - (x - ν * π / 2)|) atTop (𝓝 0) := by
    have h := (continuous_abs.tendsto (0 : ℝ)).comp (tendsto_realBesselPhase_sub_linear hν.le)
    rw [abs_zero] at h; exact h.congr fun _ ↦ rfl
  have hpx : Tendsto (fun x : ℝ ↦ √(x ^ 2 - ν ^ 2) / x) atTop (𝓝 1) := by
    have hev : (fun x : ℝ ↦ √(x ^ 2 - ν ^ 2) / x) =ᶠ[atTop]
        fun x : ℝ ↦ √(1 - ν ^ 2 / x ^ 2) := by
      filter_upwards [eventually_gt_atTop ν] with x hx
      have hx0 : 0 < x := hν.trans hx
      rw [show 1 - ν ^ 2 / x ^ 2 = (x ^ 2 - ν ^ 2) / x ^ 2 by field_simp [hx0.ne'],
        sqrt_div (by nlinarith), sqrt_sq hx0.le]
    rw [tendsto_congr' hev]
    have h1 : Tendsto (fun x : ℝ ↦ (1 : ℝ) - ν ^ 2 / x ^ 2) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
    have hs := (continuous_sqrt.tendsto 1).comp h1; rw [sqrt_one] at hs
    exact hs.congr fun _ ↦ rfl
  have hcoef2 : Tendsto (fun x : ℝ ↦ x ^ 2 / (2 * √(x ^ 2 - ν ^ 2) ^ 3)) atTop (𝓝 0) := by
    have hev : (fun x : ℝ ↦ x ^ 2 / (2 * √(x ^ 2 - ν ^ 2) ^ 3)) =ᶠ[atTop]
        fun x : ℝ ↦ (1 / (2 * (√(x ^ 2 - ν ^ 2) / x) ^ 3)) * x⁻¹ := by
      filter_upwards [eventually_gt_atTop ν] with x hx
      have hx0 : 0 < x := hν.trans hx
      have hp0 : √(x ^ 2 - ν ^ 2) ≠ 0 := (sqrt_pos.mpr (by nlinarith)).ne'
      field_simp [hx0.ne', hp0]
    rw [tendsto_congr' hev]
    have h1 : Tendsto (fun x : ℝ ↦ (1 : ℝ) / (2 * (√(x ^ 2 - ν ^ 2) / x) ^ 3))
        atTop (𝓝 (1 / 2)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div (by simpa using (hpx.pow 3).const_mul 2) two_ne_zero
    simpa using h1.mul tendsto_inv_atTop_zero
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
  have hJ_bdd : ∀ᶠ x in atTop, |√x * besselJ ν x| ≤ √(2 / π) + 1 ∧
      |√x * deriv (besselJ ν) x| ≤ √(2 / π) + 1 := by
    filter_upwards [hJ_lim.eventually (Metric.ball_mem_nhds 0 zero_lt_one),
      hdJ_lim.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with x hx1 hx2
    rw [Real.dist_eq, sub_zero] at hx1 hx2
    have hc1 : |√(2 / π) * cos (hankelPhase ν x)| ≤ √(2 / π) := by
      rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
      exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_cos_le_one _)
    have hs1 : |√(2 / π) * sin (hankelPhase ν x)| ≤ √(2 / π) := by
      rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
      exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_sin_le_one _)
    constructor
    · have h := abs_lt.mp hx1; have hc := abs_le.mp hc1; rw [abs_le]; constructor <;> linarith
    · have h := abs_lt.mp hx2; have hs := abs_le.mp hs1; rw [abs_le]; constructor <;> linarith
  constructor
  · have ht1 := tendsto_mul_bdd_zero_neu
      (by simpa using hpx.sub_const 1 :
        Tendsto (fun x : ℝ ↦ √(x ^ 2 - ν ^ 2) / x - 1) atTop (𝓝 0))
      (hJ_bdd.mono fun _ h ↦ h.1)
    have ht2 := tendsto_mul_bdd_zero_neu hcoef2 (hJ_bdd.mono fun _ h ↦ h.2)
    have ht3 : Tendsto (fun x : ℝ ↦ √(2 / π) *
        (cos (hankelPhase ν x) - cos (realBesselPhase ν x - π / 4))) atTop (𝓝 0) := by
      simpa using hcos_shift.const_mul (√(2 / π))
    have ht_all : Tendsto (fun x : ℝ ↦
        (√(x ^ 2 - ν ^ 2) / x - 1) * (√x * besselJ ν x) +
          (√x * besselJ ν x - √(2 / π) * cos (hankelPhase ν x)) +
          √(2 / π) * (cos (hankelPhase ν x) - cos (realBesselPhase ν x - π / 4)) +
          (x ^ 2 / (2 * √(x ^ 2 - ν ^ 2) ^ 3)) * (√x * deriv (besselJ ν) x))
        atTop (𝓝 0) := by simpa using (((ht1.add hJ_lim).add ht3).add ht2)
    refine ht_all.congr' ?_
    filter_upwards [eventually_gt_atTop ν] with x hx
    have hx0 : 0 < x := hν.trans hx
    have hs0 : √x ≠ 0 := (sqrt_pos.mpr hx0).ne'
    have hp0 : √(x ^ 2 - ν ^ 2) ≠ 0 := (sqrt_pos.mpr (by nlinarith)).ne'
    dsimp only [neuPruferA]
    have hmul : (x * √x) * (2 * √(x ^ 2 - ν ^ 2) ^ 3) *
        ((√(x ^ 2 - ν ^ 2) / x - 1) * (√x * besselJ ν x) +
          (√x * besselJ ν x - √(2 / π) * cos (hankelPhase ν x)) +
          √(2 / π) * (cos (hankelPhase ν x) - cos (realBesselPhase ν x - π / 4)) +
          (x ^ 2 / (2 * √(x ^ 2 - ν ^ 2) ^ 3)) * (√x * deriv (besselJ ν) x)) =
        (x * √x) * (2 * √(x ^ 2 - ν ^ 2) ^ 3) *
          ((√(x ^ 2 - ν ^ 2) * besselJ ν x +
            x ^ 3 * deriv (besselJ ν) x / (2 * √(x ^ 2 - ν ^ 2) ^ 3)) / √x -
            √(2 / π) * cos (realBesselPhase ν x - π / 4)) := by
      field_simp [hx0.ne', hs0, hp0]
      linear_combination
        (2 * √(x ^ 2 - ν ^ 2) ^ 3 * √(x ^ 2 - ν ^ 2) * besselJ ν x +
          x ^ 3 * deriv (besselJ ν) x) * sq_sqrt hx0.le
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hx0.ne' hs0)
      (mul_ne_zero two_ne_zero (pow_ne_zero 3 hp0))) hmul
  · have ht1 : Tendsto (fun x : ℝ ↦ -(√x * deriv (besselJ ν) x +
        √(2 / π) * sin (hankelPhase ν x))) atTop (𝓝 0) := by simpa using hdJ_lim.neg
    have ht2 : Tendsto (fun x : ℝ ↦ √(2 / π) *
        (sin (hankelPhase ν x) - sin (realBesselPhase ν x - π / 4))) atTop (𝓝 0) := by
      simpa using hsin_shift.const_mul (√(2 / π))
    have ht_all : Tendsto (fun x : ℝ ↦
        -(√x * deriv (besselJ ν) x + √(2 / π) * sin (hankelPhase ν x)) +
          √(2 / π) * (sin (hankelPhase ν x) - sin (realBesselPhase ν x - π / 4)))
        atTop (𝓝 0) := by simpa using ht1.add ht2
    refine ht_all.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hs0 : √x ≠ 0 := (sqrt_pos.mpr hx).ne'
    dsimp only [neuPruferB]
    have hmul : √x *
        (-(√x * deriv (besselJ ν) x + √(2 / π) * sin (hankelPhase ν x)) +
          √(2 / π) * (sin (hankelPhase ν x) - sin (realBesselPhase ν x - π / 4))) =
        √x * (-x * deriv (besselJ ν) x / √x -
          √(2 / π) * sin (realBesselPhase ν x - π / 4)) := by
      field_simp [hs0]
      linear_combination (-deriv (besselJ ν) x) * sq_sqrt hx.le
    exact mul_left_cancel₀ hs0 hmul

private lemma tendsto_cos_sin_neuPruferEta_sub_realBesselPhase {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun x : ℝ ↦ cos (neuPruferEta ν x - realBesselPhase ν x)) atTop (𝓝 (cos (-π / 4))) ∧
      Tendsto (fun x : ℝ ↦ sin (neuPruferEta ν x - realBesselPhase ν x))
        atTop (𝓝 (sin (-π / 4))) := by
  obtain ⟨hA_scale, hB_scale⟩ := tendsto_neuPruferA_neuPruferB_div_sqrt hν
  have hr_scale : Tendsto (fun x : ℝ ↦ √(neuPruferA ν x ^ 2 + neuPruferB ν x ^ 2) / √x)
      atTop (𝓝 (√(2 / π))) := by
    have hpA := tendsto_mul_bdd_zero_neu
      (g := fun x : ℝ ↦ 2 * (√(2 / π) * cos (realBesselPhase ν x - π / 4)))
      (M := 2 * √(2 / π)) hA_scale (Eventually.of_forall fun x ↦ by
        rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg (sqrt_nonneg _), ← mul_assoc]
        exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _))
    have hpB := tendsto_mul_bdd_zero_neu
      (g := fun x : ℝ ↦ 2 * (√(2 / π) * sin (realBesselPhase ν x - π / 4)))
      (M := 2 * √(2 / π)) hB_scale (Eventually.of_forall fun x ↦ by
        rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg (sqrt_nonneg _), ← mul_assoc]
        exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _))
    have hsq : Tendsto (fun x : ℝ ↦ (neuPruferA ν x / √x) ^ 2 +
        (neuPruferB ν x / √x) ^ 2) atTop (𝓝 (2 / π)) := by
      have hz : Tendsto (fun x : ℝ ↦
          (neuPruferA ν x / √x - √(2 / π) * cos (realBesselPhase ν x - π / 4)) ^ 2 +
            (neuPruferA ν x / √x - √(2 / π) * cos (realBesselPhase ν x - π / 4)) *
              (2 * (√(2 / π) * cos (realBesselPhase ν x - π / 4))) +
            (neuPruferB ν x / √x - √(2 / π) * sin (realBesselPhase ν x - π / 4)) ^ 2 +
            (neuPruferB ν x / √x - √(2 / π) * sin (realBesselPhase ν x - π / 4)) *
              (2 * (√(2 / π) * sin (realBesselPhase ν x - π / 4))))
          atTop (𝓝 0) := by simpa using (((hA_scale.pow 2).add hpA).add (hB_scale.pow 2)).add hpB
      have hrem : Tendsto (fun x : ℝ ↦ 2 / π +
          ((neuPruferA ν x / √x - √(2 / π) * cos (realBesselPhase ν x - π / 4)) ^ 2 +
            (neuPruferA ν x / √x - √(2 / π) * cos (realBesselPhase ν x - π / 4)) *
              (2 * (√(2 / π) * cos (realBesselPhase ν x - π / 4))) +
            (neuPruferB ν x / √x - √(2 / π) * sin (realBesselPhase ν x - π / 4)) ^ 2 +
            (neuPruferB ν x / √x - √(2 / π) * sin (realBesselPhase ν x - π / 4)) *
              (2 * (√(2 / π) * sin (realBesselPhase ν x - π / 4)))))
          atTop (𝓝 (2 / π)) := by simpa using (tendsto_const_nhds (x := (2 / π : ℝ))).add hz
      refine hrem.congr' ?_
      filter_upwards with x
      have hsc : (√(2 / π) * cos (realBesselPhase ν x - π / 4)) ^ 2 +
          (√(2 / π) * sin (realBesselPhase ν x - π / 4)) ^ 2 = 2 / π := by
        rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, sq_sqrt (by positivity)]
      linear_combination -hsc
    refine ((continuous_sqrt.tendsto (2 / π)).comp hsq).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Function.comp_apply]
    have hpos : 0 < √x := sqrt_pos.mpr hx
    rw [div_pow, div_pow, ← add_div, sqrt_div (by positivity), sqrt_sq hpos.le]
  have hc2pi : √(2 / π) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  have hr_sub : Tendsto (fun x : ℝ ↦
      √(2 / π) - √(neuPruferA ν x ^ 2 + neuPruferB ν x ^ 2) / √x) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := √(2 / π))).sub hr_scale
  have hcos_diff : Tendsto (fun x : ℝ ↦
      cos (neuPruferEta ν x) - cos (realBesselPhase ν x - π / 4)) atTop (𝓝 0) := by
    have hp := tendsto_mul_bdd_zero_neu
      (g := fun x : ℝ ↦ cos (realBesselPhase ν x - π / 4)) (M := 1) hr_sub
      (Eventually.of_forall fun _ ↦ abs_cos_le_one _)
    have hdiv := (hA_scale.add hp).div hr_scale hc2pi; rw [add_zero, zero_div] at hdiv
    refine hdiv.congr' ?_; filter_upwards [eventually_gt_atTop ν] with x hx
    have hx0 : 0 < x := hν.trans hx
    have hs0 : √x ≠ 0 := (sqrt_pos.mpr hx0).ne'
    have hr0 : √(neuPruferA ν x ^ 2 + neuPruferB ν x ^ 2) ≠ 0 :=
      (sqrt_pos.mpr (neuPrufer_norm_sq_pos hν hx)).ne'
    dsimp only [Pi.div_apply]; field_simp [hs0, hr0]
    linear_combination (neuPrufer_polar_eq hν hx).1
  have hsin_diff : Tendsto (fun x : ℝ ↦
      sin (neuPruferEta ν x) - sin (realBesselPhase ν x - π / 4)) atTop (𝓝 0) := by
    have hp := tendsto_mul_bdd_zero_neu
      (g := fun x : ℝ ↦ sin (realBesselPhase ν x - π / 4)) (M := 1) hr_sub
      (Eventually.of_forall fun _ ↦ abs_sin_le_one _)
    have hdiv := (hB_scale.add hp).div hr_scale hc2pi; rw [add_zero, zero_div] at hdiv
    refine hdiv.congr' ?_; filter_upwards [eventually_gt_atTop ν] with x hx
    have hx0 : 0 < x := hν.trans hx
    have hs0 : √x ≠ 0 := (sqrt_pos.mpr hx0).ne'
    have hr0 : √(neuPruferA ν x ^ 2 + neuPruferB ν x ^ 2) ≠ 0 :=
      (sqrt_pos.mpr (neuPrufer_norm_sq_pos hν hx)).ne'
    dsimp only [Pi.div_apply]; field_simp [hs0, hr0]
    linear_combination (neuPrufer_polar_eq hν hx).2
  constructor
  · have hp1 := tendsto_mul_bdd_zero_neu (g := fun x : ℝ ↦ cos (realBesselPhase ν x)) (M := 1)
      hcos_diff (Eventually.of_forall fun _ ↦ abs_cos_le_one _)
    have hp2 := tendsto_mul_bdd_zero_neu (g := fun x : ℝ ↦ sin (realBesselPhase ν x)) (M := 1)
      hsin_diff (Eventually.of_forall fun _ ↦ abs_sin_le_one _)
    have ht : Tendsto (fun x : ℝ ↦ cos (-π / 4) +
        (cos (neuPruferEta ν x) - cos (realBesselPhase ν x - π / 4)) * cos (realBesselPhase ν x) +
        (sin (neuPruferEta ν x) - sin (realBesselPhase ν x - π / 4)) * sin (realBesselPhase ν x))
        atTop (𝓝 (cos (-π / 4))) := by
      simpa using ((tendsto_const_nhds (x := cos (-π / 4))).add hp1).add hp2
    refine ht.congr' ?_; filter_upwards with x
    have h1 := cos_sub (neuPruferEta ν x) (realBesselPhase ν x)
    have h2 : cos (-π / 4) = cos (realBesselPhase ν x - π / 4) * cos (realBesselPhase ν x) +
        sin (realBesselPhase ν x - π / 4) * sin (realBesselPhase ν x) := by
      rw [← cos_sub]; congr 1; ring
    linear_combination -h1 + h2
  · have hp1 := tendsto_mul_bdd_zero_neu (g := fun x : ℝ ↦ cos (realBesselPhase ν x)) (M := 1)
      hsin_diff (Eventually.of_forall fun _ ↦ abs_cos_le_one _)
    have hp2 := tendsto_mul_bdd_zero_neu (g := fun x : ℝ ↦ sin (realBesselPhase ν x)) (M := 1)
      hcos_diff (Eventually.of_forall fun _ ↦ abs_sin_le_one _)
    have ht : Tendsto (fun x : ℝ ↦ sin (-π / 4) +
        (sin (neuPruferEta ν x) - sin (realBesselPhase ν x - π / 4)) * cos (realBesselPhase ν x) -
        (cos (neuPruferEta ν x) - cos (realBesselPhase ν x - π / 4)) * sin (realBesselPhase ν x))
        atTop (𝓝 (sin (-π / 4))) := by
      simpa using ((tendsto_const_nhds (x := sin (-π / 4))).add hp1).sub hp2
    refine ht.congr' ?_; filter_upwards with x
    have h1 := sin_sub (neuPruferEta ν x) (realBesselPhase ν x)
    have h2 : sin (-π / 4) = sin (realBesselPhase ν x - π / 4) * cos (realBesselPhase ν x) -
        cos (realBesselPhase ν x - π / 4) * sin (realBesselPhase ν x) := by
      rw [← sin_sub]; congr 1; ring
    linear_combination -h1 + h2

private lemma neg_pi_div_two_le_neuPruferEta {ν x : ℝ} (hν : 0 < ν) (hx : ν < x) :
    -(π / 2) ≤ neuPruferEta ν x := by
  set a₀ := besselJDerivPosZero ν 0
  rcases le_or_gt a₀ x with hcase | hcase
  · rcases eq_or_lt_of_le hcase with heq | hgt
    · rw [← heq, neuPruferEta_besselJDerivPosZero_zero]; linarith [pi_pos]
    · obtain ⟨m, hm⟩ :=
        (tendsto_atTop_atTop.mp (tendsto_besselJDerivPosZero_atTop hν.le)) (x + 1)
      have hx_lt_am : x < besselJDerivPosZero ν (m + 1) := by
        linarith [hm m le_rfl, (strictMono_besselJDerivPosZero hν.le).monotone (Nat.le_succ m)]
      have hcover : ∃ k ≤ m,
          x ∈ Ioc (besselJDerivPosZero ν k) (besselJDerivPosZero ν (k + 1)) := by
        clear hm; induction m with
        | zero => exact ⟨0, le_rfl, hgt, hx_lt_am.le⟩
        | succ m ih =>
          by_cases hxm : x ≤ besselJDerivPosZero ν (m + 1)
          · rcases eq_or_lt_of_le hxm with heq1 | hlt
            · exact ⟨m, Nat.le_succ m,
                heq1.symm ▸ strictMono_besselJDerivPosZero hν.le (Nat.lt_succ_self m), hxm⟩
            · obtain ⟨k, hk, hmem⟩ := ih hlt; exact ⟨k, hk.trans (Nat.le_succ m), hmem⟩
          · exact ⟨m + 1, le_rfl, not_le.mp hxm, hx_lt_am.le⟩
      obtain ⟨k, _, hmem⟩ := hcover
      have hnn : 0 ≤ neuPruferEta ν x := by
        rcases eq_or_lt_of_le hmem.2 with heq2 | hlt
        · rw [heq2, neuPruferEta_besselJDerivPosZero hν (k + 1)]; positivity
        · exact (mul_nonneg (Nat.cast_nonneg k) pi_pos.le).trans
            ((neuPruferEta_besselJDerivPosZero_aux hν k).2 x ⟨hmem.1, hlt⟩).1.le
      linarith [pi_pos]
  · have hne : ∀ y ∈ Icc x a₀, sin (neuPruferEta ν y) ≠ -1 := fun y hy hs ↦ by
      have hyn : ν < y := hx.trans_le hy.1
      have hy0 : 0 < y := hν.trans hyn
      have hr_pos : 0 < √(neuPruferA ν y ^ 2 + neuPruferB ν y ^ 2) :=
        sqrt_pos.mpr (neuPrufer_norm_sq_pos hν hyn)
      have hv := (neuPrufer_polar_eq hν hyn).2
      change -y * deriv (besselJ ν) y =
        √(neuPruferA ν y ^ 2 + neuPruferB ν y ^ 2) * sin (neuPruferEta ν y) at hv
      rw [hs, mul_neg_one] at hv
      have hd_pos : 0 < deriv (besselJ ν) y := by nlinarith
      have hJ_pos : 0 < besselJ ν y := besselJ_pos_of_pos_of_lt_first_zero (by linarith) hy0
        (hy.2.trans_lt (besselJDerivPosZero_zero_lt_besselJOrderZero_one hν))
      have hA_pos : 0 < neuPruferA ν y := by
        have hs_pos : 0 < y ^ 2 - ν ^ 2 := by nlinarith
        dsimp only [neuPruferA]; positivity
      have hu := (neuPrufer_polar_eq hν hyn).1
      have hcos0 : cos (neuPruferEta ν y) = 0 := by
        have hcs := cos_sq_add_sin_sq (neuPruferEta ν y)
        rw [hs] at hcs; nlinarith [sq_nonneg (cos (neuPruferEta ν y))]
      rw [hcos0, mul_zero] at hu; linarith
    by_contra! hlt
    have hcont_eta : ContinuousOn (neuPruferEta ν) (Icc x a₀) := fun z hz ↦
      (hasDerivAt_neuPruferEta hν (hx.trans_le hz.1)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hcase.le hcont_eta
      ⟨hlt.le, by rw [neuPruferEta_besselJDerivPosZero_zero]; linarith [pi_pos]⟩
    exact hne c hc (by rw [hce, sin_neg, sin_pi_div_two])

private lemma neuPruferEta_sub_realBesselPhase_bddBelow {ν : ℝ} (hν : 0 < ν) :
    ∀ x ≥ besselJDerivPosZero ν 0,
      -(13 / 3 : ℝ) ≤ neuPruferEta ν x - realBesselPhase ν x := by
  let f : ℝ → ℝ := fun x ↦ neuPruferEta ν x - realBesselPhase ν x
  set a₀ := besselJDerivPosZero ν 0
  have hanti : AntitoneOn f (Ici a₀) :=
    (strictAntiOn_neuPruferEta_sub_realBesselPhase hν).antitoneOn
  let Q : ℝ → ℝ := fun x ↦
    -(3 / (4 * √(x ^ 2 - ν ^ 2)) + 7 * ν ^ 2 / (12 * √(x ^ 2 - ν ^ 2) ^ 3))
  have hQ_deriv : ∀ x > ν,
      HasDerivAt Q (√(x ^ 2 - ν ^ 2) / x * neuPruferR ν x) x := fun x hx ↦ by
    have hx0 : 0 < x := hν.trans hx
    have hs_pos : 0 < x ^ 2 - ν ^ 2 := by nlinarith
    set p : ℝ := √(x ^ 2 - ν ^ 2)
    have hp_pos : 0 < p := sqrt_pos.mpr hs_pos
    have hp_sq : p ^ 2 = x ^ 2 - ν ^ 2 := sq_sqrt hs_pos.le
    have hp_d : HasDerivAt (fun y : ℝ ↦ √(y ^ 2 - ν ^ 2)) (x / p) x :=
      hasDerivAt_sqrt_sq_sub_neu (by nlinarith)
    have ht1 : HasDerivAt (fun y : ℝ ↦ 3 / (4 * √(y ^ 2 - ν ^ 2)))
        (-(3 * x / (4 * p ^ 3))) x := by
      have hden1 : 4 * p ≠ 0 := by positivity
      refine ((hasDerivAt_const x (3 : ℝ)).fun_div (hp_d.const_mul 4) hden1).congr_deriv ?_
      change (0 * (4 * p) - 3 * (4 * (x / p))) / (4 * p) ^ 2 = -(3 * x / (4 * p ^ 3))
      field_simp [hp_pos.ne']; ring
    have ht2 : HasDerivAt (fun y : ℝ ↦ 7 * ν ^ 2 / (12 * √(y ^ 2 - ν ^ 2) ^ 3))
        (-(7 * ν ^ 2 * x / (4 * p ^ 5))) x := by
      have hden2 : 12 * p ^ 3 ≠ 0 := by positivity
      refine ((hasDerivAt_const x (7 * ν ^ 2)).fun_div
        ((hp_d.pow 3).const_mul 12) hden2).congr_deriv ?_
      change (0 * (12 * p ^ 3) - 7 * ν ^ 2 * (12 * (↑3 * p ^ (3 - 1) * (x / p)))) /
        (12 * p ^ 3) ^ 2 = -(7 * ν ^ 2 * x / (4 * p ^ 5))
      field_simp [hp_pos.ne']; ring
    refine ((ht1.fun_add ht2).neg).congr_deriv ?_
    change -(-(3 * x / (4 * p ^ 3)) + -(7 * ν ^ 2 * x / (4 * p ^ 5))) =
      p / x * (x ^ 2 * (3 * x ^ 2 + 4 * ν ^ 2) / (4 * (x ^ 2 - ν ^ 2) ^ 3))
    rw [show (x ^ 2 - ν ^ 2) ^ 3 = p ^ 6 by rw [← hp_sq]; ring]
    have hmul : (4 * x * p ^ 5) *
        (-(-(3 * x / (4 * p ^ 3)) + -(7 * ν ^ 2 * x / (4 * p ^ 5)))) =
        (4 * x * p ^ 5) *
          (p / x * (x ^ 2 * (3 * x ^ 2 + 4 * ν ^ 2) / (4 * p ^ 6))) := by
      field_simp [hx0.ne', hp_pos.ne']; linear_combination 3 * hp_sq
    have hc_pos : 0 < 4 * x * p ^ 5 := by positivity
    exact mul_left_cancel₀ hc_pos.ne' hmul
  have hf_add_Q_mono : MonotoneOn (fun x : ℝ ↦ f x + Q x) (Ioi ν) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
      (fun x hx ↦ (((hasDerivAt_neuPruferEta hν hx).fun_sub
        (hasDerivAt_realBesselPhase hν.le hx)).fun_add
        (hQ_deriv x hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (((hasDerivAt_neuPruferEta hν (interior_subset hx)).fun_sub
        (hasDerivAt_realBesselPhase hν.le (interior_subset hx))).fun_add
        (hQ_deriv x (interior_subset hx))).hasDerivWithinAt) fun x hx ↦ ?_
    have hxn : ν < x := interior_subset hx
    have hx0 : 0 < x := hν.trans hxn
    have hs_pos : 0 < x ^ 2 - ν ^ 2 := by nlinarith
    have hR : 0 ≤ neuPruferR ν x := by dsimp only [neuPruferR]; positivity
    have hN : 0 < neuPruferA ν x ^ 2 + neuPruferB ν x ^ 2 := neuPrufer_norm_sq_pos hν hxn
    rw [show neuPruferOmega ν x - √(x ^ 2 - ν ^ 2) / x +
        √(x ^ 2 - ν ^ 2) / x * neuPruferR ν x =
        (√(x ^ 2 - ν ^ 2) / x * neuPruferR ν x) *
          (1 - neuPruferB ν x ^ 2 / (neuPruferA ν x ^ 2 + neuPruferB ν x ^ 2)) by
      dsimp only [neuPruferOmega]; ring]
    exact mul_nonneg (by positivity)
      (sub_nonneg.mpr ((div_le_one hN).mpr (by linarith [sq_nonneg (neuPruferA ν x)])))
  set p₁ : ℝ := max 1 (ν ^ (2 / 3 : ℝ))
  have hp₁_ge1 : 1 ≤ p₁ := le_max_left _ _
  have hp₁_ge_u : ν ^ (2 / 3 : ℝ) ≤ p₁ := le_max_right _ _
  have hp₁_pos : 0 < p₁ := zero_lt_one.trans_le hp₁_ge1
  set x₁ : ℝ := √(ν ^ 2 + p₁ ^ 2)
  have hx₁_gt : ν < x₁ := by
    calc ν = √(ν ^ 2) := (sqrt_sq hν.le).symm
      _ < √(ν ^ 2 + p₁ ^ 2) :=
        sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (sq_pos_of_pos hp₁_pos))
  have hp_x₁ : √(x₁ ^ 2 - ν ^ 2) = p₁ := by
    dsimp only [x₁]; rw [sq_sqrt (by positivity), add_sub_cancel_left, sqrt_sq hp₁_pos.le]
  have hQ_x₁ : -4 / 3 ≤ Q x₁ := by
    dsimp only [Q]; rw [hp_x₁]
    have h1 : 3 / (4 * p₁) ≤ 3 / 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h2 : 7 * ν ^ 2 / (12 * p₁ ^ 3) ≤ 7 / 12 := by
      have hc : (ν ^ (2 / 3 : ℝ)) ^ 3 = ν ^ 2 := by rw [← rpow_natCast, ← rpow_mul hν.le]; norm_num
      have hcube : ν ^ 2 ≤ p₁ ^ 3 := hc ▸ pow_le_pow_left₀ (rpow_nonneg hν.le _) hp₁_ge_u 3
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hth_x₁ : realBesselPhase ν x₁ ≤ 1 := by
    by_cases hν1 : 1 ≤ ν
    · have hp₁_eq : p₁ = ν ^ (2 / 3 : ℝ) := max_eq_right (one_le_rpow hν1 (by norm_num))
      have hp₁_cube : p₁ ^ 3 = ν ^ 2 := by
        rw [hp₁_eq, ← rpow_natCast, ← rpow_mul hν.le]; norm_num
      have hle : realBesselPhase ν x₁ ≤ 1 / 3 :=
        (realBesselPhase_le_sqrt_pow_three_div hν hx₁_gt.le).trans_eq (by
          rw [hp_x₁, hp₁_cube]; field_simp [hν.ne'])
      linarith
    · push Not at hν1
      have hp₁_eq : p₁ = 1 := max_eq_left (rpow_le_one hν.le hν1.le (by norm_num))
      rw [realBesselPhase_of_ge hν.le hx₁_gt.le, hp_x₁, hp₁_eq]
      linarith [mul_nonneg hν.le (arccos_nonneg (ν / x₁))]
  have heta_x₁ : -(π / 2) ≤ neuPruferEta ν x₁ := neg_pi_div_two_le_neuPruferEta hν hx₁_gt
  have hf_lower : ∀ x ≥ x₁, -(13 / 3 : ℝ) ≤ f x := fun x hx ↦ by
    have hxn : ν < x := hx₁_gt.trans_le hx
    have hs : 0 < x ^ 2 - ν ^ 2 := by nlinarith
    have hQ_neg : Q x ≤ 0 := by
      dsimp only [Q]
      linarith [show 0 ≤ 3 / (4 * √(x ^ 2 - ν ^ 2)) +
        7 * ν ^ 2 / (12 * √(x ^ 2 - ν ^ 2) ^ 3) by positivity]
    have hfx₁ : -(π / 2 + 1) ≤ f x₁ := by dsimp only [f]; linarith
    linarith [hf_add_Q_mono hx₁_gt hxn hx, pi_lt_four]
  intro x hx
  by_cases hmx : max a₀ x₁ ≤ x
  · exact hf_lower x ((le_max_right a₀ x₁).trans hmx)
  · exact (hf_lower (max a₀ x₁) (le_max_right a₀ x₁)).trans
      (hanti hx (le_max_left a₀ x₁) (not_le.mp hmx).le)

/-- Exact asymptotic limit `lim_{x → ∞} (neuPruferEta ν x - realBesselPhase ν x) = -π / 4`
for every positive real order `ν > 0`. -/
theorem tendsto_neuPruferEta_sub_realBesselPhase {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun x : ℝ ↦ neuPruferEta ν x - realBesselPhase ν x) atTop (𝓝 (-π / 4)) := by
  let f : ℝ → ℝ := fun x ↦ neuPruferEta ν x - realBesselPhase ν x
  set a₀ := besselJDerivPosZero ν 0
  have hanti : AntitoneOn f (Ici a₀) :=
    (strictAntiOn_neuPruferEta_sub_realBesselPhase hν).antitoneOn
  have hf_lower := neuPruferEta_sub_realBesselPhase_bddBelow hν
  have hbdd : BddBelow (f '' Ici a₀) :=
    ⟨-(13 / 3 : ℝ), by rintro _ ⟨x, hx, rfl⟩; exact hf_lower x hx⟩
  let L : ℝ := sInf (f '' Ici a₀)
  have hlim_L : Tendsto f atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hne_set : (f '' Ici a₀).Nonempty := ⟨f a₀, ⟨a₀, le_rfl, rfl⟩⟩
    obtain ⟨_, ⟨X, hX, rfl⟩, hXL⟩ := exists_lt_of_csInf_lt hne_set (by linarith : L < L + ε)
    refine ⟨X, fun x hx ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hanti hX (hX.trans hx) hx, csInf_le hbdd ⟨x, hX.trans hx, rfl⟩]
  have hL_upper : L ≤ 0 := (csInf_le hbdd ⟨a₀, le_rfl, rfl⟩).trans (by
    dsimp only [f]; rw [neuPruferEta_besselJDerivPosZero_zero]
    linarith [realBesselPhase_nonneg ν a₀])
  have hL_lower : -(13 / 3 : ℝ) ≤ L :=
    ge_of_tendsto hlim_L (by filter_upwards [eventually_ge_atTop a₀] with x hx using hf_lower x hx)
  obtain ⟨hcos_lim, hsin_lim⟩ := tendsto_cos_sin_neuPruferEta_sub_realBesselPhase hν
  have hcos_L : cos L = cos (-π / 4) :=
    tendsto_nhds_unique ((continuous_cos.tendsto L).comp hlim_L) hcos_lim
  have hsin_L : sin L = sin (-π / 4) :=
    tendsto_nhds_unique ((continuous_sin.tendsto L).comp hlim_L) hsin_lim
  have hcos_diff : cos (L + π / 4) = 1 := by
    rw [show L + π / 4 = L - (-π / 4) by ring, cos_sub, hcos_L, hsin_L, ← sq, ← sq,
      cos_sq_add_sin_sq]
  have hsin_half : sin ((L + π / 4) / 2) = 0 := by
    have hd := cos_two_mul ((L + π / 4) / 2)
    rw [show 2 * ((L + π / 4) / 2) = L + π / 4 by ring, hcos_diff] at hd
    nlinarith [cos_sq_add_sin_sq ((L + π / 4) / 2)]
  obtain ⟨m, hm⟩ := sin_eq_zero_iff.mp hsin_half
  have hLm : L = -π / 4 + 2 * (m : ℝ) * π := by linarith
  have hm0 : m = 0 := by
    by_contra hm_ne
    rcases lt_or_gt_of_ne hm_ne with hm_neg | hm_pos
    · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm_neg
      linarith [pi_gt_three, show L ≤ -π / 4 - 2 * π by nlinarith [pi_pos]]
    · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      linarith [pi_gt_three, show 7 * π / 4 ≤ L by nlinarith [pi_pos]]
  rw [hm0, Int.cast_zero, mul_zero, zero_mul, add_zero] at hLm
  rwa [hLm] at hlim_L

end Real

end
