/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Topology.Bases

/-!
# Weak-Type Local Sobolev Inequality via Vitali Covering and Hedberg Optimization

Proves the first half of Saloff-Coste's abstract metric-measure-space theorem: from local volume
doubling, relative volume lower decay of dimension `ν > 2`, and a local `(1, 1)`-Poincaré
inequality on balls, derives the Vitali weak-type `(1, 1)` estimate for the truncated dyadic
Hardy–Littlewood maximal function, Hedberg's pointwise oscillation bound, and the weak-type
`(1, ν/(ν - 1))` local Sobolev inequality with explicit constant dependence on
`(ν, C_D, C_rel, C_P)`, together with the smooth `C^∞` ramp `mazyaRamp` and its explicit
derivative bound `|deriv mazyaRamp t| ≤ 8`.

## Main declarations

* `mazyaRamp`, `abs_deriv_mazyaRamp_le`: smooth `C^∞` transition ramp `ℝ → ℝ` with explicit
  derivative bound `|deriv mazyaRamp t| ≤ 8`.
* `dyadicMaximal`: truncated dyadic Hardy–Littlewood maximal function on balls `B(x, R / 2^k)`.
* `measure_ball_inter_lt_dyadicMaximal_le`: Vitali weak-type `(1, 1)` bound for `dyadicMaximal`.
* `pointwise_abs_le_dyadicMaximal_of_poincare`: Hedberg pointwise estimate from local
  `(1, 1)`-Poincaré and relative volume decay.
* `weakSobolevConst`, `weak_sobolev_one_of_poincare`: weak-type `(1, ν/(ν - 1))` Sobolev
  inequality.

## References

* Zhen Qiu, Youde Wang, Jun Yang, *Gradient estimates for $p$-Laplacian equation with cubic
  polynomial nonlinearity on Riemannian manifolds*, arXiv:2603.00933 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace TauCeti.Manifold

/-! ### 1. Smooth ramp for Maz'ya truncation -/

section SmoothRamp

/-- Smooth `C^∞` transition ramp `ℝ → ℝ` vanishing on `(-∞, 0]`, equal to `1` on `[1, ∞)`,
with `0 ≤ mazyaRamp t ≤ 1` and explicit derivative bound `|deriv mazyaRamp t| ≤ 8`. -/
def mazyaRamp (t : ℝ) : ℝ :=
  Real.smoothTransition t

theorem mazyaRamp_def (t : ℝ) : mazyaRamp t = Real.smoothTransition t := rfl

@[simp]
theorem mazyaRamp_zero : mazyaRamp 0 = 0 := Real.smoothTransition.zero

@[simp]
theorem mazyaRamp_one : mazyaRamp 1 = 1 := Real.smoothTransition.one

theorem mazyaRamp_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : mazyaRamp t = 0 :=
  Real.smoothTransition.zero_of_nonpos ht

theorem mazyaRamp_one_of_one_le {t : ℝ} (ht : 1 ≤ t) : mazyaRamp t = 1 :=
  Real.smoothTransition.one_of_one_le ht

theorem mazyaRamp_nonneg (t : ℝ) : 0 ≤ mazyaRamp t :=
  Real.smoothTransition.nonneg t

theorem mazyaRamp_le_one (t : ℝ) : mazyaRamp t ≤ 1 :=
  Real.smoothTransition.le_one t

theorem mazyaRamp_contDiff {n : ℕ∞} : ContDiff ℝ n mazyaRamp :=
  Real.smoothTransition.contDiff

theorem mazyaRamp_deriv_eq_zero_of_notMem_Ioo {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) :
    deriv mazyaRamp t = 0 := by
  by_cases h0 : t < 0
  · have hev : mazyaRamp =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds h0) fun _ hs ↦ mazyaRamp_zero_of_nonpos hs.le
    rw [hev.deriv_eq, deriv_const]
  · by_cases h1 : 1 < t
    · have hev : mazyaRamp =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds h1) fun _ hs ↦ mazyaRamp_one_of_one_le hs.le
      rw [hev.deriv_eq, deriv_const]
    · have hcase : t = 0 ∨ t = 1 := by
        push Not at h0 h1; by_contra hne; push Not at hne
        exact ht ⟨lt_of_le_of_ne h0 hne.1.symm, lt_of_le_of_ne h1 hne.2⟩
      have hcd : Continuous (deriv mazyaRamp) :=
        (mazyaRamp_contDiff (n := 1)).continuous_deriv le_rfl
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      rcases hcase with rfl | rfl
      · have hval : ∀ n : ℕ, deriv mazyaRamp (-(((n : ℝ) + 1)⁻¹)) = 0 := fun n ↦ by
          have hev : mazyaRamp =ᶠ[𝓝 (-(((n : ℝ) + 1)⁻¹))] fun _ ↦ (0 : ℝ) :=
            Filter.eventually_of_mem (Iio_mem_nhds (neg_lt_zero.mpr (by positivity)))
              fun _ hs ↦ mazyaRamp_zero_of_nonpos hs.le
          rw [hev.deriv_eq, deriv_const]
        exact tendsto_nhds_unique (hcd.continuousAt.tendsto.comp (by simpa using hinv.neg))
          (by simpa only [Function.comp_def, hval] using
            (tendsto_const_nhds (f := atTop) (x := (0 : ℝ))))
      · have hval : ∀ n : ℕ, deriv mazyaRamp (1 + ((n : ℝ) + 1)⁻¹) = 0 := fun n ↦ by
          have hgt : (1 : ℝ) < 1 + ((n : ℝ) + 1)⁻¹ :=
            lt_add_of_pos_right 1 (by positivity)
          have hev : mazyaRamp =ᶠ[𝓝 (1 + ((n : ℝ) + 1)⁻¹)] fun _ ↦ (1 : ℝ) :=
            Filter.eventually_of_mem (Ioi_mem_nhds hgt)
              fun _ hs ↦ mazyaRamp_one_of_one_le hs.le
          rw [hev.deriv_eq, deriv_const]
        exact tendsto_nhds_unique
          (hcd.continuousAt.tendsto.comp
            (by simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv))
          (by simpa only [Function.comp_def, hval] using
            (tendsto_const_nhds (f := atTop) (x := (0 : ℝ))))

private theorem expNegInvGlue_hasDerivAt_pos {s : ℝ} (hs : 0 < s) :
    HasDerivAt expNegInvGlue (Real.exp (-s⁻¹) * s⁻¹ ^ 2) s := by
  have hev : expNegInvGlue =ᶠ[𝓝 s] fun u : ℝ ↦ Real.exp (-u⁻¹) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hs) fun u hu ↦ by simp [expNegInvGlue, not_le.mpr hu]
  have h1 : HasDerivAt (fun u : ℝ ↦ -u⁻¹) (s⁻¹ ^ 2) s := by
    convert (hasDerivAt_inv hs.ne').neg using 1; rw [neg_neg, inv_pow]
  exact h1.exp.congr_of_eventuallyEq hev

/-- Explicit derivative bound `|deriv mazyaRamp t| ≤ 8` for all `t : ℝ`. -/
theorem abs_deriv_mazyaRamp_le (t : ℝ) : |deriv mazyaRamp t| ≤ 8 := by
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · rcases ht with ⟨ht0, ht1⟩
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    let a := Real.exp (-t⁻¹); let b := Real.exp (-(1 - t)⁻¹)
    have hda : HasDerivAt expNegInvGlue (a * t⁻¹ ^ 2) t := expNegInvGlue_hasDerivAt_pos ht0
    have hdb : HasDerivAt (fun u : ℝ ↦ expNegInvGlue (1 - u)) (-(b * (1 - t)⁻¹ ^ 2)) t := by
      have hcomp : HasDerivAt (fun u : ℝ ↦ expNegInvGlue (1 - u))
          (Real.exp (-(1 - t)⁻¹) * (1 - t)⁻¹ ^ 2 * (0 - 1)) t :=
        (expNegInvGlue_hasDerivAt_pos h1t).comp t
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
      convert hcomp using 1; dsimp only [b]; ring
    have hnum : expNegInvGlue t = a := by simp [expNegInvGlue, not_le.mpr ht0, a]
    have hnum' : expNegInvGlue (1 - t) = b := by simp [expNegInvGlue, not_le.mpr h1t, b]
    have hdiv : HasDerivAt mazyaRamp
        (((a * t⁻¹ ^ 2) * (a + b) - a * (a * t⁻¹ ^ 2 + -(b * (1 - t)⁻¹ ^ 2))) /
          (a + b) ^ 2) t := by
      have hq : HasDerivAt mazyaRamp
          ((a * t⁻¹ ^ 2 * (expNegInvGlue t + expNegInvGlue (1 - t)) -
            expNegInvGlue t * (a * t⁻¹ ^ 2 + -(b * (1 - t)⁻¹ ^ 2))) /
            (expNegInvGlue t + expNegInvGlue (1 - t)) ^ 2) t :=
        hda.div (hda.add hdb) (by
          change expNegInvGlue t + expNegInvGlue (1 - t) ≠ 0
          rw [hnum, hnum']; exact (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne')
      rwa [hnum, hnum'] at hq
    have hderiv_eq : deriv mazyaRamp t = (a * b / (a + b) ^ 2) * (t⁻¹ ^ 2 + (1 - t)⁻¹ ^ 2) := by
      rw [hdiv.deriv]; ring
    have hkey : ∀ u : ℝ, 0 < u → u < 1 →
        Real.exp (-u⁻¹) * Real.exp (-(1 - u)⁻¹) /
            (Real.exp (-u⁻¹) + Real.exp (-(1 - u)⁻¹)) ^ 2 * u⁻¹ ^ 2 ≤ 4 := by
      intro u hu0 hu1
      have h1u : 0 < 1 - u := sub_pos.mpr hu1
      let A := Real.exp (-u⁻¹); let B := Real.exp (-(1 - u)⁻¹)
      have hA : 0 < A := Real.exp_pos _; have hB : 0 < B := Real.exp_pos _
      by_cases hu_half : u ≤ 1 / 2
      · have hB_ge : Real.exp (-2) ≤ B := Real.exp_le_exp.mpr <| by
          have : (1 - u)⁻¹ ≤ 2 := (inv_le_comm₀ h1u zero_lt_two).mpr (by linarith)
          linarith
        have hAB_le : A * B / (A + B) ^ 2 ≤ A / B := by
          rw [div_le_div_iff₀ (pow_pos (add_pos hA hB) 2) hB]; nlinarith [sq_nonneg A]
        have hu_inv_ge : 2 ≤ u⁻¹ := (le_inv_comm₀ zero_lt_two hu0).mpr (by linarith)
        have hpoly : u⁻¹ ^ 2 * A ≤ 4 * Real.exp (-2) := by
          have hexp_ge : 1 + (u⁻¹ - 2) + (u⁻¹ - 2) ^ 2 / 2 ≤ Real.exp (u⁻¹ - 2) := by
            have := Real.sum_le_exp_of_nonneg (show 0 ≤ u⁻¹ - 2 by linarith) 3
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
              pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
              Nat.factorial_two, Nat.cast_ofNat] at this
            linarith
          have heq : A = Real.exp (-2) * (Real.exp (u⁻¹ - 2))⁻¹ := by
            dsimp only [A]; rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
          rw [heq]
          calc u⁻¹ ^ 2 * (Real.exp (-2) * (Real.exp (u⁻¹ - 2))⁻¹)
              = (u⁻¹ ^ 2 * (Real.exp (u⁻¹ - 2))⁻¹) * Real.exp (-2) := by ring
            _ ≤ 4 * Real.exp (-2) := mul_le_mul_of_nonneg_right
                ((mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by nlinarith)) (Real.exp_pos _).le
        calc A * B / (A + B) ^ 2 * u⁻¹ ^ 2 ≤ (u⁻¹ ^ 2 * A) / B := by
              have hmul := mul_le_mul_of_nonneg_right hAB_le (sq_nonneg u⁻¹)
              linarith [show (A / B) * u⁻¹ ^ 2 = (u⁻¹ ^ 2 * A) / B by ring]
          _ ≤ (4 * Real.exp (-2)) / Real.exp (-2) :=
              div_le_div₀ (by positivity) hpoly (Real.exp_pos _) hB_ge
          _ = 4 := mul_div_cancel_right₀ 4 (Real.exp_pos _).ne'
      · push Not at hu_half
        have hamgm : A * B / (A + B) ^ 2 ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (pow_pos (add_pos hA hB) 2) (by norm_num : (0 : ℝ) < 4)]
          nlinarith [sq_nonneg (A - B)]
        have hu_inv_le : u⁻¹ ≤ 2 := (inv_le_comm₀ hu0 zero_lt_two).mpr (by linarith)
        have hu_sq : u⁻¹ ^ 2 ≤ 4 := by nlinarith [inv_nonneg.mpr hu0.le]
        exact (mul_le_mul hamgm hu_sq (sq_nonneg _) (by norm_num)).trans (by norm_num)
    have hnn : 0 ≤ deriv mazyaRamp t := by rw [hderiv_eq]; positivity
    rw [abs_of_nonneg hnn, hderiv_eq, mul_add]
    have h2 : a * b / (a + b) ^ 2 * (1 - t)⁻¹ ^ 2 ≤ 4 := by
      have hsym := hkey (1 - t) h1t (by linarith)
      rw [show 1 - (1 - t) = t by ring] at hsym
      convert hsym using 1; dsimp only [a, b]; ring
    linarith [hkey t ht0 ht1]
  · rw [mazyaRamp_deriv_eq_zero_of_notMem_Ioo ht, abs_zero]; norm_num

end SmoothRamp

/-! ### 2. Truncated dyadic Hardy–Littlewood maximal function and Vitali weak-type `(1, 1)` bound -/

section DyadicMaximal

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Truncated dyadic Hardy–Littlewood maximal function at scale `R > 0`:
`dyadicMaximal μ f R x = ⨆ k : ℕ, (μ (ball x (R / 2 ^ k)))⁻¹ * ∫⁻ y in ball x (R / 2 ^ k), f y ∂μ`.
-/
def dyadicMaximal (μ : Measure X) (f : X → ℝ≥0∞) (R : ℝ) (x : X) : ℝ≥0∞ :=
  ⨆ k : ℕ, (μ (Metric.ball x (R / 2 ^ k)))⁻¹ * ∫⁻ y in Metric.ball x (R / 2 ^ k), f y ∂μ

theorem dyadicMaximal_def (μ : Measure X) (f : X → ℝ≥0∞) (R : ℝ) (x : X) :
    dyadicMaximal μ f R x =
      ⨆ k : ℕ, (μ (Metric.ball x (R / 2 ^ k)))⁻¹ * ∫⁻ y in Metric.ball x (R / 2 ^ k), f y ∂μ :=
  rfl

theorem ball_average_le_dyadicMaximal (μ : Measure X) (f : X → ℝ≥0∞) (R : ℝ) (x : X) (k : ℕ) :
    (μ (Metric.ball x (R / 2 ^ k)))⁻¹ * ∫⁻ y in Metric.ball x (R / 2 ^ k), f y ∂μ ≤
      dyadicMaximal μ f R x :=
  le_iSup (fun n : ℕ ↦ (μ (Metric.ball x (R / 2 ^ n)))⁻¹ *
    ∫⁻ y in Metric.ball x (R / 2 ^ n), f y ∂μ) k

theorem lt_dyadicMaximal_iff (μ : Measure X) (f : X → ℝ≥0∞) (R : ℝ) (x : X) (c : ℝ≥0∞) :
    c < dyadicMaximal μ f R x ↔
      ∃ k : ℕ, c < (μ (Metric.ball x (R / 2 ^ k)))⁻¹ *
        ∫⁻ y in Metric.ball x (R / 2 ^ k), f y ∂μ :=
  lt_iSup_iff

/-- **Vitali weak-type `(1, 1)` bound** for the truncated dyadic maximal function under local
doubling on `B(o, 2R)`: for every `t > 0` (`t ≠ ⊤`),
`μ {x ∈ B(o, R) | t < dyadicMaximal μ f R x} ≤ ENNReal.ofReal (C_D ^ 3) * t⁻¹ * ∫⁻_{B(o, 2R)} f`.
-/
theorem measure_ball_inter_lt_dyadicMaximal_le [SecondCountableTopology X] [BorelSpace X]
    {μ : Measure X} {o : X} {R C_D : ℝ} (hR : 0 < R) (hCD : 1 ≤ C_D)
    (hball_fin : ∀ y ∈ Metric.ball o (2 * R), ∀ r > 0, r ≤ 2 * R →
      0 < μ (Metric.ball y r) ∧ μ (Metric.ball y r) < ⊤)
    (hdoub : ∀ y ∈ Metric.ball o (2 * R), ∀ r > 0, r ≤ R →
      μ (Metric.ball y (2 * r)) ≤ ENNReal.ofReal C_D * μ (Metric.ball y r))
    (f : X → ℝ≥0∞) {t : ℝ≥0∞} (ht0 : 0 < t) (htt : t ≠ ⊤) :
    μ {x ∈ Metric.ball o R | t < dyadicMaximal μ f R x} ≤
      ENNReal.ofReal (C_D ^ 3) * t⁻¹ * ∫⁻ y in Metric.ball o (2 * R), f y ∂μ := by
  let E : Set X := {x ∈ Metric.ball o R | t < dyadicMaximal μ f R x}
  have hCD_nn : 0 ≤ C_D := zero_le_one.trans hCD
  have hex_k : ∀ x ∈ E, ∃ k : ℕ, t < (μ (Metric.ball x (R / 2 ^ k)))⁻¹ *
      ∫⁻ y in Metric.ball x (R / 2 ^ k), f y ∂μ := fun x hx ↦ (lt_dyadicMaximal_iff ..).mp hx.2
  classical
  let rad : X → ℝ := fun x ↦ if hx : x ∈ E then R / 2 ^ (hex_k x hx).choose else 0
  have hrad_pos : ∀ x ∈ E, 0 < rad x := fun x hx ↦ by simp only [rad, hx, ↓reduceDIte]; positivity
  have hrad_spec : ∀ x ∈ E,
      t * μ (Metric.ball x (rad x)) ≤ ∫⁻ y in Metric.ball x (rad x), f y ∂μ := fun x hx ↦ by
    have hr_eq : rad x = R / 2 ^ (hex_k x hx).choose := by simp only [rad, hx, ↓reduceDIte]
    rw [hr_eq]
    have hle_R : R / 2 ^ (hex_k x hx).choose ≤ R :=
      div_le_self hR.le (by exact_mod_cast Nat.one_le_two_pow)
    have hfin := hball_fin x (Metric.ball_subset_ball (by linarith) hx.1)
      (R / 2 ^ (hex_k x hx).choose) (by positivity) (by linarith)
    have hmul := mul_le_mul_of_nonneg_left (hex_k x hx).choose_spec.le
      (bot_le : (0 : ℝ≥0∞) ≤ μ (Metric.ball x (R / 2 ^ (hex_k x hx).choose)))
    rwa [← mul_assoc, ENNReal.mul_inv_cancel hfin.1.ne' hfin.2.ne, one_mul, mul_comm] at hmul
  suffices hmul : t * μ E ≤ ENNReal.ofReal (C_D ^ 3) * ∫⁻ y in Metric.ball o (2 * R), f y ∂μ by
    calc μ E = t⁻¹ * (t * μ E) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel ht0.ne' htt, one_mul]
      _ ≤ t⁻¹ * (ENNReal.ofReal (C_D ^ 3) * ∫⁻ y in Metric.ball o (2 * R), f y ∂μ) :=
          mul_le_mul_of_nonneg_left hmul bot_le
      _ = ENNReal.ofReal (C_D ^ 3) * t⁻¹ * ∫⁻ y in Metric.ball o (2 * R), f y ∂μ := by ring
  by_cases h0 : ∃ x ∈ E, t * μ (Metric.ball x R) ≤ ∫⁻ y in Metric.ball x R, f y ∂μ
  · rcases h0 with ⟨x₀, hx₀E, hx₀_est⟩
    have hE_sub : E ⊆ Metric.ball x₀ (2 * R) := fun y hy ↦ mem_ball.mpr <| by
      linarith [dist_triangle y o x₀, mem_ball.mp hy.1, mem_ball'.mp hx₀E.1]
    have hbx₀_sub : Metric.ball x₀ R ⊆ Metric.ball o (2 * R) := fun y hy ↦ mem_ball.mpr <| by
      linarith [dist_triangle y x₀ o, mem_ball.mp hy, mem_ball.mp hx₀E.1]
    have hC13 : C_D ≤ C_D ^ 3 := by nlinarith [sq_nonneg (C_D - 1)]
    calc t * μ E ≤ t * μ (Metric.ball x₀ (2 * R)) :=
          mul_le_mul_of_nonneg_left (measure_mono hE_sub) bot_le
      _ ≤ t * (ENNReal.ofReal C_D * μ (Metric.ball x₀ R)) :=
          mul_le_mul_of_nonneg_left
            (hdoub x₀ (Metric.ball_subset_ball (by linarith) hx₀E.1) R hR le_rfl) bot_le
      _ = ENNReal.ofReal C_D * (t * μ (Metric.ball x₀ R)) := by ring
      _ ≤ ENNReal.ofReal C_D * ∫⁻ y in Metric.ball x₀ R, f y ∂μ :=
          mul_le_mul_of_nonneg_left hx₀_est bot_le
      _ ≤ ENNReal.ofReal (C_D ^ 3) * ∫⁻ y in Metric.ball o (2 * R), f y ∂μ :=
          mul_le_mul (ENNReal.ofReal_le_ofReal hC13) (lintegral_mono_set hbx₀_sub) bot_le bot_le
  · push Not at h0
    have hrad_half : ∀ x ∈ E, rad x ≤ R / 2 := fun x hx ↦ by
      have hk_ne : (hex_k x hx).choose ≠ 0 := fun hk0 ↦ by
        have hspec := hrad_spec x hx
        simp only [rad, hx, ↓reduceDIte, hk0, pow_zero, div_one] at hspec
        exact (h0 x hx).not_ge hspec
      simp only [rad, hx, ↓reduceDIte]
      have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ (hex_k x hx).choose := by
        calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (hex_k x hx).choose :=
            pow_le_pow_right₀ one_le_two (Nat.one_le_iff_ne_zero.mpr hk_ne)
      exact div_le_div_of_nonneg_left hR.le zero_lt_two h2le
    obtain ⟨U, hUE, hU_disj, hU_cov⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_ball E id rad (R / 2) hrad_half 4
        (by norm_num)
    have hU_count : U.Countable :=
      hU_disj.countable_of_isOpen (fun _ _ ↦ Metric.isOpen_ball) fun y hy ↦
        ⟨y, Metric.mem_ball_self (hrad_pos y (hUE hy))⟩
    have hE_cov : E ⊆ ⋃ y ∈ U, Metric.ball y (4 * rad y) := fun x hx ↦ by
      obtain ⟨y, hyU, hy_sub⟩ := hU_cov x hx
      exact mem_biUnion hyU (hy_sub (Metric.mem_ball_self (hrad_pos x hx)))
    have hdoub4 : ∀ y ∈ U, μ (Metric.ball y (4 * rad y)) ≤
        ENNReal.ofReal (C_D ^ 3) * μ (Metric.ball y (rad y)) := fun y hy ↦ by
      have hy2R : y ∈ Metric.ball o (2 * R) := Metric.ball_subset_ball (by linarith) (hUE hy).1
      have hC23 : C_D ^ 2 ≤ C_D ^ 3 := by nlinarith [sq_nonneg C_D]
      calc μ (Metric.ball y (4 * rad y)) = μ (Metric.ball y (2 * (2 * rad y))) := by ring_nf
        _ ≤ ENNReal.ofReal C_D * μ (Metric.ball y (2 * rad y)) :=
            hdoub y hy2R (2 * rad y) (by linarith [hrad_pos y (hUE hy)])
              (by linarith [hrad_half y (hUE hy)])
        _ ≤ ENNReal.ofReal C_D * (ENNReal.ofReal C_D * μ (Metric.ball y (rad y))) :=
            mul_le_mul_of_nonneg_left
              (hdoub y hy2R (rad y) (hrad_pos y (hUE hy)) (by linarith [hrad_half y (hUE hy)]))
              bot_le
        _ = ENNReal.ofReal (C_D ^ 2) * μ (Metric.ball y (rad y)) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hCD_nn, sq]
        _ ≤ ENNReal.ofReal (C_D ^ 3) * μ (Metric.ball y (rad y)) :=
            mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hC23) bot_le
    have hballs_sub : (⋃ y ∈ U, Metric.ball y (rad y)) ⊆ Metric.ball o (2 * R) :=
      iUnion₂_subset fun y hy z hz ↦ mem_ball.mpr <| by
        linarith [dist_triangle z y o, mem_ball.mp hz, mem_ball.mp (hUE hy).1, hrad_half y (hUE hy)]
    calc t * μ E ≤ t * μ (⋃ y ∈ U, Metric.ball y (4 * rad y)) :=
          mul_le_mul_of_nonneg_left (measure_mono hE_cov) bot_le
      _ ≤ t * ∑' y : U, μ (Metric.ball y.val (4 * rad y.val)) := by
          refine mul_le_mul_of_nonneg_left ?_ bot_le
          have : Countable U := hU_count.to_subtype
          rw [biUnion_eq_iUnion]; exact measure_iUnion_le _
      _ = ∑' y : U, t * μ (Metric.ball y.val (4 * rad y.val)) := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' y : U, ENNReal.ofReal (C_D ^ 3) * (t * μ (Metric.ball y.val (rad y.val))) :=
          tsum_le_tsum fun y ↦
            (mul_le_mul_of_nonneg_left (hdoub4 y.val y.property) bot_le).trans_eq (by ring)
      _ ≤ ∑' y : U, ENNReal.ofReal (C_D ^ 3) * ∫⁻ z in Metric.ball y.val (rad y.val), f z ∂μ :=
          tsum_le_tsum fun y ↦ mul_le_mul_of_nonneg_left (hrad_spec y.val (hUE y.property)) bot_le
      _ = ENNReal.ofReal (C_D ^ 3) * ∑' y : U, ∫⁻ z in Metric.ball y.val (rad y.val), f z ∂μ :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (C_D ^ 3) * ∫⁻ z in ⋃ y ∈ U, Metric.ball y (rad y), f z ∂μ := by
          congr 1
          exact (lintegral_biUnion (μ := μ) (f := f) (s := fun y ↦ Metric.ball y (rad y))
            hU_count (fun _ _ ↦ Metric.isOpen_ball.measurableSet) hU_disj).symm
      _ ≤ ENNReal.ofReal (C_D ^ 3) * ∫⁻ z in Metric.ball o (2 * R), f z ∂μ :=
          mul_le_mul_of_nonneg_left (lintegral_mono_set hballs_sub) bot_le

end DyadicMaximal

/-! ### 3. Dyadic telescoping, Hedberg optimization, and weak-type `(1, ν/(ν - 1))` Sobolev -/

section WeakSobolev

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem ball_avg_tendsto_of_continuous {μ : Measure X} {o : X} {R : ℝ} (hR : 0 < R)
    (hball_fin : ∀ y ∈ Metric.ball o (2 * R), ∀ r > 0, r ≤ 2 * R →
      0 < μ (Metric.ball y r) ∧ μ (Metric.ball y r) < ⊤)
    {u : X → ℝ} (hu_cont : Continuous u) (hu_int : IntegrableOn u (Metric.ball o (2 * R)) μ)
    {x : X} (hx : x ∈ Metric.ball o R) :
    Tendsto (fun k : ℕ ↦ (μ.real (Metric.ball x (R / 2 ^ (k + 1))))⁻¹ *
        ∫ y in Metric.ball x (R / 2 ^ (k + 1)), u y ∂μ) atTop (𝓝 (u x)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (hu_cont.continuousAt (x := x)) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (R / δ)
  refine ⟨N, fun k hk ↦ ?_⟩
  set r : ℝ := R / 2 ^ (k + 1)
  have hr_pos : 0 < r := by positivity
  have hr_lt_δ : r < δ := by
    have h2pow : (k + 1 : ℝ) < (2 : ℝ) ^ (k + 1) := by
      exact_mod_cast Nat.lt_two_pow_self (n := k + 1)
    have h1 : R / δ < (2 : ℝ) ^ (k + 1) := by linarith [show (N : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
    rw [div_lt_iff₀ hδ_pos] at h1
    rw [show r = R / 2 ^ (k + 1) from rfl, div_lt_iff₀ (by positivity)]; linarith
  have hr_le_R : r ≤ R := div_le_self hR.le (by exact_mod_cast Nat.one_le_two_pow)
  have hfin := hball_fin x (Metric.ball_subset_ball (by linarith) hx) r hr_pos (by linarith)
  have hV_pos : 0 < μ.real (Metric.ball x r) := ENNReal.toReal_pos hfin.1.ne' hfin.2.ne
  have hB_sub : Metric.ball x r ⊆ Metric.ball o (2 * R) := fun y hy ↦ mem_ball.mpr <| by
    linarith [dist_triangle y x o, mem_ball.mp hy, mem_ball.mp hx]
  have hint_B := hu_int.mono_set hB_sub
  have hint_c : IntegrableOn (fun _ : X ↦ u x) (Metric.ball x r) μ := integrableOn_const hfin.2.ne
  have hdiff : (μ.real (Metric.ball x r))⁻¹ * ∫ y in Metric.ball x r, u y ∂μ - u x =
      (μ.real (Metric.ball x r))⁻¹ * ∫ y in Metric.ball x r, (u y - u x) ∂μ := by
    rw [integral_sub hint_B hint_c, setIntegral_const, smul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hV_pos.ne', one_mul]
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (inv_pos.mpr hV_pos)]
  have hle_int : |∫ y in Metric.ball x r, (u y - u x) ∂μ| ≤ μ.real (Metric.ball x r) * (ε / 2) := by
    calc |∫ y in Metric.ball x r, (u y - u x) ∂μ|
        ≤ ∫ y in Metric.ball x r, |u y - u x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ in Metric.ball x r, (ε / 2) ∂μ :=
          setIntegral_mono_on (hint_B.sub hint_c).abs (integrableOn_const hfin.2.ne)
            Metric.isOpen_ball.measurableSet fun y hy ↦ by
              have hlt := hδ (lt_trans (mem_ball.mp hy) hr_lt_δ)
              rw [Real.dist_eq] at hlt; exact hlt.le
      _ = μ.real (Metric.ball x r) * (ε / 2) := by rw [setIntegral_const, smul_eq_mul]
  calc (μ.real (Metric.ball x r))⁻¹ * |∫ y in Metric.ball x r, (u y - u x) ∂μ|
      ≤ (μ.real (Metric.ball x r))⁻¹ * (μ.real (Metric.ball x r) * (ε / 2)) :=
        mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr hV_pos.le)
    _ = ε / 2 := by rw [← mul_assoc, inv_mul_cancel₀ hV_pos.ne', one_mul]
    _ < ε := half_lt_self hε

private theorem hedberg_split_bound {ν A B : ℝ} (hν : 2 < ν) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {x : ℝ} (hx0 : x ≤ A)
    (hx : ∀ N : ℕ, 1 ≤ N → x ≤ A * (2 : ℝ) ^ (-(N : ℝ)) + B * (2 : ℝ) ^ ((ν - 1) * (N : ℝ))) :
    x ≤ (2 ^ ν + 1) * A ^ ((ν - 1) / ν) * B ^ (1 / ν) := by
  have hν_pos : 0 < ν := by linarith
  have hν1_pos : 0 < ν - 1 := by linarith
  rcases hA.eq_or_lt with rfl | hApos
  · simpa [Real.zero_rpow (div_pos hν1_pos hν_pos).ne'] using hx0
  rcases hB.eq_or_lt with rfl | hBpos
  · have hlim : Tendsto (fun N : ℕ ↦ A * (2 : ℝ) ^ (-(N : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ ((1 / 2 : ℝ) ^ N)) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have heq : (fun N : ℕ ↦ A * (2 : ℝ) ^ (-(N : ℝ))) = fun N : ℕ ↦ A * (1 / 2 : ℝ) ^ N := by
        ext N; rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div, inv_pow]
      rw [heq]; simpa only [mul_zero] using h1.const_mul A
    rw [Real.zero_rpow (div_pos one_pos hν_pos).ne', mul_zero]
    exact ge_of_tendsto hlim
      (by filter_upwards [eventually_ge_atTop 1] with N hN; simpa using hx N hN)
  · by_cases hAB : A ≤ B
    · have h2 : A ≤ A ^ ((ν - 1) / ν) * B ^ (1 / ν) := by
        calc A = A ^ ((ν - 1) / ν + 1 / ν) := by
                rw [show (ν - 1) / ν + 1 / ν = 1 by field_simp; ring, Real.rpow_one]
          _ = A ^ ((ν - 1) / ν) * A ^ (1 / ν) := Real.rpow_add hApos _ _
          _ ≤ A ^ ((ν - 1) / ν) * B ^ (1 / ν) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hApos.le hAB (by positivity)) (Real.rpow_nonneg hApos.le _)
      have h2ν : (1 : ℝ) ≤ 2 ^ ν + 1 := by linarith [Real.rpow_pos_of_pos zero_lt_two ν]
      exact (hx0.trans h2).trans ((le_mul_of_one_le_left (by positivity) h2ν).trans_eq (by ring))
    · push Not at hAB
      set s : ℝ := Real.log ((A / B) ^ (1 / ν)) / Real.log 2
      have hs_pos : 0 < s := div_pos
        (Real.log_pos (Real.one_lt_rpow ((one_lt_div hBpos).mpr hAB) (by positivity)))
        (Real.log_pos one_lt_two)
      set N : ℕ := Nat.ceil s
      have h2s : (2 : ℝ) ^ s = (A / B) ^ (1 / ν) := by
        rw [Real.rpow_def_of_pos zero_lt_two,
          show Real.log 2 * s = Real.log ((A / B) ^ (1 / ν)) from
            mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne', Real.exp_log (by positivity)]
      have hterm1 : A * (2 : ℝ) ^ (-(N : ℝ)) ≤ A ^ ((ν - 1) / ν) * B ^ (1 / ν) := by
        calc A * (2 : ℝ) ^ (-(N : ℝ)) ≤ A * (2 : ℝ) ^ (-s) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (Nat.le_ceil s))) hApos.le
          _ = A * ((A / B) ^ (1 / ν))⁻¹ := by rw [Real.rpow_neg zero_le_two, h2s]
          _ = (A ^ (1 : ℝ) * A ^ (-(1 / ν))) * B ^ (1 / ν) := by
              rw [Real.div_rpow hApos.le hBpos.le, inv_div, div_eq_mul_inv,
                ← Real.rpow_neg hApos.le, Real.rpow_one]; ring
          _ = A ^ ((ν - 1) / ν) * B ^ (1 / ν) := by
              rw [← Real.rpow_add hApos, show (1 : ℝ) + -(1 / ν) = (ν - 1) / ν by field_simp; ring]
      have hterm2 : B * (2 : ℝ) ^ ((ν - 1) * (N : ℝ)) ≤
          2 ^ ν * (A ^ ((ν - 1) / ν) * B ^ (1 / ν)) := by
        have h2s_pow : (2 : ℝ) ^ ((ν - 1) * s) = (A / B) ^ ((ν - 1) / ν) := by
          rw [mul_comm, Real.rpow_mul zero_le_two, h2s,
            ← Real.rpow_mul (div_nonneg hApos.le hBpos.le)]; congr 1; ring
        calc B * (2 : ℝ) ^ ((ν - 1) * (N : ℝ))
            ≤ B * (2 : ℝ) ^ ((ν - 1) * (s + 1)) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le one_le_two
                (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one hs_pos.le).le hν1_pos.le)) hBpos.le
          _ = (2 : ℝ) ^ (ν - 1) * (B * (2 : ℝ) ^ ((ν - 1) * s)) := by
              rw [mul_add, mul_one, Real.rpow_add zero_lt_two]; ring
          _ = (2 : ℝ) ^ (ν - 1) * (A ^ ((ν - 1) / ν) * B ^ (1 / ν)) := by
              rw [h2s_pow, Real.div_rpow hApos.le hBpos.le, div_eq_mul_inv,
                ← Real.rpow_neg hBpos.le]
              congr 1
              calc B * (A ^ ((ν - 1) / ν) * B ^ (-((ν - 1) / ν)))
                  = A ^ ((ν - 1) / ν) * (B ^ (1 : ℝ) * B ^ (-((ν - 1) / ν))) := by
                    rw [Real.rpow_one]; ring
                _ = A ^ ((ν - 1) / ν) * B ^ (1 / ν) := by
                    rw [← Real.rpow_add hBpos,
                      show (1 : ℝ) + -((ν - 1) / ν) = 1 / ν by field_simp; ring]
          _ ≤ 2 ^ ν * (A ^ ((ν - 1) / ν) * B ^ (1 / ν)) := mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) (by positivity)
      exact ((hx N (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hs_pos).ne')).trans
        (add_le_add hterm1 hterm2)).trans_eq (by ring)

omit [MeasurableSpace X] [BorelSpace X] in
private theorem indicator_ball_two_eq_of_supp {β : Type*} [Zero β] {o : X} {R : ℝ} (hR : 0 < R)
    {f : X → β} (hf : ∀ x, x ∉ Metric.ball o R → f x = 0) :
    (Metric.ball o (2 * R)).indicator f = (Metric.ball o R).indicator f := by
  ext y; by_cases hy : y ∈ Metric.ball o R
  · rw [indicator_of_mem (Metric.ball_subset_ball (by linarith) hy), indicator_of_mem hy]
  · by_cases hy2 : y ∈ Metric.ball o (2 * R)
    · rw [indicator_of_mem hy2, indicator_of_notMem hy, hf y hy]
    · rw [indicator_of_notMem hy2, indicator_of_notMem hy]

/-- **Hedberg pointwise estimate** from local doubling, relative volume lower decay of dimension
`ν > 2`, and a local `(1, 1)`-Poincaré inequality on balls: for continuous `u` and nonnegative
`g` supported in `B(o, R)` (vanishing outside `B(o, R)`), at every `x ∈ B(o, R)` where
`dyadicMaximal μ (ENNReal.ofReal ∘ g) R x ≠ ⊤`:
`|u x| ≤ C_rel * 2^ν * (U / V) + C_H * R * (G / V)^(1/ν) * m^((ν - 1)/ν)`
where `U = ∫_{B(o, R)} |u|`, `G = ∫_{B(o, R)} g`, `V = μ.real (B(o, R))`, and
`m = (dyadicMaximal μ (ofReal ∘ g) R x).toReal`. -/
theorem pointwise_abs_le_dyadicMaximal_of_poincare
    {μ : Measure X} {o : X} {R ν C_D C_rel C_P : ℝ}
    (hR : 0 < R) (hν : 2 < ν) (hCD : 1 ≤ C_D) (hCrel : 0 < C_rel) (hCP : 0 < C_P)
    (hV_pos : 0 < μ (Metric.ball o R)) (hV_lt : μ (Metric.ball o R) < ⊤)
    (hball_fin : ∀ y ∈ Metric.ball o (2 * R), ∀ r > 0, r ≤ 2 * R →
      0 < μ (Metric.ball y r) ∧ μ (Metric.ball y r) < ⊤)
    (hdoub : ∀ y ∈ Metric.ball o (2 * R), ∀ r > 0, r ≤ R →
      μ (Metric.ball y (2 * r)) ≤ ENNReal.ofReal C_D * μ (Metric.ball y r))
    (hrel : ∀ x ∈ Metric.ball o R, ∀ r > 0, r ≤ R →
      μ (Metric.ball o R) ≤ ENNReal.ofReal (C_rel * (R / r) ^ ν) * μ (Metric.ball x r))
    {u g : X → ℝ} (hu_cont : Continuous u) (hu_supp : ∀ x, x ∉ Metric.ball o R → u x = 0)
    (hu_int : IntegrableOn u (Metric.ball o R) μ)
    (hg_nn : ∀ x, 0 ≤ g x) (hg_supp : ∀ x, x ∉ Metric.ball o R → g x = 0)
    (hg_int : IntegrableOn g (Metric.ball o R) μ)
    (hpoinc : ∀ y ∈ Metric.ball o R, ∀ r > 0, r ≤ R / 2 →
      ∫⁻ z in Metric.ball y r,
        ENNReal.ofReal |u z - (μ.real (Metric.ball y r))⁻¹ * ∫ w in Metric.ball y r, u w ∂μ| ∂μ ≤
        ENNReal.ofReal (C_P * r) * ∫⁻ z in Metric.ball y (2 * r), ENNReal.ofReal (g z) ∂μ)
    {x : X} (hx : x ∈ Metric.ball o R)
    (hm_fin : dyadicMaximal μ (fun y ↦ ENNReal.ofReal (g y)) R x ≠ ⊤) :
    let V := μ.real (Metric.ball o R)
    let U := ∫ y in Metric.ball o R, |u y| ∂μ
    let G := ∫ y in Metric.ball o R, g y ∂μ
    let m := (dyadicMaximal μ (fun y ↦ ENNReal.ofReal (g y)) R x).toReal
    |u x| ≤ C_rel * (2 : ℝ) ^ ν * (U / V) +
      (2 ^ ν + 1) * (C_D + 1) * C_P * C_D * (C_rel * 2 ^ ν) ^ (1 / ν) *
        R * (G / V) ^ (1 / ν) * m ^ ((ν - 1) / ν) := by
  intro V U G m
  have hCD_pos : 0 < C_D := lt_of_lt_of_le zero_lt_one hCD
  have hν_pos : 0 < ν := by linarith
  have hν1_pos : 0 < ν - 1 := by linarith
  have hV_real_pos : 0 < V := ENNReal.toReal_pos hV_pos.ne' hV_lt.ne
  have hU_nn : 0 ≤ U := setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ abs_nonneg _
  have hG_nn : 0 ≤ G := setIntegral_nonneg Metric.isOpen_ball.measurableSet fun y _ ↦ hg_nn y
  have hm_nn : 0 ≤ m := ENNReal.toReal_nonneg
  have hu_int2R : IntegrableOn u (Metric.ball o (2 * R)) μ := by
    rw [← integrable_indicator_iff Metric.isOpen_ball.measurableSet,
      indicator_ball_two_eq_of_supp hR hu_supp,
      integrable_indicator_iff Metric.isOpen_ball.measurableSet]; exact hu_int
  have hG_eq : ∫⁻ y in Metric.ball o (2 * R), ENNReal.ofReal (g y) ∂μ = ENNReal.ofReal G := by
    rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
      indicator_ball_two_eq_of_supp hR (fun y hy ↦ by simp [hg_supp y hy]),
      lintegral_indicator Metric.isOpen_ball.measurableSet,
      ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)]
  let r : ℕ → ℝ := fun k ↦ R / 2 ^ (k + 1)
  let a : ℕ → ℝ := fun k ↦ (μ.real (Metric.ball x (r k)))⁻¹ * ∫ y in Metric.ball x (r k), u y ∂μ
  have hr_pos : ∀ k, 0 < r k := fun k ↦ by dsimp only [r]; positivity
  have hr_le : ∀ k, r k ≤ R / 2 := fun k ↦ div_le_div_of_nonneg_left hR.le zero_lt_two
    ((pow_one 2).symm.trans_le (pow_le_pow_right₀ one_le_two (by omega)))
  have hx2R : x ∈ Metric.ball o (2 * R) := Metric.ball_subset_ball (by linarith) hx
  have hball_k : ∀ k, 0 < μ (Metric.ball x (r k)) ∧ μ (Metric.ball x (r k)) < ⊤ :=
    fun k ↦ hball_fin x hx2R (r k) (hr_pos k) (by linarith [hr_le k])
  have hball_2k : ∀ k, 0 < μ (Metric.ball x (2 * r k)) ∧ μ (Metric.ball x (2 * r k)) < ⊤ :=
    fun k ↦ hball_fin x hx2R (2 * r k) (by linarith [hr_pos k]) (by linarith [hr_le k])
  have h2rk_eq : ∀ k, 2 * r k = R / 2 ^ k := fun k ↦ by dsimp only [r]; rw [pow_succ]; field_simp
  have hinv_rel : ∀ ρ > 0, ρ ≤ R → (μ.real (Metric.ball x ρ))⁻¹ ≤ C_rel * (R / ρ) ^ ν / V := by
    intro ρ hρ hρR
    have hfin := hball_fin x hx2R ρ hρ (by linarith)
    have hμ_pos : 0 < μ.real (Metric.ball x ρ) := ENNReal.toReal_pos hfin.1.ne' hfin.2.ne
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.2.ne)
      (hrel x hx ρ hρ hρR)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
    rw [le_div_iff₀ hV_real_pos, mul_comm, ← div_eq_mul_inv, div_le_iff₀ hμ_pos]
    exact h1
  have hsub2R : ∀ ρ > 0, ρ ≤ R → Metric.ball x ρ ⊆ Metric.ball o (2 * R) := fun ρ _ hρR y hy ↦
    mem_ball.mpr <| by linarith [dist_triangle y x o, mem_ball.mp hy, mem_ball.mp hx]
  have ha0 : |a 0| ≤ C_rel * (2 : ℝ) ^ ν * (U / V) := by
    have hμ0_pos : 0 < μ.real (Metric.ball x (r 0)) :=
      ENNReal.toReal_pos (hball_k 0).1.ne' (hball_k 0).2.ne
    have hinv_le : (μ.real (Metric.ball x (r 0)))⁻¹ ≤ C_rel * (2 : ℝ) ^ ν / V := by
      have h := hinv_rel (r 0) (hr_pos 0) (by linarith [hr_le 0])
      rwa [show R / r 0 = 2 by dsimp only [r]; simp; field_simp] at h
    have hint_le : |∫ y in Metric.ball x (r 0), u y ∂μ| ≤ U := by
      have hU2 : ∫ y in Metric.ball o (2 * R), |u y| ∂μ = U := by
        rw [← integral_indicator Metric.isOpen_ball.measurableSet,
          indicator_ball_two_eq_of_supp hR (fun y hy ↦ by simp [hu_supp y hy]),
          integral_indicator Metric.isOpen_ball.measurableSet]
      exact (abs_integral_le_integral_abs.trans
        (setIntegral_mono_set hu_int2R.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
          (Eventually.of_forall (hsub2R (r 0) (hr_pos 0) (by linarith [hr_le 0]))))).trans_eq hU2
    calc |a 0| = (μ.real (Metric.ball x (r 0)))⁻¹ * |∫ y in Metric.ball x (r 0), u y ∂μ| := by
          dsimp only [a]; rw [abs_mul, abs_of_pos (inv_pos.mpr hμ0_pos)]
      _ ≤ (C_rel * (2 : ℝ) ^ ν / V) * U := mul_le_mul hinv_le hint_le (abs_nonneg _) (by positivity)
      _ = C_rel * (2 : ℝ) ^ ν * (U / V) := by ring
  have hstep : ∀ k : ℕ, |a (k + 1) - a k| ≤
      (C_D + 1) * C_P * C_D * r k *
        ((μ (Metric.ball x (2 * r k)))⁻¹ *
          ∫⁻ z in Metric.ball x (2 * r k), ENNReal.ofReal (g z) ∂μ).toReal := fun k ↦ by
    have hBsub : Metric.ball x (r (k + 1)) ⊆ Metric.ball x (r k) := Metric.ball_subset_ball <| by
      dsimp only [r]; rw [pow_succ]; exact div_le_div_of_nonneg_left hR.le (by positivity)
        (by linarith [show (0 : ℝ) < (2 : ℝ) ^ (k + 1) by positivity])
    have hμk1_pos : 0 < μ.real (Metric.ball x (r (k + 1))) :=
      ENNReal.toReal_pos (hball_k (k + 1)).1.ne' (hball_k (k + 1)).2.ne
    have hμ2k_pos : 0 < μ.real (Metric.ball x (2 * r k)) :=
      ENNReal.toReal_pos (hball_2k k).1.ne' (hball_2k k).2.ne
    have hB1_sub := hsub2R (r (k + 1)) (hr_pos (k + 1)) (by linarith [hr_le (k + 1)])
    have hdiff : a (k + 1) - a k = (μ.real (Metric.ball x (r (k + 1))))⁻¹ *
        ∫ y in Metric.ball x (r (k + 1)), (u y - a k) ∂μ := by
      dsimp only [a]
      rw [integral_sub (hu_int2R.mono_set hB1_sub) (integrableOn_const (hball_k (k + 1)).2.ne),
        setIntegral_const, smul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hμk1_pos.ne', one_mul]
    have hdoub_real : μ.real (Metric.ball x (2 * r k)) ≤
        C_D ^ 2 * μ.real (Metric.ball x (r (k + 1))) := by
      have hdoub_k1 : μ (Metric.ball x (r k)) ≤
          ENNReal.ofReal C_D * μ (Metric.ball x (r (k + 1))) := by
        rw [show r k = 2 * r (k + 1) by dsimp only [r]; rw [pow_succ (2 : ℝ) (k + 1)]; field_simp]
        exact hdoub x hx2R (r (k + 1)) (hr_pos (k + 1)) (by linarith [hr_le (k + 1)])
      have h1 : μ (Metric.ball x (2 * r k)) ≤
          ENNReal.ofReal (C_D ^ 2) * μ (Metric.ball x (r (k + 1))) := by
        calc μ (Metric.ball x (2 * r k)) ≤ ENNReal.ofReal C_D * μ (Metric.ball x (r k)) :=
              hdoub x hx2R (r k) (hr_pos k) (by linarith [hr_le k])
          _ ≤ ENNReal.ofReal C_D * (ENNReal.ofReal C_D * μ (Metric.ball x (r (k + 1)))) :=
              mul_le_mul_of_nonneg_left hdoub_k1 bot_le
          _ = ENNReal.ofReal (C_D ^ 2) * μ (Metric.ball x (r (k + 1))) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul hCD_pos.le, sq]
      have h2 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hball_k (k + 1)).2.ne) h1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg C_D)] at h2
    have hB2k_sub := hsub2R (2 * r k) (by linarith [hr_pos k]) (by linarith [hr_le k])
    have hg_fin : ∫⁻ z in Metric.ball x (2 * r k), ENNReal.ofReal (g z) ∂μ ≠ ⊤ :=
      ne_of_lt ((lintegral_mono_set hB2k_sub).trans_lt (hG_eq ▸ ENNReal.ofReal_lt_top))
    have hint_diff : IntegrableOn (fun y ↦ |u y - a k|) (Metric.ball x (r k)) μ :=
      ((hu_int2R.mono_set (hsub2R (r k) (hr_pos k) (by linarith [hr_le k]))).sub
        (integrableOn_const (hball_k k).2.ne)).abs
    set Ik : ℝ := (∫⁻ z in Metric.ball x (2 * r k), ENNReal.ofReal (g z) ∂μ).toReal
    have hP_real : ∫ y in Metric.ball x (r k), |u y - a k| ∂μ ≤ C_P * r k * Ik := by
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg_fin)
        (hpoinc x hx (r k) (hr_pos k) (hr_le k))
      rwa [← ofReal_integral_eq_lintegral_ofReal hint_diff (ae_of_all _ fun _ ↦ abs_nonneg _),
        ENNReal.toReal_ofReal
          (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ abs_nonneg _),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
    have hratio : μ.real (Metric.ball x (2 * r k)) * (μ.real (Metric.ball x (r (k + 1))))⁻¹ ≤
        C_D ^ 2 := (mul_inv_le_iff₀ hμk1_pos).mpr hdoub_real
    have havg_toReal : ((μ (Metric.ball x (2 * r k)))⁻¹ *
        ∫⁻ z in Metric.ball x (2 * r k), ENNReal.ofReal (g z) ∂μ).toReal =
        (μ.real (Metric.ball x (2 * r k)))⁻¹ * Ik := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv]; rfl
    calc |a (k + 1) - a k|
        ≤ (μ.real (Metric.ball x (r (k + 1))))⁻¹ * ∫ y in Metric.ball x (r k), |u y - a k| ∂μ := by
          rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hμk1_pos)]
          exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans
            (setIntegral_mono_set hint_diff (ae_of_all _ fun _ ↦ abs_nonneg _)
              (Eventually.of_forall hBsub))) (inv_nonneg.mpr hμk1_pos.le)
      _ ≤ (μ.real (Metric.ball x (r (k + 1))))⁻¹ * (C_P * r k * Ik) :=
          mul_le_mul_of_nonneg_left hP_real (inv_nonneg.mpr hμk1_pos.le)
      _ = (μ.real (Metric.ball x (2 * r k)) * (μ.real (Metric.ball x (r (k + 1))))⁻¹) *
            C_P * r k * ((μ.real (Metric.ball x (2 * r k)))⁻¹ * Ik) := by
          rw [show (μ.real (Metric.ball x (2 * r k)) * (μ.real (Metric.ball x (r (k + 1))))⁻¹) *
              C_P * r k * ((μ.real (Metric.ball x (2 * r k)))⁻¹ * Ik) =
              (μ.real (Metric.ball x (2 * r k)) * (μ.real (Metric.ball x (2 * r k)))⁻¹) *
              ((μ.real (Metric.ball x (r (k + 1))))⁻¹ * (C_P * r k * Ik)) by ring,
            mul_inv_cancel₀ hμ2k_pos.ne', one_mul]
      _ ≤ C_D ^ 2 * C_P * r k * ((μ.real (Metric.ball x (2 * r k)))⁻¹ * Ik) := by gcongr
      _ ≤ (C_D + 1) * C_P * C_D * r k *
            ((μ (Metric.ball x (2 * r k)))⁻¹ *
              ∫⁻ z in Metric.ball x (2 * r k), ENNReal.ofReal (g z) ∂μ).toReal := by
          rw [havg_toReal]
          have hnn : 0 ≤ C_P * r k * ((μ.real (Metric.ball x (2 * r k)))⁻¹ * Ik) := by
            have := hr_pos k; positivity
          linarith [mul_le_mul_of_nonneg_right (show C_D ^ 2 ≤ (C_D + 1) * C_D by nlinarith) hnn]
  set K₀ : ℝ := (C_D + 1) * C_P * C_D * R
  have hK₀_nn : 0 ≤ K₀ := by positivity
  have hstep_m : ∀ k : ℕ, |a (k + 1) - a k| ≤ K₀ * m * (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    have htoReal : ((μ (Metric.ball x (2 * r k)))⁻¹ *
        ∫⁻ z in Metric.ball x (2 * r k), ENNReal.ofReal (g z) ∂μ).toReal ≤ m :=
      ENNReal.toReal_mono hm_fin (by rw [h2rk_eq k]; exact ball_average_le_dyadicMaximal ..)
    exact ((hstep k).trans (mul_le_mul_of_nonneg_left htoReal
      (by have := hr_pos k; positivity))).trans_eq
      (by dsimp only [K₀, r]; rw [one_div, inv_pow]; ring)
  have hstep_G : ∀ k : ℕ, |a (k + 1) - a k| ≤
      K₀ * C_rel * (G / V) * (2 : ℝ) ^ ((ν - 1) * (k : ℝ)) := fun k ↦ by
    have hinv_le : (μ.real (Metric.ball x (2 * r k)))⁻¹ ≤ C_rel * ((2 : ℝ) ^ k) ^ ν / V := by
      have h := hinv_rel (2 * r k) (by linarith [hr_pos k]) (by linarith [hr_le k])
      rwa [show R / (2 * r k) = (2 : ℝ) ^ k by rw [h2rk_eq k]; field_simp] at h
    have hB2k_sub := hsub2R (2 * r k) (by linarith [hr_pos k]) (by linarith [hr_le k])
    have hint_g : (∫⁻ z in Metric.ball x (2 * r k), ENNReal.ofReal (g z) ∂μ).toReal ≤ G := by
      simpa [ENNReal.toReal_ofReal hG_nn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((lintegral_mono_set hB2k_sub).trans_eq hG_eq)
    have havg_le : ((μ (Metric.ball x (2 * r k)))⁻¹ *
        ∫⁻ z in Metric.ball x (2 * r k), ENNReal.ofReal (g z) ∂μ).toReal ≤
        C_rel * ((2 : ℝ) ^ k) ^ ν * (G / V) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv]
      exact (mul_le_mul hinv_le hint_g ENNReal.toReal_nonneg (by positivity)).trans_eq (by ring)
    have hpow_eq : r k * ((2 : ℝ) ^ k) ^ ν ≤ R * (2 : ℝ) ^ ((ν - 1) * (k : ℝ)) := by
      have h1 : ((2 : ℝ) ^ k) ^ ν = (2 : ℝ) ^ (ν * (k : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two, mul_comm]
      have hsub : (2 : ℝ) ^ (ν * (k : ℝ)) / (2 : ℝ) ^ (k : ℝ) = (2 : ℝ) ^ ((ν - 1) * (k : ℝ)) := by
        rw [← Real.rpow_sub zero_lt_two]; congr 1; ring
      dsimp only [r]; rw [h1, pow_succ', ← Real.rpow_natCast (2 : ℝ) k]
      have hpos : (2 : ℝ) ^ (k : ℝ) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
      have h3 : R / (2 * (2 : ℝ) ^ (k : ℝ)) * (2 : ℝ) ^ (ν * (k : ℝ)) =
          (1 / 2) * (R * (2 : ℝ) ^ ((ν - 1) * (k : ℝ))) := by
        rw [div_mul_eq_mul_div, ← hsub]; field_simp
      rw [h3]; linarith [show 0 ≤ R * (2 : ℝ) ^ ((ν - 1) * (k : ℝ)) by positivity]
    calc |a (k + 1) - a k|
        ≤ (C_D + 1) * C_P * C_D * (C_rel * (G / V)) * (r k * ((2 : ℝ) ^ k) ^ ν) :=
          ((hstep k).trans (mul_le_mul_of_nonneg_left havg_le
            (by have := hr_pos k; positivity))).trans_eq (by ring)
      _ ≤ (C_D + 1) * C_P * C_D * (C_rel * (G / V)) * (R * (2 : ℝ) ^ ((ν - 1) * (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow_eq (by positivity)
      _ = K₀ * C_rel * (G / V) * (2 : ℝ) ^ ((ν - 1) * (k : ℝ)) := by dsimp only [K₀]; ring
  have htelesc_sum : ∀ N : ℕ, |u x - a 0| ≤
      ∑ k ∈ Finset.range N, |a (k + 1) - a k| + K₀ * m * (2 : ℝ) ^ (-(N : ℝ)) := fun N ↦ by
    have hlim := ((ball_avg_tendsto_of_continuous hR hball_fin hu_cont hu_int2R hx).sub
      (tendsto_const_nhds (x := a 0))).abs
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop N] with M hNM
    have habs : |a M - a 0| ≤ ∑ k ∈ Finset.range M, |a (k + 1) - a k| := by
      rw [← Finset.sum_range_sub a M]; exact Finset.abs_sum_le_sum_abs _ _
    have hsplit := (Finset.sum_range_add_sum_Ico (fun k ↦ |a (k + 1) - a k|) hNM).symm
    have htail : ∑ k ∈ Finset.Ico N M, |a (k + 1) - a k| ≤ K₀ * m * (2 : ℝ) ^ (-(N : ℝ)) := by
      calc ∑ k ∈ Finset.Ico N M, |a (k + 1) - a k|
          ≤ K₀ * m * ∑ k ∈ Finset.Ico N M, (1 / 2 : ℝ) ^ (k + 1) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hstep_m k
        _ ≤ K₀ * m * (2 : ℝ) ^ (-(N : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hgeo : ∑ k ∈ Finset.Ico N M, (1 / 2 : ℝ) ^ (k + 1) =
                (1 / 2 : ℝ) ^ N - (1 / 2 : ℝ) ^ M := by
              trans -(∑ k ∈ Finset.Ico N M, ((1 / 2 : ℝ) ^ (k + 1) - (1 / 2 : ℝ) ^ k))
              · rw [← Finset.sum_neg_distrib]
                exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
              · rw [Finset.sum_Ico_sub (fun k ↦ (1 / 2 : ℝ) ^ k) hNM, neg_sub]
            rw [hgeo, Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div, inv_pow]
            linarith [pow_nonneg (show (0 : ℝ) ≤ 2⁻¹ by norm_num) M]
    linarith [habs, hsplit, htail]
  have hboundN : ∀ N : ℕ, 1 ≤ N →
      |u x - a 0| ≤ K₀ * m * (2 : ℝ) ^ (-(N : ℝ)) +
        K₀ * C_rel * (G / V) * (2 : ℝ) ^ ((ν - 1) * (N : ℝ)) := fun N _ ↦ by
    set q : ℝ := (2 : ℝ) ^ (ν - 1)
    have hq_gt2 : 2 < q :=
      (Real.rpow_one 2).symm.trans_lt (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith))
    have hsum_q : ∑ k ∈ Finset.range N, q ^ k ≤ q ^ N := by
      rw [geom_sum_eq (by linarith)]
      have hnum : 0 ≤ q ^ N - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
      exact ((div_le_div_of_nonneg_left hnum zero_lt_one (by linarith)).trans_eq (div_one _)).trans
        (by linarith)
    have hhead : ∑ k ∈ Finset.range N, |a (k + 1) - a k| ≤
        K₀ * C_rel * (G / V) * (2 : ℝ) ^ ((ν - 1) * (N : ℝ)) := by
      calc ∑ k ∈ Finset.range N, |a (k + 1) - a k|
          ≤ K₀ * C_rel * (G / V) * ∑ k ∈ Finset.range N, q ^ k := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [show q ^ k = (2 : ℝ) ^ ((ν - 1) * (k : ℝ)) by
              dsimp only [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]]
            exact hstep_G k
        _ ≤ K₀ * C_rel * (G / V) * q ^ N := mul_le_mul_of_nonneg_left hsum_q (by positivity)
        _ = K₀ * C_rel * (G / V) * (2 : ℝ) ^ ((ν - 1) * (N : ℝ)) := by
            congr 1; dsimp only [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    linarith [htelesc_sum N, hhead]
  have hhed := hedberg_split_bound hν (by positivity : 0 ≤ K₀ * m)
    (by positivity : 0 ≤ K₀ * C_rel * (G / V))
    (by simpa only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero, neg_zero,
      Real.rpow_zero, mul_one] using htelesc_sum 0) hboundN
  have hhed_simp : (2 ^ ν + 1) * (K₀ * m) ^ ((ν - 1) / ν) * (K₀ * C_rel * (G / V)) ^ (1 / ν) ≤
      (2 ^ ν + 1) * (C_D + 1) * C_P * C_D * (C_rel * 2 ^ ν) ^ (1 / ν) *
        R * (G / V) ^ (1 / ν) * m ^ ((ν - 1) / ν) := by
    have hK₀_pow : K₀ ^ ((ν - 1) / ν) * K₀ ^ (1 / ν) = K₀ := by
      rcases hK₀_nn.eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (div_pos hν1_pos hν_pos).ne', zero_mul]
      · rw [← Real.rpow_add hpos, show (ν - 1) / ν + 1 / ν = 1 by field_simp; ring, Real.rpow_one]
    have hCrel_le : C_rel ^ (1 / ν) ≤ (C_rel * 2 ^ ν) ^ (1 / ν) :=
      Real.rpow_le_rpow hCrel.le (by nlinarith [Real.one_le_rpow one_le_two hν_pos.le])
        (by positivity)
    have hKm : (K₀ * m) ^ ((ν - 1) / ν) = K₀ ^ ((ν - 1) / ν) * m ^ ((ν - 1) / ν) :=
      Real.mul_rpow hK₀_nn hm_nn
    have hKG : (K₀ * C_rel * (G / V)) ^ (1 / ν) =
        K₀ ^ (1 / ν) * C_rel ^ (1 / ν) * (G / V) ^ (1 / ν) := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hK₀_nn hCrel.le]
    rw [hKm, hKG]
    calc (2 ^ ν + 1) * (K₀ ^ ((ν - 1) / ν) * m ^ ((ν - 1) / ν)) *
          (K₀ ^ (1 / ν) * C_rel ^ (1 / ν) * (G / V) ^ (1 / ν))
        = (2 ^ ν + 1) * (K₀ ^ ((ν - 1) / ν) * K₀ ^ (1 / ν)) *
          C_rel ^ (1 / ν) * (G / V) ^ (1 / ν) * m ^ ((ν - 1) / ν) := by ring
      _ = (2 ^ ν + 1) * K₀ * C_rel ^ (1 / ν) * (G / V) ^ (1 / ν) * m ^ ((ν - 1) / ν) := by
          rw [hK₀_pow]
      _ ≤ (2 ^ ν + 1) * K₀ * (C_rel * 2 ^ ν) ^ (1 / ν) * (G / V) ^ (1 / ν) * m ^ ((ν - 1) / ν) := by
          gcongr
      _ = (2 ^ ν + 1) * (C_D + 1) * C_P * C_D * (C_rel * 2 ^ ν) ^ (1 / ν) *
          R * (G / V) ^ (1 / ν) * m ^ ((ν - 1) / ν) := by dsimp only [K₀]; ring
  calc |u x| = |(u x - a 0) + a 0| := by ring_nf
    _ ≤ |u x - a 0| + |a 0| := abs_add_le _ _
    _ ≤ _ := (add_le_add (hhed.trans hhed_simp) ha0).trans_eq (add_comm _ _)

/-- Explicit weak-type `(1, ν/(ν - 1))` Sobolev constant in terms of `(ν, C_D, C_rel, C_P)`. -/
def weakSobolevConst (ν C_D C_rel C_P : ℝ) : ℝ :=
  2 * (2 ^ ν + 1) * (C_D + 1) * C_D ^ 4 * C_rel * 2 ^ ν * (C_P + 1)

theorem weakSobolevConst_def (ν C_D C_rel C_P : ℝ) :
    weakSobolevConst ν C_D C_rel C_P =
      2 * (2 ^ ν + 1) * (C_D + 1) * C_D ^ 4 * C_rel * 2 ^ ν * (C_P + 1) := rfl

theorem weakSobolevConst_pos {ν C_D C_rel C_P : ℝ} (hCD : 1 ≤ C_D) (hCrel : 0 < C_rel)
    (hCP : 0 < C_P) : 0 < weakSobolevConst ν C_D C_rel C_P := by
  dsimp only [weakSobolevConst]
  have : 0 < (2 : ℝ) ^ ν := Real.rpow_pos_of_pos zero_lt_two ν
  have : 0 < C_D := lt_of_lt_of_le zero_lt_one hCD
  positivity

/-- **Weak-type `(1, ν/(ν - 1))` Sobolev inequality** on a ball `B(o, R)` under local doubling,
relative volume lower decay of dimension `ν > 2`, and local `(1, 1)`-Poincaré:
for any continuous `u` and nonnegative `g` vanishing outside `B(o, R)` and any `t > 0`,
`μ.real {x ∈ B(o, R) | t < |u x|} ^ ((ν - 1) / ν) * t ≤
  weakSobolevConst ν C_D C_rel C_P * V ^ (-(1 / ν)) * (R * G + U)`. -/
theorem weak_sobolev_one_of_poincare [SecondCountableTopology X]
    {μ : Measure X} {o : X} {R ν C_D C_rel C_P : ℝ}
    (hR : 0 < R) (hν : 2 < ν) (hCD : 1 ≤ C_D) (hCrel : 0 < C_rel) (hCP : 0 < C_P)
    (hV_pos : 0 < μ (Metric.ball o R)) (hV_lt : μ (Metric.ball o R) < ⊤)
    (hball_fin : ∀ y ∈ Metric.ball o (2 * R), ∀ r > 0, r ≤ 2 * R →
      0 < μ (Metric.ball y r) ∧ μ (Metric.ball y r) < ⊤)
    (hdoub : ∀ y ∈ Metric.ball o (2 * R), ∀ r > 0, r ≤ R →
      μ (Metric.ball y (2 * r)) ≤ ENNReal.ofReal C_D * μ (Metric.ball y r))
    (hrel : ∀ x ∈ Metric.ball o R, ∀ r > 0, r ≤ R →
      μ (Metric.ball o R) ≤ ENNReal.ofReal (C_rel * (R / r) ^ ν) * μ (Metric.ball x r))
    {u g : X → ℝ} (hu_cont : Continuous u) (hu_supp : ∀ x, x ∉ Metric.ball o R → u x = 0)
    (hu_int : IntegrableOn u (Metric.ball o R) μ)
    (hg_nn : ∀ x, 0 ≤ g x) (hg_supp : ∀ x, x ∉ Metric.ball o R → g x = 0)
    (hg_int : IntegrableOn g (Metric.ball o R) μ)
    (hpoinc : ∀ y ∈ Metric.ball o R, ∀ r > 0, r ≤ R / 2 →
      ∫⁻ z in Metric.ball y r,
        ENNReal.ofReal |u z - (μ.real (Metric.ball y r))⁻¹ * ∫ w in Metric.ball y r, u w ∂μ| ∂μ ≤
        ENNReal.ofReal (C_P * r) * ∫⁻ z in Metric.ball y (2 * r), ENNReal.ofReal (g z) ∂μ)
    {t : ℝ} (ht : 0 < t) :
    let V := μ.real (Metric.ball o R)
    let U := ∫ y in Metric.ball o R, |u y| ∂μ
    let G := ∫ y in Metric.ball o R, g y ∂μ
    (μ.real {x ∈ Metric.ball o R | t < |u x|}) ^ ((ν - 1) / ν) * t ≤
      weakSobolevConst ν C_D C_rel C_P * V ^ (-(1 / ν)) * (R * G + U) := by
  intro V U G
  have hCD_pos : 0 < C_D := lt_of_lt_of_le zero_lt_one hCD
  have hν_pos : 0 < ν := by linarith
  have hν1_pos : 0 < ν - 1 := by linarith
  have hV_real_pos : 0 < V := ENNReal.toReal_pos hV_pos.ne' hV_lt.ne
  have hU_nn : 0 ≤ U := setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ abs_nonneg _
  have hG_nn : 0 ≤ G := setIntegral_nonneg Metric.isOpen_ball.measurableSet fun y _ ↦ hg_nn y
  have h2ν_pos : 0 < (2 : ℝ) ^ ν := Real.rpow_pos_of_pos zero_lt_two ν
  have hCrel_ge1 : 1 ≤ C_rel := by
    have h0 := hrel o (Metric.mem_ball_self hR) R hR le_rfl
    rw [div_self hR.ne', Real.one_rpow, mul_one] at h0
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV_lt.ne) h0
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCrel.le] at h1
    change V ≤ C_rel * V at h1; nlinarith
  set S : Set X := {x ∈ Metric.ball o R | t < |u x|}
  set C₁ : ℝ := C_rel * (2 : ℝ) ^ ν
  have hCw_pos := weakSobolevConst_pos (ν := ν) hCD hCrel hCP
  by_cases ht_small : t ≤ 2 * C₁ * (U / V)
  · have h2C₁_le : 2 * C₁ ≤ weakSobolevConst ν C_D C_rel C_P := by
      dsimp only [weakSobolevConst, C₁]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ν + 1 := by linarith
      have h2 : (1 : ℝ) ≤ C_D + 1 := by linarith
      have h3 : (1 : ℝ) ≤ C_D ^ 4 := one_le_pow₀ hCD
      have h4 : (1 : ℝ) ≤ C_P + 1 := by linarith
      have hprod : (1 : ℝ) ≤ ((2 : ℝ) ^ ν + 1) * (C_D + 1) * C_D ^ 4 * (C_P + 1) := by
        calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
          _ ≤ ((2 : ℝ) ^ ν + 1) * (C_D + 1) * C_D ^ 4 * (C_P + 1) := by gcongr
      calc 2 * (C_rel * (2 : ℝ) ^ ν) = (2 * C_rel * (2 : ℝ) ^ ν) * 1 := by ring
        _ ≤ (2 * C_rel * (2 : ℝ) ^ ν) * (((2 : ℝ) ^ ν + 1) * (C_D + 1) * C_D ^ 4 * (C_P + 1)) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = _ := by ring
    have hS_le_V : μ.real S ≤ V := ENNReal.toReal_mono hV_lt.ne (measure_mono fun _ hx ↦ hx.1)
    have hV_exp : V ^ ((ν - 1) / ν) * V⁻¹ = V ^ (-(1 / ν)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hV_real_pos]; congr 1; field_simp; ring
    calc (μ.real S) ^ ((ν - 1) / ν) * t
        ≤ V ^ ((ν - 1) / ν) * (2 * C₁ * (U / V)) := mul_le_mul
          (Real.rpow_le_rpow measureReal_nonneg hS_le_V (by positivity)) ht_small ht.le
          (Real.rpow_nonneg hV_real_pos.le _)
      _ = 2 * C₁ * (V ^ ((ν - 1) / ν) * V⁻¹) * U := by rw [div_eq_mul_inv]; ring
      _ = 2 * C₁ * V ^ (-(1 / ν)) * U := by rw [hV_exp]
      _ ≤ weakSobolevConst ν C_D C_rel C_P * V ^ (-(1 / ν)) * U := by gcongr
      _ ≤ weakSobolevConst ν C_D C_rel C_P * V ^ (-(1 / ν)) * (R * G + U) :=
          mul_le_mul_of_nonneg_left (by nlinarith)
            (mul_nonneg hCw_pos.le (Real.rpow_nonneg hV_real_pos.le _))
  · push Not at ht_small
    set C₂ : ℝ := ((2 : ℝ) ^ ν + 1) * (C_D + 1) * C_P * C_D * (C_rel * (2 : ℝ) ^ ν) ^ (1 / ν)
    have hC₂_pos : 0 < C₂ := by
      have : 0 < (C_rel * (2 : ℝ) ^ ν) ^ (1 / ν) := Real.rpow_pos_of_pos (by positivity) _
      positivity
    have hG_eq : ∫⁻ y in Metric.ball o (2 * R), ENNReal.ofReal (g y) ∂μ = ENNReal.ofReal G := by
      rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
        indicator_ball_two_eq_of_supp hR (fun y hy ↦ by simp [hg_supp y hy]),
        lintegral_indicator Metric.isOpen_ball.measurableSet,
        ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)]
    rcases hG_nn.eq_or_lt with hG0 | hGpos
    · have hM0 : ∀ x ∈ Metric.ball o R,
          dyadicMaximal μ (fun y ↦ ENNReal.ofReal (g y)) R x = 0 := fun x hx ↦ by
        rw [dyadicMaximal_def]; refine le_antisymm (iSup_le fun k ↦ ?_) bot_le
        have hsub : Metric.ball x (R / 2 ^ k) ⊆ Metric.ball o (2 * R) := fun y hy ↦ by
          refine mem_ball.mpr ?_
          have hrk : R / 2 ^ k ≤ R := div_le_self hR.le (by exact_mod_cast Nat.one_le_two_pow)
          linarith [dist_triangle y x o, mem_ball.mp hy, mem_ball.mp hx]
        have h0 : ∫⁻ y in Metric.ball x (R / 2 ^ k), ENNReal.ofReal (g y) ∂μ = 0 :=
          le_antisymm ((lintegral_mono_set hsub).trans (by rw [hG_eq, ← hG0, ENNReal.ofReal_zero]))
            bot_le
        rw [h0, mul_zero]
      have hS_empty : S = ∅ := by
        ext x; simp only [mem_empty_iff_false, iff_false]; intro hxS
        have hpt := pointwise_abs_le_dyadicMaximal_of_poincare hR hν hCD hCrel hCP hV_pos hV_lt
          hball_fin hdoub hrel hu_cont hu_supp hu_int hg_nn hg_supp hg_int hpoinc hxS.1
          (by rw [hM0 x hxS.1]; exact ENNReal.zero_ne_top)
        dsimp only at hpt
        rw [hM0 x hxS.1, ENNReal.toReal_zero, Real.zero_rpow (div_pos hν1_pos hν_pos).ne',
          mul_zero, add_zero] at hpt
        have : |u x| ≤ C₁ * (U / V) := hpt; linarith [hxS.2]
      rw [hS_empty, measureReal_empty, Real.zero_rpow (div_pos hν1_pos hν_pos).ne', zero_mul]
      positivity
    · set θ : ℝ := (t / (2 * C₂ * R * (G / V) ^ (1 / ν))) ^ (ν / (ν - 1))
      have hGV_pos : 0 < (G / V) ^ (1 / ν) := Real.rpow_pos_of_pos (div_pos hGpos hV_real_pos) _
      have hθ_pos : 0 < θ := Real.rpow_pos_of_pos (div_pos ht (by positivity)) _
      have hS_sub_M : S ⊆ {x ∈ Metric.ball o R |
          ENNReal.ofReal θ < dyadicMaximal μ (fun y ↦ ENNReal.ofReal (g y)) R x} := by
        intro x hxS; refine ⟨hxS.1, ?_⟩
        by_cases htop : dyadicMaximal μ (fun y ↦ ENNReal.ofReal (g y)) R x = ⊤
        · rw [htop]; exact ENNReal.ofReal_lt_top
        · have hpt := pointwise_abs_le_dyadicMaximal_of_poincare hR hν hCD hCrel hCP hV_pos hV_lt
            hball_fin hdoub hrel hu_cont hu_supp hu_int hg_nn hg_supp hg_int hpoinc hxS.1 htop
          set m := (dyadicMaximal μ (fun y ↦ ENNReal.ofReal (g y)) R x).toReal
          have h1 : |u x| ≤ C₁ * (U / V) + C₂ * R * (G / V) ^ (1 / ν) * m ^ ((ν - 1) / ν) := hpt
          have hdiv_lt : t / (2 * C₂ * R * (G / V) ^ (1 / ν)) < m ^ ((ν - 1) / ν) :=
            (div_lt_iff₀ (by positivity)).mpr (by linarith [hxS.2])
          have hm_pos : 0 < m := by
            by_contra hm0; push Not at hm0
            rw [le_antisymm hm0 ENNReal.toReal_nonneg,
              Real.zero_rpow (div_pos hν1_pos hν_pos).ne'] at hdiv_lt
            exact absurd hdiv_lt (not_lt.mpr (by positivity))
          have hθ_lt_m : θ < m := by
            have hpow := Real.rpow_lt_rpow (by positivity) hdiv_lt (div_pos hν_pos hν1_pos)
            rwa [← Real.rpow_mul hm_pos.le,
              show (ν - 1) / ν * (ν / (ν - 1)) = 1 by field_simp, Real.rpow_one] at hpow
          rw [← ENNReal.ofReal_toReal htop]
          exact (ENNReal.ofReal_lt_ofReal_iff hm_pos).mpr hθ_lt_m
      have hvit := measure_ball_inter_lt_dyadicMaximal_le hR hCD hball_fin hdoub
        (fun y ↦ ENNReal.ofReal (g y)) (ENNReal.ofReal_pos.mpr hθ_pos) ENNReal.ofReal_ne_top
      rw [hG_eq] at hvit
      have hμS_le : μ.real S ≤ C_D ^ 3 * θ⁻¹ * G := by
        have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hθ_pos).ne')) ENNReal.ofReal_ne_top)
          ((measure_mono hS_sub_M).trans hvit)
        rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
          ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hθ_pos.le,
          ENNReal.toReal_ofReal hG_nn] at h2
      have hpow_S : (μ.real S) ^ ((ν - 1) / ν) ≤
          (C_D ^ 3) ^ ((ν - 1) / ν) * (θ⁻¹) ^ ((ν - 1) / ν) * G ^ ((ν - 1) / ν) := by
        calc (μ.real S) ^ ((ν - 1) / ν) ≤ (C_D ^ 3 * θ⁻¹ * G) ^ ((ν - 1) / ν) :=
              Real.rpow_le_rpow measureReal_nonneg hμS_le (by positivity)
          _ = _ := by
              rw [Real.mul_rpow (by positivity) hG_nn,
                Real.mul_rpow (by positivity) (by positivity)]
      have hθ_inv_pow : (θ⁻¹) ^ ((ν - 1) / ν) = 2 * C₂ * R * (G / V) ^ (1 / ν) / t := by
        rw [Real.inv_rpow hθ_pos.le]; dsimp only [θ]
        rw [← Real.rpow_mul (by positivity),
          show ν / (ν - 1) * ((ν - 1) / ν) = 1 by field_simp, Real.rpow_one, inv_div]
      have hCD3_pow : (C_D ^ 3) ^ ((ν - 1) / ν) ≤ C_D ^ 3 :=
        (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hCD)
          (by rw [div_le_one hν_pos]; linarith)).trans_eq (Real.rpow_one _)
      have hGV_pow : (G / V) ^ (1 / ν) * G ^ ((ν - 1) / ν) = V ^ (-(1 / ν)) * G := by
        rw [Real.div_rpow hG_nn hV_real_pos.le, div_eq_mul_inv, ← Real.rpow_neg hV_real_pos.le,
          show G ^ (1 / ν) * V ^ (-(1 / ν)) * G ^ ((ν - 1) / ν) =
            V ^ (-(1 / ν)) * (G ^ (1 / ν) * G ^ ((ν - 1) / ν)) by ring,
          ← Real.rpow_add hGpos, show 1 / ν + (ν - 1) / ν = 1 by field_simp; ring, Real.rpow_one]
      have hC_bound : C_D ^ 3 * (2 * C₂) ≤ weakSobolevConst ν C_D C_rel C_P := by
        dsimp only [C₂, weakSobolevConst]
        have hCrel2_ge1 : 1 ≤ C_rel * (2 : ℝ) ^ ν := by
          nlinarith [Real.one_le_rpow one_le_two hν_pos.le]
        have hpow_le : (C_rel * (2 : ℝ) ^ ν) ^ (1 / ν) ≤ C_rel * (2 : ℝ) ^ ν :=
          (Real.rpow_le_rpow_of_exponent_le hCrel2_ge1
            (by rw [div_le_one hν_pos]; linarith)).trans_eq (Real.rpow_one _)
        have hCP_le : C_P ≤ C_P + 1 := by linarith
        calc C_D ^ 3 * (2 * (((2 : ℝ) ^ ν + 1) * (C_D + 1) * C_P * C_D *
              (C_rel * (2 : ℝ) ^ ν) ^ (1 / ν)))
            = 2 * ((2 : ℝ) ^ ν + 1) * (C_D + 1) * C_D ^ 4 *
                (C_rel * (2 : ℝ) ^ ν) ^ (1 / ν) * C_P := by ring
          _ ≤ 2 * ((2 : ℝ) ^ ν + 1) * (C_D + 1) * C_D ^ 4 *
                (C_rel * (2 : ℝ) ^ ν) * (C_P + 1) := by gcongr
          _ = _ := by ring
      calc (μ.real S) ^ ((ν - 1) / ν) * t
          ≤ ((C_D ^ 3) ^ ((ν - 1) / ν) * (θ⁻¹) ^ ((ν - 1) / ν) * G ^ ((ν - 1) / ν)) * t :=
            mul_le_mul_of_nonneg_right hpow_S ht.le
        _ = (C_D ^ 3) ^ ((ν - 1) / ν) * (2 * C₂) * R *
              ((G / V) ^ (1 / ν) * G ^ ((ν - 1) / ν)) := by
            rw [hθ_inv_pow]; field_simp [ht.ne']
        _ = (C_D ^ 3) ^ ((ν - 1) / ν) * (2 * C₂) * V ^ (-(1 / ν)) * (R * G) := by
            rw [hGV_pow]; ring
        _ ≤ C_D ^ 3 * (2 * C₂) * V ^ (-(1 / ν)) * (R * G) := by gcongr
        _ ≤ weakSobolevConst ν C_D C_rel C_P * V ^ (-(1 / ν)) * (R * G) := by gcongr
        _ ≤ weakSobolevConst ν C_D C_rel C_P * V ^ (-(1 / ν)) * (R * G + U) :=
            mul_le_mul_of_nonneg_left (by linarith)
              (mul_nonneg hCw_pos.le (Real.rpow_nonneg hV_real_pos.le _))

end WeakSobolev

end TauCeti.Manifold
