/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.BesselPhaseBounds.Phase

import PaperLib.Analysis.SpecialFunctions.BesselNeumann.DerivativeZeros
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Cross-Lommel Orthogonality and Real-Order Fourier–Bessel / Dini–Bessel Modes

This module develops the cross-Lommel and diagonal Lommel integral identities for real-order Bessel
functions `Real.besselJ ν` (`ν ≥ 0`), and constructs the normalized real-order Fourier–Bessel
(Dirichlet, `u(1) = 0`) and pure-Neumann Dini–Bessel (`u'(1) = 0`, including the constant
zero-eigenvalue mode at `ν = 0, k = 0`) radial modes and Liouville envelopes together with their
Kronecker-delta orthonormality on `(0, 1)`.

## Main declarations

* `Real.continuous_besselJ`: global continuity of `Real.besselJ ν` on `ℝ` for every real order
  `ν ≥ 0`.
* `Real.sub_sq_mul_integral_mul_besselJ_mul_eq_add_one`,
  `Real.sub_sq_mul_integral_mul_besselJ_mul`,
  `Real.sub_sq_mul_integral_zero_one_mul_besselJ_mul`,
  `Real.integral_mul_besselJ_sq`, `Real.integral_zero_one_mul_besselJ_mul_sq`: real-order
  cross-Lommel and diagonal Lommel integral identities on `[0, R]` and `[0, 1]`.
* `Real.fourierBesselNormSq`, `Real.fourierBesselMode`, `Real.fourierBesselEnvelope`,
  `Real.integral_mul_besselJ_besselJOrderZero_mul`,
  `Real.integral_fourierBesselMode_mul_self_weight`, `Real.integral_fourierBesselEnvelope_mul`:
  real-order Fourier–Bessel Dirichlet modes, envelopes, and Kronecker-delta orthonormality.
* `Real.diniBesselOrderRoot`, `Real.diniBesselNormSq`, `Real.diniBesselMode`,
  `Real.diniBesselEnvelope`, `Real.integral_mul_besselJ_diniBesselOrderRoot_mul`,
  `Real.integral_diniBesselMode_mul_self_weight`, `Real.integral_diniBesselEnvelope_mul`:
  real-order pure-Neumann Dini–Bessel spectral roots, modes, envelopes, and Kronecker-delta
  orthonormality.

## References

* Nikolay Filonov, Michael Levitin, Iosif Polterovich, David A. Sher, *P\'olya's conjecture for
  Euclidean balls*, arXiv:2203.07696 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Real Topology ContDiff

namespace Real

/-! ### 1. Real-Order Cross-Lommel and Diagonal Lommel Integral Identities -/

/-- Global continuity of `Real.besselJ ν` on `ℝ` for every nonnegative real order `ν ≥ 0`. -/
@[fun_prop]
theorem continuous_besselJ {ν : ℝ} (hν : 0 ≤ ν) : Continuous (besselJ ν) := by
  rw [show besselJ ν = fun r : ℝ ↦ (r / 2) ^ ν * besselJOrderReduced ν (r ^ 2) from
    funext (besselJ_eq_rpow_mul_besselJOrderReduced ν)]
  exact ((continuous_id.div_const 2).rpow_const fun _ ↦ Or.inr hν).mul
    ((contDiff_besselJOrderReduced ν).continuous.comp (continuous_pow 2))

/-- Order-lowering derivative `J_{ν + 1}'(x) = J_ν(x) - ((ν + 1) / x) J_{ν + 1}(x)` for `x > 0`. -/
theorem hasDerivAt_besselJ_add_one (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselJ (ν + 1)) (besselJ ν x - (ν + 1) / x * besselJ (ν + 1) x) x := by
  refine (hasDerivAt_besselJ_div (ν + 1) hx).congr_deriv ?_
  have hrec := two_mul_self_mul_besselJ (ν + 1) x
  rw [show ν + 1 - 1 = ν by ring] at hrec ⊢
  field_simp [hx.ne']
  linarith [hrec]

private lemma hasDerivAt_besselJ_deriv_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (besselJ ν)) (deriv (deriv (besselJ ν)) x) x := by
  have hev : deriv (besselJ ν) =ᶠ[𝓝 x] fun y ↦ (besselJ (ν - 1) y - besselJ (ν + 1) y) / 2 := by
    filter_upwards [eventually_gt_nhds hx] with y hy using deriv_besselJ_eq_sub_div ν hy
  exact ((((hasDerivAt_besselJ_div (ν - 1) hx).sub
    (hasDerivAt_besselJ_div (ν + 1) hx)).div_const 2).congr_of_eventuallyEq hev
    ).differentiableAt.hasDerivAt

private lemma integral_mul_besselJ_zero_mul {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    (∫ r in (0 : ℝ)..R, r * besselJ 0 (a * r)) = R / a * besselJ 1 (a * R) := by
  let F : ℝ → ℝ := fun r ↦ r / a * besselJ 1 (a * r)
  have hcont : Continuous F :=
    (continuous_id.div_const a).mul
      ((continuous_besselJ zero_le_one).comp (continuous_const.mul continuous_id))
  have hd : ∀ r ∈ Ioo (0 : ℝ) R, HasDerivAt F (r * besselJ 0 (a * r)) r := fun r hr ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ a * s) a r := by
      simpa using (hasDerivAt_id r).const_mul a
    have hJ01 := hasDerivAt_besselJ_add_one 0 (mul_pos ha hr.1)
    rw [zero_add] at hJ01
    have hJ1 : HasDerivAt (fun s ↦ besselJ 1 (a * s))
        ((besselJ 0 (a * r) - 1 / (a * r) * besselJ 1 (a * r)) * a) r :=
      hJ01.comp r hlin
    refine (((hasDerivAt_id r).div_const a).fun_mul hJ1).congr_deriv ?_
    dsimp only [id]
    field_simp [ha.ne', hr.1.ne']
    ring
  have hg_cont : Continuous fun r : ℝ ↦ r * besselJ 0 (a * r) :=
    continuous_id.mul ((continuous_besselJ le_rfl).comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hcont.continuousOn hd
    (hg_cont.intervalIntegrable 0 R)]
  simp [F]

/-- **Recurrence cross-Lommel integral identity** on `[0, R]` for all real orders `ν ≥ 0`: for
`a, b, R ≥ 0`, `(a^2 - b^2) * ∫ r in 0..R, r * J_ν(a r) * J_ν(b r)` equals
`R * (a J_{ν + 1}(a R) J_ν(b R) - b J_ν(a R) J_{ν + 1}(b R))`. -/
theorem sub_sq_mul_integral_mul_besselJ_mul_eq_add_one {ν a b R : ℝ} (hν : 0 ≤ ν)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 0 ≤ R) :
    (a ^ 2 - b ^ 2) * (∫ r in (0 : ℝ)..R, r * besselJ ν (a * r) * besselJ ν (b * r)) =
      R * (a * besselJ (ν + 1) (a * R) * besselJ ν (b * R) -
        b * besselJ ν (a * R) * besselJ (ν + 1) (b * R)) := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · simp
  rcases ha.eq_or_lt with rfl | ha_pos
  · rcases hb.eq_or_lt with rfl | hb_pos
    · simp
    · rcases hν.eq_or_lt with rfl | hν_pos
      · have heq : (∫ r in (0 : ℝ)..R, r * besselJ 0 (0 * r) * besselJ 0 (b * r)) =
            ∫ r in (0 : ℝ)..R, r * besselJ 0 (b * r) :=
          intervalIntegral.integral_congr fun r _ ↦ by simp
        rw [heq, integral_mul_besselJ_zero_mul hb_pos hR_pos.le]
        simp [zero_add]
        field_simp [hb_pos.ne']
      · have hz : besselJ ν 0 = 0 := by
          rw [besselJ_zero, ite_eq_right_iff]; exact fun h ↦ absurd h hν_pos.ne'
        simp [hz]
  · rcases hb.eq_or_lt with rfl | hb_pos
    · rcases hν.eq_or_lt with rfl | hν_pos
      · have heq : (∫ r in (0 : ℝ)..R, r * besselJ 0 (a * r) * besselJ 0 (0 * r)) =
            ∫ r in (0 : ℝ)..R, r * besselJ 0 (a * r) :=
          intervalIntegral.integral_congr fun r _ ↦ by simp
        rw [heq, integral_mul_besselJ_zero_mul ha_pos hR_pos.le]
        simp [zero_add]
        field_simp [ha_pos.ne']
      · have hz : besselJ ν 0 = 0 := by
          rw [besselJ_zero, ite_eq_right_iff]; exact fun h ↦ absurd h hν_pos.ne'
        simp [hz]
    · let W : ℝ → ℝ := fun r ↦
        r * (a * besselJ (ν + 1) (a * r) * besselJ ν (b * r) -
          b * besselJ ν (a * r) * besselJ (ν + 1) (b * r))
      let g : ℝ → ℝ := fun r ↦ (a ^ 2 - b ^ 2) * (r * besselJ ν (a * r) * besselJ ν (b * r))
      have hν1 : 0 ≤ ν + 1 := by linarith
      have hW_cont : Continuous W :=
        continuous_id.mul ((((continuous_const.mul
          ((continuous_besselJ hν1).comp (continuous_const.mul continuous_id))).mul
          ((continuous_besselJ hν).comp (continuous_const.mul continuous_id))).sub
          ((continuous_const.mul
            ((continuous_besselJ hν).comp (continuous_const.mul continuous_id))).mul
            ((continuous_besselJ hν1).comp (continuous_const.mul continuous_id)))))
      have hg_cont : Continuous g :=
        continuous_const.mul ((continuous_id.mul
          ((continuous_besselJ hν).comp (continuous_const.mul continuous_id))).mul
          ((continuous_besselJ hν).comp (continuous_const.mul continuous_id)))
      have hW_deriv : ∀ r ∈ Ioo (0 : ℝ) R, HasDerivAt W (g r) r := fun r hr ↦ by
        have hlin : ∀ c : ℝ, HasDerivAt (fun s : ℝ ↦ c * s) c r := fun c ↦ by
          simpa using (hasDerivAt_id r).const_mul c
        have hJa : HasDerivAt (fun s ↦ besselJ ν (a * s))
            ((ν / (a * r) * besselJ ν (a * r) - besselJ (ν + 1) (a * r)) * a) r :=
          (hasDerivAt_besselJ ν (mul_pos ha_pos hr.1)).comp r (hlin a)
        have hJb : HasDerivAt (fun s ↦ besselJ ν (b * s))
            ((ν / (b * r) * besselJ ν (b * r) - besselJ (ν + 1) (b * r)) * b) r :=
          (hasDerivAt_besselJ ν (mul_pos hb_pos hr.1)).comp r (hlin b)
        have hJa1 : HasDerivAt (fun s ↦ besselJ (ν + 1) (a * s))
            ((besselJ ν (a * r) - (ν + 1) / (a * r) * besselJ (ν + 1) (a * r)) * a) r :=
          (hasDerivAt_besselJ_add_one ν (mul_pos ha_pos hr.1)).comp r (hlin a)
        have hJb1 : HasDerivAt (fun s ↦ besselJ (ν + 1) (b * s))
            ((besselJ ν (b * r) - (ν + 1) / (b * r) * besselJ (ν + 1) (b * r)) * b) r :=
          (hasDerivAt_besselJ_add_one ν (mul_pos hb_pos hr.1)).comp r (hlin b)
        have hinner := ((hJa1.const_mul a).fun_mul hJb).fun_sub ((hJa.const_mul b).fun_mul hJb1)
        refine ((hasDerivAt_id r).fun_mul hinner).congr_deriv ?_
        dsimp only [id, g]
        field_simp [ha_pos.ne', hb_pos.ne', hr.1.ne']
        ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR_pos.le
        hW_cont.continuousOn hW_deriv (hg_cont.intervalIntegrable 0 R)
      rw [← intervalIntegral.integral_const_mul]
      exact hftc.trans (by simp [W])

/-- **Cross-Lommel Wronskian integral identity** on `[0, R]` for real orders `ν ≥ 0`: whenever
`R > 0` and both frequencies satisfy `0 < a ∨ (a = 0 ∧ ν = 0)` (so `Real.besselJ ν` is genuinely
differentiable at `a * R` and `b * R`),
`(a^2 - b^2) * ∫ r in 0..R, r * J_ν(a r) * J_ν(b r)` equals
`R * (b J_ν(a R) J_ν'(b R) - a J_ν'(a R) J_ν(b R))`. -/
theorem sub_sq_mul_integral_mul_besselJ_mul {ν a b R : ℝ} (hν : 0 ≤ ν)
    (ha : 0 < a ∨ a = 0 ∧ ν = 0) (hb : 0 < b ∨ b = 0 ∧ ν = 0) (hR : 0 < R) :
    (a ^ 2 - b ^ 2) * (∫ r in (0 : ℝ)..R, r * besselJ ν (a * r) * besselJ ν (b * r)) =
      R * (b * besselJ ν (a * R) * deriv (besselJ ν) (b * R) -
        a * deriv (besselJ ν) (a * R) * besselJ ν (b * R)) := by
  have ha0 : 0 ≤ a := ha.elim le_of_lt fun h ↦ h.1.ge
  have hb0 : 0 ≤ b := hb.elim le_of_lt fun h ↦ h.1.ge
  rw [sub_sq_mul_integral_mul_besselJ_mul_eq_add_one hν ha0 hb0 hR.le]
  have hda : R * a * deriv (besselJ ν) (a * R) =
      ν * besselJ ν (a * R) - R * a * besselJ (ν + 1) (a * R) := by
    rcases ha with ha_pos | ⟨rfl, rfl⟩
    · rw [deriv_besselJ ν (mul_pos ha_pos hR)]; field_simp [ha_pos.ne', hR.ne']
    · simp [deriv_besselJ_zero]
  have hdb : R * b * deriv (besselJ ν) (b * R) =
      ν * besselJ ν (b * R) - R * b * besselJ (ν + 1) (b * R) := by
    rcases hb with hb_pos | ⟨rfl, rfl⟩
    · rw [deriv_besselJ ν (mul_pos hb_pos hR)]; field_simp [hb_pos.ne', hR.ne']
    · simp [deriv_besselJ_zero]
  linear_combination besselJ ν (b * R) * hda - besselJ ν (a * R) * hdb

/-- **Cross-Lommel Wronskian integral identity** on `[0, 1]` for real orders `ν ≥ 0`. -/
theorem sub_sq_mul_integral_zero_one_mul_besselJ_mul {ν a b : ℝ} (hν : 0 ≤ ν)
    (ha : 0 < a ∨ a = 0 ∧ ν = 0) (hb : 0 < b ∨ b = 0 ∧ ν = 0) :
    (a ^ 2 - b ^ 2) * (∫ r in (0 : ℝ)..1, r * besselJ ν (a * r) * besselJ ν (b * r)) =
      b * besselJ ν a * deriv (besselJ ν) b - a * deriv (besselJ ν) a * besselJ ν b := by
  simpa using sub_sq_mul_integral_mul_besselJ_mul hν ha hb zero_lt_one

/-- **Diagonal Lommel `L²` integral identity** for real orders `ν ≥ 0` and `a > 0`:
`∫ x in 0..a, x * J_ν(x)^2 = (1 / 2) * (a^2 * J_ν'(a)^2 + (a^2 - ν^2) * J_ν(a)^2)`. -/
theorem integral_mul_besselJ_sq {ν a : ℝ} (hν : 0 ≤ ν) (ha : 0 < a) :
    (∫ x in (0 : ℝ)..a, x * (besselJ ν x) ^ 2) =
      (1 / 2) * (a ^ 2 * deriv (besselJ ν) a ^ 2 + (a ^ 2 - ν ^ 2) * besselJ ν a ^ 2) := by
  let F : ℝ → ℝ := fun x ↦
    (1 / 2) * (x ^ 2 * besselJ ν x ^ 2 - 2 * ν * x * besselJ ν x * besselJ (ν + 1) x +
      x ^ 2 * besselJ (ν + 1) x ^ 2)
  have hν1 : 0 ≤ ν + 1 := by linarith
  have hF_cont : Continuous F :=
    continuous_const.mul (((((continuous_pow 2).mul ((continuous_besselJ hν).pow 2)).sub
      (((continuous_const.mul continuous_id).mul (continuous_besselJ hν)).mul
        (continuous_besselJ hν1))).add
      ((continuous_pow 2).mul ((continuous_besselJ hν1).pow 2))))
  have hg_cont : Continuous fun x : ℝ ↦ x * besselJ ν x ^ 2 :=
    continuous_id.mul ((continuous_besselJ hν).pow 2)
  have hF_deriv : ∀ x ∈ Ioo (0 : ℝ) a, HasDerivAt F (x * besselJ ν x ^ 2) x := fun x hx ↦ by
    have hJ := hasDerivAt_besselJ ν hx.1
    have hJ1 := hasDerivAt_besselJ_add_one ν hx.1
    have h1 : HasDerivAt (fun y ↦ y ^ 2 * besselJ ν y ^ 2)
        (2 * x * besselJ ν x ^ 2 +
          x ^ 2 * (2 * besselJ ν x * (ν / x * besselJ ν x - besselJ (ν + 1) x))) x :=
      ((hasDerivAt_pow 2 x).congr_deriv (by ring)).fun_mul ((hJ.pow 2).congr_deriv (by ring))
    have h2 := (((hasDerivAt_id x).const_mul (2 * ν)).fun_mul hJ).fun_mul hJ1
    have h3 : HasDerivAt (fun y ↦ y ^ 2 * besselJ (ν + 1) y ^ 2)
        (2 * x * besselJ (ν + 1) x ^ 2 +
          x ^ 2 * (2 * besselJ (ν + 1) x * (besselJ ν x - (ν + 1) / x * besselJ (ν + 1) x))) x :=
      ((hasDerivAt_pow 2 x).congr_deriv (by ring)).fun_mul ((hJ1.pow 2).congr_deriv (by ring))
    refine (((h1.fun_sub h2).fun_add h3).const_mul (1 / 2)).congr_deriv ?_
    dsimp only [id]
    field_simp [hx.1.ne']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.le hF_cont.continuousOn hF_deriv
    (hg_cont.intervalIntegrable 0 a)]
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero, deriv_besselJ ν ha]
  dsimp only [F]
  field_simp [ha.ne']
  ring

/-- **Rescaled diagonal Lommel `L²` integral identity** on `[0, 1]` for `ν ≥ 0` and `a > 0`. -/
theorem integral_zero_one_mul_besselJ_mul_sq {ν a : ℝ} (hν : 0 ≤ ν) (ha : 0 < a) :
    (∫ r in (0 : ℝ)..1, r * (besselJ ν (a * r)) ^ 2) =
      (1 / 2) * (deriv (besselJ ν) a ^ 2 + (1 - ν ^ 2 / a ^ 2) * besselJ ν a ^ 2) := by
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun x : ℝ ↦ x * besselJ ν x ^ 2) (a := (0 : ℝ)) (b := 1) ha.ne'
  rw [mul_zero, mul_one, smul_eq_mul, integral_mul_besselJ_sq hν ha] at hsub
  have hscale : (∫ r in (0 : ℝ)..1, (a * r) * besselJ ν (a * r) ^ 2) =
      a * ∫ r in (0 : ℝ)..1, r * besselJ ν (a * r) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun r _ ↦ by ring
  rw [hscale] at hsub
  have h1 : (∫ r in (0 : ℝ)..1, r * besselJ ν (a * r) ^ 2) =
      a⁻¹ * (a⁻¹ * ((1 / 2) *
        (a ^ 2 * deriv (besselJ ν) a ^ 2 + (a ^ 2 - ν ^ 2) * besselJ ν a ^ 2))) := by
    have := congrArg (a⁻¹ * ·) hsub
    rwa [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] at this
  rw [h1]
  field_simp [ha.ne']

/-! ### 2. Real-Order Fourier–Bessel (Dirichlet) Modes, Envelopes, and Orthonormality -/

/-- The weighted `L²((0, 1), r dr)` norm-square constant
`(1 / 2) * J_{ν + 1}(j_{ν, k + 1})^2` of the unnormalized Fourier–Bessel mode
`r ↦ J_ν(j_{ν, k + 1} * r)`. -/
def fourierBesselNormSq (ν : ℝ) (k : ℕ) : ℝ :=
  (1 / 2) * (besselJ (ν + 1) (besselJOrderZero ν (k + 1))) ^ 2

/-- Defining equation for `Real.fourierBesselNormSq`. -/
theorem fourierBesselNormSq_def (ν : ℝ) (k : ℕ) :
    fourierBesselNormSq ν k =
      (1 / 2) * (besselJ (ν + 1) (besselJOrderZero ν (k + 1))) ^ 2 :=
  rfl

/-- Compatibility formula at natural orders `ν = (n : ℝ)`. -/
theorem fourierBesselNormSq_natCast (n k : ℕ) :
    fourierBesselNormSq (n : ℝ) k =
      (1 / 2) * (besselJ ((n + 1 : ℕ) : ℝ) (besselJNatZero n (k + 1))) ^ 2 := by
  rw [fourierBesselNormSq_def, besselJOrderZero_natCast, Nat.cast_add, Nat.cast_one]

/-- Derivative form `fourierBesselNormSq ν k = (1 / 2) * J_ν'(j_{ν, k + 1})^2` for `ν > -1`. -/
theorem fourierBesselNormSq_eq_deriv_sq {ν : ℝ} (hν : -1 < ν) (k : ℕ) :
    fourierBesselNormSq ν k =
      (1 / 2) * (deriv (besselJ ν) (besselJOrderZero ν (k + 1))) ^ 2 := by
  have ha : 0 < besselJOrderZero ν (k + 1) := besselJOrderZero_pos hν (Nat.succ_pos k)
  have hd := deriv_besselJ ν ha
  rw [besselJ_besselJOrderZero hν (Nat.succ_pos k), mul_zero, zero_sub] at hd
  rw [fourierBesselNormSq_def, hd]
  ring

/-- Strict positivity `0 < Real.fourierBesselNormSq ν k` for every `ν > -1` and `k : ℕ`. -/
theorem fourierBesselNormSq_pos {ν : ℝ} (hν : -1 < ν) (k : ℕ) :
    0 < fourierBesselNormSq ν k := by
  rw [fourierBesselNormSq_eq_deriv_sq hν]
  exact mul_pos (by norm_num)
    (sq_pos_of_ne_zero (deriv_besselJ_besselJOrderZero_ne_zero hν (Nat.succ_pos k)))

/-- Nonvanishing `J_{ν + 1}(j_{ν, k + 1}) ≠ 0` for all `ν > -1` and `k : ℕ`. -/
theorem besselJ_add_one_besselJOrderZero_ne_zero {ν : ℝ} (hν : -1 < ν) (k : ℕ) :
    besselJ (ν + 1) (besselJOrderZero ν (k + 1)) ≠ 0 := by
  intro hz
  have hpos := fourierBesselNormSq_pos hν k
  rw [fourierBesselNormSq_def, hz] at hpos
  norm_num at hpos

/-- The normalized **Fourier–Bessel radial mode**
`ϕ^{\mathrm{FB}}_{ν, k}(r) = J_ν(j_{ν, k + 1} * r) / √(fourierBesselNormSq ν k)`. -/
def fourierBesselMode (ν : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  besselJ ν (besselJOrderZero ν (k + 1) * r) / √(fourierBesselNormSq ν k)

/-- Defining equation for `Real.fourierBesselMode`. -/
theorem fourierBesselMode_def (ν : ℝ) (k : ℕ) (r : ℝ) :
    fourierBesselMode ν k r =
      besselJ ν (besselJOrderZero ν (k + 1) * r) / √(fourierBesselNormSq ν k) :=
  rfl

/-- Homogeneous Dirichlet boundary condition `fourierBesselMode ν k 1 = 0` for `ν > -1`. -/
@[simp, grind =]
theorem fourierBesselMode_one {ν : ℝ} (hν : -1 < ν) (k : ℕ) :
    fourierBesselMode ν k 1 = 0 := by
  rw [fourierBesselMode_def, mul_one, besselJ_besselJOrderZero hν (Nat.succ_pos k), zero_div]

/-- Continuity of `Real.fourierBesselMode ν k` on `ℝ` for every `ν ≥ 0`. -/
theorem continuous_fourierBesselMode {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    Continuous (fourierBesselMode ν k) :=
  ((continuous_besselJ hν).comp (continuous_const.mul continuous_id)).div_const _

/-- Smoothness (`C^∞`) of `Real.fourierBesselMode ν k` on `(0, ∞)` for every `ν > -1`. -/
theorem contDiffOn_fourierBesselMode {ν : ℝ} (hν : -1 < ν) (k : ℕ) :
    ContDiffOn ℝ ∞ (fourierBesselMode ν k) (Ioi 0) := by
  have ha : 0 < besselJOrderZero ν (k + 1) := besselJOrderZero_pos hν (Nat.succ_pos k)
  have hmul : ContDiffOn ℝ ∞ (fun r : ℝ ↦ besselJOrderZero ν (k + 1) * r) (Ioi 0) :=
    (contDiff_const.mul contDiff_id).contDiffOn
  exact ((contDiffOn_besselJ ν).comp hmul fun _ (hr : 0 < _) ↦ mul_pos ha hr).div_const _

private lemma scaled_besselJ_div_ode_pos (ν : ℝ) {a : ℝ} (ha : 0 < a) (c : ℝ) {r : ℝ}
    (hr : 0 < r) :
    r ^ 2 * deriv (deriv (fun s ↦ besselJ ν (a * s) / c)) r +
      r * deriv (fun s ↦ besselJ ν (a * s) / c) r +
      (a ^ 2 * r ^ 2 - ν ^ 2) * (besselJ ν (a * r) / c) = 0 := by
  have hlin : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ a * s) a t := fun t ↦ by
    simpa using (hasDerivAt_id t).const_mul a
  have hd1 : ∀ t > 0, HasDerivAt (fun s ↦ besselJ ν (a * s) / c)
      (deriv (besselJ ν) (a * t) * a / c) t := fun t ht ↦
    (((hasDerivAt_besselJ ν (mul_pos ha ht)).differentiableAt.hasDerivAt.comp t
      (hlin t)).div_const c)
  have hd2 : HasDerivAt (fun t ↦ deriv (besselJ ν) (a * t) * a / c)
      (deriv (deriv (besselJ ν)) (a * r) * a * a / c) r :=
    ((((hasDerivAt_besselJ_deriv_pos ν (mul_pos ha hr)).comp r
      (hlin r)).mul_const a).div_const c)
  have hev : deriv (fun s ↦ besselJ ν (a * s) / c) =ᶠ[𝓝 r]
      fun t ↦ deriv (besselJ ν) (a * t) * a / c := by
    filter_upwards [eventually_gt_nhds hr] with t ht using (hd1 t ht).deriv
  have h2eq : deriv (deriv (fun s ↦ besselJ ν (a * s) / c)) r =
      deriv (deriv (besselJ ν)) (a * r) * a * a / c :=
    (hd2.congr_of_eventuallyEq hev).deriv
  rw [h2eq, (hd1 r hr).deriv]
  have ho := sq_mul_deriv_deriv_besselJ_add ν (mul_pos ha hr)
  have hdiv : r ^ 2 * (deriv (deriv (besselJ ν)) (a * r) * a * a / c) +
      r * (deriv (besselJ ν) (a * r) * a / c) +
      (a ^ 2 * r ^ 2 - ν ^ 2) * (besselJ ν (a * r) / c) =
      ((a * r) ^ 2 * deriv (deriv (besselJ ν)) (a * r) +
        (a * r) * deriv (besselJ ν) (a * r) +
        ((a * r) ^ 2 - ν ^ 2) * besselJ ν (a * r)) / c := by ring
  rw [hdiv, ho, zero_div]

/-- Scaled Bessel differential equation for `Real.fourierBesselMode ν k` on `(0, ∞)`. -/
theorem fourierBesselMode_ode {ν : ℝ} (hν : -1 < ν) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * deriv (deriv (fourierBesselMode ν k)) r + r * deriv (fourierBesselMode ν k) r +
      ((besselJOrderZero ν (k + 1)) ^ 2 * r ^ 2 - ν ^ 2) * fourierBesselMode ν k r = 0 :=
  scaled_besselJ_div_ode_pos ν (besselJOrderZero_pos hν (Nat.succ_pos k))
    √(fourierBesselNormSq ν k) hr

/-- The **Fourier–Bessel Liouville envelope**
`ψ^{\mathrm{FB}}_{ν, k}(r) = fourierBesselMode ν k r * √r`. -/
def fourierBesselEnvelope (ν : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  fourierBesselMode ν k r * √r

/-- Defining equation for `Real.fourierBesselEnvelope`. -/
theorem fourierBesselEnvelope_def (ν : ℝ) (k : ℕ) (r : ℝ) :
    fourierBesselEnvelope ν k r = fourierBesselMode ν k r * √r :=
  rfl

@[simp, grind =]
theorem fourierBesselEnvelope_zero (ν : ℝ) (k : ℕ) : fourierBesselEnvelope ν k 0 = 0 := by
  rw [fourierBesselEnvelope_def, sqrt_zero, mul_zero]

@[simp, grind =]
theorem fourierBesselEnvelope_one {ν : ℝ} (hν : -1 < ν) (k : ℕ) :
    fourierBesselEnvelope ν k 1 = 0 := by
  rw [fourierBesselEnvelope_def, fourierBesselMode_one hν, zero_mul]

/-- Continuity of `Real.fourierBesselEnvelope ν k` on `ℝ` for every `ν ≥ 0`. -/
theorem continuous_fourierBesselEnvelope {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    Continuous (fourierBesselEnvelope ν k) :=
  (continuous_fourierBesselMode hν k).mul continuous_sqrt

/-- **Unnormalized Fourier–Bessel orthogonality** on `[0, 1]` for every real order `ν ≥ 0`:
`∫ r in 0..1, r * J_ν(j_{ν, j + 1} * r) * J_ν(j_{ν, k + 1} * r)` equals
`fourierBesselNormSq ν k` when `j = k` and `0` otherwise. -/
theorem integral_mul_besselJ_besselJOrderZero_mul {ν : ℝ} (hν : 0 ≤ ν) (j k : ℕ) :
    (∫ r in (0 : ℝ)..1,
        r * besselJ ν (besselJOrderZero ν (j + 1) * r) *
          besselJ ν (besselJOrderZero ν (k + 1) * r)) =
      if j = k then fourierBesselNormSq ν k else 0 := by
  have hν' : -1 < ν := by linarith
  set a := besselJOrderZero ν (j + 1)
  set b := besselJOrderZero ν (k + 1)
  have ha : 0 < a := besselJOrderZero_pos hν' (Nat.succ_pos j)
  have hb : 0 < b := besselJOrderZero_pos hν' (Nat.succ_pos k)
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl, fourierBesselNormSq_eq_deriv_sq hν']
    have hlom := integral_zero_one_mul_besselJ_mul_sq hν ha
    rw [besselJ_besselJOrderZero hν' (Nat.succ_pos j)] at hlom
    have heq : (∫ r in (0 : ℝ)..1, r * besselJ ν (a * r) * besselJ ν (a * r)) =
        ∫ r in (0 : ℝ)..1, r * (besselJ ν (a * r)) ^ 2 :=
      intervalIntegral.integral_congr fun r _ ↦ by ring
    dsimp only [a, b] at heq hlom ⊢
    rw [heq, hlom]
    ring
  · rw [ite_eq_right hjk]
    have hj_ne_k : j + 1 ≠ k + 1 := Nat.succ_ne_succ_iff.mpr hjk
    have hab : a ≠ b := fun heq ↦ hj_ne_k ((strictMono_besselJOrderZero hν').injective heq)
    have hsq : a ^ 2 - b ^ 2 ≠ 0 := by
      intro h0
      rcases mul_eq_zero.mp (show (a - b) * (a + b) = 0 by linarith) with h1 | h2
      · exact hab (sub_eq_zero.mp h1)
      · exact hab (by linarith)
    have hlom := sub_sq_mul_integral_zero_one_mul_besselJ_mul hν (Or.inl ha) (Or.inl hb)
    rw [besselJ_besselJOrderZero hν' (Nat.succ_pos j),
      besselJ_besselJOrderZero hν' (Nat.succ_pos k)] at hlom
    simp only [mul_zero, zero_mul, sub_self] at hlom
    exact (mul_eq_zero.mp hlom).resolve_left hsq

/-- **Orthonormality of `Real.fourierBesselMode` on `(0, 1)` with weight `r`** for `ν ≥ 0`. -/
theorem integral_fourierBesselMode_mul_self_weight {ν : ℝ} (hν : 0 ≤ ν) (j k : ℕ) :
    (∫ r, fourierBesselMode ν j r * fourierBesselMode ν k r * r
        ∂volume.restrict (Ioo (0 : ℝ) 1)) =
      if j = k then 1 else 0 := by
  have hν' : -1 < ν := by linarith
  have hcj := fourierBesselNormSq_pos hν' j
  have hck := fourierBesselNormSq_pos hν' k
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hpull : (∫ r in (0 : ℝ)..1, fourierBesselMode ν j r * fourierBesselMode ν k r * r) =
      (√(fourierBesselNormSq ν j) * √(fourierBesselNormSq ν k))⁻¹ *
        ∫ r in (0 : ℝ)..1,
          r * besselJ ν (besselJOrderZero ν (j + 1) * r) *
            besselJ ν (besselJOrderZero ν (k + 1) * r) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    simp only [fourierBesselMode_def]
    field_simp [(sqrt_pos.mpr hcj).ne', (sqrt_pos.mpr hck).ne']
  rw [hpull, integral_mul_besselJ_besselJOrderZero_mul hν]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl, ite_eq_left rfl, mul_self_sqrt hcj.le, inv_mul_cancel₀ hcj.ne']
  · rw [ite_eq_right hjk, ite_eq_right hjk, mul_zero]

/-- **Orthonormality of `Real.fourierBesselEnvelope` on `0..1`** for `ν ≥ 0`. -/
theorem integral_fourierBesselEnvelope_mul {ν : ℝ} (hν : 0 ≤ ν) (j k : ℕ) :
    (∫ r in (0 : ℝ)..1, fourierBesselEnvelope ν j r * fourierBesselEnvelope ν k r) =
      if j = k then 1 else 0 := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_fourierBesselMode_mul_self_weight hν j k]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  simp only [fourierBesselEnvelope_def]
  have hsq : √r * √r = r := mul_self_sqrt hr.1.le
  linear_combination fourierBesselMode ν j r * fourierBesselMode ν k r * hsq

/-! ### 3. Real-Order Pure-Neumann Dini–Bessel Roots, Modes, Envelopes, and Orthonormality -/

/-- The `k`-th nonnegative pure-Neumann **Dini–Bessel spectral root** `μ_{ν, k}` (`ν ≥ 0`, `k : ℕ`):
* At `ν = 0`, `μ_{0, 0} = 0` (the constant zero-eigenvalue Neumann mode) and
  `μ_{0, k + 1} = j'_{0, k} = j_{1, k + 1}`.
* For `ν ≠ 0`, `μ_{ν, k} = j'_{ν, k}` (`Real.besselJDerivPosZero ν k`), the `(k + 1)`-st positive
  zero of `deriv (Real.besselJ ν)`. -/
def diniBesselOrderRoot (ν : ℝ) (k : ℕ) : ℝ :=
  if ν = 0 then
    match k with
    | 0 => 0
    | j + 1 => besselJDerivPosZero 0 j
  else besselJDerivPosZero ν k

/-- Defining equation for `Real.diniBesselOrderRoot`. -/
theorem diniBesselOrderRoot_def (ν : ℝ) (k : ℕ) :
    diniBesselOrderRoot ν k =
      if ν = 0 then
        match k with
        | 0 => 0
        | j + 1 => besselJDerivPosZero 0 j
      else besselJDerivPosZero ν k :=
  rfl

@[simp, grind =]
theorem diniBesselOrderRoot_zero_zero : diniBesselOrderRoot 0 0 = 0 := by
  simp [diniBesselOrderRoot_def]

@[simp, grind =]
theorem diniBesselOrderRoot_zero_succ (k : ℕ) :
    diniBesselOrderRoot 0 (k + 1) = besselJDerivPosZero 0 k := by
  simp [diniBesselOrderRoot_def]

/-- For `ν ≠ 0`, `Real.diniBesselOrderRoot ν k = Real.besselJDerivPosZero ν k`. -/
theorem diniBesselOrderRoot_of_ne_zero {ν : ℝ} (hν : ν ≠ 0) (k : ℕ) :
    diniBesselOrderRoot ν k = besselJDerivPosZero ν k := by
  simp [diniBesselOrderRoot_def, hν]

/-- For `ν > 0`, `Real.diniBesselOrderRoot ν k = Real.besselJDerivPosZero ν k`. -/
theorem diniBesselOrderRoot_of_pos {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    diniBesselOrderRoot ν k = besselJDerivPosZero ν k :=
  diniBesselOrderRoot_of_ne_zero hν.ne' k

/-- At order `ν = 0`, `diniBesselOrderRoot 0 k = besselJOrderZero 1 k` for all `k : ℕ`. -/
theorem diniBesselOrderRoot_zero_eq_besselJOrderZero_one (k : ℕ) :
    diniBesselOrderRoot 0 k = besselJOrderZero 1 k := by
  cases k with
  | zero => simp
  | succ k => rw [diniBesselOrderRoot_zero_succ, besselJDerivPosZero_zero_order]

/-- Natural-order formula for `Real.diniBesselOrderRoot (n : ℝ) k`. -/
theorem diniBesselOrderRoot_natCast (n k : ℕ) :
    diniBesselOrderRoot (n : ℝ) k =
      match n, k with
      | 0, 0 => 0
      | 0, j + 1 => besselJDerivNatZero 0 j
      | m + 1, j => besselJDerivNatZero (m + 1) j := by
  match n, k with
  | 0, 0 => simp
  | 0, j + 1 =>
    rw [Nat.cast_zero, diniBesselOrderRoot_zero_succ, ← Nat.cast_zero,
      besselJDerivPosZero_natCast]
  | m + 1, j =>
    rw [diniBesselOrderRoot_of_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)),
      besselJDerivPosZero_natCast]

/-- Every `Real.diniBesselOrderRoot ν k` (`ν ≥ 0`) is nonnegative. -/
theorem diniBesselOrderRoot_nonneg {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    0 ≤ diniBesselOrderRoot ν k := by
  rcases hν.eq_or_lt with rfl | hν_pos
  · cases k with
    | zero => rw [diniBesselOrderRoot_zero_zero]
    | succ k =>
      rw [diniBesselOrderRoot_zero_succ]
      exact (besselJDerivPosZero_pos (le_rfl : 0 ≤ (0 : ℝ)) k).le
  · rw [diniBesselOrderRoot_of_pos hν_pos]
    exact (besselJDerivPosZero_pos hν k).le

/-- Characterization of strict positivity: for `ν ≥ 0`,
`0 < diniBesselOrderRoot ν k ↔ ν ≠ 0 ∨ k ≠ 0`. -/
theorem diniBesselOrderRoot_pos_iff {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    0 < diniBesselOrderRoot ν k ↔ ν ≠ 0 ∨ k ≠ 0 := by
  rcases hν.eq_or_lt with rfl | hν_pos
  · cases k with
    | zero => simp
    | succ k =>
      simp [besselJDerivPosZero_pos (le_rfl : 0 ≤ (0 : ℝ)) k]
  · simp [hν_pos.ne', diniBesselOrderRoot_of_pos hν_pos, besselJDerivPosZero_pos hν k]

/-- Strict monotonicity of `k ↦ Real.diniBesselOrderRoot ν k` for every `ν ≥ 0`. -/
theorem strictMono_diniBesselOrderRoot {ν : ℝ} (hν : 0 ≤ ν) :
    StrictMono (diniBesselOrderRoot ν) := by
  rcases hν.eq_or_lt with rfl | hν_pos
  · rw [funext diniBesselOrderRoot_zero_eq_besselJOrderZero_one]
    exact strictMono_besselJOrderZero (by norm_num)
  · rw [show diniBesselOrderRoot ν = besselJDerivPosZero ν from
      funext (diniBesselOrderRoot_of_pos hν_pos)]
    exact strictMono_besselJDerivPosZero hν

/-- Divergence `diniBesselOrderRoot ν k → +∞` as `k → ∞` for every `ν ≥ 0`. -/
theorem tendsto_diniBesselOrderRoot_atTop {ν : ℝ} (hν : 0 ≤ ν) :
    Tendsto (diniBesselOrderRoot ν) atTop atTop := by
  rcases hν.eq_or_lt with rfl | hν_pos
  · rw [funext diniBesselOrderRoot_zero_eq_besselJOrderZero_one]
    exact tendsto_besselJOrderZero_atTop (by norm_num)
  · rw [show diniBesselOrderRoot ν = besselJDerivPosZero ν from
      funext (diniBesselOrderRoot_of_pos hν_pos)]
    exact tendsto_besselJDerivPosZero_atTop hν

/-- Every `Real.diniBesselOrderRoot ν k` (`ν ≥ 0`) is a root of `deriv (Real.besselJ ν)`
(including `μ_{0, 0} = 0`, where `besselJ 0` is smooth and `deriv (besselJ 0) 0 = 0`). -/
@[simp, grind =]
theorem deriv_besselJ_diniBesselOrderRoot {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    deriv (besselJ ν) (diniBesselOrderRoot ν k) = 0 := by
  rcases hν.eq_or_lt with rfl | hν_pos
  · cases k with
    | zero =>
      have h1 : besselJ 1 0 = 0 := by simp [besselJ_zero]
      simp [deriv_besselJ_zero, h1]
    | succ k =>
      rw [diniBesselOrderRoot_zero_succ]
      exact deriv_besselJ_besselJDerivPosZero le_rfl k
  · rw [diniBesselOrderRoot_of_pos hν_pos]
    exact deriv_besselJ_besselJDerivPosZero hν k

/-- Every positive critical point `besselJDerivPosZero ν k` (`ν ≥ 0`) satisfies
`J_ν(j'_{ν, k}) ≠ 0`. -/
theorem besselJ_besselJDerivPosZero_ne_zero {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    besselJ ν (besselJDerivPosZero ν k) ≠ 0 := fun hz ↦
  deriv_besselJ_ne_zero_of_eq_zero (by linarith) (besselJDerivPosZero_pos hν k) hz
    (deriv_besselJ_besselJDerivPosZero hν k)

/-- Every `Real.diniBesselOrderRoot ν k` (`ν ≥ 0`) satisfies `J_ν(diniBesselOrderRoot ν k) ≠ 0`. -/
theorem besselJ_diniBesselOrderRoot_ne_zero {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    besselJ ν (diniBesselOrderRoot ν k) ≠ 0 := by
  rcases hν.eq_or_lt with rfl | hν_pos
  · cases k with
    | zero => simp [besselJ_zero]
    | succ k =>
      rw [diniBesselOrderRoot_zero_succ]
      exact besselJ_besselJDerivPosZero_ne_zero le_rfl k
  · rw [diniBesselOrderRoot_of_pos hν_pos]
    exact besselJ_besselJDerivPosZero_ne_zero hν k

/-- The weighted `L²((0, 1), r dr)` norm-square constant of the unnormalized Dini–Bessel mode
`r ↦ J_ν(diniBesselOrderRoot ν k * r)`. -/
def diniBesselNormSq (ν : ℝ) (k : ℕ) : ℝ :=
  if ν = 0 ∧ k = 0 then 1 / 2
  else (1 / 2) * (1 - ν ^ 2 / (diniBesselOrderRoot ν k) ^ 2) *
    (besselJ ν (diniBesselOrderRoot ν k)) ^ 2

/-- Defining equation for `Real.diniBesselNormSq`. -/
theorem diniBesselNormSq_def (ν : ℝ) (k : ℕ) :
    diniBesselNormSq ν k =
      if ν = 0 ∧ k = 0 then 1 / 2
      else (1 / 2) * (1 - ν ^ 2 / (diniBesselOrderRoot ν k) ^ 2) *
        (besselJ ν (diniBesselOrderRoot ν k)) ^ 2 :=
  rfl

@[simp, grind =]
theorem diniBesselNormSq_zero_zero : diniBesselNormSq 0 0 = 1 / 2 := by
  simp [diniBesselNormSq_def]

@[simp, grind =]
theorem diniBesselNormSq_zero_succ (k : ℕ) :
    diniBesselNormSq 0 (k + 1) = (1 / 2) * (besselJ 0 (besselJDerivPosZero 0 k)) ^ 2 := by
  simp [diniBesselNormSq_def]

/-- For `ν > 0`, `Real.diniBesselNormSq ν k` equals
`(1 / 2) * (1 - ν^2 / (j'_{ν, k})^2) * J_ν(j'_{ν, k})^2`. -/
theorem diniBesselNormSq_of_pos {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    diniBesselNormSq ν k =
      (1 / 2) * (1 - ν ^ 2 / (besselJDerivPosZero ν k) ^ 2) *
        (besselJ ν (besselJDerivPosZero ν k)) ^ 2 := by
  rw [diniBesselNormSq_def, ite_eq_right (fun h ↦ hν.ne' h.1), diniBesselOrderRoot_of_pos hν]

/-- Strict positivity `0 < Real.diniBesselNormSq ν k` for every `ν ≥ 0` and `k : ℕ`. -/
theorem diniBesselNormSq_pos {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    0 < diniBesselNormSq ν k := by
  rcases hν.eq_or_lt with rfl | hν_pos
  · cases k with
    | zero => norm_num [diniBesselNormSq_zero_zero]
    | succ k =>
      rw [diniBesselNormSq_zero_succ]
      exact mul_pos (by norm_num)
        (sq_pos_of_ne_zero (besselJ_besselJDerivPosZero_ne_zero le_rfl k))
  · rw [diniBesselNormSq_of_pos hν_pos]
    have hlt : ν < besselJDerivPosZero ν k := lt_besselJDerivPosZero hν k
    have ha : 0 < besselJDerivPosZero ν k := besselJDerivPosZero_pos hν k
    have hdiv : ν ^ 2 / (besselJDerivPosZero ν k) ^ 2 < 1 := by
      rw [div_lt_one (sq_pos_of_pos ha)]
      exact pow_lt_pow_left₀ hlt hν two_ne_zero
    exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hdiv))
      (sq_pos_of_ne_zero (besselJ_besselJDerivPosZero_ne_zero hν k))

/-- The normalized **Dini–Bessel radial mode**
`ϕ^{\mathrm{DB}}_{ν, k}(r) = J_ν(diniBesselOrderRoot ν k * r) / √(diniBesselNormSq ν k)`. -/
def diniBesselMode (ν : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  besselJ ν (diniBesselOrderRoot ν k * r) / √(diniBesselNormSq ν k)

/-- Defining equation for `Real.diniBesselMode`. -/
theorem diniBesselMode_def (ν : ℝ) (k : ℕ) (r : ℝ) :
    diniBesselMode ν k r =
      besselJ ν (diniBesselOrderRoot ν k * r) / √(diniBesselNormSq ν k) :=
  rfl

/-- Constant zero-eigenvalue Neumann mode `diniBesselMode 0 0 r = √2`. -/
@[simp, grind =]
theorem diniBesselMode_zero_zero (r : ℝ) : diniBesselMode 0 0 r = √2 := by
  rw [diniBesselMode_def, diniBesselOrderRoot_zero_zero, zero_mul, besselJ_zero, ite_eq_left rfl,
    diniBesselNormSq_zero_zero, one_div, ← sqrt_inv]
  norm_num

/-- Continuity of `Real.diniBesselMode ν k` on `ℝ` for every `ν ≥ 0`. -/
theorem continuous_diniBesselMode {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    Continuous (diniBesselMode ν k) :=
  ((continuous_besselJ hν).comp (continuous_const.mul continuous_id)).div_const _

/-- Smoothness (`C^∞`) of `Real.diniBesselMode ν k` on `(0, ∞)` for every `ν ≥ 0`. -/
theorem contDiffOn_diniBesselMode {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    ContDiffOn ℝ ∞ (diniBesselMode ν k) (Ioi 0) := by
  by_cases h00 : ν = 0 ∧ k = 0
  · rcases h00 with ⟨rfl, rfl⟩
    rw [show diniBesselMode 0 0 = fun _ ↦ √2 from funext diniBesselMode_zero_zero]
    exact contDiffOn_const
  · have ha : 0 < diniBesselOrderRoot ν k :=
      (diniBesselOrderRoot_pos_iff hν k).mpr (not_and_or.mp h00)
    have hmul : ContDiffOn ℝ ∞ (fun r : ℝ ↦ diniBesselOrderRoot ν k * r) (Ioi 0) :=
      (contDiff_const.mul contDiff_id).contDiffOn
    exact ((contDiffOn_besselJ ν).comp hmul fun _ (hr : 0 < _) ↦ mul_pos ha hr).div_const _

/-- Homogeneous Neumann boundary condition `deriv (diniBesselMode ν k) 1 = 0` for `ν ≥ 0`. -/
@[simp, grind =]
theorem deriv_diniBesselMode_one {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    deriv (diniBesselMode ν k) 1 = 0 := by
  by_cases h00 : ν = 0 ∧ k = 0
  · rcases h00 with ⟨rfl, rfl⟩
    rw [show diniBesselMode 0 0 = fun _ ↦ √2 from funext diniBesselMode_zero_zero]
    simp
  · set a := diniBesselOrderRoot ν k
    have ha : 0 < a := (diniBesselOrderRoot_pos_iff hν k).mpr (not_and_or.mp h00)
    have hlin : HasDerivAt (fun t : ℝ ↦ a * t) a 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_mul a
    have h : HasDerivAt (diniBesselMode ν k)
        (deriv (besselJ ν) (a * 1) * a / √(diniBesselNormSq ν k)) 1 :=
      ((hasDerivAt_besselJ ν (by simpa using ha)).differentiableAt.hasDerivAt.comp (1 : ℝ)
        hlin).div_const √(diniBesselNormSq ν k)
    rw [h.deriv, mul_one, deriv_besselJ_diniBesselOrderRoot hν k, zero_mul, zero_div]

/-- Scaled Bessel differential equation for `Real.diniBesselMode ν k` on `(0, ∞)` (`ν ≥ 0`). -/
theorem diniBesselMode_ode {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * deriv (deriv (diniBesselMode ν k)) r + r * deriv (diniBesselMode ν k) r +
      ((diniBesselOrderRoot ν k) ^ 2 * r ^ 2 - ν ^ 2) * diniBesselMode ν k r = 0 := by
  by_cases h00 : ν = 0 ∧ k = 0
  · rcases h00 with ⟨rfl, rfl⟩
    rw [show diniBesselMode 0 0 = fun _ ↦ √2 from funext diniBesselMode_zero_zero]
    simp
  · have ha : 0 < diniBesselOrderRoot ν k :=
      (diniBesselOrderRoot_pos_iff hν k).mpr (not_and_or.mp h00)
    exact scaled_besselJ_div_ode_pos ν ha √(diniBesselNormSq ν k) hr

/-- The **Dini–Bessel Liouville envelope**
`ψ^{\mathrm{DB}}_{ν, k}(r) = diniBesselMode ν k r * √r`. -/
def diniBesselEnvelope (ν : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  diniBesselMode ν k r * √r

/-- Defining equation for `Real.diniBesselEnvelope`. -/
theorem diniBesselEnvelope_def (ν : ℝ) (k : ℕ) (r : ℝ) :
    diniBesselEnvelope ν k r = diniBesselMode ν k r * √r :=
  rfl

@[simp, grind =]
theorem diniBesselEnvelope_zero (ν : ℝ) (k : ℕ) : diniBesselEnvelope ν k 0 = 0 := by
  rw [diniBesselEnvelope_def, sqrt_zero, mul_zero]

@[simp, grind =]
theorem diniBesselEnvelope_zero_zero (r : ℝ) : diniBesselEnvelope 0 0 r = √2 * √r := by
  rw [diniBesselEnvelope_def, diniBesselMode_zero_zero]

/-- Continuity of `Real.diniBesselEnvelope ν k` on `ℝ` for every `ν ≥ 0`. -/
theorem continuous_diniBesselEnvelope {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    Continuous (diniBesselEnvelope ν k) :=
  (continuous_diniBesselMode hν k).mul continuous_sqrt

/-- **Unnormalized Dini–Bessel orthogonality** on `[0, 1]` for every real order `ν ≥ 0`:
`∫ r in 0..1, r * J_ν(μ_{ν, j} * r) * J_ν(μ_{ν, k} * r)` equals
`diniBesselNormSq ν k` when `j = k` and `0` otherwise. -/
theorem integral_mul_besselJ_diniBesselOrderRoot_mul {ν : ℝ} (hν : 0 ≤ ν) (j k : ℕ) :
    (∫ r in (0 : ℝ)..1,
        r * besselJ ν (diniBesselOrderRoot ν j * r) *
          besselJ ν (diniBesselOrderRoot ν k * r)) =
      if j = k then diniBesselNormSq ν k else 0 := by
  set a := diniBesselOrderRoot ν j
  set b := diniBesselOrderRoot ν k
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl]
    by_cases h00 : ν = 0 ∧ j = 0
    · rcases h00 with ⟨rfl, rfl⟩
      have heq : (∫ r in (0 : ℝ)..1,
          r * besselJ 0 (diniBesselOrderRoot 0 0 * r) *
            besselJ 0 (diniBesselOrderRoot 0 0 * r)) = ∫ r in (0 : ℝ)..1, r := by
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        simp [besselJ_zero]
      rw [heq, diniBesselNormSq_zero_zero, integral_id]
      norm_num
    · have ha : 0 < a := (diniBesselOrderRoot_pos_iff hν j).mpr (not_and_or.mp h00)
      rw [diniBesselNormSq_def, ite_eq_right h00]
      have hlom := integral_zero_one_mul_besselJ_mul_sq hν ha
      rw [deriv_besselJ_diniBesselOrderRoot hν j] at hlom
      simpa [sq, mul_assoc] using hlom
  · rw [ite_eq_right hjk]
    have hab : a ≠ b := fun heq ↦ hjk ((strictMono_diniBesselOrderRoot hν).injective heq)
    have ha0 : 0 ≤ a := diniBesselOrderRoot_nonneg hν j
    have hb0 : 0 ≤ b := diniBesselOrderRoot_nonneg hν k
    have hsq : a ^ 2 - b ^ 2 ≠ 0 := by
      intro h0
      rcases mul_eq_zero.mp (show (a - b) * (a + b) = 0 by linarith) with h1 | h2
      · exact hab (sub_eq_zero.mp h1)
      · exact hab (by linarith)
    have ha_case : 0 < a ∨ a = 0 ∧ ν = 0 := by
      rcases ha0.eq_or_lt with h0 | hpos
      · right
        refine ⟨h0.symm, ?_⟩
        by_contra hν_ne
        exact ((diniBesselOrderRoot_pos_iff hν j).mpr (Or.inl hν_ne)).ne h0
      · exact Or.inl hpos
    have hb_case : 0 < b ∨ b = 0 ∧ ν = 0 := by
      rcases hb0.eq_or_lt with h0 | hpos
      · right
        refine ⟨h0.symm, ?_⟩
        by_contra hν_ne
        exact ((diniBesselOrderRoot_pos_iff hν k).mpr (Or.inl hν_ne)).ne h0
      · exact Or.inl hpos
    have hlom := sub_sq_mul_integral_zero_one_mul_besselJ_mul hν ha_case hb_case
    rw [deriv_besselJ_diniBesselOrderRoot hν j, deriv_besselJ_diniBesselOrderRoot hν k] at hlom
    simp only [mul_zero, zero_mul, sub_self] at hlom
    exact (mul_eq_zero.mp hlom).resolve_left hsq

/-- **Orthonormality of `Real.diniBesselMode` on `(0, 1)` with weight `r`** for `ν ≥ 0`. -/
theorem integral_diniBesselMode_mul_self_weight {ν : ℝ} (hν : 0 ≤ ν) (j k : ℕ) :
    (∫ r, diniBesselMode ν j r * diniBesselMode ν k r * r
        ∂volume.restrict (Ioo (0 : ℝ) 1)) =
      if j = k then 1 else 0 := by
  have hcj := diniBesselNormSq_pos hν j
  have hck := diniBesselNormSq_pos hν k
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hpull : (∫ r in (0 : ℝ)..1, diniBesselMode ν j r * diniBesselMode ν k r * r) =
      (√(diniBesselNormSq ν j) * √(diniBesselNormSq ν k))⁻¹ *
        ∫ r in (0 : ℝ)..1,
          r * besselJ ν (diniBesselOrderRoot ν j * r) *
            besselJ ν (diniBesselOrderRoot ν k * r) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    simp only [diniBesselMode_def]
    field_simp [(sqrt_pos.mpr hcj).ne', (sqrt_pos.mpr hck).ne']
  rw [hpull, integral_mul_besselJ_diniBesselOrderRoot_mul hν]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl, ite_eq_left rfl, mul_self_sqrt hcj.le, inv_mul_cancel₀ hcj.ne']
  · rw [ite_eq_right hjk, ite_eq_right hjk, mul_zero]

/-- **Orthonormality of `Real.diniBesselEnvelope` on `0..1`** for `ν ≥ 0`. -/
theorem integral_diniBesselEnvelope_mul {ν : ℝ} (hν : 0 ≤ ν) (j k : ℕ) :
    (∫ r in (0 : ℝ)..1, diniBesselEnvelope ν j r * diniBesselEnvelope ν k r) =
      if j = k then 1 else 0 := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_diniBesselMode_mul_self_weight hν j k]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  simp only [diniBesselEnvelope_def]
  have hsq : √r * √r = r := mul_self_sqrt hr.1.le
  linear_combination diniBesselMode ν j r * diniBesselMode ν k r * hsq

end Real

end
