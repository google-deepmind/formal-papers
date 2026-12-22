/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Radial Elliptic Weights for Regularized `p`-Laplace Equations

This module defines `TauCeti.PDE.RadialEllipticWeight`, an abstract smooth positive radial weight
`μ(s)` on `[0, ∞)` with global bounds `cLo ≤ μ(s) ≤ cHi` and scale-invariant logarithmic
derivative bounds `-θLo ≤ 2 s μ'(s) / μ(s) ≤ θHi` (`θLo < 1`), together with:

* Pointwise potential `energy`, flux `flux`, scaled gradient map `vMap`, and linearized matrix
  `diffMatrix`, with scale-invariant and global ellipticity, monotonicity, Lipschitz, strong
  convexity, and `V`-Caccioppoli comparison inequalities.
* Concrete instantiations `superquadWeight` (`2 ≤ p`, `0 < ε ≤ 1 < K`) and `subquadWeight`
  (`1 < p ≤ 2`, `0 < ε`, `0 < δ`) whose scale-invariant constants depend only on `p`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Matrix NNReal Topology

namespace TauCeti.PDE

/-! ### 1. Abstract Radial Elliptic Weight and Scalar Bounds -/

/-- A smooth, uniformly bounded, radial elliptic weight `μ : ℝ → ℝ` on `[0, ∞)` with
scale-invariant logarithmic derivative bounds `-θLo ≤ 2 s μ'(s) / μ(s) ≤ θHi` (`θLo < 1`). -/
structure RadialEllipticWeight where
  /-- Radial weight profile `μ(s)` evaluated at `s = ‖ξ‖²`. -/
  μ : ℝ → ℝ
  /-- Strict margin `dom > 0` such that `μ` is smooth on `(-dom, ∞)`. -/
  dom : ℝ
  hdom : 0 < dom
  /-- Uniform lower ellipticity bound `0 < cLo ≤ μ(s)` for `s ≥ 0`. -/
  cLo : ℝ
  /-- Uniform upper ellipticity bound `μ(s) ≤ cHi` for `s ≥ 0`. -/
  cHi : ℝ
  /-- Scale-invariant lower logarithmic derivative bound (`0 ≤ θLo < 1`). -/
  θLo : ℝ
  /-- Scale-invariant upper logarithmic derivative bound (`0 ≤ θHi`). -/
  θHi : ℝ
  hc_lo : 0 < cLo
  hθ_lo_lt : θLo < 1
  hθ_lo_nonneg : 0 ≤ θLo
  hθ_hi_nonneg : 0 ≤ θHi
  hμ_smooth : ContDiffOn ℝ ∞ μ (Ioi (-dom))
  hμ_bounds : ∀ s : ℝ, 0 ≤ s → cLo ≤ μ s ∧ μ s ≤ cHi
  hμ_deriv : ∀ s : ℝ, 0 ≤ s →
    -θLo * μ s ≤ 2 * s * deriv μ s ∧ 2 * s * deriv μ s ≤ θHi * μ s

namespace RadialEllipticWeight

variable (w : RadialEllipticWeight)

theorem μ_pos {s : ℝ} (hs : 0 ≤ s) : 0 < w.μ s :=
  w.hc_lo.trans_le (w.hμ_bounds s hs).1

theorem μ_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ w.μ s := (w.μ_pos hs).le

theorem c_lo_le_c_hi : w.cLo ≤ w.cHi :=
  (w.hμ_bounds 0 le_rfl).1.trans (w.hμ_bounds 0 le_rfl).2

theorem c_hi_pos : 0 < w.cHi := w.hc_lo.trans_le w.c_lo_le_c_hi

theorem one_sub_θ_lo_pos : 0 < 1 - w.θLo := sub_pos.mpr w.hθ_lo_lt

theorem one_add_θ_hi_pos : 0 < 1 + w.θHi := by linarith [w.hθ_hi_nonneg]

theorem one_sub_half_θ_lo_pos : 0 < 1 - w.θLo / 2 := by linarith [w.hθ_lo_lt]

theorem contDiffAt_μ {s : ℝ} (hs : 0 ≤ s) : ContDiffAt ℝ ∞ w.μ s :=
  w.hμ_smooth.contDiffAt (isOpen_Ioi.mem_nhds (show -w.dom < s by linarith [w.hdom]))

theorem hasDerivAt_μ {s : ℝ} (hs : 0 ≤ s) : HasDerivAt w.μ (deriv w.μ s) s :=
  ((w.contDiffAt_μ hs).differentiableAt (by simp)).hasDerivAt

theorem continuousOn_μ_Ici : ContinuousOn w.μ (Ici 0) :=
  w.hμ_smooth.continuousOn.mono fun s hs ↦ show -w.dom < s by
    have : 0 ≤ s := hs; linarith [w.hdom]

theorem continuousOn_deriv_μ_Ici : ContinuousOn (deriv w.μ) (Ici 0) :=
  (w.hμ_smooth.deriv_of_isOpen isOpen_Ioi (m := ∞) (by simp)).continuousOn.mono fun s hs ↦
    show -w.dom < s by have : 0 ≤ s := hs; linarith [w.hdom]

/-- Monotonicity power comparison for `μ`: for `0 < s₁ ≤ s₂`,
`(s₁ / s₂) ^ (θLo / 2) * μ s₁ ≤ μ s₂ ≤ (s₂ / s₁) ^ (θHi / 2) * μ s₁`. -/
theorem μ_ratio_bounds {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hle : s₁ ≤ s₂) :
    (s₁ / s₂) ^ (w.θLo / 2) * w.μ s₁ ≤ w.μ s₂ ∧
      w.μ s₂ ≤ (s₂ / s₁) ^ (w.θHi / 2) * w.μ s₁ := by
  have hs₂ : 0 < s₂ := hs₁.trans_le hle
  have hpow_deriv : ∀ (α s : ℝ), 0 < s →
      HasDerivAt (fun t : ℝ ↦ t ^ α * w.μ t)
        (s ^ (α - 1) * (α * w.μ s + s * deriv w.μ s)) s := fun α s hs0 ↦ by
    have hd := ((hasDerivAt_id' s).rpow_const (p := α) (Or.inl hs0.ne')).fun_mul
      (w.hasDerivAt_μ hs0.le)
    convert hd using 1
    have hsp : s ^ α = s ^ (α - 1) * s := by rw [← Real.rpow_add_one hs0.ne']; ring_nf
    rw [hsp]; ring
  constructor
  · have hmono : MonotoneOn (fun s ↦ s ^ (w.θLo / 2) * w.μ s) (Icc s₁ s₂) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc s₁ s₂)
      · exact (continuousOn_id.rpow_const fun s (hs : s ∈ Icc s₁ s₂) ↦
            Or.inl (hs₁.trans_le hs.1).ne').mul
          (w.continuousOn_μ_Ici.mono fun s (hs : s ∈ Icc s₁ s₂) ↦ (hs₁.trans_le hs.1).le)
      · intro s hs
        rw [interior_Icc] at hs
        exact (hpow_deriv _ s (hs₁.trans hs.1)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hs0 : 0 < s := hs₁.trans hs.1
        rw [(hpow_deriv _ s hs0).deriv]
        exact mul_nonneg (Real.rpow_nonneg hs0.le _) (by linarith [(w.hμ_deriv s hs0.le).1])
    have h12 := hmono (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
    dsimp only at h12
    rw [Real.div_rpow hs₁.le hs₂.le _, div_mul_eq_mul_div,
      div_le_iff₀ (Real.rpow_pos_of_pos hs₂ _)]
    linarith
  · have hanti : AntitoneOn (fun s ↦ s ^ (-(w.θHi / 2)) * w.μ s) (Icc s₁ s₂) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc s₁ s₂)
      · exact (continuousOn_id.rpow_const fun s (hs : s ∈ Icc s₁ s₂) ↦
            Or.inl (hs₁.trans_le hs.1).ne').mul
          (w.continuousOn_μ_Ici.mono fun s (hs : s ∈ Icc s₁ s₂) ↦ (hs₁.trans_le hs.1).le)
      · intro s hs
        rw [interior_Icc] at hs
        exact (hpow_deriv _ s (hs₁.trans hs.1)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hs0 : 0 < s := hs₁.trans hs.1
        rw [(hpow_deriv _ s hs0).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hs0.le _)
          (by linarith [(w.hμ_deriv s hs0.le).2])
    have h12 := hanti (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
    dsimp only at h12
    rw [Real.rpow_neg hs₂.le, Real.rpow_neg hs₁.le, inv_mul_eq_div, inv_mul_eq_div,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hs₂ _) (Real.rpow_pos_of_pos hs₁ _)] at h12
    rw [Real.div_rpow hs₂.le hs₁.le _, div_mul_eq_mul_div,
      le_div_iff₀ (Real.rpow_pos_of_pos hs₁ _)]
    linarith

/-- If `θLo = 0`, `μ` is monotone on `[0, ∞)`. -/
theorem monotoneOn_μ_of_θ_lo_eq_zero (hθ : w.θLo = 0) : MonotoneOn w.μ (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0) w.continuousOn_μ_Ici
  · intro s hs; exact (w.hasDerivAt_μ (interior_subset hs)).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    have hs0 : 0 < s := hs
    have h := (w.hμ_deriv s hs0.le).1
    rw [hθ, neg_zero, zero_mul] at h; nlinarith

/-- If `θHi = 0`, `μ` is antitone on `[0, ∞)`. -/
theorem antitoneOn_μ_of_θ_hi_eq_zero (hθ : w.θHi = 0) : AntitoneOn w.μ (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0) w.continuousOn_μ_Ici
  · intro s hs; exact (w.hasDerivAt_μ (interior_subset hs)).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    have hs0 : 0 < s := hs
    have h := (w.hμ_deriv s hs0.le).2
    rw [hθ, zero_mul] at h; nlinarith

/-- `r ↦ μ(r^2) * r` is monotone on `[0, ∞)`. -/
theorem monotoneOn_μ_sq_mul : MonotoneOn (fun r : ℝ ↦ w.μ (r ^ 2) * r) (Ici 0) := by
  have hd_at : ∀ r : ℝ, HasDerivAt (fun t : ℝ ↦ w.μ (t ^ 2) * t)
      (2 * r ^ 2 * deriv w.μ (r ^ 2) + w.μ (r ^ 2)) r := fun r ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ w.μ (t ^ 2)) (deriv w.μ (r ^ 2) * (2 * r ^ 1)) r :=
      HasDerivAt.comp (h := fun t : ℝ ↦ t ^ 2) r (w.hasDerivAt_μ (sq_nonneg r))
        (by simpa using hasDerivAt_pow 2 r)
    convert h1.fun_mul (hasDerivAt_id' r) using 1; ring
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · exact (w.continuousOn_μ_Ici.comp (continuous_pow 2).continuousOn
      fun r _ ↦ sq_nonneg r).mul continuousOn_id
  · intro r _; exact (hd_at r).differentiableAt.differentiableWithinAt
  · intro r _
    rw [(hd_at r).deriv]
    nlinarith [(w.hμ_deriv (r ^ 2) (sq_nonneg r)).1, w.μ_nonneg (sq_nonneg r), w.one_sub_θ_lo_pos]

/-- `r ↦ √(μ(r^2)) * r` is monotone on `[0, ∞)`. -/
theorem monotoneOn_sqrt_μ_sq_mul :
    MonotoneOn (fun r : ℝ ↦ Real.sqrt (w.μ (r ^ 2)) * r) (Ici 0) := by
  have hd_at : ∀ r : ℝ, HasDerivAt (fun t : ℝ ↦ Real.sqrt (w.μ (t ^ 2)) * t)
      ((2 * r ^ 2 * deriv w.μ (r ^ 2) + 2 * w.μ (r ^ 2)) / (2 * Real.sqrt (w.μ (r ^ 2)))) r := by
    intro r
    have hpos := w.μ_pos (sq_nonneg r)
    have hsq : 0 < Real.sqrt (w.μ (r ^ 2)) := Real.sqrt_pos.mpr hpos
    have h1 : HasDerivAt (fun t : ℝ ↦ w.μ (t ^ 2)) (deriv w.μ (r ^ 2) * (2 * r ^ 1)) r :=
      HasDerivAt.comp (h := fun t : ℝ ↦ t ^ 2) r (w.hasDerivAt_μ (sq_nonneg r))
        (by simpa using hasDerivAt_pow 2 r)
    convert (h1.sqrt hpos.ne').fun_mul (hasDerivAt_id' r) using 1
    field_simp [hsq.ne']
    rw [Real.sq_sqrt hpos.le]
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · exact ((w.continuousOn_μ_Ici.comp (continuous_pow 2).continuousOn
      fun r _ ↦ sq_nonneg r).sqrt).mul continuousOn_id
  · intro r _; exact (hd_at r).differentiableAt.differentiableWithinAt
  · intro r _
    rw [(hd_at r).deriv]
    have hsq : 0 < Real.sqrt (w.μ (r ^ 2)) := Real.sqrt_pos.mpr (w.μ_pos (sq_nonneg r))
    exact div_nonneg (by
      nlinarith [(w.hμ_deriv (r ^ 2) (sq_nonneg r)).1, w.μ_nonneg (sq_nonneg r),
        w.one_sub_θ_lo_pos]) (by positivity)

/-- Scale-invariant comparison between `μ(s) * s` and `(1/2) ∫_0^s μ(t) dt`. -/
theorem μ_mul_le_energy_scalar {s : ℝ} (hs : 0 ≤ s) :
    w.μ s * s ≤ 4 * 2 ^ (w.θHi / 2) * ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..s, w.μ t) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  have hint1 : IntervalIntegrable w.μ volume 0 (s / 2) :=
    (w.continuousOn_μ_Ici.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (half_pos hs_pos).le
  have hint2 : IntervalIntegrable w.μ volume (s / 2) s :=
    (w.continuousOn_μ_Ici.mono fun t (ht : t ∈ Icc (s / 2) s) ↦
      (half_pos hs_pos).le.trans ht.1).intervalIntegrable_of_Icc (half_le_self hs)
  have hsplit : ∫ t in (0 : ℝ)..s, w.μ t =
      (∫ t in (0 : ℝ)..(s / 2), w.μ t) + ∫ t in (s / 2)..s, w.μ t :=
    (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hnonneg1 : 0 ≤ ∫ t in (0 : ℝ)..(s / 2), w.μ t :=
    intervalIntegral.integral_nonneg (half_pos hs_pos).le fun t ht ↦ w.μ_nonneg ht.1
  have hlow : ∀ t ∈ Icc (s / 2) s, (2 : ℝ) ^ (-(w.θHi / 2)) * w.μ s ≤ w.μ t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (half_pos hs_pos) ht.1
    have hst : s / t ≤ 2 := by rw [div_le_iff₀ ht0]; linarith [ht.1]
    have h2 : w.μ s ≤ 2 ^ (w.θHi / 2) * w.μ t := (w.μ_ratio_bounds ht0 ht.2).2.trans
      (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (div_nonneg hs ht0.le) hst (by linarith [w.hθ_hi_nonneg]))
        (w.μ_nonneg ht0.le))
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_mul_le_iff₀ (by positivity)]
    exact h2
  have hconst : (2 : ℝ) ^ (-(w.θHi / 2)) * w.μ s * (s / 2) ≤ ∫ t in (s / 2)..s, w.μ t := by
    calc (2 : ℝ) ^ (-(w.θHi / 2)) * w.μ s * (s / 2)
        = ∫ _ in (s / 2)..s, (2 : ℝ) ^ (-(w.θHi / 2)) * w.μ s := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ t in (s / 2)..s, w.μ t :=
          intervalIntegral.integral_mono_on (half_le_self hs) intervalIntegrable_const hint2 hlow
  have hinv : (2 : ℝ) ^ (w.θHi / 2) * (2 : ℝ) ^ (-(w.θHi / 2)) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
  have hmul := mul_le_mul_of_nonneg_left (show (2 : ℝ) ^ (-(w.θHi / 2)) * w.μ s * (s / 2) ≤
      ∫ t in (0 : ℝ)..s, w.μ t by linarith) (by positivity : (0 : ℝ) ≤ 2 * 2 ^ (w.θHi / 2))
  calc w.μ s * s = 2 * 2 ^ (w.θHi / 2) * (2 ^ (-(w.θHi / 2)) * w.μ s * (s / 2)) := by
        have : 2 ^ (w.θHi / 2) * (2 ^ (-(w.θHi / 2)) * w.μ s * (s / 2)) =
            (2 ^ (w.θHi / 2) * 2 ^ (-(w.θHi / 2))) * (w.μ s * (s / 2)) := by ring
        rw [mul_assoc, this, hinv]; ring
    _ ≤ 2 * 2 ^ (w.θHi / 2) * ∫ t in (0 : ℝ)..s, w.μ t := hmul
    _ = 4 * 2 ^ (w.θHi / 2) * ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..s, w.μ t) := by ring

/-! ### 2. Vector Potential, Flux, `V`-Map, and Scale-Invariant Bounds -/

section NormedDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- Potential energy density `F(ξ) = (1/2) ∫_0^{‖ξ‖^2} μ(s) ds`. -/
def energy (ξ : E) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..‖ξ‖ ^ 2, w.μ s

theorem energy_def (ξ : E) :
    w.energy ξ = (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..‖ξ‖ ^ 2, w.μ s := by rfl

@[simp] theorem energy_zero : w.energy (0 : E) = 0 := by simp [energy]

/-- Quadratic bounds on `w.energy`. -/
theorem energy_bounds (ξ : E) :
    (1 / 2 : ℝ) * w.cLo * ‖ξ‖ ^ 2 ≤ w.energy ξ ∧
      w.energy ξ ≤ (1 / 2 : ℝ) * w.cHi * ‖ξ‖ ^ 2 := by
  have hs : 0 ≤ ‖ξ‖ ^ 2 := sq_nonneg _
  have hint : IntervalIntegrable w.μ volume 0 (‖ξ‖ ^ 2) :=
    (w.continuousOn_μ_Ici.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs
  constructor
  · rw [energy]
    have hle : w.cLo * ‖ξ‖ ^ 2 ≤ ∫ s in (0 : ℝ)..‖ξ‖ ^ 2, w.μ s := by
      calc w.cLo * ‖ξ‖ ^ 2 = ∫ _ in (0 : ℝ)..‖ξ‖ ^ 2, w.cLo := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
        _ ≤ ∫ s in (0 : ℝ)..‖ξ‖ ^ 2, w.μ s :=
            intervalIntegral.integral_mono_on hs intervalIntegrable_const hint
              fun s hs' ↦ (w.hμ_bounds s hs'.1).1
    linarith
  · rw [energy]
    have hle : ∫ s in (0 : ℝ)..‖ξ‖ ^ 2, w.μ s ≤ w.cHi * ‖ξ‖ ^ 2 := by
      calc ∫ s in (0 : ℝ)..‖ξ‖ ^ 2, w.μ s
          ≤ ∫ _ in (0 : ℝ)..‖ξ‖ ^ 2, w.cHi :=
            intervalIntegral.integral_mono_on hs hint intervalIntegrable_const
              fun s hs' ↦ (w.hμ_bounds s hs'.1).2
        _ = w.cHi * ‖ξ‖ ^ 2 := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    linarith

theorem energy_nonneg (ξ : E) : 0 ≤ w.energy ξ :=
  le_trans (by positivity [w.hc_lo]) (w.energy_bounds ξ).1

end NormedDefs

section NormedSpaceDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Flux vector field `A(ξ) = μ(‖ξ‖^2) • ξ`. -/
def flux (ξ : E) : E := w.μ (‖ξ‖ ^ 2) • ξ

theorem flux_def (ξ : E) : w.flux ξ = w.μ (‖ξ‖ ^ 2) • ξ := by rfl

@[simp] theorem flux_zero : w.flux (0 : E) = 0 := by simp [flux]

/-- Scaled gradient map `V(ξ) = √(μ(‖ξ‖^2)) • ξ`. -/
def vMap (ξ : E) : E := Real.sqrt (w.μ (‖ξ‖ ^ 2)) • ξ

theorem vMap_def (ξ : E) : w.vMap ξ = Real.sqrt (w.μ (‖ξ‖ ^ 2)) • ξ := by rfl

@[simp] theorem vMap_zero : w.vMap (0 : E) = 0 := by simp [vMap]

theorem norm_vMap_sq (ξ : E) : ‖w.vMap ξ‖ ^ 2 = w.μ (‖ξ‖ ^ 2) * ‖ξ‖ ^ 2 := by
  rw [vMap, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (w.μ_nonneg (sq_nonneg _))]

theorem norm_vMap (ξ : E) : ‖w.vMap ξ‖ = Real.sqrt (w.μ (‖ξ‖ ^ 2)) * ‖ξ‖ := by
  rw [vMap, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

theorem norm_flux (ξ : E) : ‖w.flux ξ‖ = w.μ (‖ξ‖ ^ 2) * ‖ξ‖ := by
  rw [flux, norm_smul, Real.norm_of_nonneg (w.μ_nonneg (sq_nonneg _))]

theorem norm_vMap_sq_le_energy (ξ : E) :
    ‖w.vMap ξ‖ ^ 2 ≤ 4 * 2 ^ (w.θHi / 2) * w.energy ξ := by
  rw [w.norm_vMap_sq, energy]
  exact w.μ_mul_le_energy_scalar (sq_nonneg _)

end NormedSpaceDefs

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem hasDerivAt_segment (ζ ξ : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ζ + s • (ξ - ζ)) (ξ - ζ) t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (ξ - ζ)).const_add ζ

private theorem segment_norm_bounds {ξ ξ₀ x : E}
    (hfar : ‖ξ - ξ₀‖ < max ‖ξ‖ ‖ξ₀‖ / 2) (hx : x ∈ segment ℝ ξ₀ ξ) :
    max ‖ξ‖ ‖ξ₀‖ / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ max ‖ξ‖ ‖ξ₀‖ := by
  set M := max ‖ξ‖ ‖ξ₀‖
  rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
  have hhi : ‖a • ξ₀ + b • ξ‖ ≤ M := by
    calc ‖a • ξ₀ + b • ξ‖ ≤ a * ‖ξ₀‖ + b * ‖ξ‖ := by
          have := norm_add_le (a • ξ₀) (b • ξ)
          rwa [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at this
      _ ≤ a * M + b * M := by
          gcongr
          · exact le_max_right _ _
          · exact le_max_left _ _
      _ = M := by rw [← add_mul, hab, one_mul]
  refine ⟨?_, hhi⟩
  rcases le_total ‖ξ₀‖ ‖ξ‖ with hle | hle
  · have hMeq : M = ‖ξ‖ := max_eq_left hle
    have hsub : ξ - (a • ξ₀ + b • ξ) = a • (ξ - ξ₀) := by
      calc ξ - (a • ξ₀ + b • ξ) = (1 : ℝ) • ξ - (a • ξ₀ + b • ξ) := by rw [one_smul]
        _ = (a + b) • ξ - (a • ξ₀ + b • ξ) := by rw [hab]
        _ = a • (ξ - ξ₀) := by module
    have h1 : ‖ξ - (a • ξ₀ + b • ξ)‖ = a * ‖ξ - ξ₀‖ := by
      rw [hsub, norm_smul, Real.norm_of_nonneg ha]
    have h2 : ‖ξ‖ - ‖a • ξ₀ + b • ξ‖ ≤ ‖ξ - (a • ξ₀ + b • ξ)‖ := norm_sub_norm_le _ _
    nlinarith [hb, norm_nonneg (ξ - ξ₀)]
  · have hMeq : M = ‖ξ₀‖ := max_eq_right hle
    have hsub : (a • ξ₀ + b • ξ) - ξ₀ = b • (ξ - ξ₀) := by
      calc (a • ξ₀ + b • ξ) - ξ₀ = (a • ξ₀ + b • ξ) - (1 : ℝ) • ξ₀ := by rw [one_smul]
        _ = (a • ξ₀ + b • ξ) - (a + b) • ξ₀ := by rw [hab]
        _ = b • (ξ - ξ₀) := by module
    have h1 : ‖(a • ξ₀ + b • ξ) - ξ₀‖ = b * ‖ξ - ξ₀‖ := by
      rw [hsub, norm_smul, Real.norm_of_nonneg hb]
    have h2 : ‖ξ₀‖ - ‖a • ξ₀ + b • ξ‖ ≤ ‖(a • ξ₀ + b • ξ) - ξ₀‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    nlinarith [ha, norm_nonneg (ξ - ξ₀)]

/-- Smoothness of `ξ ↦ μ(‖ξ‖^2)`. -/
theorem contDiff_μ_norm_sq : ContDiff ℝ ∞ (fun ξ : E ↦ w.μ (‖ξ‖ ^ 2)) :=
  contDiff_iff_contDiffAt.mpr fun ξ ↦
    (w.contDiffAt_μ (sq_nonneg ‖ξ‖)).comp ξ (contDiff_norm_sq ℝ).contDiffAt

/-- Smoothness of `w.flux`. -/
theorem contDiff_flux : ContDiff ℝ ∞ (w.flux : E → E) :=
  w.contDiff_μ_norm_sq.smul contDiff_id

/-- Smoothness of `w.vMap`. -/
theorem contDiff_vMap : ContDiff ℝ ∞ (w.vMap : E → E) := by
  have hsqrt : ContDiff ℝ ∞ (fun ξ : E ↦ Real.sqrt (w.μ (‖ξ‖ ^ 2))) := by
    have heq : (fun ξ : E ↦ Real.sqrt (w.μ (‖ξ‖ ^ 2))) =
        (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) ∘ fun ξ ↦ w.μ (‖ξ‖ ^ 2) :=
      funext fun ξ ↦ Real.sqrt_eq_rpow _
    rw [heq]
    exact contDiff_iff_contDiffAt.mpr fun ξ ↦
      (Real.contDiffAt_rpow_const_of_ne (p := (1 / 2 : ℝ))
        (w.μ_pos (sq_nonneg ‖ξ‖)).ne').comp ξ w.contDiff_μ_norm_sq.contDiffAt
  exact hsqrt.smul contDiff_id

/-- Fréchet derivative of `w.energy` is `⟪w.flux ξ, ·⟫`. -/
theorem hasFDerivAt_energy (ξ : E) :
    HasFDerivAt w.energy (innerSL ℝ (w.flux ξ)) ξ := by
  have hmem : ‖ξ‖ ^ 2 ∈ Ioi (-w.dom) := by
    change -w.dom < ‖ξ‖ ^ 2; linarith [w.hdom, sq_nonneg ‖ξ‖]
  have hF : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, w.μ s)
      ((1 / 2 : ℝ) * w.μ (‖ξ‖ ^ 2)) (‖ξ‖ ^ 2) := by
    have hcont : ContinuousAt w.μ (‖ξ‖ ^ 2) := (w.contDiffAt_μ (sq_nonneg ‖ξ‖)).continuousAt
    have hint : IntervalIntegrable w.μ volume 0 (‖ξ‖ ^ 2) :=
      (w.continuousOn_μ_Ici.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (sq_nonneg _)
    have hmeas : StronglyMeasurableAtFilter w.μ (𝓝 (‖ξ‖ ^ 2)) volume :=
      w.hμ_smooth.continuousOn.stronglyMeasurableAtFilter isOpen_Ioi (‖ξ‖ ^ 2) hmem
    exact (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont).const_mul _
  have hderiv : innerSL ℝ (w.flux ξ) =
      ((1 / 2 : ℝ) * w.μ (‖ξ‖ ^ 2)) • ((2 : ℕ) • innerSL ℝ ξ) := by
    ext η
    simp only [flux, innerSL_apply_apply, real_inner_smul_left, smul_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [hderiv]
  exact show HasFDerivAt ((fun t : ℝ ↦ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, w.μ s) ∘
      fun x : E ↦ ‖x‖ ^ 2) _ ξ from
    hF.comp_hasFDerivAt ξ (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt

/-- The derivative linear map of `w.flux` at `ξ`. -/
def fluxDeriv (ξ : E) : E →L[ℝ] E :=
  w.μ (‖ξ‖ ^ 2) • ContinuousLinearMap.id ℝ E +
    (2 * deriv w.μ (‖ξ‖ ^ 2)) • (innerSL ℝ ξ).smulRight ξ

theorem fluxDeriv_apply (ξ η : E) :
    w.fluxDeriv ξ η = w.μ (‖ξ‖ ^ 2) • η + (2 * deriv w.μ (‖ξ‖ ^ 2) * ⟪ξ, η⟫_ℝ) • ξ := by
  simp [fluxDeriv, smul_smul, mul_assoc]

theorem hasFDerivAt_flux (ξ : E) : HasFDerivAt w.flux (w.fluxDeriv ξ) ξ := by
  have hμ := (w.hasDerivAt_μ (sq_nonneg ‖ξ‖)).comp_hasFDerivAt ξ
    (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt
  have hsm := hμ.smul (hasFDerivAt_id ξ)
  have hderiv : w.fluxDeriv ξ =
      w.μ (‖ξ‖ ^ 2) • ContinuousLinearMap.id ℝ E +
        (deriv w.μ (‖ξ‖ ^ 2) • ((2 : ℕ) • innerSL ℝ ξ)).smulRight ξ := by
    ext η
    simp only [fluxDeriv_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat]
    congr 1; congr 1; ring
  rw [hderiv]
  exact hsm

/-- Scale-invariant quadratic form bounds on `w.fluxDeriv ξ`. -/
theorem inner_fluxDeriv_bounds (ξ η : E) :
    (1 - w.θLo) * w.μ (‖ξ‖ ^ 2) * ‖η‖ ^ 2 ≤ ⟪η, w.fluxDeriv ξ η⟫_ℝ ∧
      ⟪η, w.fluxDeriv ξ η⟫_ℝ ≤ (1 + w.θHi) * w.μ (‖ξ‖ ^ 2) * ‖η‖ ^ 2 := by
  rw [fluxDeriv_apply, inner_add_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm ξ η]
  have hcs : ⟪ξ, η⟫_ℝ ^ 2 ≤ ‖ξ‖ ^ 2 * ‖η‖ ^ 2 := by
    have h1 : |⟪ξ, η⟫_ℝ| ≤ ‖ξ‖ * ‖η‖ := abs_real_inner_le_norm ξ η
    have h2 : |⟪ξ, η⟫_ℝ| ^ 2 ≤ (‖ξ‖ * ‖η‖) ^ 2 := sq_le_sq' (by linarith [abs_nonneg ⟪ξ, η⟫_ℝ]) h1
    simpa only [sq_abs, mul_pow] using h2
  have hd := w.hμ_deriv (‖ξ‖ ^ 2) (sq_nonneg ‖ξ‖)
  have hμ := w.μ_nonneg (sq_nonneg ‖ξ‖)
  have hsq_eq : 2 * deriv w.μ (‖ξ‖ ^ 2) * ⟪ξ, η⟫_ℝ * ⟪ξ, η⟫_ℝ =
      2 * deriv w.μ (‖ξ‖ ^ 2) * ⟪ξ, η⟫_ℝ ^ 2 := by ring
  rw [hsq_eq]
  rcases le_or_gt (deriv w.μ (‖ξ‖ ^ 2)) 0 with hdn | hdp
  · constructor
    · have := mul_le_mul_of_nonpos_left hcs (by linarith : 2 * deriv w.μ (‖ξ‖ ^ 2) ≤ 0)
      have := mul_le_mul_of_nonneg_right hd.1 (sq_nonneg ‖η‖)
      linarith
    · have h1 : 2 * deriv w.μ (‖ξ‖ ^ 2) * ⟪ξ, η⟫_ℝ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      have h2 : 0 ≤ w.θHi * w.μ (‖ξ‖ ^ 2) * ‖η‖ ^ 2 :=
        mul_nonneg (mul_nonneg w.hθ_hi_nonneg hμ) (sq_nonneg _)
      linarith
  · constructor
    · have h1 : 0 ≤ 2 * deriv w.μ (‖ξ‖ ^ 2) * ⟪ξ, η⟫_ℝ ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      have h2 : 0 ≤ w.θLo * w.μ (‖ξ‖ ^ 2) * ‖η‖ ^ 2 :=
        mul_nonneg (mul_nonneg w.hθ_lo_nonneg hμ) (sq_nonneg _)
      linarith
    · have := mul_le_mul_of_nonneg_left hcs (by linarith : 0 ≤ 2 * deriv w.μ (‖ξ‖ ^ 2))
      have := mul_le_mul_of_nonneg_right hd.2 (sq_nonneg ‖η‖)
      linarith

/-- Symmetry of `w.fluxDeriv ξ`. -/
theorem inner_fluxDeriv_symm (ξ η ζ : E) :
    ⟪η, w.fluxDeriv ξ ζ⟫_ℝ = ⟪ζ, w.fluxDeriv ξ η⟫_ℝ := by
  simp only [fluxDeriv_apply, inner_add_right, inner_smul_right]
  rw [real_inner_comm η ζ, real_inner_comm η ξ, real_inner_comm ζ ξ]; ring

/-- Bilinear upper bound on `w.fluxDeriv ξ`. -/
theorem abs_inner_fluxDeriv_le (ξ η ζ : E) :
    |⟪η, w.fluxDeriv ξ ζ⟫_ℝ| ≤ (1 + w.θHi) * w.μ (‖ξ‖ ^ 2) * ‖η‖ * ‖ζ‖ := by
  have hpos : ∀ v : E, 0 ≤ ⟪v, w.fluxDeriv ξ v⟫_ℝ := fun v ↦
    le_trans (by positivity [w.one_sub_θ_lo_pos, w.μ_nonneg (sq_nonneg ‖ξ‖)])
      (w.inner_fluxDeriv_bounds ξ v).1
  have hcs_psd : ⟪η, w.fluxDeriv ξ ζ⟫_ℝ ^ 2 ≤
      ⟪η, w.fluxDeriv ξ η⟫_ℝ * ⟪ζ, w.fluxDeriv ξ ζ⟫_ℝ := by
    have hq : ∀ t : ℝ, 0 ≤ t ^ 2 * ⟪η, w.fluxDeriv ξ η⟫_ℝ +
        2 * t * ⟪η, w.fluxDeriv ξ ζ⟫_ℝ + ⟪ζ, w.fluxDeriv ξ ζ⟫_ℝ := fun t ↦ by
      have h0 := hpos (t • η + ζ)
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real] at h0
      rw [w.inner_fluxDeriv_symm ξ ζ η] at h0; linarith
    rcases eq_or_lt_of_le (hpos η) with hη0 | hηp
    · by_contra hgt
      push Not at hgt
      rw [← hη0, zero_mul] at hgt
      have hne : ⟪η, w.fluxDeriv ξ ζ⟫_ℝ ≠ 0 := fun h ↦ by simp [h] at hgt
      have h1 := hq (-(⟪ζ, w.fluxDeriv ξ ζ⟫_ℝ + 1) / (2 * ⟪η, w.fluxDeriv ξ ζ⟫_ℝ))
      rw [← hη0, mul_zero, zero_add] at h1
      have hsimp : 2 * (-(⟪ζ, w.fluxDeriv ξ ζ⟫_ℝ + 1) / (2 * ⟪η, w.fluxDeriv ξ ζ⟫_ℝ)) *
          ⟪η, w.fluxDeriv ξ ζ⟫_ℝ = -(⟪ζ, w.fluxDeriv ξ ζ⟫_ℝ + 1) := by field_simp [hne]
      linarith
    · have h1 := hq (-⟪η, w.fluxDeriv ξ ζ⟫_ℝ / ⟪η, w.fluxDeriv ξ η⟫_ℝ)
      have hsimp : (-⟪η, w.fluxDeriv ξ ζ⟫_ℝ / ⟪η, w.fluxDeriv ξ η⟫_ℝ) ^ 2 *
          ⟪η, w.fluxDeriv ξ η⟫_ℝ +
          2 * (-⟪η, w.fluxDeriv ξ ζ⟫_ℝ / ⟪η, w.fluxDeriv ξ η⟫_ℝ) * ⟪η, w.fluxDeriv ξ ζ⟫_ℝ +
          ⟪ζ, w.fluxDeriv ξ ζ⟫_ℝ =
          (⟪η, w.fluxDeriv ξ η⟫_ℝ * ⟪ζ, w.fluxDeriv ξ ζ⟫_ℝ - ⟪η, w.fluxDeriv ξ ζ⟫_ℝ ^ 2) /
            ⟪η, w.fluxDeriv ξ η⟫_ℝ := by field_simp [hηp.ne']; ring
      rw [hsimp, div_nonneg_iff] at h1
      rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  have hup := mul_le_mul (w.inner_fluxDeriv_bounds ξ η).2 (w.inner_fluxDeriv_bounds ξ ζ).2
    (hpos ζ) (by positivity [w.one_add_θ_hi_pos, w.μ_nonneg (sq_nonneg ‖ξ‖)])
  have hsq_le : ⟪η, w.fluxDeriv ξ ζ⟫_ℝ ^ 2 ≤ ((1 + w.θHi) * w.μ (‖ξ‖ ^ 2) * ‖η‖ * ‖ζ‖) ^ 2 := by
    calc ⟪η, w.fluxDeriv ξ ζ⟫_ℝ ^ 2 ≤ ⟪η, w.fluxDeriv ξ η⟫_ℝ * ⟪ζ, w.fluxDeriv ξ ζ⟫_ℝ := hcs_psd
      _ ≤ _ := hup
      _ = ((1 + w.θHi) * w.μ (‖ξ‖ ^ 2) * ‖η‖ * ‖ζ‖) ^ 2 := by ring
  have hnonneg : 0 ≤ (1 + w.θHi) * w.μ (‖ξ‖ ^ 2) * ‖η‖ * ‖ζ‖ :=
    by positivity [w.one_add_θ_hi_pos, w.μ_nonneg (sq_nonneg ‖ξ‖)]
  nlinarith [sq_abs ⟪η, w.fluxDeriv ξ ζ⟫_ℝ, abs_nonneg ⟪η, w.fluxDeriv ξ ζ⟫_ℝ]

theorem opNorm_fluxDeriv_le (ξ : E) :
    ‖w.fluxDeriv ξ‖ ≤ (1 + w.θHi) * w.μ (‖ξ‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg w.one_add_θ_hi_pos.le
    (w.μ_nonneg (sq_nonneg _))) fun η ↦ ?_
  by_cases h0 : w.fluxDeriv ξ η = 0
  · rw [h0, norm_zero]
    exact mul_nonneg (mul_nonneg w.one_add_θ_hi_pos.le (w.μ_nonneg (sq_nonneg _))) (norm_nonneg _)
  · have h1 := w.abs_inner_fluxDeriv_le ξ (w.fluxDeriv ξ η) η
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h1
    nlinarith [norm_pos_iff.mpr h0]

/-- Global monotonicity of `w.flux`. -/
theorem inner_flux_sub_ge (ξ ζ : E) :
    (1 - w.θLo) * w.cLo * ‖ξ - ζ‖ ^ 2 ≤ ⟪w.flux ξ - w.flux ζ, ξ - ζ⟫_ℝ := by
  let g : ℝ → ℝ := fun t ↦ ⟪w.flux (ζ + t • (ξ - ζ)), ξ - ζ⟫_ℝ
  have hg : ∀ t : ℝ, HasDerivAt g (⟪w.fluxDeriv (ζ + t • (ξ - ζ)) (ξ - ζ), ξ - ζ⟫_ℝ) t := fun t ↦ by
    have hfl := (w.hasFDerivAt_flux (ζ + t • (ξ - ζ))).comp_hasDerivAt t (hasDerivAt_segment ζ ξ t)
    simpa only [g, Function.comp_def, inner_zero_right, zero_add] using
      hfl.inner ℝ (hasDerivAt_const t (ξ - ζ))
  have hcont : Continuous fun t : ℝ ↦ ⟪w.fluxDeriv (ζ + t • (ξ - ζ)) (ξ - ζ), ξ - ζ⟫_ℝ := by
    have h1 : Continuous fun t : ℝ ↦ ζ + t • (ξ - ζ) :=
      continuous_const.fun_add (continuous_id.fun_smul continuous_const)
    have h2 : Continuous fun t : ℝ ↦ w.fluxDeriv (ζ + t • (ξ - ζ)) (ξ - ζ) := by
      simp only [fluxDeriv_apply]
      have hμc : Continuous fun t : ℝ ↦ w.μ (‖ζ + t • (ξ - ζ)‖ ^ 2) :=
        w.contDiff_μ_norm_sq.continuous.comp h1
      have hdμc : Continuous fun t : ℝ ↦ deriv w.μ (‖ζ + t • (ξ - ζ)‖ ^ 2) :=
        w.continuousOn_deriv_μ_Ici.comp_continuous (h1.norm.pow 2) fun t ↦ sq_nonneg _
      exact (hμc.fun_smul continuous_const).fun_add
        (((continuous_const.fun_mul hdμc).fun_mul (h1.inner continuous_const)).fun_smul h1)
    exact h2.inner continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ ↦ hg t) (hcont.intervalIntegrable 0 1)
  have hdiff : g 1 - g 0 = ⟪w.flux ξ - w.flux ζ, ξ - ζ⟫_ℝ := by simp [g, inner_sub_left]
  rw [← hdiff, ← hftc]
  calc (1 - w.θLo) * w.cLo * ‖ξ - ζ‖ ^ 2
      = ∫ _ in (0 : ℝ)..1, (1 - w.θLo) * w.cLo * ‖ξ - ζ‖ ^ 2 := by
        rw [intervalIntegral.integral_const]; simp
    _ ≤ ∫ t in (0 : ℝ)..1, ⟪w.fluxDeriv (ζ + t • (ξ - ζ)) (ξ - ζ), ξ - ζ⟫_ℝ := by
        refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
          (hcont.intervalIntegrable 0 1) fun t _ ↦ ?_
        rw [real_inner_comm]
        exact le_trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (w.hμ_bounds _ (sq_nonneg _)).1 w.one_sub_θ_lo_pos.le)
          (sq_nonneg _)) (w.inner_fluxDeriv_bounds _ _).1

/-- Global Lipschitz bound on `w.flux`. -/
theorem norm_flux_sub_le (ξ ζ : E) :
    ‖w.flux ξ - w.flux ζ‖ ≤ (1 + w.θHi) * w.cHi * ‖ξ - ζ‖ := by
  have hbound : ∀ x ∈ (univ : Set E), ‖fderiv ℝ w.flux x‖ ≤ (1 + w.θHi) * w.cHi := fun x _ ↦ by
    rw [(w.hasFDerivAt_flux x).fderiv]
    exact (w.opNorm_fluxDeriv_le x).trans
      (mul_le_mul_of_nonneg_left (w.hμ_bounds _ (sq_nonneg _)).2 w.one_add_θ_hi_pos.le)
  simpa using Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ (w.hasFDerivAt_flux x).differentiableAt) hbound convex_univ (mem_univ ζ) (mem_univ ξ)

/-- Strong convexity of `w.energy` (first-order form). -/
theorem energy_sub_ge (ξ ζ : E) :
    w.energy ζ + ⟪w.flux ζ, ξ - ζ⟫_ℝ + (1 / 2 : ℝ) * (1 - w.θLo) * w.cLo * ‖ξ - ζ‖ ^ 2 ≤
      w.energy ξ := by
  let g : ℝ → ℝ := fun t ↦ w.energy (ζ + t • (ξ - ζ))
  have hg : ∀ t : ℝ, HasDerivAt g (⟪w.flux (ζ + t • (ξ - ζ)), ξ - ζ⟫_ℝ) t := fun t ↦ by
    simpa only [g, Function.comp_def, innerSL_apply_apply] using
      (w.hasFDerivAt_energy (ζ + t • (ξ - ζ))).comp_hasDerivAt t (hasDerivAt_segment ζ ξ t)
  have hcont : Continuous fun t : ℝ ↦ ⟪w.flux (ζ + t • (ξ - ζ)), ξ - ζ⟫_ℝ :=
    (w.contDiff_flux.continuous.comp
      (continuous_const.fun_add (continuous_id.fun_smul continuous_const))).inner continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ ↦ hg t) (hcont.intervalIntegrable 0 1)
  have hdiff : g 1 - g 0 = w.energy ξ - w.energy ζ := by simp [g]
  set c := (1 - w.θLo) * w.cLo * ‖ξ - ζ‖ ^ 2
  have hlow_cont : Continuous fun t : ℝ ↦ ⟪w.flux ζ, ξ - ζ⟫_ℝ + t * c :=
    continuous_const.fun_add (continuous_id'.fun_mul continuous_const)
  have hlow : ∫ t in (0 : ℝ)..1, (⟪w.flux ζ, ξ - ζ⟫_ℝ + t * c) ≤
      ∫ t in (0 : ℝ)..1, ⟪w.flux (ζ + t • (ξ - ζ)), ξ - ζ⟫_ℝ := by
    refine intervalIntegral.integral_mono_on zero_le_one (hlow_cont.intervalIntegrable 0 1)
      (hcont.intervalIntegrable 0 1) fun t ht ↦ ?_
    have hmono := w.inner_flux_sub_ge (ζ + t • (ξ - ζ)) ζ
    have hsub : ζ + t • (ξ - ζ) - ζ = t • (ξ - ζ) := by module
    rw [hsub, inner_smul_right, inner_sub_left, norm_smul, Real.norm_of_nonneg ht.1] at hmono
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp
    · nlinarith
  have heval : ∫ t in (0 : ℝ)..1, (⟪w.flux ζ, ξ - ζ⟫_ℝ + t * c) =
      ⟪w.flux ζ, ξ - ζ⟫_ℝ + (1 / 2 : ℝ) * c := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((continuous_id'.fun_mul continuous_const).intervalIntegrable 0 1),
      intervalIntegral.integral_const, intervalIntegral.integral_mul_const]
    have hi : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := fun t _ ↦ by
        simpa using ((hasDerivAt_pow 2 t).div_const 2)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (continuous_id'.intervalIntegrable 0 1)]
      norm_num
    rw [hi]; simp
  linarith

/-- Convexity of `w.energy` on `univ`. -/
theorem convexOn_energy : ConvexOn ℝ (univ : Set E) w.energy := by
  refine ⟨convex_univ, fun ξ _ ζ _ a b ha hb hab ↦ ?_⟩
  set m := a • ξ + b • ζ
  have h1 := w.energy_sub_ge ξ m
  have h2 := w.energy_sub_ge ζ m
  have hq1 : 0 ≤ (1 / 2 : ℝ) * (1 - w.θLo) * w.cLo * ‖ξ - m‖ ^ 2 :=
    by positivity [w.one_sub_θ_lo_pos, w.hc_lo]
  have hq2 : 0 ≤ (1 / 2 : ℝ) * (1 - w.θLo) * w.cLo * ‖ζ - m‖ ^ 2 :=
    by positivity [w.one_sub_θ_lo_pos, w.hc_lo]
  have hlin : a * ⟪w.flux m, ξ - m⟫_ℝ + b * ⟪w.flux m, ζ - m⟫_ℝ = 0 := by
    have hzero : a • (ξ - m) + b • (ζ - m) = 0 := by
      calc a • (ξ - m) + b • (ζ - m) = (a • ξ + b • ζ) - (a + b) • m := by module
        _ = m - (1 : ℝ) • m := by rw [hab]
        _ = 0 := by rw [one_smul, sub_self]
    calc a * ⟪w.flux m, ξ - m⟫_ℝ + b * ⟪w.flux m, ζ - m⟫_ℝ
        = ⟪w.flux m, a • (ξ - m) + b • (ζ - m)⟫_ℝ := by
          rw [inner_add_right, inner_smul_right, inner_smul_right]
      _ = 0 := by rw [hzero, inner_zero_right]
  have ha1 : a * w.energy m + a * ⟪w.flux m, ξ - m⟫_ℝ ≤ a * w.energy ξ := by nlinarith
  have hb1 : b * w.energy m + b * ⟪w.flux m, ζ - m⟫_ℝ ≤ b * w.energy ζ := by nlinarith
  have hsum : (a + b) * w.energy m ≤ a * w.energy ξ + b * w.energy ζ := by linarith
  simpa only [hab, one_mul, smul_eq_mul] using hsum

/-- Quadratic difference bound on `w.energy`. -/
theorem abs_energy_sub_le (ξ ζ : E) :
    |w.energy ξ - w.energy ζ| ≤ w.cHi * (‖ξ‖ + ‖ζ‖) * ‖ξ - ζ‖ := by
  let g : ℝ → ℝ := fun t ↦ w.energy (ζ + t • (ξ - ζ))
  have hg : ∀ t : ℝ, HasDerivAt g (⟪w.flux (ζ + t • (ξ - ζ)), ξ - ζ⟫_ℝ) t := fun t ↦ by
    simpa only [g, Function.comp_def, innerSL_apply_apply] using
      (w.hasFDerivAt_energy (ζ + t • (ξ - ζ))).comp_hasDerivAt t (hasDerivAt_segment ζ ξ t)
  have hcont : Continuous fun t : ℝ ↦ ⟪w.flux (ζ + t • (ξ - ζ)), ξ - ζ⟫_ℝ :=
    (w.contDiff_flux.continuous.comp
      (continuous_const.fun_add (continuous_id.fun_smul continuous_const))).inner continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ ↦ hg t) (hcont.intervalIntegrable 0 1)
  have hdiff : g 1 - g 0 = w.energy ξ - w.energy ζ := by simp [g]
  rw [← hdiff, ← hftc]
  calc |∫ t in (0 : ℝ)..1, ⟪w.flux (ζ + t • (ξ - ζ)), ξ - ζ⟫_ℝ|
      ≤ ∫ t in (0 : ℝ)..1, |⟪w.flux (ζ + t • (ξ - ζ)), ξ - ζ⟫_ℝ| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _ in (0 : ℝ)..1, w.cHi * (‖ξ‖ + ‖ζ‖) * ‖ξ - ζ‖ := by
        refine intervalIntegral.integral_mono_on zero_le_one (hcont.abs.intervalIntegrable 0 1)
          intervalIntegrable_const fun t ht ↦ ?_
        have hnorm : ‖ζ + t • (ξ - ζ)‖ ≤ ‖ξ‖ + ‖ζ‖ := by
          have : ζ + t • (ξ - ζ) = (1 - t) • ζ + t • ξ := by module
          rw [this]
          calc ‖(1 - t) • ζ + t • ξ‖ ≤ (1 - t) * ‖ζ‖ + t * ‖ξ‖ := by
                have := norm_add_le ((1 - t) • ζ) (t • ξ)
                rwa [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
                  Real.norm_of_nonneg ht.1] at this
            _ ≤ ‖ξ‖ + ‖ζ‖ := by nlinarith [ht.1, ht.2, norm_nonneg ξ, norm_nonneg ζ]
        calc |⟪w.flux (ζ + t • (ξ - ζ)), ξ - ζ⟫_ℝ|
            ≤ ‖w.flux (ζ + t • (ξ - ζ))‖ * ‖ξ - ζ‖ := abs_real_inner_le_norm _ _
          _ = w.μ (‖ζ + t • (ξ - ζ)‖ ^ 2) * ‖ζ + t • (ξ - ζ)‖ * ‖ξ - ζ‖ := by rw [w.norm_flux]
          _ ≤ w.cHi * (‖ξ‖ + ‖ζ‖) * ‖ξ - ζ‖ := by
              gcongr
              · exact w.c_hi_pos.le
              · exact (w.hμ_bounds _ (sq_nonneg _)).2
    _ = w.cHi * (‖ξ‖ + ‖ζ‖) * ‖ξ - ζ‖ := by rw [intervalIntegral.integral_const]; simp

/-- Derivative linear map of `w.vMap` at `ξ`. -/
def vMapDeriv (ξ : E) : E →L[ℝ] E :=
  Real.sqrt (w.μ (‖ξ‖ ^ 2)) • ContinuousLinearMap.id ℝ E +
    (deriv w.μ (‖ξ‖ ^ 2) / Real.sqrt (w.μ (‖ξ‖ ^ 2))) • (innerSL ℝ ξ).smulRight ξ

theorem vMapDeriv_apply (ξ η : E) :
    w.vMapDeriv ξ η = Real.sqrt (w.μ (‖ξ‖ ^ 2)) • η +
      (deriv w.μ (‖ξ‖ ^ 2) / Real.sqrt (w.μ (‖ξ‖ ^ 2)) * ⟪ξ, η⟫_ℝ) • ξ := by
  simp [vMapDeriv, smul_smul]

theorem hasFDerivAt_vMap (ξ : E) : HasFDerivAt w.vMap (w.vMapDeriv ξ) ξ := by
  have hμ := (w.hasDerivAt_μ (sq_nonneg ‖ξ‖)).comp_hasFDerivAt ξ
    (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt
  have hpos : w.μ (‖ξ‖ ^ 2) ≠ 0 := (w.μ_pos (sq_nonneg ‖ξ‖)).ne'
  have hrt : HasFDerivAt (fun ζ : E ↦ Real.sqrt (w.μ (‖ζ‖ ^ 2)))
      ((1 / (2 * Real.sqrt (w.μ (‖ξ‖ ^ 2)))) •
        (deriv w.μ (‖ξ‖ ^ 2) • ((2 : ℕ) • innerSL ℝ ξ))) ξ :=
    (Real.hasDerivAt_sqrt hpos).comp_hasFDerivAt ξ hμ
  have hsm := hrt.smul (hasFDerivAt_id ξ)
  have hsqp : Real.sqrt (w.μ (‖ξ‖ ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr (w.μ_pos (sq_nonneg ‖ξ‖))).ne'
  have hderiv : w.vMapDeriv ξ =
      Real.sqrt (w.μ (‖ξ‖ ^ 2)) • ContinuousLinearMap.id ℝ E +
        ((1 / (2 * Real.sqrt (w.μ (‖ξ‖ ^ 2)))) •
          (deriv w.μ (‖ξ‖ ^ 2) • ((2 : ℕ) • innerSL ℝ ξ))).smulRight ξ := by
    ext η
    simp only [vMapDeriv_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat]
    congr 1; congr 1
    field_simp [hsqp]
  rw [hderiv]
  exact hsm

/-- Scale-invariant quadratic form bounds on `w.vMapDeriv ξ`. -/
theorem inner_vMapDeriv_bounds (ξ η : E) :
    (1 - w.θLo / 2) * Real.sqrt (w.μ (‖ξ‖ ^ 2)) * ‖η‖ ^ 2 ≤ ⟪η, w.vMapDeriv ξ η⟫_ℝ ∧
      ⟪η, w.vMapDeriv ξ η⟫_ℝ ≤ (1 + w.θHi / 2) * Real.sqrt (w.μ (‖ξ‖ ^ 2)) * ‖η‖ ^ 2 := by
  have hpos := w.μ_pos (sq_nonneg ‖ξ‖)
  have hrt : 0 < Real.sqrt (w.μ (‖ξ‖ ^ 2)) := Real.sqrt_pos.mpr hpos
  rw [vMapDeriv_apply, inner_add_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm ξ η]
  have hcs : ⟪ξ, η⟫_ℝ ^ 2 ≤ ‖ξ‖ ^ 2 * ‖η‖ ^ 2 := by
    have h1 : |⟪ξ, η⟫_ℝ| ≤ ‖ξ‖ * ‖η‖ := abs_real_inner_le_norm ξ η
    have h2 : |⟪ξ, η⟫_ℝ| ^ 2 ≤ (‖ξ‖ * ‖η‖) ^ 2 := sq_le_sq' (by linarith [abs_nonneg ⟪ξ, η⟫_ℝ]) h1
    simpa only [sq_abs, mul_pow] using h2
  have hd := w.hμ_deriv (‖ξ‖ ^ 2) (sq_nonneg ‖ξ‖)
  have hmul : deriv w.μ (‖ξ‖ ^ 2) / Real.sqrt (w.μ (‖ξ‖ ^ 2)) * ⟪ξ, η⟫_ℝ * ⟪ξ, η⟫_ℝ =
      (2 * deriv w.μ (‖ξ‖ ^ 2) * ⟪ξ, η⟫_ℝ ^ 2) / (2 * Real.sqrt (w.μ (‖ξ‖ ^ 2))) := by
    field_simp [hrt.ne']
  rw [hmul]
  have hden : 0 < 2 * Real.sqrt (w.μ (‖ξ‖ ^ 2)) := by positivity
  constructor
  · rw [← sub_nonneg]
    have hrew : Real.sqrt (w.μ (‖ξ‖ ^ 2)) * ‖η‖ ^ 2 +
        2 * deriv w.μ (‖ξ‖ ^ 2) * ⟪ξ, η⟫_ℝ ^ 2 / (2 * Real.sqrt (w.μ (‖ξ‖ ^ 2))) -
        (1 - w.θLo / 2) * Real.sqrt (w.μ (‖ξ‖ ^ 2)) * ‖η‖ ^ 2 =
        (w.θLo * w.μ (‖ξ‖ ^ 2) * ‖η‖ ^ 2 + 2 * deriv w.μ (‖ξ‖ ^ 2) * ⟪ξ, η⟫_ℝ ^ 2) /
          (2 * Real.sqrt (w.μ (‖ξ‖ ^ 2))) := by
      field_simp [hrt.ne']; rw [Real.sq_sqrt hpos.le]; ring
    rw [hrew]; apply div_nonneg _ hden.le
    rcases le_or_gt (deriv w.μ (‖ξ‖ ^ 2)) 0 with hdn | hdp
    · have := mul_le_mul_of_nonpos_left hcs (by linarith : 2 * deriv w.μ (‖ξ‖ ^ 2) ≤ 0)
      have := mul_le_mul_of_nonneg_right hd.1 (sq_nonneg ‖η‖)
      linarith
    · have h1 : 0 ≤ 2 * deriv w.μ (‖ξ‖ ^ 2) * ⟪ξ, η⟫_ℝ ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      have h2 : 0 ≤ w.θLo * w.μ (‖ξ‖ ^ 2) * ‖η‖ ^ 2 :=
        mul_nonneg (mul_nonneg w.hθ_lo_nonneg hpos.le) (sq_nonneg _)
      linarith
  · rw [← sub_nonneg]
    have hrew : (1 + w.θHi / 2) * Real.sqrt (w.μ (‖ξ‖ ^ 2)) * ‖η‖ ^ 2 -
        (Real.sqrt (w.μ (‖ξ‖ ^ 2)) * ‖η‖ ^ 2 +
          2 * deriv w.μ (‖ξ‖ ^ 2) * ⟪ξ, η⟫_ℝ ^ 2 / (2 * Real.sqrt (w.μ (‖ξ‖ ^ 2)))) =
        (w.θHi * w.μ (‖ξ‖ ^ 2) * ‖η‖ ^ 2 - 2 * deriv w.μ (‖ξ‖ ^ 2) * ⟪ξ, η⟫_ℝ ^ 2) /
          (2 * Real.sqrt (w.μ (‖ξ‖ ^ 2))) := by
      field_simp [hrt.ne']; rw [Real.sq_sqrt hpos.le]; ring
    rw [hrew]; apply div_nonneg _ hden.le
    rcases le_or_gt (deriv w.μ (‖ξ‖ ^ 2)) 0 with hdn | hdp
    · have h1 : 2 * deriv w.μ (‖ξ‖ ^ 2) * ⟪ξ, η⟫_ℝ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      have h2 : 0 ≤ w.θHi * w.μ (‖ξ‖ ^ 2) * ‖η‖ ^ 2 :=
        mul_nonneg (mul_nonneg w.hθ_hi_nonneg hpos.le) (sq_nonneg _)
      linarith
    · have := mul_le_mul_of_nonneg_left hcs (by linarith : 0 ≤ 2 * deriv w.μ (‖ξ‖ ^ 2))
      have := mul_le_mul_of_nonneg_right hd.2 (sq_nonneg ‖η‖)
      linarith

/-- Scale-invariant two-sided norm equivalence for `w.vMapDeriv ξ`. -/
theorem norm_vMapDeriv_bounds (ξ η : E) :
    (1 - w.θLo / 2) * Real.sqrt (w.μ (‖ξ‖ ^ 2)) * ‖η‖ ≤ ‖w.vMapDeriv ξ η‖ ∧
      ‖w.vMapDeriv ξ η‖ ≤ (1 + max w.θLo w.θHi / 2) * Real.sqrt (w.μ (‖ξ‖ ^ 2)) * ‖η‖ := by
  have hpos := w.μ_pos (sq_nonneg ‖ξ‖)
  have hrt : 0 < Real.sqrt (w.μ (‖ξ‖ ^ 2)) := Real.sqrt_pos.mpr hpos
  constructor
  · by_cases hη : η = 0
    · simp [hη]
    · have h1 := (w.inner_vMapDeriv_bounds ξ η).1
      have h2 := real_inner_le_norm η (w.vMapDeriv ξ η)
      nlinarith [norm_pos_iff.mpr hη]
  · rw [vMapDeriv_apply]
    calc ‖Real.sqrt (w.μ (‖ξ‖ ^ 2)) • η +
            (deriv w.μ (‖ξ‖ ^ 2) / Real.sqrt (w.μ (‖ξ‖ ^ 2)) * ⟪ξ, η⟫_ℝ) • ξ‖
        ≤ ‖Real.sqrt (w.μ (‖ξ‖ ^ 2)) • η‖ +
          ‖(deriv w.μ (‖ξ‖ ^ 2) / Real.sqrt (w.μ (‖ξ‖ ^ 2)) * ⟪ξ, η⟫_ℝ) • ξ‖ := norm_add_le _ _
      _ = Real.sqrt (w.μ (‖ξ‖ ^ 2)) * ‖η‖ +
          |deriv w.μ (‖ξ‖ ^ 2)| / Real.sqrt (w.μ (‖ξ‖ ^ 2)) * |⟪ξ, η⟫_ℝ| * ‖ξ‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hrt.le, Real.norm_eq_abs, abs_mul,
              abs_div, abs_of_pos hrt]
      _ ≤ Real.sqrt (w.μ (‖ξ‖ ^ 2)) * ‖η‖ +
          |deriv w.μ (‖ξ‖ ^ 2)| / Real.sqrt (w.μ (‖ξ‖ ^ 2)) * (‖ξ‖ * ‖η‖) * ‖ξ‖ := by
            gcongr; exact abs_real_inner_le_norm ξ η
      _ = Real.sqrt (w.μ (‖ξ‖ ^ 2)) * ‖η‖ +
          (|2 * ‖ξ‖ ^ 2 * deriv w.μ (‖ξ‖ ^ 2)| / (2 * Real.sqrt (w.μ (‖ξ‖ ^ 2)))) * ‖η‖ := by
            have : |2 * ‖ξ‖ ^ 2 * deriv w.μ (‖ξ‖ ^ 2)| = 2 * ‖ξ‖ ^ 2 * |deriv w.μ (‖ξ‖ ^ 2)| := by
              rw [abs_mul, abs_of_nonneg (by positivity)]
            rw [this]; field_simp [hrt.ne']
      _ ≤ Real.sqrt (w.μ (‖ξ‖ ^ 2)) * ‖η‖ +
          (max w.θLo w.θHi * w.μ (‖ξ‖ ^ 2) / (2 * Real.sqrt (w.μ (‖ξ‖ ^ 2)))) * ‖η‖ := by
            gcongr
            have hd := w.hμ_deriv (‖ξ‖ ^ 2) (sq_nonneg ‖ξ‖)
            rw [abs_le]
            exact ⟨by nlinarith [le_max_left w.θLo w.θHi, hpos.le],
              by nlinarith [le_max_right w.θLo w.θHi, hpos.le]⟩
      _ = (1 + max w.θLo w.θHi / 2) * Real.sqrt (w.μ (‖ξ‖ ^ 2)) * ‖η‖ := by
            field_simp [hrt.ne']; rw [Real.sq_sqrt hpos.le]; ring

/-- Universal scale-invariant lower bound for `‖w.vMap ξ - w.vMap ξ₀‖` in terms of
`M = max ‖ξ‖ ‖ξ₀‖`. -/
theorem norm_vMap_sub_ge (ξ ξ₀ : E) :
    ((1 - w.θLo / 2) / (4 * 2 ^ (w.θHi / 2))) *
        Real.sqrt (w.μ (max ‖ξ‖ ‖ξ₀‖ ^ 2)) * ‖ξ - ξ₀‖ ≤
      ‖w.vMap ξ - w.vMap ξ₀‖ := by
  by_cases hEq : ξ = ξ₀
  · simp [hEq]
  set M := max ‖ξ‖ ‖ξ₀‖
  have hM : 0 < M := by
    by_contra hM0; push Not at hM0
    exact hEq ((norm_le_zero_iff.mp ((le_max_left _ _).trans hM0)).trans
      (norm_le_zero_iff.mp ((le_max_right _ _).trans hM0)).symm)
  let γ : ℝ → E := fun t ↦ ξ₀ + t • (ξ - ξ₀)
  let g : ℝ → ℝ := fun t ↦ ⟪w.vMap (γ t), ξ - ξ₀⟫_ℝ
  have hg : ∀ t : ℝ, HasDerivAt g (⟪w.vMapDeriv (γ t) (ξ - ξ₀), ξ - ξ₀⟫_ℝ) t := fun t ↦ by
    simpa only [g, Function.comp_def, inner_zero_right, zero_add] using
      ((w.hasFDerivAt_vMap (γ t)).comp_hasDerivAt t (hasDerivAt_segment ξ₀ ξ t)).inner ℝ
        (hasDerivAt_const t (ξ - ξ₀))
  have hcont : Continuous fun t : ℝ ↦ ⟪w.vMapDeriv (γ t) (ξ - ξ₀), ξ - ξ₀⟫_ℝ := by
    have hγ : Continuous γ := continuous_const.fun_add (continuous_id.fun_smul continuous_const)
    have hμc : Continuous fun t : ℝ ↦ w.μ (‖γ t‖ ^ 2) := w.contDiff_μ_norm_sq.continuous.comp hγ
    have hdμc : Continuous fun t : ℝ ↦ deriv w.μ (‖γ t‖ ^ 2) :=
      w.continuousOn_deriv_μ_Ici.comp_continuous (hγ.norm.pow 2) fun t ↦ sq_nonneg _
    have hv : Continuous fun t : ℝ ↦ w.vMapDeriv (γ t) (ξ - ξ₀) := by
      simp only [vMapDeriv_apply]
      exact (hμc.sqrt.fun_smul continuous_const).fun_add
        (((hdμc.div hμc.sqrt fun t ↦
          (Real.sqrt_pos.mpr (w.μ_pos (sq_nonneg _))).ne').fun_mul
          (hγ.inner continuous_const)).fun_smul hγ)
    exact hv.inner continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ ↦ hg t) (hcont.intervalIntegrable 0 1)
  have hdiff : g 1 - g 0 = ⟪w.vMap ξ - w.vMap ξ₀, ξ - ξ₀⟫_ℝ := by simp [g, γ, inner_sub_left]
  have hsubint : ∃ a b : ℝ, 0 ≤ a ∧ b ≤ 1 ∧ b - a = 1 / 4 ∧
      ∀ t ∈ Icc a b, M / 2 ≤ ‖γ t‖ ∧ ‖γ t‖ ≤ M := by
    have hγ_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ M := fun t ht ↦ by
      have : γ t = (1 - t) • ξ₀ + t • ξ := by simp only [γ]; module
      rw [this]
      calc ‖(1 - t) • ξ₀ + t • ξ‖ ≤ (1 - t) * ‖ξ₀‖ + t * ‖ξ‖ := by
            have := norm_add_le ((1 - t) • ξ₀) (t • ξ)
            rwa [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
              Real.norm_of_nonneg ht.1] at this
        _ ≤ (1 - t) * M + t * M := by
            gcongr
            · linarith [ht.2]
            · exact le_max_right _ _
            · exact ht.1
            · exact le_max_left _ _
        _ = M := by ring
    have hdist : ‖ξ - ξ₀‖ ≤ 2 * M := by
      calc ‖ξ - ξ₀‖ ≤ ‖ξ‖ + ‖ξ₀‖ := norm_sub_le ξ ξ₀
        _ ≤ M + M := add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * M := by ring
    rcases le_total ‖ξ₀‖ ‖ξ‖ with hle | hle
    · refine ⟨3 / 4, 1, by norm_num, le_rfl, by norm_num,
        fun t ht ↦ ⟨?_, hγ_le t ⟨by linarith [ht.1], ht.2⟩⟩⟩
      have hM_eq : M = ‖ξ‖ := max_eq_left hle
      have h1 : ‖ξ - γ t‖ = (1 - t) * ‖ξ - ξ₀‖ := by
        have : ξ - γ t = (1 - t) • (ξ - ξ₀) := by simp only [γ]; module
        rw [this, norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
      have h3 : ‖ξ‖ - ‖γ t‖ ≤ ‖ξ - γ t‖ := norm_sub_norm_le _ _
      nlinarith [ht.1, ht.2, hdist]
    · refine ⟨0, 1 / 4, le_rfl, by norm_num, by norm_num,
        fun t ht ↦ ⟨?_, hγ_le t ⟨ht.1, by linarith [ht.2]⟩⟩⟩
      have hM_eq : M = ‖ξ₀‖ := max_eq_right hle
      have h1 : ‖γ t - ξ₀‖ = t * ‖ξ - ξ₀‖ := by
        have : γ t - ξ₀ = t • (ξ - ξ₀) := by simp only [γ]; module
        rw [this, norm_smul, Real.norm_of_nonneg ht.1]
      have h3 : ‖ξ₀‖ - ‖γ t‖ ≤ ‖γ t - ξ₀‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      nlinarith [ht.1, ht.2, hdist]
  obtain ⟨a, b, ha0, hb1, hba, hγab⟩ := hsubint
  have hab : a ≤ b := by linarith
  have hnonneg_int : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ⟪w.vMapDeriv (γ t) (ξ - ξ₀), ξ - ξ₀⟫_ℝ := fun t _ ↦ by
    rw [real_inner_comm]
    exact le_trans (by positivity [w.one_sub_half_θ_lo_pos]) (w.inner_vMapDeriv_bounds _ _).1
  have hpart : ∫ t in a..b, ⟪w.vMapDeriv (γ t) (ξ - ξ₀), ξ - ξ₀⟫_ℝ ≤
      ∫ t in (0 : ℝ)..1, ⟪w.vMapDeriv (γ t) (ξ - ξ₀), ξ - ξ₀⟫_ℝ := by
    have h0a := intervalIntegral.integral_nonneg (μ := volume) ha0 fun t ht ↦
      hnonneg_int t ⟨ht.1, ht.2.trans (hab.trans hb1)⟩
    have hb1' := intervalIntegral.integral_nonneg (μ := volume) hb1 fun t ht ↦
      hnonneg_int t ⟨ha0.trans (hab.trans ht.1), ht.2⟩
    have hs1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 a) (hcont.intervalIntegrable (μ := volume) a b)
    have hs2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 b) (hcont.intervalIntegrable (μ := volume) b 1)
    linarith
  have hlow_ab : ∀ t ∈ Icc a b,
      ((1 - w.θLo / 2) / 2 ^ (w.θHi / 2)) * Real.sqrt (w.μ (M ^ 2)) * ‖ξ - ξ₀‖ ^ 2 ≤
        ⟪w.vMapDeriv (γ t) (ξ - ξ₀), ξ - ξ₀⟫_ℝ := by
    intro t ht
    obtain ⟨hlo, hhi⟩ := hγab t ht
    have hgt : 0 < ‖γ t‖ ^ 2 := sq_pos_of_pos (lt_of_lt_of_le (half_pos hM) hlo)
    have hsq_le : ‖γ t‖ ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [norm_nonneg (γ t)]) hhi
    have hdiv : M ^ 2 / ‖γ t‖ ^ 2 ≤ 4 := by rw [div_le_iff₀ hgt]; nlinarith [hM, hlo]
    have h4eq : (4 : ℝ) ^ (w.θHi / 2) = (2 ^ (w.θHi / 2)) ^ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
        ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    have hμle : w.μ (M ^ 2) ≤ (2 ^ (w.θHi / 2)) ^ 2 * w.μ (‖γ t‖ ^ 2) :=
      (w.μ_ratio_bounds hgt hsq_le).2.trans (by
        rw [← h4eq]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (div_nonneg (sq_nonneg _) hgt.le) hdiv (by linarith [w.hθ_hi_nonneg]))
          (w.μ_nonneg hgt.le))
    have hrt_le : Real.sqrt (w.μ (M ^ 2)) ≤ 2 ^ (w.θHi / 2) * Real.sqrt (w.μ (‖γ t‖ ^ 2)) := by
      calc Real.sqrt (w.μ (M ^ 2))
          ≤ Real.sqrt ((2 ^ (w.θHi / 2)) ^ 2 * w.μ (‖γ t‖ ^ 2)) := Real.sqrt_le_sqrt hμle
        _ = 2 ^ (w.θHi / 2) * Real.sqrt (w.μ (‖γ t‖ ^ 2)) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hdiv_rt : Real.sqrt (w.μ (M ^ 2)) / 2 ^ (w.θHi / 2) ≤ Real.sqrt (w.μ (‖γ t‖ ^ 2)) :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    rw [real_inner_comm]
    calc ((1 - w.θLo / 2) / 2 ^ (w.θHi / 2)) * Real.sqrt (w.μ (M ^ 2)) * ‖ξ - ξ₀‖ ^ 2
        = (1 - w.θLo / 2) * (Real.sqrt (w.μ (M ^ 2)) / 2 ^ (w.θHi / 2)) * ‖ξ - ξ₀‖ ^ 2 := by ring
      _ ≤ (1 - w.θLo / 2) * Real.sqrt (w.μ (‖γ t‖ ^ 2)) * ‖ξ - ξ₀‖ ^ 2 := by
          gcongr; exact w.one_sub_half_θ_lo_pos.le
      _ ≤ ⟪ξ - ξ₀, w.vMapDeriv (γ t) (ξ - ξ₀)⟫_ℝ := (w.inner_vMapDeriv_bounds _ _).1
  have hint_ab : (1 / 4 : ℝ) * (((1 - w.θLo / 2) / 2 ^ (w.θHi / 2)) *
      Real.sqrt (w.μ (M ^ 2)) * ‖ξ - ξ₀‖ ^ 2) ≤
      ∫ t in a..b, ⟪w.vMapDeriv (γ t) (ξ - ξ₀), ξ - ξ₀⟫_ℝ := by
    calc (1 / 4 : ℝ) * (((1 - w.θLo / 2) / 2 ^ (w.θHi / 2)) *
            Real.sqrt (w.μ (M ^ 2)) * ‖ξ - ξ₀‖ ^ 2)
        = ∫ _ in a..b, ((1 - w.θLo / 2) / 2 ^ (w.θHi / 2)) *
            Real.sqrt (w.μ (M ^ 2)) * ‖ξ - ξ₀‖ ^ 2 := by
          rw [intervalIntegral.integral_const, hba, smul_eq_mul]
      _ ≤ ∫ t in a..b, ⟪w.vMapDeriv (γ t) (ξ - ξ₀), ξ - ξ₀⟫_ℝ :=
          intervalIntegral.integral_mono_on hab intervalIntegrable_const
            (hcont.intervalIntegrable a b) hlow_ab
  have hinner := real_inner_le_norm (w.vMap ξ - w.vMap ξ₀) (ξ - ξ₀)
  have hne : 0 < ‖ξ - ξ₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hEq)
  have hcomb : ((1 - w.θLo / 2) / (4 * 2 ^ (w.θHi / 2))) *
      Real.sqrt (w.μ (M ^ 2)) * ‖ξ - ξ₀‖ ^ 2 ≤ ‖w.vMap ξ - w.vMap ξ₀‖ * ‖ξ - ξ₀‖ := by
    have : (1 / 4 : ℝ) * (((1 - w.θLo / 2) / 2 ^ (w.θHi / 2)) *
        Real.sqrt (w.μ (M ^ 2)) * ‖ξ - ξ₀‖ ^ 2) =
        ((1 - w.θLo / 2) / (4 * 2 ^ (w.θHi / 2))) *
          Real.sqrt (w.μ (M ^ 2)) * ‖ξ - ξ₀‖ ^ 2 := by ring
    linarith
  nlinarith

/-- Universal scale-invariant upper bound for `‖w.vMap ξ - w.vMap ξ₀‖` in terms of
`M = max ‖ξ‖ ‖ξ₀‖`. -/
theorem norm_vMap_sub_le (ξ ξ₀ : E) :
    ‖w.vMap ξ - w.vMap ξ₀‖ ≤
      max 4 ((1 + max w.θLo w.θHi / 2) * 2 ^ w.θLo) *
        Real.sqrt (w.μ (max ‖ξ‖ ‖ξ₀‖ ^ 2)) * ‖ξ - ξ₀‖ := by
  set M := max ‖ξ‖ ‖ξ₀‖
  have hM0 : 0 ≤ M := le_trans (norm_nonneg ξ) (le_max_left _ _)
  by_cases hfar : M / 2 ≤ ‖ξ - ξ₀‖
  · calc ‖w.vMap ξ - w.vMap ξ₀‖ ≤ ‖w.vMap ξ‖ + ‖w.vMap ξ₀‖ := norm_sub_le _ _
      _ = Real.sqrt (w.μ (‖ξ‖ ^ 2)) * ‖ξ‖ + Real.sqrt (w.μ (‖ξ₀‖ ^ 2)) * ‖ξ₀‖ := by
          rw [w.norm_vMap, w.norm_vMap]
      _ ≤ Real.sqrt (w.μ (M ^ 2)) * M + Real.sqrt (w.μ (M ^ 2)) * M :=
          add_le_add (w.monotoneOn_sqrt_μ_sq_mul (norm_nonneg ξ) hM0 (le_max_left _ _))
            (w.monotoneOn_sqrt_μ_sq_mul (norm_nonneg ξ₀) hM0 (le_max_right _ _))
      _ = 2 * Real.sqrt (w.μ (M ^ 2)) * M := by ring
      _ ≤ 4 * Real.sqrt (w.μ (M ^ 2)) * ‖ξ - ξ₀‖ := by nlinarith [Real.sqrt_nonneg (w.μ (M ^ 2))]
      _ ≤ max 4 ((1 + max w.θLo w.θHi / 2) * 2 ^ w.θLo) *
            Real.sqrt (w.μ (M ^ 2)) * ‖ξ - ξ₀‖ := by gcongr; exact le_max_left _ _
  · push Not at hfar
    have hMpos : 0 < M := by linarith [norm_nonneg (ξ - ξ₀)]
    have hbound : ∀ x ∈ segment ℝ ξ₀ ξ,
        ‖fderiv ℝ w.vMap x‖ ≤
          (1 + max w.θLo w.θHi / 2) * 2 ^ w.θLo * Real.sqrt (w.μ (M ^ 2)) := by
      intro x hx
      obtain ⟨hlo, hhi⟩ := segment_norm_bounds hfar hx
      have hx0 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (lt_of_lt_of_le (half_pos hMpos) hlo)
      have hsq_le : ‖x‖ ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hhi
      have hdiv : 1 / 4 ≤ ‖x‖ ^ 2 / M ^ 2 := by
        rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hMpos)]; nlinarith
      have hpow : (1 / 4 : ℝ) ^ (w.θLo / 2) ≤ (‖x‖ ^ 2 / M ^ 2) ^ (w.θLo / 2) :=
        Real.rpow_le_rpow (by norm_num) hdiv (by linarith [w.hθ_lo_nonneg])
      have h4inv : (1 / 4 : ℝ) ^ (w.θLo / 2) = (2 ^ w.θLo)⁻¹ := by
        rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4),
          show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 2; ring
      have hμx : w.μ (‖x‖ ^ 2) ≤ (2 ^ w.θLo) ^ 2 * w.μ (M ^ 2) := by
        have h1 : (2 ^ w.θLo)⁻¹ * w.μ (‖x‖ ^ 2) ≤ w.μ (M ^ 2) :=
          le_trans (by rw [← h4inv]; exact mul_le_mul_of_nonneg_right hpow (w.μ_nonneg hx0.le))
            (w.μ_ratio_bounds hx0 hsq_le).1
        have h2 : w.μ (‖x‖ ^ 2) ≤ 2 ^ w.θLo * w.μ (M ^ 2) :=
          (inv_mul_le_iff₀ (by positivity)).mp h1
        have hge1 : (1 : ℝ) ≤ 2 ^ w.θLo := Real.one_le_rpow (by norm_num) w.hθ_lo_nonneg
        have hsq2 : (2 : ℝ) ^ w.θLo ≤ ((2 : ℝ) ^ w.θLo) ^ 2 := by nlinarith
        exact h2.trans (mul_le_mul_of_nonneg_right hsq2 (w.μ_nonneg (sq_nonneg M)))
      have hrtx : Real.sqrt (w.μ (‖x‖ ^ 2)) ≤ 2 ^ w.θLo * Real.sqrt (w.μ (M ^ 2)) := by
        calc Real.sqrt (w.μ (‖x‖ ^ 2))
            ≤ Real.sqrt ((2 ^ w.θLo) ^ 2 * w.μ (M ^ 2)) := Real.sqrt_le_sqrt hμx
          _ = 2 ^ w.θLo * Real.sqrt (w.μ (M ^ 2)) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      rw [(w.hasFDerivAt_vMap x).fderiv]
      have hnn : 0 ≤ (1 + max w.θLo w.θHi / 2) * 2 ^ w.θLo * Real.sqrt (w.μ (M ^ 2)) :=
        mul_nonneg (mul_nonneg (by linarith [le_max_left w.θLo w.θHi, w.hθ_lo_nonneg])
          (by positivity)) (Real.sqrt_nonneg _)
      refine ContinuousLinearMap.opNorm_le_bound _ hnn fun η ↦ ?_
      calc ‖w.vMapDeriv x η‖
          ≤ (1 + max w.θLo w.θHi / 2) * Real.sqrt (w.μ (‖x‖ ^ 2)) * ‖η‖ :=
            (w.norm_vMapDeriv_bounds x η).2
        _ ≤ (1 + max w.θLo w.θHi / 2) * (2 ^ w.θLo * Real.sqrt (w.μ (M ^ 2))) * ‖η‖ := by
            gcongr; linarith [le_max_left w.θLo w.θHi, w.hθ_lo_nonneg]
        _ = (1 + max w.θLo w.θHi / 2) * 2 ^ w.θLo * Real.sqrt (w.μ (M ^ 2)) * ‖η‖ := by ring
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ (w.hasFDerivAt_vMap x).differentiableAt) hbound (convex_segment ξ₀ ξ)
      (left_mem_segment ℝ ξ₀ ξ) (right_mem_segment ℝ ξ₀ ξ)
    calc ‖w.vMap ξ - w.vMap ξ₀‖
        ≤ (1 + max w.θLo w.θHi / 2) * 2 ^ w.θLo * Real.sqrt (w.μ (M ^ 2)) * ‖ξ - ξ₀‖ := hmvt
      _ ≤ max 4 ((1 + max w.θLo w.θHi / 2) * 2 ^ w.θLo) *
            Real.sqrt (w.μ (M ^ 2)) * ‖ξ - ξ₀‖ := by gcongr; exact le_max_right _ _

/-- `V`-Caccioppoli comparison for nondecreasing `μ` (`θLo = 0`, superquadratic case). -/
theorem sqrt_μ_mul_norm_sub_le_of_θ_lo_eq_zero (hθ : w.θLo = 0) (ξ ξ₀ : E) :
    Real.sqrt (w.μ (‖ξ‖ ^ 2)) * ‖ξ - ξ₀‖ ≤
      4 * 2 ^ (w.θHi / 2) * ‖w.vMap ξ - w.vMap ξ₀‖ := by
  have h1 := w.norm_vMap_sub_ge ξ ξ₀
  rw [hθ, zero_div, sub_zero] at h1
  have hmono : w.μ (‖ξ‖ ^ 2) ≤ w.μ (max ‖ξ‖ ‖ξ₀‖ ^ 2) :=
    w.monotoneOn_μ_of_θ_lo_eq_zero hθ (sq_nonneg _) (sq_nonneg _)
      (sq_le_sq' (by linarith [norm_nonneg ξ, le_max_left ‖ξ‖ ‖ξ₀‖]) (le_max_left _ _))
  have hpos : (0 : ℝ) < 4 * 2 ^ (w.θHi / 2) := by positivity
  calc Real.sqrt (w.μ (‖ξ‖ ^ 2)) * ‖ξ - ξ₀‖
      ≤ Real.sqrt (w.μ (max ‖ξ‖ ‖ξ₀‖ ^ 2)) * ‖ξ - ξ₀‖ :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmono) (norm_nonneg _)
    _ = 4 * 2 ^ (w.θHi / 2) *
          ((1 / (4 * 2 ^ (w.θHi / 2))) * Real.sqrt (w.μ (max ‖ξ‖ ‖ξ₀‖ ^ 2)) * ‖ξ - ξ₀‖) := by
        field_simp [hpos.ne']
    _ ≤ 4 * 2 ^ (w.θHi / 2) * ‖w.vMap ξ - w.vMap ξ₀‖ := mul_le_mul_of_nonneg_left h1 hpos.le

/-- `V`-Caccioppoli flux Lipschitz bound for nonincreasing `μ` (`θHi = 0`, subquadratic case). -/
theorem norm_flux_sub_le_μ_max_of_θ_hi_eq_zero (hθ : w.θHi = 0) (ξ ξ₀ : E) :
    ‖w.flux ξ - w.flux ξ₀‖ ≤ 4 * w.μ (max ‖ξ‖ ‖ξ₀‖ ^ 2) * ‖ξ - ξ₀‖ := by
  set M := max ‖ξ‖ ‖ξ₀‖
  have hM0 : 0 ≤ M := le_trans (norm_nonneg ξ) (le_max_left _ _)
  by_cases hfar : M / 2 ≤ ‖ξ - ξ₀‖
  · calc ‖w.flux ξ - w.flux ξ₀‖ ≤ ‖w.flux ξ‖ + ‖w.flux ξ₀‖ := norm_sub_le _ _
      _ = w.μ (‖ξ‖ ^ 2) * ‖ξ‖ + w.μ (‖ξ₀‖ ^ 2) * ‖ξ₀‖ := by rw [w.norm_flux, w.norm_flux]
      _ ≤ w.μ (M ^ 2) * M + w.μ (M ^ 2) * M :=
          add_le_add (w.monotoneOn_μ_sq_mul (norm_nonneg ξ) hM0 (le_max_left _ _))
            (w.monotoneOn_μ_sq_mul (norm_nonneg ξ₀) hM0 (le_max_right _ _))
      _ = 2 * w.μ (M ^ 2) * M := by ring
      _ ≤ 4 * w.μ (M ^ 2) * ‖ξ - ξ₀‖ := by nlinarith [w.μ_nonneg (sq_nonneg M)]
  · push Not at hfar
    have hMpos : 0 < M := by linarith [norm_nonneg (ξ - ξ₀)]
    have hbound : ∀ x ∈ segment ℝ ξ₀ ξ, ‖fderiv ℝ w.flux x‖ ≤ 4 * w.μ (M ^ 2) := by
      intro x hx
      obtain ⟨hlo, hhi⟩ := segment_norm_bounds hfar hx
      have hx0 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (lt_of_lt_of_le (half_pos hMpos) hlo)
      have hsq_le : ‖x‖ ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hhi
      have hdiv : 1 / 4 ≤ ‖x‖ ^ 2 / M ^ 2 := by
        rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hMpos)]; nlinarith
      have hpow : (1 / 4 : ℝ) ^ (w.θLo / 2) ≤ (‖x‖ ^ 2 / M ^ 2) ^ (w.θLo / 2) :=
        Real.rpow_le_rpow (by norm_num) hdiv (by linarith [w.hθ_lo_nonneg])
      have h4inv : (1 / 4 : ℝ) ^ (w.θLo / 2) = (2 ^ w.θLo)⁻¹ := by
        rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4),
          show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 2; ring
      have hμx : w.μ (‖x‖ ^ 2) ≤ 2 ^ w.θLo * w.μ (M ^ 2) := by
        refine (inv_mul_le_iff₀ (by positivity)).mp (le_trans ?_ (w.μ_ratio_bounds hx0 hsq_le).1)
        rw [← h4inv]; exact mul_le_mul_of_nonneg_right hpow (w.μ_nonneg hx0.le)
      have h2le : (2 : ℝ) ^ w.θLo ≤ 4 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) w.hθ_lo_lt.le).trans (by norm_num)
      rw [(w.hasFDerivAt_flux x).fderiv]
      calc ‖w.fluxDeriv x‖
          ≤ (1 + w.θHi) * w.μ (‖x‖ ^ 2) := w.opNorm_fluxDeriv_le x
        _ = w.μ (‖x‖ ^ 2) := by rw [hθ, add_zero, one_mul]
        _ ≤ 2 ^ w.θLo * w.μ (M ^ 2) := hμx
        _ ≤ 4 * w.μ (M ^ 2) := mul_le_mul_of_nonneg_right h2le (w.μ_nonneg (sq_nonneg M))
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ (w.hasFDerivAt_flux x).differentiableAt) hbound (convex_segment ξ₀ ξ)
      (left_mem_segment ℝ ξ₀ ξ) (right_mem_segment ℝ ξ₀ ξ)

/-- `V`-Caccioppoli flux-vs-`V` comparison for nonincreasing `μ` (`θHi = 0`, subquadratic case). -/
theorem norm_flux_sub_le_vMap_of_θ_hi_eq_zero (hθ : w.θHi = 0) (ξ ξ₀ : E) :
    ‖w.flux ξ - w.flux ξ₀‖ ≤
      (16 / (1 - w.θLo / 2)) * Real.sqrt (w.μ (‖ξ‖ ^ 2)) * ‖w.vMap ξ - w.vMap ξ₀‖ ∧
      ‖w.flux ξ - w.flux ξ₀‖ * ‖ξ - ξ₀‖ ≤
        (64 / (1 - w.θLo / 2) ^ 2) * ‖w.vMap ξ - w.vMap ξ₀‖ ^ 2 := by
  set M := max ‖ξ‖ ‖ξ₀‖
  have h1 := w.norm_flux_sub_le_μ_max_of_θ_hi_eq_zero hθ ξ ξ₀
  have h2 := w.norm_vMap_sub_ge ξ ξ₀
  rw [hθ, zero_div, Real.rpow_zero, mul_one] at h2
  have hc : 0 < 1 - w.θLo / 2 := w.one_sub_half_θ_lo_pos
  have hrtM : Real.sqrt (w.μ (M ^ 2)) * ‖ξ - ξ₀‖ ≤
      (4 / (1 - w.θLo / 2)) * ‖w.vMap ξ - w.vMap ξ₀‖ := by
    have : (1 - w.θLo / 2) / 4 * (Real.sqrt (w.μ (M ^ 2)) * ‖ξ - ξ₀‖) ≤
        ‖w.vMap ξ - w.vMap ξ₀‖ := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 4)] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
  have hanti : w.μ (M ^ 2) ≤ w.μ (‖ξ‖ ^ 2) :=
    w.antitoneOn_μ_of_θ_hi_eq_zero hθ (sq_nonneg _) (sq_nonneg _)
      (sq_le_sq' (by linarith [norm_nonneg ξ, le_max_left ‖ξ‖ ‖ξ₀‖]) (le_max_left _ _))
  have hsqM : w.μ (M ^ 2) = Real.sqrt (w.μ (M ^ 2)) * Real.sqrt (w.μ (M ^ 2)) :=
    (Real.mul_self_sqrt (w.μ_nonneg (sq_nonneg M))).symm
  constructor
  · calc ‖w.flux ξ - w.flux ξ₀‖ ≤ 4 * w.μ (M ^ 2) * ‖ξ - ξ₀‖ := h1
      _ = 4 * Real.sqrt (w.μ (M ^ 2)) * (Real.sqrt (w.μ (M ^ 2)) * ‖ξ - ξ₀‖) := by
          conv_lhs => rw [hsqM]
          ring
      _ ≤ 4 * Real.sqrt (w.μ (‖ξ‖ ^ 2)) * ((4 / (1 - w.θLo / 2)) * ‖w.vMap ξ - w.vMap ξ₀‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hanti) (by norm_num)) hrtM
            (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (by positivity)
      _ = (16 / (1 - w.θLo / 2)) * Real.sqrt (w.μ (‖ξ‖ ^ 2)) * ‖w.vMap ξ - w.vMap ξ₀‖ := by ring
  · calc ‖w.flux ξ - w.flux ξ₀‖ * ‖ξ - ξ₀‖
        ≤ (4 * w.μ (M ^ 2) * ‖ξ - ξ₀‖) * ‖ξ - ξ₀‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = 4 * (Real.sqrt (w.μ (M ^ 2)) * ‖ξ - ξ₀‖) ^ 2 := by
          conv_lhs => rw [hsqM]
          ring
      _ ≤ 4 * ((4 / (1 - w.θLo / 2)) * ‖w.vMap ξ - w.vMap ξ₀‖) ^ 2 := by gcongr
      _ = (64 / (1 - w.θLo / 2) ^ 2) * ‖w.vMap ξ - w.vMap ξ₀‖ ^ 2 := by
          field_simp [hc.ne']; ring

end InnerProductSpace

/-! ### 3. Coordinate Matrix Representation on `EuclideanSpace` -/

section EuclideanMatrix

variable {n : ℕ}

/-- Coordinate matrix `a_{ij}(ξ) = μ(‖ξ‖^2) δ_{ij} + 2 μ'(‖ξ‖^2) ξ_i ξ_j` representing
`w.fluxDeriv ξ` on `EuclideanSpace ℝ (Fin (n + 1))`. -/
def diffMatrix (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    w.μ (‖ξ‖ ^ 2) * (if i = j then 1 else 0) + 2 * deriv w.μ (‖ξ‖ ^ 2) * ξ i * ξ j

theorem diffMatrix_mulVec (ξ η : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    (w.diffMatrix ξ *ᵥ η) i = (w.fluxDeriv ξ η) i := by
  simp only [Matrix.mulVec, dotProduct, diffMatrix, Matrix.of_apply, fluxDeriv_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

theorem matrixBilinearForm_diffMatrix (ξ η ζ : EuclideanSpace ℝ (Fin (n + 1))) :
    matrixBilinearForm (w.diffMatrix ξ) η ζ = ⟪η, w.fluxDeriv ξ ζ⟫_ℝ := by
  rw [matrixBilinearForm_apply, dotProduct, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [w.diffMatrix_mulVec, RCLike.inner_apply, conj_trivial, mul_comm]

theorem uniformlyEllipticOn_diffMatrix (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) :
    UniformlyEllipticOn Ω (fun x ↦ w.diffMatrix (G x))
      ((1 - w.θLo) * w.cLo) ((1 + w.θHi) * w.cHi) := by
  refine uniformlyEllipticOn_iff.mpr ⟨mul_pos w.one_sub_θ_lo_pos w.hc_lo,
    mul_le_mul (by linarith [w.hθ_lo_nonneg, w.hθ_hi_nonneg]) w.c_lo_le_c_hi w.hc_lo.le
      w.one_add_θ_hi_pos.le, fun x _ ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩
  · rw [← matrixBilinearForm_self, w.matrixBilinearForm_diffMatrix]
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (w.hμ_bounds _ (sq_nonneg _)).1 w.one_sub_θ_lo_pos.le)
      (sq_nonneg _)) (w.inner_fluxDeriv_bounds (G x) ξ).1
  · rw [← matrixBilinearForm_apply, w.matrixBilinearForm_diffMatrix]
    exact (w.abs_inner_fluxDeriv_le (G x) η ξ).trans (by
      gcongr
      · exact w.one_add_θ_hi_pos.le
      · exact (w.hμ_bounds _ (sq_nonneg _)).2)

theorem contDiff_matrixBilinearForm_diffMatrix :
    ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦
      matrixBilinearForm (w.diffMatrix ξ)) := by
  let innerBilin : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
    innerSL ℝ
  have heq : (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦ matrixBilinearForm (w.diffMatrix ξ)) =
      fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦
        w.μ (‖ξ‖ ^ 2) • innerBilin +
          (2 * deriv w.μ (‖ξ‖ ^ 2)) •
            (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ (Fin (n + 1)))
              (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) (innerSL ℝ ξ) (innerSL ℝ ξ)) := by
    ext ξ η ζ
    rw [w.matrixBilinearForm_diffMatrix, fluxDeriv_apply, inner_add_right, inner_smul_right,
      inner_smul_right]
    simp only [innerBilin, add_apply, smul_apply, ContinuousLinearMap.smulRightL_apply_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    rw [innerSL_apply_apply, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm ξ η]
    ring
  rw [heq]
  have hdμ : ContDiffOn ℝ ∞ (deriv w.μ) (Ioi (-w.dom)) :=
    w.hμ_smooth.deriv_of_isOpen isOpen_Ioi (m := ∞) (by simp)
  have hdcomp : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦ deriv w.μ (‖ξ‖ ^ 2)) :=
    contDiff_iff_contDiffAt.mpr fun ξ ↦
      (hdμ.contDiffAt (isOpen_Ioi.mem_nhds (show -w.dom < ‖ξ‖ ^ 2 by
        linarith [w.hdom, sq_nonneg ‖ξ‖]))).comp ξ (contDiff_norm_sq ℝ).contDiffAt
  have hinner : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦ innerSL ℝ ξ) :=
    (innerSL ℝ (E := EuclideanSpace ℝ (Fin (n + 1)))).contDiff
  have hrank1 : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦
      ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) (innerSL ℝ ξ) (innerSL ℝ ξ)) :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ (Fin (n + 1)))
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)).contDiff.comp hinner).clm_apply hinner
  exact (w.contDiff_μ_norm_sq.smul contDiff_const).add
    ((contDiff_const.mul hdcomp).smul hrank1)

end EuclideanMatrix

end RadialEllipticWeight

/-! ### 4. Concrete Superquadratic and Subquadratic Regularization Weights -/

/-- Superquadratic regularized weight `μ_{ε, K}(s) = ((ε^2 + s) / (1 + K^{-2} s))^{(p-2)/2}`
for `2 ≤ p`, `0 < ε ≤ 1 < K`. -/
def superquadWeight {p ε K : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (hε1 : ε ≤ 1) (hK : 1 < K) :
    RadialEllipticWeight where
  μ := fun s ↦ ((ε ^ 2 + s) / (1 + K⁻¹ ^ 2 * s)) ^ ((p - 2) / 2)
  dom := ε ^ 2
  hdom := sq_pos_of_pos hε
  cLo := ε ^ (p - 2)
  cHi := K ^ (p - 2)
  θLo := 0
  θHi := p - 2
  hc_lo := Real.rpow_pos_of_pos hε _
  hθ_lo_lt := zero_lt_one
  hθ_lo_nonneg := le_rfl
  hθ_hi_nonneg := sub_nonneg.mpr hp
  hμ_smooth := by
    have hKpos : 0 < K := zero_lt_one.trans hK
    have hεK : ε < K := hε1.trans_lt hK
    have hnum : ContDiffOn ℝ ∞ (fun s : ℝ ↦ ε ^ 2 + s) (Ioi (-(ε ^ 2))) :=
      contDiffOn_const.add contDiffOn_id
    have hden : ContDiffOn ℝ ∞ (fun s : ℝ ↦ 1 + K⁻¹ ^ 2 * s) (Ioi (-(ε ^ 2))) :=
      contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)
    have hden_pos : ∀ s ∈ Ioi (-(ε ^ 2)), 0 < 1 + K⁻¹ ^ 2 * s := fun s hs ↦ by
      have hs' : -(ε ^ 2) < s := hs
      have h1 : K⁻¹ ^ 2 * ε ^ 2 < 1 := by
        rw [inv_pow, inv_mul_lt_iff₀ (sq_pos_of_pos hKpos), mul_one]
        exact sq_lt_sq' (by linarith) hεK
      nlinarith [sq_pos_of_pos (inv_pos.mpr hKpos)]
    have hq_pos : ∀ s ∈ Ioi (-(ε ^ 2)), 0 < (ε ^ 2 + s) / (1 + K⁻¹ ^ 2 * s) := fun s hs ↦
      div_pos (by have : -(ε ^ 2) < s := hs; linarith) (hden_pos s hs)
    have hq : ContDiffOn ℝ ∞ (fun s : ℝ ↦ (ε ^ 2 + s) / (1 + K⁻¹ ^ 2 * s)) (Ioi (-(ε ^ 2))) :=
      hnum.div hden fun s hs ↦ (hden_pos s hs).ne'
    intro s hs
    exact ((Real.contDiffAt_rpow_const_of_ne (p := (p - 2) / 2) (hq_pos s hs).ne').comp s
      (hq.contDiffAt (isOpen_Ioi.mem_nhds hs))).contDiffWithinAt
  hμ_bounds := fun s hs ↦ by
    have hKpos : 0 < K := zero_lt_one.trans hK
    have hεK : ε ≤ K := hε1.trans hK.le
    have hden : 0 < 1 + K⁻¹ ^ 2 * s := by positivity
    have hlo : ε ^ 2 ≤ (ε ^ 2 + s) / (1 + K⁻¹ ^ 2 * s) := by
      rw [le_div_iff₀ hden]
      have h1 : ε ^ 2 * K⁻¹ ^ 2 ≤ 1 := by
        rw [inv_pow, mul_inv_le_iff₀ (sq_pos_of_pos hKpos), one_mul]
        exact sq_le_sq' (by linarith) hεK
      nlinarith
    have hhi : (ε ^ 2 + s) / (1 + K⁻¹ ^ 2 * s) ≤ K ^ 2 := by
      rw [div_le_iff₀ hden]
      have h1 : K ^ 2 * K⁻¹ ^ 2 = 1 := by field_simp [hKpos.ne']
      have h2 : ε ^ 2 ≤ K ^ 2 := sq_le_sq' (by linarith) hεK
      nlinarith
    have hpow_lo : (ε ^ 2) ^ ((p - 2) / 2) = ε ^ (p - 2) := by
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]; congr 1; norm_num; ring
    have hpow_hi : (K ^ 2) ^ ((p - 2) / 2) = K ^ (p - 2) := by
      rw [← Real.rpow_natCast K 2, ← Real.rpow_mul hKpos.le]; congr 1; norm_num; ring
    exact ⟨by rw [← hpow_lo]; exact Real.rpow_le_rpow (sq_nonneg ε) hlo (by linarith),
      by rw [← hpow_hi]
         exact Real.rpow_le_rpow (div_nonneg (by positivity) hden.le) hhi (by linarith)⟩
  hμ_deriv := fun s hs ↦ by
    have hKpos : 0 < K := zero_lt_one.trans hK
    have hεK : ε < K := hε1.trans_lt hK
    have hnum_pos : 0 < ε ^ 2 + s := by positivity
    have hden_pos : 0 < 1 + K⁻¹ ^ 2 * s := by positivity
    have hq_pos : 0 < (ε ^ 2 + s) / (1 + K⁻¹ ^ 2 * s) := div_pos hnum_pos hden_pos
    have hdq : HasDerivAt (fun t : ℝ ↦ (ε ^ 2 + t) / (1 + K⁻¹ ^ 2 * t))
        ((1 - K⁻¹ ^ 2 * ε ^ 2) / (1 + K⁻¹ ^ 2 * s) ^ 2) s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ ε ^ 2 + t) 1 s := (hasDerivAt_id' s).const_add (ε ^ 2)
      have h2 : HasDerivAt (fun t : ℝ ↦ 1 + K⁻¹ ^ 2 * t) (K⁻¹ ^ 2) s := by
        simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (K⁻¹ ^ 2)).const_add (1 : ℝ)
      convert h1.fun_div h2 hden_pos.ne' using 1; ring
    have hdμ : HasDerivAt (fun t : ℝ ↦ ((ε ^ 2 + t) / (1 + K⁻¹ ^ 2 * t)) ^ ((p - 2) / 2))
        (((1 - K⁻¹ ^ 2 * ε ^ 2) / (1 + K⁻¹ ^ 2 * s) ^ 2) * ((p - 2) / 2) *
          ((ε ^ 2 + s) / (1 + K⁻¹ ^ 2 * s)) ^ ((p - 2) / 2 - 1)) s :=
      hdq.rpow_const (p := (p - 2) / 2) (Or.inl hq_pos.ne')
    rw [hdμ.deriv]
    have h1K : 0 < 1 - K⁻¹ ^ 2 * ε ^ 2 := by
      have : K⁻¹ ^ 2 * ε ^ 2 < 1 := by
        rw [inv_pow, inv_mul_lt_iff₀ (sq_pos_of_pos hKpos), mul_one]
        exact sq_lt_sq' (by linarith) hεK
      linarith
    have hrew : 2 * s * (((1 - K⁻¹ ^ 2 * ε ^ 2) / (1 + K⁻¹ ^ 2 * s) ^ 2) * ((p - 2) / 2) *
        ((ε ^ 2 + s) / (1 + K⁻¹ ^ 2 * s)) ^ ((p - 2) / 2 - 1)) =
        (p - 2) * (s * (1 - K⁻¹ ^ 2 * ε ^ 2) / ((ε ^ 2 + s) * (1 + K⁻¹ ^ 2 * s))) *
          ((ε ^ 2 + s) / (1 + K⁻¹ ^ 2 * s)) ^ ((p - 2) / 2) := by
      have hpow : ((ε ^ 2 + s) / (1 + K⁻¹ ^ 2 * s)) ^ ((p - 2) / 2) =
          ((ε ^ 2 + s) / (1 + K⁻¹ ^ 2 * s)) ^ ((p - 2) / 2 - 1) *
            ((ε ^ 2 + s) / (1 + K⁻¹ ^ 2 * s)) := by
        rw [← Real.rpow_add_one hq_pos.ne']; ring_nf
      rw [hpow]; field_simp [hnum_pos.ne', hden_pos.ne']
    rw [hrew]
    have hfrac_nonneg : 0 ≤ s * (1 - K⁻¹ ^ 2 * ε ^ 2) / ((ε ^ 2 + s) * (1 + K⁻¹ ^ 2 * s)) :=
      div_nonneg (mul_nonneg hs h1K.le) (mul_pos hnum_pos hden_pos).le
    have hfrac_le_one : s * (1 - K⁻¹ ^ 2 * ε ^ 2) / ((ε ^ 2 + s) * (1 + K⁻¹ ^ 2 * s)) ≤ 1 := by
      rw [div_le_one (mul_pos hnum_pos hden_pos)]
      have h1 : 0 ≤ (ε ^ 2 + s) * (K⁻¹ ^ 2 * s) := by positivity
      have h2 : 0 ≤ s * (K⁻¹ ^ 2 * ε ^ 2) := by positivity
      nlinarith [sq_nonneg ε]
    have hμp : 0 ≤ ((ε ^ 2 + s) / (1 + K⁻¹ ^ 2 * s)) ^ ((p - 2) / 2) :=
      Real.rpow_nonneg hq_pos.le _
    constructor
    · rw [neg_zero, zero_mul]
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hp) hfrac_nonneg) hμp
    · calc (p - 2) * (s * (1 - K⁻¹ ^ 2 * ε ^ 2) / ((ε ^ 2 + s) * (1 + K⁻¹ ^ 2 * s))) *
              ((ε ^ 2 + s) / (1 + K⁻¹ ^ 2 * s)) ^ ((p - 2) / 2)
          ≤ (p - 2) * 1 * ((ε ^ 2 + s) / (1 + K⁻¹ ^ 2 * s)) ^ ((p - 2) / 2) := by gcongr
        _ = (p - 2) * ((ε ^ 2 + s) / (1 + K⁻¹ ^ 2 * s)) ^ ((p - 2) / 2) := by ring

/-- Subquadratic regularized weight `μ_{ε, δ}(s) = (ε^2 + s)^{(p-2)/2} + δ`
for `1 < p ≤ 2`, `0 < ε`, `0 < δ`. -/
def subquadWeight {p ε δ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hε : 0 < ε) (hδ : 0 < δ) :
    RadialEllipticWeight where
  μ := fun s ↦ (ε ^ 2 + s) ^ ((p - 2) / 2) + δ
  dom := ε ^ 2
  hdom := sq_pos_of_pos hε
  cLo := δ
  cHi := ε ^ (p - 2) + δ
  θLo := 2 - p
  θHi := 0
  hc_lo := hδ
  hθ_lo_lt := by linarith
  hθ_lo_nonneg := sub_nonneg.mpr hp2
  hθ_hi_nonneg := le_rfl
  hμ_smooth := fun s hs ↦ by
    have hpos : 0 < ε ^ 2 + s := by have : -(ε ^ 2) < s := hs; linarith
    have h1 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (ε ^ 2 + t) ^ ((p - 2) / 2)) s :=
      (Real.contDiffAt_rpow_const_of_ne (p := (p - 2) / 2) hpos.ne').comp s
        (contDiffAt_const.add contDiffAt_id)
    exact (h1.add contDiffAt_const).contDiffWithinAt
  hμ_bounds := fun s hs ↦ by
    have hpos : 0 < ε ^ 2 + s := by positivity
    have hpow_hi : (ε ^ 2 + s) ^ ((p - 2) / 2) ≤ (ε ^ 2) ^ ((p - 2) / 2) :=
      Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hε) (by linarith) (by linarith)
    have hpow_eq : (ε ^ 2) ^ ((p - 2) / 2) = ε ^ (p - 2) := by
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]; congr 1; norm_num; ring
    exact ⟨by linarith [Real.rpow_nonneg hpos.le ((p - 2) / 2)], by linarith⟩
  hμ_deriv := fun s hs ↦ by
    have hpos : 0 < ε ^ 2 + s := by positivity
    have hd1 : HasDerivAt (fun t : ℝ ↦ ε ^ 2 + t) 1 s := (hasDerivAt_id' s).const_add (ε ^ 2)
    have hd : HasDerivAt (fun t : ℝ ↦ (ε ^ 2 + t) ^ ((p - 2) / 2) + δ)
        (1 * ((p - 2) / 2) * (ε ^ 2 + s) ^ ((p - 2) / 2 - 1) + 0) s :=
      (hd1.rpow_const (p := (p - 2) / 2) (Or.inl hpos.ne')).fun_add (hasDerivAt_const s δ)
    rw [hd.deriv]
    have hpow : (ε ^ 2 + s) ^ ((p - 2) / 2) =
        (ε ^ 2 + s) ^ ((p - 2) / 2 - 1) * (ε ^ 2 + s) := by
      rw [← Real.rpow_add_one hpos.ne']; ring_nf
    have hrew : 2 * s * (1 * ((p - 2) / 2) * (ε ^ 2 + s) ^ ((p - 2) / 2 - 1) + 0) =
        -(2 - p) * (s / (ε ^ 2 + s)) * (ε ^ 2 + s) ^ ((p - 2) / 2) := by
      rw [hpow]; field_simp [hpos.ne']; ring
    rw [hrew]
    have hfrac0 : 0 ≤ s / (ε ^ 2 + s) := div_nonneg hs hpos.le
    have hfrac1 : s / (ε ^ 2 + s) ≤ 1 := (div_le_one hpos).mpr (by linarith [sq_nonneg ε])
    have hrp : 0 ≤ (ε ^ 2 + s) ^ ((p - 2) / 2) := Real.rpow_nonneg hpos.le _
    constructor
    · have h1 : (s / (ε ^ 2 + s)) * (ε ^ 2 + s) ^ ((p - 2) / 2) ≤ (ε ^ 2 + s) ^ ((p - 2) / 2) := by
        nlinarith
      nlinarith [sub_nonneg.mpr hp2, hδ]
    · rw [zero_mul]
      have hprod : 0 ≤ (2 - p) * (s / (ε ^ 2 + s)) * (ε ^ 2 + s) ^ ((p - 2) / 2) :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hp2) hfrac0) hrp
      linarith

/-- Upper comparison for `superquadWeight`: `F_{ε, K}(ξ) ≤ (ε^2 + ‖ξ‖^2)^{p/2} / p`. -/
theorem superquadWeight_energy_le {E : Type*} [NormedAddCommGroup E]
    {p ε K : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (hε1 : ε ≤ 1) (hK : 1 < K) (ξ : E) :
    (superquadWeight hp hε hε1 hK).energy ξ ≤ (ε ^ 2 + ‖ξ‖ ^ 2) ^ (p / 2) / p := by
  have hp0 : 0 < p := by linarith
  have hint_top : IntervalIntegrable (fun s : ℝ ↦ (ε ^ 2 + s) ^ ((p - 2) / 2))
      volume 0 (‖ξ‖ ^ 2) := by
    apply ContinuousOn.intervalIntegrable_of_Icc (sq_nonneg _)
    exact (continuousOn_const.fun_add continuousOn_id).rpow_const fun s hs ↦
      Or.inl (by dsimp; linarith [sq_pos_of_pos hε, hs.1])
  have hint_w : IntervalIntegrable (superquadWeight hp hε hε1 hK).μ volume 0 (‖ξ‖ ^ 2) :=
    ((superquadWeight hp hε hε1 hK).continuousOn_μ_Ici.mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc (sq_nonneg _)
  have hle : ∫ s in (0 : ℝ)..‖ξ‖ ^ 2, (superquadWeight hp hε hε1 hK).μ s ≤
      ∫ s in (0 : ℝ)..‖ξ‖ ^ 2, (ε ^ 2 + s) ^ ((p - 2) / 2) := by
    refine intervalIntegral.integral_mono_on (sq_nonneg _) hint_w hint_top fun s hs ↦ ?_
    change ((ε ^ 2 + s) / (1 + K⁻¹ ^ 2 * s)) ^ ((p - 2) / 2) ≤ (ε ^ 2 + s) ^ ((p - 2) / 2)
    have hden : 1 ≤ 1 + K⁻¹ ^ 2 * s := by linarith [mul_nonneg (sq_nonneg K⁻¹) hs.1]
    exact Real.rpow_le_rpow (div_nonneg (by linarith [sq_pos_of_pos hε, hs.1]) (by linarith))
      (div_le_self (by linarith [sq_pos_of_pos hε, hs.1]) hden) (by linarith)
  have heval : ∫ s in (0 : ℝ)..‖ξ‖ ^ 2, (ε ^ 2 + s) ^ ((p - 2) / 2) =
      (2 / p) * ((ε ^ 2 + ‖ξ‖ ^ 2) ^ (p / 2) - (ε ^ 2) ^ (p / 2)) := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) (‖ξ‖ ^ 2),
        HasDerivAt (fun s : ℝ ↦ (2 / p) * (ε ^ 2 + s) ^ (p / 2))
          ((ε ^ 2 + t) ^ ((p - 2) / 2)) t := fun t ht ↦ by
      rw [uIcc_of_le (sq_nonneg _)] at ht
      have hpos : 0 < ε ^ 2 + t := by linarith [sq_pos_of_pos hε, ht.1]
      have hd0 : HasDerivAt (fun s : ℝ ↦ ε ^ 2 + s) 1 t := (hasDerivAt_id' t).const_add (ε ^ 2)
      convert (hd0.rpow_const (p := p / 2) (Or.inl hpos.ne')).const_mul (2 / p) using 1
      have : p / 2 - 1 = (p - 2) / 2 := by ring
      rw [this]; field_simp [hp0.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_top, add_zero]; ring
  rw [RadialEllipticWeight.energy_def]
  have hεp : 0 ≤ (ε ^ 2) ^ (p / 2) := Real.rpow_nonneg (sq_nonneg ε) _
  have h1 : (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..‖ξ‖ ^ 2, (superquadWeight hp hε hε1 hK).μ s ≤
      (1 / 2 : ℝ) * ((2 / p) * ((ε ^ 2 + ‖ξ‖ ^ 2) ^ (p / 2) - (ε ^ 2) ^ (p / 2))) := by linarith
  calc (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..‖ξ‖ ^ 2, (superquadWeight hp hε hε1 hK).μ s
      ≤ (1 / 2 : ℝ) * ((2 / p) * ((ε ^ 2 + ‖ξ‖ ^ 2) ^ (p / 2) - (ε ^ 2) ^ (p / 2))) := h1
    _ = ((ε ^ 2 + ‖ξ‖ ^ 2) ^ (p / 2) - (ε ^ 2) ^ (p / 2)) / p := by field_simp [hp0.ne']
    _ ≤ (ε ^ 2 + ‖ξ‖ ^ 2) ^ (p / 2) / p :=
        div_le_div_of_nonneg_right (by linarith) hp0.le

/-- Explicit formula for `subquadWeight.energy`:
`F_{ε, δ}(ξ) = ((ε^2 + ‖ξ‖^2)^{p/2} - ε^p) / p + (δ / 2) * ‖ξ‖^2`. -/
theorem subquadWeight_energy_eq {E : Type*} [NormedAddCommGroup E]
    {p ε δ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hε : 0 < ε) (hδ : 0 < δ) (ξ : E) :
    (subquadWeight hp1 hp2 hε hδ).energy ξ =
      ((ε ^ 2 + ‖ξ‖ ^ 2) ^ (p / 2) - ε ^ p) / p + (δ / 2) * ‖ξ‖ ^ 2 := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hint : IntervalIntegrable (subquadWeight hp1 hp2 hε hδ).μ volume 0 (‖ξ‖ ^ 2) :=
    ((subquadWeight hp1 hp2 hε hδ).continuousOn_μ_Ici.mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc (sq_nonneg _)
  have hd : ∀ t ∈ uIcc (0 : ℝ) (‖ξ‖ ^ 2),
      HasDerivAt (fun s : ℝ ↦ (2 / p) * (ε ^ 2 + s) ^ (p / 2) + δ * s)
        ((subquadWeight hp1 hp2 hε hδ).μ t) t := fun t ht ↦ by
    rw [uIcc_of_le (sq_nonneg _)] at ht
    have hpos : 0 < ε ^ 2 + t := by linarith [sq_pos_of_pos hε, ht.1]
    have hd0 : HasDerivAt (fun s : ℝ ↦ ε ^ 2 + s) 1 t := (hasDerivAt_id' t).const_add (ε ^ 2)
    have h1 := (hd0.rpow_const (p := p / 2) (Or.inl hpos.ne')).const_mul (2 / p)
    have h2 : HasDerivAt (fun s : ℝ ↦ δ * s) δ t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul δ
    convert h1.fun_add h2 using 1
    change (ε ^ 2 + t) ^ ((p - 2) / 2) + δ =
      (2 / p) * (1 * (p / 2) * (ε ^ 2 + t) ^ (p / 2 - 1)) + δ
    have : p / 2 - 1 = (p - 2) / 2 := by ring
    rw [this]; field_simp [hp0.ne']
  rw [RadialEllipticWeight.energy_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have hεp : (ε ^ 2) ^ (p / 2) = ε ^ p := by
    rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]; congr 1; norm_num; ring
  rw [add_zero, mul_zero, add_zero, hεp]; ring

@[simp]
theorem superquadWeight_μ {p ε K : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (hε1 : ε ≤ 1) (hK : 1 < K)
    (s : ℝ) :
    (superquadWeight hp hε hε1 hK).μ s =
      ((ε ^ 2 + s) / (1 + K⁻¹ ^ 2 * s)) ^ ((p - 2) / 2) := by rfl

@[simp]
theorem superquadWeight_θLo {p ε K : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (hε1 : ε ≤ 1) (hK : 1 < K) :
    (superquadWeight hp hε hε1 hK).θLo = 0 := by rfl

@[simp]
theorem superquadWeight_θHi {p ε K : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (hε1 : ε ≤ 1) (hK : 1 < K) :
    (superquadWeight hp hε hε1 hK).θHi = p - 2 := by rfl

@[simp]
theorem subquadWeight_μ {p ε δ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hε : 0 < ε) (hδ : 0 < δ)
    (s : ℝ) :
    (subquadWeight hp1 hp2 hε hδ).μ s = (ε ^ 2 + s) ^ ((p - 2) / 2) + δ := by rfl

@[simp]
theorem subquadWeight_θLo {p ε δ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hε : 0 < ε) (hδ : 0 < δ) :
    (subquadWeight hp1 hp2 hε hδ).θLo = 2 - p := by rfl

@[simp]
theorem subquadWeight_θHi {p ε δ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hε : 0 < ε) (hδ : 0 < δ) :
    (subquadWeight hp1 hp2 hε hδ).θHi = 0 := by rfl

end TauCeti.PDE

end
