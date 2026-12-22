/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HyperellipticPeriod.SpiralSlit
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Branch-Cut Jump Formulas and Canonical Hyperelliptic Period Matrices

Building on `PaperLib.Analysis.HyperellipticPeriod.SpiralSlit`, this module establishes the
exact sign-change jump formulas across the even spiral branch cuts and outer branch ray, constructs
the boundary values `spiralSqrtPlus` and `spiralSqrtMinus`, proves the outer/inner factorization
on separating circles, and defines the canonical hyperelliptic period matrices `periodA`,
`periodB`, and the even branch-cut period matrix `evenCutPeriod`.

## Main declarations

- `Hyperelliptic.spiralSqrtPlus`, `Hyperelliptic.spiralSqrtMinus`,
  `Hyperelliptic.tendsto_spiralSqrt_spiralSqrtPlus`,
  `Hyperelliptic.tendsto_spiralSqrt_spiralSqrtMinus`,
  `Hyperelliptic.spiralSqrtPlus_ne_zero`, `Hyperelliptic.spiralSqrtMinus_ne_zero`: finite nonzero
  boundary limits of `spiralSqrt` approaching `spiralSlit` from `φ → 0⁺` and `φ → 2π⁻`.
- `Hyperelliptic.spiralSqrtMinus_eq_neg_spiralSqrtPlus_even`,
  `Hyperelliptic.tendsto_spiralSqrt_jump_even`,
  `Hyperelliptic.spiralSqrtMinus_eq_neg_spiralSqrtPlus_ray`,
  `Hyperelliptic.tendsto_spiralSqrt_jump_ray`: exact `-1` sign jump across every even spiral
  branch cut `(‖r (2m)‖, ‖r (2m+1)‖)` and across the outer ray `ρ > ‖r (Fin.last _)‖`.
- `Hyperelliptic.midRadius`, `Hyperelliptic.midRadius_mem_Ioo`,
  `Hyperelliptic.notMem_spiralBranchCuts_of_norm_mem_Ioo`: separating annulus geometry.
- `Hyperelliptic.periodA`, `Hyperelliptic.periodA_eq_circleIntegral`: canonical $A$-period matrix
  and annulus contour invariance.
- `Hyperelliptic.periodB`, `Hyperelliptic.intervalIntegrable_periodB`: canonical $B$-period matrix
  along the odd spiral segments and integrability of its integrand.
- `Hyperelliptic.evenCutPeriod`: period matrix along the even branch cuts using the `+`-side
  boundary value `spiralSqrtPlus`.
- `Hyperelliptic.spiralSqrt_outer_inner_eq`: explicit outer/inner product factorization on any
  separating circle `‖x‖ = R` with `‖r (2m+1)‖ < R < ‖r (2m+2)‖`.

## References

* Robert Xin Dong, *Boundary asymptotics of the relative Bergman kernel metric for curves*,
  arXiv:2005.11826 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators Interval Real

noncomputable section

namespace Hyperelliptic

/-! ### 1. Jump formula and boundary limits across branch cuts -/

section JumpFormula

private lemma spiralPolar_notMem_spiralBranchCuts {g : ℕ} {r : Fin (2 * g + 1) → ℂ}
    (hr : IsOrderedModuli r) {ρ : ℝ} (hρ : 0 < ρ) {φ : ℝ} (hφ : φ ∈ Ioo 0 (2 * Real.pi)) :
    spiralPolar r ρ φ ∉ spiralBranchCuts r := fun hmem ↦
  ((bijOn_spiralPolar r).mapsTo (show (ρ, φ) ∈ Ioi 0 ×ˢ Ioo 0 (2 * Real.pi) from ⟨hρ, hφ⟩)).2
    (spiralBranchCuts_subset_spiralSlit hr hmem)

private lemma hasDerivAt_spiralPolar_angle {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (ρ φ : ℝ) :
    HasDerivAt (fun ψ : ℝ ↦ spiralPolar r ρ ψ) (Complex.I * spiralPolar r ρ φ) φ := by
  have h1 := ((hasDerivAt_const φ (spiralAngle r ρ)).fun_add (hasDerivAt_id φ)).ofReal_comp
  exact ((h1.const_mul Complex.I).cexp.const_mul (ρ : ℂ)).congr_deriv
    (by rw [spiralPolar_def]; simp only [id_eq, zero_add, ofReal_one, mul_one]; ring)

private lemma uIcc_subset_Ioo_of_mem {a b c d : ℝ} (hc : c ∈ Ioo a b) (hd : d ∈ Ioo a b) :
    uIcc c d ⊆ Ioo a b := fun _ hx ↦
  ⟨lt_of_lt_of_le (lt_min hc.1 hd.1) hx.1, lt_of_le_of_lt hx.2 (max_lt hc.2 hd.2)⟩

private lemma spiralSqrt_div_eq_exp_integral {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r)
    {ρ : ℝ} (hρ : 0 < ρ) {φ₁ φ₂ : ℝ} (hφ₁ : φ₁ ∈ Ioo 0 (2 * Real.pi))
    (hφ₂ : φ₂ ∈ Ioo 0 (2 * Real.pi)) :
    spiralSqrt c r (spiralPolar r ρ φ₂) / spiralSqrt c r (spiralPolar r ρ φ₁) =
      Complex.exp ((1 / 2 : ℂ) * ∫ ψ in φ₁..φ₂,
        ∑ k : Fin (2 * g + 1), Complex.I * spiralPolar r ρ ψ / (spiralPolar r ρ ψ - r k)) := by
  let g_fun : ℝ → ℂ := fun ψ ↦
    (1 / 2 : ℂ) * ∑ k : Fin (2 * g + 1), Complex.I * spiralPolar r ρ ψ / (spiralPolar r ρ ψ - r k)
  have hg_cont_Ioo : ContinuousOn g_fun (Ioo 0 (2 * Real.pi)) := by
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun k _ ↦ ?_)
    have hcont_p : Continuous (fun ψ : ℝ ↦ spiralPolar r ρ ψ) :=
      (continuous_spiralPolar r).comp (continuous_const.prodMk continuous_id)
    refine (continuousOn_const.mul hcont_p.continuousOn).div
      (hcont_p.continuousOn.sub continuousOn_const) fun ψ hψ hsub ↦ ?_
    have hnot := spiralPolar_notMem_spiralBranchCuts hr hρ hψ
    have hsq := spiralSqrt_sq c hr hnot
    rw [Finset.prod_eq_zero (Finset.mem_univ k) hsub, mul_zero] at hsq
    exact spiralSqrt_ne_zero hc hr hnot (eq_zero_of_pow_eq_zero hsq)
  let H : ℝ → ℂ := fun ψ ↦
    spiralSqrt c r (spiralPolar r ρ ψ) * Complex.exp (-(∫ τ in φ₁..ψ, g_fun τ))
  have hH_deriv : ∀ ψ ∈ Ioo (0 : ℝ) (2 * Real.pi), HasDerivAt H 0 ψ := fun ψ hψ ↦ by
    have hnot := spiralPolar_notMem_spiralBranchCuts hr hρ hψ
    have hd1 : HasDerivAt (fun τ ↦ spiralSqrt c r (spiralPolar r ρ τ))
        (g_fun ψ * spiralSqrt c r (spiralPolar r ρ ψ)) ψ := by
      refine ((hasDerivAt_spiralSqrt c hr hnot).comp ψ
        (hasDerivAt_spiralPolar_angle r ρ ψ)).congr_deriv ?_
      dsimp only [g_fun]
      rw [mul_right_comm _ (spiralSqrt c r _), mul_assoc (1 / 2 : ℂ), Finset.sum_mul]
      congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hd_int := intervalIntegral.integral_hasDerivAt_right
      ((hg_cont_Ioo.mono (uIcc_subset_Ioo_of_mem hφ₁ hψ)).intervalIntegrable)
      (hg_cont_Ioo.stronglyMeasurableAtFilter isOpen_Ioo ψ hψ)
      (hg_cont_Ioo.continuousAt (isOpen_Ioo.mem_nhds hψ))
    exact (hd1.fun_mul (hd_int.fun_neg).cexp).congr_deriv (by ring)
  have hH_const := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun ψ hψ ↦ (hH_deriv ψ hψ).differentiableAt.differentiableWithinAt)
    (fun ψ hψ ↦ (hH_deriv ψ hψ).deriv) hφ₂ hφ₁
  simp only [H, intervalIntegral.integral_same, neg_zero, Complex.exp_zero, mul_one] at hH_const
  have hne1 := spiralSqrt_ne_zero hc hr (spiralPolar_notMem_spiralBranchCuts hr hρ hφ₁)
  have hfactor : ∫ ψ in φ₁..φ₂, g_fun ψ = (1 / 2 : ℂ) * ∫ ψ in φ₁..φ₂,
      ∑ k : Fin (2 * g + 1), Complex.I * spiralPolar r ρ ψ / (spiralPolar r ρ ψ - r k) :=
    intervalIntegral.integral_const_mul _ _
  rw [← hfactor, div_eq_iff hne1, ← hH_const]
  calc spiralSqrt c r (spiralPolar r ρ φ₂)
      = spiralSqrt c r (spiralPolar r ρ φ₂) *
          (Complex.exp (∫ ψ in φ₁..φ₂, g_fun ψ) * Complex.exp (-(∫ ψ in φ₁..φ₂, g_fun ψ))) := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    _ = Complex.exp (∫ ψ in φ₁..φ₂, g_fun ψ) *
          (spiralSqrt c r (spiralPolar r ρ φ₂) * Complex.exp (-(∫ ψ in φ₁..φ₂, g_fun ψ))) := by
        ring

private lemma integral_spiralPolar_logDeriv {g : ℕ} (r : Fin (2 * g + 1) → ℂ)
    {ρ : ℝ} (hρ : 0 < ρ) (w : ℂ) (hw : ‖w‖ ≠ ρ) :
    (∫ ψ in (0 : ℝ)..(2 * Real.pi),
      Complex.I * spiralPolar r ρ ψ / (spiralPolar r ρ ψ - w)) =
      if ‖w‖ < ρ then 2 * Real.pi * Complex.I else 0 := by
  have hshift : (∫ ψ in (0 : ℝ)..(2 * Real.pi),
      Complex.I * spiralPolar r ρ ψ / (spiralPolar r ρ ψ - w)) = ∮ z in C(0, ρ), (z - w)⁻¹ := by
    rw [circleIntegral]
    have hper : Function.Periodic
        (fun θ : ℝ ↦ deriv (circleMap 0 ρ) θ • (circleMap 0 ρ θ - w)⁻¹) (2 * Real.pi) := fun θ ↦ by
      dsimp only
      rw [(hasDerivAt_circleMap 0 ρ (θ + 2 * Real.pi)).deriv,
        (hasDerivAt_circleMap 0 ρ θ).deriv, periodic_circleMap 0 ρ θ]
    have hshift_int := hper.intervalIntegral_add_eq (spiralAngle r ρ) 0
    rw [zero_add] at hshift_int
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun θ : ℝ ↦ deriv (circleMap 0 ρ) θ • (circleMap 0 ρ θ - w)⁻¹) (spiralAngle r ρ)
      (a := 0) (b := 2 * Real.pi)
    rw [add_zero] at hcomp; rw [← hshift_int, ← hcomp]
    refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
    have hcm : circleMap 0 ρ (spiralAngle r ρ + ψ) = spiralPolar r ρ ψ := by
      rw [circleMap, spiralPolar_def, zero_add, mul_comm Complex.I]
    rw [(hasDerivAt_circleMap 0 ρ (spiralAngle r ρ + ψ)).deriv, hcm, smul_eq_mul,
      div_eq_mul_inv, mul_comm Complex.I]
  rw [hshift]; split_ifs with hlt
  · exact circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.mpr hlt)
  · have hgt : ρ < ‖w‖ := lt_of_le_of_ne (le_of_not_gt hlt) hw.symm
    have hdiff : DiffContOnCl ℂ (fun z : ℂ ↦ (z - w)⁻¹) (Metric.ball 0 ρ) :=
      DifferentiableOn.diffContOnCl fun z hz ↦ by
        have hne : z - w ≠ 0 := fun h ↦ by
          rw [closure_ball (0 : ℂ) hρ.ne', mem_closedBall_zero_iff] at hz
          linarith [congrArg norm (sub_eq_zero.mp h)]
        exact ((differentiableAt_id.sub_const w).inv hne).differentiableWithinAt
    exact hdiff.circleIntegral_eq_zero hρ.le

/-- Right-hand boundary value of `spiralSqrt c r` as `φ → 0⁺` at radius `ρ`. -/
def spiralSqrtPlus {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (ρ : ℝ) : ℂ :=
  spiralSqrt c r (spiralPolar r ρ Real.pi) *
    Complex.exp ((1 / 2 : ℂ) * ∫ ψ in Real.pi..(0 : ℝ),
      ∑ k : Fin (2 * g + 1), Complex.I * spiralPolar r ρ ψ / (spiralPolar r ρ ψ - r k))

theorem spiralSqrtPlus_def {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (ρ : ℝ) :
    spiralSqrtPlus c r ρ = spiralSqrt c r (spiralPolar r ρ Real.pi) *
      Complex.exp ((1 / 2 : ℂ) * ∫ ψ in Real.pi..(0 : ℝ),
        ∑ k : Fin (2 * g + 1), Complex.I * spiralPolar r ρ ψ / (spiralPolar r ρ ψ - r k)) := rfl

/-- Left-hand boundary value of `spiralSqrt c r` as `φ → 2π⁻` at radius `ρ`. -/
def spiralSqrtMinus {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (ρ : ℝ) : ℂ :=
  spiralSqrt c r (spiralPolar r ρ Real.pi) *
    Complex.exp ((1 / 2 : ℂ) * ∫ ψ in Real.pi..(2 * Real.pi),
      ∑ k : Fin (2 * g + 1), Complex.I * spiralPolar r ρ ψ / (spiralPolar r ρ ψ - r k))

theorem spiralSqrtMinus_def {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (ρ : ℝ) :
    spiralSqrtMinus c r ρ = spiralSqrt c r (spiralPolar r ρ Real.pi) *
      Complex.exp ((1 / 2 : ℂ) * ∫ ψ in Real.pi..(2 * Real.pi),
        ∑ k : Fin (2 * g + 1), Complex.I * spiralPolar r ρ ψ / (spiralPolar r ρ ψ - r k)) := rfl

private lemma continuous_spiralPolar_logDeriv_sum {g : ℕ} (r : Fin (2 * g + 1) → ℂ)
    {ρ : ℝ} (hρ : 0 < ρ) (havoid : ∀ k : Fin (2 * g + 1), ‖r k‖ ≠ ρ) :
    Continuous (fun ψ : ℝ ↦
      ∑ k : Fin (2 * g + 1), Complex.I * spiralPolar r ρ ψ / (spiralPolar r ρ ψ - r k)) := by
  refine continuous_finsetSum _ fun k _ ↦ ?_
  have hcont_p : Continuous (fun ψ : ℝ ↦ spiralPolar r ρ ψ) :=
    (continuous_spiralPolar r).comp (continuous_const.prodMk continuous_id)
  refine (continuous_const.mul hcont_p).div (hcont_p.sub continuous_const) fun ψ hsub ↦ ?_
  have := congrArg norm (sub_eq_zero.mp hsub); rw [norm_spiralPolar r hρ.le] at this
  exact havoid k this.symm

/-- `spiralSqrt c r (spiralPolar r ρ φ)` converges to `spiralSqrtPlus c r ρ` as `φ → 0⁺` whenever
`ρ > 0` avoids all branch-point moduli. -/
theorem tendsto_spiralSqrt_spiralSqrtPlus {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r)
    {ρ : ℝ} (hρ : 0 < ρ) (havoid : ∀ k : Fin (2 * g + 1), ‖r k‖ ≠ ρ) :
    Tendsto (fun ε : ℝ ↦ spiralSqrt c r (spiralPolar r ρ ε))
      (𝓝[>] 0) (𝓝 (spiralSqrtPlus c r ρ)) := by
  let f : ℝ → ℂ := fun ψ ↦
    ∑ k : Fin (2 * g + 1), Complex.I * spiralPolar r ρ ψ / (spiralPolar r ρ ψ - r k)
  have hf_cont := continuous_spiralPolar_logDeriv_sum r hρ havoid
  have hpi_mem : Real.pi ∈ Ioo (0 : ℝ) (2 * Real.pi) := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hev : (fun ε : ℝ ↦ spiralSqrt c r (spiralPolar r ρ ε)) =ᶠ[𝓝[>] 0]
      fun ε ↦ spiralSqrt c r (spiralPolar r ρ Real.pi) *
        Complex.exp ((1 / 2 : ℂ) * ∫ ψ in Real.pi..ε, f ψ) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * Real.pi)] with ε hε
    have hdiv := spiralSqrt_div_eq_exp_integral hc hr hρ hpi_mem hε
    have hne := spiralSqrt_ne_zero hc hr (spiralPolar_notMem_spiralBranchCuts hr hρ hpi_mem)
    simpa [mul_comm, f] using (div_eq_iff hne).mp hdiv
  refine Tendsto.congr' hev.symm ?_
  have hint_cont : Continuous (fun ε : ℝ ↦ ∫ ψ in Real.pi..ε, f ψ) :=
    intervalIntegral.continuous_primitive (μ := volume)
      (fun a b ↦ hf_cont.intervalIntegrable a b) Real.pi
  exact (((hint_cont.continuousAt (x := 0)).const_mul (1 / 2 : ℂ)).cexp.const_mul
    (spiralSqrt c r (spiralPolar r ρ Real.pi))).tendsto.mono_left nhdsWithin_le_nhds

/-- `spiralSqrt c r (spiralPolar r ρ (2π - ε))` converges to `spiralSqrtMinus c r ρ` as `ε → 0⁺`
whenever `ρ > 0` avoids all branch-point moduli. -/
theorem tendsto_spiralSqrt_spiralSqrtMinus {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r)
    {ρ : ℝ} (hρ : 0 < ρ) (havoid : ∀ k : Fin (2 * g + 1), ‖r k‖ ≠ ρ) :
    Tendsto (fun ε : ℝ ↦ spiralSqrt c r (spiralPolar r ρ (2 * Real.pi - ε)))
      (𝓝[>] 0) (𝓝 (spiralSqrtMinus c r ρ)) := by
  let f : ℝ → ℂ := fun ψ ↦
    ∑ k : Fin (2 * g + 1), Complex.I * spiralPolar r ρ ψ / (spiralPolar r ρ ψ - r k)
  have hf_cont := continuous_spiralPolar_logDeriv_sum r hρ havoid
  have hpi_mem : Real.pi ∈ Ioo (0 : ℝ) (2 * Real.pi) := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hev : (fun ε : ℝ ↦ spiralSqrt c r (spiralPolar r ρ (2 * Real.pi - ε))) =ᶠ[𝓝[>] 0]
      fun ε ↦ spiralSqrt c r (spiralPolar r ρ Real.pi) *
        Complex.exp ((1 / 2 : ℂ) * ∫ ψ in Real.pi..(2 * Real.pi - ε), f ψ) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * Real.pi)] with ε hε
    have h2pi_mem : 2 * Real.pi - ε ∈ Ioo (0 : ℝ) (2 * Real.pi) :=
      ⟨by linarith [hε.2], by linarith [hε.1]⟩
    have hdiv := spiralSqrt_div_eq_exp_integral hc hr hρ hpi_mem h2pi_mem
    have hne := spiralSqrt_ne_zero hc hr (spiralPolar_notMem_spiralBranchCuts hr hρ hpi_mem)
    simpa [mul_comm, f] using (div_eq_iff hne).mp hdiv
  refine Tendsto.congr' hev.symm ?_
  have hint_cont : Continuous (fun ε : ℝ ↦ ∫ ψ in Real.pi..(2 * Real.pi - ε), f ψ) :=
    (intervalIntegral.continuous_primitive (μ := volume)
      (fun a b ↦ hf_cont.intervalIntegrable a b) Real.pi).comp (continuous_const.sub continuous_id)
  have hlim : Tendsto (fun ε : ℝ ↦ spiralSqrt c r (spiralPolar r ρ Real.pi) *
      Complex.exp ((1 / 2 : ℂ) * ∫ ψ in Real.pi..(2 * Real.pi - ε), f ψ))
      (𝓝 (0 : ℝ)) (𝓝 (spiralSqrtMinus c r ρ)) := by
    have h := ((hint_cont.continuousAt (x := (0 : ℝ))).const_mul (1 / 2 : ℂ)).cexp.const_mul
      (spiralSqrt c r (spiralPolar r ρ Real.pi))
    have hval : spiralSqrt c r (spiralPolar r ρ Real.pi) *
        Complex.exp ((1 / 2 : ℂ) * ∫ ψ in Real.pi..(2 * Real.pi - (0 : ℝ)), f ψ) =
        spiralSqrtMinus c r ρ := by simp [spiralSqrtMinus_def, f]
    simpa only [hval] using h.tendsto
  exact hlim.mono_left nhdsWithin_le_nhds

/-- Nonvanishing of `spiralSqrtPlus c r ρ` for `c ≠ 0` and `ρ > 0`. -/
theorem spiralSqrtPlus_ne_zero {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) {ρ : ℝ} (hρ : 0 < ρ) :
    spiralSqrtPlus c r ρ ≠ 0 := mul_ne_zero (spiralSqrt_ne_zero hc hr
  (spiralPolar_notMem_spiralBranchCuts hr hρ ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩))
  (Complex.exp_ne_zero _)

/-- Nonvanishing of `spiralSqrtMinus c r ρ` for `c ≠ 0` and `ρ > 0`. -/
theorem spiralSqrtMinus_ne_zero {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) {ρ : ℝ} (hρ : 0 < ρ) :
    spiralSqrtMinus c r ρ ≠ 0 := mul_ne_zero (spiralSqrt_ne_zero hc hr
  (spiralPolar_notMem_spiralBranchCuts hr hρ ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩))
  (Complex.exp_ne_zero _)

private lemma spiralSqrtMinus_div_spiralSqrtPlus {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r)
    {ρ : ℝ} (hρ : 0 < ρ) (havoid : ∀ k : Fin (2 * g + 1), ‖r k‖ ≠ ρ) :
    spiralSqrtMinus c r ρ / spiralSqrtPlus c r ρ =
      (-1 : ℂ) ^ (Finset.univ.filter fun k : Fin (2 * g + 1) ↦ ‖r k‖ < ρ).card := by
  let f : ℝ → ℂ := fun ψ ↦
    ∑ k : Fin (2 * g + 1), Complex.I * spiralPolar r ρ ψ / (spiralPolar r ρ ψ - r k)
  have hf_cont := continuous_spiralPolar_logDeriv_sum r hρ havoid
  have hne := spiralSqrt_ne_zero hc hr
    (spiralPolar_notMem_spiralBranchCuts hr hρ ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩)
  rw [spiralSqrtMinus_def, spiralSqrtPlus_def, mul_div_mul_left _ _ hne, ← Complex.exp_sub,
    ← mul_sub]
  have hadd : (∫ ψ in Real.pi..(2 * Real.pi), f ψ) - (∫ ψ in Real.pi..(0 : ℝ), f ψ) =
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), f ψ := by
    rw [intervalIntegral.integral_symm 0 Real.pi, sub_neg_eq_add, add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 Real.pi) (hf_cont.intervalIntegrable Real.pi (2 * Real.pi))
  rw [hadd]
  have hsum_int : (∫ ψ in (0 : ℝ)..(2 * Real.pi), f ψ) =
      ∑ k : Fin (2 * g + 1), ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        Complex.I * spiralPolar r ρ ψ / (spiralPolar r ρ ψ - r k) := by
    refine intervalIntegral.integral_finsetSum fun k _ ↦ ?_
    have hcont_p : Continuous (fun ψ : ℝ ↦ spiralPolar r ρ ψ) :=
      (continuous_spiralPolar r).comp (continuous_const.prodMk continuous_id)
    exact ((continuous_const.mul hcont_p).div (hcont_p.sub continuous_const) fun ψ hsub ↦ by
      have := congrArg norm (sub_eq_zero.mp hsub); rw [norm_spiralPolar r hρ.le] at this
      exact havoid k this.symm).intervalIntegrable 0 (2 * Real.pi)
  rw [hsum_int]; simp_rw [fun k ↦ integral_spiralPolar_logDeriv r hρ (r k) (havoid k)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    show (1 / 2 : ℂ) * (((Finset.univ.filter fun k : Fin (2 * g + 1) ↦ ‖r k‖ < ρ).card : ℂ) *
      (2 * Real.pi * Complex.I)) =
      ((Finset.univ.filter fun k : Fin (2 * g + 1) ↦ ‖r k‖ < ρ).card : ℕ) *
        (Real.pi * Complex.I) by ring,
    exp_natCast_mul, Complex.exp_pi_mul_I]

private lemma norm_ne_of_mem_even_Ioo {g : ℕ} {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r)
    (m : Fin g) {ρ : ℝ} (hρ : ρ ∈ Ioo ‖r ⟨2 * m.val, by omega⟩‖ ‖r ⟨2 * m.val + 1, by omega⟩‖) :
    ∀ k : Fin (2 * g + 1), ‖r k‖ ≠ ρ := fun k hk ↦ by
  by_cases hle : k.val ≤ 2 * m.val
  · linarith [hr.monotone (show k ≤ ⟨2 * m.val, by omega⟩ from hle), hρ.1]
  · linarith [hr.monotone (show ⟨2 * m.val + 1, by omega⟩ ≤ k from by
      change 2 * m.val + 1 ≤ k.val; omega), hρ.2]

/-- Across an even branch cut `(‖r (2m)‖, ‖r (2m+1)‖)`, the boundary values satisfy
`spiralSqrtMinus c r ρ = -spiralSqrtPlus c r ρ`. -/
theorem spiralSqrtMinus_eq_neg_spiralSqrtPlus_even {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (m : Fin g)
    {ρ : ℝ} (hρ : ρ ∈ Ioo ‖r ⟨2 * m.val, by omega⟩‖ ‖r ⟨2 * m.val + 1, by omega⟩‖) :
    spiralSqrtMinus c r ρ = -spiralSqrtPlus c r ρ := by
  have hρ_pos : 0 < ρ := (norm_nonneg _).trans_lt hρ.1
  have hcard : (Finset.univ.filter fun k : Fin (2 * g + 1) ↦ ‖r k‖ < ρ).card = 2 * m.val + 1 := by
    have hfilt : (Finset.univ.filter fun k : Fin (2 * g + 1) ↦ ‖r k‖ < ρ) =
        Finset.univ.filter fun k : Fin (2 * g + 1) ↦ k.val < 2 * m.val + 1 := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hlt; by_contra hge
        linarith [hr.monotone (show ⟨2 * m.val + 1, by omega⟩ ≤ k from by
          change 2 * m.val + 1 ≤ k.val; omega), hρ.2]
      · intro hlt
        linarith [hr.monotone (show k ≤ ⟨2 * m.val, by omega⟩ from by
          change k.val ≤ 2 * m.val; omega), hρ.1]
    rw [hfilt]
    have hbij : (Finset.univ.filter fun k : Fin (2 * g + 1) ↦ k.val < 2 * m.val + 1).card =
        (Finset.univ : Finset (Fin (2 * m.val + 1))).card := by
      refine Finset.card_bij (fun k hk ↦ ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
          Fin.ext rfl⟩)
    rw [hbij, Finset.card_fin]
  have hratio := spiralSqrtMinus_div_spiralSqrtPlus hc hr hρ_pos (norm_ne_of_mem_even_Ioo hr m hρ)
  have hneg : (-1 : ℂ) ^ (2 * m.val + 1) = -1 := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
  rw [hcard, hneg] at hratio
  linear_combination (div_eq_iff (spiralSqrtPlus_ne_zero hc hr hρ_pos)).mp hratio

/-- Jump formula across an even branch cut `(‖r (2m)‖, ‖r (2m+1)‖)`:
the ratio `spiralSqrt(ρ, 2π - ε) / spiralSqrt(ρ, ε)` converges to `-1` as `ε → 0⁺`. -/
theorem tendsto_spiralSqrt_jump_even {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (m : Fin g)
    {ρ : ℝ} (hρ : ρ ∈ Ioo ‖r ⟨2 * m.val, by omega⟩‖ ‖r ⟨2 * m.val + 1, by omega⟩‖) :
    Tendsto (fun ε : ℝ ↦
        spiralSqrt c r (spiralPolar r ρ (2 * Real.pi - ε)) /
          spiralSqrt c r (spiralPolar r ρ ε))
      (𝓝[>] 0) (𝓝 (-1)) := by
  have hρ_pos : 0 < ρ := (norm_nonneg _).trans_lt hρ.1
  have havoid := norm_ne_of_mem_even_Ioo hr m hρ
  have hne := spiralSqrtPlus_ne_zero hc hr hρ_pos
  have hlim := (tendsto_spiralSqrt_spiralSqrtMinus hc hr hρ_pos havoid).div
    (tendsto_spiralSqrt_spiralSqrtPlus hc hr hρ_pos havoid) hne
  rwa [spiralSqrtMinus_eq_neg_spiralSqrtPlus_even hc hr m hρ, neg_div, div_self hne] at hlim

/-- Across the outer branch ray `ρ > ‖r (Fin.last _)‖`, the boundary values satisfy
`spiralSqrtMinus c r ρ = -spiralSqrtPlus c r ρ`. -/
theorem spiralSqrtMinus_eq_neg_spiralSqrtPlus_ray {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r)
    {ρ : ℝ} (hρ : ‖r (Fin.last (2 * g))‖ < ρ) :
    spiralSqrtMinus c r ρ = -spiralSqrtPlus c r ρ := by
  have hρ_pos : 0 < ρ := (norm_nonneg _).trans_lt hρ
  have havoid : ∀ k : Fin (2 * g + 1), ‖r k‖ ≠ ρ := fun k hk ↦ by
    linarith [hr.monotone (Fin.le_last k)]
  have hall : (Finset.univ.filter fun k : Fin (2 * g + 1) ↦ ‖r k‖ < ρ) = Finset.univ := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (hr.monotone (Fin.le_last k)).trans_lt hρ
  have hratio := spiralSqrtMinus_div_spiralSqrtPlus hc hr hρ_pos havoid
  have hneg : (-1 : ℂ) ^ (2 * g + 1) = -1 := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
  rw [hall, Finset.card_fin, hneg] at hratio
  linear_combination (div_eq_iff (spiralSqrtPlus_ne_zero hc hr hρ_pos)).mp hratio

/-- Jump formula across the outer branch ray `ρ > ‖r (Fin.last _)‖`:
the ratio `spiralSqrt(ρ, 2π - ε) / spiralSqrt(ρ, ε)` converges to `-1` as `ε → 0⁺`. -/
theorem tendsto_spiralSqrt_jump_ray {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r)
    {ρ : ℝ} (hρ : ‖r (Fin.last (2 * g))‖ < ρ) :
    Tendsto (fun ε : ℝ ↦
        spiralSqrt c r (spiralPolar r ρ (2 * Real.pi - ε)) /
          spiralSqrt c r (spiralPolar r ρ ε))
      (𝓝[>] 0) (𝓝 (-1)) := by
  have hρ_pos : 0 < ρ := (norm_nonneg _).trans_lt hρ
  have havoid : ∀ k : Fin (2 * g + 1), ‖r k‖ ≠ ρ := fun k hk ↦ by
    linarith [hr.monotone (Fin.le_last k)]
  have hne := spiralSqrtPlus_ne_zero hc hr hρ_pos
  have hlim := (tendsto_spiralSqrt_spiralSqrtMinus hc hr hρ_pos havoid).div
    (tendsto_spiralSqrt_spiralSqrtPlus hc hr hρ_pos havoid) hne
  rwa [spiralSqrtMinus_eq_neg_spiralSqrtPlus_ray hc hr hρ, neg_div, div_self hne] at hlim

end JumpFormula

/-! ### 2. Canonical period matrices and outer/inner factorization -/

section PeriodMatrices

/-- Midpoint radius `(‖r (2m + 1)‖ + ‖r (2m + 2)‖) / 2` in the `m`-th separating annulus. -/
def midRadius {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (m : Fin g) : ℝ :=
  (‖r ⟨2 * m.val + 1, by omega⟩‖ + ‖r ⟨2 * m.val + 2, by omega⟩‖) / 2

theorem midRadius_def {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (m : Fin g) :
    midRadius r m = (‖r ⟨2 * m.val + 1, by omega⟩‖ + ‖r ⟨2 * m.val + 2, by omega⟩‖) / 2 := rfl

/-- `midRadius r m` lies strictly between `‖r (2m + 1)‖` and `‖r (2m + 2)‖`. -/
theorem midRadius_mem_Ioo {g : ℕ} {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (m : Fin g) :
    midRadius r m ∈ Ioo ‖r ⟨2 * m.val + 1, by omega⟩‖ ‖r ⟨2 * m.val + 2, by omega⟩‖ := by
  have hlt : ‖r ⟨2 * m.val + 1, by omega⟩‖ < ‖r ⟨2 * m.val + 2, by omega⟩‖ :=
    hr (show (⟨2 * m.val + 1, by omega⟩ : Fin (2 * g + 1)) < ⟨2 * m.val + 2, by omega⟩ from
      Nat.lt_succ_self _)
  rw [midRadius_def]; constructor <;> linarith

/-- Every point `z` with modulus strictly between `‖r (2m + 1)‖` and `‖r (2m + 2)‖` avoids
`spiralBranchCuts r`. -/
theorem notMem_spiralBranchCuts_of_norm_mem_Ioo {g : ℕ} {r : Fin (2 * g + 1) → ℂ}
    (hr : IsOrderedModuli r) (m : Fin g) {z : ℂ}
    (hz : ‖z‖ ∈ Ioo ‖r ⟨2 * m.val + 1, by omega⟩‖ ‖r ⟨2 * m.val + 2, by omega⟩‖) :
    z ∉ spiralBranchCuts r := by
  rw [spiralBranchCuts_def, Set.mem_union, not_or]; constructor
  · rw [Set.mem_iUnion, not_exists]; rintro j ⟨t, ht, rfl⟩
    rw [norm_spiralSeg_eq r _ ht] at hz
    have hord_j : ‖r ⟨2 * j.val, by omega⟩‖ < ‖r ⟨2 * j.val + 1, by omega⟩‖ :=
      hr (show (⟨2 * j.val, by omega⟩ : Fin (2 * g + 1)) < ⟨2 * j.val + 1, by omega⟩ from
        Nat.lt_succ_self _)
    have hc : (⟨2 * j.val, by omega⟩ : Fin (2 * g)).castSucc = ⟨2 * j.val, by omega⟩ := rfl
    have hs : (⟨2 * j.val, by omega⟩ : Fin (2 * g)).succ = ⟨2 * j.val + 1, by omega⟩ := rfl
    rw [hc, hs] at hz
    by_cases hjm : j.val ≤ m.val
    · have hle := hr.monotone (show (⟨2 * j.val + 1, by omega⟩ : Fin (2 * g + 1)) ≤
        ⟨2 * m.val + 1, by omega⟩ from by change 2 * j.val + 1 ≤ 2 * m.val + 1; omega)
      nlinarith [ht.1, ht.2, hz.1]
    · have hge := hr.monotone (show (⟨2 * m.val + 2, by omega⟩ : Fin (2 * g + 1)) ≤
        ⟨2 * j.val, by omega⟩ from by change 2 * m.val + 2 ≤ 2 * j.val; omega)
      nlinarith [ht.1, ht.2, hz.2]
  · rintro ⟨t, ht, rfl⟩; rw [norm_spiralRay_eq r ht] at hz
    have hle := hr.monotone (Fin.le_last (⟨2 * m.val + 2, by omega⟩ : Fin (2 * g + 1)))
    have ht0 : 0 ≤ t := ht; linarith [hz.2]

/-- Canonical $A$-period matrix `(periodA c r) i m` integrated over `C(0, midRadius r m)`. -/
def periodA {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  Matrix.of fun i m ↦ ∮ x in C(0, midRadius r m), x ^ i.val / spiralSqrt c r x

theorem periodA_def {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) :
    periodA c r = Matrix.of fun i m ↦
      ∮ x in C(0, midRadius r m), x ^ i.val / spiralSqrt c r x := rfl

@[simp, grind =]
theorem periodA_apply {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (i m : Fin g) :
    periodA c r i m = ∮ x in C(0, midRadius r m), x ^ i.val / spiralSqrt c r x := rfl

/-- Annulus contour invariance of `periodA`: for `IsOrderedModuli r`, `c ≠ 0`, and any radius `R`
strictly between `‖r (2m + 1)‖` and `‖r (2m + 2)‖`, `periodA c r i m` equals the circle integral
over `C(0, R)`. -/
theorem periodA_eq_circleIntegral {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (i m : Fin g)
    {R : ℝ} (hlo : ‖r ⟨2 * m.val + 1, by omega⟩‖ < R)
    (hhi : R < ‖r ⟨2 * m.val + 2, by omega⟩‖) :
    periodA c r i m = ∮ x in C(0, R), x ^ i.val / spiralSqrt c r x := by
  rw [periodA_apply]; set R₀ := midRadius r m; have hR₀ := midRadius_mem_Ioo hr m
  have hdiff_ann : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ ≤ r₂ →
      ‖r ⟨2 * m.val + 1, by omega⟩‖ < r₁ → r₂ < ‖r ⟨2 * m.val + 2, by omega⟩‖ →
      (∮ x in C(0, r₂), x ^ i.val / spiralSqrt c r x) =
        ∮ x in C(0, r₁), x ^ i.val / spiralSqrt c r x := fun r₁ r₂ hr₁ hle h1 h2 ↦ by
    have hdiff_on : ∀ z ∈ closedBall (0 : ℂ) r₂ \ ball (0 : ℂ) r₁,
        DifferentiableAt ℂ (fun x ↦ x ^ i.val / spiralSqrt c r x) z := fun z hz ↦ by
      rw [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt] at hz
      have hnot := notMem_spiralBranchCuts_of_norm_mem_Ioo hr m ⟨h1.trans_le hz.2, hz.1.trans_lt h2⟩
      exact (differentiableAt_id.pow i.val).div (differentiableAt_spiralSqrt c r hnot)
        (spiralSqrt_ne_zero hc hr hnot)
    exact Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr₁ hle
      countable_empty (fun z hz ↦ (hdiff_on z hz).continuousAt.continuousWithinAt) fun z hz ↦
        hdiff_on z ⟨ball_subset_closedBall hz.1.1, fun h ↦ hz.1.2 (ball_subset_closedBall h)⟩
  rcases le_total R R₀ with hle | hle
  · exact hdiff_ann R R₀ ((norm_nonneg _).trans_lt hlo) hle hlo hR₀.2
  · exact (hdiff_ann R₀ R ((norm_nonneg _).trans_lt hR₀.1) hle hR₀.1 hhi).symm

/-- Canonical $B$-period matrix `(periodB c r) i m` integrated along the odd spiral segment
connecting `r (2m + 1)` to `r (2m + 2)`. -/
def periodB {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  Matrix.of fun i m ↦ -2 * ∫ t in (0 : ℝ)..1,
    (spiralSeg r ⟨2 * m.val + 1, by omega⟩ t) ^ i.val /
      spiralSqrt c r (spiralSeg r ⟨2 * m.val + 1, by omega⟩ t) *
      spiralSegDeriv r ⟨2 * m.val + 1, by omega⟩ t

theorem periodB_def {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) :
    periodB c r = Matrix.of fun i m ↦ -2 * ∫ t in (0 : ℝ)..1,
      (spiralSeg r ⟨2 * m.val + 1, by omega⟩ t) ^ i.val /
        spiralSqrt c r (spiralSeg r ⟨2 * m.val + 1, by omega⟩ t) *
        spiralSegDeriv r ⟨2 * m.val + 1, by omega⟩ t := rfl

@[simp, grind =]
theorem periodB_apply {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (i m : Fin g) :
    periodB c r i m = -2 * ∫ t in (0 : ℝ)..1,
      (spiralSeg r ⟨2 * m.val + 1, by omega⟩ t) ^ i.val /
        spiralSqrt c r (spiralSeg r ⟨2 * m.val + 1, by omega⟩ t) *
        spiralSegDeriv r ⟨2 * m.val + 1, by omega⟩ t := rfl

/-- Period matrix along the even branch cuts `[r (2m), r (2m + 1)]`, evaluated using the `+`-side
boundary value `spiralSqrtPlus` along the spiral segment. -/
def evenCutPeriod {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  Matrix.of fun i m ↦ 2 * ∫ t in (0 : ℝ)..1,
    (spiralSeg r ⟨2 * m.val, by omega⟩ t) ^ i.val /
      spiralSqrtPlus c r ‖spiralSeg r ⟨2 * m.val, by omega⟩ t‖ *
      spiralSegDeriv r ⟨2 * m.val, by omega⟩ t

theorem evenCutPeriod_def {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) :
    evenCutPeriod c r = Matrix.of fun i m ↦ 2 * ∫ t in (0 : ℝ)..1,
      (spiralSeg r ⟨2 * m.val, by omega⟩ t) ^ i.val /
        spiralSqrtPlus c r ‖spiralSeg r ⟨2 * m.val, by omega⟩ t‖ *
        spiralSegDeriv r ⟨2 * m.val, by omega⟩ t := rfl

@[simp, grind =]
theorem evenCutPeriod_apply {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (i m : Fin g) :
    evenCutPeriod c r i m = 2 * ∫ t in (0 : ℝ)..1,
      (spiralSeg r ⟨2 * m.val, by omega⟩ t) ^ i.val /
        spiralSqrtPlus c r ‖spiralSeg r ⟨2 * m.val, by omega⟩ t‖ *
        spiralSegDeriv r ⟨2 * m.val, by omega⟩ t := rfl

private lemma exists_dist_other_roots_pos {g : ℕ} {r : Fin (2 * g + 1) → ℂ}
    (hr : IsOrderedModuli r) (k : Fin (2 * g)) :
    ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ j : Fin (2 * g + 1), j ≠ k.castSucc → j ≠ k.succ → δ ≤ ‖spiralSeg r k t - r j‖ := by
  have hΔ : 0 < ‖r k.succ‖ - ‖r k.castSucc‖ := sub_pos.mpr (hr Fin.castSucc_lt_succ)
  let S : Finset (Fin (2 * g + 1)) := Finset.univ.filter fun j ↦ j ≠ k.castSucc ∧ j ≠ k.succ
  by_cases hS : S.Nonempty
  · obtain ⟨j₀, hj₀, hmin⟩ :=
      S.exists_min_image (fun j ↦ min |‖r k.castSucc‖ - ‖r j‖| |‖r k.succ‖ - ‖r j‖|) hS
    have hpos : ∀ j ∈ S, 0 < min |‖r k.castSucc‖ - ‖r j‖| |‖r k.succ‖ - ‖r j‖| := fun j hj ↦ by
      obtain ⟨hj0, hj1⟩ := (Finset.mem_filter.mp hj).2
      have hne0 : ‖r k.castSucc‖ ≠ ‖r j‖ := fun h ↦
        (lt_or_gt_of_ne hj0.symm).elim (fun h1 ↦ (hr h1).ne h) (fun h1 ↦ (hr h1).ne' h)
      have hne1 : ‖r k.succ‖ ≠ ‖r j‖ := fun h ↦
        (lt_or_gt_of_ne hj1.symm).elim (fun h1 ↦ (hr h1).ne h) (fun h1 ↦ (hr h1).ne' h)
      exact lt_min (abs_pos.mpr (sub_ne_zero.mpr hne0)) (abs_pos.mpr (sub_ne_zero.mpr hne1))
    refine ⟨min |‖r k.castSucc‖ - ‖r j₀‖| |‖r k.succ‖ - ‖r j₀‖|, hpos j₀ hj₀,
      fun t ht j hj0 hj1 ↦ ?_⟩
    have hle_j := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0, hj1⟩)
    have hseg : ‖spiralSeg r k t‖ ∈ Icc ‖r k.castSucc‖ ‖r k.succ‖ := by
      rw [norm_spiralSeg_eq r k ht]; constructor <;> nlinarith [ht.1, ht.2, hΔ]
    have hmono : min |‖r k.castSucc‖ - ‖r j‖| |‖r k.succ‖ - ‖r j‖| ≤
        |‖spiralSeg r k t‖ - ‖r j‖| := by
      by_cases hjk : j < k.castSucc
      · have hjlt := hr hjk
        exact (min_le_left _ _).trans <| by
          rw [abs_of_pos (by linarith), abs_of_pos (by linarith [hseg.1])]; linarith [hseg.1]
      · have hkj : k.succ < j := by
          have h1 : k.castSucc.val ≤ j.val := Nat.le_of_not_lt (by simpa [Fin.lt_def] using hjk)
          have h2 : j.val ≠ k.castSucc.val := fun h ↦ hj0 (Fin.ext h)
          have h3 : j.val ≠ k.succ.val := fun h ↦ hj1 (Fin.ext h)
          change k.succ.val < j.val; simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2 h3 ⊢; omega
        have hjgt := hr hkj
        exact (min_le_right _ _).trans <| by
          rw [abs_sub_comm ‖r k.succ‖, abs_sub_comm ‖spiralSeg r k t‖,
            abs_of_pos (by linarith), abs_of_pos (by linarith [hseg.2])]; linarith [hseg.2]
    exact (hle_j.trans hmono).trans (abs_norm_sub_norm_le _ _)
  · exact ⟨1, one_pos, fun _ _ j hj0 hj1 ↦
      absurd ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0, hj1⟩⟩ hS⟩

private lemma prod_const_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {δ : ℝ} (hδ : 0 ≤ δ)
    {f : ι → ℝ} (hf : ∀ j ∈ s, δ ≤ f j) : δ ^ s.card ≤ ∏ j ∈ s, f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
    exact mul_le_mul (hf a (Finset.mem_insert_self a s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) (pow_nonneg hδ _)
      (hδ.trans (hf a (Finset.mem_insert_self a s)))

/-- Integrability of the `periodB` integrand on `[0, 1]`: near the endpoints `t = 0` and `t = 1`
the integrand has integrable inverse-square-root singularities. -/
theorem intervalIntegrable_periodB {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (i m : Fin g) :
    IntervalIntegrable (fun t : ℝ ↦ (spiralSeg r ⟨2 * m.val + 1, by omega⟩ t) ^ i.val /
        spiralSqrt c r (spiralSeg r ⟨2 * m.val + 1, by omega⟩ t) *
        spiralSegDeriv r ⟨2 * m.val + 1, by omega⟩ t) volume 0 1 := by
  let k : Fin (2 * g) := ⟨2 * m.val + 1, by omega⟩
  let f : ℝ → ℂ := fun t ↦
    (spiralSeg r k t) ^ i.val / spiralSqrt c r (spiralSeg r k t) * spiralSegDeriv r k t
  have hnot_open : ∀ t ∈ Ioo (0 : ℝ) 1, spiralSeg r k t ∉ spiralBranchCuts r := fun t ht ↦
    notMem_spiralBranchCuts_of_norm_mem_Ioo hr m (norm_spiralSeg_mem_Ioo hr k ht)
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ι 0 1)) := by
    have hf_cont : ContinuousOn f (Ioo 0 1) :=
      (((continuous_spiralSeg r k).continuousOn.pow i.val).div
        (fun t ht ↦ ((differentiableAt_spiralSqrt c r (hnot_open t ht)).continuousAt.comp
          (continuous_spiralSeg r k).continuousAt).continuousWithinAt)
        fun t ht ↦ spiralSqrt_ne_zero hc hr (hnot_open t ht)).mul
        (continuous_spiralSegDeriv r k).continuousOn
    rw [show volume.restrict (Ι (0 : ℝ) 1) = volume.restrict (Ioo 0 1) by
      rw [Set.uIoc_of_le zero_le_one]; exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact hf_cont.aestronglyMeasurable measurableSet_Ioo
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
    (((continuous_spiralSeg r k).pow i.val).mul
      (continuous_spiralSegDeriv r k)).continuousOn).isBounded.subset_closedBall 0
  have hM_bound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(spiralSeg r k t) ^ i.val * spiralSegDeriv r k t‖ ≤ max M 0 := fun t ht ↦
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hM ⟨t, ht, rfl⟩ :
      ‖(spiralSeg r k t) ^ i.val * spiralSegDeriv r k t‖ ≤ M).trans (le_max_left _ _)
  set Δ := ‖r k.succ‖ - ‖r k.castSucc‖
  have hΔ_pos : 0 < Δ := sub_pos.mpr (hr Fin.castSucc_lt_succ)
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_dist_other_roots_pos hr k
  let S : Finset (Fin (2 * g + 1)) := Finset.univ.filter fun j ↦ j ≠ k.castSucc ∧ j ≠ k.succ
  set C : ℝ := ‖c‖ * Δ ^ 2 * δ ^ S.card
  have hC_pos : 0 < C := mul_pos (mul_pos (norm_pos_iff.mpr hc) (sq_pos_of_pos hΔ_pos))
    (pow_pos hδ_pos _)
  have hC : ∀ t ∈ Ioo (0 : ℝ) 1, C * t * (1 - t) ≤ ‖spiralSqrt c r (spiralSeg r k t)‖ ^ 2 := by
    intro t ht
    rw [← norm_pow, spiralSqrt_sq c hr (hnot_open t ht), norm_mul, norm_prod]
    have hsplit : ∏ j : Fin (2 * g + 1), ‖spiralSeg r k t - r j‖ =
        ‖spiralSeg r k t - r k.castSucc‖ * ‖spiralSeg r k t - r k.succ‖ *
          ∏ j ∈ S, ‖spiralSeg r k t - r j‖ := by
      have huniv : (Finset.univ : Finset (Fin (2 * g + 1))) =
          insert k.castSucc (insert k.succ S) := by
        ext j; simp only [S, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
          true_iff]; tauto
      rw [huniv, Finset.prod_insert (by simp [S, Fin.castSucc_lt_succ.ne]),
        Finset.prod_insert (by simp [S]), mul_assoc]
    rw [hsplit]
    have ht0 : t * Δ ≤ ‖spiralSeg r k t - r k.castSucc‖ := by
      have h1 := norm_sub_norm_le (spiralSeg r k t) (r k.castSucc)
      rw [norm_spiralSeg_eq r k (Ioo_subset_Icc_self ht)] at h1; linarith
    have ht1 : (1 - t) * Δ ≤ ‖spiralSeg r k t - r k.succ‖ := by
      have h1 := norm_sub_norm_le (r k.succ) (spiralSeg r k t)
      rw [norm_sub_rev, norm_spiralSeg_eq r k (Ioo_subset_Icc_self ht)] at h1; linarith
    have hS_prod := prod_const_le_prod_of_nonneg S hδ_pos.le fun j hj ↦
      hδ t (Ioo_subset_Icc_self ht) j (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2
    have hpair := mul_le_mul ht0 ht1 (mul_nonneg (sub_nonneg.mpr ht.2.le) hΔ_pos.le) (norm_nonneg _)
    have := mul_le_mul_of_nonneg_left
      (mul_le_mul hpair hS_prod (pow_nonneg hδ_pos.le _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg c)
    dsimp only [C]; linarith
  let K : ℝ := max M 0 / Real.sqrt C * Real.sqrt 2
  let bound : ℝ → ℝ := fun t ↦ K * (t ^ (-(1 / 2 : ℝ)) + (1 - t) ^ (-(1 / 2 : ℝ)))
  have hbound_int : IntervalIntegrable bound volume 0 1 := by
    have h1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h2 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ))) volume 0 1 :=
      (by simpa using h1.comp_sub_left 1 :
        IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ))) volume 1 0).symm
    exact (h1.add h2).const_mul K
  refine hbound_int.mono_fun' hf_meas ?_
  have hae : ∀ᵐ t ∂volume.restrict (Ι (0 : ℝ) 1), t ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le zero_le_one]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht hIoc
    exact ⟨hIoc.1, lt_of_le_of_ne hIoc.2 ht⟩
  filter_upwards [hae] with t ht
  have hf_norm : ‖f t‖ =
      ‖(spiralSeg r k t) ^ i.val * spiralSegDeriv r k t‖ / ‖spiralSqrt c r (spiralSeg r k t)‖ := by
    dsimp only [f]; rw [div_mul_eq_mul_div, norm_div]
  rw [hf_norm]
  have hden_ge : Real.sqrt (C * t * (1 - t)) ≤ ‖spiralSqrt c r (spiralSeg r k t)‖ :=
    (Real.sqrt_le_sqrt (hC t ht)).trans_eq (Real.sqrt_sq (norm_nonneg _))
  have hCt_pos : 0 < Real.sqrt (C * t * (1 - t)) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos hC_pos ht.1) (sub_pos.mpr ht.2))
  have hhalf : (Real.sqrt (t * (1 - t)))⁻¹ ≤
      Real.sqrt 2 * (t ^ (-(1 / 2 : ℝ)) + (1 - t) ^ (-(1 / 2 : ℝ))) := by
    rw [Real.rpow_neg ht.1.le, Real.rpow_neg (sub_nonneg.mpr ht.2.le),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul ht.1.le, mul_inv]
    have hsqrt2 : (Real.sqrt (1 / 2 : ℝ))⁻¹ = Real.sqrt 2 := by
      rw [one_div, Real.sqrt_inv, inv_inv]
    have hpos1 : 0 ≤ (Real.sqrt t)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hpos2 : 0 ≤ (Real.sqrt (1 - t))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    by_cases ht_half : t ≤ 1 / 2
    · have := hsqrt2 ▸ inv_anti₀ (Real.sqrt_pos.mpr (by norm_num))
        (Real.sqrt_le_sqrt (by linarith : 1 / 2 ≤ 1 - t))
      nlinarith [Real.sqrt_nonneg 2]
    · have := hsqrt2 ▸ inv_anti₀ (Real.sqrt_pos.mpr (by norm_num))
        (Real.sqrt_le_sqrt (by linarith : 1 / 2 ≤ t))
      nlinarith [Real.sqrt_nonneg 2]
  calc ‖(spiralSeg r k t) ^ i.val * spiralSegDeriv r k t‖ / ‖spiralSqrt c r (spiralSeg r k t)‖
      ≤ max M 0 / Real.sqrt (C * t * (1 - t)) :=
        div_le_div₀ (le_max_right M 0) (hM_bound t (Ioo_subset_Icc_self ht)) hCt_pos hden_ge
    _ = (max M 0 / Real.sqrt C) * (Real.sqrt (t * (1 - t)))⁻¹ := by
        rw [mul_assoc, Real.sqrt_mul hC_pos.le, div_mul_eq_div_div, div_eq_mul_inv]
    _ ≤ (max M 0 / Real.sqrt C) *
          (Real.sqrt 2 * (t ^ (-(1 / 2 : ℝ)) + (1 - t) ^ (-(1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hhalf (div_nonneg (le_max_right M 0) (Real.sqrt_nonneg C))
    _ = bound t := by dsimp only [bound, K]; ring

private lemma prod_pair_filter_le {g : ℕ} (m : Fin g) (F : Fin (2 * g + 1) → ℂ) :
    ∏ j : Fin g with j ≤ m, (F ⟨2 * j.val, by omega⟩ * F ⟨2 * j.val + 1, by omega⟩) =
      ∏ k : Fin (2 * g + 1) with k.val ≤ 2 * m.val + 1, F k := by
  have hsplit : (Finset.univ.filter fun k : Fin (2 * g + 1) ↦ k.val ≤ 2 * m.val + 1) =
      (Finset.univ.filter fun k : Fin (2 * g + 1) ↦ k.val ≤ 2 * m.val + 1 ∧ k.val % 2 = 0) ∪
      (Finset.univ.filter fun k : Fin (2 * g + 1) ↦ k.val ≤ 2 * m.val + 1 ∧ k.val % 2 = 1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hdisj : Disjoint
      (Finset.univ.filter fun k : Fin (2 * g + 1) ↦ k.val ≤ 2 * m.val + 1 ∧ k.val % 2 = 0)
      (Finset.univ.filter fun k : Fin (2 * g + 1) ↦ k.val ≤ 2 * m.val + 1 ∧ k.val % 2 = 1) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
  rw [Finset.prod_mul_distrib, hsplit, Finset.prod_union hdisj]; congr 1
  · refine Finset.prod_bij (fun j _ ↦ ⟨2 * j.val, by omega⟩)
      (fun j hj ↦ by have : j.val ≤ m.val := (Finset.mem_filter.mp hj).2; simp; omega)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
      (fun k hk ↦ by have ⟨_, _⟩ := (Finset.mem_filter.mp hk).2
                     exact ⟨⟨k.val / 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                       change k.val / 2 ≤ m.val; omega⟩, Fin.ext (by simp; omega)⟩)
      (fun _ _ ↦ rfl)
  · refine Finset.prod_bij (fun j _ ↦ ⟨2 * j.val + 1, by omega⟩)
      (fun j hj ↦ by have : j.val ≤ m.val := (Finset.mem_filter.mp hj).2; simp; omega)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
      (fun k hk ↦ by have ⟨_, _⟩ := (Finset.mem_filter.mp hk).2
                     exact ⟨⟨k.val / 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                       change k.val / 2 ≤ m.val; omega⟩, Fin.ext (by simp; omega)⟩)
      (fun _ _ ↦ rfl)

private lemma prod_pair_filter_gt {g : ℕ} (m : Fin g) (F : Fin (2 * g + 1) → ℂ) :
    F (Fin.last (2 * g)) *
        ∏ j : Fin g with m < j, (F ⟨2 * j.val, by omega⟩ * F ⟨2 * j.val + 1, by omega⟩) =
      ∏ k : Fin (2 * g + 1) with 2 * m.val + 2 ≤ k.val, F k := by
  have hsplit : (Finset.univ.filter fun k : Fin (2 * g + 1) ↦ 2 * m.val + 2 ≤ k.val) =
      insert (Fin.last (2 * g))
        ((Finset.univ.filter fun k : Fin (2 * g + 1) ↦
            2 * m.val + 2 ≤ k.val ∧ k.val < 2 * g ∧ k.val % 2 = 0) ∪
         (Finset.univ.filter fun k : Fin (2 * g + 1) ↦
            2 * m.val + 2 ≤ k.val ∧ k.val < 2 * g ∧ k.val % 2 = 1)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_union, Fin.ext_iff, Fin.val_last]; omega
  have hdisj : Disjoint
      (Finset.univ.filter fun k : Fin (2 * g + 1) ↦
          2 * m.val + 2 ≤ k.val ∧ k.val < 2 * g ∧ k.val % 2 = 0)
      (Finset.univ.filter fun k : Fin (2 * g + 1) ↦
          2 * m.val + 2 ≤ k.val ∧ k.val < 2 * g ∧ k.val % 2 = 1) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2.2.2; have := (Finset.mem_filter.mp h2).2.2.2; omega
  rw [hsplit, Finset.prod_insert (by simp), Finset.prod_union hdisj, Finset.prod_mul_distrib]
  congr 1; congr 1
  · refine Finset.prod_bij (fun j _ ↦ ⟨2 * j.val, by omega⟩)
      (fun j hj ↦ by have : m.val < j.val := (Finset.mem_filter.mp hj).2; simp; omega)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
      (fun k hk ↦ by have ⟨_, _, _⟩ := (Finset.mem_filter.mp hk).2
                     exact ⟨⟨k.val / 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                       change m.val < k.val / 2; omega⟩, Fin.ext (by simp; omega)⟩)
      (fun _ _ ↦ rfl)
  · refine Finset.prod_bij (fun j _ ↦ ⟨2 * j.val + 1, by omega⟩)
      (fun j hj ↦ by have : m.val < j.val := (Finset.mem_filter.mp hj).2; simp; omega)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
      (fun k hk ↦ by have ⟨_, _, _⟩ := (Finset.mem_filter.mp hk).2
                     exact ⟨⟨k.val / 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                       change m.val < k.val / 2; omega⟩, Fin.ext (by simp; omega)⟩)
      (fun _ _ ↦ rfl)

/-- Explicit outer/inner factorization of `spiralSqrt c r x` on any separating circle `‖x‖ = R`
with `‖r (2m + 1)‖ < R < ‖r (2m + 2)‖`: factors with `k ≤ 2m + 1` expand outward as
`x * (1 - r k / x)^(1/2)` (paired), while factors with `k ≥ 2m + 2` expand inward as
`(1 - x / r k)^(1/2)` times the base constant at `0`. -/
theorem spiralSqrt_outer_inner_eq {g : ℕ} (c : ℂ) {r : Fin (2 * g + 1) → ℂ}
    (hr : IsOrderedModuli r) (m : Fin g) {R : ℝ}
    (hlo : ‖r ⟨2 * m.val + 1, by omega⟩‖ < R) (hhi : R < ‖r ⟨2 * m.val + 2, by omega⟩‖)
    {x : ℂ} (hx : ‖x‖ = R) :
    spiralSqrt c r x =
      (c ^ ((1 : ℂ) / 2) *
        raySqrt (r (Fin.last (2 * g))) (spiralArg r (Fin.last (2 * g))) 0 *
        ∏ j : Fin g with m < j,
          cutSqrt (spiralSeg r ⟨2 * j.val, by omega⟩)
            (spiralSegDeriv r ⟨2 * j.val, by omega⟩) (r ⟨2 * j.val + 1, by omega⟩) 0) *
      x ^ (m.val + 1) *
      (∏ k : Fin (2 * g + 1) with k.val ≤ 2 * m.val + 1, (1 - r k / x) ^ ((1 : ℂ) / 2)) *
      (∏ k : Fin (2 * g + 1) with 2 * m.val + 2 ≤ k.val, (1 - x / r k) ^ ((1 : ℂ) / 2)) := by
  have hx_lo : ‖r ⟨2 * m.val + 1, by omega⟩‖ < ‖x‖ := hx.symm ▸ hlo
  have hx_hi : ‖x‖ < ‖r ⟨2 * m.val + 2, by omega⟩‖ := hx.symm ▸ hhi
  have hsplit_g : ∀ f : Fin g → ℂ,
      ∏ j : Fin g, f j = (∏ j : Fin g with j ≤ m, f j) * (∏ j : Fin g with m < j, f j) := fun f ↦ by
    rw [show (Finset.univ.filter fun j : Fin g ↦ m < j) =
      Finset.univ.filter fun j : Fin g ↦ ¬ j ≤ m by ext j; simp]
    exact (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin g ↦ j ≤ m) f).symm
  rw [spiralSqrt_def, hsplit_g]
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 m
  have hrLast_pos : 0 < ‖r (Fin.last (2 * g))‖ :=
    hr.norm_pos_of_ne_zero (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)
  rw [raySqrt_eq_inner (norm_pos_iff.mp hrLast_pos) (eq_norm_mul_exp_spiralArg r _)
    (hx_hi.trans_le (hr.monotone (Fin.le_last _)))]
  have houter : ∏ j : Fin g with j ≤ m,
      cutSqrt (spiralSeg r ⟨2 * j.val, by omega⟩)
        (spiralSegDeriv r ⟨2 * j.val, by omega⟩) (r ⟨2 * j.val + 1, by omega⟩) x =
      x ^ (m.val + 1) * ∏ j : Fin g with j ≤ m,
        ((1 - r ⟨2 * j.val, by omega⟩ / x) ^ ((1 : ℂ) / 2) *
          (1 - r ⟨2 * j.val + 1, by omega⟩ / x) ^ ((1 : ℂ) / 2)) := by
    have hcongr : ∏ j : Fin g with j ≤ m,
        cutSqrt (spiralSeg r ⟨2 * j.val, by omega⟩)
          (spiralSegDeriv r ⟨2 * j.val, by omega⟩) (r ⟨2 * j.val + 1, by omega⟩) x =
        ∏ j : Fin g with j ≤ m, (x * ((1 - r ⟨2 * j.val, by omega⟩ / x) ^ ((1 : ℂ) / 2) *
          (1 - r ⟨2 * j.val + 1, by omega⟩ / x) ^ ((1 : ℂ) / 2))) :=
      Finset.prod_congr rfl fun j hj ↦ by
        have hjm : j.val ≤ m.val := (Finset.mem_filter.mp hj).2
        have hlt := (hr.monotone (show (⟨2 * j.val + 1, by omega⟩ : Fin (2 * g + 1)) ≤
          ⟨2 * m.val + 1, by omega⟩ from by change 2 * j.val + 1 ≤ 2 * m.val + 1; omega)).trans_lt
          hx_lo
        simpa [mul_assoc] using cutSqrt_eq_outer hr ⟨2 * j.val, by omega⟩ hlt
    rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const]
    have hcard : (Finset.univ.filter fun j : Fin g ↦ j ≤ m).card = m.val + 1 := by
      have hbij : (Finset.univ.filter fun j : Fin g ↦ j ≤ m).card =
          (Finset.univ : Finset (Fin (m.val + 1))).card :=
        Finset.card_bij (fun j hj ↦ ⟨j.val, by
            have : j.val ≤ m.val := (Finset.mem_filter.mp hj).2; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun i _ ↦ ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change i.val ≤ m.val; omega⟩, Fin.ext rfl⟩)
      rw [hbij, Finset.card_fin]
    rw [hcard]
  have hinner : ∏ j : Fin g with m < j,
      cutSqrt (spiralSeg r ⟨2 * j.val, by omega⟩)
        (spiralSegDeriv r ⟨2 * j.val, by omega⟩) (r ⟨2 * j.val + 1, by omega⟩) x =
      (∏ j : Fin g with m < j, cutSqrt (spiralSeg r ⟨2 * j.val, by omega⟩)
        (spiralSegDeriv r ⟨2 * j.val, by omega⟩) (r ⟨2 * j.val + 1, by omega⟩) 0) *
      ∏ j : Fin g with m < j, ((1 - x / r ⟨2 * j.val, by omega⟩) ^ ((1 : ℂ) / 2) *
        (1 - x / r ⟨2 * j.val + 1, by omega⟩) ^ ((1 : ℂ) / 2)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hmj : m.val < j.val := (Finset.mem_filter.mp hj).2
    have hge := hr.monotone (show (⟨2 * m.val + 2, by omega⟩ : Fin (2 * g + 1)) ≤
      ⟨2 * j.val, by omega⟩ from by change 2 * m.val + 2 ≤ 2 * j.val; omega)
    have hj_ne : (⟨2 * j.val, by omega⟩ : Fin (2 * g + 1)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hj_pos := hr.norm_pos_of_ne_zero hj_ne
    simpa [mul_assoc] using cutSqrt_eq_inner hr ⟨2 * j.val, by omega⟩ hj_pos (hx_hi.trans_le hge)
  rw [houter, hinner, prod_pair_filter_le m (fun k ↦ (1 - r k / x) ^ ((1 : ℂ) / 2)),
    ← prod_pair_filter_gt m (fun k ↦ (1 - x / r k) ^ ((1 : ℂ) / 2))]
  ring

end PeriodMatrices

end Hyperelliptic
